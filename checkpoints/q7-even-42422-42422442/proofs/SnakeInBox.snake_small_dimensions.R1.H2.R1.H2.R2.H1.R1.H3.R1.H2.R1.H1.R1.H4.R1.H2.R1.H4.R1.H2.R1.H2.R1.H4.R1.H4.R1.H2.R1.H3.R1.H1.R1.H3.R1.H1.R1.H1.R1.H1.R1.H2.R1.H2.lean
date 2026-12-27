import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s40239 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8389615723) (lf 6789194542823244169252) (lf 57349)) (node (lf 125905692598437) (lf 1116979577060089886) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216705567) (lf 7600923336363444011038) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709958095008) (lf 9150512907644345892928) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 110510650499207) (lf 3326223) (lf 1044931877553176624) (lf 110510650499207)) (node (lf 1342130966965346338) (lf 16643981347) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 13490512007) (lf 9371864816135868874792) (lf 13490512007) (lf 13490512007)) (node (lf 108807751488355205487820840) (lf 76971384635404) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13892706443) (lf 3227973) (lf 15838576720) (lf 13892706443)) (node (lf 1369129474381381648) (lf 1135030259721961539) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 100949364644899552838074382) (lf 7527109350565335220276) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298240007368016167084) (lf 1062937482385784844) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1543675913) (lf 3375473) (lf 1543675913) (lf 1543675913)) (node (lf 101716973625493) (lf 900799095949033488) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120901717) (lf 123159127523406) (lf 8120901717) (lf 8120901717)) (node (lf 2007157) (lf 8707691946493453205524) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1335443) (lf 68727732084845) (lf 12617809956) (lf 1335443)) (node (lf 15503515783) (lf 1116999921246863400) (lf 15503515783) (lf 15503515783)) (node (lf 35738356228145) (lf 1008893184392724510) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925315) (lf 8855355999663247949896) (lf 1925315) (lf 1925315))) (node (node (lf 2885902347) (lf 3490077) (lf 12617924658) (lf 2885902347)) (node (lf 95119232770189) (lf 1008908582051905594) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147913) (lf 12886310976) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789159081) (lf 13154017348) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 44533509398537) (lf 3359055) (lf 44533509398537) (lf 44533509398537)) (node (lf 106114751766697) (lf 7526983229984559317008) (lf 106114751766697) (lf 106114751766697)) (node (lf 62127843434513) (lf 9371846808334429126708) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192058063) (lf 846766899428884494) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671579275) (lf 3539321) (lf 10671579275) (lf 10671579275)) (node (lf 66524279119913) (lf 9372062961325334003728) (lf 66524279119913) (lf 66524279119913)) (node (lf 679963) (lf 139654083887216) (lf 679963) (lf 679963)) (node (lf 139104933028069) (lf 130851816718356) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 13221568645) (lf 14093884496544365527102) (lf 101166210285606) (lf 13221568645)) (node (lf 31338833158153) (lf 837768490630152227) (lf 31338833158153) (lf 31338833158153)) (node (lf 869299194305118384) (lf 8264952085320225423400) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443580645) (lf 8855365009061525962828) (lf 16443580645) (lf 16443580645))) (node (node (lf 95117487743115) (lf 3309863) (lf 1062950674377605176) (lf 95117487743115)) (node (lf 8707709976289488486540) (lf 1144021520621748288) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980235) (lf 1144016571477246010) (lf 13758980235) (lf 13758980235)) (node (lf 16846266603) (lf 90169080578056) (lf 16846266603) (lf 16846266603))) (node (node (lf 6493974569610265067656) (lf 3391835) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 133603213615283) (lf 1116987275252531216) (lf 133603213615283) (lf 133603213615283)) (node (lf 1728659) (lf 105565599039546) (lf 1728659) (lf 1728659)) (node (lf 62129856946225) (lf 134149948997646) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 88521357615247) (lf 3539327) (lf 88521357615247) (lf 88521357615247)) (node (lf 1531963) (lf 1080958479173025822) (lf 1531963) (lf 1531963)) (node (lf 9224371956932425629850) (lf 9371846811632964010042) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13798732086666477846630) (lf 1044932980823097394) (lf 13798732086666477846630) (lf 13798732086666477846630)))) (node (node (node (lf 11208417415) (lf 3326211) (lf 6789203556619568693296) (lf 11208417415)) (node (lf 101716705222821) (lf 13690830883) (lf 101716705222821) (lf 101716705222821)) (node (lf 97926681079912863791333380) (lf 7379562412976084877352) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 1144046255204073556) (lf 16577798375) (lf 16577798375))) (node (node (lf 43432789811215) (lf 3391803) (lf 15839232108) (lf 43432789811215)) (node (lf 16040419471) (lf 113262784577614) (lf 16040419471) (lf 16040419471)) (node (lf 130305886822541) (lf 1144037462198173792) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091627) (lf 7231979435594699227144) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5704687637) (lf 3309923) (lf 5704687637) (lf 5704687637)) (node (lf 64325255864341) (lf 7084387473004291375120) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777875) (lf 136352327729216) (lf 1777875) (lf 1777875)) (node (lf 132507124990184) (lf 90169885884436) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 303139) (lf 878294296917508126) (lf 303139) (lf 303139)) (node (lf 103916399665325) (lf 10603888670) (lf 103916399665325) (lf 103916399665325)) (node (lf 794719) (lf 9371954898024021098554) (lf 794719) (lf 794719)) (node (lf 13872496543862660726840) (lf 13154648132) (lf 13872496543862660726840) (lf 13872496543862660726840))))) (node (node (node (node (lf 1106053) (lf 8523833403) (lf 96768029491236) (lf 1106053)) (node (lf 125906229502117) (lf 878300894658461736) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575611) (lf 9298023791147809767454) (lf 12953575611) (lf 12953575611)) (node (lf 876647) (lf 1080969471202066496) (lf 876647) (lf 876647))) (node (node (lf 110512261177481) (lf 3457297) (lf 8707908134668730171440) (lf 110512261177481)) (node (lf 11611234443) (lf 16912449571) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 8855446054063609479208) (lf 1646665) (lf 1646665)) (node (lf 132506789404841) (lf 122606285127700) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13892837519) (lf 3375433) (lf 130857453863016) (lf 13892837519)) (node (lf 11216124835161333628944) (lf 1135039058432458864) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1071978770998050958) (lf 8855274923874838855732) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9298240007367613317292) (lf 101164465455116) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1261056275651919880) (lf 3506545) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 134702322458773) (lf 7600977371862391160848) (lf 134702322458773) (lf 134702322458773)) (node (lf 794713) (lf 139651802185806) (lf 794713) (lf 794713)) (node (lf 68727597867109) (lf 103364025778196) (lf 68727597867109) (lf 68727597867109)))) (node (node (node (lf 1409359877) (lf 1711436586065690716) (lf 127554355527716) (lf 1409359877)) (node (lf 31338833174565) (lf 1409059) (lf 31338833174565) (lf 31338833174565)) (node (lf 1441187619047669808) (lf 9150593953745941037086) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1597603) (lf 8855365006862502707272) (lf 1597603) (lf 1597603))) (node (node (lf 11476770955) (lf 3440927) (lf 127555295051826) (lf 11476770955)) (node (lf 103915728511141) (lf 900825489529700416) (lf 103915728511141) (lf 103915728511141)) (node (lf 1044953874296258756) (lf 1409108) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 8855486620552901755048) (lf 720652915320127496) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10035389090457605750792) (lf 3490127) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 132504104607917) (lf 92368640737296) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192781) (lf 927840484922605620) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194319) (lf 846773496498749454) (lf 16175194319) (lf 16175194319))) (node (node (lf 837756402512576650) (lf 3391869) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8120705081) (lf 6862945487022662680606) (lf 8120705081) (lf 8120705081)) (node (lf 104576584825608356753915930) (lf 7379562422871689527354) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1135043461982863588) (lf 103365100175396) (lf 1135043461982863588) (lf 1135043461982863588)))) (node (node (node (lf 11074183301) (lf 140204310388927) (lf 1044926379995037734) (lf 11074183301)) (node (lf 57728186064937) (lf 98966985932852) (lf 57728186064937) (lf 57728186064937)) (node (lf 869298094524989600) (lf 109962437656616) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15906676933) (lf 9298276018015710412876) (lf 15906676933) (lf 15906676933))) (node (node (lf 112709673787525) (lf 3244331) (lf 127555697705016) (lf 112709673787525)) (node (lf 11879669903) (lf 1008916280780783688) (lf 11879669903) (lf 11879669903)) (node (lf 1679437) (lf 1080973873275338824) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 91268592222216) (lf 16040943819) (lf 16040943819))) (node (node (lf 792721505079361672) (lf 3318163) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1089970077883973778) (lf 9150395787665754980368) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 102762974726248130400632852) (lf 12482936890) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695761) (lf 882793497827508244) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 8191210140627843104910) (lf 878294295977984016) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11585104749883086422042) (lf 7084360459103108497438) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8389402717) (lf 927843783457488954) (lf 8389402717) (lf 8389402717)) (node (lf 17114783987) (lf 12349341752) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1140924423) (lf 3547567) (lf 828759093828583472) (lf 1140924423)) (node (lf 128105521160357) (lf 688163) (lf 128105521160357) (lf 128105521160357)) (node (lf 125907840311429) (lf 8265006128515753967656) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911015) (lf 9150666047623862812768) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961593089371192508422) (lf 3244351) (lf 8560172060188781084734) (lf 9961593089371192508422)) (node (lf 16040583311) (lf 123151745450051) (lf 16040583311) (lf 16040583311)) (node (lf 1062962225558880396) (lf 102266661453876) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 130307900154029) (lf 1071931485487497224) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10000416900) (lf 3228009) (lf 10000416900) (lf 10000416900)) (node (lf 103916265447603) (lf 8855274904083629555728) (lf 103916265447603) (lf 103916265447603)) (node (lf 1777815) (lf 123158724870216) (lf 1777815) (lf 1777815)) (node (lf 132507124957360) (lf 6789194534027151147028) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1351843) (lf 10603749406) (lf 1351843) (lf 1351843)) (node (lf 139101174472885) (lf 138549069316126) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843423) (lf 8855337980866691924032) (lf 1843423) (lf 1843423)) (node (lf 136905775456441) (lf 15839002732) (lf 136905775456441) (lf 136905775456441))))) (node (node (node (node (lf 1597573) (lf 16980598971) (lf 9002812838871671652388) (lf 1597573)) (node (lf 8412526037914533249156) (lf 13087604776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114341567) (lf 9298059819944828796958) (lf 17114341567) (lf 17114341567)) (node (lf 1990885) (lf 8855446067257749012544) (lf 1990885) (lf 1990885))) (node (node (lf 900812293645844612) (lf 3424537) (lf 130853695766576) (lf 900812293645844612)) (node (lf 12550758539) (lf 17046986878) (lf 12550758539) (lf 12550758539)) (node (lf 44535120437257) (lf 9372026945722454507560) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803301) (lf 882802289558454320) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 26939175854093) (lf 3539273) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879686289) (lf 1135043458626453624) (lf 11879686289) (lf 11879686289)) (node (lf 53331750412365) (lf 7527136372163099492404) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856897103) (lf 107761535320076) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1261056277933621256) (lf 3252619) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 9002839869819446395028) (lf 8265069165716397735952) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272265) (lf 16912449620) (lf 15101272265) (lf 15101272265)) (node (lf 66528305913909) (lf 882786896194338836) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 2483134469) (lf 1139548161054703804) (lf 846773498109362214) (lf 2483134469)) (node (lf 26940786663433) (lf 13087637588) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691421857) (lf 9298239963929923944478) (lf 106115691421857) (lf 106115691421857)) (node (lf 7047258149) (lf 1080973869248577608) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624500363) (lf 3178789) (lf 103366441697336) (lf 13624500363)) (node (lf 130304812916909) (lf 927847087293972544) (lf 130304812916909) (lf 130304812916909)) (node (lf 1044953874296258696) (lf 16912842876) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1925227) (lf 78074452492296) (lf 1925227) (lf 1925227))) (node (node (lf 97316511015053) (lf 3424597) (lf 97316511015053) (lf 97316511015053)) (node (lf 132503030800529) (lf 9150341744470226436112) (lf 132503030800529) (lf 132503030800529)) (node (lf 53331750363153) (lf 1116991671688134708) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773452495) (lf 846777894545326094) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 156136825372684) (lf 3506557) (lf 156136825372684) (lf 156136825372684)) (node (lf 136902151184565) (lf 9297915704756752678942) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810587) (lf 9150449853951027707962) (lf 1810587) (lf 1810587)) (node (lf 1135041812513980596) (lf 103365234393126) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1006706695) (lf 1148553160883421374) (lf 792726998274670634) (lf 1006706695)) (node (lf 101716168335525) (lf 1144021519816441908) (lf 101716168335525) (lf 101716168335525)) (node (lf 1614019) (lf 131952670539816) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 1144027563506171982) (lf 15369543845) (lf 15369543845))) (node (node (lf 918813498284261508) (lf 3211569) (lf 1044939579771912254) (lf 918813498284261508)) (node (lf 12819243151) (lf 1144024269602144328) (lf 12819243151) (lf 12819243151)) (node (lf 59928820162629) (lf 1117004869317623884) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 96766150443016) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 3473761) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579237) (lf 112159850332176) (lf 31339638579237) (lf 31339638579237)) (node (lf 680007) (lf 138550948364346) (lf 680007) (lf 680007)) (node (lf 13577312605488510992464) (lf 1071944682177413140) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 123705863954577) (lf 900827137522073616) (lf 123705863954577) (lf 123705863954577)) (node (lf 9224227824150620029098) (lf 8264952079822667284510) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 761941) (lf 1008908577555513402) (lf 761941) (lf 761941)) (node (lf 66528440393833) (lf 127555966599272) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1140924421) (lf 3293449) (lf 855787295105073200) (lf 1140924421)) (node (lf 6789194545579406164104) (lf 15033172003) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1026930679425286276) (lf 900812290088566824) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243913) (lf 9372063005305799114848) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 87420906365063) (lf 3408193) (lf 1044942872669454404) (lf 87420906365063)) (node (lf 1071961176731369614) (lf 138551552344148) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1695823) (lf 113261777895476) (lf 1695823) (lf 1695823)) (node (lf 139104396091597) (lf 846754804666581004) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12080816260) (lf 3195245) (lf 12080816260) (lf 12080816260)) (node (lf 103915996995749) (lf 7379562399781945344016) (lf 103915996995749) (lf 103915996995749)) (node (lf 1826967) (lf 139651399532616) (lf 1826967) (lf 1826967)) (node (lf 7852679219) (lf 846774596413046804) (lf 7852679219) (lf 7852679219))) (node (node (lf 1351717) (lf 878307491057238046) (lf 1351717) (lf 1351717)) (node (lf 1135012671898730676) (lf 7600896314765679738910) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1843297) (lf 7600977398250670227520) (lf 1843297) (lf 1843297)) (node (lf 1121531563521933496) (lf 6567788577942053109796) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 1597575) (lf 16846315707) (lf 9002839860469435924516) (lf 1597575)) (node (lf 10847144904496058220550) (lf 918841537642201128) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 140200551866527) (lf 927828390294700062) (lf 140200551866527) (lf 140200551866527)) (node (lf 1990887) (lf 9372062987713613070400) (lf 1990887) (lf 1990887))) (node (node (lf 2885787659) (lf 3375389) (lf 101167015591986) (lf 2885787659)) (node (lf 103915728511147) (lf 900827140340645946) (lf 103915728511147) (lf 103915728511147)) (node (lf 99135164195684672269221896) (lf 98967589912628) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835899561) (lf 1540179) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 44533509398543) (lf 3375437) (lf 44533509398543) (lf 44533509398543)) (node (lf 16174686377) (lf 6641539514444890226704) (lf 16174686377) (lf 16174686377)) (node (lf 62127843434569) (lf 9150449850652492824628) (lf 62127843434569) (lf 62127843434569)) (node (lf 13503521126143666995278) (lf 81373390077966) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 221195) (lf 3424633) (lf 221195) (lf 221195)) (node (lf 35737953542185) (lf 9298167898639304491024) (lf 35737953542185) (lf 35737953542185)) (node (lf 1007709) (lf 138553498501216) (lf 1007709) (lf 1007709)) (node (lf 112434528969722038816768052) (lf 9932767252) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 4630814725) (lf 1139544861982818492) (lf 846774597621006374) (lf 4630814725)) (node (lf 57727112241161) (lf 139651064365182) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115557171361) (lf 98967321215016) (lf 106115557171361) (lf 106115557171361)) (node (lf 7852564549) (lf 8855446071655795523656) (lf 7852564549) (lf 7852564549))) (node (node (lf 5167489035) (lf 3326245) (lf 12617973816) (lf 5167489035)) (node (lf 130304812884109) (lf 1080971125838446656) (lf 130304812884109) (lf 130304812884109)) (node (lf 7181295691) (lf 102266124795962) (lf 7181295691) (lf 7181295691)) (node (lf 8255299691) (lf 10738532360) (lf 8255299691) (lf 8255299691))) (node (node (lf 88520417976457) (lf 3359063) (lf 88520417976457) (lf 88520417976457)) (node (lf 11289668610479358230546) (lf 900814493138354192) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 942163) (lf 9150593965840568942644) (lf 942163) (lf 942163)) (node (lf 9372026984762366017742) (lf 1098981672701820942) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10551960965571011592206) (lf 3408255) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 136352328261812) (lf 837764099294576670) (lf 136352328261812) (lf 136352328261812)) (node (lf 1728667) (lf 900822185693216826) (lf 1728667) (lf 1728667)) (node (lf 8523817079) (lf 828759099197292592) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 10134560903) (lf 3195139) (lf 1044938479052324906) (lf 10134560903)) (node (lf 128104984289447) (lf 13087752250) (lf 128104984289447) (lf 128104984289447)) (node (lf 46734412161093) (lf 7084387486198430908456) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 9298276019115222040654) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828891648401540) (lf 3227955) (lf 129754989428816) (lf 918828891648401540)) (node (lf 11476983951) (lf 1080976073842098252) (lf 11476983951) (lf 11476983951)) (node (lf 100344827939109294114947140) (lf 136350985551956) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016824881924623630630988) (lf 101164197019656) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 46732801122323) (lf 3162467) (lf 46732801122323) (lf 46732801122323)) (node (lf 64324987412517) (lf 131951059927056) (lf 64324987412517) (lf 64324987412517)) (node (lf 974919) (lf 113262583201856) (lf 974919) (lf 974919)) (node (lf 132507192107241) (lf 6567779561946705330196) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 123156108132496) (lf 1080971122617221136) (lf 123156108132496) (lf 123156108132496)) (node (lf 9224227823600260169882) (lf 102265185058846) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305037) (lf 1144016568389894202) (lf 15101305037) (lf 15101305037)) (node (lf 13872496543863466164312) (lf 1540256) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 40134926016521) (lf 3162383) (lf 1098981674983522352) (lf 40134926016521)) (node (lf 8560118009301034123400) (lf 16107044899) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6912860231) (lf 918826688598081576) (lf 6912860231) (lf 6912860231)) (node (lf 66528037642313) (lf 116009215262728) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113810124972175) (lf 3522881) (lf 1062977062656868432) (lf 113810124972175)) (node (lf 35737416572945) (lf 139651063988308) (lf 35737416572945) (lf 35737416572945)) (node (lf 100949364644900102929465414) (lf 136351522422836) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127590573) (lf 7231790286609372577804) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 188423) (lf 3162479) (lf 188423) (lf 188423)) (node (lf 134702322573461) (lf 9150449830861283524624) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002143725928598) (lf 136353133035596) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443662515) (lf 846777894947979284) (lf 16443662515) (lf 16443662515))) (node (node (lf 88255274414891845003001860) (lf 107212987596830) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564735) (lf 9297996769550045495326) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 9298077853035035983936) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1121530463204868280) (lf 91270471270436) (lf 1121530463204868280) (lf 1121530463204868280)))))) (node (node (node (node (node (lf 90117) (lf 8389615675) (lf 846773497975144484) (lf 90117)) (node (lf 99517145063557) (lf 1116999920575774750) (lf 99517145063557) (lf 99517145063557)) (node (lf 1432179870104240158) (lf 864777995511398430) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 123709958062240) (lf 9298086860234290741312) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 92918464454789) (lf 3375377) (lf 1062946276331094064) (lf 92918464454789)) (node (lf 1342130965958639626) (lf 16644333688) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 15503843527) (lf 8855364989270316662824) (lf 15503843527) (lf 15503843527)) (node (lf 108807456308923179341512744) (lf 1062926485121818636) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10671480967) (lf 3260741) (lf 15972810832) (lf 10671480967)) (node (lf 1369155863667154984) (lf 1135030264486920288) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 131405532717199) (lf 7600896326860307644468) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855504637150434525356) (lf 10738565132) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3825393673) (lf 3441009) (lf 3825393673) (lf 3825393673)) (node (lf 134702591025317) (lf 8265042144118633463824) (lf 134702591025317) (lf 134702591025317)) (node (lf 729173) (lf 131955220676686) (lf 729173) (lf 729173)) (node (lf 68727597867123) (lf 9002839851673342902292) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 1597587) (lf 14020088513050675347548) (lf 855774094523088932) (lf 1597587)) (node (lf 1035920284480454790) (lf 1135014319756378152) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1441187619047669808) (lf 1116979577060229150) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925283) (lf 9371864833728054919240) (lf 1925283) (lf 1925283))) (node (node (lf 5033517067) (lf 3522845) (lf 107764085456946) (lf 5033517067)) (node (lf 130303739125925) (lf 1008913531397734458) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906181) (lf 13423181896) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835670185) (lf 680016) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10035244958226898321416) (lf 3408207) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 97318390276241) (lf 7600770206279531741200) (lf 97318390276241) (lf 97318390276241)) (node (lf 53331750395977) (lf 918833285667848244) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194343) (lf 738668409583337486) (lf 16175194343) (lf 16175194343))) (node (node (lf 12550660251) (lf 3187075) (lf 12550660251) (lf 12550660251)) (node (lf 8120639541) (lf 9372080975723843518480) (lf 8120639541) (lf 8120639541)) (node (lf 1007691) (lf 138555109113976) (lf 1007691) (lf 1007691)) (node (lf 139104933028021) (lf 134150351650836) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 10000375941) (lf 14093884494345342271550) (lf 855787294433984550) (lf 10000375941)) (node (lf 57728185999397) (lf 878307492533633076) (lf 57728185999397) (lf 57728185999397)) (node (lf 869299194305118368) (lf 9371756729744811786280) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15638241477) (lf 9298086866831360507980) (lf 15638241477) (lf 15638241477))) (node (node (lf 112709673787531) (lf 3326247) (lf 1071957873766563896) (lf 112709673787531)) (node (lf 8707709974640019669132) (lf 918844288233209928) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772278987) (lf 918844286689706056) (lf 15772278987) (lf 15772278987)) (node (lf 15906726091) (lf 6494001586253917896712) (lf 15906726091) (lf 15906726091))) (node (node (lf 792713258540826760) (lf 3440987) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 133602810945683) (lf 98965710602256) (lf 133602810945683) (lf 133602810945683)) (node (lf 64327135043605) (lf 109963645616186) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913489) (lf 792721505279934484) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 105014166282391) (lf 1597475) (lf 105014166282391) (lf 105014166282391)) (node (lf 34638576115755) (lf 1116987276192055326) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810525) (lf 8855355991966666555450) (lf 1810525) (lf 1810525)) (node (lf 16712130803) (lf 11946688562) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 846774598292095024) (lf 13356032135)) (node (lf 97318121808009) (lf 13690830915) (lf 97318121808009) (lf 97318121808009)) (node (lf 97926681115941660810297348) (lf 7527136365566029725736) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 1135043453861691476) (lf 15638257863) (lf 15638257863))) (node (node (lf 43432789794827) (lf 3506491) (lf 15973449838) (lf 43432789794827)) (node (lf 12819161231) (lf 1008919579315667022) (lf 12819161231) (lf 12819161231)) (node (lf 130306960629901) (lf 1117024660526923888) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057873069) (lf 855758701360300040) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5704425477) (lf 3342691) (lf 5704425477) (lf 5704425477)) (node (lf 64324987297813) (lf 7527109330774125920272) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827033) (lf 138551351017536) (lf 1827033) (lf 1827033)) (node (lf 1085498367919587504) (lf 6789167512429386874900) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 319523) (lf 810737553727979550) (lf 319523) (lf 319523)) (node (lf 139100906021045) (lf 123155906297886) (lf 139100906021045) (lf 139100906021045)) (node (lf 778319) (lf 9372026955618059157562) (lf 778319) (lf 778319)) (node (lf 13872496542763149099064) (lf 127554087092304) (lf 13872496542763149099064) (lf 13872496542763149099064))))) (node (node (node (node (lf 1138821) (lf 17114833147) (lf 6789203550022498926628) (lf 1138821)) (node (lf 6641602578041397330052) (lf 11274616867) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691405471) (lf 9371810767442782191646) (lf 106115691405471) (lf 106115691405471)) (node (lf 106994141370981130044981282) (lf 1116998268757901376) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 756683911430455428) (lf 3522833) (lf 8781695110963702595632) (lf 756683911430455428)) (node (lf 15772000427) (lf 16912769148) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 9150593959243499175976) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915977) (lf 116010289201200) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7600770206283894702214) (lf 3408201) (lf 134155988795496) (lf 7600770206283894702214)) (node (lf 11216124835161333628944) (lf 1135039060579942512) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1071978770998018190) (lf 9150422829054728552500) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1957999) (lf 103363488907276) (lf 1957999) (lf 1957999))) (node (node (lf 1261056277933637652) (lf 3178869) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 6936804533563976614036) (lf 8265060158517142978576) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120901705) (lf 15033172052) (lf 8120901705) (lf 8120901705)) (node (lf 68727597867093) (lf 1098981673104474132) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 2483101701) (lf 1711436585663037532) (lf 134151425392676) (lf 2483101701)) (node (lf 22542605918217) (lf 1409187) (lf 22542605918217) (lf 22542605918217)) (node (lf 175926222979120) (lf 9298167906335885885470) (lf 175926222979120) (lf 175926222979120)) (node (lf 8929278100447367282850) (lf 9150512912042392404040) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624254603) (lf 3473695) (lf 134152364916786) (lf 13624254603)) (node (lf 97318390243469) (lf 900827140743299136) (lf 97318390243469) (lf 97318390243469)) (node (lf 972888033719779464) (lf 15033794656) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9150634525732254580904) (lf 76974940848136) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10035389090457605734408) (lf 3539279) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 132503030833297) (lf 7084306408210998558736) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750395921) (lf 9150512901047276126260) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203773485263) (lf 792711605111881742) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 156132396138508) (lf 3416479) (lf 156132396138508) (lf 156132396138508)) (node (lf 8120639529) (lf 7527028273677414498334) (lf 8120639529) (lf 8120639529)) (node (lf 1810643) (lf 7527136375461634375738) (lf 1810643) (lf 1810643)) (node (lf 9298276040563618513076) (lf 90170691551268) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 13221666949) (lf 1148555360443678942) (lf 1071947978161913894) (lf 13221666949)) (node (lf 57727649128457) (lf 107214463991860) (lf 57727649128457) (lf 57727649128457)) (node (lf 1597507) (lf 112161460944936) (lf 1597507) (lf 1597507)) (node (lf 15906676901) (lf 9372081008709192351820) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552868493) (lf 3309867) (lf 129754720993336) (lf 112711552868493)) (node (lf 16040468651) (lf 1080973874818842696) (lf 16040468651) (lf 16040468651)) (node (lf 59928551710789) (lf 1117002670294368328) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 6789194527430081380360) (lf 16040943787) (lf 16040943787))) (node (node (lf 1204243) (lf 3375457) (lf 1204243) (lf 1204243)) (node (lf 8929061900174174208146) (lf 102264245534736) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 729159) (lf 123157785346106) (lf 729159) (lf 729159)) (node (lf 62129722695729) (lf 87970862989332) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 8191210140627843072142) (lf 878300893047848976) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 94905178124557991190806554) (lf 7379508364282998194206) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 794717) (lf 8265069188806141919290) (lf 794717) (lf 794717)) (node (lf 17114783975) (lf 104466222415934) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 40133315338247) (lf 3178761) (lf 8560118009296671146032) (lf 40133315338247)) (node (lf 128104447385737) (lf 1335380) (lf 128104447385737) (lf 128104447385737)) (node (lf 1026932878649893058) (lf 8855301938875533361192) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15503777959) (lf 9298240000213807661152) (lf 15503777959) (lf 15503777959))) (node (node (lf 87420906365067) (lf 3309887) (lf 107764890763326) (lf 87420906365067)) (node (lf 855780697633505422) (lf 123158389325908) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1062970472097464460) (lf 105565196386356) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091621) (lf 9127460872) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12080816274) (lf 3309929) (lf 12080816274) (lf 12080816274)) (node (lf 101716973740197) (lf 9150422809263519252496) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728711) (lf 131954818023496) (lf 1728711) (lf 1728711)) (node (lf 132506990739632) (lf 846773496901402644) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1368227) (lf 13087522846) (lf 1368227) (lf 1368227)) (node (lf 139101174472877) (lf 139648580960286) (lf 139101174472877) (lf 139101174472877)) (node (lf 1827023) (lf 9150485886046581620800) (lf 1827023) (lf 1827023)) (node (lf 136905641238713) (lf 15973220462) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 1138823) (lf 17114816755) (lf 97867541135396) (lf 1138823)) (node (lf 8412526040113556504708) (lf 864783498371137576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200686117023) (lf 8855355976573503766558) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876163) (lf 9150666030031676768320) (lf 1876163) (lf 1876163))) (node (node (lf 900812294115631238) (lf 3473689) (lf 134152230699056) (lf 900812294115631238)) (node (lf 15772115115) (lf 17046683715) (lf 15772115115) (lf 15772115115)) (node (lf 57729259970569) (lf 9298275998224501112872) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388489) (lf 14161412144) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 44531361898509) (lf 3244363) (lf 44531361898509) (lf 44531361898509)) (node (lf 16174686381) (lf 1144050657881211000) (lf 16174686381) (lf 16174686381)) (node (lf 62127843434573) (lf 864790090139303988) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826572574799) (lf 9395896332) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1269787) (lf 3277175) (lf 1269787) (lf 1269787)) (node (lf 9002857884217955877012) (lf 8855364976076177129488) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711950553) (lf 17046683732) (lf 16711950553) (lf 16711950553)) (node (lf 68727329300565) (lf 9002893894868871446548) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 4630618117) (lf 1139548161054572732) (lf 792724799251415078) (lf 4630618117)) (node (lf 57727649128487) (lf 131954482970736) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115691389105) (lf 9298275992726942973982) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852630117) (lf 1117002666804412488) (lf 7852630117) (lf 7852630117))) (node (node (lf 7453250302387237781643) (lf 3195173) (lf 1044938479991849016) (lf 7453250302387237781643)) (node (lf 130304007577741) (lf 105564055699520) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044953874296242312) (lf 17047060606) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449976939) (lf 720657313366704136) (lf 7449976939) (lf 7449976939))) (node (node (lf 88520417992841) (lf 3473749) (lf 88520417992841) (lf 88520417992841)) (node (lf 132504104607889) (lf 9371702673355143708688) (lf 132504104607889) (lf 132504104607889)) (node (lf 62127843385361) (lf 1135006070466052148) (lf 62127843385361) (lf 62127843385361)) (node (lf 17114718439) (lf 101164599672846) (lf 17114718439) (lf 17114718439))) (node (node (lf 1279072873453092876) (lf 3539325) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 136901614280873) (lf 9371702681051725103134) (lf 136901614280873) (lf 136901614280873)) (node (lf 1826971) (lf 9298023806540972556346) (lf 1826971) (lf 1826971)) (node (lf 1135043461982748852) (lf 91270203179046) (lf 1135043461982748852) (lf 1135043461982748852)))) (node (node (node (lf 2617319431) (lf 9408965512754617893054) (lf 96768432144426) (lf 2617319431)) (node (lf 92919941079177) (lf 12482723875) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630403) (lf 136350717116456) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 8855446074954330406990) (lf 7449944167) (lf 7449944167))) (node (node (lf 7527046280383705464964) (lf 3244337) (lf 1098982775300456510) (lf 7527046280383705464964)) (node (lf 16040583345) (lf 927853686511222860) (lf 16040583345) (lf 16040583345)) (node (lf 44535388872717) (lf 1117005968829251662) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930667) (lf 846777894142672904) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1220629) (lf 3490145) (lf 1220629) (lf 1220629)) (node (lf 31339638579221) (lf 113259361976336) (lf 31339638579221) (lf 31339638579221)) (node (lf 974931) (lf 139650460008506) (lf 974931) (lf 974931)) (node (lf 13577312605488510795824) (lf 1098966279941685268) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 123708011454623) (lf 918841536031588368) (lf 123708011454623) (lf 123708011454623)) (node (lf 9224227824150620029082) (lf 8855247890182446678046) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389369933) (lf 1080966172667183162) (lf 8389369933) (lf 8389369933)) (node (lf 66528440393785) (lf 129754989854828) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 4899020805) (lf 3178765) (lf 882808892869345328) (lf 4899020805)) (node (lf 8560118009301034123428) (lf 15033720928) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1026932878448541828) (lf 8265042157312772997160) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500755017) (lf 9372081019704308629600) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9731956871) (lf 3440961) (lf 13153992772) (lf 9731956871)) (node (lf 1071961176731336846) (lf 139646433132579) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 61028331806795) (lf 12080283700) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104396091565) (lf 639588118269378572) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1237015) (lf 3244397) (lf 1237015) (lf 1237015)) (node (lf 103915996995733) (lf 7600923328666862616592) (lf 103915996995733) (lf 103915996995733)) (node (lf 2023623) (lf 13690896460) (lf 2023623) (lf 2023623)) (node (lf 7986896947) (lf 8560090972305744085012) (lf 7986896947) (lf 7986896947))) (node (node (lf 10773132748219717271556) (lf 900827138461597726) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1135012671898730668) (lf 837756397747126302) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 12986944728738600517712) (lf 8265060184905422045248) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1121531563521802424) (lf 6789149506826970382372) (lf 1121531563521802424) (lf 1121531563521802424))))) (node (node (node (node (lf 1204363) (lf 16846250171) (lf 101166076067876) (lf 1204363)) (node (lf 10847144904496058220550) (lf 107213658685480) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 17114325151) (lf 8855364983772758523934) (lf 17114325151) (lf 17114325151)) (node (lf 1892547) (lf 9372081002112122585152) (lf 1892547) (lf 1892547))) (node (node (lf 5033271307) (lf 3391773) (lf 103366039044146) (lf 5033271307)) (node (lf 97318390292621) (lf 918841538850160698) (lf 97318390292621) (lf 97318390292621)) (node (lf 99135754527527676485877768) (lf 1116991675178090548) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108474212521) (lf 1728700) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 26939175837705) (lf 3391821) (lf 26939175837705) (lf 26939175837705)) (node (lf 12953460881) (lf 86871082516496) (lf 12953460881) (lf 12953460881)) (node (lf 44535523123217) (lf 9298023803242437673012) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203907735787) (lf 792721504877281294) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 483355) (lf 3449251) (lf 483355) (lf 483355)) (node (lf 4362543157) (lf 9371954874934276915216) (lf 4362543157) (lf 4362543157)) (node (lf 761883) (lf 139653010145376) (lf 761883) (lf 761883)) (node (lf 139104933028083) (lf 9003056024455457079316) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 9463472261) (lf 2089087) (lf 801731998506172454) (lf 9463472261)) (node (lf 31339370061861) (lf 12080930868) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115557105825) (lf 6862999535715749363752) (lf 106115557105825) (lf 106115557105825)) (node (lf 7852564517) (lf 9298239987019668127816) (lf 7852564517) (lf 7852564517))) (node (node (lf 1140957189) (lf 3162407) (lf 855785089639366712) (lf 1140957189)) (node (lf 6936768500368374268044) (lf 1135012670153392192) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302214667) (lf 1008908582655885370) (lf 5302214667) (lf 5302214667)) (node (lf 7449960491) (lf 6125057697579801018376) (lf 7449960491) (lf 7449960491))) (node (node (lf 97316510998665) (lf 3424599) (lf 97316510998665) (lf 97316510998665)) (node (lf 11289920815357093109794) (lf 918828891647868944) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 679955) (lf 9298239976024551850036) (lf 679955) (lf 679955)) (node (lf 1974385) (lf 12617629710) (lf 1974385) (lf 1974385))) (node (node (lf 10551960982613777399830) (lf 3441023) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 136351858458792) (lf 918828892587393054) (lf 136351858458792) (lf 136351858458792)) (node (lf 2056395) (lf 8265042167208377647162) (lf 2056395) (lf 2056395)) (node (lf 8121147495) (lf 103365905481776) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 11208302727) (lf 3227907) (lf 1098981674580869162) (lf 11208302727)) (node (lf 101716168335497) (lf 12886237248) (lf 101716168335497) (lf 101716168335497)) (node (lf 46734143692805) (lf 8264979106917989695528) (lf 46734143692805) (lf 46734143692805)) (node (lf 7986864231) (lf 1080987063388209236) (lf 7986864231) (lf 7986864231))) (node (node (lf 1171471) (lf 3522869) (lf 134153036005456) (lf 1171471)) (node (lf 16040419495) (lf 1117004870861127756) (lf 16040419495) (lf 16040419495)) (node (lf 100344237589254090412032012) (lf 139649520484436) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429788193594314408036) (lf 855787292420718600) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 172037) (lf 3195235) (lf 172037) (lf 172037)) (node (lf 64324987412501) (lf 136349106503696) (lf 64324987412501) (lf 64324987412501)) (node (lf 581655) (lf 12885590080) (lf 581655) (lf 581655)) (node (lf 132507192107185) (lf 6789140490831622602772) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 123158188531870) (lf 1116999919636250640) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115557187765) (lf 105563719991326) (lf 106115557187765) (lf 106115557187765)) (node (lf 16980386013) (lf 8855446063959214129210) (lf 16980386013) (lf 16980386013)) (node (lf 13872496543863466164280) (lf 12751994942) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 4899282953) (lf 3211535) (lf 12617908272) (lf 4899282953)) (node (lf 8560118009301034107016) (lf 16107462768) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5302181895) (lf 8855355982071061905448) (lf 5302181895) (lf 5302181895)) (node (lf 66528037642281) (lf 14161084424) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13892722831) (lf 3547567) (lf 1071984262045827152) (lf 13892722831)) (node (lf 62126769446953) (lf 1080987068958376032) (lf 62126769446953) (lf 62126769446953)) (node (lf 100948774286038799349235726) (lf 138550545711156) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307497500845) (lf 666609716033650700) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671546515) (lf 3244399) (lf 10671546515) (lf 10671546515)) (node (lf 103916265447589) (lf 9371810759746200797200) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 138552156323916) (lf 1777753) (lf 1777753)) (node (lf 16577880243) (lf 7231952420594004721684) (lf 16577880243) (lf 16577880243))) (node (node (lf 10773348927598900822020) (lf 1008913529518686238) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 35738356244511) (lf 9371783745845017919518) (lf 35738356244511) (lf 35738356244511)) (node (lf 123709958095064) (lf 9371864829330008408128) (lf 123709958095064) (lf 123709958095064)) (node (lf 2056315) (lf 846770199440212004) (lf 2056315) (lf 2056315)))))) (node (node (node (node (node (lf 90119) (lf 8523833459) (lf 792723699739787300) (lf 90119)) (node (lf 125906229469349) (lf 1135014319085289502) (lf 125906229469349) (lf 125906229469349)) (node (lf 1432213955031851066) (lf 8855301933377975222302) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 843877) (lf 9371873836529263165504) (lf 843877) (lf 843877))) (node (node (lf 110510650499205) (lf 3408145) (lf 1071953475720052784) (lf 110510650499205)) (node (lf 10994736881380117200906) (lf 16643981379) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13893165191) (lf 9298086847040151207976) (lf 13893165191) (lf 13893165191)) (node (lf 108807751456828358694338600) (lf 9395920908) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 113810124955783) (lf 3293509) (lf 16375513168) (lf 113810124955783)) (node (lf 1369155862660448272) (lf 1144037463741677664) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1071978770998051014) (lf 837768492375031860) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9298240007368015970476) (lf 846773496364531724) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3825377289) (lf 3457393) (lf 3825377289) (lf 3825377289)) (node (lf 134702591025301) (lf 8855337954478412857360) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288969) (lf 136353267253326) (lf 6510288969) (lf 6510288969)) (node (lf 66528306159701) (lf 101165002326036) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 7158066364012550996100) (lf 1711436586065756268) (lf 1044925280483409956) (lf 7158066364012550996100)) (node (lf 1384489) (lf 98967590559796) (lf 1384489) (lf 1384489)) (node (lf 175926223028280) (lf 1134993975838146590) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990851) (lf 927851480038883400) (lf 1990851) (lf 1990851))) (node (node (lf 9597722763) (lf 3359007) (lf 1044932977064804402) (lf 9597722763)) (node (lf 103915460059277) (lf 1080971125435793466) (lf 103915460059277) (lf 103915460059277)) (node (lf 128106595131529) (lf 13691617356) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579048063176) (lf 1826896) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10035389073414974177288) (lf 3440975) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 132503030833321) (lf 9150296708473952649232) (lf 132503030833321) (lf 132503030833321)) (node (lf 62127843418185) (lf 9150503893848021368884) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735759) (lf 846767998940528654) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12550627475) (lf 3219847) (lf 12550627475) (lf 12550627475)) (node (lf 4362543145) (lf 6641584558137745408030) (lf 4362543145) (lf 4362543145)) (node (lf 614427) (lf 139654620758136) (lf 614427) (lf 614427)) (node (lf 136905641205941) (lf 792723705108496420) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 11074117765) (lf 115457101795695841518534718) (lf 103365233737766) (lf 11074117765)) (node (lf 57727112224777) (lf 900827139937992756) (lf 57727112224777) (lf 57727112224777)) (node (lf 869299194305052832) (lf 102265856147496) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15638241445) (lf 8855446073854818779212) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552835723) (lf 3162411) (lf 12348686392) (lf 112711552835723)) (node (lf 8707709976289488437388) (lf 927851487487967304) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893197963) (lf 109962706190408) (lf 13893197963) (lf 13893197963)) (node (lf 15906726059) (lf 6789149491433807593480) (lf 15906726059) (lf 15906726059))) (node (node (lf 792721505079378060) (lf 3490139) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 837768498751226002) (lf 6862999522521609830416) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 102762974726248130400632900) (lf 112162668904506) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913457) (lf 828750302298963988) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 8191075032088930599054) (lf 136352529055779) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11585104751532957909018) (lf 98966650126366) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321749) (lf 9150503897146556252218) (lf 6510321749) (lf 6510321749)) (node (lf 17114800375) (lf 103366442352696) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 97868346441776) (lf 7305658333200028598407)) (node (lf 128104984289445) (lf 13691805772) (lf 128104984289445) (lf 128104984289445)) (node (lf 97926681115943859833552900) (lf 7600923341861002149928) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 1144050653250650196) (lf 15638257831) (lf 15638257831))) (node (node (lf 43432789794823) (lf 3162431) (lf 16376103028) (lf 43432789794823)) (node (lf 16040583335) (lf 1135020366734786638) (lf 16040583335) (lf 16040583335)) (node (lf 1062970472097464516) (lf 1144046258291196016) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127639757) (lf 8560145008904202862600) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5704687637) (lf 3178857) (lf 5704687637) (lf 5704687637)) (node (lf 11363716797751741530132) (lf 7600896307069098344464) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1777863) (lf 139650862661696) (lf 1777863) (lf 1777863)) (node (lf 1085498367919587504) (lf 93468420816916) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 352291) (lf 10603487262) (lf 352291) (lf 352291)) (node (lf 139100906021037) (lf 131951999451166) (lf 139100906021037) (lf 139100906021037)) (node (lf 1040479) (lf 9298276008120105762874) (lf 1040479) (lf 1040479)) (node (lf 136905775554793) (lf 1310800) (lf 136905775554793) (lf 136905775554793))))) (node (node (node (node (lf 1204357) (lf 16980599027) (lf 846774597486788644) (lf 1204357)) (node (lf 8412526040113757855906) (lf 11275624488) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 140200686117051) (lf 900806792530427934) (lf 140200686117051) (lf 140200686117051)) (node (lf 1892581) (lf 1135012667535818816) (lf 1892581) (lf 1892581))) (node (node (lf 900799099506311300) (lf 3375385) (lf 127555160834096) (lf 900799099506311300)) (node (lf 102815948431499) (lf 16913031292) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729259986953) (lf 9150666016837537234984) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915945) (lf 127554087092307) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1187857) (lf 3424585) (lf 134156257230956) (lf 1187857)) (node (lf 11879686313) (lf 1144046255204073507) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092016033906830) (lf 9371783757939645825076) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574827) (lf 12617613324) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10330573028832359645192) (lf 3228021) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 9002857885867424759972) (lf 8855355968876922372112) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 729161) (lf 16107044948) (lf 729161) (lf 729161)) (node (lf 68727597867061) (lf 12617678868) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 4630585349) (lf 139104664527069) (lf 846770199574429734) (lf 4630585349)) (node (lf 57727112241189) (lf 1597612) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691421881) (lf 9371954882630858309662) (lf 106115691421881) (lf 106115691421881)) (node (lf 7315726437) (lf 9298086864632337252424) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476787339) (lf 3490079) (lf 855787295641944120) (lf 11476787339)) (node (lf 130304007577765) (lf 918839888039215168) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044945627757707400) (lf 16107536496) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9150666052579047833768) (lf 720654014831771656) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 79724190736521) (lf 3375445) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751733905) (lf 756683907872915472) (lf 106114751733905) (lf 106114751733905)) (node (lf 62127843418129) (lf 1008905279020630068) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718443) (lf 96766553096206) (lf 17114718443) (lf 17114718443))) (node (node (lf 1279072873453092876) (lf 3441021) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 11511308769138242388008) (lf 756691604454309918) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1810635) (lf 7600923351756606799930) (lf 1810635) (lf 1810635)) (node (lf 1135043461982863540) (lf 11007164452) (lf 1135043461982863540) (lf 1135043461982863540)))) (node (node (node (lf 13221798021) (lf 1148555360443547838) (lf 127554489745446) (lf 13221798021)) (node (lf 57728185999369) (lf 1116999922052169780) (lf 57728185999369) (lf 57728185999369)) (node (lf 565315) (lf 11274977320) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 1080977167783460942) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552835717) (lf 3326251) (lf 134152767569976) (lf 112711552835717)) (node (lf 11879637135) (lf 1117002671837872200) (lf 11879637135) (lf 11879637135)) (node (lf 42336231399437) (lf 1144024268058640456) (lf 42336231399437) (lf 42336231399437)) (node (lf 15772246187) (lf 846773496096096264) (lf 15772246187) (lf 15772246187))) (node (node (lf 3422724115) (lf 3408225) (lf 3422724115) (lf 3422724115)) (node (lf 1089973376418857106) (lf 105562780467216) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 974937) (lf 131953878499386) (lf 974937) (lf 974937)) (node (lf 62129722499121) (lf 1044923084413141012) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 8191210140077751713934) (lf 10939924496) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 138001260109995) (lf 7527082316872943042590) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241820749) (lf 8855364999165921312826) (lf 6241820749) (lf 6241820749)) (node (lf 1144050661371822310) (lf 107764757299268) (lf 1144050661371822310) (lf 1144050661371822310)))) (node (node (node (lf 2751537159) (lf 3211529) (lf 8707691961886615994416) (lf 2751537159)) (node (lf 128104984289417) (lf 688195) (lf 128104984289417) (lf 128104984289417)) (node (lf 918844288368394372) (lf 9298023796645367906344) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1908841) (lf 9372026976508780085344) (lf 1908841) (lf 1908841))) (node (node (lf 9731956875) (lf 3350935) (lf 1044939574134571070) (lf 9731956875)) (node (lf 1071961176731369638) (lf 131954482479188) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8707854107422429315212) (lf 109963242962996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057823949) (lf 127552476479496) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 98966046916740) (lf 3342697) (lf 98966046916740) (lf 98966046916740)) (node (lf 101716973740181) (lf 9297996761853464100880) (lf 101716973740181) (lf 101716973740181)) (node (lf 2023635) (lf 136352864600136) (lf 2023635) (lf 2023635)) (node (lf 1990771) (lf 96766955749396) (lf 1990771) (lf 1990771))) (node (node (lf 1400995) (lf 837756396002107422) (lf 1400995) (lf 1400995)) (node (lf 139100905971885) (lf 7084387480700872769566) (lf 139100905971885) (lf 139100905971885)) (node (lf 2089183) (lf 9298059838636526469184) (lf 2089183) (lf 2089183)) (node (lf 136904835801273) (lf 16375873652) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 1204359) (lf 17114816747) (lf 846777896021721124) (lf 1204359)) (node (lf 1324080283297005574) (lf 878307491728326696) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 12819325087) (lf 9150503881753393463326) (lf 12819325087) (lf 12819325087)) (node (lf 1876131) (lf 9298239982621621616704) (lf 1876131) (lf 1876131))) (node (node (lf 900812294115631236) (lf 3490073) (lf 846777896961245234) (lf 900812294115631236)) (node (lf 8633913990596238000266) (lf 17047249022) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729796874249) (lf 9372080988917983051816) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789388457) (lf 14161477688) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 26939175854089) (lf 3293515) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953460905) (lf 1144052856904466556) (lf 12953460905) (lf 12953460905)) (node (lf 44535523155985) (lf 8265006135112823734324) (lf 44535523155985) (lf 44535523155985)) (node (lf 69826438324303) (lf 129751768203276) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 253979) (lf 3375481) (lf 253979) (lf 253979)) (node (lf 9002857885867424645268) (lf 8855446040869469945872) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16711885001) (lf 131956428636256) (lf 16711885001) (lf 16711885001)) (node (lf 68727329169461) (lf 107762072190996) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 2483200005) (lf 1139548160517701820) (lf 8560081975002093977638) (lf 2483200005)) (node (lf 31338833174537) (lf 136352529481848) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115691389089) (lf 9372080983420424912926) (lf 106115691389089) (lf 106115691389089)) (node (lf 7315693637) (lf 1135017065582329928) (lf 7315693637) (lf 7315693637))) (node (node (lf 1155085) (lf 3227941) (lf 1062952878501363768) (lf 1155085)) (node (lf 103915460010125) (lf 107215269298240) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663051) (lf 900822191598796858) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 81372987424776) (lf 7315742795) (lf 7315742795))) (node (node (lf 97316511015049) (lf 3490133) (lf 97316511015049) (lf 97316511015049)) (node (lf 8855301943827363070096) (lf 11543904272) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 62128917192721) (lf 1144013269855010868) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911055) (lf 103363623125006) (lf 16040911055) (lf 16040911055))) (node (node (lf 156136825323532) (lf 3359103) (lf 156136825323532) (lf 156136825323532)) (node (lf 136902151184553) (lf 810742501530304542) (lf 136902151184553) (lf 136902151184553)) (node (lf 1728715) (lf 9371810782835944980538) (lf 1728715) (lf 1728715)) (node (lf 2023543) (lf 11141382182) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617368583) (lf 3162371) (lf 846777896424374314) (lf 2617368583)) (node (lf 128104447402149) (lf 12483584058) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663171) (lf 138549740404776) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 9298167932724164952142) (lf 7986815079) (lf 7986815079))) (node (node (lf 918828891648401546) (lf 3309873) (lf 12752224318) (lf 918828891648401546)) (node (lf 16040468623) (lf 112161125466188) (lf 16040468623) (lf 16040468623)) (node (lf 59928820162573) (lf 123156845822036) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792478797) (lf 8560117987306438590472) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 172051) (lf 3514795) (lf 172051) (lf 172051)) (node (lf 64325255864371) (lf 9664364560) (lf 64325255864371) (lf 64325255864371)) (node (lf 679959) (lf 109964048269376) (lf 679959) (lf 679959)) (node (lf 13577312605488242360368) (lf 10738630676) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 123708011454609) (lf 107212048072720) (lf 123708011454609) (lf 123708011454609)) (node (lf 9224227824150619963546) (lf 9150395795362336374814) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 761933) (lf 1116994970223018042) (lf 761933) (lf 761933)) (node (lf 66528440295481) (lf 130854501482606) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 2751602697) (lf 3244301) (lf 103365904826416) (lf 2751602697)) (node (lf 8560081976655523119240) (lf 15033172035) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1630279) (lf 9150485872852442087464) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 9298276037806919712880) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 113809185431687) (lf 3473729) (lf 127556503011396) (lf 113809185431687)) (node (lf 1071961176328683662) (lf 139648916504660) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 61028331806735) (lf 123157382692916) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057627309) (lf 78074720927756) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 188435) (lf 3309933) (lf 188435) (lf 188435)) (node (lf 99517816152213) (lf 8265006115321614434320) (lf 99517816152213) (lf 99517816152213)) (node (lf 1630359) (lf 123158993305676) (lf 1630359) (lf 1630359)) (node (lf 16577896691) (lf 9002812830075578630164) (lf 16577896691) (lf 16577896691))) (node (node (lf 10773348927599102173218) (lf 918841536971112478) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1135011022429913260) (lf 8855274911780210950174) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 12986944728738600517712) (lf 8855355995265201438784) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9187586568371679461560) (lf 747687703466000420) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 1335435) (lf 9372081034555501134010) (lf 103365099520036) (lf 1335435)) (node (lf 11342766215) (lf 1008913530189774888) (lf 11342766215) (lf 11342766215)) (node (lf 1144019871287689374) (lf 9150512888952648220702) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1892515) (lf 7600977402648716738632) (lf 1892515) (lf 1892515))) (node (node (lf 1812062219) (lf 3440925) (lf 1044938479589195826) (lf 1812062219)) (node (lf 130304007577771) (lf 102265520816186) (lf 130304007577771) (lf 130304007577771)) (node (lf 99135754527527676485861384) (lf 1144013272942362676) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803273) (lf 1540191) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 44531361882121) (lf 3457357) (lf 44531361882121) (lf 44531361882121)) (node (lf 16174817457) (lf 6862900443329807499280) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192783) (lf 900818887158333492) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194347) (lf 87970460336142) (lf 16175194347) (lf 16175194347))) (node (node (lf 3959676955) (lf 3473785) (lf 3959676955) (lf 3959676955)) (node (lf 66524816023605) (lf 9372026932528314974224) (lf 66524816023605) (lf 66524816023605)) (node (lf 680011) (lf 136355548954736) (lf 680011) (lf 680011)) (node (lf 136905641320629) (lf 127553281785876) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 10000343173) (lf 14093884496544902529118) (lf 846777896155938854) (lf 10000343173)) (node (lf 26940786647049) (lf 12080144436) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115288670369) (lf 7084360464600666636328) (lf 106115288670369) (lf 106115288670369)) (node (lf 6778560549) (lf 9298276015816687157320) (lf 6778560549) (lf 6778560549))) (node (node (lf 5167521805) (lf 3211559) (lf 104465953177656) (lf 5167521805)) (node (lf 8707709976289488486564) (lf 1135014321366990912) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 99740291179273090748661770) (lf 1080966176693944378) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7181262891) (lf 6493992579054663139336) (lf 7181262891) (lf 7181262891))) (node (node (lf 97317584773261) (lf 3490135) (lf 97317584773261) (lf 97317584773261)) (node (lf 11289920812058490978322) (lf 927836090902626320) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1728707) (lf 9372026952319524274228) (lf 1728707) (lf 1728707)) (node (lf 62129856946281) (lf 1062927584633421838) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10551960982613777399822) (lf 3473791) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 136352328261800) (lf 94568603877406) (lf 136352328261800) (lf 136352328261800)) (node (lf 1663131) (lf 8855337977568157040698) (lf 1663131) (lf 1663131)) (node (lf 8523800691) (lf 11812470832) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 12617859114) (lf 13355786375)) (node (lf 128105521160359) (lf 13087801408) (lf 128105521160359) (lf 128105521160359)) (node (lf 55531042086981) (lf 9150422822457658785832) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927719) (lf 1117015860944044116) (lf 7449927719) (lf 7449927719))) (node (node (lf 43431850270731) (lf 3178809) (lf 1540176) (lf 43431850270731)) (node (lf 12819193999) (lf 1135019269370642508) (lf 12819193999) (lf 12819193999)) (node (lf 100344827939109294114947084) (lf 1080987067414872160) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429734148749317144652) (lf 103363220471816) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 434197) (lf 3228003) (lf 434197) (lf 434197)) (node (lf 31339638464533) (lf 138548129792016) (lf 31339638464533) (lf 31339638464533)) (node (lf 974871) (lf 123158187999296) (lf 974871) (lf 974871)) (node (lf 132507192074417) (lf 846766899831537684) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1008911880453079184) (lf 1135014318145765392) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115557187757) (lf 109961766567966) (lf 106115557187757) (lf 106115557187757)) (node (lf 16980353229) (lf 9150593969139103825978) (lf 16980353229) (lf 16980353229)) (node (lf 13872496543863466033208) (lf 107762877595716) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 79791760605864921497911300) (lf 3244303) (lf 855780691592855600) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 16107044931) (lf 1400875) (lf 1400875)) (node (lf 13893181639) (lf 9150503887250951602216) (lf 13893181639) (lf 13893181639)) (node (lf 62129453998121) (lf 87970326142988) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10671480971) (lf 3178821) (lf 15570108496) (lf 10671480971)) (node (lf 62125695639569) (lf 1117015865977405536) (lf 62125695639569) (lf 62125695639569)) (node (lf 100949364644900102929465358) (lf 139650057355316) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127393965) (lf 81373255860236) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671546503) (lf 3285391) (lf 10671546503) (lf 10671546503)) (node (lf 103916265447573) (lf 7527172381168909221904) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510288981) (lf 139651667968076) (lf 6510288981) (lf 6510288981)) (node (lf 16846315699) (lf 828743700665794580) (lf 16846315699) (lf 16846315699))) (node (node (lf 99517413531813) (lf 1080971123556745246) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823350956091) (lf 7379562407478526738462) (lf 69823350956091) (lf 69823350956091)) (node (lf 1013431976714764448) (lf 8265069192104676802624) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8523849851) (lf 765702101975515172) (lf 8523849851) (lf 8523849851)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8523833451) (lf 8560081973902582349860) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 1144021518340046878) (lf 99517413499013) (lf 99517413499013)) (node (lf 1432213954964701214) (lf 9150449838557864919070) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 876645) (lf 1008911876090396736) (lf 876645) (lf 876645))) (node (node (lf 110512261111941) (lf 3440913) (lf 11811815472) (lf 110512261111941)) (node (lf 12550774955) (lf 16644595832) (lf 12550774955) (lf 12550774955)) (node (lf 8486430125394151096454) (lf 1080956277062533160) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803303) (lf 116009215361044) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13892706439) (lf 3342661) (lf 8781713156148537688168) (lf 13892706439)) (node (lf 1369155863667154960) (lf 1117024662070427760) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 999912930287337614) (lf 8264979113515059462196) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9298226494919463764140) (lf 96766418878476) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1261038683465875464) (lf 3482023) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 134702859460757) (lf 9150485859658302554128) (lf 134702859460757) (lf 134702859460757)) (node (lf 8120967257) (lf 138552290541646) (lf 8120967257) (lf 8120967257)) (node (lf 68727329415253) (lf 855787293226024980) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 872488965) (lf 1711436586065756252) (lf 11006509092) (lf 872488965)) (node (lf 26940786663461) (lf 107214464712756) (lf 26940786663461) (lf 26940786663461)) (node (lf 175926223028272) (lf 1144001175227105310) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990819) (lf 8265069196502723313736) (lf 1990819) (lf 1990819))) (node (node (lf 10403029131) (lf 3408159) (lf 11946033202) (lf 10403029131)) (node (lf 130303739125901) (lf 1135014320964337722) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906121) (lf 13825835086) (lf 128107668906121) (lf 128107668906121)) (node (lf 9150666052579048063144) (lf 15570108499) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10035389090457605750796) (lf 3457359) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 106114751766673) (lf 9371657637358869921808) (lf 106114751766673) (lf 106114751766673)) (node (lf 44535388905489) (lf 9298077846437966217268) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114734831) (lf 765690007347609614) (lf 17114734831) (lf 17114734831))) (node (node (lf 12550627467) (lf 3375485) (lf 12550627467) (lf 12550627467)) (node (lf 66524816023593) (lf 92369580261406) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007643) (lf 139654889193596) (lf 1007643) (lf 1007643)) (node (lf 139104664461493) (lf 801730904363253796) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 13221601413) (lf 140204578824383) (lf 12617826342) (lf 13221601413)) (node (lf 31339370061833) (lf 918841538447507508) (lf 31339370061833) (lf 31339370061833)) (node (lf 869299194036617376) (lf 105564391079976) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16443613413) (lf 9298167931624653324364) (lf 16443613413) (lf 16443613413))) (node (node (lf 95117487743109) (lf 3195179) (lf 8707908139066776682552) (lf 95117487743109)) (node (lf 11879669927) (lf 109964249694280) (lf 11879669927) (lf 11879669927)) (node (lf 8634004080183119200394) (lf 1008916279237279816) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846282987) (lf 8560036922513145774088) (lf 16846282987) (lf 16846282987))) (node (node (lf 792721505079378056) (lf 3539291) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1089973376486105250) (lf 8264952072126085890064) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 102762089264516544363790356) (lf 113262180548666) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856716849) (lf 103364831641620) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 8191210140627843104918) (lf 878288798419763216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11585104751532957843482) (lf 6862999530218191224862) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510321741) (lf 9371864826031473524794) (lf 6510321741) (lf 6510321741)) (node (lf 16712130791) (lf 1044936279357980728) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1122313) (lf 3514795) (lf 846777896827027504) (lf 1122313)) (node (lf 101716168319113) (lf 13826023502) (lf 101716168319113) (lf 101716168319113)) (node (lf 125907840344261) (lf 864783493069537320) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911047) (lf 1144052852273938516) (lf 16040911047) (lf 16040911047))) (node (node (lf 9961376916589078724614) (lf 3211583) (lf 882809985938522174) (lf 9961376916589078724614)) (node (lf 16040386703) (lf 123151745450019) (lf 16040386703) (lf 16040386703)) (node (lf 990904631520952460) (lf 1144050656337707128) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104127639725) (lf 104462731952136) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 98966046916740) (lf 3211625) (lf 98966046916740) (lf 98966046916740)) (node (lf 11363716797751741415444) (lf 8264979093723850162192) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 2023641) (lf 13422461000) (lf 2023641) (lf 2023641)) (node (lf 132507124990128) (lf 6567833605142233874452) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 417827) (lf 10940039198) (lf 417827) (lf 417827)) (node (lf 106115557138605) (lf 136350046027806) (lf 106115557138605) (lf 106115557138605)) (node (lf 778271) (lf 9372062984415078187066) (lf 778271) (lf 778271)) (node (lf 136905775554745) (lf 15570567272) (lf 136905775554745) (lf 136905775554745))))) (node (node (node (node (lf 1335429) (lf 16980599019) (lf 801730898994544676) (lf 1335429)) (node (lf 8412490009117514285188) (lf 11274838056) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575583) (lf 9150485867354883948574) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 1144019866924777536) (lf 1925349) (lf 1925349))) (node (node (lf 7379454313395251101828) (lf 3408153) (lf 8781713125362212110384) (lf 7379454313395251101828)) (node (lf 129205167038635) (lf 17046683683) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874309) (lf 9298239969427482083368) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608430249) (lf 1310803) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9346855575561) (lf 3457353) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953460909) (lf 1144046259834699888) (lf 12953460909) (lf 12953460909)) (node (lf 44535523156041) (lf 7379562419573154644020) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826572574823) (lf 882782498147827724) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1261056277933637640) (lf 3277173) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 9002857885867424759956) (lf 9371864802941729341456) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 991321) (lf 16643981396) (lf 991321) (lf 991321)) (node (lf 66528306045013) (lf 104463537258516) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 1409392645) (lf 1139548161054703836) (lf 6789194543922755797030) (lf 1409392645)) (node (lf 31339370061863) (lf 112163273670732) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115691421873) (lf 9150666011339979096094) (lf 106115691421873) (lf 106115691421873)) (node (lf 7047258181) (lf 1008916274136907848) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624270987) (lf 3522847) (lf 882808893406216248) (lf 13624270987)) (node (lf 103915728511117) (lf 918841539252813888) (lf 103915728511117) (lf 103915728511117)) (node (lf 8560262138234951729288) (lf 16644407416) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150666052578913616040) (lf 846754804398145544) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 88520417992845) (lf 3391829) (lf 88520417992845) (lf 88520417992845)) (node (lf 132504104607913) (lf 8855193839290336739344) (lf 132504104607913) (lf 132504104607913)) (node (lf 62128917192777) (lf 1080962874132299828) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943823) (lf 846774596010393614) (lf 16040943823) (lf 16040943823))) (node (node (lf 156136825372692) (lf 3473789) (lf 156136825372692) (lf 156136825372692)) (node (lf 106115288703145) (lf 8855193846986918133790) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056413) (lf 864793388674187322) (lf 2056413) (lf 2056413)) (node (lf 1117027414004498612) (lf 801732003874881574) (lf 1117027414004498612) (lf 1117027414004498612)))) (node (node (node (lf 1105927) (lf 1148555359906676926) (lf 846773498377797674) (lf 1105927)) (node (lf 97318121824421) (lf 1135014320561684532) (lf 97318121824421) (lf 97318121824421)) (node (lf 614467) (lf 123156577386536) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 1135020364117213262) (lf 16443547813) (lf 16443547813))) (node (node (lf 774698310208405636) (lf 3178801) (lf 882809993186279486) (lf 774698310208405636)) (node (lf 16040468647) (lf 1135017070347386952) (lf 16040468647) (lf 16040468647)) (node (lf 59928551710733) (lf 927853684967718988) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224444023324234301610) (lf 8560081958509419560968) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013707411) (lf 3440993) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 109960827043856) (lf 1482805) (lf 1482805)) (node (lf 729111) (lf 136351925076026) (lf 729111) (lf 729111)) (node (lf 62129454063665) (lf 1062937482922655764) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 106113677910161) (lf 13087408144) (lf 106113677910161) (lf 106113677910161)) (node (lf 7010609527555859234970) (lf 810734799982854174) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8389369941) (lf 9298086856935755857978) (lf 8389369941) (lf 8389369941)) (node (lf 2039929) (lf 12617777232) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4899020807) (lf 3227913) (lf 101166881374256) (lf 4899020807)) (node (lf 128105521160329) (lf 1597524) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412634141899923931268) (lf 9371810772940340330536) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642343) (lf 9298276029010826690656) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 113809185431691) (lf 3375425) (lf 12751339582) (lf 113809185431691)) (node (lf 1071953479747289230) (lf 136352529055828) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1062970472097415308) (lf 112162266251316) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507057823917) (lf 720654015100207116) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 98966046916740) (lf 3178861) (lf 98966046916740) (lf 98966046916740)) (node (lf 134702591025331) (lf 9371783738148436525072) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728663) (lf 138551887888456) (lf 1728663) (lf 1728663)) (node (lf 8255348851) (lf 6789203541226405904404) (lf 8255348851) (lf 8255348851))) (node (node (lf 1466531) (lf 878304192522305566) (lf 1466531) (lf 1466531)) (node (lf 864795044787683500) (lf 7379535385880762466334) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1826975) (lf 9371846814931498893376) (lf 1826975) (lf 1826975)) (node (lf 1121531563521933528) (lf 6494001601647080685604) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 1335431) (lf 17114816699) (lf 8560118002699601379364) (lf 1335431)) (node (lf 1324114368224616482) (lf 900827139132686376) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 17114325179) (lf 9298077834343338311710) (lf 17114325179) (lf 17114325179)) (node (lf 1925351) (lf 9298276011418640646208) (lf 1925351) (lf 1925351))) (node (node (lf 1006739467) (lf 3522841) (lf 9002839868166017318962) (lf 1006739467)) (node (lf 97318390292645) (lf 864793393975787578) (lf 97318390292645) (lf 97318390292645)) (node (lf 99135754527527676485877828) (lf 12081004596) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835899593) (lf 12617146448) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 44531361898505) (lf 3342667) (lf 44531361898505) (lf 44531361898505)) (node (lf 11879653521) (lf 774706006990241808) (lf 11879653521) (lf 11879653521)) (node (lf 53331750412361) (lf 8855301945472603127860) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438291535) (lf 846758103335731214) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 221203) (lf 3408249) (lf 221203) (lf 221203)) (node (lf 1515577) (lf 9150593946049359642640) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 136354475212896) (lf 761931) (lf 761931)) (node (lf 112434676557187077582389300) (lf 1044916484390387732) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 4630683653) (lf 9335178535360133824700) (lf 96768163708966) (lf 4630683653)) (node (lf 57728185999399) (lf 138551552737404) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115557171377) (lf 11544100904) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315693605) (lf 1144024264971288648) (lf 7315693605) (lf 7315693605))) (node (node (lf 1140957195) (lf 3309861) (lf 1098981675520393272) (lf 1140957195)) (node (lf 130303739076749) (lf 1008913531800387648) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302231115) (lf 918836590108311610) (lf 5302231115) (lf 5302231115)) (node (lf 7315742763) (lf 103364831543304) (lf 7315742763) (lf 7315742763))) (node (node (lf 97317584773263) (lf 3539285) (lf 97317584773263) (lf 97317584773263)) (node (lf 1466419) (lf 837764098355052560) (lf 1466419) (lf 1466419)) (node (lf 696403) (lf 8855446060660679245876) (lf 696403) (lf 696403)) (node (lf 17114718415) (lf 1062952875682791438) (lf 17114718415) (lf 17114718415))) (node (node (lf 1302559) (lf 3383707) (lf 1302559) (lf 1302559)) (node (lf 105565532881064) (lf 11544018974) (lf 105565532881064) (lf 105565532881064)) (node (lf 2056403) (lf 7600959380553625829434) (lf 2056403) (lf 2056403)) (node (lf 8121147507) (lf 11409817642) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 101166478721066) (lf 9597689991)) (node (lf 97318121824393) (lf 12482797626) (lf 97318121824393) (lf 97318121824393)) (node (lf 1613893) (lf 139649252048936) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 9298239990318203011150) (lf 7047274567) (lf 7047274567))) (node (node (lf 918828891447050372) (lf 3162419) (lf 13154877508) (lf 918828891447050372)) (node (lf 12819194023) (lf 112163272949836) (lf 12819194023) (lf 12819194023)) (node (lf 59928551661581) (lf 131952938975316) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 9002839845076273135624) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5704425491) (lf 3539297) (lf 5704425491) (lf 5704425491)) (node (lf 29140480991253) (lf 123154966773776) (lf 29140480991253) (lf 29140480991253)) (node (lf 778263) (lf 112163071557696) (lf 778263) (lf 778263)) (node (lf 13577312604388730732592) (lf 6493992585651732906004) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 105563922088080) (lf 1008913528579162128) (lf 105563922088080) (lf 105563922088080)) (node (lf 9224218816401005428890) (lf 9297969747952281223198) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1024093) (lf 1135009369000935482) (lf 1024093) (lf 1024093)) (node (lf 66528306077753) (lf 134153036365940) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 4899086345) (lf 3293453) (lf 1062952877964492848) (lf 4899086345)) (node (lf 8560118005452542083208) (lf 15033983072) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5302198343) (lf 9298059825442386935848) (lf 5302198343) (lf 5302198343)) (node (lf 62129454227529) (lf 630578720192692232) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10671497359) (lf 3506497) (lf 129755526299716) (lf 10671497359)) (node (lf 1450033) (lf 139646433132611) (lf 1450033) (lf 1450033)) (node (lf 61028197556239) (lf 131953475846196) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127590605) (lf 720657313635139596) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 253975) (lf 3342701) (lf 253975) (lf 253975)) (node (lf 134702322573477) (lf 8855301925681393827856) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023575) (lf 131955086458956) (lf 2023575) (lf 2023575)) (node (lf 16846332147) (lf 97866467393556) (lf 16846332147) (lf 16846332147))) (node (node (lf 10773348921001831055364) (lf 89620801552414) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1135012671898681516) (lf 9150422816960100646942) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1585320401457348696) (lf 9150503900445091135552) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1121531562716496056) (lf 8560036937906308562980) (lf 1121531562716496056) (lf 1121531562716496056))))) (node (node (node (node (lf 1597579) (lf 2072701) (lf 1098981674178215972) (lf 1597579)) (node (lf 15503532199) (lf 1080971124227833896) (lf 15503532199) (lf 15503532199)) (node (lf 1581121) (lf 9298086841542593069086) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 8265060189303468556360) (lf 1990891) (lf 1990891))) (node (node (lf 2885804043) (lf 3473693) (lf 1098981675117740082) (lf 2885804043)) (node (lf 103915460059301) (lf 107214866645050) (lf 103915460059301) (lf 103915460059301)) (node (lf 128106595147973) (lf 12483657786) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803241) (lf 1827004) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 44533509398541) (lf 3490125) (lf 44533509398541) (lf 44533509398541)) (node (lf 16174686353) (lf 7379409277394614468624) (lf 16174686353) (lf 16174686353)) (node (lf 53331750412305) (lf 9150485879449511854132) (lf 53331750412305) (lf 53331750412305)) (node (lf 140203907735783) (lf 10738581518) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671579283) (lf 3506553) (lf 10671579283) (lf 10671579283)) (node (lf 3825639465) (lf 9298275985030361579536) (lf 3825639465) (lf 3825639465)) (node (lf 1007699) (lf 138554572243056) (lf 1007699) (lf 1007699)) (node (lf 139104664576181) (lf 129752305074196) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 11074084997) (lf 14093884496544902398014) (lf 8560118003799113007142) (lf 11074084997)) (node (lf 57727649128485) (lf 13087703092) (lf 57727649128485) (lf 57727649128485)) (node (lf 7121298999747529801888) (lf 810740297540993064) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15906709733) (lf 8265069198701746569292) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887797105876965343236) (lf 3227943) (lf 1044936275599687736) (lf 9887797105876965343236)) (node (lf 8707655931444491223180) (lf 1144019869408149568) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893214411) (lf 1116994973712973882) (lf 13893214411) (lf 13893214411)) (node (lf 16040960235) (lf 8560027915313891016712) (lf 16040960235) (lf 16040960235))) (node (node (lf 97317584773257) (lf 3359067) (lf 97317584773257) (lf 97317584773257)) (node (lf 102816485367955) (lf 1080958478233501712) (lf 102816485367955) (lf 102816485367955)) (node (lf 1990867) (lf 9372062981116543303732) (lf 1990867) (lf 1990867)) (node (lf 62129856946257) (lf 9530114062) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10551960982613777367054) (lf 3506559) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1116998273120764072) (lf 1008900885134966814) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 2056347) (lf 9298059835337991585850) (lf 2056347) (lf 2056347)) (node (lf 8523800679) (lf 103366039699506) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 11208351879) (lf 3293443) (lf 11409162282) (lf 11208351879)) (node (lf 128104447402121) (lf 13423370312) (lf 128104447402121) (lf 128104447402121)) (node (lf 46734412128261) (lf 9371783751342576058408) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040927463) (lf 1144037459110920276) (lf 16040927463) (lf 16040927463))) (node (node (lf 43431850270727) (lf 3359035) (lf 15570796648) (lf 43431850270727)) (node (lf 16040583339) (lf 1144026468625399884) (lf 16040583339) (lf 16040583339)) (node (lf 112713566560397) (lf 1117015864433901664) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429788193594314358860) (lf 12617580552) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 696341) (lf 3260771) (lf 696341) (lf 696341)) (node (lf 64325255864357) (lf 139647641436176) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038938879508502) (lf 131954281152576) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507057856689) (lf 9002749779680795328532) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 123158188531856) (lf 1144021517400522768) (lf 123158188531856) (lf 123158188531856)) (node (lf 139101174472891) (lf 112160789856286) (lf 139101174472891) (lf 139101174472891)) (node (lf 138553499295948) (lf 9298167921729048674362) (lf 138553499295948) (lf 138553499295948)) (node (lf 113643491687329514818043960) (lf 1044942876427747396) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 92918464454791) (lf 3293455) (lf 107763951239216) (lf 92918464454791)) (node (lf 1342104577679573002) (lf 16107724912) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 15503794375) (lf 9298077839840896450600) (lf 15503794375) (lf 15503794375)) (node (lf 66527500509225) (lf 882782498349154316) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113810124955787) (lf 3195205) (lf 1071986461069115472) (lf 113810124955787)) (node (lf 62126769446929) (lf 1135030259721961507) (lf 62126769446929) (lf 62126769446929)) (node (lf 100949364644900102929432590) (lf 7379535397975390371892) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298240007368016167116) (lf 103364831576076) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 86871553228934) (lf 3342703) (lf 86871553228934) (lf 86871553228934)) (node (lf 134702859493557) (lf 7600959357463881646096) (lf 134702859493557) (lf 134702859493557)) (node (lf 5973385289) (lf 13825114190) (lf 5973385289) (lf 5973385289)) (node (lf 9224480056519836713138) (lf 8560117993903508357140) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95119098552453) (lf 1116979577059827742) (lf 95119098552453) (lf 95119098552453)) (node (lf 69823350956063) (lf 7527136360068471586846) (lf 69823350956063) (lf 69823350956063)) (node (lf 1013431976714764448) (lf 8855365002464456196160) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8389615731) (lf 6567833613938326896676) (lf 8389615731) (lf 8389615731)))))))
set_option maxRecDepth 524288 in
private def p40239 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x104c0e385bf109949de2c485e1033a49640dd5275902a204c31552738a7e204c3bf527181f2141a937c4bf09cd49b631f8700a4d706c405a8140a4d325544a952678bba499635f875923910d160a78344a4c7162491f85f6a4c3066c0d7525f835e49768f5888ea4b706540bb91db03754966899818aa4af05dc90f40958bda106c39388508127024c0048094a4ab17b420d884ca4a7176c41951f38d2247ca928c8a5136e23bc213515f8cbe18fc8af524f81aa02f4786524d8a9e17da925c72d0e6618aa924c79d0f4a18aa923c727109549160af91fb8a6e47ea38fc803104d1c6e38d871f0c55490e2f29242a40b179490252438bee252c4db9205914a26d490252118bca4842903c5d7240d482e2c185372415490688d923f884a48f64a9895511ed48ee2ca869d0fed4836906892ea473252c91bc9b7136948d608781aca4672044918c5dd0de220d2917c1a30bde44741e9817b069148b60b29212a457252c88d520787fe481a914c5890bed489e41f89b5136e48964778424a42317248ee9211135215344d5894d0bed488e2f491fca44326ac4d4521f8bce0fec0ce81baa43b26b44988548a43724d44aa89b1104d486605e80771d51485e24e9215925e26ac4854931933624c2909c5d10a6e15f42a4915b223548462f287fd23ba20fc907c9a9241b26ac4dc520b8a92062c904c92f1356223a903c5e50ffa47744d489ab114e26e4902c1bb0aba20fa901c4171099480640b87c50bda103442651ff925e26ac45351fd8b2647a28fdc54923f324c44cd889d035d47de32f884aa3eb209c2fb914ba29626a28f9c7c50bda1a1c31588150e36212a8f8c0e1025147be3cd87a10c5522b64aa88aca3db45340d751eb9356226a8f4c5db0bfd479e3ee91e592a625544cf51e3884a478645291df936e23ba8eec7fd104d476e0d788a523b326dc44c41f7807207da8ebc3a90b1e063a45dc07d1176268c435466ba36e1de4011862a80c707ac3358062a3ab0a2c31551d3933e47464aa8894a39f0df41df51cd8c7e1a9a8e5c6410d4d472631f8702a38f07b405482a50529471609880cea3871b1405482a7052925de18080d992ee22ca06ac0d5001603628e0c75f0c7e199412c86a6a37f1aec8de48678aca159c43351bd813e0a0a8ddc5950d461fd226fc5c1014e137c06b51b989de22c28dbc1ef06de1de41a449059292241236dc73d0db546d6226854308c5444e0f79112a2bf1d64354406380c6088a3fcc04b22bd1fc63f885670ff125a64c88968a367069c0d28024a36310241e751af8bba20ca8d6c8c9117e086242ac855000d46ae0888300a35306941e951a79176268c8d2c8cf0601216642c8006a347192c38051a18ca61d14340519fa30a0c22239c45109c211ca8cec44d0c72150c23248d79346235a44bc18f10d321a444b483991b2264446446db8d66194c36d860b12de268c4ac4831906216bc41c519b88a211ca8ccc65f0d51465e32f86a6a32b240c4c7c97d131d464e4bb897090af079c47e885711ae0cf242ec0990506232442e88d9067946460f48045056a082a462c6b703ca23124bbc9a511a1231604c84d7118925760f4895c918b1b744b78857118a0a0a431c86312ed463e4d188baa31b07a402686510421462e4b786dc917f217445f49638c16218c4b151898d821b0c2e051878606461645d89a3119d460e45e88c7934a231a19cc14d067121ce2778872a3031144026865108dd45fe228804d0ca211c210bc1e3042d13be4d188c489d313bc2d684e890ef252443b4901932224028bec779069545ee0f4804d0ca2083a45ac9730d9b264445a40358c6e00d40fd40b18d9a02c414a495d8c9e1de41a5800d04251c2642e895d0c151c16382860f0e1108660f28055043145e64419177936e22928bac77906ee1eba8b9c36f07712dfe5bf917522e614942878b9296ff45dc8b98b850a262dfa8bbd1771c42145471451778a5a148470e51758a66149c28d8e40a2e72e245c6851916f945860299160990f323c646878b190d45c613c82710c8a1a92487c7790c821ea2433c5e9109616ec2824865933a267c4328867121e225424d855b031945be4c3890e979717a42c885fc8d5f2f2c5ea867917a51ab6357860d0d5945b611982271d7d45ae2f485930bfd45162f49144a2d317ac8a050c781520a6c067506da0da1d3c3a690c6a0db41ac3a4906ca2cf457439c5165903620643155163834200928b0c659043512ce25985650959457e228864d08e5457636486c70b81456e4a69159935624ba8abc1a1016545562e8854722a706b48a8c931133622728a7c5cb035a17d48a6c89b229726ac4a65149896e136a13bc1e903d609da494c8671251155e2ae8557107d451e2f5847d228b12fc283514390220a1c1f283d4a28311f4285513f88fa17a4283513d902e213a89dc5e90bb217ea89cc4bf09c944de7618ecb046e3b3a89ac18f226722944db888ca26320fc897c8ad12aa26fa1e8c19b07890f3e1e885bf079d44b632986bb0e3144ae0bd819f039944a6100869b04e5449e32086a4a24b0e7421251238dca448637b862aa23f1b9c37c862aa23b068c0e3511b8bc215f42e285f6a23335841cd8cf8a22f178429a85890bf144562e385e10a5602ae2c485f2814f029c05585c0a227053c1a4511183c207da887c04301a1) (ReplayFast.packedGroup 6 0x4248a052678a6e151a2ffd2670bd2176c2ff85930bf5473e0ae8c9ba66e10aa2ffcc9b194217fc93385db0bd20654408930d26de159c8e7920319cd473e64d92670bfe176c6508195261a20449b785910d5a159c61b933f0bd2480c672937119b619ec3c0815f21923e748e78832a61b30dc99f83ff261a0bec0bb92d2a61b22946714c9b986e32842ff92670bb617a495f936f0ace15ec64d933f10224c341f188330f024d5c9b8d2e119b54c3699f881126e24c341fc884d19ce336c0bb815d26e717443c8920aa6e34d5c64e530d832a4c3264dcc3719424cfc64d536f8bd217ea64dd2670bb617fc6508811186e326c1f188330f0222949708cd8993730dc9b788a519354dbe1ff88a50bce33640ae85d124b54b4e2f392d2a6db15743f0536ba3d623c291ec6bf2585221e91e8129121a266c44353618ba24c2a9afc47709354c4e4908882a5e317549785267995616242ff8ca126d206549898c3726be4d844088cb3263a0fe49338595261b179c651807b074a05dc986818ea4cf20443e285ed10961fcc3f783b707c64d0c9338830a6d30ffc9ad51fb8ba247ea9b3c1e907194d963fb86630af14d8e3e287f2a6c31e8c64b535fa6be2044659841726394d7e2e581950bce0ffc9269358a6bb05940d75345871a4d141c7535182ca47ea989d351195522961ff87b9074e179c0bb858f2626229242fc0071292217a9abc81126ad4d469a88caea6b7172c0ca928d8bce4a329acc39908494d4e0bb818aa6a332842ff85e7255e254c4aa899f102230dc9a893530bda0e9c2c38cad05f619ec98887e107f21ed44265353874e32b465982fb07fe4c429a8c5ff194230dc0db935103ba179c957894b136e254c4aa899f136a161c408935319664d5e20b933aa65f0fe499753558eb220c29a9c3a70bce1ee41ff88430fc21c2c336831f0ed14d4661b83a71f924cb41df534f80ea063a9a6cb35017a32929a5c53702a615229a4c94d1356226c0d8534787f24cea9a2c049041d4cf60a980b503594cb61f18fd8a64347ac44253199332266c99045ffa63217fc5db532b8baa4caa8fec7e10e264cb44ce493592aa24d2445c8fb111517fe61b8ca1074a17fa490c9b7124117fe2ed85ff268617a48fe81d1186e0edc99e8b34a68720441f187a3106517fe6508c370bfe4cfe1d38cae8bff10542ff81d1166a0ef499f5341986e0be4837533f986e176c99ed2bf012601d476c45ff8bb617a488e85690bfd064617d82f9167d061e0c8854f030d4cee2f6932ea673169c2cc81aea66f062c99ad28311e54cce29b858102ca1e442e88548a66302f428a8126a47b19fc2c5807908ee146c24d51258bc24abc91e9124a65f1c9c427532d8eaa26164c38984a65702f40da53298ad215dc3f953278bba1bc4417531b8f8e1a1c3f75319a6324c6c5db53258cf61f82991d2af05f64c52988c5e126214c86479842aa63f1e9c41b531b883217b4408931b0aee213298ec5ed0f8a213298cccb319422edc20a8cab186e0e942f293192637068c2f7911d251e073298cc173250e057c65453178b064ac2960d2c1245144de81a824d226d4c564a9895511ee10aa989c9b711de265444684290fc2092c0c75311a5824aba987c8030f724c02986d13303754c2e0af81aea3c7179c8f15309821e06c2972d2e5135147861fd8177084a478490f5307a44223c2982c5d702ba4a74981d25d03154c0620091318bca44c2975c58f25d54bfe2c785d70a6e057c3c5854925fb4b343ee52278bca489a97dc78110654b6629b815f25b14be63c691f4a5ef01dc97ac67909354bce0cd929ca5e302f40d652ef863a1102976c4bf0b81479e2c3911b0f22479a956c5e10b921ff495648a5914a26d40dd85a7107d4b3e2e792cea5d7062c8e987dca5d3061409452e782ca17443c891fa9fab1c4c7ea52e59356265a971c8a112aa26c2967c7fd0f7214dc2c0878b259d4b862e8815f02ee482a96fc78d104d4a7e94f87d8a26344c40dd52b78bda4ada96ec5af0b620f4a96dc53725b31e2c2a452d78bae163c3c59244a5ab1ee41fe9226a5a706ec8f08428a3bf477c21352d18bd21802967c549125e24d44d58955132e26e44d887d9107a1cf441152cda2b2265a965c333089147d62f085870b9247d2470c9ab11c14b2629b84590a894b1e4cb87dca58b1cb49614939936e24e42af52c38f921f2c31552c1a47a10a295fc5e90b2217ea47cc8fb11f14af64de8927930e249a95dc15f0f16482a95cc5a503614ade405884ca56b01dc0c752b385fe10aa958c15f03153c0605e8f00a55f161c2e585f6a55b20fc91c85f6a55717bc20c911ca553162c953c6790fc117ce2c2852f0be54a9633286a8a54714c403b8eeaa5432034419529f8ab2126a93ec3df24f94a760ae81aea537156c0c4529980ee0622902c645041947660ca87fd080206bc8ec9204a52f47644da52918bde4a4294ac19f00494a4e2c285310be94a46205911ca453172c914528f81ee077a926c8ef11ee26dc4aa88a512a649340dd528da45205dc4ab81bb115f23ec457528b8bb217f2944c5bf10654a1e2e585892452062c942c94f2507266c448510d8dae4432940c7c70f8618aa93fc5db24fb204441951e3a3c606ea8efd1df136926364c8898ca4c70ff4931527b8bde105488e52638bca172c93152798bda)) (q (ReplayFast.packedGroup 6 0x21429d3c59125154e96405931ca4e71f2493951c383da470a058c1ed01614e8e2c8913aa25717bc895539d8082139a0e6c5ef03994e6e29486d722014e660dc85a509f54e5e23e84b0a72b00540b640ab8b1217840c7928501554e3625f84ea912f225c4ab53898b2a4e0e34e87eea70300ec04551f78f9647da9acc6e125854d562f5847d0af14d061b08363202948763ca921ca51717a4945533f8bae4b62997c5d724c132ee3ca8cbaa64726c448fc955123d487629b85d724394c6649a89b0a61f1e049c152d9832a06ba960c70b0ea14ac63e29202a4ef1ff42eb8826a43b209c0b2921ca4c71fcc3fb879d23e5480e2f688172405491e90a8496a4531784914492f80f619fc2c7815f23a6491c497855d1356223c0c652478b1e1e2c8e99205a59a1f7a078c0eb01e200928e9c58f0bae4b6266ec58f075601ec33f939a999312cc25586410cc61a9a65dc5d726a117de2f085f69973200c8fa49a9a4be061a44dc177261d22562c783ab00f619fc448c18f23a61f823b9c3bd1f9117ee3dc87fd0bae1e342fd45ff8f721ff42eb85810f1617ee3ee89970ac726ac4d48826895b265c3ec4423986e17fc65087731122108c2c985951975108e2b185ed0bf630dc65088910ac60e94405931d07f217fc2568773112a0bec2f69389084623c44d5889b19b2335244ad3a119b922463b98563095a32842ff8c37267e224465c889505f6332421588f3133626649024cc999be1644997489599ba164444a4cb9994230dc99f85ff095a158c3b988910336332417d842b248e23cc4cd89990bda481466f8bc3197247a2923c17707f6478a902cc3705f64cfc40585ed0cf6163c3f087b5109a212c16983bd20dd32e63b98cdf095a074419a8cb899b7179c0bb81ba99731dcc66f8c3719424cfc0e88cb9168133662e8815f24c1332625685630ee617b42fd8cdc99730ef49a04891a67e32fc65e867b05f6163c21588f31336266444887e10aba4ac465c47738ac612b465085ff0ee630da44accd724c633223b9c80b0ee64c741fc85e1074a225496083a510164c741fc82fb08362f040bb8cd924ed22562f08cbd05f64b023b9c773112a336a672c51726bd225699f85e11129336e2e585e119c64abc4a689ab1136498466cc15f19ad1dce65f83a70ee532d60f49204914b1e8c3f947738bc232fc9918cbc8ac712b465085ff186e158c45285930b2a1dcc65d489585f64c549144563a67e158c44a8ce719ca0bec33d858f085623cc4cd899911221f842ae92b119b5225699f880907fa4b5467182fb0846489c479855d0a9a266c44892b119b1158e99f8cbf197a0bec2c793190ac5203e407880d0c55158e65e8cc10cf61ee43f044ad994217fc61b84ad196a158c2b385930b2a32ec44a8772921b266c48645478a6e057c93091510a8d331e9aa87f09977331c65d8cd5243f01ec1d28bbe8ee70e943b94ce1a50a061a65ac4ad2702229665085ff186e32d49c98cab074a2292666c6eb272932d665085ff186e0e943b98cb5194230dc9d083a5198e01ec5df8cd4996b328461b85ff074a1dcc9d08cba8ee732d466683fd0ee532d62f08cb5074a01ec914894f133622440c3815f1971229664f88a50ee632ca452c3fd19651dce40487730a9a489a256cca10bfe30dc45285630ace12b444ac80b248d12b62bd8565112a164499f84ad26b2487c67053598bc2172c3b98ce719b64abc0af895392ae4984451c8fb114512b699f8cbf198232ec65c87b90b9614dc0af911b129a254c4a789ab12aa266c497899f1122151c3f0818708ae19b403384ac912b225499f8ccd25aa4cbe665926319b133366668cdb24c701ec5dfc5d102be061c92e9260912b4cfc2bd8cbf198232d43dc807b0cfe1f8465c899f02be255444a8186914b32842ff8c37114a4e649cb9393267e2efc6708cbb243f4b5466f4bbf993e4cfc5df8ce70b121dca5dfc5cb0bc24abc96a894d1356226c930815f19b5229661b8ca1267e17fc9ce88a524c64e846638cbb177e163403d8177031e44cc90f526390164cbc9ac8cca914b498c452938d2743176c9b748a5997e33044528bb8a73b4e3c9ce539f8bb618029cecc370bfe328493185ef273a17ec9c6d38d198d4e7661b92630bde4e2665d85fb8bb617ea931d33f27124e749318ce6a73b17842c392af0ee6254c4a78ccd12aa266c03d867f133e22449cdd36d031d4e269c48cb4a7334e4c6555397a65e32ba9cac6e10c554cbe2f0880b0bda4cba8a0c72922814e4e2ed92bea68f202c9a35391901621729c7c80b266d4b562f2880925a94e3666f8ce10cfe162c1d387b910120ff43f08995136b26dc2f289b5107d4e2e2f491e8a65f0e9c957895312aa23dc9978424a6b317842c2885d0f6a32bc1d392af0cfe4e1299bc5ed0e4e4cda42ec5ed248d1dce0cd85cb0bc220241fe85f7129625344a989b71356255446f89b5113623dc1e283c7107e210493081b126b2079c0a687730d76217246cc99111b14e262c285e1197e33041d392af0cfe4e1e3dc9385a3ca1f829c1c3970fe54e06405937f8bda1f14923537d8de220c29bdc5cb26f320240cd84012487490c9bbc54f0a9a44c2300c5e903a21802443c079110d4dd62c388090802490a938c5ef08fa49c29b8c0b509b94cde20d884ea61b17bc39280f9109615cc28551418bde) (q (ReplayFast.packedGroup 6 0x18aa328c65123353eae7f18fb3045a3eaaa37c38b121e0e52a36c92712a151ae2ad84faa8d3144494954678b4a06e2a32c45724cd518e91b89210ffa1c4c41e855909fd51861fc870b10a5517e399872d23dd517635f870291bb2374447545ba3d606b2942d28524b5506e2b9850c91bb02f4a0d43ad91ba0eb290bc4590b9a485c93352fda5fa1522a2cc70b1079515e2008cdaa8ab011c2375453a632208aa28c4bf0e521412a27c4f9257a20f2a26c17701c20624a25d283135551262bb81c6a88f11dc070944713554ece9d98548a88f243424d529b921a126224ec49d0936150c94d54458b9e05843ca8548a887156c0c754418b7613b2a1fc041011950f605a84eca877137448e889ea4ab202c92a543980ae0232a12c7b928494e569ca808ca86f106ca1ac817109950ce49388aaa8630584905534b8f024d2aa16c54903121e042ad942d0fe150be3fe883ca85b19b424d542b8746062ca14c55d0fb9509e35187f0a84b1c4c41e54238ae61fdaa10c45709c9507e2dd84eb283b13940238470a83717548f5891b035a169426d5419a412061aa0bd3330f224bf2a0ac5a31079504e2d3883ea8230a441ea540f937248849db45fb8b1e17eaa06c7fd0bae1e2c90d91d28bf70e8c2fd540b8ffa50263dc883ca80f068c0e65405807a0232a01c01b02cd500601d84e6a7ff18643d449ab915224944d553fd8ab61262281c7b9107d131e8ae8503098d4fee23e8506a7f31ee495653f79282259a94fc679253d4fd63a2849aa7e7164c30153f18da21d929f1d3e312594fbe2c9936ea7db03ec28451538bae057c8a991d2a7d705dc0ca81b8a7d31ca428453e78b8a1e2c88d915ba2b615129f2c5cb0bee06544a593e3a2ee06e29cbc089272d4f8641e855d03114e5e2ca86a3272d4f7e8ac894d0bed24ce22c926709b2247449953dda4ce45649edc94d0be9491e2e68459248e499a494c4f90ea224a44c452f588ee4bd29ecc17b00494f5e3dc93d58ffa20fa9e9d339104d4f4636b8752a79f106c9d253cd8e1613fa9e5c5950d46493692684aea79326b441347b3897e14123d6c7b30c221eb2963c5830f16173c2a4920b22b2157496340d9a222036418553c78b4a13ea9e2c63122214f0e2fa915b0a914f060bd8150a42b485424c53bf8da220c28ecc5d502be4c5c22c91d8a77b217c4a153bb8e7a13e29dcd2831276163c9b69316a76f175c38f53b58b1e057c8e993b3a41206229ccc6d70ea14dd646a8300a6a31b2c14a52afa3ca17e294ec80b10954a4e25b84f8a50f47ac4b8525b8b964eb2926c5730fe9491626c85a3105121d643a80bea3b3482493348dd90aa23728e7c5a5035d46f635184b28f83190c235460b8f82182a43ac85b10e921b603e885910d945b634e847d095145869429228a2ab01742bc514f8ae612a24dbc5130dae136427c8919924224624d5c5e3273126961cd91ce910f146c44349a38ba24d424cdc5d723b126662f092869327179c92d49918ba249124c3c5e1249921962c6886492ff14dc8aa497d8bc2453a44dc19d113525e60ce937492e3175c94e466b83de19aa4b6c5e1252507de31e81f692c31784957495f83c646f24aac23122d90ce60f3833891f708e48b0403583c200d20dec5e7037908560f182148bf317842fc433d83ce0cf219dc1e706750a0e0f2828284ff079413f428183ca0a02142c1e505091186226846088c711342314465889a11920fac1e103e907ee0f081fa89f7178c27d45498a6e15222a2c5370a8920fe2f2883e8373179c0dc41bf8bce06fa420c5e5108120f62f2883c908b179442245018bc6140227fc5e309fd13e62f184f889fb178c27e41f983c207e20f9c1e103e5236e47d88da927b255449e491592aa2452450c9551141216e4c8885a90df26444374941934a250242cc9a510b123fe4d288fe91672694459495b934a25c248ec987123922264c388888abf266c2af493b9336266248bc9ab122d246e4d5891a91db26dc49d48df936e237a430c8ed10c12566476897e929323b44b6490791da241a25ec949097921fe4a4887e90e3252443847c192fa1f024a2c9a3128921564d18854928f268c4bc48e59346239243cc9a310f11f064c987c08c17257c305494592b2182a4a1c9610c1525064ad860a8b53251c2d4493f928616a249ec9450b5124ee49f85a8922f25042d4455f9276157a48ac93d0abd12f648a84bc9227244c25e4861922e12f2003c861000d216e42d8006a7631ee4980c809033a4c029d7c6590437078c10d45f38bc217ca0ddc5e703754eb62c485f58bc217d2421c5e5108547de2f691f6a757202c99d53a983aa4b421a2c1ef068947a62f691e8a33b00dc8ce51bf83ca46fa8bac64f22e945f60f7917c92bb0ddc4ae513d8bda44f2109c1e9042508460f4821088d71144235447188a211c23bfc53f0efd05462a08150841b07a4106420f83d2083a105c1e90415088e0f582228bfb17a42fe44c788aa131a236c45108d911be228846e8a0f17ac28346038bd2180a243c453090d0a560f682948a1317ac28445058bd61412285c5eb0a1514362f5850c90a717b4429484b8bda212a427c5ed109d0d2e0f7834a869b07bc1a6434983de0d221a3c1ef068d072e2f781ca838b17bc0e2511d8bde44720e3c5ef038d07262f781c8909b17b442648518bda) (ReplayFast.packedGroup 6 0x450665787b90756446c61b894b2a520cbc91b844107f2102c41f8809193d330e29580bd12f92ce60af839712da1574a588caf2236479c4a78c9725060ebca61818692db057c4cc427782be17444b68b39039e09dca588a2b145a50b46618ca30f021e843d1923b0a92325c3e3893722b2203c451894d25e617d464f852b07be48c4652427782be174459a942d19861e042a493b322b2019c03a894d186e17d4197869f0a5609dc3b4876b04f219a435f86f1145e47ba661c7f10d3a328a59cc96d16721e04a9d8bb69673057c3f8866d0d3e1a743438691186e28ac5168ca3101e01ec9938ca50a46485a4b6c15f0ba20e5c21c83b1076a30dcaa281cf12da52c464b8075030e223c94191eb22b2253c97985490bea327c3c0852b10224c9c652496d82be174498b920b111e4a0c3c09159129e20c493385f50de2115c59c896d0a3e14ac6618ccf167b16548b64b398ba24c5c941894f0bea2cec8ec85111672450459e554588720e5c0af85d103b20434a5893172416223c941878123d645644a7883124ce17d43788bb7194a065426981acaa8728a465655418212451aa9fc075135154e6a578a29195a32aca8d938f196552be5148ca1295e54e2a9ec78b0fb952be65694af196150b603b896d0a6250b2a88c5950d3a12a2a57d51119aa32ac3fe815f0ba2446ca85921d129a253ca579159121a4a0c2a487812a7a1fc4336869f0d3a30dc59a8ca30a6201d424e553d8762325a233c4670dda1392a9cd539194154ee0ca8990aa7354446558cb102be446c4a691eb265e327c9008cb2aa6f1e2c4134a29945232a2a9ad3b72442229a514cca122a628a291ac177032a160c0af85d127661524496893722ee228c91a81b8a99f23b444c5153a99e454aa99c781277d533e0e981d52a662edc2c1815f0bb617440bb8b35257e328c03b93b303121e04941927d1152533aa99c1d32a662eda9f1c5db27c554ce0ea94df166a54cc4058cb2aa6705dc2c1815f0bb6174495f8ca300ee4ecc3c08791106654c61f48c96a9bf32bca32c5db27dd4f8e2c994dea2a7074c0ea9465166a2edc6588177032a454c8e993b5021e4f8aa32c1d303aa32bc5db85930b06057c2e8819502ee2cd4a9881ad113a4a0c498818b0312152403a80770f0230dc651839728c954c689d934caa5f0bf483d4a29945232a2a96c15d07462662a95c0bd016e241e2308907000d3f8e02280ce8137113491b85d10a6e066c40481ad11da20f4019809b099a3f8a489c70912253f8e389870d1fc554a64a691eb02be17441ef9261193d549e3d187f0aa3f18fc4184a29994228a466a951eaa4b0cb4220551faa3a073c65585d1223625348ac951f2a47057c2a4551f8f02446c4a6891b23d617440af8b350a6a547c0d755218cda0bdc3ab551f8b4a066c64f83df24fa20c42ee86d1269a1374652551d9956546ea858bb6945328a4a888ca8aa3304242865517919a0a0aa8ac96300d2001aa88ccab1962446c4a6915923a632ba514ca291951541e3fe921c9453541c66a8cab194252bc658815f194228a49009510945317440af9229129a47ac51481aeaa27251447e4a298ba2057c914894d22b215243c3944523d64cbc9338639089a252c91b8ca10b4e28a459a8c9719660ec4a89855d255a20f4387870d1282239c20155138ba2057c914894d22b215243c0894f250626640c4807500ee30dca328ca2a3471b148d15507aa0e32a28f6c15f0ba247b2a88ccab1962327ca87d32f2a1b4534914550b82be54262e89229129a47ac96c550782be17440ca8cab23db47b491455058e521da2a81c3db29cd54062d6936ea9fb53f441854ff868218aaa16c94d129e4564486928328594d3e1d5934ea9fb1d7c3f854fb88120f4aa7cc041233553de22a85c0a9eb1e2c8fa54f3875e09e2a78c72710a153be20694ed8e4e44f2a75c45709cd53a64ab888b0251539e18e94e588121102a71c5c50be953863928504a9bf202c3e293a5109610d421893630fee20d43d0879b0cbe531aa6ec6990fe1536e3ca871ea9b319b43aa54d788221cdc42854d58cbe49d2a69c57703995346426885126c61fdc40a88130cbe1904315469b8f721f72347c68f0d3618aaa67d457193d533610e8270a997191c3d754c98c8e531e35f862aa98b104442654c380ea30daa60c3ab0cf61f8aa5fc6cb0c55519e070946709f952f60708124a97703840dc546580ce0614a3293caa9730c5422054b7a442173c4135457833a515aa5ac20f0cca002411154b3847a41baa58c177166a52be0e78bb699ab160c2c48cd4a95b241c45c507fa0fe150c7b654ab8d3e1fc2a54c1950375529e0b28f8ca94b269c411491992321372966d2cd0fb1245648a899ea947157c4dd54a1913245dc490946ba8d606e2a4fc485020e4512a4ed3310e821372a4dc64d08d5526635084b0a92f45342fb5495a4d217daa49c0a5019d524640b8852a91f11f4282548d929a4f4e8f5922127a5522e2d184dca6b31bac9ac5489896e23b2a43c04708d9521642a896ea90711dc94954818b8a15f4291845927b94f7e9ef8548a8ff11c432484eaa8fb0734a3dc0fd02060092a20d441106d51e640883e3106d462e4a2918a8d6b1ad447652638f8a498aa3bc7290a1551d640594738f8a212aa38c6d1105d3c3e05e8f0e9fc721840034fb38d32)))) (q (q (ReplayFast.packedGroup 6 0x58a62e590109ba71c9c381420d8c9e08326e1cd091bb6374c5b48dc32c4f0594a9948db8f22236ab12c67b1889588ea8f86a6ac435874220561fa12e4e94a65561da5d60eeab0dc6cb238d58661e19056a12f425cb0bc3eb2c2b107c13b56138336268a973d2e716a94f6e8f593da91b74ccc0b28367926e236c1b3561187863edaaa8cfc906a23eb2981d5510fc1425e1ef83eb212e327a854c2391fdd425e1f592b70ace4e2c1f48cab2016325a808c5870cf64e142fb500b8b9654349794f758b124c0a7b7c7af1ede1d748544f6f8f5e1a9c8544f599ede3dd480883611eb13dd61af835d1ee93dbe84b8f6f06c6402a854d09921561f5c854560f8042008c961560d8c9608320dac00f00224b0a0d5c1ab0b3606d2b05c5870bed58262b38094ac0f213c42887cb24e958162e385f4ac07011cb00c0a501a157fe05480d0abfb4fdc34155fb83d607a413a55658e1644f2957c3f926b54a9e2c3852f255e4a9a140c4ef050119ceab2894c805319cc01455f98b9217d22cec8ab124e22a42f380e108ee157c2ce84faa8b7516c45355f7914e02f42ea945a8317163c0c555f58b4613e2af9c1cb0b7a15d428655f1a23e20d23bdc3470efa1dec42655ef8b5e16c41ea55ed850e0af2af5c00901a157a62ba817d0a0e579e2628024abcb142c28485750b7a0732af1c679221103c6ae480f0abc318fc13a40f181e2458eae481cb039205f48b155df81da03cc01255dd810601fc012555f808a557a942d285262d576e93a8f1b909a1b56962884e89b716242fb40298a4617242c485e10156062c014848d00de124c49c859d0a76136c26c86d51e36250aae9c9491171567e0e7959eaaab073c2058444a5d74bacaaa83af2ba633d2aecc1a30391575e2b48575095d574eaaa83b5075e574c67c55d589ca16ec99355d3875e555467985892aaa0ebc1cb85c502be48a44a6894f22b24a0c9dc9267030e19b4249845700ce12cc67640f5890a03d428355d1900e1c5441e55cf886a3f62ae6cfbf1e8e0d5c7d455cb88724282ae4c19f02f6071aae3c79524254f7e2e293dea95b52b423053c1833e4f02ae2c2870581448635f9120ab871774abec6fd106954ce2be85d10a5602f42fa897d129a169448d915909ba54cc2a4552b817654aa4b5c87112d55556aaa957d08725662ae0c94d24514c0e0ae85cb260556fe0cf85c0a6074c0c97955bd80760342ad8c4b709f956ae16d82bcab2305947aa5555aafa4dcaaa5c58f28554dce0ae8f8ca5734ae426e52ebaafa0ed41d783972b2210e421a81d32a9656ac97593732b62555277cc0bd08b23be2aaacbe117d6163c0ae87910ba255529b9c7ad02ba2f843c88f8aa5d7552c97595b1032a163c0bb815d260a4dcc6c852eb832a552c2c7817702ba4c140c5888d111e45dc8ac93331b22364caab85db28ae352493e878125d5505e2c09416ab771bcc41a55b98b024b9aadbc287079d52662c89498ab6b16ec42755b38e26210aad5c3af2b22074cad695ab19e556c62ed94caab5f06941a455ad82ee2f12ad5c15f0ba20e5c1d783b52b2210e4aa5858f03a6062c446888f22ee47ac5e283af2afa564421e81d5032a06e40d68b4302223db2aa5ccf903a60574aa585db2a9256ac4088d8f0ba24c5c44791eb25e6353aad5d54910661e046c785d12415532e95b880b0f9220cca658834aa970574aa555a98efa0d229ecc17d27b14eee03b81869267149425b93bb1265569e07b81c8ab4b02f477b55a39b461e5467c55a188121112acfc40f01ee072aa24d4490bfa566e2b3856924f1245648a87e0ab23566cac854498b6216bc20994492b3b104c426559baafa56660ae8f54ab2f17649685591ab2255f4aca52058b0248142a4559582be3d52ac9c6791fcd56461d78cf2aa8f0f74aa3558f832a336aac6c93b0fc1562e3798830ab131b5cac25587817a17540d85585900620a2ac1c5910c05560608481c8aaff187c381557d875e05aaabdc93d136155e62088444a89b11dca26521ba4361522abbc5690bf955d637982c4aae70124ab8c64f042555be37982bca4b305dc92c8cda8097012c8cd544d80ee513291cd2390be955b62e685488cc7198c3308578aad717142a455698b06163c2c48e5caacf193c3d7556592361372a8fc6412a3d558e0f281f6a2db45b42fa555f8c96557aab0c66d04e9557e15b8212aabb1ee45af554b9b1e552c6d1555b88b2499aaacd31923b9555e3dc8d92aaab1ee497e55538fba55468f285f4aa9f1ee46cd554d8b1e24ec94187e10aba062a756c0e11d59552e2e78795241655260bb8be684ff027c13f55478812551614383d4aa870a1c15d553b86420b12a9cccf90f1633eaa94c8c711a13c6e05c885e9ddf066c2eb81b09d5b3bbc756811b1e35546e29a93aca987161c4be54b18b96161ca4b52d98b964b6213bc277195152be0ae8998a85b1e9c418541f90c61b729d9c19b0361454e9c985db0de2507c91851398de244e213bcca122a609da9a6c7b9260305dc98051e7a5064c5a8ecd1d30ffa1e2c90d516d936a252a66ac8a111c509dea578cd52a7209dcaa1514187562ce603a818682e3177437884e482d705c4006816a86cb152449b88db06c909de655815f0ba2328413b951b039e2ce48b6855d195e450488d92fd2a521e0441886f101aa4d34784516d92da) (q (ReplayFast.packedGroup 6 0x425cb1241b58cd6177451586d50c42184c405884f1ba627543358a2b0daa008c0088169105a176c2d881b5212e4adc3e587c90f6a202c42793a50de62784220839725d654945438a1b22860d3250dc5c3004600440b48a7f14362bac50e815f0cf63dca50dc451202242ac851905b1eed27860118613087a0c8414e82ad2bde0e541a68f6f1eb229324eac66b14561b54011801102d220b42ee86210c26425c95b87c91016213c9d28443088a4bac3ad83bb0e060a7415695ef069a0e4a335c9d51016425c41985ed14561b5422a92b70ada170422880110c42008c00f8613003206d43e587c90ae6159c42793a50cd60d34a6593ab0e06332482782232a4a06a40b4838b13c20c9c21e8a2893c311140e7808b095e1cdc5bf90a68cd74eac51586d514fe425c9d294cb0bda28ac36a8455256e15b440585c10346275441987810022188430980190f961cec3818cc9209e088cb118a870cd61104193808b13c219ec50d90171fee08d475f4a1b943608a41208ec694373b54115903e8cd71884309866b2b6d27864e48a1b246a27824eac6fd13a928a67d3902d1f8127564059097246228a2443ca1b13f227545638ae101c2221a514ca2b0daa4adc40590971066188430987cb083e28cc761866b1452110a761c1b5212e4282515ca2b03da07a4007801d212e3fc481c8ff1212e4adc3e593a506420ca4b118ec29fe307b484b81e903d60c9c22282bb025e0baa7d5c00f003a033a761d097036a3b0c0f681e9001e00747d582f71fe230dc81cc2bd05761bf40684ff183d207ac0f7823f04663fc27d5d097036a07bc0f490391f56403281cd09703de06d461b830f20c53eae76181eb03de08b481c4ec383de427236ad097274a3eac36a8ec30f4e5882761d0971f564adc3e487cb1062447c8564ebd8c9219344184ebb9d7a08fc119824b1d753af675e8245045a3b0a75ed0a91d7940ee32783830f5d403e00680d09f570c3c40590970daa403c18d8faaa01f177437b88349f5f00f40484fa79f4e3ebc1168fc09f57448436a8fab212e4eac40592b70ace547c0da8573109e40ec326864f201d40ee40592b70ace425ca8f81b50ae6213c418864b0c92403e39b8315186e12a45bf903b214a08b48074fabac5a448436a93ab212e4adc3e48fab2c3e57bc1a34fab90164adc2b390972a3e1f242b9884f0f4e20cc41895ef0c960d34ad59071002a00341ca8c37087a1cdc04584b116fe3eaa838d2eb20e2583e1ca95ab829e0d3236ad2b710161b52a5cc22d03e94486405884f0e5a425c95b87cb0f92202c42792c32242447c418864f061e56aa890c80b109e0b3c84b90aca1a7002c00d8168a0b3002400a816896d7161c2949552836b202c84b8b6b036a0cdc95b884f20b2448441a883125ba1e9c869872d1b86295452c92c2a2432dac84b92b70f96202c42793a5224254949acc3af29714486405884f0d7e416484b8b6b036a0cdc95b87cb0f924d641d7962f088241c416583cf0e06370c52a8a5922414d6695b880b109e416419b9097274a583c16583cf21be370c6228a5514b2353c9ac867b1a99583e84b81b5215954963ac91cca58b0ebca925205803e004406b50d383da1b2cb1a8294a15b107c65bc27708892cde59b80bd196d41c610287a707192b2657e8679159140b633680190022114450f8a21011612bc33c8a16941b192c10741b596d6425c95b87cb0f921ed440593a5036a20d441986fd0de61e048278a0d03da0a7488f84411ff70e5c5088a7f14de2a1c532867b0b9a32f60af9204941b4adc3e487cb212e202c0da883516d6413c83893a50de647344198cc921a640b441a8cbd1ff608b45068a11223d32f619b83cf197a42b2869c337212e0f3c95b87c90f96202c0da883521aa0f0c856ca5514b2447a838c1eb0446006488f504f875e0c842204cc9855a0e0c22041b596d60cdc84b92b71016213cb1981b504124b145b581b503fa425c19b92dd256e1f2c9d28019044633241c1844106520a5c52c9623197a41c4821904f215941c61e1902d20aa413e11b8a1099932dac0da81fd256e1f2c00c822304121774103919b212e0cdc96e93a510620ab415186f3239a11041c08a59197a332483883c3209e40b41198a10a0e3410c8388f87219e08cc82dc5431435332686983c320b506d65b58337212e202c42792b719921afc41686f9036a583cb184cc9a12e2dac95b880b109e20c43d38cc90e5a06d2664cb6b212e20c43d383372c6617742ed85c3256e1ed42b3880b109e4e948cd830f088a110415e82c5072e4bac365872701524b0c068873702723324b1c8ae395c658ec5658529158558ee297852315b12b8e57d8ac90a322b8ab1cceeb2c6e287403d8ac8ac6f284453f9011150d58d600f92c2a78715f49e156338bba007400781e903da58cc41682bd05860c9c068563383d20084007963182d20e4a5b5c80b109e1c9c5b5562fa12e589e19792eb08812dae84b8b6b2c4b4baca5c4b6b96d6416684b90d496d72dac84b96271b870f0c82e4cbda1a20f0c82c4b6ba12e0cdcb0f92dd0bba176c5b5962f2c4a425c9d28dc32c6232f25b5d097066e587c96e85dd0bb64e946cb8d0b197e2dacb18c3272c4158be9d292b70f96425cb1190deac4f425c9d2962d2c412dae6e28b6b2c4e3752b16c80b0596213ab15c0bd0255) (ReplayFast.packedGroup 6 0x23bc2d389b4ae1b1e34b85c6d710495c261ff97078a06169c66d57058b1e0ea43f048918b1e2242b81d2e510455c06344869524e95bfe3dc8d649a37346c3c6878b1a25346e68d87911c195bf6229853d0af155b606080c700490d9e1b3956cadf7183c30b86aaa12f0fec84b56f9896212acb7bc64323355bd602b803b011d2e4629685290a262e428fec5370b9a245a3f1c7b923f91f6e3ed854d0fc55bce1ca838b0ef20d32b78c9e713d60092aecc4152bb15bbe9c5856724a95bb607d93faa89f1ee44048713289d5bae3e48348add31b5c33c8525096e11dc49456e7839607242b485b10bf95b9607d87370a155b8e2fe85650ad2141c2de81c4adc31734aad509787fa2faa836c233212d275683689d4ab13174cac4534f8b1e4d3aa60c58f2981485e2bf9216a48f15fc923429d8d8a0a72b44c3af2d1108860f582209c5338747144f738a3a3dcab6fc03d0115413e1f3904ea78717149e156dd847a42a2a5cc631297142ae1b090aaa7cf15f49f344bd889e12f2430c44f10c1481e0ca9206adb70fa4b6155258cbe5492335c0a90cd555ce2c99362a88b160ca2241f783c207da967c5e5259d4f762be85c527b951260e9944887130e24ab956d990120ff428156d7868249ca1b8c337079209f41608371057d4aee2eb92baa7c74f8c91156d58e2657d4420550982ca5422b53c7fd07fe490a471c3c511c6238445689b92d4d579e2858509090a579ab69c5f30a5e25444c28756ada31f2c3e492750e36213a263c51708ee13e2057c5c1015e131a4dbc4b70ba626dab67c39507161de43d456cd9976169c90e56cb834617bc40885dd0b815b260d181c4ad8f12dc81c56c5882206d2b61c7a3106128ce5198a36ad835b04525878b149d5b063c8878d15e1486e3ca921a946728bc36b8a32ad7f26e49108822ad7b115422980fb0a0d5aee22884552d73176427256b788a2114c30d86130b2212a425580890d4d5ad63c5910aad670c9cb58c3e708915abe2c9928aad5b10442235319a6322092b55c81d0b8143ee2bf858b15dd43e687c90810e8243ea7afcf591f060d447af56a984c6083ab48c0db00ce050275dc5bf10692dae2e38b6a95932b2457d49559d765a444aa8ff7047a3b1ab53c19d2d4b100441f96a38aba06eab50c3eb2d3f0c9c224569d8022007cb4b80d6ad37204441a569990221702569d5112d2e2b1656985110a462b12569cad30a2e2b0ab4bc45108aa05c2b4ac45108aa177437884eca9c3115422994e0ad271bcc1f68830ad233aec7679007045640d2a88c45108a654429a4c5c5269252f2b47c2652cd15a360cd8990ad17496c8a692f2853b0a74381568983fa0c8413d5687955e116455a568595be2b4422c8af883170ea40c544c583fa0e32077c0ef098a141ab41cf6f0dfe1b04425493388ee17542c6845902be499c923892d124224cab40c5cf28a615229e8c52d27a159fe05e8bbaacfb0f84143820905753ece3468fb29323160c4c846c78cbe1b1c315567b8b2620ae3e294d0904b20942cc882aacf316642d3928cacef10248e14473808e192423954cd80fe5332b3ac7230e3a18aab39c067025559c6132820eacdf0b9413c566d83de07b41eb507180aa41c247dc1e311f516ce2d98571067e0542b35c6bf05dd28360228a0cacd31914b33c045041d599643788c8acc7067466d56498c8a09ac01f820e84bf097cb2456618d52185c381565f8ebe0cd2b2ec2eb0cd21ce2b2dc6690445596625b87fd1435088630d82210049595e3328222acab016c02b82eeaca7066c96b5651980611645fe564f97b63594b26c4011a8100d63668034918b18d4462564b90720cf2b24c6652c8f016c11156458d6e0a0a448c1771121590e35986dca25b13d48965529aa520c1a452c3b11149590646986cd218158fe1ff83fd17b1085e18188d3117e085a46cc77111b20cf2b1ec0532c0158ee04f8282ac73014c10d56359162463c10b56338d760a0ab18c7450ca61a0ab17c10d01a158b602a9600ac43015410d4281850222c2b0fc65f0bd617b435f87590e71580632e821aabf31aec86255a78dd218aa9d7c055275d538e0ca85cb0359532e3fb87f30d0e4922a5ec57d29c549366348c650a22318a8dcc86f11a544864a488c2a18b027c84ed09d0601430601881f2a17f46e414150ab86ba407a854c02b222122d645a86dca14f026485150a580624442851c6bb060a4276a948282a12f015432c9071860a461410d50698c0a182436e505b81320a0a7ffc40f1ffd40e623b851709f540b628e84fc95ab2b5c56a80249fff073cad34ffb8ef20d227f8c03b025a5802714ce291c42145c7204fa786ba0d4c7ff4e1d8a5238727b9c5130a32387a70ec51d0a5e3872714c5110a4638a27b7c6bf0dfd3b0e7cc902706ba431275fc721090614126e9c4a50c8601042384cc98b2a4932639c51529792dfe2a4915125e12b8631f86470fdd28ae2c285170be928a62c295f8943b16142fc46db8c5a1b6a50dc51d0e2626f441e854d0ab217d4a3684f8937b26f44df892724d213e42a585f493c3172c91f85f688df010432184a508dd275686090690e9642fa416c6c50c960a8c38146d58cf619e4639466b8542011406b41b59016213c39392b7274a425c0da883114561b5440588350f0217743da866b1ff611041878a2c8cd7))) (q (ReplayFast.packedGroup 6 0x5dc4b68d48a4d70bdc93547738f9e1dcaa3bc0fb28ed60de2d7884ca96f200ca5b58358dea0cac1625833a2de4d7abddc4572f7560c620b913cb05f0bc402fc05f044560b60a992d8b057010c0b4582986223282c11c3393046358ac13c92b115e06e2c11c19525ae608ac12c6d71aad608e19c8d5ab0431924380581f83fa0c8c162581d8b5e2172bd3c1fd050e0f8415e52e38ae6159c35097a6a5b74b8c4144e4daada0aea718c141064632826e6d50d1ddd36f66de852f0a2e37326decdb70a3a36f2712ce250a5e145c7264e259c621474712520da7ae483496d581b8b9e486a89ac177226a06e2c0cc78b19714a362e4928ca48f1494923553d8b0254f2c09c42726d606c2bedc0bd08b225fa0fcc02b03f1522e8ef96d886730ce4c0997db1076107c0db83ff1fb61074a458cb0b02f194c4b158158cca1aaac09d095302551fea3f84e6b0270ce4bed9813074e31546d38d51302a32c41f0830d1f7560562108417302d604e19c8da730260ce4c0a97dab02f32c41f08fcab02b32c41f0933f1f8a0db47a3815f1b21604e19c8d50931725144c5581186723662c07c19d11c5603620b97dd87c25f72c05c78b301306544c858078ba635cac02c8f9084d600e17f8426a9170f847ec533f882e49461f095b690cf49440dd433987520ce2392c8670e4a16b42d785050ae6212a1bdc6d70bae02f429681b1113e228c48e89b329150ce6bed834f083e1f3c2c791e1267e056c7ec8fc906d20dfc1bd8fc31fda3eb419c878911ae22c40fc82250779520e2879482a67f4d4c92e933eb003161c1ff87b902ee5c24b3c97f792965fdc89857ff8b0e5fca96dc5cf25b55ff62e7871eaff70ea492c530790064c1c41357f987521f7294dd29b129d5fde2cd85f6afeb1fec8fa57f38b9217dabf8c7cf2f81554e2c39552a85323e449b48398a9e50a219ec33d10720a0abf7c3a926a556362ae958cafd7107cbf557ed87f63542bf5c3f11fb15fa60bb81b8a48b174c92257e7a5c606c2bf2cfbd1d7208f47d654a181c212dca5081b0afc7175405e82ff03624dac21557e185f610aa4d1c5810f22268aa1dc0bd2876561abefd25f03155f6ebed8cf32fbe1f3c3d6878d1fd95f7e6c897dbafb21e2c3e787ad1fd95f663e797d92fb55f7614395eeafb733ec2c089a3832a268abecc7912a715f5e1d39010aef319e4bbc454588b216042e685449e5b3c1c768810f1e595f561d38c4eafa7192423547a78f4e1e7c31557d1873a4b529b8c2bd05761b449b851498a2a4522be7c70b29215afe3c596beaf9b145427d54ed882e53b2be5c59108fa12aabe4c1fd07795f1e10482bcaf8b042c17557c3891a157aaadc3a319d5491e2e686792ab6491c8ac8559132e4aa2448c7b911215f061dc8fc8af7f192431f84a8a8270ea42c787b907fe504abdec30d1941219e392886726dd5c4e2f397128aa3154448b57bb932e246c26c5713896e038428a97130372154448b88a6af731a843b24db58ffa200c6da57b78c7e1a92bdac72705dd5ece25b91fcaf630ffc6cd57afa12a352a45dc8fb00a622eabd6c3fb1a955eae3d3879f24955c1e8bb92372e0d5ea640595ba80cb121403257a7811212c2bd2c7511252260c2ac958caf4712dc49088ed0aa24a4a3d5c6150c4e1eaabd0c0452ea142561d491e0a02b405484a83571ef15dae306976aaf3f186c31287cd2df95aae312862108aa5aaabcec6130c361a9297ec58125f95e6e1319666af330b5c1395797a5d60c842244651a46e210a026c04d0ca15e5603b8eb8af27024c75c5623a3ee588aa09c7dd132a45dc91b941319b55e4603a8890879707940f383caaf1f07f41ca560fac1e0e32bc6c67b1f8d5e2e307861110395e260a7834aaaff1844abf57878d8a0a52bc2c1e903da0aeabc1cd4b0802366abc0c0f3043a0bbabbfc1fd05755df633c90fcae431034b9085fcaef70eac62657798cf631c2bbbc337079154ee0fe953aaeeb053c1b68348a5b7160496d5773862a1122bb8d2eb062a10fabb7c64b04215db631f86a52ed7185c37f5579864e55e2bb4c32908915d9e07084faaecb2d7c2008b4aaec7015c04556bf8ffa5afabb0c7b918ad599e32782ab2ccd5d7e155839481a70a6c069575d82ee52eab5fd6bf27ad5d6e187843e9c5f16042c58e2ea8571e34a1557598a225812babc64b0425034e05480d2aeab24c449f428d851a0f52ba9c6d105815d463278210ae9f05dc9d88e72ae9b191c3d4574b8f020cdc1c7574991524a0c9a75747901620d2ba2c28705e15d0e14382ecae83041c012573f881a44f2b9ecd6f00ee2d72b9dcd4300ee2d2ab9cc55109f55b46b6894f0ae6f0ca422057358f161e346795733840e0b12b98c6e30c555cbe20894f0ae5b1034221572b863a1112b94c3af087d4fde40093f6ae4f0e5c97757258a2237faa15c5870bee253c49d928328555c8e53d8a7f00495c862b3943480971924025571f88fa03bab8ec45921e5456e291845922b617d2b8dd52512a95c661878440ae2f07a41c54b858a462e12043c087040609c2b8ac20507291f6e97287daac7f0fec6a95097ac7e425c5fd5307a60e109a0c8c191186d5c4e25b80e1037250cc27d5711a496214ab87c2fb186d48961ff92252e1345dc91b9708a91720a42ccc599291548961d49224a5a71ee41ff842925a6) (q (ReplayFast.packedGroup 6 0x20241fe819b10820f1c4f0842703620e94853484581f25b8c0e885ad0b62141c280c575038906fe28f9869129662e4c5d41bd837e06f42ad855d0b4a169c28092bd1089527625b851501c2175405e81950372609c45388ab12362224a4e58cd8926118298ac2ff262a546ac65c15f24b1632606a8f00b18f057c4c958c5833a0fec0de58b387fe62caa8bc6970d1649d29bbc19d10124ddc2fc486190c2545ac59d23722ee62cac34c92122ee61a2c5dd3ad0bf2165cc5d53c78b924eb22cdd3c71296166ab1fd61d0771425eb1f9096adc70744b71523387be48ca99dc411267555ae2be956a9c5f161c71756e18afe5b82b7ac12d2de9026e2f2809a893b163424e4b7f8ba22dfab53c5c92d4d167628d859cabd305ecaf4522fb07a48ba499c51312656086c1084e6b1871f14b9746ed88224cec393831d29e220543b386ed2585506ea0d8850b1830ddc3bc87b0a8b311d42ac94590a1962fe2e49876a8471594a1158bd863a5fdab52c19d246e45dc40496a4b1630ffc38996a2aecf105c9d2543387fe364a2cdc0e10a3e62c42fc859b0b2e152c0de94332ecd62ee2a79826b173166c9d6582781c2609c27e58b7b12a0f4aa33c0e10a3e62c49d683f91296214c8bb89210e16519ac02d80512ad62d637a84ecb16706f40df85a70aad62c628f93ad278e252a9e1c16127854b8e2ca869d0fde1fc497183b6b15f1c2cc56c4172921158e2b188f0b1571a7c3fb49b5936a23bab51d177246e210442185a72d4562a6385987ab14f193c3d858a58f8e1fda90dc5c90afa486aabec8112af931c67d9827a965b2cb403b8c70b1471a2c3fb58a18c8e1ec2c4fc28706220b02c4ec81910363ecc8b287c70fe9626e22a845109d962663fe88289de73bcc08d8f2ab12f1e048ee58958a8214fc1a458938e6e61eac48c98b0f2d5b5642185592da9623e389871514f24ef2148c69f076d02ce14880b2b11b451c16a9864a99b0c5ca66588b8b9217147315715875e5c52c44c69d0965621e32684e4a78f24848bb80e1037e06f42ad93c6b10b1624bf957f787621102b3cd67902ee161c3dc97072fed620e32581fd0e054b0633692c0a63f011c98f54f78a7a53dac40c5350bf159ce05a96728ca319444a5587f8d9a4292c3ed87d16e214d46f447af8c2618943d7587d8a6214bc5bb571783de5c5ac3dc0fb30cd61e637e8836b0ef452c4145735ae6a36443c88cfab0eb0bfc65658738a6a147c6c155c5863a5712c38c6a10951619e25f8508a5db17ac976546b8a3e038449091770b4e168ca35574182025d02a33d86728cd61be47f8966b0db1b443a854678a3e519ac34c0e130d161ae1d59010a53f01dc94f5869a8ce619e2ad84fe8e131c244745865897e523ac31c4b701c251aac30c13d0ed5617e241850aa53711f4a3b4a2b8a2e4a6c515585d87da0b02966d2cd0a9157b618895ecae4b14a4b925411a36650440124e31901648c2246c48d2b2e38c2c25c0b503551236246984b1ab9616e0af92d8b0b347ac98558578dfa032c1f6981eb0ab057c7a25823801e00840b34e31b0465fc4718578f87da5e3ab48c153035956361f68ca09c6356342c78177032a1234718984b1be6381c0af84592dc225fc4968937016a45dc4348ca1037206241919690b0971234c2a4e31ab1a12346ae8177032a1234914894b129a45dc8f581b901b63554044984b29c602d47185855a45225348f592d93097057c6ad584982be5202bd7c4cd23f9563624687cf077a56347e454618f6a518298fd19b263e5eb6324919aae130e8c1d58c3cab1b0eac62354a39f5a089c7da5347a44e612c212477385c60502246d8232fe20ea43b997af268e4d6c2468d9aa68f0ffcbd8817712da364a935c63703e91dcebd7848930461f3c40593470e7619e43b985db1fce47de8fb97b7224e20ba3b9c3a92f5e4d1c33c81950b165634bd7982310164d1c93586790ee612243e797ad062e61241fc87cf07c65c24a4887cb29455c261f187cf0e66528e39d8cab1fa25edcbd3526ba54e1ed4935536d816a0512935c679032a162c2e589610a5e4a9c4a5894d129e25449b6855d0ab245dc8f5890d130a0fe40dc849b10a6036c033870b24d61d529a3d8232fe24d1c1d498230f9e3f241dc91e1265a352a9a3d34702ee0ea44b68d8ca68f608c1d4896112ae23e49a38424a30b0f94adb448d82ee162c2f387b907fe5c242cf8995111a16842d387e123ae140c24694a2842b461410a585392b2230ac28c32b2ae95f0e23b8a1d12962484a34536d9296253c8bb893b26da06eaac6d58d08495256a4a88f6ab1b478cac688f28b3f0ea40bb858b0bce1ee4b8483ff226226544468cdb0b3e1f848eb97c311511dce1d48772b09f0c44c26c28705d5550e1889542b09723c48f59338ac7f0ffcb1f4987930e1092bf8c5db25a15ebe1d481772f5e5fc40ca91e2b087105c8f457f1b046176c5e583f907fe35c48f4d1e90ace4adabd7d8232fe25ebcc2183a90f9e61261dc8fc507ca32aac23c2070575610ebf881770752610c6cd9709111a4c5c6c55845846258f2c21c3a92fe25ebcc1183e31f8a32ac99f836d1e8e057c6c557afafe25ebac20c5d1262e057c92f583f8cf60bec3aa583988fa5b92bf8d83907525fc2c1ec1ef03da0f3ac1cd839265a608ac1dcebd233560e61d491e10752) (ReplayFast.packedGroup 6 0x5cccc8599d8bca174429b819b19b22024a67599b8f8a50dc3f78d4d177e01dc03a8d6b0d463142cc2d6c91b1a5ff46af878116b21e2c1d487911b3e33dc93f8d4d177e01dc95f8d6aaffb1e040e997fd22d636743c587911b3e33dc9c583e90ad220cc2df81c4affb074c3c085b10bb607146cf87950f1633dc6ce83b126515b265ac8d950b961624bfe85f5129e4a0c6c6815f27ba115cccc8d4d2d92102ca03856902e615d40c4806700ee12ac6b556c996b23654bfe99991a9a057c2e585890bea253c941894d22b2357c0ef96c902e615dc98b818b072e0e946ce998518a166660af85cb0b12254c2fa56a7832a5a9accbc89923d648dc4a6883f0a9a17daccaccad3327447c9895991882a501abfed7fd0a6235aacc7c12905f23142cc6d9831a995ff62959873228e35da49ec8030a6e1e2c49e89b12ff952860ca80bd0a2a5282cc5c737109d5cb61ed972ca96352c46ce545fa8be51d2cc4c6cf0f4d661e08d842aa5a705dc1d492d2b30b06242a480770f0246ec6b5598381ee5762cc0d3cb18a165fe18d8444b2fb190c3f7597b8ba2346cc6359798ae612aacbbc5cb0bee068c4a98d4ca883177437e9440b2eb47ac0e7929124c23532cb9d4e3035a2f940cd81cf32e34a446a6596f8b2a12c2c1bc7c5306e45aac66c62f319965b60d1881708320f52cb5d18f09de0864304895eb2d3086c8908680b2cf06540709134a05712dc81584fa90871ee442159658de66472cb1c63f0dfd658620d810910a616ec2df850d0aea0732cafc2bb194165761d2815f00f65062670cce10bed656e13d827904060874a0859598f46655e1d994aaa47f48fc914410f821e06223f1c5210fc554861f496db0fe211243689520a4ff0f8c93f595587f6353a85fc6b73282026485f4d199c163462ca9c1ef03da0f62ca8c4d90e7a125aca7c191194165367058bd49a3334645eb5227ad82489a705ce0b18661e546114e0b8f1a1e446124d1b87f6353268cc78b179d18ee68d8e171c161e5468c41f98c7607e2913caef149a1e5458851e387fe06543fe92270aba478abc8c67b07565e4225ec1ad25e202dc25e594ba17240841149046b29306840e247d7a1ca1f5c86f56239016588a9a0cf79268242da132c2651969651e20681b4851b00948d9828ca85b1baca16535d8ba24d72ca2c5dd0dfa51e2938d2710b6a4d52ca1c25d2cad650631b90a4a573162c28d890d25064d7c3ea92b4923f175c05e98991362228448f92b8b27f248491b9293327b156441e4cd78dae335ac9dc589255964e61ed840926b164de164843eae57103cb9556058b260ec42ed83e92db61e8cc8c8660a297452cb025935861e0dc2471c809033a1004471593382ba543ac98c5d7304d64be1878448b25b200c1e859278346649aa4ac6f326254fe62c393f89317525421347998736262c3cc592b8f0249dac94c3b303fa3ecc139523da4a6176c40888350c8e4adc91e913cb24f10548a1592583fa09f415f592385a20ba43b45921b1ae252a330c8330fe21fcc330880eb10f1ee41d49226a6ef4ddcb52894aa2a71bc42ed88351062454c2dd9886b23f0ea496a591d90220f9441a591b85aa0732515c58508ee28aac8cc7a50c7e1fc2c8bc5112c0a43344a5528f838e4a3c0e6591588120a528d6d1ad12bd2e063e28850965b2cb403d80751701644e3218470ac771adcb1d591189a21244230590f89c20a728cac543236a46543cc590d8ad20182c80c6b70509590e37a84e880c3018c11180610af1427e20492509f631294c804fa99f523eec1138fb0a03f427c7ae901f06b6403284fd09f1ee20d647c5509f86c60d5c84f48cd8e7e590a461c8c3119a086c0028282ac07580c7f884aa885f3f647ed842f1f79642e2df81ccb213106c39b990782125792c82c3ff1325640e0e89582b203190c35552b58b1a4ad2bc9c10d00ee5e4aac0c40f2b0163fe20981b4b1fb1ca43b358fb833e0712a0cd4192dc1618e4909177032a618ab08cfdb2c223f0a7bbcf7706ba0d5c84c4f779f0a0d447bb5113845608f481b4c7fa0423e341ab90a098f73b7c24990d686f30de48894c7998fe31ec63e8c79259e3202c7cd76b23994cc62049330b1ef1c4cc6b4e478baa175c72353038b0e4c0ac7ad1eb129a4eb2339c4b70a221b5c33993acb1e707445e558f18f7233f2c77d14d265d47962c386790be647943ec58ed936249a4a5e58eb807e63a63228210b1cf103c22358e5b1ca42343a19086b1cb1d1c3a290fcb1c71de41a353db8ba602f49ed8eeeb1c318b432c84950e921a0ac6fc62f11f6637623088ff1179534e9998165126e228c0d540af815e534a2a7c54f0ab6126ac6dc3e324a563662c6855b0306126a4dac7fd07fe065443384270aba26d2c6bc921246e13f2c6ac3ff0ffa21048978cdab1a7173cc6357f98b1e5fe2c68c6c50d820f52c67c3832ea162ee11f90a4a02f400480b82331fe53d6e7ad835b2031494e4059252b173107c1d49118b0d30c4cb3a8762b04f05744c956c387ca627a998c30f07ba10fa989c3ed2d85165e4c08989124249a49d685f90b2e152c27c50cd8bc6171ca44502ba6264cc27d1cfa3219a0d7481556e38a7e1ec2a0ac41f09194af607b8311039a050c895817d2ad913f627f84fd0ab25052853d22912ae23e44a691eb129648dc46f85cb0b12))))) (q (q (q (ReplayFast.packedGroup 6 0x36348e98931135a1e2c984597bb2f64fcacd3c92d1242520acbdcd8d02be367c2eb810503aa07446af8be531a665ecc828da107f266963e29434b34707548b5599f82ee06541ff9130a6474c8c414599b864e073c21f542b8bae0574a15599987624d8ac5bc1fd2a85623e7d983b6b0c717749a188112d960f7c20598b696b350dc6a64105820a2d644cb922130c6367c2eb88270b4e623ac31cb59133e49a49148d95132e456408294651b3a163c6c6975b8ba2548a5acc1052eb636545ac8d5f1b1a17440af85832a46264449b89310b4e21a44d69833104e3674a328d9eb0670ea441c818aaeb704142e585892eb648a25acc10516b2618cc198d9cb0c704142c798631b1a170c2ed95231322367c9e4c9310b4e4f22c19c4bb3065663e0ae839b331e06ac44e91eb250623c40c381210855663e08f811d330f10ac99ad335030d66162ed9342b2e3057c6c6588f93223632c31c10516b24b446c681d3246a2f92adac737283756d4a0d4b7f82be160c5bf583397ca48d46c64c73817a618c4418c72aeb725348ac95231b19215605b885511fa1192b64c1df1fb1509e1f3975aa7c30654ac35309a4ee3682743c03b011a241e00980d0820b2d640828be502ee06544838e8727c236542e5925b129625348bb91eb261206e29f0cb591d0e01dc6b58067120e04145f293e1274635da9f0c195017a36340af858312fe049422b88992f96618c6c14e87920e04145f28b591b1a06540bb85d102be160c0c4888d111e4a0c8bb91eb22b2253ca5d812525e2499c92d8d83016a35dc22b8d95097e39e62ec84e6920f04145f2819502ee2d644838d8d02be160c0c4888d111e45dc8f581b902260492483c19502ee047408b81b9114e47ac6c681258ba2057c0d641058f022d646c68125020a019c038807700ea01a408e8d6b18a2241c6cf87950f1633dc6ce83b33065241e6b5890727263652483c58302be29f453c852b02465702449c6a332dd048e2e891eb22b206b49338197033218e44834105824a3634b648b59020a357c0918d9f112636544bec5db03a64b42449c10930e5048e2c1815f0f021e543c58cf71b3a0ec425d8d950a62048c6b58da10b2a4d8a25dc59303a6180a091c7fd0a6214acc3997f31ad635dc25f894b129e523c91b92830e164f82082c1251b1a160c0af85d12d921e045ac81051b3e1e4c3c587871b3a048c6ca85312fe635ac670894d072e0e9425d8c511b4222163e291ba8247057c2c98123030e223c25d999b1b41048e2c1815f072e55cc6d084bb111e048c0c444bb8b06057c2e891eb22b248840d59267313202d405e84570da2060e2748d76824705e40ba855d0ffa036c53e888513724f5441e8421024602ec05b81091b061c5cc4741059b1a057c2e881051a9a49845df91eb075225346ce946524523652082c41f024a36340af96c916b2060c6ca81df0a5661cc6bb80ff020a12fcb6585411d0e39e401e972283071e04a328d9d0f2249fc67b41259b1a5b243c08b5912fa36540c181251abe12ec67b8795073632b46cf8bbf0bb6353440883e5106512ee5ac96c91b1a25f46ca8183024a357c06d87810976367c3c58d9d195a509c6a683e11125509e2c1815f0ba249845df8899113a227c1cb923725062224ab98189025236842ae842127a9224e06d8d8d02be2d644498d8d02be0e5c1d287f118a21a8c7c68edf20b25012449c1872172224c1d98889331d12ee25d927f1a9912ee2ed8a7b14fe2efc656839707520e941f68d9d18a2164c3f886990cc1049606d878103a604946b584bb1b3e176c9c592230ad236743c88cf707d220cc2df892b881e071a25dc15f0f021e543c58cf71b3a0ec48b587f10bb219b490b8d76824b074c0af87810b224e9c9c58d771b3e02f43ca878b024a33dc6ce8885076247ac994932f32e1060e4be8d951b1a1e045ac807700ea35ac62885910306357c975938b1b3e1e2ca138d9c83072d6403480771b1a160c0af85d10f0229f453c8183330a223c8f591590356499c31c99a283072d6403b8d6b00d201c4033897d1b2a36342c1815f0ba25b2406d8a7d14f2156c0ba8183330e24ac49b926708ae18e4be58d8309f612dc25d8906b30f2d6447c88a3330e06aacc2c07518a201dc6b5806702be062c98b8d9d072e60ce35191bb0ae665ba4becd8d0b06057c2e896c901b606dc5ac8a7d14f217c4a5e93dd333225344a789570c7235348f59283111660cc6bb897d016a02ec05b8cad330a077cccf807700d2668ea9599a1832e06baccfc18902e649eacc2d4bd129e4a0c6a6815f27ba115c2c185d10f0229f453c841f07ba51046cf87950f1633dc6ce83b1240236843fe9985031215740ba817922da216c4748402b30b019c03b8075330235aa4bec12512fa01c403b8069032e0664483583396b23634a5e894d23d65ff60af932aa717074c9c551498baa02f48a456c9ad921e045ac8d8d0a6e17440af97fd1abe66142d685db0bb2367c6bb878b017a36740d58899113a227c498891d2dc235ac89f8d830bc6145425b84dd104223b40cd98331a9966463e29436b06717646bb85ad02be02f40d5889d12625b846b5913f1b0614542c99832b30b5b24cc293ef1b3960cecc88397074a31442c1815f082a501c2bb91bb1ad601dc0b9857703121fd4449866d3065664644e9283262e) (ReplayFast.packedGroup 6 0x6246bad81830c726242cbdc7812eb5477e40491deb2ef1e042e8815f25f94b660ae92d8b2eb09f41e45671ace24452c55c0bd222a45340d5522b90ce48aab6ac5933155527691b89210e261484b6a4c738a2a31ca815c0e105fe52742ad902ab2e7144c36b87fd31321c4cc9f89a6b2e31c4c2a89408a89f55ecac44551a89e15444dc44fd87fa522a0dec71309fa03840de59698dae14b448f51dfa3be2102c90c3a914f1639e1ff92a4abfb1e3c3c295fcb19b560c65158cb82be4b3ac63c16b1ea948562b4959e8b4317442c69215030516760e893f28abf16742af85a129754c161cd93048c9b164c34e923b0fe215cc32652998b1a4a62a25c0e10a3611dc0bb944b25695efe2c6944780ee511ab54c1eb03d209caa7cc3a925491936254996f0c9a53e2b51c411306d59c68a69586a273177489c43798ef20de2ae8c7c70d0e1fdaa64c76b29921da292ed25d0311568618e98e6aaff56ac1a68395001a59c28d7c80d235e55faa7ec7a329f9567619981cf088d4e5601e9394a9fb53f4224556b99b2545692e9316a9c700b4c6654d58032008c0bf96fca9631f142ca95170fed523e81f823f205d4c263e28b8129aa21320b6c03d02d94c160b09418a58f0574ad252a5832a160cc655295ab3e05cc7ba528587be49c20e5c1cb039215dc2df959ca4e30c74ad05267803e008c0d494f6a4b3065465d521780f6057c90b523d8c321aaa8e7c0db2b690836b06820d106147260e98bb6831b48240c651c580ea067489a51b58ba2631a8b0c5d5294144860ca8177260940e6bdf876a9dff065492c4da1a3d633623adc63f0eb21c02381c6bf0eb61c0a26fc04709bd367e321945497cb2f94c7049598cb225625f2cbe512c9256634191210431220639f865d09ea03a438c89591101367601d813b292500de01b91b49b2b196402a99689b1b09649524d838cb2014ccb44d77814a47126b5c75f2391353606a8efe9a371964cb44cf7807e5aa2664c5730fdd09861c182612c1931464358be5a31e23ea5acc489011929f605a82c4885301dc1d485330cf210a453dc8f3121a4a0c2a7c54f256929e60af92c6924f0e6ca5748ab861a0aea433c3ff2d4513f645789c11156249c070871309f921262c89501291d01c603895148fa7669cb7046f787d656ea372c5d102be0fec4c946b9a7b215e2333d921297919460ca8867084e157447788f1246e47ac99c883e8317177437e991c8307057c93340c9b2e2060c08280c91b2a176c0c593a91abd062e0c180c91b2a176c082818b1b424afc6b5865117ca07448f49597083236346bb8d4d2dc2454466c4651819236540c1818b1b4229ec53f865107f2346c91e93a507c6367467b89a31b1919460ca80c91b2a060c2ed818b1b424afc6b5858d24b25fec1cb839b1b3a33dc3d19572831703246ca81830ca22f940bb819507fe06ec4549283031651946ce4651830603246ca810503a2488c6ce83a925aa6632263c17307f24a3a064c0c91b1911eea8692608247073ccc140c9a2c203244a79228819316242e581051262499c22b81231b0611ec98b818900ce03246b5847d095615a42ca8d9d03160eac9148d5f18a2253419691eb32e602d4cba814317ca03d606d93e48193172c2c4926708ae060c0828a7b14fe5b842488d7724b6177425f894d01ea139c8f580b50192030c0d694e3004a066c5f285412d96353223dc5eb0b96162493384570306041453d8a7f02ee2f9407c847b1ad65b846bb85dd097e142428380f509ce1394333856b0192030c37b880f252a170223dc10502ee2f9407c855d02e616248b499770e1607341fc845b1b42212420c92711a9a1654a588cd888b719449144123820a048c6af84c70dca368422d8d6b126255ac2e5858924ce18e422b87810a6e1784082810d14fa29e498b818900ce00b435c8d9d0f0a1f4cb0583ab0abe252c23c847b246e01f443595d112891ae61cb818314f629fc2ca8cc927961fcc3458c510f860e7ccca8cf68247116c6b585cb0b1224c493384572ad61e0409193170312062c1cb83a500ce66046ce4123a45225348f585cb0b1224c49338123006606aa091c179129a24c4ab585cb0b12499c22b8d9f0c72060c53e8a790d7235dc09180b509d21bf465646e588b635ac498956b0f02172c2c4926708ae48a44a691eb1b3e18e43728d770a22117c35c9285072e2d646af83a9074a36744428c5096b35b140c146b98a2225348f5894b1242156c0ba817928d213ec04e86b88dcb060c40585cb14f629fc2ee882f0dee1b9496181af25b2066c5ac8be49b3f060c2d284b5096e35dc2ee84e7016a5434092445b8b96145c92d894d23d6473c22d44c782e605dcacf8be488b7145c92d894d23d6252c49084770b961624498926708b655ac31c84c7207260cc04e99a10d71027604b809d02491ae629b85cb0bc204140868a7d14f2216c43e8d9f0d724ef43b793088d73172c2f086b9261323b40ca80e69b3f16242f0865b01ce05dc2af41839b3e175c6c6815f0b064c246ca97f3129a47ac8ac9221267206ac9338829016a115c36884d7030560ce028817903115cb63c593dea61336340af8d9f020a65ec6ce878b23a624dc8ac8869132e60cc6af81d532f636749848d9f1b1a474c49b88a30f16057ca248be513464b849978cf7072e5cb46a653099b3e)) (q (ReplayFast.packedGroup 6 0x66c5698a6715aa2adc4e587c50bda5ab422884550c42184cb6298c308220c6c42685af0b7e3ffca6a8595147e0ec422083e7035e1c048f5894d24b613945624f5988265672569cad514ee299c56a96ad25e65a2c44e85170a3a24c44eb944515a603224ebcaed2a222b1a4e5c9d71eb263fc4ee8f5b3266272a7adc19b0b120ec45aa815f23f64cbc3c091eb26c625342ca925b0a2e27427acc011004607645aa81692b290d667af8f5906aa0d647ad4ab7a51a11ec560847b15aa2adc1e09229129a47acce58abd274a0fe49ad841b339d672e997815f15694a3623d928d14b94a564a59758a51b3e54946883b15aa299c310861b252a1ce44e796ad0782188400f861b0032672ccea81cf01920c6c07b851d05e20bccb458295044628fc1f39728b3970044011801f0032672a94ac0110046007c00c89cf33960044011801f00325bc4ace839707624a5451f528d95aa29dc200819d0b124a3466d9177115e252c4e08a6733a2446c2fc8ad315d9677e2089718b397103cb7856ad8b9617445754f9595aa29da77dc31b2d5939f6169884c95ab164c23d8a670022007c56a8a5d1f2a3bec4fc944903a64e2c0cd99d722d616c473e96ab9ffe2d5277dca6715aa11ec52e8f95099200440118169003e4fcc0e981d501a2271c0af8515017a3bea7cad9d314c92b5623d8a6715aa51947ca54cf896e06742f185cd23fa5c4c453945713bd3e56a6799dd0022008c0b4801f036e0f040d4819d0bd2114429e99cb33ae5aaccef85c32a225c4c4e88b5508b2057c7ca59cb836e672acefc4c90c26188437f801f004606dc1e081a9033a14f4ceb96ab0b865c4c4ee89d916aa1b5c0af8f9eb3bb07549f959db95f22c3c4998ad0a99f2af42f1819d096e200cced88a7036e0f04a2b8cdb15820fe43e2884d29e216bc55c92bf299e2ad2cedc80323fa2ad2b89c1772e252b560db847b0782299ca328ad50bb2164c2f4853d0046007c0d496ab30b31f14a6a4ad5b3b606740088023003e006456e81772976229c56a85d730b1676e0088023003e0064ce999d902d2565456a59d9955e07544e948739006175c777932f105200bc04c80bf817e21ccb224e7d821a178c26484b70baa561c05e80d1113239f447659d79012200c58a59d58022008c00f80192de15bf628890cd12964f1a569ca670a2e2b4ca888ace88f75bf423d8a66b3a7164c89d59d190121c4c420447b88f66744537433d929648dc46f819b07fa0f141e38841107e026435d87bd067967463e7844b152a20242f18cd91132174429b819b11da12e48f588f1113a24c491b88df0b060ff442083cb107e109438b87bd2d730e6cc48447b94de200c2e785370bc6066c66c815f1132228c47689b3096e20a4368847b08a21154b5c8a649ea31c4c7a859cf8bda0044011880b24ce27e40b485db339b057c0ed8f54b3971f142f6859329a95bf653796fd02be174423d59c98f8a0252b7ec7c52dfa05cc537819b132255acce3c781072e55cabf0c3a52fc111ee23d8a76b38b065492f9352b3872044b9659c18b064872b96c5ef034653daa9dc5872e5940661f3953a9ebf3d647af835306ae4062b7ec5e90b265bf2c75c26b31d566fe2098442b37b008c312834d076200441f487a302d20e3a965c1cf259555560e79554a7c347ac9f055f7832a57dca544ce58b0a3392cddcfbd04663ed275dc5b11d7566e62e5968ab36f163c1d19120af7f05dcbdf57318dde5cc2440c6b3110121de43b887f017e000407341f986be07e2cdac81f07e566ce2c987eeb36311dc22c89b6a99f14dc2e984b70bc6057c4998bfd1b520654a67932eb35f172c808855d13315236914815d2919630632798c0b35b0b7422059ab852e33dacd4c267319d63b62e498ed29b5669e1f3838eaa430ec43d195208b730fa42dc418d8afe0634b7059958702443c15d540f8336163422c80bd02be25fa9ebd3d70f16503aa7ec3b129f94d9e3898feaa5970fa41d887a32db65a84965844932321fc48d7832d26a355fc9a2d367268916e61d884488343103c0e785ef01ee660c7ff959f06364d442dc81a10ad215dc03086170cd20a541785351839e03dccc18fff06360bac17981a126a165de9349228b0eb0c6c0f681eb01ee103c1755793847640dab94c32d2e5155560d1881108160f7c0e483d505925552a6fc3310d3e1daaa5cc1d12ddd47260e89982995b4e2c2b492908853636c65891c929be10a49c98ca288533284a5c83a90f9e074459a848900ee10a49c78cb30f72647c64f8cad192e0ee40ae8ed9272a3e12656d27f32ee32a2214ccad30ea58d421487b50f720fe495b8cb2a97352e49cf8b34a973488ca5c56358752153aa5cccaf319a1224cd083a900ee5e4c1a78fc91d720894133825b04de3eb47da8fe729721964b1a51c9b1b606dc65885db23922f2cc669223195e665464b83e9242a2cd4bc9807725d63ae4224826d065e3f9c33c80c8a42b48549c55995995e0d3c1d1963f1f91636ecd3961519622edc65094df19520ea48f08c9f13464b849528c970f02636ccca55f58bb657d49b759a7afe232c2cd0d63f31723f22ccac3ff19653f6e20e90971fb557d62b39390a3ef202c8fb516f88ee146438995f52811153e03b86790a664aa44ce899f22de47442a7598d87521ee49a3530580ee4c12cc0c22920d5) (q (ReplayFast.packedGroup 6 0x14e6a868cd88303175c99788a313661c7a014c539005219c457188571c5e11ecbce8a670bc611445108acb15f62bb456c84770a6e52f42e2948108b2456c4a5894f21e21f44486893903021262510c539005219c4571885708f65e7452f84510cf243c4532845914dd19c6014885708f65e7453386210c3628845638aed0cf219c439c8a2915f119c652e85390ce200a442b85dd14422bac7128aed149a17bc56386790782114422a883b101628d4a7b819312c2172c4a6895123d626140d88a432879293657583c113f20fec9bb8af90bda1c5a510ca2114bd290e310801f0da21bf4b698751052a0bdc38599cf147128d62ee84510022115400f9362944319c429c8a2094531c4c8844a2194ee066c2ee8a670a2e4d2405a989b0dfa28b24e2c51d297a253c486894d123617142c28477096e1164ca897c290af11ec54346718a7211ec014979d14ce112c42b8a4315fa2714566988b16222bbc28e8a29100663b44a68a4d23d6488438f88290f261e1c3698a35159219f4338874b144225140fe88b103ea0c348044ac988a243d42a1932e94871894309853908f600a43d4979d14862b2458196b515d5290e29c8a6708f600a442b979d0a3a290cbbe8ace9487299c23d80290a72215c28e8e2f0b9217d44a692210e3e280e3c58a6e90af2b2c5838afb16162bb428b94bd0f1652dc4a6453988f600a452e8a670a72280c0648a872f3a0044011816910ae19e45678a19b2422b1a42bc3a910ae2bc466c93b91139215e84a83a90c4a184c3d4845132422b1c4fc910b0f121e0c3c6922710ae07445aa963500ee4acc2ae92b911e5215e2eb819b1fa23f1c7a68fdf1d1a0da40ad815513b63f0442b846494070324543979d103e280c92983a914be19e4864842907da58fa501c7af0752297c33c90c906fe437a4edc8030bc612dca27453988f600a452e8539160e647c587453988f62a1c52e8539323e4254503453994ba00a4310861b0e7211ecbce8a670a7211ecbce801100322b4433c8fe703a2277c04680771dd914ee0af8f9c8a731c4c29c81d11fd514e638995e307fa274417f948a80d703844ef402994ba11ec533802900d6297a06ec0e11e8101ae03589db0a7643ecb4b8e850a72647c06e8af893b717a41e0853b273e176c38bc80b24cd14ee29d871715ae2bbc2ec83a90c0247844fc471783361b9449e92d715b61c5c501493d95ba281438bc1d12b2d14ee87d850f0a72037484a8fe503a227e206ec5d501b914e62ea90fb15de037622c854680d7066c2f18011003e00644f080d101ba01ac56d89db096e175429d80bd2b0e2c4444c880311da023403b8e7680d70374008801f13c2034429c853b00d513ee0cd84fa80d7175425b819b0bc61c5c05e95871132227c035891d15e211648a4471796aa24f44ee453b8bd20f04521453993c2299206ec011003e2784068819b1d02037429c8adf10120ff4b6c97d125aa522c4dc8a47074e0bdc4708a19145e64941e3453993c2273c0cd95871132227c91b891d2db25a148a444fb875201dc4d440dd8022007c068819b08ee178c228844b0032271456d89db162612dc28785d5017a561c4048899124223b4bd184fb0a7214ec7418e7f0e2e1c5404680dd0c6a01c473b4e8193c218843098e810e0e3a4640f84289d0b2b6cc8f8d7c9d031b444f0819b0de6675c7428011003e034456d8e8113b53a16ceb8011003e03440cd8e910baa3a044ef89dd1d0a5b62740c5d5096e178c28d9587017a226474088ec9d2335f456e96d90bae3a16907989893c311440088455003e47ea035c8031d0a23b2014ca5f14ba11ec5338a770b0a01ac0cd9485152a1614bac85170b8e252c4a691eb0336561c54381b1129e4a0c4869221123611dc228844b139e270c516832b13c20fe49d58a8d100632e43c187892dfa20a42aa855309ae3a4424b8421005127862c283a913c15216bac894b246e20241fe883f0aa6645a035c06b14c928ae0708f3e80d7299c23d8a7733c2145c2c2873b0bc6112c0cd85cb0bf225348f5922124c206c401780b52d2a678c05b99e5138a2c444018827105218cc57785370a86055c48b8a2b097201aca4286dcb3cb5a54546981914dd678e4ed89dd30322d52cf0c5170782114453296972c860fcc86e59cf883603dc17856438196590ace5c25f05e566f604584aaa5cb1e2ca9e92e5276d47162c783ab238961c605a8eeeab3b17c40ed44ad904e4884256536389ce139437e80cea3f7176427291fb09cd4a3622884530b2261c28fdc6f5019d290e40585db271e499a4e5c07700ea285a23dc9cb148611ec1e099bd15193e5637e96da93973e542e48a671396290c23d83b10a3e0f043128023275a25348f59221069a4cbc9db8a2d02a61e04cd3447b88f629727afc077159d2b5653386210c361cec38987392205290e5338ad51396290cb568a770a3e28fcc768f5e94872b5453b8a6715aa272c28f8a43149e5ab4b454a4394ce272c28f8ad508f65ab48fd968b148547ee28f84511ebe4eb44a6915923d616248fd819b024a5d6c0af92f1016a289c3c08a4707d651028fdc51f2d153d7eb458a4a95a70674bae49cb95aa299c94696ad13962c140cd8ad324b625348f581af1eb7057c57c4ad38a2e14745689511161d272e4e58ab782be29ba0e5c1cf01ee072a4e5cad514ee) (ReplayFast.packedGroup 6 0x64ec2578067025210840554a9f8b922a6c571894d23d6246c91080bd2292561c0d585a7104e150c54f4a2f8052296453389cf0022007c068840b0b92147c9d6894d23d6246c8ac8b07288a5ff45238a2f07ba2c4619497f6960f107c2e4851f15ae02f425b84dd1e0609dc3688b0387ba5712577c34907a52bae1da82228e13171cb2c416f950e1c240b789ce95930f6cc5e4709950e1c240b78011004605a400c808d14be29bc03b815f1d691c26543951101921624533851f150e17c456d8ac915d65ab42fa894d22b2252c91b816f03be480420f84550a7a5b2c0db8029152a527454687130b12112c3fe942f14361efc3de89c314de100c25c975b0f261c22575cac915b61624533851f0be25ab42fa894f25062adc2ca845108a649ec0b9818900ce01d425786a314212b260b785f114ce0044011801f0032042cb5681d902d22bac2ca951115de27e40af8ac91d126162577c0e11e3d2bae2c4851f0bea252c8bb8011004605a42f881d9003202345758177032a52ea575c9f313f201dc5754ae38a3e2b8a575c15f1d652b8ea5e8a9e95b700a452c416f805205bc52c4acb87f252a2564ca0714ce188430d87391ea227f2526c67d26bd05be9588a670c42186c5268a95151a5a5c39c80110046032454687130bba4d0c537816f159228fa526ca4d0be25ab49588a670c42186c5658739152a5a9c0648a5d0a3a0c6c20493ad1296518c06d8acd85e20a1c5164acb952a1144b2195110022008c30996a714be297428b90dd1fca0f6c21c8169147e084c7614a4d949a6752564c1651f41294606583e1316d215e1438417102e17b422a86250a7a008c2e097dd10ad2936cc884510be25ab422a853d2d96293427486d1245225348f59221151a62644148f5b2671293605a9229129a47ac55b81aa9473114422a8e789463032c37e96c294534a1c4a64a27902e5cb420c81a30c4a008cbee828710af0d241ec40298052215a50fc40f209d0ae60ea95968053299c01485870336172c15c851d0bea25348f589c794de1c7e2e5930a8e2f0eaccd7447b8bda271a1a5c80928490ae615c80c8805329dc15c80c914de594c008802302d20ae4014847b14ce0d2c0af87172d6e5e7456786790a323e5a38bca67003e00644ee87172892281408580e11e311c5e53386210c361ce458a87131f410d2e0cd8011004605a415c802908f60f0453386210c361c5c39c871f143e16449d1938b069627d250fd79d02be3e747d086790e262b4238fc3c10e2e174425b85130e3e287cced47178bb617a4a248716943f176c2f483c10b225adc9c59267143e1fec40594ce927b146487e47af81961c0238fc5e3101265c215cc2b90052299c2c387af127a5a5c38f81b507f2289cb31917712965d64532471f952a5a5c53288090336161cc8b8e8f039e1c7a49ed229129a172c518893d145128c68f5819b08a206c405a84e90da248848f5819b035e057cac28af094532b74c0c8ad6927b252c0cd893d219a1fec99d99d6927b172c4a691eb25e611442c3893d149e32c41f38e98927b48848f585cb0336200c77799171052135c75047af939e00a453387af0b96161c28f85f5129a45648f5894b22ee114422a968b15a624f45148a8d23a64f6c7778a3115ae02d4c5a4a29944e28e45288af932f65a4a49ec5cb0b0e17d44a691eb033624f42ee8a2715be2be405e8124944f0044011801f003263fcb78493d8b5e172c2c385f5129a456449e933b1451287e38b8a06938f63fc38b47af94ce172c2c3851f0bea25348ac87af151a474c537493d8b0e5d6c65c8af08f5f172c533851f2d161ee42c3880922da0fe4014847b127a289c3d783eb2b1524f63dc83e9127a1e04b498a2c927b172cb9395528e3f0044011801f00324decb7842b994ee00a4533801100460ae438f81d52b06565c9d497f10b86180c0b48569138e2b5cb29893c938f271cacf89f8938f12dc2f18537138e2b3c40191d303365d524e3c4510a1e11640af8f908e3f1c7c0088019011a278400f80d1057200a450f8a4d03a6271c4f9940f13f129360088019011a008c0b48a4d16aa48645634a4d88a2057c7a48ef708b202f44e84a1f93ea2b0c4e981d32f290ae601485e90782299c0db819d0572075438f89e1143e499c2e185db1592221c0ce92d72942277250fc7fb149a202c0ce8a1f15932b7496b8ad6943f06742f184b7110e47f44538a1e949b0d2ca67888796aa2b1c03b8c7286974d3456f42b9836e00a400880232b0605a415c82f706660cbcaca888685730ae4008802302d2560cacb81b714ce114400f80190696042c0468ead13a627445aa84591487057c7a4434b857200a4ac18011004605a423d83c10c4a184c00c97f1028a05243d4809125d6111cc91834d04d60e441ac8a3e85730044011802902d2560cacb847b0782189400f861b0c26481406883292fe21ea452182b9056a0f9c3b5834b0d564bac223835907f246d45254a4380520ca423d80110c36184c00c9797088a1aac048876905d2051a51ac5672e5d287e56989ce942f285c33c867f143d285e565867b142d28a657c878b16292886576878b16151f463c58ace8ce3147c28e89d88053215c014867114de066c96b8a8d272629da38fc4510022114c00c8591251a66f2338c961129a47ac66c8a6e8b8b0ea466c936b2565)))) (q (q (ReplayFast.packedGroup 6 0x15dc94745578bb24ea44f041058b22114400884530032560c94684ab03aa022a055c0ab020a67520b7d6bb0f5e28e2082c10515b6155c36d816f15811b6e2ab8adb150e480454a455795b604142ab8a8714ce188430d8613003220ec36d85af0b62176c2ec87ff10ce24fc4e189c5138e272c39c89d713e264e435482230fe21e044e4871315da48d44ec49c9802200640468ee92186412c11a89c893e31894011834929f5275e30986210dfe0f74519910093972a1c56d86db0ffe27144e3893f0aae1764533810510ce176c4eb94e69393272c4e449d78022008c0b486210c4a184c1ee83db08761c1c10987b106921dac1ac94ab0cda291c5228a4b242e28224e3c62500460ec421a843906924b724e2c55727e62a1a4e1c557150e67743ff493f8aae1ffc49f89bd83aa560a49fc557150e164c228801108a6006449f48678b261144008845300324fcc0ea8867127f12a454f84aa90cf2014cec851b1585201628a850f13a11ffe2ab86db0bb204145438a67155e1ffc289850f1572544455547ff820a155c36d8ab50a6e170c0ca8a670bc6176c55e87fd0bb22abc25b893f126247f44dc8923150e1ffc55c951115565a1c2bf81828fff1c4c9498559285d1b6e54393ef0aad19ce2c185d1114e22a48ac92832a46671c98b44638bd2115429e85db2d31041654385570b2602ac0148a670022008c00f801914b20414b91816f08c62a520dec5210379118e1ff85e929aa05dc3da95b3137e22b4a544105b3a62994a888a5f0a1e544452f99d314ca1144b8e8a6e815702ac53b8463150e19cc4e78011004605a4228801f020a29bcce9951102be03445328ef914bd19ce543802914ce188430d873b0ce61ce454a87130022008c0b48ab71f4119cecc88a588b2f112c2154585883660da2abc0ab14ed118e543859d08c513de2e9997288c713dc01480ab08c513de05581d114ed118ecc18aa28897479c479416fa5622a1a055ca87089602ac56d9991152902ae0148a5902de02ac2258a6514ce155c20a80f709ee118c22d455787f214442e380f7275a25348f584f7137a169c4e344f78e161c4c064831f1599118e28885c70a9a15642fa946d2525112e0b78a650052296454380ab0896032427b87c514ce67549009767315a1c2c54686d70a22171c2288453275a5f0c2cb894b129e1d4c3a88921250619b4a34855b0a96118c5558595095e019c044818f04922852231c6d70a22165c3a884b70b8e4eb44a6891b09b218bc339803312962484a3484790a9648848f587532f86178c17d868512ce23fc231819523fa32ec99c88250ffe465227bc0c90c42186c39c8a9514ce1c4c53385112205112e0088023003e0064b788a6700522a1c0b780ab2a222b144eb8867138a29644f88a5d152a05bc543951114be0ffc5339511158a112c23b8585143a252c4a6894f246e62cc48d890d09ee29944e185c713e615742ab93d5100a29bc22c84d90db6125a4f9ca1d129645dca5449c5866654444f98ac3138a2a624f9ca590b0a27ccbac894b129a253c49091eb121a5b1c06d83330c42184c2048c7305e60bc414389f507be1c1c3b1866d0d3e339403d8a23141206544b849f58812186c00c8aeb088127ce2c283331409219ea8889fd13e227cc433833313ea1614be18a058bf210246398a05148d27d61999511158627162e38a0690cf27145618ad11556171c43393ac938b5f0c4e28a2b155d27cea8889f293af5444562802914ce1c2c4fe89d713e727d4be189f293af54444eb8ac30b0a1c2c56285f1005227145158aaf063e102463996ad148e28142fa4a2b943a219e433894a93af1c2ca888ac514ce171cbe189d70666281e2048c73148a4eb4502c94d23d64b624ebc70b2a221cec5028a071242252cbac94bd0b0a275a503c70b2a221ceca4189d70e4e48ac5684a0595562ad4a41946d297927f654d8a99037f1614a418921252902ae0b78a87015606fa2cdc3ff0b3527c63e298ac938b2a6c9588ade937b171c25b89bd327e20f44a5854d0be906fe0df8019003e042c4e78a670a3e54444e280e11e3a27be2f881d8938b1144008801f13ea27e44f9845901a23c3a0dfca67139e147c014845108a628ac0df8a0501c227d44f789fd13e227e4bb382ff138a52f450389f312a21c4c2ca84a9130a5362502c019003e042c5338e2f139d06fe5158019003e042c53389cf0a3e00a431086130dfe2a9451787c5102e2a9c79e81bf13fa2b642e39466837f147c502859b037e0fe4be74a0593ea1b5c5024aa78a3e03844fa89fd140a27c4c5682ff0e16165c9e84a2f8c26188437f8019003e042c533851f145e2b8c9cd8f3f01c227f2552c6130c421bfc54d8aa713de2a9407086d71e7928ae00c801f0216299c4e7851f00522b5451589ee95ab006400f810b14ce273c28f92011c5e03844fe8ad5140d38be28f8f3e9c4b551c6584c7387b65fda589c1df2bb102ae56d80ab160f649c51640ab950e05bc0558a8c95c72c5456a8b0a953f1a8c0454a2f95b22b5456f40ab903e184c31080ab0dfe299c4e7851f08a2004400f90f32202034478984d714c902ae5178a5d14ce00a44e78a9f3322299454a851f0b924eb425b89571116252c490845108a6186c00c87fd327e28b438582870626105417882ed01b6088cb6397cd0d3e297c2ad85590b2a) (q (ReplayFast.packedGroup 6 0x253491080df1ab6172c40188290da247ac0cd81b1016a255c47c894f127603dc895831103960324ce487271b1e214c3da97050cda1d920e5c31101ee56246b987d109820a248ab40df8836037c0e58b5481bf63fc6c888030336172c20d8a6b14de037c99d80c90a6a4f1c4a5894d1952237c8f5922103624cbc9db8829016a1e0436884b909ff057467944b9861e0f9c1b882c1058a49cc145820925865c4206fd8ff1b22200c0cd85cb0b5e16ecc848d7f0b1248a428f894d27b647ac9108d73036220a405a86d109d500be28f85f1021a107c5358a6914da29bc2e5819b275a32a44a6895723d623e493081b1005e02dc25c80db01c2037c0888be10856106c0ef968b02aa0e948b18cf310be313410388b7061a43047d244b98b96066c28f93ad129a47ac0d8894b22ee63145f092290b9625348f592f324c2055419e8d9312ae222c05a84b90192147427f931505fe4ba227fc41b0b9648a44a691eb25e633cc5aa80f722563cd427f8d9107da32a227fcb5501ee3cd4914895711f2253491091eb0782107c40f958907e621cc1888f2705121f4225cd2290b9625348f592f324c2055419e8d93005e255c47c9221129624842c4819b14d229b49c799c90e4e36446c78803276e0ea43c4878308560bdc65484b916aa03dc3e68d730a2212dcb9c9916897348a44a792831276252c49085cb0bc602dc28f811b23ae15542ad855d02f223b427f9705000e12e4c0b433d90120cf2402d35b17c11f465358a6f028a050c0e795dd1ab65f8462647cd81961bd4b2187651ba6050a310c1d12dcd058e5f08bc50afa4872055c89926b901ae2e880bb02c606b2014c06b151a00a452e88050155155e3859744805300a403580ab1386163c53787ff14ed118e2e5948c88a307f4a37410582aa216a06ec40932fd00a6312806b0c2602ac3e787a900d62a3453380ab00522b6c035845114de00640db801f0f9e0414b5b810b0c261e2c231973f27463dbc06e89d9221a274a231c0ab005211440db87cf0b2217a4312861b0f9a5352228c0ab005201ac5338011004605a422887d1158e057c91a8f5303aa2742228c46308a218842ab893e8c43163c008802302d21f3c510979d0cf214644438ad702ee05bca238b5482df1884309816e910f1e2c0af83d91e9a07544ee44518022008c0b4841f0f9e221c4e285572f3a1144585815f0cf23e6a4e2c011004605a40af923533b23d4a228c01108a2008c0b487cf2f3a05dc0af93b51f26124c7cd48878f9e2b5c2ab8aed2f3a19e4885446388c629bc0088451004605a422c815f1f25118e2648011004605a422888870f16116423181d51485221e28788870f5f07547f243d98a365132035cadb00d60f6452e8a2d07be20443798ebb2a8d0f660358adb103e00a40db83d931b619c62ed99648b37176c29dc1d725a10f661ec8a77015600a4c008a9487b32b6c9ab806b81922b6c0359947005206dc1ec80ab091a006400f810b14ce273c07085211e3901ae29d83d9005206dc0558a670c42007c30d80190e721ebc20f848d0216166c78f936700d5166e57d8b0f13b219c42cd47af8192188430d873907b2299c3d7936715811ebe5338adb07b2188430d873907be3f5454a453b87b2188430d853b0e7229fc5339367152914ee1ec984315b50f6640f8adb005202ac53387af07b229dc53f853b139e148481584290316299229dca7f0f9e004401196b72f3a297c0b486790a7629ba1ecc3d914b91ebe06487af07b217c401481b70156077456d8a67152a297420b913d0e16161c28e85f912a226144a6891b307e271450885cb145a105c9018621004646148a1828707ca062cb758ebb14ca620c4e3c4b726e1271618b8a108f5f0f6401480ab0b0e299c53f851d0bf2252cc588a5c87b32b6c01481b701560f642f887af03b20c6c2e587b907be1f3cb3c83f908820e5c97596368f5f2b6cca38a9487b3188430d8adb328e1ce41ef881100521ebc1ec8b050bb6075441989df0f0248d457c47af95f6176c0ea883313b21e0491a8aec87b32b6c533871307be438a014c02914b20f643d7446393ba2bc456e8acf1ebe145423b84590b410f6605599d507b2118c492c5690c05215e2bb943688c7068c2318925151a2016c908a6e87b367540d184630156184c40294490832205ca03972d0bb244f4a76885705c25174519996d07b20fdc1b48a5d0752432a402d9d5100a24949488a5c924b074c52e480581561f3ccea85ef2f3e16440d18463124a074454699d50346118c31280ab0f9e184c3d48a67138a286428c8804938b280c8824805900a146c4e989e113b1249693d99d48f5f1ebc53b4867924a26ec8b747afb3aa1ebc56d81a31ffe219a49fcad70f162b72433c86715b6102c0d180ab0c4a008c49f96c110220f7c577493f90ce02ac533893f0a3e14443388b5513a65a5c3c589dc927f2b6c43389cf2452253448d85cb0f0202ac49f89c394de1e2c546493f87b6115429e96cb14ca299c25b80bd277e1372433ca6f0156161c3ffc15f27bd1ebecea8adb0f5e5cb43fd99c3151a29bca7a80aa8f5f1ebc0558b070ffe24fc4338af0927f25844a6922122b24ccc49f89c3082a5f7451b49c38f1649da49fd6c124ee293a433c7fd140647d23ffcac115f2648458a47d18fa22b1a3d7ca2714591b6e20c81a32406) (ReplayFast.packedGroup 6 0x368a28bcb8308ce05741ad880b102e16bc393871b108e2b949b7859302d615ec2c8853103aa145c290851b1c7514c63d6853095cb202c6cc484788ce202c2d792d11b311c6e393846710161c6c39b8e548e372e0c0ae835b1016205c2d792d126de164c0b587ad0aca15ec2c885310336057440585bb2892075428b871b0a0e036c4238c310a663042423c1770372229c45491eb250606ac08e81888e37395c2998e2c8a630fc431d8f8a8a2f066c9738b9e88cf2e0c23387270e6e211c40588170e363544014880b33723dd429883970746395c5848e750a2e52c471d471b9016205c2df817302ee07346188bf90a6266e2233c80b102e119c5c985310e4e0322298c5890b96202c40b851d0e36373a233c4670b12172c40588170a621c6ea4b92f28a63036c2c48b6d01f22fe40bb93e488cf1cdc409880b0b7616bc0148cd50a62147c29585351cae38b45728e4308ce1c6a66ac80b102e2e4ecdc8d509707202c67d4aeb85ee4fc21adcaeb102e0d6c6748cf52452066c4a691eb0e3e33ca575c8171016107c1f88aeb07521f3c5c14aeb96160d6c67c4a0383b63f621adc80b102e107c1f8835b14064352567c41b03ad280e20f8aeb1406106c2d78ace962b0d4c7c64a039016205c20f83f11706107c501911895c74cbc66a992c9407202c40b841f07e20e745c149dd8f1a1e546c7435b86b6202c40b841f07e20ee4c5c90b886b7280c1fc8b9315c60d6c67285d725e6228c4d989dd0bae1f1420f87fb17c229bc53581d107362c54a788b550f02158c0644ce58bae4bcc45189b313ba33921adc16b1016205c20f83f110260d1cae698a706b533960178d8a995b608c63f45638ac64aca5c9c81714061fecce08d4897070ee485c4b1590262054b3d988f144d2b8e1cd8ae314052c3e925885095c7205c1fd85af224216242c68d4b257e350a501cae3083e2bac0ed8a031617164c583c5af26dd2c1602498e894072b8c4058a0317d2202c40b97ec9407202c6d18ae315f606545014afb90162fa2501c15d14050d6e7df8f4706b63f5a578c64b2bc12bbe10082bb057a1bec0684aedb0421c12571c41b102e204c405841f07e220542df8aed15162a3457783b9076e3ecc5788ae31b312bc6405819b144e1e044c88d9095df0e6c85c4ae3883e17c4571928e95db205c4058d5095d7205c40597ea95c705cc1cd8f7495bf12fca0e938c95bb066c4ed4adb8e8228da56cc41528f92b5e0b594a695ab66d42144ad1a5d65bca567d3ef03b52b3611993ae958f0f846504ac583f622c42779644958761bc3414ac190e24dd255ec1332ec52ade13498e88ad715ac2b084b0956b0104bd64aaf8c6208b432c868295571224049453d8cbe14f251cc493147114f629f853d0c7e531a553c051022a01f2440c11311012a9632e962d30a61c62551c5310a6a388254fc20905852a6e2bf92c895332a64296852917052a665be85351c3d2a562d6850494ff299c78890f309aa43da533ca672202134c78a4a6789a2135c7894a65a68242ac7ae835f1f15166e2cd81dc94bf17642ed8f6e949f1aecb1e91830505292e013811d00f9220602a80971101291e0a781688bf362fc2fc446b88d6526ccbe4a458b92161c91c940a8a8b1e2c2a24a438aee6432376ca090dd928e601698de938b00e44e247ff8afa1ffa51bc5d7313111eeca3847a946706dcace43d98b1a0f620c1c583030518d631a991093e317744f844658c7a1192517c2a3234507e612081f89457074c6564a278f8a66ca3adc6bf0eb5288e2c1975a806f18e401b4a218b96391a19cc81f06712876b5e8028943300fccd44a1585565a3a506c2b714192826a708028940f162c94f4a05889a54aa501c58f2ff527f62c092cc93eb160492349f38bc65e8a4f8c3df2af9277e065983493bb173ca6d49d98b124d4a4ebc3a92e11274e2ed95ba93a30ffcb264465807211924d7cfc91f7a091c4d7825f1d7126be7de8fc9045e3ed22d1c5d5135e16942d192db2b0d26be2ea80bd09ba50ec48e85a7135e20a24e5c03b2925272613498ce938b18f4a5681f6938701241c0820a927f18dc8884887a0fe424a3e8c7d1110e40141199024910f08b411390808fa34124819823f1fe91f363e687d1226e09241238ec68fa31f34762902f049640fa3e6c7cd0fa208c41198ed48fa31f34765823920d51f361178237046a3b3a121c2430f9a405c1178237200d090e3e8948f0476090c81a47d19fe63fbc1248ff68f9b089c11699808b8317bc2e0856f038d1d962888b92867b18dc85441cb80aa08548d540df861a5e9a017c19b0b9648a44a5894d22ee47ac92b926103624bcc5f08155067a364c0178b550396037c6c8402fa452172c4a691eb25e6066c0d8926102aa0cf46c9894b22ee495c5f0802f321235fa2aac73732c1072e6548b5501ee29ac53783110396356c20781cf2b3e44ac0be956d0289072e0e588f724d262120e5cb550396364c1fe8803033648a4853894b129a12e646f91eb24420f1cac488728397107c07b85f114d629bc20d84b9225616fc947922902e605f44a6894f2ada488494181cb019267246c791d700ce4af206fc0df1ab6106c2e59229129a47ac9798cf3033606c405a895711f203dc89593ab274a03246c783a908560bdc17d8ca90fa231341f682892efd12e6654841b2452))) (q (ReplayFast.packedGroup 6 0x20c40f687eb0f361e847d14fbf9f424bac1f586f310620ccc1dd942d0f3e3e9e3b38fa583da3e4a7d1cf930ec53e861f586f30666110416f87669f371d9c32f876a9f2f618432f8766995b114c2838028944b07bc6568a2492f334144bc8d309f271ca401496749f23003c01081692e2d3e3e0ca81772a2a049269cc5e32f6506fe6958d251a7206fc68f4f8b82860b843b34ebf8b763afc4074f7d986e3ef47da8f77046632d47f34f77a9463ef27bad191041600fc0a04979979e34d44bc8d2c9ed305acaca4f6792c2352a7afc40123692b967bb8ae51ec1198e33186aa9eaf3d5c7af8f6906ae41827afc35d06a23d9a7abd0011f4e3d5a1e1c3c320a53d6e7d1835f9eb60d7c1b08f609eb73e141b1901a9ea352ac65a4f49808e644a7a0c80908023e3cc0783530a2d3cf6975827a9de70bdc09081151de53c9e30693fe8e671ccc3e598ac9e3b509c77b4f1982a65d2a78ac53529d2445a5d9cc8f0cf231da5d6cbb3175e2ec49678bac9e23006c8074c95879e56a41ea4c919902324436b8c949e1f204477fc5dd30f13be602497890c22084277bc7c503722132774d2eb01253b561a0877e9d9718cc8c54ec7974e313c0ca91ed18993b161f399de9d871f140dc94c493bb14b436b89dc874f25844a889850b960e9c17d97d7307e51849884eb38a524e62756c1d124451ad640086b510513a8629594bd02ca25348f5932a9d1b175cbef4875835606bc0c380270332065c03a806d10e93a262eb852d017a1b5c4ee95869d0b65545f34e838b96254e4a9911a9d03365c88d8d8e9cff50546104e7982d6291c1c64987874a38b2057c56d015d06760ce83fb130d39de2ca87c5270539d608487350a11395e1da8fb30fe1391e2eb93d29c8705949ae8e3ba2a25b82717c4391f7912662c6890d2506510c24c437786ee5d42716cc470752314a6e1d23b0b2a0edc1bf87ee9a5f18c412291109a5321bc5254c11813208ac52748bb804e22ea5d2c5dd09cd2c3e01495db0e7128a62e598f5035527762d285a726461372233c19b06f50fd66cb99b717c506e61ad83f50372119c0ae819b0bae06bc44e8931288a64cc6c5435b87ea38ec1ad944913ba38bc51449dd82d60d6ca2483f50372277423343f59c760d6c20881b908ce066c2eb85af161e1f14a6b83f52892668c6e18397076a33cc6088b19174a057ca9f4c1183362d0c67895ad0ce652ea1face3b06b62c3c3e294d7005210445c0873324ea0fd423381b90336304469b91ed1a5d30460b5819b0bae16ec3fd85af1c5a1e04608815f1a5234b428e858924522a742fc894d1a461b448f5987109d538b60cd8991276e34b4cbb89b098233e347aa81af087210ec8f587f11f0a3db44a686450d3248a47b0823b18812c3e0dc846706b630440af8cf2902b204c40a8b0e98233044a878e2c9823202ca248c111a622f54a9c9808961f4b0c5874e3b947606e4233993306b6608c0f4861503de204c40585af0f620d6480f963f087245ac5394e2f8b5e45ac21884391b8538b669c96531a5938867de843120f5387e0cd85d72fce4eda6e1c5930bda1f14a6a967a9b67024c5968ede99cb19ec57d4cd5a1aa370c85043f599ca0d6c66a84131016205c18e87272c7e11041fa8db31c1707ac0f682ec9b671c9cc848029012a1f2c40997310ecd33561ad98c308ce06e40b58cd499cb630c1ad4cd593ba33e4608c19b25ae33ca4eec80b1822066ccdb8d8f13ba2642608c7ad2c7e382c0ae8f8307462f9a5c1c15d073e54fa57dc7db276d2b9680d835320252a76294914b2b110d6e1ad8a9d19d52a86a228d5a953b057440588170e370fc444645f38016500a233cb830be6119c06445f3b18617ca2fac795301117ce2f981b90bea1c6a2f9c71b0372205c3fd92f93186353a233c71b1706119c2d793ef15ca205c2f98aa12a122a722f9c4670f8a17cca6b80288be72bec2f98b9382d656622f9cae50372542423381950be610e4514c16b26e517ce2eb8817296236e451485f295f706e45728195102e25c444e8931288a3742572cae515f6205c6a54afb9706205ca248bd895cb0d6c57d8ae497070d6c5724afb88ce1f1440b8afb08262e0c93c959b02e6295452c94d1072e52ba5c1c1b9039e118c3ca816b16aa057429a8f9895f7205c0dc87fb02ba486c5f9446786b6119c572c8171a81119e233871b902e33a2233c1b908ce17d62eb87fb0bea1e3441389b1135a474449d815d2a9517d640b8ddd28922fdc0ca8971113a24c4a228dd488cf205c2338d4e8a6361dc2fa4517a17a10e486a44678f1a5fd20b0c3a302c21e447c141b98372145c2338b830a62172c0ae880b07f2264c5f4453190162e04298880b102e172c0ae9229133225340bb91eb25e62fe20dcc80b0e36366457284670a2e2e0c0ae81b9170210c4446c16b1f1906e60ea815d1016368c2c783a308222bec0ca817726a622348bb81b901b6506c6c394bb16b92b9623385171706202c2d7916b0bfa05ac3d6963f0ace15ec42883f90a62057477f8e0b1f05145e1ad851728922e0c572880b102e2c262e595c123d64bcc6a84847ab96426238dc35b0a2f202c6b1446797060d6c405881708ce145c6d98ddf28922fe45858de51346375a28bc46715ca145c5c1880b102e16bc0b5815d25a24dbc7c4859307e210e47be85318746) (q (ReplayFast.packedGroup 6 0x54b4389855b09f11bde1ef88110816068c1ea9937039119de1ef840b1022107c2ee89f124fa1e6c13b922e8ceb48a44a691eb1f8e2f82331cdd71baa50ac68246338f021b441f39935071d158e4148153016a1e0424cc6d106e30dc41c7407187524acc4799283127623c491091eb0bae200c2b1878324c23bbc414815b02aa02dc36984990f125c142ae87bb00e2475a24cc6750cde4ef4038817923ad106642b92aa815f205c0574399a56623d444488f325060bfc03b8399256a061c09584990cee05d40bc815b10a902be0d185ef083250dc057913c8aa35cc406f4523883e1b6a241c7fd310e17242c492112fe64ab44a5894d12ae1ef43df9237244223e44209899084a18cc3598798873301dc53d842a86ef2ecc649434988026742199c58d00f62932198c34b096e15420e1c5d925d9059e0f681ef2361019607c877306ee0ccc62080650662059c1cc81c309065774394834889873c841b18f1686930cc407c81430dee1dccc3385092bce16b42dd84c3018e0d24315870710661de463f43498c22191c1a4901e89070cc40f68c3b090604e415d8a248907003c19895fb02861d6434f98670f561bcc06b41c381f21dcc620806506620e640e183970666073c42283b9272e1ca4c3395e507f22c542918cf4873307a4aaf95dd0285070e032833101f231043b981c303d657740a1827b0eb2579c0638c9683870cc41388a3b2bb90196620833306ee120c39480f9063e059c0e783b70ee6579428581c300c601941cc87cd18720edc53288f71ff640521ccc0f90ee6142c03180650ae6159428485b522d20edc2f7863f0cc61fcc7fd8721202a0e6447b416782ce05b402181428e430edc1148c3880cb07a4032976e8def1c84c2f4065ac1a00fc03244838666310418f81cf01f21cec65a8ca10de61ca4284850b0ed216ec2428483261a088c37b80f9108a04344bc82ef054608a24bcc97918d231b4c998c588f9b090c3e6803f2edd32d619981cf076d310618f98fc987b0114c744c3b83de07a480f4b159a22345468798491a25091676f9021048a437a4fed1ef1061275e0a3803b02890dde07c86f706ed27262e585f68def105437b48f78736311a032c0f90286031cab695e900c9148e21288f724d2172c92093ad1a3a148c69146f78e5257921bbc37707de0fc439486f692f330ec6218c3d214e310237bc6f306561d9a280c58919c10dde0e783338e5203e4284850b0b7a1402106c9d7223106fe2d883d6830b184491e40ad837e061419980ad07d61bcc16080c710623aecab7881107ae45d4a6f8376837f0ccc0c283eb015a55bc0f486f30582031c418820d1f2e04bc3b38773037e5d4438e87a6837f061419983eb015a55bc0f486f3058208347cb88310c9e04bc3b9880f0dee170c063986113921d9c33681cf03aa1e04065841f0e76043411281fd29be1a8412a98e302d63ddc10996c50e161ca44bc81bf31e20d160af89fc84272c54850420d866606141f580ad2ade1bcc41882c1018e5a8497598ce830b02b410683e907be585c0c2953104263eb47e198e3068a3fb41b18f548427585caa883372c2e0f7c2169611193d0616106961707d20ccc0c28cb52c1a3dd43b182e71ef90616975820d042600fc02496171eaa3ae40c28fc8842708341f4833304265d5c322876a841b0ccc65b820d199201147f5942d041e0ebc22481391db13faebab957110613b66199876b0ed2557c1d7966f2589332665b820d1db233227efc473096533261998c371fbe3fac846822d048a40dc6648ed09fd70ccc11f823d044e3bb4664904c9fbf0ccc8149009049608cc7608ff9199304e466484449f83467c9d74ed9996e4bac1998fc1088132b676c90291d82092c804420d8666083465b8cac9f8309cc664c2e50ed132b620f827708924bac61b8fad1fce08fc7de420d866608349758fc08ee71154656420d841a50b4107803f0666332420f82770ee61112664c333196e107c61b827733763f9a65bc333196e5854b248449199205227ebc66500bd0bb67c982ec9eef415c8378f3320820c2ccb588ce84533ddc76c825f045241bc1139040845308a4bc94f77a0364024123822f1d82097c7fc4cb78666107c7bb8cb69fab3b6480d9009048e3b0276ccfd51db208ec7684fd5848252ca46ac0e910fe235238cc6070e313dde199841f25d630dc13b8f7704be5f927d0c45308aa14140144cc984d259a2056c0ad1f425852056d7f101592a6e19f91a88dd75e0c5f140ad815a3e8465546e18aca3322058c3b12a4d02b67d0833301621b8437583df2c2e471cbc380ad02891bae7d080b10666107c37591c315365e1a7e0d615089132de13b84488dd73e8405886e10666107c37590ad322a2a6e056827702891bae54d955501621b8437586f11f4207b4199969d2cee02a433580d724e2539c004803b025e4bac65b861904460bcc3ac8955174d32de3158f9305e619943b44a9b9f420ccc20f92af196d02c60f6833301620f7c7e088310b5a1d9c36582e1195a2a6ca7340b1866602c4b0b876705c2586c0a240b19f4202c40f6833310621d9c36582e1195a0b7c54d84409f8f4b646794fc187be5a6a7dfc1cf2b413e8e97587eb0d552b2e0bb92e114460e5c496844122ee2b2a54dc76b1f361fac3d3963e8b9b173454d4fa19f420fac1998fbf0de6) (ReplayFast.packedGroup 6 0x4dcc69643619b2621cc26480071b162c549d3836125d61cec3568d8f2ef23f421b0c87312c61324003836110e6362c58a8bb29847103c21f4bb3881e509a58ac1d312c72f840bb93b11b1d21ce264800733a6362a42ac6d120310d86264800719e6362c15c84c9000e362cce985d902d60f049d183610dfa20c441a98e3101a559c63f47b7984e30942fd8c2286c30d849758db286c342e47c6821306c20d7487298c120411bb685c8f8d04260d848be90e48a63172440185308da7104420f99df04ee110a2b1c5af0b76139a1b8c1b9267501b637a96431ba61daa003c007005e01b20a8cbb326f62f3a003cd7300da0544914894d1296237c2b196c50b9621540038b55045203241b892eb062a364465483e70da50dc6914894f2506172c6c78c4d0dee15749a740079ae601b40a888552452253491091eb1296237c2b196c50336172c086989304520dc40648d8f000e3644401932f104e21cc0a9878107920cdccd38ca88da748848f588030dd9001e1cb92eb17c248a44a79283129a48844a591770b12172c9f5935314da29a46c88d7f0dee038c072815b02aa200c41388290f761edc00387890da6258a42ac56308223bdc1d88ec51951158e2b1885493b31ee4c354855a45225348f5819b0b960e141b88b551b2648a44a7890d129648dc2c488090192363c29a9409284a1c2c6bf84bf30ca0424a2c92f71acd1bb699788271e32066c4ec83c88ac708a46c98563061e32a22b1c3b12452253491091eb1296237c0cd85cb101232a47ca83e71b224cbc7778563104d0dc618d81cf01ee4db40d841519ae60c740a887270822382c37641518be22c54ab4806d1ae6054462c873b045248a44a5894d11be47ac42a819b1b1e364465c932f1dde1e040a980b506e232a242ac3971b2648a44a7893b129a48844a5923718b2172c6c78a6d14d23644aab8cb9281620a43f087830d66215258ac06d063a107c11483b1196e111c3ec8276870b2f849bd8d9282a317c458a80ad0de20c7420f822907d24df475d879f196e111497781d920760dbc1c2815104ed32de1fc840f10092c5658a822882a35a5caba956f019a03140f693d902a251f265ac3ab2171316640488031ccd0dc619486f507ce0dc2620c3292d61276613e89d898773e2c15f402f805e356a5d9d00b1a692c5637896da8453402c67941a785fe6014a8d40ed837251ca061c229048502ce06184c1034e03b40594b1186260424014841507c22c44c1e947a96230f8437a8ad9819a5cca53dd92719512936c938ca094770f947874a259b265a9c6c849f1ac8646344ef440391d6100a4ecd1eb244206c441480b52ea525e639980df267e1bec37494fe91ef19b4b4448f5a2fe277a473c62b0df65f1a42bc0cd308d21563298eca89bf0fe426f81ae90734d3c2ae986a8fb30f9c58847ab8a3a635a3ccc6e905160b022b5cd331cc605741d18f84820b056c082438987be1bf47879185061e0a1c8ba82bc80db35cc1c4856b00da35242f88d731b2248a44a692210f321eac33b8ca88f5736446c98a370da232a41f08fd903be032cc4f47999ab617c40ed8be126d20ce46c992b11b1d1c562bb856907661a7c3fa406d9a92364403681a30e2a364c390c8172a8e32a238ac06d14de1c543cc8ca88e2b01b40d18fff16aa06dc204841f189a01d438a8d8f0f56032417e8f151952036c1878287280e0bc4175817d2cb51c56626883b0b125fcc4a792831276252c91b8a6914da502c9fc9557269e5dec66e870b080620e43f08d6730ca239c3c187890ca635fc38a894080db10242c497f3129e4a0c49d83db083e17c45f0935b0fb2364c202920129de239c6c780c900da4bac18a843f03b21c84654406d82ee16249f280db14d229b4626977b19ba66bc0c78d6702b60554036914710b2038c6bf47d997c205dc2c493e501b65fcc4a592370be21ff42048a6b14de0f6c654909f061e0a1c1a082f105d61c2c33494091b1e0ec421f81d90f9b032cb3e95a7313d1eae2058c73065232a22bac575280d1e6618a83db081660f40d1909f050e07f419f82bb019a03149ec8ad88e430a1c065977e8cef0f84143996c8b83073cb94456b82d633cc6a4856b02ba32a41ee8f8c8b673d547c6843907ba1fc47a88f5a871335cc1c485b30bba48a44a7893b1a920f8c2e08d931c6203249a18d8f19521bf4ca287812982037c62645c187c620446ad9229129e24ec2ee85c11b1e1ee497d97f88b830f8c3d18f0f195116ce1c4856ba452253c941894d23d6172c2f88d5b19e60e6c0ae94af247e27640d7817307f22f8426fc193251d0e266a48d73328e0e246c988111ae6177491984df083e649c13b44df8816068c0e485c1096a12fc06d9229129624840648d7f0e2640b21c4c677328e364c2f885dd268655a4919881107d2172c9148707129a253c53780c917c229ac6c781d923d624ec0bb935b27ca1ee41fc80db0dee0c6c9759857071260b42ee8811106e0e3c1ca833f0682080ca08912300fe0874cad865f05e50e265358a6f0f0247943ec8d670cda022413d995b028615ac25983890b66069426f47078b9603245f08d8f26b61ee41fc97710def5dec8088c4c8cef35242ee88112466651c1ef8d930cea068c20583d3312a5b2c97684b50cee58fc37b81cf16aa48a44a58921019233cc6c798731afe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10b46d946758cea3642383c3b11d8919d60c58d730cea2d543838d488def1f1457096828ceb05040ea83850316177c33a816b09fe3d5233ac3b12d650e161c289631a910e160c58d7302821bdc33a8b55070a1bdc0a087090e4a364a384c18b1ae619d45aa85b30e121c865f991611b911c262ea88031afe5c4c5f046758282075433a8fd907ce32a237bc18b1ae61bdc5aa8d491b221c1e23380c88def05040c581d50cea36442ef83e71fb119d63d68d8f2e6a3fb22efcd730e0a335c7f445b3832a066c5f943859cce309439291611c9d0a761cf8b3884530ec4b6d97f732320a720a0c141045229ec0a08229070a02b42abc1d925090e160c58d731b160e145aa852b03b248a44ab888b028208a41ef9947081216cc0b58557088916ce064922912a22614a9087071b25155e0c58d7316aa02f417b830f062a04ac06a8075258e30fa1c2cd8b028208a40c58d730cea651c18d840907be5fdc18d81670baa29bc6c795570aae4bac654909f050e0cfc0a842299b22050411481a32d56062c0a085df04521c2405786f702d635cc2ea80bd070a34b472f815d0bf606ac72e88a30b6626ccc4b47098dee050411481a3031635cc7ff8b550e120e161c28cf28e13154472d46f79b220504114840b0dee2b2437b81412402062c6c5822903463ffc3908287061e1c24aa34971850e037c0fe86ff0c8e0aec1ca88238086291a384c5bb0ff635cc0d18fff16aa14ac05e9229129a488448d858908160f6cc1e85d514de364c06486d70e1213744118d7f0b4a1e040848e750a12330ca0382eb22ca054c0be97152cb51c865aa818b1ae6107c3828cd704ee632237bc18b1b1608a40a08d732452253448d840b07b6068c2ea8fff16aa14ac37b831d1952427caa3833f068216dc143983d14de1014084947b1afe081c4e346f79ae617540d187213272363caab85578dee03222a8c6d70a5a168a202c2870bde501c17882eb0ad215dc391855100c10e160ae98aa8453362c914894d23d608a45f081951b2225c467942298452362c0a08d91070a102418e8c731b262f84914894b246e16240bb93e51b1e036c654855728150e160c58d731b1605046c8838517c21ff41ed8167081248a44a6922123d616242ea819502ee4f9406d8a6f1952032484f8287061e14a436b870906820bc417588231afe1c2c33487810e5e29143158d8f041259f41d880b52d220e521c2cd93045305046c894ef0282062c6c58d73081a480441d922912a226144a585890baa0f0420f8d8f17c203249ad819502ee4f9429486d7080a036c4728ca9119e0a1c18782f10e161cdc75987531afe19ec180946b13e505460fe94cd1c9905066a48d8b0282062c6b98151070a08a42c4819b07621e8cb6d83e925962d546618153072a32a415688f7881e11021c2c18b176636420a8c18b176635cc8058d91070a5b140a84385a45225444c283b10f465b6c1f487f10da219b41c294750e16331c06485290ea11f762d686638b7620ca0a0cd491b1608a40a0818b1ae6362c331956911ee0e146c883e9015a2d5488a8ca9129e5a4c49d878106b60e5c6c795570fb923de0a086631b220fa405698ff0b8f07647ec41419b16198cab4818b11ee36446c780c91ae648a465483e9070a253c941893b0336171caab814116aa330c0a995571952103c914894b246e364c40494250dee35fc0fe810922562b420a0c327039e0fa420794272b3e61d47ff80f70b8257241cb817302fa16c42df818f0fc2019c3368141263e55b4aeb8a1691ef3644c7f81b507f220123abc8f70ead198e6c5881f031628d43318bb39006066c2f08d730ba648a44a691eb24423bbc41484d5099e3a8c48b4a35831635cc51a819b1a9128d66a488030bc2174c20f9229129625348f592211dde20a426788ed1d323a3c44ac3e704ed1ec63f887c30f6115ae89c8ebd1d7d0d6e20792ee8317062c5d9856b06b617645f095772521062e5d9835b112a207c0c58428912b2ecc2b596af1b1e2ecc2b5835b184e1764b90955702ee4e9c6b38895189a4bac2049427195115ae1ad8bb30bb2107c2b593a3146a09da5e7c15d253128d637a832906c226fe2dd85bd2a8d22b69b98bce8ad715ac1ad841f031609da2b5c56b176617649f78d8e8ad72ecc2b581d3184e2f822b5c0c91766074c5f08bb306b615acaab835b176607545aa9791327231322b5c40d102e31621adcd491766565c5d9835b03a607545aa8a3501924e8c2ec841f0ad609dc37a832906c21d9c25f870b115a303460c851b21b922b64048401108226fc456945699932264b528be0946b2ecc0ea8b55146a0d6c730913b2746159471b856b21ba146ca288e508ad728d45d999d30ad532e61c7933d058132de1d895a0946b0d6c5d980c90f6f28d489d43618ed613947a484ea86b72eccce98bb306c20d6cacb856b883e585c21882770872074c1f3816b0f6e32e465b856a997339947a08d308f6f1edc5e74cb7913666dc69a435b976617649688bb306c2107c218827707ce0d6c62cc84d0ace44ea613cd91336e33ca310c0f70c4121ce0d5932102550d867ec83612c291b4e1d88ef686c321cc5d993a306c2565c39d92eb0d5a07547748b2d1dda5de46c743618da60d825d9c4c9162b001c6c5487386c221ccb5786d3076210d477b48738992001c36983b102d6) (ReplayFast.packedGroup 6 0xe5c1d2957318b622146dd409d821a1f142d1857d1392253c941894d22b247ac4a589210b66542cc5785d1030611640af85110afa56c4a3498330ab617440c1815f262e117c0c483a500fa21ac43c809d01cd16ce2d98529019116ce2be89c9129a47acc5687372a16306c2d98c1e8b4715f44e4894d23d6168c2888cd90afa27244a691eb2a162fd45fc85b382be1b5c99c85f88b4715f44e4894d23d633642be89c9129a47ac2d1985b17e1168e2be89c9129a4564c1c859f8ba2350c22c818288331bbc34a876a870b207c0adc671085102566c78037070a056ca7683990f124cdc04a85af0ace4dba0adcd8f02b610646c98399070a4e4c2cf83a901ba168c0b583b909fe3e122d1d27f0f02504c5f0459fb23e2fcc2d9859f1b7110661cc815b075210646c8415b82b6363a202c4c91fe1056e1c28405103e0cc40ad4405870a056c01b8d9123922d546c981a3082a17ec5358a6f19e632a4143831307c249441ea833f068216dc2028109162251ec6bf8d73040e145415e86d10b45056e0ad8398870b363c1cc83850bbe362c01b87bb12c2253c49d95572e0a19b44ab88f9129a48844a5923714f6364c1d48d91281628dc215870b15d5177e1c280dd0db61c821c2c0dd070a356c25dcbe128664d6c6c543859b1e0e1425d80370f764d5c5f080dd01ca36421c2c4bb16aa03747038c03000e0e1488a44bb8bbe363a216c417227a5eac93f40378192363c01b866f103e10b4198842d0b1e0e641d4866f006e2f840bb84bb2aae364ca1992d32e0e563c4ca88af2e0a27043a2884289772f842f385db082e44f4a1a87370f6a4afc6bf8d6723ee11dc33c8ea7122910b61cc83a90cde00dc3e684bb16aa352421692b31ae623cc9d192831ace0ea42a7855d256912ee2ed98f303a2056c25d8d668f9b0e643c4c3a91a9247845f0466f8192363c1cc8b150baa0ea46c5866f262a2d52337c0370f7629ec2efc0dd03b603742468be0885b066cbf14331b24e10a20aac8090bca0cc2071c109228900de6c780c91b220e6401b80e316aa0ea495988f123d63a246b98a6d14d205549d18d6681c70ea4071841903a23f64acb99a10bbe0f840ad44199b26478c5f0415b9a92647c6c940e388321e2420b91c90bae0ea42c78a6d14d22f840ca842d1ae61b5c6bf80e30a2612dc3378c4d1ace1644044815b0cda5e9438594910ae61ed425597bb2e091e2620b87372dca15cca48466f885a35cc20c84172aca5ba2216c41923922f84cdb8cf3032a29bc5348a6b14da624c6bf80e3189a25e465444199a9242545f0807183a2106c07b96e6806f175c1cc83a901ba00dc2168b5501ca077c98a8c21083201c46e8442d873210b401bc5d70752163caab8d8b000e48a42948b6b254e4c0c36b894d0f121e0c33785f923d6246c91087fd10024ce49228af315ee00da216c0dd07321eec36d842d03b6001c7ec99a109920f842ef47bb81ba1c8201bc943120a00da390cd49005e362a1ccc0dd1ab50ce618887cc82b712c4259857308ea115cc56870b136d0556299839881cb06dc0eb833881c705dc746815b02aa179c2eb83a905f619ec21588ef11e223cc8bb922112764faca60970501c603943c487830aa61eec35a93bc88f7163c03b92f480e32b9c5748070885b03747038e5d03b639fa1c2d3e11299062e0fe9019028357fc15e41238822662a06ec141070a03740d1840b03a624940e340dd88f6048c0c58d7316aa02f406e831d070a10240a0958324e2111c1ee92eb01aa2cb4216412382820e14091872127dd048e0a080dd02461ca44248385063a1d9ca82863f081258541ee97432c4e6052091c38502461c862d785b12a8e5852091c14101ba4afc0c58d73070a11ec5aa80bd081258541ee9627165a024c7558123014a57ac08541238282037495f818b1ae62d5405e831d070a102409183dd050e589c17882eb165a024cb2d8eab0e1300244834123863a035477a8f0702323c4a06ec18b024603741c2814103a628ac38481d3081644742b481a32a8e16bc2fe470996aa35cc38280d50852335c7804123870a048c06ec3850e12050406e83850282176c95f83df081258946d940dd87be075406e47099b22032423d8b55031615446b9447b88f605040ea95831acd11ee0a083850b1a0754204831b088a111c1ed83dd072e10a45de9121193110b60498ea8870b0e1421681410bb6074c5e5818b1ae648545aa80bd1e06035474383eb1d725e5c596442d870a35240a0867516aa10b42c992232c2e11ec390870913ee27e4b02816b11591c260c58d730baa4c04b5287b5113222949798cf288f7176c23d870913ee4f8a390c1412446585c57c8af52c0a05ac9b98d348e1305dc2c985db031635cc0da847b0f8a0fe49f188a52bee0574524442d92c610b233ac5db275112ee8fb9592885b5b146c943858282062c1c281d32b0610b471a87090ce910b61c2842d0e4212ec0a0472182821c240a081d32b06062c33a8e331fb217ec66283e71a391c260e986010b62180c2b4892a885b050421683848ceb35cc5aa80bd00ee3c0c7438eb8885b51246c94385870a19d46c8814133ba2d540c58d73017a10b46a48cc91ddd10b60a099dd16aa062c6b9842d0e421c946ec442d831635cc0a099dd16aa02f470f87811b260504cee85931cee55ccccc92eb1dee)) (q (ReplayFast.packedGroup 6 0x322305c28707c207f40a8833f0715122e0ca85e70066174429b815f0b0660248da8177035e1e043c3879315262a3c44c889d113e228c9418931130a26cc9a9818903061ad41cb8421074a019c22b8c57279635c42458491092624e43aa865b0c150fde01983f68a970c4414381a301ee10544c6912b05d60f54178817d0a9619a48b243f792c60d3c4fb950907ee366c3ca920693ef107c4fb804b17d227e64c68173124d27de6cc879512f127ce67e8cf52d4e0fda4b1c9c712c527261ff91b4938f542cbd891b492c7258c20f81db1fb2107c0ed815f318e26de1f08bb692c7258c4c3c41f131a15a40b9857719ea25e4987896c92c703244b189798ba225e44c889b10b4e261a4b1c781083e03dc20a898d02fa258a4c6c1a3082a4a3a4c3c8270ffe36624bcc9351445258e2bb81730ad21fbc9949943072e0ecc2cb82f7309a5c3a4a2c3e52b1524aea848be6924b1e547234907ab4633e49168d968e230fb421446218df6569a291c79f2dad1366bd5998888f360bcba1442d85fe0322152c15f0ba233640d7819517ed00ce01982a5317205ac20f83b902be3e121e1c81f0f5a568c7c142a5854a10b4a7683c2885b00cc74291b517cd0f0e15280330a462f9c0ca85e7150e2a0c5408a85019255240af8583083e174429b842d1b4606bcc048899113a228c3c3879322ee4a0c49889b327d64d4c0c481830d6a60cc1d2898700ce00b422b83c31af211646b697cb1b0a038423c807d0e22251443543c380662a0c5438979195d0a9629182a5120e057c2c180330e4e106ca7893371002159c2d780f722764afc6a78b5b1af235b40cd97da854b0a9448380331a9e33648f588f105ee107c2158987061a32ba152c41b02be148c01982a51b4647a40e880c916b60bfc26c8cae854b106c483815f0b06148c019841f0ba214dc0648d4f033633642a38803030222648f588a308ae1e0447889b32b1220a46bc8caf0da218842ec8b5b05fe4accc018397130e07f44118915124a13b415283c320c9249625a84bf11da178c6c2491586e63db2411cf6b058a208c1c64907806619dc6574419864a106247ec6490965148e019852311cb365ca858be6915b447c06f48a5883e653c7dd4885a412060a291c0330a46210e6a7884319b121f62488fcc8dcf4a7437392c290f7106c1794843a3d62534740480190a2213c2bb990a8f9b106c17847bb82be06aa337c2bd187a0b02019c0330eda19ba3c4cba717ba65745ef476d8b261f14c0e936e8d2b05ac20f81db02be3d141cd8bc48cdf00cc33787c50d0b0ce4a78466f8cde00ca010c1ef001e00840f48169072119bece494ed0b0a2f8a32bc7370052492a32ad27528e517ee7d9830d32521fd410f92488bbf16c40e244b99006066c21388ef097223c21fbcd992a1233ea1c3cbe306672f145f4804b82ca571a019c04b0066107c19981d702be3d540b583871fb10cce20d85930f8a0fda019c04b00664ac42c2803325620cca2d1d8d31b311616914950b129a47ac2ef43339a961b945f141c9a53214ccc6c40338f8a50dc0db841f03be20ec20d93cf0aaa213442895c90b7e204c0e4834d05c2107c0ef96110066057c2e88d510192352c914894d23d6488499c88290dae3512019c4c9066612246a880c91a9600cc29a851d16c900ce0af85d11a961ffc9ee8a290f2600cc23088fd1696239420381a6866716146de83331bb516160af841f03be3d2c0b4803d2e763baa199cdbd1b7636f428c8dca8097012c19981d10b090e1e1c3837d2ae50cce199804a8a970c44ab6967c89b33db483d83ed02d511e6cd884b70a261b5c2f185371132227c4518921123a26144d984f909b21d4c3a8970b1052152c23c862f05f6168c3c393f6866766441999229129a47ac66c80c90bf24f3c6a845f98ba248a44a691590306115c0af91eb19b2488499c81ab105202d436886d708bb13a46a2433381920ccc9e78d9886671f142e885370aaa0ccc6a58add1b010cce2c185d11a9635d466c85471006228c22b89b3105232ac36880cb09d1058e28c83328097012c0b193a507f211742c9913b236a2f7a22ec45d083e076c0af8f5502d62f8c914894d23d633645ef8bd90bba4d0a22ed3a506730fe48da41638096058a102c3e10671058e10281630b2644ec5ef4163840a057c2c185f908ba48a44a691eb2672058c5f445f982be17445f19229129a47ac9108cd917b22fa499c81ab105202d45db86d107c2627a22ecc2b2d9a2f42102c7c502ee542c10285930ce6563c1fc83f7960e2132102c41f03b60fdc3728177032a057c2c187c50ba2352c6cc8a7314ee634cc0481af07f21e0444e94910e5a5b5c941924b262e06241cb83a500ce313c18b820518e10fde0b591b502ee06540af841f0ba206bc7a3889d07ee4a0c188931708423d0a04ec5db28ea202c3d19573144e20bc1d9915e80970274bb393a507f204348da946502be107c0ed8f55009605aa073d14d19b1012e3d18fed069e3d54a3a93a5103e132417282df05d23ed47db8f1f013e0154073887d10f62634463963b1fd2012c7f0845d0f2e1db43b895ab1f850276958809c8b471a1432a86571271027604e85a30bbe228c4d98be917b2562406445df99b22f622d9c73727da16eca3945a3832a17442c1815f0dca06bc4c8889d0f024a0c49893532dc2) (q (ReplayFast.packedGroup 6 0x17440af99050b0617445f1911b131625341fc91eb0e3e064c8a18bb6857f107c4c6857702e615a420a99270346160c4d28423145a079c64b429385260afc2e8815f320a2c6a15fd92716690a4e17d8293083e076c2e8815f320a0afc1a7816b176e0f947a342bf85ee2e9c5db89eb13ce2f141f2828703fa1e8c1d98f47071a053c0a84293883e068cc938415131a5c3c2b481730aee28b4655896d03ce0e6c64b41e79022654c1f187a31daa0ecc1ea87f505263eca0cbc5f9324e32ca034c0690191039e17c819680d3079c03480e70066174429b8b5d05fe35440cd8da70bca0ff440491df3026109c3868713017a02dc47788df11da21841e340e780d2039c0f3839111d20afc1e5d96905fe1ff42f285d10a6e066c1fe91df260e604c213870d0e1e1c4c3c38793016e23bc46f88ed0796113c48942bfb2d21ff46a28a5914aa057c2108407338231143c08ce9193e0ecc0fe82bf0b2626e424e85730f6a50bc38587130f66351a24ec88f12161e048dd87f51a865cec24e48eb82e615dc0c491bb2e750afe186815f0b2647ac91081ab146e02d436882bf05161fcc3f88699250123a61c8806903ce12e45a5439191d201a407381e700660e42411c79519f90e4620f839107e2057c475882303021e542108c4291d7057c0b582ff1aa63dac18681810f2a3272411c82318bd0e461c88c571047057c210439185fe164c2e883b31aa6200c0af8583080e33642a38781113a228c22b8cb3121a4a0c4d981fd061a20a43688823122a0e4482c88eb23761a8c8a748eba80a35c413d8077093b14cc336849c91d3079c0198b5e8ca30ffc0b2865091af176456f48aba6960e2a305c30d2efd17ee05a848b87c207f414388aa880f174424540698192079c034803301ce369c5ae815f05fe164c2e8990515162a345f48415034610a42108c55061a17ec1f092510766037c20398d112e117ee0b58f6c880f494406f840706821f1c3104421874a01d499a92b2880f49441a083b30bf501a606480e703ce01a42108406818b031406693d928f9108617f89b532d21ff42e8815f0b0667043058781032e108414388e917be2f145d383e111ad23a621082ff02be065c3fe99c132d2068c20a88e919de312c1f0925101be63441f083b3061a25c2474c7fd3382057c17f841f11d205ac7b6830d076e30e41d28f8491d310540af83e124a20dcc19f85bb11d20db47c648e98ba2057c2c1860b0f020bfc474982b2ebe3daa474c5d90ba223a43689899136224d4a75818291d3176427548d7876607f4186839510ae39e2210d96933a63292203c7fd0ba2057cc8299c116362d0c20a8b3507c20a1c9288373067e16ec46b8b5108420bdc203885702d23e1a46bc6d732e662645a989b1021224d489f96e1169d10862e8815f320a2c6c20a8b350ffa67045a183e106e6160c3058781139a273c2c984210b2e0e5c1d28b2901be1becc4e45978856165c477855d246e50ba210c70b0e26641c5a9440785ee108417d8b29166a0ecc0fe83e1050e49447bc82bb067e60aa034c0e703ce00cc2e88b5f05fe101c034842711e247ac8ac92211d12235c67e8cb31afa0f840af81830bb24ce40d58457105202d436884ed0b760dca245c9912792288a034c069080f00cc2458bea80d306dc17f83c1006617445498a8f080e057c2c188e911d61b340348925032f0e9403a998680d321a445181af035606640cb80bb10be05e40348188924b160cb668cfd05fe174449b818318ae32cc0fb83e103fa0c3480148d782ca24922fdc3e101be63442fd437383461054aa241f5859241720c8ccd907fa2024ccb40e7832228a40f380330322039c064841f03be3f641f997eb069e17444bc87870f2607d419d82fb1f7a0aa41588299055e3eb47f48fb71e0602640188ac4867731145948c4f07fa069a0facfd9069e08940fe8fad03ea22c446b815f1eaa0dcc7e1833b19b20ff425c86b5a3d623c4c0140e7942e2d7c6cd8d5301ce445a0c8c1e70066064435a8be92a16366235ac19112f21e5435a89f3070d1ad620f81df1fb2271c4db45f9938e2faa1fbc78112f1064620f81df1fb20fdc1f085f90766064419a8fbc8bf3107c4bc8781265226321fbc16b2b22261a0f3c3f70bf227dc0f386b5033633641fe8809333a264444c889d23d6113c46f9237126223c41e383c507961af635e87710b06174441f84250f7e5ae235ac3f70bf227dc6a881e78bca04342e8853702be160c30587871456066c66c83fd333a12e42a3889911462b8c22792371366079c265d3d5146e1ad43df84cb1d9528ae06485d102be64142c98bd9108a07446a3928b32e635124fbc0331b4e0fdc2fc80c90b2600cc2e8853709162fac42281d1251635f46a98add1b1117e61fb89f70bf228a66cc911b129a47ac66c8d508bf317e40644a1d8c861aa225cc7fd097117e63fe810d0bf2352c25cccd907fa226445184b9246e26cc56d8840942f378c29c8e6c93ef00cc1fb80c91b4e17e46cd496383d607a41384939a3f25b82305d5590a910fde01983f70c16369c0af85d1239264145f4460b8c16196e2c196cc8c170fdc50e865b139247245e280c92392182c5d382fb176e0f84188907a8c1747242c1815f13ce1ff418b83b3176e0f8406f81fd0c161b44aa180432d021e0473c465b87ee47240198beb0916) (ReplayFast.packedGroup 6 0x6ac26b8874889f00cc034806508aa108c22799d30c9a1e241ff98d3254a0e9462a442388ba2fac21199d30c9a315c6be995d1ae11156019806900ca131c2e884550be2446c4a6849d24424da45f498990da2037ca8e4455806601a422a84c7a9561e042038da6893b17c49b4869488bb17c42fc445580d21a7c18c96a900ca113c2c994ab2daa5414ae887c300525322227c44f0b462f8a227c3ff17c5108ebd88c2d31a639ca17dc0bd05f506467c984552a3200a2073c41507c20c4c1b9983d0ff651ec41486d105610196032946500ca16740738069006606441c88781052600cc034819107221e040af99d3083e108c38d4391944624dc49888a3135a336493b8d508323674c22787810526369c411815f089e1e04cab83910322371a227c9910336354a225c16505f738ec0d540e782be01942ce99d30066039c3c08a23126e24c445189ad05f649dc5ae932b1af50bee6be932b16bd039e03480650b3a674c019829305f601a4ce9859d0526108c2c1815f01ce52ac1cb844b089e33b4a838d6e889f160ca0c973d00ee1ff4c0d8b42889733bca838d7a884701a4cab80e782be039c21180bd0356227494189312dc231241d28b3888472d3ccae8b2881cf312c0738b5085f70bec6be8b5f1ae24c1467e42fbb2ae024c0af8cb307c20bec1c8cb5f017a06ac44e89312dc235c217dcc811c462e3c03d82f906263b32149c15f33a6164c2e8864d0d3a0e5c3f7857332de12a40338457110a061a032c06900660bec03285d102be0e44909911b0f0225348f5915924c2060c22b82931a8a167c34e8595229e4e22149c5dd0de20a4c99341919902487c71141718b06057c2e8841f02e20644a4a8d530336151c4c88d7d08b21e046618d7125c62d7a0b8c5830ba2177437881711aa633f42a396130737115c3c095d482e3160c2e887a3264e16ec6a981710a8d0e466cd836787220d9c2c185d119ea35d46a5819b333a151c72184b708ae35a459e8d8086cf160c2e88d4b333a151c25a817188ae05c2149c5bb309613b2032c03300d20bec03281a31022057c225836724261e049938945083e057c0b58f5503be484c3c092e3052652046514293883e0a4c677436785f601a4225858302be108c6ba8cf50736113c3c08a2306ce24dc0f888a3035602d405e8cab16ae0f94c28444f928a32aa211c8110ba2107c993878119ea0e6c211444b872201a2032cd9b0b060e440af816b0ba2107c225948119fa35c41cd8ea116be4b8c3c093c306ca144419b8d8927825c7c032444b872220442e8841f19fa35f41cd93270f02108ea18817313190e4620f87a3292a655c21142fb80660e4417d844b1452174488d894d22b2060c22b91eb19b2057c9108a370356135c05a86d108b9112e019806907220bec2258ddf16022bfc227444b8e760fde20387870b0617942e885371a9629d4538819b07fa3364cce854707df226445192371366132a1c8c03307220fbc1fb81a31b32107c67d829385260e6c26394ae87ef0fbc3fe85d102be160cce08cf52fe625348f59159244206ac0c18a37016a115c26b86d109d233ba1f7cda70b065b3467e439180d2107c4c68391083e077c7ec89790f024ca41be95948723105420f898d0bde03dc18f877307ee15dc2b785690e2a4c6c3f78a430d220bac17981ed2cea459476a42b1850e0f8410382bc8553105492883e103de152a149c39b02be4d1c212855d0895079e0b28952839314b4b1541c7872266720d3c0cb2881065e2e88bf50d7a2f4a034c0c9032e04340348033083e069c91181d7038e0a4c0b582ff02be3db420f84211f1a0fbc15782a905620a6477e8f611f3e42fc7b241c782be66143d185d10842071c0e4926107fa1ad20e4d9850f46164c40f8a5914aa31141d987f30f8e1f0ccc98428838f108417f8d5318ae49841d9889d23d61fc4486928311e219b4351842b039235c20d3c1c7034e065c03480330f26043420f81df02d6057c2e881e72a164c547a3839b07ca2ed20f3c2ff0bf22f8c3288cf4838f065c24e81a700d21ffc3c081e7038e218224ec069032e069c24e81e7821a107c0ef82ff24f6649c0b981e70afa269464b41e78b06269467a41a7806601a40cb81e7114a174484b81a7006601a40cb81e7093a229617f88a5223625348f5857d0ba2262c1fc871f0326450ca8e48a58bf217440af990517c5079e03487a3032e043420f81df03ce21840e3849c86770b5c13841c7a236255c47c894f250625348f5857d021a107c0ef82ff0ba2262c98a815f19b21c7cbf083f9072e064c19d88eb038d127640f849c90c300cc17d41e7821a20441f195d924f6068cc93841507aa04242b48577059200a40f388a48d7b0594930419780d251940cb86bd00d21e4e40f87928feb30b43728de08f27161424e46bd832e1af403444c587da131235ec6bd16ae14e45a546bd81ee00cc0af881f0ba20bec24e911b129a25448f59159130a336499c81af0356060c2d280b508ae286c6a386bd1a8a14a42cf84d70b2a45a423e92c109511af62ee926e893b00cc17d8d4b14ea29c4227c19b19b266741fe88090723264444c889d23d6237c91b893111e20f1c35e83c485f7366c29c8d528323174464f8cb3032232aa0cbc0690066065ccc2816b103e10a41f282bf82be3e32149c81f0661065e0cb8293057e)))) (q (q (ReplayFast.packedGroup 6 0x11e66c8943323c611e4cab83a51899113e2c9936f0b5e4dfc6c9442782e6062204ec03301ce0a942138be10b26107c2ed92bf08d2207c241809d28661074214847907da435204ec09d089e11e2241d985256250cc23cc4ff1325109e1528033084e11e4a1981951b2203246c98cdb136a63544538741244228da23cc44f032a4ac423c87811b223524a9a8cda88f34ac4ab9839723c23522234c5c326dd11863e2859315c2297a227c3f907f666946a4442781ce00cc5f042a581ce0a9401984bb274a0fe44028d8a88430fb42628eff03de203a0cec5cb033a032498a8b4a87ef0a1c23c40ed8e4e03b21f7c3cf2b5e0f521e1c3f9304d0aa60bb8926854b039c019841f0e424ac46c58a2517c1039e07394650066364401982a901ce0f0c2c982a5021254049f442a5854a107c5aa99c907de0fc4ce98d731afe145486e43efb3a635cc05e8d930bae35240cd83fd1c3e604c3c082f932ae31321e1c0330552039c5aa8593227635cc2eb837b01910a961fb8d9116aa0f0c0b58cf302ba0a921e1d9d31ae6164c1e18d7f26de16b41b343c396aa145448f8ca9082a1b441f097dd01be4afc6d94367882a04242ba850681cf0d9c0198a7b078600cc15480e687a301040d184150841039e5aa841f03be362c2e58007222a25349108a6f1b2229a4536848307de0f4465483f92bb257240734425a4e6195a210d95328f90fdecc88d9287df2d540648d911b16175c003837b817a27741bd42a98b3a00cc20f872105520f4620f8d8b13f233ca154c41f14de0aa465443c3878600cc6c943cb8462411a1e2cb0919f50f0ecc8836687231bf4989438783d607b417543678066107c39042b18ba224e20abc6f122a644ec2b293a30bb244e425f9145271a235c2348361055e524a035c5df0bf90196b2193a711e900ce1b389c900ca01ac019815702d6057c1c382a5b31e3e62035c2b100cb0a940328da300ca00cc0af816b083e44641dc83c280670d3c019836707fe06540ab85d102be48d40bb958f31a657dc45388a923d64564941806b03064a6431c84611206263c3cb876f0f7a667a019c34f00660e441c3c81f0b060d9c03285d11a9e2a145408386872300cc1584387833620241fe8cd91322226444e88df246e24c41e383c5107e210435d87710f7e6242158c58300ca055c1b385e50ba214dc6a782b1150a2a041c8819b07fa33642a3999d07961e1c1f742b180ca368a019c033054b01942638be6806701945f38415054a00cc0ab836700ca17446d18d7902be02f40d5889d114624c44d98183313232bc36884d107c2494418982b1148e3e22019c2a502ae043401989e1082a068c0328a83070e0f84143925106261bd4160833f01890e1e0328cae854b01945f3806502ae0d9c1528da3019265a46bc42a5882a00cc9d182a5021244ec2b49406854b055c1b38065083e368c6c28d6d0192057c29080770e260bfc21088730b2e32bc2fd8e2c85270f8414941c78052577a0abc15713920d9a0abc3d1038e0e1c39d836700ca055c2278bf708460a94404999d113247ac46f923711e20f1c4208427084a028c1d290a282af160c18f803306ce179403285d10a6e03dc0e88845273e05146d180b50f76353c6c288991146066c2a3999d096e26cc22b8d790bb2055a0e3c1c707a301945ad41c786ce01941c383d1103e0fdc22789ff14022fdc21182a51012071a1fbc033108a0d9c03280c91a9e36141fe8cd9252e67421e8c36700ca03246d184b91a9d0e1e019806523922f9a1aac9a703cf178ca444157900620a447686d1096a1392019c03302ae019424e81e71a9d055e1c3803300ca0fdc24e81571a15079e40483fd02ca1744930889911be0f448f588f1246e20fc212854d06aa584a019c06507ee127401985d11ce234fc0f38de6893b0fdc1c3849d00ca24ac67c449d893a131e0329927195d12761fb8065120d11762d8928888ab22ac1c64157a23625348f5894b246e237c2e8819b10120ff49d983c7078a498441f884101321aec14181570f7a592a227c3fd07fe2fda211c19503362fda1fbc36700ca17441c3857d2236252c4a691eb07ee113c2118be716b606541ff98b3036204444c5444f80ca210a211c3f7070e0d9c88d894d244201942e8841f150e2d6c20a8b1301b604246c2851f0cce32bc389992724a203246d1833f01cd0fde1fb806511c90fde032884300ca2a1c20f82a9195d0e1e0328d9686cf00cc0328da4852703ccaef956d040e550a0b8d281299501a63e387c32e610196019806502e20a4c1b38397083e639c034946503b611521b3c44f17d50a4e0af80650526107ca3281db265a631a149c171072e0194019836731ce01a6034838733a6160c0b8806507ee1e04149878907662fa4a838bc487ef101c5f4438782e201945f1845d07660e1a1b3c58302be0e5c2e899c517d505c603480650066108c1fb849d28ca05c49b4836682e351940b887f4893b2fac20f946503b63da4cac83671f92446c1d2894d1b422ea222ac41f1fb50fde1fb89c907ee108c019844f8dca354a1fbc42300ca2fa40198beb00d21cec1c885850f020fdc14999d329561e22211c065083e108ca3281db265a05ac20f99cc884701a4032803308aa108c227845da236253c941894d244245648f585d126d22fa44f289e9174e62640af8183074a) (q (ReplayFast.packedGroup 6 0x56c5b492a913ea10a44cb8b6307da456437e8eff030616eca1043fd80660ea40ab87b90a9e03221c2c15700661ee441d80af07521a440ad8b450a9e1e5a0adc199324e03920abc15702b6039404e8095103e0a643c0879282b703949c980331076207c05783a902b61eea0abc157013a02542e880e5103e00cc1c2819b10125b641fe84fd13720bdc8f588e127660f1c05a827d08521bccc2e438582ae03949cf809d012a00cc1c2815f07520a643c0969324fe035459b8f0d1dfa0df4784442da1e6521c789438582ae03948a983ed0331055e34880e5273e027404a8033015e055c2578459070a2d140af83a90f79055e072939f013a025401987b9015e055c2168359168a340c03b815f07525c1428d8864895f039440f80af02b63402216c66d01ca4e7c04e8095015e1bc43b582f7085a12ec5a2442d81ca027404a8811264e0d963c08298866300cc257819b01ca176c1b292bf066202742168037103e02bc0af83a919b2264444e87812a9a494c38886ae895f00cc216833106ca032407285db257e02748fb8037015e057c1d482990f02494c2578f9d21920df40b544af8d5e19e493f8bee866310b40728331095e52e407285db31e6027401b803302be0ea466c8547177e35c444e84932a9912be19881d101ca5bbc6a991c9066110b607293a10ace4e441b242b182be0ac21b2c33101ca4e7c5f5433186620d940728033013a025421685c52bea057c1d48cd90a8e55ac5df8b1b0192227422b855d00ce495449d954d0ace15cc954866d095e2d3a2e2cb4b085b027404a8033085a19c42e280c88ce3027404a80af19d2039440f82990f021c4492944fb94a607c225dca4103e110b6afa80e486cb2d7c072881f08520cc41b28d53085a027404a84bb09db171401944bb961a07c21b2c09d012a174407280af00664e4c1b28d211a1a057c27d436581ca0fb404e809527265a4c8a987811afa0d94b468b6e86cb00cc0af83a916fe288c0cd893710d213b214cc5d1053200ca198c0e5103e107c1b298430662075a1b2c0e5103e10a4072992717d50d66072867103310be60eb985483333a44072c0e505f20ffc04e819901290be61ac8be906b20be48e4836501c90be61ac80e505f20d963488d5085f30be420a84bb013a02541ac8a8b16ba2a341b282f705fe0324214828707c2037c92883730dde0d04328d1650b03087c17642f986b2027404a8b5d151207c417c8c5489770d640578cfa832f00cc0af998c81cb065c2e880e5073b06541ce4199a9f200ca072c35917d203940388198873b057c92f80330b02057cbf740e586b203945ae406d8dea01b40658c3a81cb0e740cb80e50dbe194425d97ed23691b7e0728365032d19466d380e5873a0434019841f01c912ee17f94ed01910e760cb819906b20e745f4810d06ca0bfc17c841b1aa200cc0648c5529e20ea45df857300ce5264b9e439d97d202bca76836505fe34ec33b84288533057c1d4829886cb2a240f843598d2a065a14cd20b0aba4bf20f8c0330752057c2e88581193610ac2ae817502f223c447992fd23d6456494193b90f1e06ac0c18187092628120ccc1970d2a369a0cbc09d012902be04e80af0ca20252057c033073a02740cb80af0e7600dc2c085d102ca1e4446d836503e20cdc1a7816b069e58fc572419780660e7404e8198815f0d6414c8033013a0254999893711461e442c080af073a0d3cb0984bb17f657d40cb44bb812a05941a7816b2c7e12ec7a243598532207c019809d012a16042e881650f220e741b2833711b607c41a7816b083e1efc21442998066027404a81650f220e741a7816b083e0a62057c033073a0274057873b006e4acca149332815f00cc1ce809d015e06663dc9417012902be0cc8033073a0d3c04e841f02d602542c085d102ca1e4499995b929a6584c49885a7017a26b46be92df08520a646a285db0ce202bc60942998f5a0ee47c14199899200cc1ce834f013a107c0b580950b0217440b287912666236cadc94d306ca584c49880310b4e066419b89ad25be10a41ac86fd077207c47bc8f810c6e1b7c4b7897309de1b34c80893f1ec60be414c8f568f7f0d3c1f283b920290d660f8834f02d61eb41dc83588f7b01dc29388dd030d1eee67f87151a411e5e69e87151a111e4eb4984288aeb15d4ca647899f42579a21bc4371c5d1e1e09794928edf1d0c89645478ba2151a27ec4fd00651c862b78a428e3708e4c704715a5aa00ca372d31100650646229819086eb0dd477c46cf805634ba35ec8191da91ad609689ca8c9b674c3264261855a098234ad92100651a46c8f8032830717440c14635805a18d2333c631317519464d180328c73449401945fd92c200ca04ec7cf013917ee4b1995a868f55fc1a345a586fa665225ec5a50979177ec1e94108b47258c638459f8a66281a2cbc1a330c516168d788308a8f160c2a345758f9e34622b4c51b2f7d152e01987cf083e0ee41d48fc489ff59fc6a644eda7763702265c3a90065131e27a8aa4898b044475844bb83a22d2a25cc74b21bd127620d80e689070f841b94479867e4f02227d12f06910a3e40d828f0d9d00ce04e80331b1d0646309862503210a9693a885281cf205478d409d8066039c152844f013911a640789d2889f164c9b785af26fe11a4a32844f17c211e43c092071b21) (ReplayFast.packedGroup 6 0x3b7c08d8f0c856b02d422b897e85330ff415a8299074633d21f2c0f5208d0e8e1fe82b505320e7c6554299903e10a41d1829917890e8e40f8429073f0fac05c42b588560ff40cf8033056a32821afc35f165601ec5b8435f80ee01d463041558a26055215ac15b02ba0ad41f2888c856b0ad41dc8ead072e176c0ae80331a822d340cd8d5b0ba226a403b92bf1aa90ad60ae888d273e0f940ae80330662066c5a6845b073e0e8c6238d61061a05ac6ad89910f020d7c3f882b531d6117222dc16b1f09114e9788d5687fb0ff422d845319e913b60af80dc88a70ff422d8d9907fa116c22944df881e666a229c4531b35136617e80c8899710f47ec44bb873e313a257d3fd2531117e1b28d9688b7116c22f8bc4857f03740b582be891b057c17d445f88b62fa422d845317d511767b68eb502363bf222dc1d31ed20372229c7fd338203721fec3fd085700cc67543fd8066358c04e87fd33820ea60198d5a874f0dec6ab43858066355a1b2c78d02ba391c4cb888f2a950cc60198d4085ff00cc6af42f9834a46da154c40f03a6111214cc3eb03a63f620cfc0331ab906762079581021257ca0ccc0331ac5056e0198bda81cb63ac76f40b995ae0372053cd170f2a382204ecd65006700cc04e80e4806700cc05c8bb6806702e404e8033033a17f44a691eb0332327a019c0330752029c04e841f131a05cc0ad819d81720be207ac227204102e605c809d01ea17f44a691eb0333336404a40f5817200cc84a86910752029c04e80f51b362f8c405938f019206641f6809502be0a6466c956b09da1e0444c889d23d6156c2ae8b571dfe248449d954d11e235d4954842b1ad21d3c3a29839252636020ccc0a7017200cc0cd809d19ea56e404a410582f6067c94740f58172029c019809d1b32594c04a40b980660ea4053841f020a0cc40cc80f5055233a425d80b903b62f64246819c817304140cc8331101603d41548ce90976032401983ed05fe3bfc6a28529074e295c52985fd129a45648f585cb0b1e0ea4053809d083e106c04a896d02be060ca40817302ea05e4280845f251e064c0928cc3017221b217fc09d0f021ffc04a42a98552132c5ec40f58066163c053841f050e0f9420b9927228657bcc1e81db0b7a152c29183590c26114c01489eb0cae14340bb80f483330cc408280330b1e029c04e841f1a96105c9ab99270332450c06481db091a05dc0d28b5706ca0bfc4d283848333202c053828707ca105cc9395ef07aa60f44fd85bd0332148c1ac4331820a00cc053809d06620ff46a8869501290ff6053809d083e1b6c04a950b0d2a2fa2198c41f1a961b6c19841058066163c1d480a7013a107c08284af0b9617f44a5894d129e48dc8ac893b07fa354c5298a570f72600434d970517b21e042658ce907da117404a896d02be060c0b985010926116c94744cb8bfa25348f585cb00660ea4053841f295e18e40ae817309bd0ff62fe894f127625348ac894b246e172c019858f0752029c04e83e5324e02544b6950b02be0a642fc93b9030615744f289e907fa1404249914308b70fe4372845b0a06092c3a28653100e57f2257c033014e366c6a59927244a2f8a082c0330752132c2e585fd129625344a78957246e488449d88f9020a35446a9842b095e1ee4b8241058996029c20f8287020a0f8450180330752029c04e841f131a05cc0adc96d012904162fe894f25060274053841f00660ea41dc815b20ae077c0ed81e501ee26347998173013e09fca96899923ae232451e80510209132e0538d990d2a362a25dc09d2d261e0414c80948663107c0ed8330895f19b417b989928161b443a5870b0ec603221acc73310220a1c88f835887fb11743c0869b17d50e7622e9142870b029c67a436587c6105cc1e93570a461ccc53b80c91956447c456933f301a51e4bea8c4f239646dcbc6435989b251e2198d81117c50be60538caa83e31c4c3d54199814e107c0ed854a832f55843a8415b883e0ea4be0415785ca09ca053c09d014e039604a85d1073902be2e885d51ae5029e01983a90662055c053871517b1029e072833102ae029c2ed92bf17b9029e072881f085200cc1d480a70066056c39d809d006e0cc40ab815f13ea2f7a053c0e51462056c39d809d006e0cc40ab80a7015e0bfc27e89ed03e102be3488b1c814f0cc40ab841f03ae03942ed8199014e2f2c58f40a781ca065c05783e30662055c20f81d7099613fc0ad82ff032e02bc07288110662055c20f81d70e76027401b80330bb617a4143815f095e2e9c245830d20de3d0c74580a70b4902be1988157083e075c0ad873b013a00dc057803302d62c641d48bcd05f2057c17f83bf2b4a3d0c18680d48333065c19881570066056c39d809d006e0664590815f075227d20ccc3a90f72153a0cbc33102ae107c0eb93a717ba0cc40ab80e5102200cc0ad87b9015e065c1f1819902b61cec04e803701ca0d9477f4197ac6a2c620adc15b0662055c04e80951076425c0cb415b86b203220abc38501ca176c348815731e6056c6a14157813a02540ab815b07f912be3dc91410cf621a44d0970487fb1a445a5869105fe13ea1c2c385108a00cc04e809507521a441fe81570cf24ee44338d4682af055c06443fda3920e161c28157013a025401987b901ca176c40f815f07521a4414c878107fa))) (q (ReplayFast.packedGroup 6 0x411c87082f51dbe5b2418f843321be08dc252c4cb217110ce322877d0d5a66ac86e90e3094a417439f88c521ad0c7e43696c885eb08d417a429b80723c34870831f026a411c14d8edf05570aac86f823705eb079485c42ab8626592214dc033047208d485c90dd023a3f6421e8b7916f62dd42c3938712c104d68239021329608ac1168edf21be1d7486e90e311023cec09a81e59fb210f40ef413d99ee592432787f082771f1473e947280730aac01c813b0636438416590e3208e02a414d90c71fc600ec8108edf04561a0a09dc29b027a0cd201cc039026204ec870904720ba3cec86e8edf03c60c9c34a9021142a45ec86f862d04721d2463d895883c700ccc14416d8066384201cc2ab2d920c3c82380d502da408401c8d9d186e08ac76f416d8992411c8708a15008a599c8bd90df041e435c3168a3903ca183476f81e302da08dc85c4039a08e408461b994b045a10cc86f803905e90b4ea3a82d327490aae439831f0556285486f90e101aa07943b0487390ce0ca461b886d8996652a433c31300663282432c645233121862998a9886a7508c449435186a240341a98f5c86a30d441ae8f7090b721bc4bd48598ace65e2340c6590c621a04ae990a48f670b7c073477184a609443b84797822e3ca23c1c1ed0d9627f23bfc4112fee3bda0b8c1e9250205c4924836b0efd1df632291968d7317bc35c42458d6e18b41224771acde110236fc65f0c8a1aaa36ecf211e5e0d5c78b426384c63b7408c8eae879b0f343be834c8d671ecc2fec565227515b62b685b7109511368c3984486eb19943f686de850b18dc45a833c84c7048408a8f348417408411585fc83cb18b426482cb20ba079435b86dd204201141558263044a599c105917b21ca435c22682cf208e196435942638dba4084165905d0d6e13243b88edf059e411c32c82ab04c645ec86b979b21ca0b3c82382cb20ba36741698f3b013e086445e88c711fe0a148ce83c119aa0dd47c64771859e411c5f290dc8dbb0b3c823822d059e411c32c82cb20ba1adc8d6879684db18b426486cf1172218c36e874921b90566244886f1496437201cc65f0eba43842648a1520420b2c82e86b704da08941158edf05aa3cec02a809f12be232401c877121ad00e601c815884db285481082cb20ba197c3ae82d51e7665ac458833d03ee3b7c86b826d0ee3129450e46d98ca63b7c26484e121ba435c63d87430c5e2b0ca71414d83ca113446388ff10b20a148ce814d078243944ae90a088cb18f401c822b00a61244c6e960083f7097c76f41e180a2045c074416d82760cd46ce843305e9056648086cd03c2113431e846510b607ec0a58159069e05b47c641e3a1ae113487090e321be43942649647208e078c02a8d9d1e751ace11b90b913860dac3b88f8c83c7078c39e86530d66580468d88bd12b625043c186d88d071acc34188438e7e4372341c2c90d0643723b8d0a1233a1dc4a89483f9e76220486e48238e8e032240dc1331fb12056170905c900f1ad479d4805822241b2400c6b7283e230a182c74d023241c4182919320d100061138637119a25bc4b9918f0d9a5804000893e8cd70b9458744c78c960ab438190e30cd601145068a1520ba35dc112824f21be437435d8f3b208e1d0c26347f58ff23e323edc1371fb11efe16d876281a7035415580d321b91ef61738f3a8ecb1d3c7e0471b8c621964557896512ce463c459821b00024442380d63300064442341c4c71e75190e76f90d718f600b43178aa712d658c2297c4d1138914a629484a38a562a8a24fc7651719091632c86831292230a069d0210f7a435c02380d3048a367c251849f2df1034e02386371dbe00ac19e88b7117221c4431894901a614bc32190df092a1d2438d8683208e194c3dd452f9dbe5154244807d00a2014c38040d3821a14ac29a80d30a5e1b723ded0210c6e3b7c24884d10c6a2714482822b12ea411c46687bb859e438a3d5c2e121c514be35b905c8a5314bc2948b848f2f0b5479d41f58132025c0fa452f971a14bc5be479584be411a3c9d0dd21c21dac2688d9f21ad1c5609f8fd88e231bfccb188fc84ff2a9cb32827e83eb07d479d47019e761b9616690468dbf1fa403046db85c23cea357c41b0e4e200234dc54316591a561158c368d2300ecbb1467198f6437a32dc30f088918e67b98e270a4a38fa309c5ad0aca4dba072c233044e08c486f80e5204117f616790468bf31e2c3ed45c58ba662621ffcbff0dae30221fdc3ff1bf60fec6e343ff87fe10046d545a58c22187c3804547806617542eb8df889ff59445ff445d896e1c4c289845c895f01dc2c6890d250612ba27cc15f0a6e066c2eb9589134e26c447688a1126a06cc266818288bb179448b8923137264f427c413d827a3f6215fc2311ff10a660198c46815702ac64b8299195502e61ef80b8853300cc65084fd085102ae055829908ba13fc2a382bf07d633ea2a3c5470a970f7415f454789da266c67440ab8532117405584fe8a474d346a5450da3b64faa055c4fd01ba02ac1cf82bf07ba354227fccfd08ba057427e8da707d6223227ec65b01b9117614c80331aba117427e803328ca358a27ec03319d6196c6ad445d806633ac019845d1ab513ee85c95cf21a902ae0ca96a5015511760ca80332b72358222dc0331ac10ff60198d548747) (q (ReplayFast.packedGroup 6 0x4de08f81111e6904d62ee866317490476aaf94f31419035e1d18ecd1e0a047483a40d38f361612054cfab22460352053d1ef0cc1028637c86e680c30b4cb1140358c7e61ec8b496608003000401a82db21c2000401a82c720f6438c3a080c9058e1d9a01cd28100c100d6870803500720a5c83d4055849a129201cc0010f7643844218035800200e401a822500aa093c12982511dbe110405382e31e75015601a82250072438482e86b700660004810863700aa41ec05480a121c5028e12e80a281530c0c46988cf0d9a13bc38040a18142096c051c2e5088102861128edf014e1ef204cc8d30d9a5b7202ac22504ae0c84196832f1dbe2cfc14284c9249d00d6064803520f6417401990e1000202843b34035a1c2417401c8035063a0154265830f217245ec86b809921be093476f8cf7027a193c3eb8ce2813328544628f0c806b0004810803520f60af461b823d047e026201ad05d204200e400087bb21c2000402a84cb006901561878c36806b42e412082cd06363b7c79d805b2dbe46fc7c688c906ba00d201cc0010072089402a824f04aa094c76f80a71e760b9c01987631abd015601c90e120ba1adc01980012042328416182bd04b2095c192832321be3b7c708826d01a500e682e803321c2000402a907b007202861738f3b2c7613bc46783070232437201cc03900aa00cc65082c1008a41ec82e90e11d323a7487180a92172633c41890e50ece384470a85cb10425b240868307119e13bcb1980a3014223b44a59228815300cc83d80010ece31ac1248247013307ec86f405590ce0bfa01cc03319420af40198ca106225b22002c26305563b32000c039044a438482380330002085483d800500aa3c3404c90df0e9604dc79d80a9060a05b204cd07b1e1a089404c8f3b015209a4cd640a9a1c241ec78680332042650417088b321c623443a08302813300cc11281ca80ab41ec019904721c2089402a90df0e96026479d80d7015204b417081e51dbd035e86f9047044a408413a812d00761c6c2449438813300cc09b4055a0f6438414b907b044a015479d83811dbe09bccd64005842a41ec01990e10072089482e86b7000a3c3404c905b217e427427790210236233c76f830304d612e2002c21520ba41ec019904721c200e4112800521be1964316874b026a04dc4008edf080a3cea002c215000a0af4823907b000200cc8708039044a09ac1348edf0882029c0f18f3b05d2438a002c21520f600cc82390e10072089400290df0e9604d409b88071dbd001610a905d20f6411c8708039052e1adc01982250606015446988cf11a23cec36688bf09de256c35a80a505063b7c002833d0436408483480450992035a10ac001062a00e2000d04721c200e4112800121be196418f907b0e9600cc10b416d900a3cec0198edf089a1eaa09ad0e120f61d2c019813482b300ccbde4001a1c20c7c83d82970001029e83d803321c2417435b823680030c7c83d803902b21a3434f8033208e089455c816d0002328416282c103fa09ac68b8edf089a438c3c18e15014e118a0acc0330072089418f907b042a3c3465082c504d63b7c08d815911a60c020acc033063e41ec82390e1042a3c3401c822519420b141358edf03c6438c32f805304d20b040ac91711fb23e2c0ef4215863e41ec8708039052e0006823800104d63b7c029907b0066089410a830280034384823907b00aa3cec01982252042328415e83811dbe3fc426482e121c6000486e43818066078c3d540558066089402a8381204209ac76f8115042a0c221c0c0330c6e0c0c46988d10d9a22fc4ad90a903ee588476f90d720d21324237431f80665ef401c430584ce66b217ad19f30890b46cb591a4815302a41508fe285571e5c83a429b9016570a072c87910d500e601c904701ca41ec87080c9052f1d3486e4237822a43120f2d0e303c71d0422640e581ca1dac83d90e100661a740f18c3703ca3b7c3b390dd046e3c3416084d5060a1b6a11bd0dd20f64384b7a8f3b060a13243c941e58d3a078c39d90dd02420c2c46988d10d9a22fc480895b067a18d481090d723021324834963883c73a7c74d8227046208bc8108edf217200fc3f687e90122016602c915481cb03943b54137a30e2b32072d07b21c200cc07281371dbe1d9c32f8fb121ba435c26883051e76206c86e865f1f62435c0f1803f2ec5078e61b90e120420b1429784892de904de61b873b00a6113487190dd02420c2c46988cf0d9a21bc277833d20421b7c244815900fa3c3400182a12c8a4172072d07b044e08c411780e520423b7c85c838114323e348728f9b1f62435c2a18094826b461c47d4039807202fe18d81e2807302fc01c8c37061e00cc6358c69165614d486e40bf80720c4c61b403980723c3482390e1026a02fc76f81370e2a07948708f0d017e3b7c01f813d052e417404c90dd09aa3f64b2288cb157a076479d81b7022621da09bd0e1208e00e478680bf1dbe652c38a81e4817f08d401390b91fb20794086813721ba3cec26a80971102438c16580bf20b904d601c8f0d208e438414d8237208e04d41688edf0e2a04d4155904685a307a411c90df0eba191486e8a0921c6581c44082d11e750a6e01c8f0d208e438414d8237846e0bd438a8ede85eb08ac11c902121be1df48718fd9026e20fa11bc0391e1a) (ReplayFast.packedGroup 6 0x3b7c019904704b6438c650881500a600cc000830104f2234c46786050c121b3427796dd20b6408415b8f0c807341ec0138edf0066000479d81150072437c86e874f092a2ddc6f48fdf0285039632c8278807341ec01c90e310464372051d07b1e76438c76f811500a200cc823865d04f100e676f8f3b044a00e4823825505b60266810907b022a00cc82e90c50602181c04c40398cbe000435f863f20f63b7c79d811500a208943b9805503da00e4315875b24ca16140699127228e084439c405584b241ea01cc03300020a9c151827906023c34810860530fe234a013c039063a00e401382cd1dbe3cec024802700720b1c82e80e500723b7c051805521bd028e0518039004e3b7c74f8e9b000218fc8e081172042090409a4117861e52d2072cedf004e00e40518f3b022e438c07290df00a2437424a876f10b608da072c051000218fc6c68489058e417404f90dd09ea08dc07281e0822f00e4167802681470c5401c4049822e437201cc0271dbe00cc000907b00721cec0518049047a092c81090df141a1d6478690e321ba035c09e8f3b05b2417435d952920b504f639d803300a2025c27a80e910f2233c183411d89121aaa024c0a30072009c0248f3b05ce3f5c3b44049814600e439d907b1dbe00cc0008115023a438c024830911a6233c366886f10f204f486f864304da0a8c8bd413d80a2000431f90dd09ea08dc07484890922025c86b8f0d09c2515208ec11500a21cec01980010eb2437414190de814741ec76f8235004e028c01c873b1dbe047414a90de814700e483d80271dbe3cec08a80a30ed23cec83d8115041e028e11280010eb2028c8714039a0f6009c76f803921be092c132813d01b60b9c12b90e30e8a32240fa8b2f046b048486e41f5839e2ebc0bb858927c904f6132907b1dbe00e486f824b004e00cc0008f3b022a04f48718745165e0c2446986cd009207d436c814283eb0a14000413da0f60454028824b006619a416d82e520ba027c0fa907b00660004506813d1e1a13c411a42658002009c13282e721c641ec76f803921be092c14b810d02363c3405286d901a2011479e4297a0f60b9c8718745052b41ec125803305c60c2422088d304a21b341364265a0f63b7c01c90df049600cc79d811504ca438c32987450612234c4678969128e437424a84f50e3258c2142c82d04db1b3c8104265a0f63b7c79d81150072083c0134261812e08d646a91aa841f41ec86f824b00661dc40fad02112ee1b3a01cd07b004e3b7c74f8e9b0002199431f8039044a091c353813586ea42e201cc0270cca41ec76f803921ba048409a805f023b04740134135a0f6438c86e8747000218fc3328f3b09ea028c64191690d51047612e82e30881028e12e844105ae012683d80332bf2417201cc001014600e2013c027063a411c76f802720f6012486f86590462014c01990dd024209e2024c231006600043ac8284804f411c76f8001023a09b401390df0472012487181351e760b2482e814d1e1a04c415986d901a9053611c81f5149d04d611c80532c5a230486e8871022e125411b404985aa3b7c11c80531e76437408b849518a208da013c26d023a3b7c8238053000218fc09a82c920ba0b5487186bb21ba08ac78681f5004e304481082ad041e45ec02490d71f1a134c0a68fd9117a10f4b1e8235217108ae0008131141a0acc6bb80d52042011c264846521ad04d6000863f04da04748238edf1e760a5487190dd052e08ac11a8265204242e48e682ad142a098430b8d6b24da45ec09a429789ea045c02980012c7a2304438887f046e03a4248809f03ea435c82e990f1e190a56000863f04da04748af8295228e0c3c38142958cbe1afc39c830f2d8a1d6a132c001045608d481090b9055a0ec4132426da08e3b7c019907b046209b4142d0e304b64372136d047023a3b7c83d823100a600cc13690df21ba04843a78283892a0c2c8dc823684f3469c10d426da0f608c402980330002457c86e848902422b0411bc001149601f4786802b141a408210bc7730b2a1afc8a3847d0a0e51747b784ab042e11ccbc2411d862a04720f2c4c9092a014c00088fb1472230486b887109c2292c786411d846e089476f904700a600cc000907b21ba048412d90e303ca437c13a874f092a04741858f0d1a52234a12dc12104d90796000865f0d7e0ba40f284450e7203ec08481d8846f0c540199047044a3cec83d8edf022a43743b290df04da438c0008af1046e096a136c74705e9096e08a86bf03ca197c39c86a509e2122418088d3119e21bc43c8aa70006078211bcf3b1dbe41ec08a8225208e00041da827112c609e4220868d0812096436282a3052a007c11b8a2e84b300cc168905c84af0b8c22240a9a23e02a2127c49f172900e6b2b80190cca473431f86a90b2a07ac35f853d2c3e00e210bd1ef0fb9029e35f863f042e17ac33481eb2a4a457c0538721049d029e9fd85950ee616b4053424fa39a457c29e87e90fda4d52126c66903d61cdc335423781a647bc72b42178d7e658c065875a842b00cc70942118e6e00a40f687b283f738a471c8e450a1e394a0f2c41108821dfc9759524827b1afc0f4864b161d04de70e8638822704f409b811283c700fc10841cb8c6200ac06c416d82f663ea09ec13d1de1044e794811320e904f678281191e15))))) (q (q (q (ReplayFast.packedGroup 6 0x565c0e881d507c600cc2e8815f180e0794141899282df018489d85932b2e07440ea816f012a00ccaad80a317b506a68da8bda82df018402883e32b2e07541f68ad480a3018489d85932b2e07440ea805102de0254019863b3012301a0b7c0612b2e0754028913b0b26074411880952fb20a52028c06100a203be89d85932b2e075422d405180a244ec2c9823080a3018489d85932b2e0754028806d8066385a028c0612276164c04a85650ac2565c0e881d50bb24e8c028806d0d6612fc07787250e561cc48a2816f025e4e34273947f15da1924007800d07c249d40d481c280db0184acb81d503a244ec2c9809500a20a542b393a324060fcc03680cb0556602414b8295012a1e3c08682790cf2146487e8f130d5a08940fe8323204e421c85288b311a200cc18042ab8066380a13cc2791bd90a5e0198e14852b00cc604406d87e60cacb21917f00d9014601980511c350a163e28593144e0dfc3fb428387f24ada13cce3d212a36fa130d0972c9d08d658d9765236a0372071d9911a81033e2f880aa80c3674c2f880cf00c244ec2b394d7015644ec2b291450bb24b44b0b81d30ac212fc35993a307b60f9c071800b001a06a4394872f03862074bc585a511ad038e3c3947e80c309e45ad8279019e08d4a2493a301ba160c0af80e3103e0a0c030826124b23072141c15f27460f6c2119361113a4a0c1418e2b183a05dc94c428387b6108c9b0889922ee0f9cbae8bc281c7033c06e815f04f208d4a2493a301c638f472c83d9186509e6067823501f203740af944904f200e421483e702d61eb47a9879104d909e606e9449087207dc0b587ad02c200e4136d7d917ad08560ca81770429099605583e7168109860af806104c224dc4519361032a108c1ee8bc284c3057c51194450aea0f6471e425b87d202aa12cc42907ce02aa11ac0cf0be2565c05581f7883e225207cc81f01c70fac21440e188ee146c2f1858f02ee0384a25856913561f542af40cf8bb208d4067913b25a2166c2b280e2819f07dc22d80cf046a0964064809500663564299803308f6242c8f5915926c24ccc0cd80f919d50966019825881ff00cc2f8958d0155033e11a85d9274644ec37895970aca166c12d84bf22724e348a28361008e03fc15780ce84b708d42ec93a30066025412d86f102be098449b88a326c206ac0cd80b51b5236b4274845716c211dc03b851b0b41098637881830736288a12dc6f1323a328212cd3a31aa90126024809484af565c89d960903ad08d60198d63046a3582126d43f2801017602e91448483173cc03421195a645e41084239acba0bc211bc1e7125908d63e7823180720252115c15f0a6e1ff42eb81e7113224b44d381b30306135cc4c421996c202f46d540e58f16039210bc58302be062210ac58326c2057c92e42118a4247c2107c0331559082e0198c0283f300cc5fe41f780662d320fad6531981079670c8f5f1b610786aad911883970eac6b0419d8c2a189c3d48020831b35445f4934d1b4d05662c1815f24ba4cba0a6c19517d904f65e18ce7197e057c4cd41358bf20122098c07b0319045e4e88bda822b18ec3d6816b1f0503e61f18d4081cb4c648e940a78e160672051c177032a610204cc44f28ad01f62eb83a7169901865a48bd51a3e0f6469540558dae1712029c52131ed0146a068d628093173ca9b40398f16101a01ac07500f62e1a000c0271dbe00e402980350592417402890df0092438c0008335059a04c4823814d1e19000602490e30072000401a82c920ba3b7c15982ad1e1a408460886e480a300e400080350592417402980271dbe0b34823804921c643741158f0d1822408415687db2cbd012601c82d5006b00e40138edf00663cec86e803521be125402490e309ea1d0c02a404980920b3c165904720ba08e40284035a1ba3b7c79d8049004e00cc03090e309ea00d45ba8b7322d261f201ad0dd1e76018487184f5000200e4029802700660c4401a8d5880c33b7c01c8f3b0092014c013803300020184156831104162caa030c65f22be1afc3ad9265311a018439c40559bd245a46ff4051892a19640288001043222ec0f288c11e1a131c4389021005601f2029c039004e056201ccedf20f608d401c907b004e3b7c019805300aa411c17390e30132437c125874518d50266029803900aa3f5c8234055804e00cc01c8edf20f608c45958c6918d6014c86e851d01f63192029c03920f6009c76f803300023cec028805300aa437c1258c6b0e8a438c35f82db0cd202643258a0d049a3c3439c84f104c10156029803920f63b7c74f8e9b000219948e6805521ba014c01c907b004e00cc0008c6b18d22cac3a3851d0286438c0538c6480ab091c09a40539dbe3cec028907b0066411c118805301ca437a029cedf20f6411c1188027006600e479d8a13000218fc05186bf0cbe54948af805505be085c5874039a0f63b7c11a805321ba41ec08a90df0e9e089476f8033007209440e590208073045486e907b21be1d3c01380331dbe12546f484b308ae2ddc708803900020d4c10a80f91bfe14446fa803719424f9c37e8e1481f3437483d90df0e9e00cc07c8c0514663f6208ac039044a014c12a825d21720b64810907b004e3b7c019995f12ee00ac00081f703e607e486b835d21ca13843fa4053a1ba00e4112907b004e) (q (ReplayFast.packedGroup 6 0x1f3c0b787cf0072358c3e7803919420f846a097ff129a4884401804882c300cc0b0416f807205860288d5c822b3f2421789af04923f9a07cc5d313b5039607d95b480730f9c65883db00a200e466f8cbf01ab48a40cd894d23d61c7c06e403980720372036c3e700c30144655405594460372028c06100aa0144761806100a201540fc96a280a3018402a806d00a20754b1f8efa80db018402880dd03aa0154a2483e700da03545e181c331990356036806107ce0f6c02a80dd289208aa028c06101f20142036c1a900c1014602a80612892014406e806d0372035408a812301c904560b08be681cb0654107858304f232ec13640d583ea2f7c69285f51c9101b603080dd00aa512402883e701ca01b406a8219091a2c5a06ac0af236a057c0b783f9239d01b6072806100da0f6c06e80552892035408a8219091a24cc591421980c20f9cc6681f983ee01820cec03304ed04566178c312ca62fd206ac0e500da014403083e70e0a01440ca80d500c203749b0889d1262299c0c140e580c2037402880af00aa512407291b502be05bc1fc80db2b6a018406e805107ce0154a2480e5032a4d8444c91770509039660a8039182d0186072946500c103fe05780ff022a609c0adc03302b5045601981151a25056e602820b180224cc0fc40ff80662ffc0ad8d7280c3039402a806100da00cc01b816b02be03fa08ac033236a2f2207fc5db257e47dc0f083b91efe03246aa86791ac1039602a806100da0fc4958803303c20ee401b803302be0452030c0e500c20fb402a880b0bb60144118406180c2116a072c3a901ca0144030805501fe056e05199c7301103fe0ca80331bee46d40e1821526c20fe46f58067113a164495f89310b5e060c426845732f10396072806100da00cc02a805101fe164c3e286f702b611ac1328c0509fe0ffc87b415b81ca640c0ad40ff80e2301a072c033169a039407f819900a2151c1bd40e580da0322030c06d0f9e00dc03080e530160662072c7cf00da00dc0288033043209940368c0500c200cc14a83ff01c901b602a806d03724cec0ce426d96924584695420f934609b20b0c7cf02c22f120fac2830f9e05845e6419d80da00cc02a80ff0baa06740fa80950416344c1e18ef683eb06740fa806d00aa03b40198c072232028a0cec0ff0066328402a806d00a2083c0ce8094841f0154036999128ca0fc20fac7cf012a014402a806d0066328407f87cf033b05ac0af81b900660ee40f081150bb64e4c379882f293607d47bd406d806601b41f3819d04ee4fca0cec06d07ce0154a24872500a206741078cd319a22f0c665850f22c21ebc5a0420f80da083c06e42859776333cbae8b3a841f01b41f3842907b60154a2480510f16083c115c4290f1600cc13b98cd0a8a24c44d693b703862ee2107d44930122eea036c0550e4a00cc0288ca107da0f840368285045619b434e820f15762aa454b8ab1156611dc22c850f0afe066c4018d391216125a036c03300a20a5c6fb80550e4a380425b85e319420f846d883ed00da151c04a8803033614dc2d488a326c10a5e0198ca107da015414b8095032a1c940148033236a028c96b83f907562aecb68841918d90a5e04a8537052e01440198ca107da151c1f080550e4a0ab414a8c0117da474c2f184b7022e24b2156c15f0066015439282190c02074430199030b5e159c425870b1ab21f4c6aa4219806632841f6803300a208643c58d62852f01440198ca107c236ac0cd83ed1bf24b5c6b9426d832a4b5c1364283832a268c96b8d2682c31eb40b5963f02c109e672c9161173d06761f4819d2b0508ae02a87250052164c115828484cb01c402a425b87b62b1a0ced2bf0b5e01542c88725005210e421d8431033a2134b6885730d2640e212cc4590a1e3f72118c28528ea1e8c932882e8457498c8f9837f06d249ca09ed33b0b5e4afa02ac13d00aa4fca0e1c195056106a602883e7194905be0ca850c80ab17c405581f700a9045e401819b11d903fe019816e80ab03fc0198d650be20154055407d8f825f4c3b540558066356c02a8033158e00cc08b81a880ab04f40e1859d00a2151c01980551ae638345aa837b1c11015603e8055006602f45a6405582be00cc0d588a31366358c02a80c880fb00cc0288df500fa37e20e1c13d03861674019822b1ab5086651189371146057c01989910356066c65083e1043108ae028803302be0e141fe82fb169907d622c8d54838704f42c980510c9a1a740e183b31b860fcc2b984a909622ad4189876a83cb131475541c38b26544495f864d0d3a16bc1d9837d06d2370c9e085770ae665bc1e884a8827b17c40e1825b038607d411881e50be202ac1ed83e701ba32c465f813d108a339c0cd822b194d08c602881e51af107d60f281f5038617c413241f58be202ac0e1805103ca04341f380d519a202f478181f70385079604a81c30be202ac1ed83e703ca07d412c41e580a2070c2f880ab07ce079404a80af083e08c40e182598be20962118c7fd0f16209c4d889350a8a09dcc6641e5838617c412d80511ae6079401c8e4a83cb01440578d73038617c405583e723b210a20e1c0331ac203fc01982311ac505be0288d5680c30fb4748405180c244ec2c9857b2b2e07440ea805102de02540e180330ba2057c60391193389070e89d85930ace) (ReplayFast.packedGroup 6 0x25c20981b5034232c488b894d22b2474c01b41a180a6025c657417582c2014c0d081750cee2d2c0b080530342070c0ba8413036a08a213cc78105c908a65ae816f006d0686029841303422cd20e1c41302c21f145c083b10352213422093290b7e646a0d0c3350341026e3c0815305c9025e0b08033076209dccdf40538192014c11485cb245206a44a6894f23d64a0c04b81c3324e026c6d288391aa6066c62b83af03fa5e3c1bd81530c22186431282848137070c0299927012e06a4114809b05620ebc0fe978f06f6054c30886190c4a108413c98ab1a8909e60a99229129a47ac4a592371012066c1a5940925e21c3c3868a6114c609e2158c5cb2452253c9418839324e31142e59229129e4a0c41c894b246e20240cd834b2812282c507870f0e1a09e613c8036813748a44a691eb0352026c1d781fd2f1e0dec0a986110c32189421082b131563712158c19b25e235e204dd229129e4a0c2e582b101363172158c539006d070e04b805303860a5c914894f250608a42e58da51072315a0e1c29700a608a42e581c2812f014c0b0809702ea2d7c029809702c205d4114840f0b96413c15841178bae045a116c22d0d01097612e837486ff014486f42af855e48c21bec6d31e390dee0b0960e86df0584b79436d8ee657a20fdc1612689072e1d281ca83c362e40f04137826e07ea1b4c10d10c10d9e0b080aa85530144154436182c2182a032c05100c90d4e0b08f90867b058442b433582c21702196c161153d0c7e0b0971486170584bfb430980a25da2105c0dd04150c1e0968690860b15c4390430382c250b217fc05122a50bee02889d285eb05841c942e982c20e3a172c16107290b560b0838c85a705841c541918c520642168c05124a50b3e0b085fa82a30c340a8418b82c2062a166c34f0dd90b2e0b084508593014423442b382c21152157d6970ad50ab63e3936485071044415403980725b3a132c05121a908ce299847a84570fa4a7e41ad8c823e8a0bcc2331b2905d6207959f333605cc1cb896d01b9025e114840f02c2025c0ba85c116bd05d60d082831741025e114840f02c2025c2e08b34812f172c0d082b080a70ab402980972452253c941840f0b960584187828724a20b249ac8441072e0dbc1b6836b05760af406e847312da221c2ae82fd01764bfc6294097881e00cc04b8c37062a09dc0fc4097a452253c941858905fa01d478a80db04c9014e029822b1b4d014e15682952452253c941840f0b960584157830f00a64d6404b80bb9b4620e462a4097a452253c94185cb012e02de622809b9072353a04bc5352452252c91b85890a6241ec17e87412816314a029c0531aa206a41d885352452253c941894d23d6252c0b08a89012e31540fe84ed2c1e1f0c8dd8d6f253212bc2ae817902ea026c06e40978a6a48a44ab888b129a47ac17e80752c56001a029c1a907621f3c18785352452253c941894d23d6252c2c4840f036e172c0b087fd0566025c62281fd09da583c1ca87c32376014c05b81ad032607340b9973b031102de1a780b7017648a44a792830b9600cc52b8a531a865cec94c850102f205d41d6405381b6040c0848053280a4a8c6db40978a6a48a44ab888b129e4a0c2c4803305fa01d452b8a531e2a04ac04b80bb09da0624c19855d02ea217c201993a856748a44a691eb1296237c2c48161033637349978531016a054c24c42af996206bc64f42ad852a2d7c14a840f0b96058415682af05660b2624185b7081e494419f89bf2fba0a1c0b0983d03460c3c2f783b103520b0c16382f105d619a41b39166858f0424014947a85870584103839500860aea157c295055e2d72159d35905632d6c4ec8b28855f06bc5a542ad852a2cd214bc161081e4d62078c77313ae03c2114c40f02c20ec43d180b126b21104a8f8229061e034c9a84295881e0c6c0e781f8845305843d187dd0816068c40883d50b2e08a2141c28316650a1697884211af90a0e914894f075619ec9dc80dc84f348a44a691eb0b96178429b815f0ffe1e3c3c28917097a250a136c7fd02c2066cc9691dd31320f1c19b87810da209f465c4265a80e13b4213422b8b1208ac6a9425b8eaa1d4c33686d104f659cc16241f982c211120d4c7810ffe03720b0c03300720fa4ac64039806600e46b18039035101b69a68d96807300e4036816083ef0ec47df40498066302a01cc03304b600e40fc8d40807300cc01c816f1ab500e60fb83e70072012465985c926f22eda024c3e71006012465b8caf23ea1e2c06e42498186591c7ea4115888e0fe408a416f8afa05ba030d58f17c50126024816107ce012403042318066386a024c049033201240d4c3e7196105be0af820e809300cc02481a902dd01260d78048845713b410742198f025a3406e420fb1de5fca0d7c19b0b9248a44a691eb09da06ba0fcc3e7193d07d61d59324838730dc4ec8cae81c70ecc3d294dc807300cc071803903530f9c1ed8c9e81c7038c036803881c7035401cc0511aba358c02880e303b600e474785892fe6252c8bb81a91a8266941fc958f17b506a62c497f3129a48848f5894b0b9217844018eef022e20a4267800682df01240d440e382de038c01c41a9958e35020b7c0391ac66724024c589245225348f58049000e2a74704403980723582003c0070093066c38f40398066))) (q (ReplayFast.packedGroup 6 0xfe48f581b5063607e413b909f06d6550c05a812483bf001c06498cb17cd070e0e183b1035e4d6c1fc85f1000e0764a138b34838703541d88161036b0c6ca7241b182d607647aa41af800e2c6a0cec0ad03b208aa06ac1a701aa06720d5c00717cd069ea8580dc83434dec58d419d800e2f620ccc7a505c9063e3fe94f48313058456c414182820b120c3c67b0f1a2bea0bec2fd024f10dc114410596ba2d6c9eb8b5e816f353c6a8920d1aa5014e39e9084805f0dec32581fa800f049c01780530372001c0d198ff1c4a02dc029802f08263bdc0dc8007034650acaa38cae816f00bc02980070372068caa38c96800f00bc02984131dee63fc05b802f00a606e499d802f00a663fc0648007245225349108ce919f656246774053820a05f4029802f017105f6029802f020a402c1cf8c9e820b014c0178105192e0fac37981a910610416029802f020a325c1f5817d25d60c8447b417d9686032461c82fd061e41ea029c105005e48a44a79283081e06240d1805302fa05740c3831d03222d7414e8cb107ba0dcc143983d1032315464a801b001a2bbc3284187a452014c0c481a3081e252c0178cb107ba0a1c6d380c9192a44ac06d810903e2361a0bec053005e33ea029c1892452253c941894d244247ac08285cb00a6061c0ae942b267206ac41480b50da22c0c59a829d196632bc0be8c36830f014c0c4802f031e33f40178187245225348ac80dd23a633e20c3d229129a48840be802f081e48a44a7928301ba05ac0af8f55033a065c1cb818700ea30e2029c4fd031248a44a5802f00a5065e1ee971880a7068c20780c9192e0f741438c952256036c0848052831300bc0c483c4831f04140178b42831313f42c4802f09da083c674417d876a64aca55417582ca3a0a094c4b51749001e91484c9129a47ac0038ce8820b0414093c0330252402c0938d41149a358a094c02f0855049e914894d22b200cc5504105839e103c07b9875063603c205bd00b1a9e50ac6a8405399fa07c4678402f816e00bc33b85f100a604140ef81611fb1041601780b700a605842f88127065610544c680f7032204142418287307a05f440c82f12ada59f47c94127805e068c05b805302c217bc2f88415131a03dc18882872fba60f42b7817d309e0bc4b2d821f0916459c063836c805f014c019802f1a8102ee17a97c905d100be01780b700a6066c0ba81270176202c0b08033169a0254914894d23d61ffc0af878125e23bfc1c240bb816e05d4093802f00a6066c04a880b245225444c2894d22b2246c8f581610b9600cc3ff815f030604943c080b514ba296c77f8d5709a652042668d552d26032405d81fd064606240449371083604a20c4c161303d04a6145880b0da21be4961885302521c2c0cb4175805e02dc0298161024e05d404a9229129a45648f5819b00661ffc0af8183024a1e0422b80b5169a51042294175816e049c029802f02c20254914894d22b247ac0cd85e100661ffc0c181250f02115c6b281a710125ebc6ab4127805e014c0cc816f012900be05b80530066049c6a081610f464f3c0cd9229129a45648f5894b0b961784019802f013a14dc0928183101223b405a8457099a51046ab412780a600cc6a08053033205bc017411b87660b92088c7810ffe00da05dc033188e1c5c6b040b780663284029c29700a6058405d8329016e0d6c18186f32d261e7c1c18fa72add02de02980bb016e0a5420787d916ba368c62a85cb2c16253c94184ed228102ee0298161006609dcb9540b7816e64e405d80b70816014c18e830b03463ffc08d9229129e4a0c1cb80dd02be04440c3411b816e540c029411198a601d45ad40b7816e02eebff894d22b2474c06e40b780a60c74207830b035e353a043c781010d026e40185031372025e8f588e1244209b2043c33705d1014e0648053082606d40ba80970342026c05b8677010d02de29a85cb25d6496c4a792830175021e04d81a1012e05d429a8053082606d40b0830f222e252c4a7895712a22484941888b130a02dc0fe8589010e44ac1c3836f02a6063c6a88a8d0336049ca618cc3016a046c0888d7b20320d840c487990df6156c96185550252361c9e6887a810f014c0ba80970342026c20981b5061e02dc0fe9117129e24344a691eb021203f401481b11aa22a2c6c3819b046635bc0e1828b05b209c4139808722521284253868f258614fc35c41c386c202d409280368363014c0d0809b031f104c0da8da28253087c16d82a4824f07f40b0830f0826096c385812722561f34179836f05120874c158025203200f43688756824f07f406d8127025202d4033836105b209c205bd117129e4a0c2e580ba8137025c029867702ea025c29a93c7129a47ac91080b7013605d404b81a1016e172c29a93c7129a47ac91082851a9d02de0ba81a1012e014c0b080b7072e19dc0d8822918a631142c48535278e253c941894d23d6172c777853102361d2c0c7855d260506c617e8228816f05d429a93c7129e4a0c0d0809700a6172c0e18677016d026e0fe83af0b9606c405a90190da220a4412809b267106c62e581b10356169c0a9827923e90a167778803105202d442a4229899641ea0e1c1750a6a4f1c4a6922123d6252c46f80970b96066c777932f276e200c41480b502a618ca0d0c0970e0e014a04bc05302ea) (q (ReplayFast.packedGroup 6 0x40c088817d1cd104460dc933b02220e5c091817d1a6d048e3c68ce5019104460be8dda82072d9c5a38b95030e2e5a02fc41102c2089499d8727088a53c42df88131c1607642bb87cb039a064424e810300be5cc4104804b27020b12085c5bd0b62139c15b84e480171024005810b102205d2085c40900160f741ce40a581f600a4149404b8222012c88982be80c714a45ab4013b19e0502005c3dd0026102414395ef27520f742048287079e0c3c0b3801325d6002c0ce834106d60aec15e806302160c3c1ee828708120f3c0ce836b05764bac009816700160d0415e8063014a0cfc0d586bf02460b1c084833d2ed61ce2091c39725d606bc0ce80dd061e0f741438409079e0dac15d80b50362048c0d48c5283633e3c5d841a9872e4bac00581af035203720d7c3dd08120a1caf7801327520f742048287079e0c3c0b3801325d6002c091819d067e0d041b582bb057a018c0528307035e06ac085c2a9021506be173971a83570a1c1fb97432ed60cf4110419dac3a048e1ee8409050e57bc9f780128217029437a86ef0e120bb408596572a09018e17880630dde3e4a031c2f105d619a435f80632cb61ce48a28708801710241ee8287061e059c00992eb2892205c9008733024650d4427800b077600a43e4872d0cae05bc0ce967c83535d8497f41a78bae2e0a088c04b1d82089c764404b9da2444c804401f8b061522009c04b1b32004c025801f034a0f742058287079e0dcc40c977503463ffc187983d25d60eec1b5833f01ba0aec6cd811115fa322c5cb80c502be01d438493811d690446187828707ba0e5c1b580dd057a173c36881108097001c009c01f0096004c0d2c3b10155004e1ee801f050e0c3c0258409079e0e5c0d280ab06d6037415e82bb0ba21b4405a801302223e3c61541118f721ff408841a5872e39cc6168e7102ee4aec72f41118f165c0ca9e401f87ba205c1b9840d286a1f2440b884f07ba0694c1e9201072e0a1c187865707de59f405a80dd0027012c7c78c288017007c009800b003604420d2c3dd102e0dcc06e83dd081a60f4900881725d653bc143830f0e66551c1e781a5109e50d4091844502ea1cb43e496eb00522c3cbba836b02de59f40ec82bd027211cca928711026e3bac017888721fa441436a824b190d0676384965b2f89064e7f3843d211905d61ee82872a8e0be41e74111b07a0a3206ac58902ee225c26d40b982ee2f3a017c04b005e02e408680070be2155c06a40d38bee252c5f396a51a9d00be08880d301ba15f42e580b90bee25348ac9333005e05d40ca967119dd00be06e857d0b9617dc4a6915902224ccc02580d3005e064c64b84090711064e0ba80dd0afa172c2fb894d22b20444999804b2d8a034c0d541758222034c06e857d0b9617dc4a69159266606a2088c0dd0afa02e4088819500965b14069802f02ea064c0b2921319861e046bc83df10223bfc6574193805e034c67c4175aa1234fc9bd8d0a8223034c01780dd000e2f540ba8165022105d60038bd502ea2fda088c0b901ba484c3c0857d009620440178007178628ecaa38c150326330a087c2c5058208248ea40d3834e05842f88007017204340ec80d32f2e00bc02580dd0afa172c2fb894f25060584003815f022254cc41886fd021e3052069c1a701ba15f42e580b90bee253c94185f1000e04340ec8161005e034c1d79772821f304c41c8baa81a7001c2e58bc1186e20e45e1402f805e012c2f88007017204340ce80d301b900be01780b9021a001c2f8840909da043a0d5cce926f633f2017c04b0172043406e80070be2076401780d3800e17c40af81b0805f05843d180b12db60ec42dc951f061e0c540698347005d043e0ec81b102c20ec4221404b81ba043ca8480dd021e012c0f84197881a065a0c7c409032d05be0b088e6821f03742be80b902de446c4a79283129a47ac4a59177032a057c0bb93eb021e04920b7c16f000e2f140c781f101ba15f42e585f7129a06ac8ac81af072e001c8e9954912d906be2f88007017204340ec93308357456400391d31785063e1d885f1000e02e408681d92662001c5db416f81ba001c0c78bd702de2f1a0c7c0b902c217c4003810d0b8d02e606e81ab2a1202e40c78b42835703740c7800701722c640b280070be206c205cc0dd2a1602e20d4c007178902e60d480d507be063c06e81ab031e06a405c80d48357001cad6896d072e06d20d4c18f01ba001c199418f81ba03540e181a9031e446c4a691590be2001c0ec8b5b250a083a0c7c1a90386035406e950b01ba063c41d8202831f02b406e857d000e172c0d585f7129a45640c791d31869063e06e80ad0356063c0f841a981ba06a40d7420fa3a62d720d7d50b035d06a606a81c30352069c06e8203800e2fac5f3994702be54ec5f441a9834e06a20fdc1611535077e01f803d05c906a60e180dd03520e5c1d780070b9625b4aa480c913b22e9a0d4c0d501ba070c0ef81f10afa172c2fb894d22b206a406e815f02c20c6c204843f06a620442be80070b9603245f389eb0e2e2e9c0fd83531022058482c820f05660f4c10191b2841f00cc19f982b091609da0fdc40906360584174831f05ca0d0419f82030bbe577c03f821d059e0bcc175865f297d07c60038be883bf070c0b080d501ba172c01987fd03be065488d9243129a) (ReplayFast.packedGroup 6 0x4cdc69b4087972e2d1c1b28b98804f41bc0138d9680eb002cb9b405f810e4eda008c013014e074c005830f020a026c0938075002211041fc805f17b2388485c82191dbe08bc3ca87f080bf01d40bb958f11524a0c10b80dc8023074c0918177002235446d393b11b4500460ca807503a611041fc801100be0372093c0a70136041400981d30469048e65a8be6822b1f1c2ca98a28223103c0059718820b002c0c740a7861e002c00988f703b1026e00599de80fb05dc4549283042d004e005809b0025017e6a7954902b1004e009800b005e36645ab805f2ed231041ee8cf51a96066c0d3405f80be00bc5ab80c905fa0d9c03e405f814e002c02f83290229017e017805f1b2d03960058411284d034e0288448814f10441be409b80a264ba03ec30f1f7501962eb809a80bf00bc187800b00be10441b3844880bf00bc187800b284e2d5c01384d91f71009e1d08cf4802305dc9a791330375002e9758011004e07549f98011004e03741cb805f001619d40ea8051064e3eec0328c7d014e560c03e8fcf18ea057c43e9418814f31f46498051191a1b5c7e998f9014d01960288065274e1ab464680a79f9e1d3c7e8400b8022009c33a83970022009c02f800b064e03740ea805101ca26f422283f9254a029c069840f1761029e06e89bd02be0e5c0828111175a21140538c8f18ee24cc64240a78bfe32440534111a892594c5d8410598f251245d540e582be019406593a70d5a05140a4965300ae0ddc7d78f4c80bf004401380dd03aa0144193839700160eec02f815f0572560c22283f9254a0aa4aa48c0f0262305202fc1d52fe207540288327072e017c15c9583088a01f41fc92a501a635bc6bd8be904b221146c340d382be066c2e891d3014e24dc36888a30ed61d9c0d986df14f9029e2e891d30f16200ca29405f82be0754193839700be029cb2980d3019235bc4fa8d7a81a7014406581450292015c0488207067a0b647d440a7833617440ea8bcb274e16b4b2996ed0192369c6bd81551b0d017e0ea8051289211141fc92a52ca62fa2005c011004e03740ea97f103aa0144193800b00be11141fc815f016d017e0ea80512af1009e02f802f034a00bc627802f1b2e00bc02f8011004e02b406980e52a9e0e5c08280c91012073c33d858f0fc2265491b834b107a029c6c04105805e017c6cd40e5805e002c6a540d3805e017c0138be3002202b400580d3269a366a069c3971bc2376c3dc867b0b1e05d43f0405fad8a009e013800b0022034c02f80270205034e0178397020605845f1978309f5009e0178c4f00220c9c06981610822111401380e520f604cc014838701ce1834104964707c9034e06980d5805e3662069c1b9001600bc1cb8ec32676352c67a81231b2d017e0e78327081e07e2008d2eb00be004400580d301aa0ec46228c5300a25b1462b934d020a2e9a069c05f0022002c62280d301aa0ec462a8c5718a6226c0938ba705ee0aa206ac05f019e034e008805f072e51245d380a301b9017e00892eb0025010e0888dde802700bc6274011844a010c1f5805f01a6004402180d300be0ec40058397002603546a7813d12fa2f9a09ec401254a037206ac0d50086017c06985db0762089406482fd0cf6064c95f86ac81ab017c1d88b5b0086034c00983eb01aa4d3458d8105881e074c32d40d580162d2a009c04300be5b141d88da50086017c06980130bb6032433d82fd00ea0ec411292bf061e1ab47748ece80275b145af401186521bcc17d939302fa0bfc1819693101a3ba4009838300220b24c3486650095034e02f83b100860fac1cb80d306521bcc18196930f020e0c3cf956f01ba55a40178fa50ec619b4b628d9b144645644cb8d970f721f7a069c05f0762002c1cb819101aa061c0698d97027a163c3dc807501922f8c17e867b0a9e1f8c3f08d691b022674aa08889039235d2069c3b100160e5c00385cb0b12034c3dc8104830f2d5c00381a081ab353c3dc8b4b1a9601d400385cb01aa061a0c8c04300be5b141d88397032201d46cd80070b9603545f54191973606445d041a981462c9a02fc05f0205067600380aa820b04140644191973a5574b144187820a2fd20bac99f24d23d9a082c5870cf64e14c40405fad8a010e187805f008604141d880ce820b05d4021c1050086017c0058d511b46369c9a682a917d104162eb8397020a061c0cd819c830f002c02183971aa6353c2ff80dc820b002c02f804316960aa4082843516360144005976521a90416028844501ba0fe4082404380be51240c38be9072e002c02f94490822061c0c882250776010c5ae80750192368c17e8211238a473c6c3419196da2fe46f28075032a163c89a996701b656d46e7418780be512400583970bae061c5ec819b0322067603a84ed13510646a248b1a830f017c11280510776010c0c3952f0191061e0ca8b5b25ae03720bec01d001e07a40f6978501a21bd415e417587623b0a09ed45702ee5d22021c05108221c9409e933b0e4e5cbc01488131c16581c2b387cb2e62082489d8763058a0af40a081ad008600341e682f480bf0c3c02f41119a0e0d946ee405f80be0ec47618103805e02aa02fc02f00be36646cb800b072e553c6a592e501b9017e081802f00be2d5c0be80c8820700bc00581b92676040c5cc817d1cd5040e0dc933b072e)))) (q (q (ReplayFast.packedGroup 6 0xf68ac91eb024a5ebc0c14023832a516cac74019805e004401e81d51b32008c0178019002200f40ea809b020628840314023805e004401e81d51b3200bc008803d03aa2f8c064819500da1024adb833f02ce26fc143803d0022075401780191442002c02187fd1aea29dc0a88c4f01ba14dc011845d1ad25bb46c04043808600f400881d5005e48046cd406d808600bc90080aa8047149433e92168033004401e81d5005e006404d80231856377c7399457115e27046ef8e73101230ac2008e6b06922104c548e548047004401e81d5004600bc00c809b0bae018e008832700161bac276806c8033008c008832701965e1452884090166627caa195b7040e0d0419f81ab00c6613cb2d866900320812036c061132630b2031c0fb038d01866a58097114e018202ac07d2b1d010e0118011064e002c0218055020a018c0ea843f01ba0ce45f34063805e0044193800b1bba39bc6148e712d4a515c20085d71132269c45388e104d90156008806300160152031c011064e002c021844107f2008c0da802f00c6377cba78c2a80c700bc0088327001604f202ac1d52d3d010e021802300aa002c017812700c636646a585d71006048c368882913622284072932e80c7008c02a800b196a3b1a02ac01100160754b59404380220c9c005844903aa00bc6cb40238136040a010c04300c500460088055020a008c05b96db0df2002c3d18021016252541f585db2c0a02e430d81fd257e1aa2011c01100aa0fac005830f0882103c1fc810500ea1e043cd87a131c6037401180b70bd2176c2c9816b02ae2d0c067806d0f8e04540ac87f70126199461c80c32ea20024006817f055a39ec74982471d2901d6008805507d6002c1878441081e041403a87f11062547c37e808703b2176c2c98661004705ac01182cd147d033e91a89e2810f007400780d12f0901b640795f080ab01d400883eb001601b405b85f10bb6074c5f396c5061e04145f5844117b21ee440483f90a0626e44dd9159127602ac02a9693017203240fe8087174d02de00883eb001602dc18788f681734a841bd40558f02015205bc1d900e901b600883eb001602dc08296c5061e01b42ed844107f2033c05c8da51a9e5a9440494572602242444188af0a9a15644e088410e16034c06486f30ecd034e38581bd1b0a4afc3598d6d1af201dc29980bd27ea04aa05cc1770bb60fac0ca958f114e246c069934d0f7244c43fd88352b860bec3688d4501720322069d58f1152243449d83eb152204c46be93a301a635c406480e1055e3622098d58f114e47ac0ca80bd024a0372069c6fd274620c46b887810b3d033e5af8b5b269a2d2a036cd4b00da366a05cc0bd0a5a166205bc1b713de01d2043c58f03e901d6005801107d664ba021c4a306d238e42938e44807b002cc9740299e5a3bcc0f24011808602e40088321001602dc827803d2daa1a7c0a79505005100f608280b700160044190804301a6074c05c904f01c6164c0ac81fd02c20d4c0ba815520b2434c3ce818f280a00f49d181690282008c03a86fe808702dc00880b902c20c8400580cf01720584043809b0086368c021818c810f021c05cc04319f602dc00580110642034c0e9804317d2004419080b700a2002c22083f9008606540bb8b5d037622a4941815d017257dc6bd93a31add02de02180d480eb1b1409840438022010c082807500a20c8400596b10882074c1a980b70b26038c0ac817520b2434c0c3818f280a00f432693a30316443c37f86c506c1063e3ce859303fa01442f4832100165a2413887e505ae53541b082bd0c42443a0bac00b0b260564071832100a207f4169836f0686006c00680230c560a2c1b082bd0c42034205bc011064201d4028800b08820fe402180dd020a026c0ba8153030e1e04511893711464cbc05b418783fa39e4161803d0675055600881fd0642002c0aa8e7906760b0a0bac1fd06de00e4165801b001a5e6457740cf83a6308a021c075019e010c03a41598d1a62920abc21309f505263d887f680eb004403a8a1f0291055600881fd00160b9416a81df148d052603a816101360414017801100161bac0fe81491a9501d601780751d8602aa0a7c7c30d3e5aa403498690ec608040ab41239006066c0fe81610642002c80c82bd016a09f470f8eef0f02226416a88df2eed01d60918075143e00420a4c14901cb054c072414995c6060419b878105a90396401819b03fa0b4c17283370f024edc70f89a7016a237ccba836080eb01d4017801102460c8400580e51b2e1bac09ecd4b00ca366a072c12303b20392098c2bb0c4256f203ac40900ea048a093c00b032d048e017845f19e9029e1fa8cf4810f102403ad04f0021004e172814f05a900460088c55014e0ca400880130016021c02881d300ea05f41fc85d70086284462b8ba70bca1ff40ca958f326205dc89888a7115e30e43da85530f7247ac4709221122e2704629826d096a21042c994cb188a1c2c371828e814f004462a808700222ca405380c9020a674c62284671895029e0098011010e074c0538ba718a6315c9a681051889029e02180878022004c0ec8007189d010e028809a804f002c76283708023004c005801100a205841ee843b08620764017810303723bdc3bd884d004e1f2c124829f010e0bf402180a70976145cb0c8846814f) (q (ReplayFast.packedGroup 6 0x3e241b1835d06ae436c85891732135023679086dd09863c5c1ae8f3922e63cc2027c24703a64e8c066810d00a20484002808d009e016c0e082250312044c0e681b109921cec100821b1e4a3c840f08f368437046486c901d208a49ac45888b9231e218c83496208403013c02d81b109921cec028900320ee40c40f0d26b116222e48c7886320d2086a0e0c10d038106260d893a30242091c0e9810d00a201f40c481bb0383024c12682631d990626106819d048d05f61278256819b01440d88189019a08020b7cd651ac217fc6b14121848e674c0e9873b00a206c40b78225036a048424486a12f720b9c170807d03760ee40f090b520aa42cc122903c8243674c12381d3021a01440d8816f036a0334a1c87670ed60b8403e81bb156e07847699067024242c2066c0cd046505be0d999d3048e08040d881c1021a176402885e902fa4dbc9d187671f361dac2b0915d05c206140b74257848e074c12b851b0066318212bc1d300663192127c24733a60bfc0e9824f0a3600cc12b8094849f091cce982ff03a608d4124824f0129095e1558e01049f0eac53c424d821a00cc1af41cb839638b2125c6190c1a0c642c041d383a6565a124c0331bd5015e25f85d900ad091e005810d0bb214ea11ac0331bd908363db825705fe176489d85672752180401999d3012a083411a8685181108d63c5980917b50836ce9913b006602542ec86012752159c3428c0684030bfcce9820d0016014410083bf274600cc124420d8bb2674c02885e9231a06c410384e909ca30f4bd085b5041a164411a420d82d6002c1df820d048d092610687ad012618ec1af8ed6848f024c8578ed3216e1a6c7bc4235896612a49c0857300b108ce0ea81ae845f1ca4114806d02120b7407d800b0e4a09840288fcb0457002c0eb42298a16184c284411f832e13a206cc10507ad017628790f280af015c126808c80af015c02e409189120242018c11f006218f401980d8844f092c13f41ab80160e120cfc73b00665c9428e8df0826f06b40d58711026d00ae005803302c233aa013c02b03e500660a781c48023009c008874b0031042e16f8064800f001c0cf402f821600ba10fd5b7005d05f60be802e83130624017416f82de00ba05dc0bb005d087614d802e831b06340174187830e00ba10cc48b005d01a6034802e82ff05fc01740c5818a00ba109c373005d0296052802e84230e4401740a1814200ba107c66f005d05d60ba802e84131e64017420793e200ba102c33d005d080e196802e82b305640174141828200ba100c9df005d07feaf6802e83fb550c01741f9afba00ba0fbd80d005d037e06f802e83eb0bec01741f1af5200ba091c123005d0796b3e802e81a7034c01741df8dd200ba0ecc2b7005d07560ff802e839f081c01741cd854200ba0e4c2a7005d0336066802e838f0a8c01741c3851600ba0dec289005d06ee0fe802e836f1b8c01741b5864a00ba0d9c313005d06c637a802e835f0b1401741ad8df600ba0d5c6f9005d069e377802e834b082401741a1857600ba060c0c1005d031e063802e80bf266cb5288e302a6269c02f41978dfa00ba065c0cb005d043e087802e8327649c0174063b2920092029c06300a5043e031810e8323018cba0416f80c605ba054c063015105c60318170831f018c32a418d80c60d620c5c0630939061e03182c880d3018c034417f80c61882062c0630189028603180a082eb018c102416780c64a02073c06301cd0566031973082af018c666415580c64c220a8c0630f4d053e03193d88283018cc34413d80c6545a098c0630b4504ae03197aa824f018cb80412380c655b208ac0630d8d04460318fb2820b018c8d9410380c6517a078c0632491039603192c281ab018c8b240d380c6447a067c0630c550096031802480c3075403040c38b9e5afa05cc0c9304a358a05bc03317fd02ce24486a8816302cc05880b70a2a147c72240b7849e02ce5c880b30a3a14845c540b397222e2429a8e3e8163394c24f852b1c8102b69e082c6814f1bcc017409b8066002c52d4097861a00ba043d785005d01f615e802e80eb123c772406380c6002e005802e80db0a1c0174065858200ba031c03314b900be017803304ee01860288fd8805f32ac019802f1941014e20886d30505004617b80110031010e0198df2807b639484891090e9e440a013c0272102422439f908a804f009c3a48743211d009e0299082803343e43a3874d220d00463a2874f21fd002e0088019015a00f40178d99005e010c0088019064e018c18581f707f2041401385d7008600f40088327001601846cd4063805e018c01e8d9680c7004401e8105008600bc01382950dd60c9c005806300ca352a031c02f004e00f46cd4043805e00f467a802f00220064056803d1b32010c00c801100163d640814043805e00f42a580270dd664c45f14027804e006201ec0190022002c0ea83088033006403181052d8a004419383eb001611041fc96a1039e010c01780ab1f2a03746a58be30336179c6cd958f1012229c01e8d7480c70064021802f1b2e041400c8043005e0facb6281111b36148c5f140438022002c0ea96a0803300bc02183670031010e021801900a20352021c01902c23b0c00883270822010c0e7987501ee03c2021c01902c2014401780a68033004400584df0031) (ReplayFast.packedGroup 6 0x13e005809b00d206dc0d381c7000e0a442c980a32daa57443fb87f32ede024c582800d04d2013c9f74051b1d601440a44029836201340038593038e076404d8069014e06cc076873b0f9e089434f81d52daa1fbc0b58251318209c4106859d015a00a4077420d8016098420e824f049a092c106862f1b0509c6027936e82eb002c0ba40078016001c1384279849206442488164813b1054036809d0425099e0d082670051046e0dd811a84ef002c14c414d8016355a029c1e3049208cc53f805281bb205c06e402b80560532138c02b1405039601580e480c300ac030426d805660ea0abc02b02ad015e0158056809f00ac02740d98056036203bc02b00ed084e0158212840f00ac10341f1805607c2043c02b010d043e015810e843f00ac10f421d80560872107c02b041d09a601582cc841300ac104426380565d1a032c02b00c9096e0158c7e835f00ac0d74259805660f212bc02b2cd9068601581a084a700ac74b424f80564342126c02b2085092e01590ce849300ac86b4247805641ca122c02b106d08d6015902080fb00ac03e423380563e32113c02b1d31086e01583d4841b00ac76d4201805642da0ffc02b20e907f60158f0a83f700ac80e41f780563b320f7c02b07ad07b60158f0c83c700ac87241e180563cea0eec02b2171076e01581a3082a0f520ebc02b1f9d074e0158e9e839b00ac87141c1805641720dfc02b1f8906d6ba687770eea217206bc02b01ad06a60c6802b079606460158ede831b00ac83d40f5805603d483d41898056411a0bec02b21c105d60ee815a82e700ac338417180563a6a0b2c02b21b9058601590de82bb00ac418415b80563f62000c02b0001044e0da827a8057002c089800b0055014613381e280231d8c00880c8805700ac0b0805103b62e4a0aac5f1004602aa0a6c6150c461bfc072410b8d7a033a058c10b01610456320811480eb01d477190e7092643b203ac0751dc212548744075892201d209ec165006d04ee0cd814c826f150c5aa4121a31a1a8c8bf41198c8e039a089c051000d042e7ad802a820f12dc389851312324a4a07fca2322a20492072c1e903da01f2052c2532c8d00b620b8161307a205c0fd873303ee01b410f83d5068216f40c698310cae069407280bf02ea02940fe81ff016a04e439687270e22658c03687370782480c2b3936f026e421c21690fd1e7e3bac82f8493005a089a072c00b02c2205c10981d681bb44f442686bf01c901c60c8878880c3018416980a280a7150c6b940238b26026c029802280c30d4480a402380460184083809b027616bc0dc916b0f4a03fa011c1070136044c2d7947302aa044c06e85af28e64c74028810b0226037408181070232193c2d7931d0bb2170c038806101361db402280d10be602d41fc841b01fe10ac01980c902ba008c1ff8f4e8233037408985af28e64c74028812082270374083809b00a2044c03e8119027a05563ce87a50cad04f616f8ef6823345ac03880610f8a2b3c4284113820e193c8b5807100c2026c07f410380a204f206ec59301ba026c8b587c515c201c403080ff8316075a06ec76d0b5e1184a39407181360372030c06100e2164c3b6913b02061bdc08c805101fe01f49f785af263a0b7ca3940ffa56216cc2c9876d2276041c04d85ed0c9e039c1fc80ff04fa0b7ca39856d031e16bc3fd81b9257e0e0c156817300660554a54819502b503fe083864f0b261db489d81030dee046404d805100ca03fc3ce8657022503fe04d81070c9e039cbd083f90b2644ec02693f3027246f42d9859322761db407f415b914e19cc47083c71b5d05560ad80b68207041c04d8102827b176cba34107aae6289c168809b0eda164c0288119020e09a4346869902aa063c16f913b0279055e36586bf00f904f637b807c820f04640838a2716161db4028931d28e6457c432812185be01f208ccb0b0275041e513809b027a04ec3b68a270d2e1a2c04d8155031e0b7c35195730b260b449d186f700a201f4032810706d61092089cb0728e5041ebd08c3d144d03be019800b169903762c9805281630b9453280a2804302c48b48020819b121408385068147002c2154077906601dc418409d81aa1874125409383de1de4067408d8c2205c201ac1090069017622c805c80ef20340ab405782b206cc087404f8b5e06fa01ac7290451001601980050bb2674c0288057009e2de495f80dd03a62c948da821507f200d4b138b30809f001402b8033009e01dca0680dd169901de02b800505fe2d7202bc5d927520bfc0198d63009e03bc2ec93a9006650346ad404f8066001410685d933a6015c0278ba12752386202bc005041a176417f8ba3275208c2027c033041a1764ce9804f00ae4ea463783ab00ee302cc798def125e025203bc3ab0146025202bc04f006600141068b7b166603740e983ab0351013e0198005041a01440278b7b01ba074c197878b15962c9a027c20d0bb24ea404e4005806600149d399d305fe083412381d3012a013c11a8249281a37ba027c095274e043402880771f9e3adc28d805705563804a068e04800b0014090804f2746091c0e9810d0632024c126817d1dd5013e2fe9144800b06249d18121048e674c0e9810d00a2044c0e68005009e0d3c9ca808d019a04648018f6b06c60d741ab907920ce45cc83140cda03a))) (q (ReplayFast.packedGroup 6 0xcc01d40018386000206cc0330351034e053815c815306cc05381bb0d1207b40a8407583665ed2021c61f036e050201ec1a5034e01f2010c0cf01aa036200dc0f102ce042a00cc18d1dcd00060ab801905de185c311861f00fa0564064800104be00f2000c15700fa0004311861f0c2e034c0bf81590c1e06840c7847303bd006603e80010d82055c0d0822f003205d4171884e8033185c31181a1004203ec097807d0c3e056406480d302fe05ec00d40018042055c31181a100020064bc08122803300840ed80c9000201f436181570c3e188c30b860f034209dc00c80750d525bb40bf8123008659547759087047a409a00cc01903b6032403ac157007900660ed80010042055c30f86230c2e183c0d0807d239a1aa42c9817f0246031cb2a84812df1000603e861f0c46185c00a800d0a8206dc0648001020a00648c4817f0bd217ac0218ea48033008403e86c302ae4fb400a80010782185c0ab86b100320bbc1118225034201f423981c08033068403e84e30d82000400a800d0c46041410d86170c3e034c0db8021019208bc09782e302ea006400dc0431fc900660d0807d09c605ea000c07d0342185c311861f01a606dc01080c9001a006c0ab80a90b62138c00c800100e20834178812f01f608cc239807502f74fccac1976c8003003400a817b04620002054c54100fa1b0436180a900e217bcadf40a980fa06840db802102ae0bc409780fb01ee083406492d1015208ce02190ee8033188c117813905e20064038423181ee074403141df81925a0c42c97b70079076e0db807c8153032c0d0402180fa1b0430f8617034200840ef8f110e1208c40ed834d046602a4c1585f1034202ac16982f5046a1fac111938102e908d61d982d2815301f40d0802103be08c4119861f1e221b040ed834d0be202a405542338c46183c0c541c18492070411a82812ac508c6115815a815306840ef8f110c46187c03e861701525d34c1582f483bf077c03e402180fa077c03e81b702ae08c401081648463068403e81b7000208be0ef8ff083db070c03e419f84f632b413b419d806602c2089c273022501d603a8160816f07b405b4043833e010c2898033033908b69d180528453023c1bd41c5829e07142d892d080c705b4031420f8ff651c20dfc47d00a505e63d681e28277023c0e581be820316440294045a57e014a01ac22f006900fe04a80f5007e0114030c2410f161ee41a24045891a05e201fc48d1af900d601f8035036601f201fc03f006a06cc1178064807f001403085ad008a4fa4080803e8017002c09d416f801605ba0e5c00b039502de00580b6833f002c0cf40b9801602e2021c00b008502ee00580ba8093002c024420d80160982103c00b07fd07de005854683db002c1fd41e9801618ea0f0c00b1b69077600596fe83ab002c6b241d3801637ea0e3c00b1be106c60058bfe8353002c6ac419d801637f20c8c00b1c1d06260058ab282f3002c6fc4173801633aa068c00b157d02c60058bda815b002c605408f80160ef2038c00b083901860d99505006a00140d98729045e0194030916908fa164494d960280c308bc39481b327de07a403082ef04aa02b2030c005006a06cc11780650e5207a40228071003600fe07d80d0806b00d40bc803f0eb2212402980052fa609e201fc1790eb216b428284850bb606244248229026600fca02826b04de0184058403f82f21d6411480051fe2062409985ad0a0a1214424875f011e00fc0b940618d3e09bc135890f00c10636875849121dd00d6005936f0aca00d4a3b853a8313180c9688565152906160f581e902e905e60d9950482eb255413a827681b30d0406c4173845e06820b8c00b0092002c1188177276905ae0b981618966014a0a4d3a700a504f68f5815f267234e209bc5d1027a4982090d58f00aa229c2489159030504661688119020503e607c851304a5044e121827681eb002c22d40ed801614642878df481bb008cb29803681af19e449e40adadf606143328645019d028e0e781ae8127002c19840798dae05f2029c03300a501a620b810305a2191c06e405380163552028c69f076606ec089403b8016358a018c1ff03ee12441234009807600fc0d7400381da01e40018005040e06740ba4003800606cc00480530d3a1cec0c6805103da059411a80310f820922029c00300f200240d9805300a3063411a823b00a1014e00580330d3a02d40518c6118c6112c633405182e203d40e981dd04ba0622001c00b00a206c403c800903661cec3e78069031a058411a823f00a6070400181cd0e520594019924c80d3002c028809b00d201e42c983b70fed014600487cf00a101e634f8225001206cc051873b0f9e08d40c6816100a206dc0d380530382000c0e6872302d6096c119809306c6078a001c631234225944b384ef116658cc00193c480a718c40e481ed0cce08b445c818912920b6c8d081cc80a3058411a86310366063439d807d0ec60b6c170818902f20782004c1b300121dac00481b301461a7cc758121187a083c58298e900da003406b8269049208cc3f5805303c6081c09b404f80f20642014c1b30ed5002600480a7000e164c0d3805100510026053809b00d2001c2c9804f0fde628430c81a72dc606cca82805103620134c4485e92ede00242438579060a002c0d981a90531) (q (ReplayFast.packedGroup 6 0xcc105971d036100fe003803300aa00dc0c894650766017c01d403d806614940d88d73016e0482013c27703de001c01a80c901f600cc09780cb018e00e4013802b80563baa01cc101037e063a013c00704ee07bc07d812f019600d40648013006601bc0398027005714940a6402784ee06ec0f780fb00020d3c019802b060240147958027116221e4074809f20a201b4106807120f900ae46988cf0d9a21e40f98f2301d2027c7fe806d041a01c4811401f806607ec0188977004d004e003802301ea004c01d801d032a4b5c04a401d80020672009c001006602c400380230bb607c401b82d10f02288c49691772b1e0fe404d8118801b00cc0d882151ae50006000800d003e001c00980c7005603240e880bf01ee03940b68147003a0094040859300fe076c04781cb13a900ae063801f000e07440d993f301ca053c07b8063028e01fc09d4013800e00040e880bf0025007e00381d101d6030405f80ee801b000400381d1003e0034bf8803a803f001c0198189017e03dc00e859301290036000800703a200349f980f4803b0744077806b0182031c0a7400d8002001c0e8800d01ee5b9a006c001017e000400381d104461b441fc80c30002001c0e8800d002703dc077400d8f9e000440f800d000e074406080c7025a004c01581c48027001c00081d1025a05b40e481d9018e03040d38013004a07ac03a80d0802701fc0478038801b001c0e895968003016400081ab017a007429685d10a6e001c0068101000200cc00980930336119c09280ff0076226444f87810bb624744c2801f035204240df81130a16141c336870b30da057200fc4b703ce083c26e4013803a064c2a8803a801b000402c848d03550006014803f005200f41d98013013606ec08d879d003e025c1b7800102620034088805a803f068c23c8415018a0862009c01f0076010c0a9803d0302024c0098379082a087a021c007007a008c014801f0076175c01987810086054c022809303c2066c997803f1132228c1d981bb11be26cc16a8829066e1b441e4827d012e01f2022c029007a010c3c0803f00270ecc0dd801330560862021c781023600fe13b821b009d00f604a801d003e00ec07a80290cf21cec3c581e3007e00f4049403f80761e2c2c585d7000e00cc40180dd03ba12b201ec41504b2068c793821300da087c40c80d5067e5d340628202805308b4003401f8326084407a8095003a024c0cd85d1006608740cb858f02be00a425f815d0f02007c496923703aa0d2c06c4029800e176427282b509d500760648029000e00140d9801d008600fc01e803a807f176c181818700ee0114344821a807b025407a881f007a594c049403d8366001c20a806d03f200f401f80448087001c00281b3003a010c02881cf02ea011c0d387bf0079011e003800503660074021807700a2073c0cf808f02ea00fc0b08769008e0b9c16d826680a3001c00281b3003a010c03b805100ae466c01f816080af18343088056807f001c00281b3003a062c01f40778bb6029c03b830302810146003800503660074021962f01fa06f4357803d2336058401f85db014e01dc0a0403f8076001c00281b3003a025407a8033007e19fc13b9653013a024a00ec01d001e58bc04340438cda025400380050066010c0698051007e53b499b841b01ce049c40981a50451014607a80d300761e2c0c681cb011e0802021c66d000e0014057809501ea00cc3c0864103160774021803b0152072c65e40438cda025400380050066207c01f818d03960542014c0c900520144021827680a706cc003817f030a000a021c043009e05fa021c1b3000e061402780028053001c0648593000a010c1d9821b02fe014c37081c1156a00a2029c007043601142d5817f0b2617a43f380530116003c00140438192001c2c995d102ce1f0c0b7869f01c6026c02180ce82df059c2b98593000a086c0bf87f1038201043fc819882cf164cb6a87f7043605fa0aec5ad0b76091202cc0330731000e00181b30b2605fc3b587690d7e1c8c07887ef0dc2059c32481c080a705bc02c8052824718fc059411f82f60572089c1c10246014a086c0cb023d016e10d810d076606ec04b805b022508be02081de8143176c05082d0845701c41324199809a06648cd422381ee051a0aec15d0381063e02996f7031d04360868b5881170434045421b821a2aaa0a2c10d045503be0a280ee828f051c0774085810a03ba044c08901dd020604080ee8197032c07740bf817e03ba09fc13f01dd020e04180ee81f703ec07740f781ee03ba0e8c1d101dd01fe03f80ee83df0c5c077412d825a03ba079c0f301dd03ae07580ee8183030407740c7818e03ba09cc13901dd04ce09980ee811b186404640438c46010a08ac777022907b6244847083bf122423641db89121ab2029c4b100a507062548052831f12ac0294085810a014a0c6c6a100a505fe34e805281130224029417b8d16014a040c08100a505be240805282bb11fc02941598066074a068c03301a10546019816e811b187c046412b900613e2087c0e5021d028609580a104c5050e03681ee825345640c1845723d617940af85d10a6e066c404932f024a245c01d80b50251012602483ab25c100e682c8038825f050c0774123808209b2085c3ab01e901de30c879f00ed04169c980528077) (ReplayFast.packedGroup 6 0x385f1000202ac0038005000200cc011821d0005001600480050016032400080070066055407a8037266624c44d6970d0299002e00380010be200140558023001200ec01b8007000217c4055802301ea4ccc49b88a3013601a409b8092801300cc0008172800b000400385f10066055405581b903ea000e0f481788003000c0028001028a001c0198009035214540eb4009806a032429681d6800b000c0008145001200140034009801203d4001800700660074070800b019200d4009400b800600040a2853303ad00260018001028a001c2c9928b035500160a481aa8007001c001803b001e0412001c003012a03d4002800100661e2c0049809036100260058003012a03d400280af0012000401981d5033a0654006400b800e056c001809501ea003c0808001006600b49d0800b002d003629b91d30ffa08da001c007001e519401d80230006001400480010066014c064800d015a13dc0d8400d800e00240028023001e519401d800300a6003406480bf015e178c2788033032a00440ac819131a604f409583f9114e024cbf4806d01b604bc11c82f103b2055a008c7fd029a0e6429b845c801b001c00794650006014c0028001001a0324019820702f900360018007001e001408080bf004e063c23a802328ca014c064803b015e0024019800d00f20562006c0c90132024c03680650172053405a81068007001c0078101000a0024278815b000204cc09f8139010e00340d78065009a0054011811f038601b4001873900e2672c008401582b604fc09c800d00ca003c0448067000200cc07a809500da002c00a8017a5ae00ea00ac277000e001400480010206007c00a802a801b003c00381012742003200ac0f5019219ec0198513021606c444881d2801b1b440338005015e00242f180010076005407a80950a6e1e2c00684b7002e024c40181172949005e07a803b001e0224033815b000200b40b881cb0bfd0056000815b000e0024002803b156a04fc09c8087001e02040428133020200cc011811f002a024c0058003019203e40174015810e01b40f2802103420294b35400f802a0894002800700321b4400b81b7034e029c01d81f7001e1d6400d8023036a03d404a81cb011e1e2c100401b800e001400480010066009434393ef0b5e16c400d800b03c200a2017c033036235cc05b91b48053178c4148165044e07344d384f311d9003e00c8017014e00ec0d381b7017e00540038225001e001400087690e4e1c8c7c9802501e21f0ccd94017800e0054112802903b6032433e837e801f005c0078091030900ae0e5808f041a01c485d40298192001c01180150cfa00cc004800501da00643688163121a260c3a8871303a900660028009006600640768164804f031c051402581ea19fc04a80610f16012200fc0e501a601dc3b3811503e9006605f80e5002a08940ad80070ed63e6c3b3871d003e06bc09c8018803f069408e80cf0b264fbc2d7808c803301f416d804a802b09dc0dd81ef000a0024003815b000200cc00a8067027206bc10c86d10126002c0578ab50032176c01d880310520034113835480330024002800700024dbc2c9809500ba003200ac277002a1b440dd81ef000e000400c80870342086413e801f00760284106822a803f00cc000800b012600140578007100620a44d389b111be228449a83c707924cbc106833702a6008c05d80950f0217340a6401988e609e200ac277037607bc0028001069e00cc06f81af00fa024c00580b5018e09f40ef80190076387c4018eef002a00c444c81690602237c0a588d311b20f2200cc007020608340388018802b06ec70f88030f0205ac172811b0cda0e5c07a81350129001605f8007002a008c07a800501920024014851901960d3c01981ff03fa035c0ed822503760c04b2081fa802b00240148477000e001406485190196176400a8093017e01b410c81e5040a09dc33e81ed019601b403286d10342081410480870ac6139c0178043096a13040a18929067e1c2c012822101e60bba00ac0cb000e002400280c9017e009c2f180290a32007c00a81ed008204ba013c60d0c2206b4087401f83360f0400385d90066043427384e9007612d436885d703c220a4129957a802b00040ad80070012001406480bf005214641a780db02663bac00a807b08ae09dc0dd801e802b001c00280c900660054056820b0e2604a4404815f030626e4a04893701ea228ca32932f0075005604c93eb23fe005200dc2570035005601981830321004e00281c6801303640098007006600d407d80c9004e002405f812f0196031c01c807b0055002607d8007001204040df95010a0d00260ad813f0272021c0338225000e00d406480fb000219f401f822f0012024400a80cd0f1216ec2de86c90e161cd4021803d0da206bc0d280b306fd010e04381e502860d04067403d8066024c01e80430ea205dc4c089892d4a47440234009845e001c01a80c90cfa163403380010066073c00481a100da024c01e804302ee011428584750936242448896a510d2011e10b8190808b089439a82db02461f4201fc5d9293e12fc9ce8090804f001c01a801302b609dc0138067010604e4044803f0bb212fc9c684e7035a07b201fc0c90002077c10c8093007a010c106803e8087)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40239 : (runProg 6 (evenMask 217) (s40239,get4 s40239 0) p40239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 33] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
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
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h22 h27 h30 h64 h76 h78 h87 h91 h104 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40239 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u45 Z3113 45),Z7424,(R u1 Z3 1)⟩,⟨Z922,Z4243,Z922,Z922⟩,⟨Z1588,Z5270,Z1588,Z1588⟩,⟨(R (R Z2485 u104 104) u128 128),Z5771,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩⟩,⟨⟨Z174,Z3390,(R Z7673 u104 104),Z174⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R Z4501 u27 27) u91 91),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u107 Z1819 107),Z5396,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2650,(R Z6077 u104 104),Z2650,Z2650⟩⟩,⟨⟨(R u87 Z342 87),Z3635,(R (R (R Z7839 u64 64) u104 104) u128 128),(R u87 Z342 87)⟩,⟨(R (R Z1222 u22 22) u23 23),Z4703,(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2022,Z5600,Z2022,Z2022⟩,⟨Z2782,(R Z6928 u16 16),Z2782,Z2782⟩⟩,⟨⟨(R u12 Z567 12),Z3826,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1347,(R Z4870 u106 106),Z1347,Z1347⟩,⟨(R u43 Z2245 43),(R (R Z5688 u27 27) u91 91),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2946,Z7253,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3163,(R (R (R Z7460 u30 30) u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u87 Z981 87),Z4304,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1630,(R Z5298 u106 106),Z1630,Z1630⟩,⟨(R u113 Z2516 113),Z5792,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3456,(R (R (R Z7704 u30 30) u64 64) u128 128),(R u1 Z211 1)⟩,⟨Z1127,Z4534,Z1127,Z1127⟩,⟨Z1873,(R (R (R Z5444 u22 22) u27 27) u91 91),Z1873,Z1873⟩,⟨Z2673,(R (R Z6649 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨Z372,Z3680,Z372,Z372⟩,⟨Z1238,Z4776,Z1238,Z1238⟩,⟨Z2059,Z5624,Z2059,Z2059⟩,⟨Z2819,(R Z7073 u30 30),Z2819,Z2819⟩⟩,⟨⟨(R u109 Z659 109),Z3864,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1428,Z4902,Z1428,Z1428⟩,⟨(R u45 Z2308 45),(R (R Z5704 u27 27) u91 91),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2983,(R (R Z7291 u64 64) u128 128),Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3235 u64 64),(R (R Z7530 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1003,Z4425,Z1003,Z1003⟩,⟨(R Z1673 u128 128),Z5347,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2550 113),Z5819,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z276,Z3505,(R Z7755 u104 104),Z276⟩,⟨Z1145,Z4588,Z1145,Z1145⟩,⟨(R u109 Z1925 109),(R Z5463 u22 22),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2712 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z400,Z3735,Z400,Z400⟩,⟨Z1287,(R Z4810 u22 22),Z1287,Z1287⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5653 u27 27) u91 91),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2844,(R (R Z7172 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨Z752,Z3886,Z752,Z752⟩,⟨Z1466,(R Z5218 u22 22),Z1466,Z1466⟩,⟨(R u109 Z2328 109),Z5724,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3021 u27 27),(R Z7348 u16 16),(R Z3021 u27 27),(R Z3021 u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3327,Z7633,(R u65 Z128 65)⟩,⟨Z1026,(R (R Z4481 u27 27) u91 91),Z1026,Z1026⟩,⟨Z1754,Z5373,Z1754,Z1754⟩,⟨(R u113 Z2603 113),(R Z5859 u106 106),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z309,Z3591,(R (R (R Z7793 u30 30) u64 64) u128 128),Z309⟩,⟨(R u87 Z1190 87),(R Z4652 u106 106),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1988,(R Z5502 u22 22),Z1988,Z1988⟩,⟨Z2762,Z6856,Z2762,Z2762⟩⟩,⟨⟨(R u12 Z475 12),Z3773,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1323,Z4849,Z1323,Z1323⟩,⟨(R u107 Z2226 107),(R (R Z5669 u27 27) u91 91),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R Z7201 u64 64) u128 128),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4192,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1550,(R (R (R Z5252 u27 27) u91 91) u106 106),Z1550,Z1550⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5746,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3077 u64 64),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u45 Z3121 45),(R (R Z7433 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z927,Z4264,Z927,Z927⟩,⟨(R u87 Z1600 87),Z5275,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u49 Z2495 49),(R Z5775 u106 106),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z186,Z3395,Z7678,Z186⟩,⟨(R u87 Z1071 87),(R (R Z4505 u27 27) u91 91),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1837,Z5408,Z1837,Z1837⟩,⟨Z2661,(R Z6172 u16 16),Z2661,Z2661⟩⟩,⟨⟨(R u87 Z346 87),Z3652,(R (R Z7847 u64 64) u128 128),(R u87 Z346 87)⟩,⟨(R Z1226 u23 23),Z4714,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R Z2046 u104 104),Z5604,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2786,(R (R Z7000 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3831,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1353,Z4876,Z1353,Z1353⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R Z5692 u27 27) u91 91),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z2957,(R (R Z7259 u30 30) u104 104),Z2957,Z2957⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3182 u30 30) u64 64),(R (R Z7482 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z991,(R (R (R Z4321 u22 22) u27 27) u91 91),Z991,Z991⟩,⟨(R (R Z1650 u16 16) u64 64),Z5304,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2520 113),Z5798,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3463,(R (R Z7726 u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1132,Z4554,Z1132,Z1132⟩,⟨(R Z1884 u104 104),(R (R (R (R Z5448 u22 22) u27 27) u91 91) u106 106),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2677,(R Z6715 u16 16),Z2677,Z2677⟩⟩,⟨⟨(R Z378 u16 16),Z3686,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1242,(R (R Z4787 u27 27) u91 91),Z1242,Z1242⟩,⟨Z2063,(R Z5632 u106 106),Z2063,Z2063⟩,⟨(R u87 Z2823 87),(R Z7109 u30 30),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z665 u78 78),Z3874,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u12 Z1432 12),Z5197,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2312 45),Z5708,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2993 u106 106),(R (R Z7298 u16 16) u30 30),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3255,(R Z7552 u104 104),(R u65 Z69 65)⟩,⟨Z1007,(R Z4446 u106 106),Z1007,Z1007⟩,⟨(R Z1677 u128 128),(R (R Z5354 u27 27) u91 91),(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2554 113),Z5835,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z286,Z3521,(R (R Z7762 u64 64) u128 128),Z286⟩,⟨(R u87 Z1177 87),Z4604,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1943,(R Z5477 u22 22),Z1943,Z1943⟩,⟨(R u113 Z2719 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z405 u104 104),Z3756,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R Z1304 u91 91),Z4835,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2178,(R (R (R Z5657 u27 27) u91 91) u106 106),Z2178,Z2178⟩,⟨Z2852,(R Z7181 u16 16),Z2852,Z2852⟩⟩,⟨⟨Z774,Z3988,Z774,Z774⟩,⟨(R Z1491 u30 30),Z5237,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2332 45),(R Z5732 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3037 107),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3339,(R Z7646 u104 104),(R u12 Z146 12)⟩,⟨Z1030,(R (R (R Z4489 u27 27) u91 91) u106 106),Z1030,Z1030⟩,⟨Z1776,Z5377,Z1776,Z1776⟩,⟨(R u113 Z2614 113),Z5863,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3609,Z7798,(R Z323 u23 23)⟩,⟨(R u87 Z1194 87),(R Z4675 u106 106),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z1992 u104 104),(R (R Z5587 u27 27) u91 91),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2770,(R Z6871 u104 104),Z2770,Z2770⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z3795,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1334,Z4855,Z1334,Z1334⟩,⟨(R u107 Z2230 107),(R (R Z5675 u27 27) u91 91),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z2891 u104 104) u128 128),Z7228,(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4207 u27 27) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1558,(R (R Z5256 u27 27) u91 91),Z1558,Z1558⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5757,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3087,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3087,Z3087⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u109 Z3141 109),Z7442,(R u65 Z23 65)⟩,⟨Z933,(R (R Z4268 u27 27) u91 91),Z933,Z933⟩,⟨(R u87 Z1607 87),Z5283,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2508 113),Z5779,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3434,(R (R Z7686 u64 64) u128 128),(R Z191 u76 76)⟩,⟨(R u87 Z1082 87),(R (R Z4510 u27 27) u91 91),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1850,Z5414,Z1850,Z1850⟩,⟨Z2665,Z6465,Z2665,Z2665⟩⟩,⟨⟨Z356,Z3660,Z356,Z356⟩,⟨(R u87 Z1230 87),Z4724,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2051,Z5609,Z2051,Z2051⟩,⟨Z2793,(R (R Z7021 u64 64) u128 128),Z2793,Z2793⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z3854,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1357,Z4884,Z1357,Z1357⟩,⟨(R u107 Z2273 107),(R (R (R Z5696 u27 27) u91 91) u106 106),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2962,(R Z7272 u104 104),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3206 u128 128),(R Z7503 u30 30),(R u1 Z41 1)⟩,⟨Z995,(R (R Z4348 u22 22) u106 106),Z995,Z995⟩,⟨Z1654,Z5308,Z1654,Z1654⟩,⟨(R u49 Z2526 49),(R Z5803 u106 106),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3488,(R (R Z7735 u30 30) u104 104),(R u65 Z239 65)⟩,⟨Z1136,Z4562,Z1136,Z1136⟩,⟨(R Z1888 u104 104),(R (R (R Z5452 u22 22) u27 27) u91 91),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2681,(R (R Z6747 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨Z382,Z3710,Z382,Z382⟩,⟨Z1246,Z4796,Z1246,Z1246⟩,⟨Z2067,(R Z5640 u106 106),Z2067,Z2067⟩,⟨Z2830,(R Z7128 u30 30),Z2830,Z2830⟩⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z3878,(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨Z1452,Z5206,Z1452,Z1452⟩,⟨(R u109 Z2317 109),Z5714,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z2997 u106 106),(R (R Z7311 u16 16) u30 30),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3262 u128 128),(R Z7572 u104 104),(R u1 Z89 1)⟩,⟨Z1017,Z4468,Z1017,Z1017⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5359 u27 27) u91 91),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2558 113),(R Z5842 u106 106),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3546,(R Z7771 u30 30),(R Z295 u78 78)⟩,⟨(R u87 Z1182 87),Z4620,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1955,(R Z5485 u22 22),Z1955,Z1955⟩,⟨Z2734,(R (R Z6828 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z455,Z3761,Z455,Z455⟩,⟨Z1309,(R (R Z4841 u27 27) u91 91),Z1309,Z1309⟩,⟨(R u43 Z2216 43),(R (R Z5661 u27 27) u91 91),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2861 u64 64),(R Z7185 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z812,Z4016,Z812,Z812⟩,⟨Z1514,Z5242,Z1514,Z1514⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z5738 u106 106),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3054,(R (R Z7365 u16 16) u30 30),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3357,(R Z7652 u30 30),(R u12 Z152 12)⟩,⟨Z1036,(R (R Z4493 u27 27) u91 91),Z1036,Z1036⟩,⟨(R Z1781 u106 106),(R Z5384 u106 106),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨Z2634,Z5867,Z2634,Z2634⟩⟩,⟨⟨Z331,Z3615,(R Z7818 u104 104),Z331⟩,⟨(R u87 Z1198 87),(R Z4688 u106 106),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1996,(R (R Z5591 u27 27) u91 91),Z1996,Z1996⟩,⟨Z2774,(R Z6892 u30 30),Z2774,Z2774⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z3811,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1338,Z4859,Z1338,Z1338⟩,⟨(R u107 Z2237 107),(R (R Z5679 u27 27) u91 91),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u49 Z2902 49),(R Z7239 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z883,Z4216,Z883,Z883⟩,⟨(R Z1568 u78 78),Z5261,(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨Z2435,Z5761,Z2435,Z2435⟩,⟨(R Z3100 u128 128),Z7400,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u109 Z3150 109),Z7451,(R u65 Z27 65)⟩,⟨(R Z959 u23 23),Z4284,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1614,(R Z5292 u106 106),Z1614,Z1614⟩,⟨(R u113 Z2512 113),Z5787,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3451,(R (R Z7696 u64 64) u128 128),(R u1 Z200 1)⟩,⟨Z1123,Z4520,Z1123,Z1123⟩,⟨Z1859,(R (R Z5437 u22 22) u106 106),Z1859,Z1859⟩,⟨Z2669,(R (R (R Z6597 u30 30) u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨Z363,Z3671,Z363,Z363⟩,⟨(R u87 Z1234 87),Z4771,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2055,Z5614,Z2055,Z2055⟩,⟨(R Z2810 u23 23),(R (R Z7052 u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z3860,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1424,Z4896,Z1424,Z1424⟩,⟨(R u45 Z2300 45),(R (R Z5700 u27 27) u91 91),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2970,(R (R (R Z7282 u64 64) u104 104) u128 128),Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3210 u128 128),(R Z7513 u30 30),(R u1 Z45 1)⟩,⟨Z999,(R Z4368 u22 22),Z999,Z999⟩,⟨Z1663,(R (R Z5340 u27 27) u91 91),Z1663,Z1663⟩,⟨(R u49 Z2530 49),Z5807,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u14 Z256 14),Z3496,(R (R (R Z7740 u30 30) u64 64) u128 128),(R u14 Z256 14)⟩,⟨Z1141,Z4576,Z1141,Z1141⟩,⟨(R u45 Z1904 45),(R (R Z5458 u22 22) u106 106),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2692 49),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z390,Z3716,Z390,Z390⟩,⟨(R Z1275 u27 27),(R Z4804 u22 22),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5644,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2834,(R Z7143 u30 30),Z2834,Z2834⟩⟩,⟨⟨(R Z746 u16 16),Z3882,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1462 u76 76) u91 91),(R Z5211 u22 22),(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,⟨(R u109 Z2324 109),(R Z5719 u106 106),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u43 Z3005 43),(R Z7333 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3319,(R Z7600 u30 30),(R u65 Z116 65)⟩,⟨Z1022,(R (R Z4472 u27 27) u91 91),Z1022,Z1022⟩,⟨Z1742,Z5363,Z1742,Z1742⟩,⟨(R u49 Z2579 49),Z5850,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3557,(R (R Z7783 u30 30) u104 104),(R Z299 u78 78)⟩,⟨(R u87 Z1186 87),Z4636,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1964,(R (R Z5496 u22 22) u106 106),Z1964,Z1964⟩,⟨Z2755,(R (R Z6847 u64 64) u128 128),Z2755,Z2755⟩⟩,⟨⟨Z469,Z3765,Z469,Z469⟩,⟨Z1316,(R (R Z4845 u27 27) u91 91),Z1316,Z1316⟩,⟨(R u43 Z2222 43),(R (R Z5665 u27 27) u91 91),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2867,Z7191,Z2867,Z2867⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4036,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1518,(R (R Z5247 u27 27) u91 91),Z1518,Z1518⟩,⟨(R u109 Z2357 109),(R Z5742 u106 106),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3073 u64 64),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨Z160,Z3382,(R Z7658 u30 30),Z160⟩,⟨Z1040,(R (R Z4497 u27 27) u91 91),Z1040,Z1040⟩,⟨(R u43 Z1801 43),(R Z5391 u106 106),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2645,(R Z5966 u16 16),Z2645,Z2645⟩⟩,⟨⟨Z335,Z3619,(R Z7833 u104 104),Z335⟩,⟨Z1218,(R Z4692 u106 106),Z1218,Z1218⟩,⟨Z2017,(R (R Z5595 u27 27) u91 91),Z2017,Z2017⟩,⟨Z2778,Z6910,Z2778,Z2778⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z3818,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1343,Z4865,Z1343,Z1343⟩,⟨(R u107 Z2241 107),(R (R Z5684 u27 27) u91 91),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2928 113),(R Z7248 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z907,(R Z4232 u106 106),Z907,Z907⟩,⟨Z1572,Z5266,Z1572,Z1572⟩,⟨(R (R Z2460 u16 16) u64 64),Z5766,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3104 u128 128),(R (R Z7410 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u45 Z3115 45),(R Z7425 u30 30),(R u1 Z4 1)⟩,⟨Z923,Z4244,Z923,Z923⟩,⟨(R (R Z1593 u23 23) u27 27),(R Z5271 u106 106),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R (R Z2486 u104 104) u128 128),Z5772,(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩⟩,⟨⟨Z179,Z3392,(R Z7674 u104 104),Z179⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z4502 u27 27) u91 91),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u107 Z1827 107),Z5399,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2651,Z6085,Z2651,Z2651⟩⟩,⟨⟨(R u87 Z343 87),Z3637,(R (R (R Z7841 u64 64) u104 104) u128 128),(R u87 Z343 87)⟩,⟨(R (R Z1223 u22 22) u23 23),Z4704,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2038,Z5601,Z2038,Z2038⟩,⟨Z2783,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u12 Z573 12),Z3828,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1348,Z4871,Z1348,Z1348⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R Z5689 u27 27) u91 91),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z2947,Z7255,Z2947,Z2947⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3179 u64 64),(R Z7462 u104 104),(R u65 Z32 65)⟩,⟨(R Z986 u91 91),Z4308,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5300 u106 106),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2517 113),Z5795,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3458,(R (R Z7717 u64 64) u128 128),(R u1 Z213 1)⟩,⟨Z1128,Z4536,Z1128,Z1128⟩,⟨Z1877,(R (R (R Z5445 u22 22) u27 27) u91 91),Z1877,Z1877⟩,⟨Z2674,(R (R (R Z6669 u64 64) u104 104) u128 128),Z2674,Z2674⟩⟩,⟨⟨(R Z374 u16 16),Z3682,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1239,Z4777,Z1239,Z1239⟩,⟨Z2060,(R Z5626 u106 106),Z2060,Z2060⟩,⟨(R u87 Z2820 87),(R Z7076 u104 104),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u109 Z660 109),Z3866,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u12 Z1429 12),Z4903,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2309 45),(R (R Z5705 u27 27) u91 91),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2985,(R (R Z7292 u64 64) u128 128),Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3236 u64 64),(R Z7531 u30 30),(R u65 Z66 65)⟩,⟨Z1004,Z4432,Z1004,Z1004⟩,⟨(R Z1674 u128 128),Z5351,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2551 113),Z5821,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z277,Z3506,(R Z7756 u104 104),Z277⟩,⟨Z1146,Z4592,Z1146,Z1146⟩,⟨(R u109 Z1930 109),(R Z5473 u22 22),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2713 113),Z6794,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z402 u104 104),Z3737,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1290,(R (R Z4826 u27 27) u91 91),Z1290,Z1290⟩,⟨Z2175,(R (R Z5654 u27 27) u91 91),Z2175,Z2175⟩,⟨Z2846,(R Z7176 u16 16),Z2846,Z2846⟩⟩,⟨⟨Z756,(R (R Z3926 u27 27) u91 91),Z756,Z756⟩,⟨Z1477,(R Z5219 u22 22),Z1477,Z1477⟩,⟨Z2329,Z5728,Z2329,Z2329⟩,⟨(R u107 Z3028 107),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3328,(R Z7634 u30 30),(R u65 Z130 65)⟩,⟨Z1027,(R (R Z4483 u27 27) u91 91),Z1027,Z1027⟩,⟨Z1755,Z5374,Z1755,Z1755⟩,⟨(R u113 Z2604 113),(R Z5860 u106 106),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z315,Z3595,(R (R (R Z7795 u30 30) u64 64) u128 128),Z315⟩,⟨(R u87 Z1191 87),Z4656,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1989,(R Z5503 u22 22),Z1989,Z1989⟩,⟨Z2764,(R Z6857 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u14 Z477 14),Z3774,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1327,Z4851,Z1327,Z1327⟩,⟨(R u107 Z2227 107),(R (R Z5670 u27 27) u91 91),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2888 u128 128),Z7217,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4202,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1552,(R (R Z5253 u27 27) u91 91),Z1552,Z1552⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5749,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3078 u64 64),(R (R Z7383 u16 16) u104 104),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z3134 109),Z7434,(R u65 Z20 65)⟩,⟨Z930,(R (R Z4265 u27 27) u91 91),Z930,Z930⟩,⟨Z1601,Z5276,Z1601,Z1601⟩,⟨(R u49 Z2505 49),(R Z5776 u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3399,Z7679,(R Z188 u76 76)⟩,⟨(R u87 Z1072 87),(R (R Z4506 u27 27) u91 91),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1841,Z5409,Z1841,Z1841⟩,⟨Z2662,(R Z6246 u16 16),Z2662,Z2662⟩⟩,⟨⟨Z348,Z3653,(R (R Z7848 u64 64) u128 128),Z348⟩,⟨(R Z1227 u22 22),Z4716,(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨(R Z2047 u104 104),Z5605,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2787,(R (R Z7003 u30 30) u104 104),Z2787,Z2787⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z3842,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1354,Z4878,Z1354,Z1354⟩,⟨(R u43 Z2250 43),(R (R (R Z5693 u27 27) u91 91) u106 106),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2958,(R Z7263 u30 30),Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3184 u30 30) u64 64),(R (R Z7488 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z992,(R (R (R Z4322 u22 22) u27 27) u91 91),Z992,Z992⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5305,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2521 113),Z5799,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3464,(R (R Z7732 u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1133,Z4556,Z1133,Z1133⟩,⟨(R Z1885 u104 104),(R (R (R Z5449 u22 22) u27 27) u91 91),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2678,(R (R Z6730 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R Z379 u16 16),Z3688,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1243,Z4789,Z1243,Z1243⟩,⟨Z2064,Z5635,Z2064,Z2064⟩,⟨Z2827,(R Z7112 u104 104),Z2827,Z2827⟩⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z3875,(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨(R u12 Z1433 12),Z5200,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u109 Z2314 109),Z5709,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2994,(R (R Z7301 u16 16) u104 104),Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3258 u128 128),(R Z7554 u104 104),(R u65 Z70 65)⟩,⟨Z1008,(R Z4448 u106 106),Z1008,Z1008⟩,⟨Z1678,(R (R Z5355 u27 27) u91 91),Z1678,Z1678⟩,⟨(R u113 Z2555 113),Z5837,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z289,Z3524,(R (R Z7765 u64 64) u128 128),Z289⟩,⟨(R u87 Z1178 87),Z4608,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1949,(R Z5478 u22 22),Z1949,Z1949⟩,⟨(R u113 Z2720 113),Z6819,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z406,Z3758,Z406,Z406⟩,⟨Z1305,(R (R Z4838 u27 27) u91 91),Z1305,Z1305⟩,⟨(R u43 Z2212 43),(R (R Z5658 u27 27) u91 91),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2853,(R (R Z7182 u16 16) u104 104),Z2853,Z2853⟩⟩,⟨⟨Z775,Z4000,Z775,Z775⟩,⟨Z1492,Z5238,Z1492,Z1492⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5733,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u107 Z3042 107),(R (R Z7362 u16 16) u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨Z148,Z3351,Z7647,Z148⟩,⟨Z1031,(R (R (R Z4490 u27 27) u91 91) u106 106),Z1031,Z1031⟩,⟨(R Z1778 u106 106),Z5378,(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨(R u113 Z2617 113),Z5864,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z328,Z3611,(R (R Z7802 u64 64) u128 128),Z328⟩,⟨(R u87 Z1195 87),(R Z4676 u106 106),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R Z1993 u104 104),(R (R Z5588 u27 27) u91 91),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2771,(R (R (R Z6873 u64 64) u104 104) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z3799,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1335,Z4856,Z1335,Z1335⟩,⟨(R u107 Z2232 107),(R (R Z5676 u27 27) u91 91),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z2892 u104 104) u128 128),(R Z7229 u30 30),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4208 u27 27) u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1560,(R (R Z5257 u27 27) u91 91),Z1560,Z1560⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5758,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3093,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u109 Z3143 109),(R (R Z7443 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z934,Z4274,Z934,Z934⟩,⟨Z1608,Z5288,Z1608,Z1608⟩,⟨(R u113 Z2509 113),Z5783,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3436,(R (R Z7687 u64 64) u128 128),(R Z192 u76 76)⟩,⟨(R u87 Z1083 87),(R (R Z4511 u27 27) u91 91),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1853,Z5415,Z1853,Z1853⟩,⟨Z2666,(R (R Z6490 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨Z357,Z3665,Z357,Z357⟩,⟨(R u87 Z1231 87),Z4728,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2052,(R Z5611 u106 106),Z2052,Z2052⟩,⟨Z2795,(R (R (R Z7026 u64 64) u104 104) u128 128),Z2795,Z2795⟩⟩,⟨⟨Z618,Z3855,Z618,Z618⟩,⟨Z1358,Z4885,Z1358,Z1358⟩,⟨(R u107 Z2274 107),(R (R (R Z5697 u27 27) u91 91) u106 106),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2963,Z7276,Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3207 u128 128),(R Z7506 u104 104),(R u1 Z42 1)⟩,⟨Z996,(R Z4356 u22 22),Z996,Z996⟩,⟨Z1656,Z5310,Z1656,Z1656⟩,⟨(R u49 Z2527 49),(R Z5804 u106 106),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z244,Z3489,(R Z7736 u30 30),Z244⟩,⟨Z1137,(R Z4566 u106 106),Z1137,Z1137⟩,⟨(R Z1889 u104 104),(R (R (R Z5453 u22 22) u27 27) u91 91),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u49 Z2682 49),(R Z6748 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z384,Z3712,Z384,Z384⟩,⟨Z1247,Z4798,Z1247,Z1247⟩,⟨Z2068,(R Z5641 u106 106),Z2068,Z2068⟩,⟨(R u87 Z2831 87),(R (R Z7136 u64 64) u128 128),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R u14 Z696 14) u30 30),Z3879,(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨Z1454,Z5207,Z1454,Z1454⟩,⟨(R u109 Z2321 109),Z5715,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z2998 u106 106),(R (R Z7314 u16 16) u104 104),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3263,(R (R Z7577 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1018,(R (R Z4469 u27 27) u91 91),Z1018,Z1018⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5360 u27 27) u91 91),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2576 49),Z5843,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z296,Z3547,(R Z7774 u30 30),Z296⟩,⟨(R u87 Z1183 87),Z4624,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1956,(R Z5491 u22 22),Z1956,Z1956⟩,⟨Z2736,(R Z6839 u30 30),Z2736,Z2736⟩⟩,⟨⟨Z459,Z3762,Z459,Z459⟩,⟨Z1310,(R (R Z4842 u27 27) u91 91),Z1310,Z1310⟩,⟨(R u43 Z2217 43),(R (R Z5662 u27 27) u91 91),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2864 u64 64),(R Z7186 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z813,Z4020,Z813,Z813⟩,⟨Z1515,Z5243,Z1515,Z1515⟩,⟨(R u45 Z2337 45),(R Z5739 u106 106),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3056,(R (R Z7366 u16 16) u30 30),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3372,(R Z7653 u30 30),(R u12 Z156 12)⟩,⟨Z1037,(R (R Z4494 u27 27) u91 91),Z1037,Z1037⟩,⟨(R Z1782 u106 106),Z5385,(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨Z2636,Z5868,Z2636,Z2636⟩⟩,⟨⟨(R u87 Z332 87),Z3616,(R (R (R Z7822 u64 64) u104 104) u128 128),(R u87 Z332 87)⟩,⟨(R u87 Z1199 87),(R Z4689 u106 106),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1999,(R (R (R Z5592 u27 27) u91 91) u106 106),Z1999,Z1999⟩,⟨Z2775,(R Z6895 u104 104),Z2775,Z2775⟩⟩,⟨⟨Z512,Z3813,Z512,Z512⟩,⟨Z1339,Z4861,Z1339,Z1339⟩,⟨(R u107 Z2238 107),(R (R (R Z5681 u27 27) u91 91) u106 106),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u49 Z2908 49),Z7243,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z904 u22 22),Z4220,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1569 u78 78),(R Z5262 u106 106),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R Z2456 u64 64),Z5763,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3101 u128 128),Z7401,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u109 Z3151 109),(R (R Z7452 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R Z960 u27 27),(R Z4292 u106 106),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u87 Z1618 87),Z5294,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2513 113),Z5788,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3452,(R (R Z7699 u30 30) u104 104),(R u1 Z201 1)⟩,⟨Z1124,Z4524,Z1124,Z1124⟩,⟨Z1862,(R Z5440 u22 22),Z1862,Z1862⟩,⟨Z2670,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨Z365,Z3672,Z365,Z365⟩,⟨(R u87 Z1235 87),(R (R Z4772 u27 27) u91 91),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2056,Z5615,Z2056,Z2056⟩,⟨Z2815,(R Z7056 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z3861,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u12 Z1425 12),Z4897,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2301 45),(R (R Z5701 u27 27) u91 91),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2973,Z7285,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3211,(R Z7516 u104 104),(R u65 Z62 65)⟩,⟨Z1000,(R (R Z4422 u27 27) u91 91),Z1000,Z1000⟩,⟨Z1665,Z5341,Z1665,Z1665⟩,⟨(R u49 Z2531 49),Z5812,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u14 Z258 14),Z3498,(R Z7742 u104 104),(R u14 Z258 14)⟩,⟨Z1142,Z4582,Z1142,Z1142⟩,⟨(R u45 Z1905 45),(R Z5459 u22 22),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2694 49),Z6779,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z391,Z3719,Z391,Z391⟩,⟨(R Z1276 u27 27),(R Z4805 u22 22),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5648,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2840,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R Z747 u16 16),Z3883,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1463 u76 76) u91 91),(R Z5214 u22 22),(R (R Z1463 u76 76) u91 91),(R (R Z1463 u76 76) u91 91)⟩,⟨(R u109 Z2325 109),Z5720,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u43 Z3007 43),(R (R Z7334 u16 16) u30 30),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3321,(R Z7603 u30 30),(R u65 Z117 65)⟩,⟨Z1023,(R (R Z4474 u27 27) u91 91),Z1023,Z1023⟩,⟨Z1746,Z5368,Z1746,Z1746⟩,⟨(R u49 Z2586 49),(R Z5853 u106 106),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z300,Z3570,(R (R Z7785 u30 30) u104 104),Z300⟩,⟨(R u87 Z1187 87),Z4640,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1965,(R (R Z5498 u22 22) u106 106),Z1965,Z1965⟩,⟨(R Z2756 u22 22),(R Z6848 u30 30),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z3767,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨Z1317,(R (R Z4846 u27 27) u91 91),Z1317,Z1317⟩,⟨(R u43 Z2223 43),(R (R (R Z5666 u27 27) u91 91) u106 106),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2870,Z7192,Z2870,Z2870⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4040,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1546,(R (R Z5248 u27 27) u91 91),Z1546,Z1546⟩,⟨(R u109 Z2358 109),Z5743,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3074 u64 64),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3384,(R (R (R Z7659 u30 30) u64 64) u128 128),(R u12 Z161 12)⟩,⟨Z1041,(R (R Z4498 u27 27) u91 91),Z1041,Z1041⟩,⟨(R u43 Z1802 43),Z5393,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2646,(R (R Z6026 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R u87 Z336 87),Z3620,(R Z7834 u104 104),(R u87 Z336 87)⟩,⟨Z1219,Z4696,Z1219,Z1219⟩,⟨Z2018,(R (R Z5596 u27 27) u91 91),Z2018,Z2018⟩,⟨Z2779,(R Z6911 u104 104),Z2779,Z2779⟩⟩,⟨⟨(R u107 Z551 107),Z3821,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1344,Z4867,Z1344,Z1344⟩,⟨Z2242,(R (R Z5685 u27 27) u91 91),Z2242,Z2242⟩,⟨(R u113 Z2934 113),Z7250,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z908 u22 22),Z4236,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1575,Z5267,Z1575,Z1575⟩,⟨(R (R Z2482 u104 104) u128 128),Z5767,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3105,(R Z7414 u30 30),Z3105,Z3105⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u45 Z3117 45),(R Z7428 u104 104),(R u1 Z8 1)⟩,⟨Z924,Z4248,Z924,Z924⟩,⟨(R (R Z1594 u23 23) u27 27),Z5273,(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u49 Z2490 49),Z5773,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z180,Z3393,(R Z7675 u104 104),Z180⟩,⟨(R Z1068 u23 23),(R (R Z4503 u27 27) u91 91),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u107 Z1828 107),Z5401,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2652,(R (R Z6097 u64 64) u128 128),Z2652,Z2652⟩⟩,⟨⟨Z344,Z3639,(R (R (R Z7842 u64 64) u104 104) u128 128),Z344⟩,⟨(R (R Z1224 u22 22) u23 23),Z4708,(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨(R Z2043 u104 104),(R Z5602 u106 106),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2784,(R Z6973 u30 30),Z2784,Z2784⟩⟩,⟨⟨(R u12 Z579 12),Z3829,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1349,Z4872,Z1349,Z1349⟩,⟨(R u43 Z2247 43),(R (R Z5690 u27 27) u91 91),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2949,(R (R Z7256 u64 64) u128 128),Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3180 u30 30) u64 64),(R Z7474 u104 104),(R u65 Z34 65)⟩,⟨Z989,(R Z4318 u22 22),Z989,Z989⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5301 u106 106),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2518 113),(R Z5796 u106 106),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3460,(R Z7718 u104 104),(R u65 Z221 65)⟩,⟨Z1129,Z4540,Z1129,Z1129⟩,⟨Z1879,(R (R (R Z5446 u22 22) u27 27) u91 91),Z1879,Z1879⟩,⟨Z2675,(R (R (R Z6672 u64 64) u104 104) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R Z375 u16 16),Z3683,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1240,Z4781,Z1240,Z1240⟩,⟨Z2061,Z5629,Z2061,Z2061⟩,⟨Z2821,(R Z7086 u30 30),Z2821,Z2821⟩⟩,⟨⟨(R u109 Z663 109),Z3868,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u12 Z1430 12),Z5195,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2310 45),(R (R Z5706 u27 27) u91 91),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2987,(R Z7295 u16 16),Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3237,(R (R Z7533 u30 30) u104 104),(R u65 Z67 65)⟩,⟨Z1005,Z4436,Z1005,Z1005⟩,⟨(R Z1675 u128 128),(R (R Z5352 u27 27) u91 91),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2552 113),Z5828,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z283,Z3517,(R (R (R Z7758 u64 64) u104 104) u128 128),Z283⟩,⟨Z1147,Z4596,Z1147,Z1147⟩,⟨(R u109 Z1931 109),(R (R Z5475 u22 22) u106 106),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2714 113),Z6796,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z403 u104 104),Z3739,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R Z1301 u91 91),Z4827,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2176,(R (R Z5655 u27 27) u91 91),Z2176,Z2176⟩,⟨Z2847,(R Z7178 u16 16),Z2847,Z2847⟩⟩,⟨⟨Z772,Z3962,Z772,Z772⟩,⟨(R Z1489 u30 30),(R (R Z5235 u27 27) u91 91),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2330 45),Z5729,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3031 107),(R (R Z7353 u16 16) u30 30),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨Z139,Z3335,(R (R Z7642 u64 64) u128 128),Z139⟩,⟨Z1028,(R (R Z4484 u27 27) u91 91),Z1028,Z1028⟩,⟨Z1756,Z5375,Z1756,Z1756⟩,⟨(R u113 Z2605 113),(R Z5861 u106 106),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z318,Z3606,(R (R (R Z7796 u30 30) u64 64) u128 128),Z318⟩,⟨(R u87 Z1192 87),Z4666,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R Z1990 u104 104),(R Z5505 u22 22),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2768,Z6858,Z2768,Z2768⟩⟩,⟨⟨(R u14 Z478 14),Z3793,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1330 u30 30),Z4852,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2228 107),(R (R Z5671 u27 27) u91 91),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2889 u104 104),(R (R Z7226 u64 64) u128 128),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4205 u27 27) u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1554,(R (R Z5254 u27 27) u91 91),Z1554,Z1554⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5750,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3080,(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),Z3080,Z3080⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 Z3137 109),(R Z7435 u30 30),(R u65 Z21 65)⟩,⟨Z931,(R (R Z4266 u27 27) u91 91),Z931,Z931⟩,⟨Z1602,(R Z5279 u106 106),Z1602,Z1602⟩,⟨(R u113 Z2506 113),(R Z5777 u106 106),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3432,(R (R Z7681 u64 64) u128 128),(R Z189 u76 76)⟩,⟨Z1076,(R (R Z4508 u27 27) u91 91),Z1076,Z1076⟩,⟨Z1847,Z5412,Z1847,Z1847⟩,⟨Z2663,(R Z6273 u16 16),Z2663,Z2663⟩⟩,⟨⟨Z353,Z3654,(R (R Z7851 u64 64) u128 128),Z353⟩,⟨(R u87 Z1228 87),Z4717,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2048,Z5607,Z2048,Z2048⟩,⟨Z2789,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R u12 Z589 12),Z3845,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1355,Z4879,Z1355,Z1355⟩,⟨(R u43 (R u12 Z2251 12) 43),(R (R (R Z5694 u27 27) u91 91) u106 106),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z2959,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3201,(R Z7492 u30 30),(R u1 Z39 1)⟩,⟨Z993,(R (R (R Z4324 u22 22) u27 27) u91 91),Z993,Z993⟩,⟨Z1652,Z5306,Z1652,Z1652⟩,⟨(R u49 Z2523 49),Z5800,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3465,(R Z7733 u30 30),(R u65 Z232 65)⟩,⟨Z1134,Z4558,Z1134,Z1134⟩,⟨(R Z1886 u104 104),(R (R (R Z5450 u22 22) u27 27) u91 91),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2679,(R Z6732 u16 16),Z2679,Z2679⟩⟩,⟨⟨Z380,Z3707,Z380,Z380⟩,⟨Z1244,(R Z4793 u106 106),Z1244,Z1244⟩,⟨Z2065,(R Z5638 u106 106),Z2065,Z2065⟩,⟨(R u87 Z2828 87),(R (R Z7117 u64 64) u128 128),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z3876,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R Z1435 u27 27),(R Z5202 u106 106),(R Z1435 u27 27),(R Z1435 u27 27)⟩,⟨(R u109 Z2315 109),Z5710,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2995 u106 106),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3260 u128 128),(R (R Z7560 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1009,Z4460,Z1009,Z1009⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5357 u27 27) u91 91) u106 106),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2556 113),(R Z5839 u106 106),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z292,Z3525,(R (R Z7768 u64 64) u128 128),Z292⟩,⟨(R u87 Z1180 87),Z4612,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1950,(R Z5480 u22 22),Z1950,Z1950⟩,⟨(R u113 Z2726 113),(R Z6820 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3759,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1306 u91 91),(R (R Z4839 u27 27) u91 91),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u43 Z2213 43),(R (R Z5659 u27 27) u91 91),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2856,(R Z7183 u16 16),Z2856,Z2856⟩⟩,⟨⟨Z776,(R (R Z4002 u27 27) u91 91),Z776,Z776⟩,⟨Z1510,Z5239,Z1510,Z1510⟩,⟨(R u45 Z2334 45),Z5734,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3047 u91 91),(R (R Z7363 u16 16) u30 30),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3352,Z7648,(R u12 Z149 12)⟩,⟨Z1034,(R (R (R Z4491 u27 27) u91 91) u106 106),Z1034,Z1034⟩,⟨(R Z1779 u106 106),Z5380,(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨Z2628,Z5865,Z2628,Z2628⟩⟩,⟨⟨(R u87 Z329 87),Z3613,(R Z7803 u104 104),(R u87 Z329 87)⟩,⟨(R u87 Z1196 87),(R Z4680 u106 106),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1994,(R (R Z5589 u27 27) u91 91),Z1994,Z1994⟩,⟨Z2772,(R (R Z6877 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3800,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1336,Z4857,Z1336,Z1336⟩,⟨(R u107 Z2233 107),(R (R Z5677 u27 27) u91 91),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2893,(R (R Z7237 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4209,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1563,Z5258,Z1563,Z1563⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5759,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3098,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u109 Z3145 109),(R Z7444 u30 30),(R u65 Z25 65)⟩,⟨(R (R Z957 u23 23) u27 27),Z4276,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u87 Z1612 87),Z5289,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2510 113),Z5784,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3437,(R Z7688 u30 30),(R Z193 u76 76)⟩,⟨Z1093,(R (R Z4512 u27 27) u91 91),Z1093,Z1093⟩,⟨Z1856,Z5417,Z1856,Z1856⟩,⟨Z2667,(R (R Z6566 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨Z359,Z3668,Z359,Z359⟩,⟨(R u87 Z1232 87),Z4732,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2053,Z5612,Z2053,Z2053⟩,⟨Z2801,(R (R Z7033 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z3858,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1359,Z4894,Z1359,Z1359⟩,⟨(R u107 Z2276 107),(R (R Z5698 u27 27) u91 91),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2965,(R (R Z7277 u64 64) u128 128),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3208 u128 128),Z7507,(R u1 Z43 1)⟩,⟨Z997,(R Z4360 u22 22),Z997,Z997⟩,⟨Z1657,Z5312,Z1657,Z1657⟩,⟨(R u49 Z2528 49),(R Z5805 u106 106),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z247,Z3491,(R Z7737 u30 30),Z247⟩,⟨Z1138,(R Z4568 u106 106),Z1138,Z1138⟩,⟨Z1890,(R Z5455 u22 22),Z1890,Z1890⟩,⟨(R u49 Z2687 49),(R (R Z6763 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z385,Z3713,Z385,Z385⟩,⟨Z1253,(R (R (R Z4801 u22 22) u27 27) u91 91),Z1253,Z1253⟩,⟨Z2069,(R Z5642 u106 106),Z2069,Z2069⟩,⟨(R u87 Z2832 87),(R (R Z7139 u30 30) u104 104),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z3880,(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨Z1457,(R Z5209 u22 22),Z1457,Z1457⟩,⟨(R u109 Z2322 109),Z5716,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2999,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3317,(R Z7588 u30 30),(R u1 Z100 1)⟩,⟨Z1019,(R (R Z4470 u27 27) u91 91),Z1019,Z1019⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5361 u27 27) u91 91),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2577 49),Z5845,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3550,(R (R (R Z7775 u30 30) u64 64) u128 128),(R Z297 u78 78)⟩,⟨(R u87 Z1184 87),(R Z4626 u106 106),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1959,(R (R Z5494 u22 22) u106 106),Z1959,Z1959⟩,⟨Z2742,Z6843,Z2742,Z2742⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z3763,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1311,(R (R (R Z4843 u27 27) u91 91) u106 106),Z1311,Z1311⟩,⟨(R u43 Z2218 43),(R (R Z5663 u27 27) u91 91),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2865 u64 64),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z823,(R Z4028 u106 106),Z823,Z823⟩,⟨Z1516,Z5244,Z1516,Z1516⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5740 u106 106),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3061,(R (R Z7367 u16 16) u30 30),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3375,(R (R Z7654 u30 30) u104 104),(R u12 Z158 12)⟩,⟨Z1038,(R (R Z4495 u27 27) u91 91),Z1038,Z1038⟩,⟨Z1784,Z5387,Z1784,Z1784⟩,⟨Z2639,Z5869,Z2639,Z2639⟩⟩,⟨⟨Z333,Z3617,(R (R Z7826 u64 64) u128 128),Z333⟩,⟨(R u87 Z1200 87),(R Z4690 u106 106),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2006,(R (R Z5593 u27 27) u91 91),Z2006,Z2006⟩,⟨Z2776,(R (R Z6900 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z3816,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨Z1341,Z4863,Z1341,Z1341⟩,⟨(R u107 Z2239 107),(R (R Z5682 u27 27) u91 91),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2921 113),Z7246,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z905 u22 22),Z4224,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R Z1570 u78 78),Z5264,(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R Z2457 u16 16),Z5764,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3102,(R Z7405 u104 104),Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3153,(R (R Z7455 u30 30) u104 104),(R u65 Z29 65)⟩,⟨(R u87 Z968 87),Z4296,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1621 u91 91),Z5295,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u113 Z2514 113),Z5789,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z205 1),Z3454,(R Z7700 u30 30),(R u1 Z205 1)⟩,⟨Z1125,(R Z4530 u106 106),Z1125,Z1125⟩,⟨Z1863,(R Z5442 u22 22),Z1863,Z1863⟩,⟨Z2671,(R (R (R Z6599 u30 30) u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨Z366,Z3675,Z366,Z366⟩,⟨(R u87 Z1236 87),Z4773,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2057,(R Z5619 u106 106),Z2057,Z2057⟩,⟨(R u87 Z2817 87),(R (R Z7062 u16 16) u104 104),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u45 Z634 45),Z3862,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1426,Z4900,Z1426,Z1426⟩,⟨(R u45 Z2306 45),(R (R Z5702 u27 27) u91 91),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2976,(R (R Z7286 u64 64) u128 128),Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3232 u64 64),(R Z7522 u30 30),(R u65 Z63 65)⟩,⟨Z1001,(R (R Z4423 u27 27) u91 91),Z1001,Z1001⟩,⟨Z1668,Z5342,Z1668,Z1668⟩,⟨(R u49 Z2532 49),Z5814,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u14 Z262 14),Z3500,(R (R Z7747 u64 64) u128 128),(R u14 Z262 14)⟩,⟨Z1143,Z4584,Z1143,Z1143⟩,⟨Z1913,(R Z5460 u22 22),Z1913,Z1913⟩,⟨(R u49 Z2700 49),Z6781,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z393,Z3722,Z393,Z393⟩,⟨(R Z1278 u27 27),(R Z4806 u22 22),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5649,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2841,(R Z7159 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R Z748 u16 16),Z3884,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1464 u76 76) u91 91),(R (R Z5216 u22 22) u106 106),(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,⟨(R u109 Z2326 109),Z5721,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u43 Z3011 43),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3322,(R (R (R Z7604 u30 30) u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1024,(R (R Z4476 u27 27) u91 91),Z1024,Z1024⟩,⟨Z1748,Z5370,Z1748,Z1748⟩,⟨(R u49 Z2588 49),(R Z5854 u106 106),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z304,Z3581,(R (R (R (R Z7786 u30 30) u64 64) u104 104) u128 128),Z304⟩,⟨(R u87 Z1188 87),Z4644,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1967,(R Z5499 u22 22),Z1967,Z1967⟩,⟨(R Z2757 u22 22),(R (R Z6850 u30 30) u104 104),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z3769,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨Z1321,(R (R Z4847 u27 27) u91 91),Z1321,Z1321⟩,⟨(R u43 Z2224 43),(R (R Z5667 u27 27) u91 91),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2873,(R Z7193 u30 30),Z2873,Z2873⟩⟩,⟨⟨(R Z827 u78 78),Z4044,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1547,(R (R Z5249 u27 27) u91 91),Z1547,Z1547⟩,⟨(R u109 Z2363 109),Z5744,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3075 u64 64),(R (R Z7377 u16 16) u104 104),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨Z164,Z3385,(R Z7661 u104 104),Z164⟩,⟨Z1042,(R (R Z4499 u27 27) u91 91),Z1042,Z1042⟩,⟨(R u107 Z1815 107),Z5394,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2647,(R Z6037 u16 16),Z2647,Z2647⟩⟩,⟨⟨(R u87 Z340 87),Z3632,(R (R (R Z7836 u64 64) u104 104) u128 128),(R u87 Z340 87)⟩,⟨Z1220,Z4700,Z1220,Z1220⟩,⟨Z2020,(R (R Z5597 u27 27) u91 91),Z2020,Z2020⟩,⟨Z2780,(R (R Z6916 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨(R u107 Z556 107),Z3823,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1345,Z4868,Z1345,Z1345⟩,⟨(R u43 Z2243 43),(R (R Z5686 u27 27) u91 91),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2937 113),(R Z7251 u104 104),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z920,Z4240,Z920,Z920⟩,⟨Z1576,Z5268,Z1576,Z1576⟩,⟨(R Z2483 u104 104),Z5769,(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨(R u45 Z3108 45),(R Z7417 u104 104),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u45 Z3119 45),Z7429,(R u1 Z18 1)⟩,⟨Z926,Z4252,Z926,Z926⟩,⟨(R (R Z1598 u23 23) u27 27),Z5274,(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u49 Z2491 49),(R Z5774 u106 106),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z183,Z3394,(R (R (R Z7677 u64 64) u104 104) u128 128),Z183⟩,⟨(R u87 Z1070 87),(R (R Z4504 u27 27) u91 91),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1833,(R Z5404 u106 106),Z1833,Z1833⟩,⟨Z2659,(R Z6170 u16 16),Z2659,Z2659⟩⟩,⟨⟨(R u87 Z345 87),Z3641,Z7843,(R u87 Z345 87)⟩,⟨(R (R Z1225 u22 22) u23 23),Z4712,(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨(R Z2044 u104 104),Z5603,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2785,(R (R Z6981 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z3830,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1352,Z4873,Z1352,Z1352⟩,⟨(R u43 Z2248 43),(R (R Z5691 u27 27) u91 91),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2952,(R Z7257 u30 30),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3181 u30 30) u64 64),(R (R (R Z7478 u64 64) u104 104) u128 128),(R u1 Z36 1)⟩,⟨Z990,(R Z4320 u22 22),Z990,Z990⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5302 u106 106),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2519 113),Z5797,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3462,(R (R (R Z7722 u64 64) u104 104) u128 128),(R u65 Z225 65)⟩,⟨Z1131,Z4548,Z1131,Z1131⟩,⟨Z1883,(R (R (R Z5447 u22 22) u27 27) u91 91),Z1883,Z1883⟩,⟨Z2676,(R (R Z6685 u64 64) u128 128),Z2676,Z2676⟩⟩,⟨⟨(R Z377 u16 16),Z3684,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1241,Z4783,Z1241,Z1241⟩,⟨Z2062,Z5630,Z2062,Z2062⟩,⟨(R u87 Z2822 87),(R Z7101 u104 104),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u109 Z664 109),Z3873,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1431,(R (R Z5196 u27 27) u91 91),Z1431,Z1431⟩,⟨(R u45 Z2311 45),(R (R Z5707 u27 27) u91 91),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2990,(R Z7296 u16 16),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3252,(R (R (R Z7538 u30 30) u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1006,Z4440,Z1006,Z1006⟩,⟨(R Z1676 u128 128),(R (R Z5353 u27 27) u91 91),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2553 113),Z5830,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z285,Z3519,Z7759,Z285⟩,⟨(R u87 Z1175 87),(R Z4600 u106 106),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1939,(R Z5476 u22 22),Z1939,Z1939⟩,⟨(R u113 Z2718 113),Z6801,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z404 u104 104),Z3741,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R Z1302 u91 91),Z4833,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2177,(R (R Z5656 u27 27) u91 91),Z2177,Z2177⟩,⟨Z2850,(R (R Z7179 u16 16) u30 30),Z2850,Z2850⟩⟩,⟨⟨Z773,Z3984,Z773,Z773⟩,⟨(R Z1490 u30 30),Z5236,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2331 45),Z5731,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3033 107),(R Z7357 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨Z141,Z3337,(R Z7643 u30 30),Z141⟩,⟨Z1029,(R (R Z4488 u27 27) u91 91),Z1029,Z1029⟩,⟨Z1769,(R Z5376 u106 106),Z1769,Z1769⟩,⟨(R u113 Z2613 113),(R Z5862 u106 106),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3608,(R Z7797 u104 104),(R Z321 u23 23)⟩,⟨(R u87 Z1193 87),(R Z4673 u106 106),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z1991 u104 104),(R Z5507 u22 22),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2769,(R (R Z6862 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3794,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R Z1333 u30 30),Z4854,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u107 Z2229 107),(R (R (R Z5674 u27 27) u91 91) u106 106),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z2890 u104 104) u128 128),Z7227,(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4206 u27 27) u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1556,(R (R Z5255 u27 27) u91 91),Z1556,Z1556⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5751,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3082,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3082,Z3082⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u109 Z3139 109),(R Z7438 u104 104),(R u65 Z22 65)⟩,⟨Z932,(R (R Z4267 u27 27) u91 91),Z932,Z932⟩,⟨(R u87 Z1606 87),Z5282,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2507 113),(R Z5778 u106 106),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z190,Z3433,Z7682,Z190⟩,⟨Z1077,(R (R Z4509 u27 27) u91 91),Z1077,Z1077⟩,⟨Z1849,Z5413,Z1849,Z1849⟩,⟨Z2664,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2664,Z2664⟩⟩,⟨⟨Z354,Z3656,Z354,Z354⟩,⟨(R u87 Z1229 87),Z4720,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2050,Z5608,Z2050,Z2050⟩,⟨Z2792,(R Z7016 u104 104),Z2792,Z2792⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z3847,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1356,Z4882,Z1356,Z1356⟩,⟨(R u43 (R u12 Z2252 12) 43),(R (R (R Z5695 u27 27) u91 91) u106 106),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z2960,(R (R Z7271 u64 64) u128 128),Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3205 u128 128),Z7502,(R u1 Z40 1)⟩,⟨Z994,(R Z4340 u22 22),Z994,Z994⟩,⟨Z1653,Z5307,Z1653,Z1653⟩,⟨(R u49 Z2525 49),(R Z5802 u106 106),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3467,(R Z7734 u30 30),(R u65 Z233 65)⟩,⟨Z1135,Z4560,Z1135,Z1135⟩,⟨Z1887,(R (R (R Z5451 u22 22) u27 27) u91 91),Z1887,Z1887⟩,⟨Z2680,(R Z6739 u30 30),Z2680,Z2680⟩⟩,⟨⟨Z381,Z3708,Z381,Z381⟩,⟨Z1245,Z4795,Z1245,Z1245⟩,⟨Z2066,(R Z5639 u106 106),Z2066,Z2066⟩,⟨(R u87 Z2829 87),(R Z7119 u30 30),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),Z3877,(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨Z1450,Z5204,Z1450,Z1450⟩,⟨(R u109 Z2316 109),(R Z5711 u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z2996 u106 106),(R Z7309 u16 16),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩⟩,⟨⟨⟨Z88,(R Z3261 u128 128),(R Z7569 u30 30),Z88⟩,⟨Z1016,Z4464,Z1016,Z1016⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5358 u27 27) u91 91),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2557 113),(R Z5841 u106 106),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3545,(R Z7769 u30 30),(R Z294 u78 78)⟩,⟨(R u87 Z1181 87),Z4616,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1953,(R Z5481 u22 22),Z1953,Z1953⟩,⟨Z2731,Z6824,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z440 65),Z3760,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1307,(R (R Z4840 u27 27) u91 91),Z1307,Z1307⟩,⟨(R u43 Z2214 43),(R (R Z5660 u27 27) u91 91),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2859,(R Z7184 u16 16),Z2859,Z2859⟩⟩,⟨⟨Z811,(R (R Z4004 u27 27) u91 91),Z811,Z811⟩,⟨Z1513,(R Z5241 u106 106),Z1513,Z1513⟩,⟨(R u45 Z2335 45),Z5736,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3052,(R (R (R Z7364 u16 16) u30 30) u104 104),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3353,(R (R Z7651 u64 64) u128 128),(R u12 Z150 12)⟩,⟨Z1035,(R (R (R Z4492 u27 27) u91 91) u106 106),Z1035,Z1035⟩,⟨Z1780,Z5381,Z1780,Z1780⟩,⟨Z2633,Z5866,Z2633,Z2633⟩⟩,⟨⟨Z330,Z3614,(R (R (R Z7807 u64 64) u104 104) u128 128),Z330⟩,⟨(R u87 Z1197 87),(R Z4684 u106 106),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z1995 u104 104),(R (R Z5590 u27 27) u91 91),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2773,(R Z6885 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z3810,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1337,Z4858,Z1337,Z1337⟩,⟨(R u107 Z2234 107),(R (R Z5678 u27 27) u91 91),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u49 Z2898 49),Z7238,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4212,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1566 u78 78),Z5259,(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5760,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3099 u128 128),Z7399,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u109 Z3147 109),Z7448,(R u65 Z26 65)⟩,⟨(R (R Z958 u23 23) u27 27),Z4280,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u87 Z1613 87),Z5290,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2511 113),Z5786,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3439,Z7695,(R u1 Z195 1)⟩,⟨Z1122,Z4514,Z1122,Z1122⟩,⟨Z1858,(R (R (R Z5431 u22 22) u27 27) u91 91),Z1858,Z1858⟩,⟨Z2668,(R (R Z6577 u30 30) u104 104),Z2668,Z2668⟩⟩,⟨⟨Z360,Z3670,Z360,Z360⟩,⟨(R u87 Z1233 87),(R Z4769 u22 22),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2054,Z5613,Z2054,Z2054⟩,⟨Z2804,(R Z7044 u30 30),Z2804,Z2804⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z3859,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1413,Z4895,Z1413,Z1413⟩,⟨(R u45 Z2299 45),(R (R Z5699 u27 27) u91 91),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2968,(R Z7278 u104 104),Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3209,(R (R Z7511 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z998,(R Z4364 u22 22),Z998,Z998⟩,⟨Z1662,(R (R (R Z5315 u22 22) u27 27) u91 91),Z1662,Z1662⟩,⟨(R u49 Z2529 49),(R Z5806 u106 106),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u14 Z249 14),Z3495,(R Z7739 u30 30),(R u14 Z249 14)⟩,⟨Z1140,Z4572,Z1140,Z1140⟩,⟨(R u45 Z1892 45),(R Z5456 u22 22),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2688 49),(R (R Z6770 u16 16) u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z387,Z3715,Z387,Z387⟩,⟨Z1254,(R Z4802 u22 22),Z1254,Z1254⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5643,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2833 87),(R Z7141 u30 30),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z724,Z3881,Z724,Z724⟩,⟨(R (R Z1460 u76 76) u91 91),(R (R (R Z5210 u22 22) u27 27) u91 91),(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,⟨(R u109 Z2323 109),Z5718,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u43 Z3002 43),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3318,(R (R Z7596 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1021,(R (R Z4471 u27 27) u91 91),Z1021,Z1021⟩,⟨Z1731,(R (R Z5362 u27 27) u91 91),Z1731,Z1731⟩,⟨(R u49 Z2578 49),Z5848,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3553,(R (R (R Z7781 u30 30) u64 64) u128 128),(R Z298 u78 78)⟩,⟨(R u87 Z1185 87),(R Z4628 u106 106),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1962,(R (R Z5495 u22 22) u106 106),Z1962,Z1962⟩,⟨Z2748,Z6846,Z2748,Z2748⟩⟩,⟨⟨(R u14 Z466 14),Z3764,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1315,(R (R Z4844 u27 27) u91 91),Z1315,Z1315⟩,⟨(R u43 Z2221 43),(R (R Z5664 u27 27) u91 91),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2866 u64 64),Z7190,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4032,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1517,Z5245,Z1517,Z1517⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5741 u106 106),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3067,(R (R Z7368 u16 16) u30 30),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3378,(R Z7656 u30 30),(R u12 Z159 12)⟩,⟨Z1039,(R (R Z4496 u27 27) u91 91),Z1039,Z1039⟩,⟨(R u43 Z1789 43),Z5388,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2640,Z5953,Z2640,Z2640⟩⟩,⟨⟨(R u87 Z334 87),Z3618,(R (R Z7829 u64 64) u128 128),(R u87 Z334 87)⟩,⟨Z1201,(R Z4691 u106 106),Z1201,Z1201⟩,⟨Z2012,(R (R Z5594 u27 27) u91 91),Z2012,Z2012⟩,⟨Z2777,(R Z6901 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z3817,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1342,Z4864,Z1342,Z1342⟩,⟨(R u107 Z2240 107),(R (R Z5683 u27 27) u91 91),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2924 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z906 u22 22),(R Z4230 u106 106),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1571 u78 78),Z5265,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5765,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3103 u128 128),Z7406,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3158,(R Z7459 u30 30),(R u65 Z30 65)⟩,⟨(R u87 Z969 87),Z4300,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1625,Z5296,Z1625,Z1625⟩,⟨(R u113 Z2515 113),Z5791,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3455,(R Z7703 u30 30),(R u1 Z206 1)⟩,⟨Z1126,(R Z4532 u106 106),Z1126,Z1126⟩,⟨Z1866,(R (R (R Z5443 u22 22) u27 27) u91 91),Z1866,Z1866⟩,⟨Z2672,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨Z369,Z3677,Z369,Z369⟩,⟨(R u87 Z1237 87),Z4775,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2058,Z5622,Z2058,Z2058⟩,⟨Z2818,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u109 Z657 109),Z3863,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u12 Z1427 12),Z4901,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2307 45),(R (R Z5703 u27 27) u91 91),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2979,(R (R Z7289 u64 64) u128 128),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3234 u64 64),Z7526,(R u65 Z64 65)⟩,⟨Z1002,(R (R Z4424 u27 27) u91 91),Z1002,Z1002⟩,⟨Z1672,(R Z5346 u106 106),Z1672,Z1672⟩,⟨(R u113 Z2549 113),Z5818,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3501,(R Z7754 u104 104),(R Z270 u22 22)⟩,⟨Z1144,Z4586,Z1144,Z1144⟩,⟨(R u109 Z1918 109),(R Z5461 u22 22),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2708 113),Z6788,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z396,Z3733,Z396,Z396⟩,⟨Z1286,(R Z4809 u22 22),Z1286,Z1286⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5651,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2843,(R (R (R Z7162 u64 64) u104 104) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R Z749 u16 16),Z3885,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1465 u76 76),(R Z5217 u22 22),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2327 109),Z5723,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u43 Z3016 43),(R (R Z7344 u16 16) u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3325,(R (R (R Z7622 u64 64) u104 104) u128 128),(R u65 Z126 65)⟩,⟨Z1025,(R (R Z4480 u27 27) u91 91),Z1025,Z1025⟩,⟨Z1749,Z5372,Z1749,Z1749⟩,⟨(R u113 Z2602 113),(R Z5856 u106 106),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z307,Z3589,(R (R (R Z7790 u30 30) u64 64) u128 128),Z307⟩,⟨(R u87 Z1189 87),Z4648,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1976,(R Z5500 u22 22),Z1976,Z1976⟩,⟨(R Z2760 u22 22),(R (R (R Z6855 u30 30) u64 64) u128 128),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z3771,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨Z1322,(R (R Z4848 u27 27) u91 91),Z1322,Z1322⟩,⟨(R u43 Z2225 43),(R (R Z5668 u27 27) u91 91),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2879,Z7200,Z2879,Z2879⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4048,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1549,(R (R Z5250 u27 27) u91 91),Z1549,Z1549⟩,⟨(R (R Z2381 u78 78) u106 106),Z5745,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3076,(R Z7378 u16 16),Z3076,Z3076⟩⟩⟩,⟨⟨⟨Z173,Z3388,(R (R Z7672 u64 64) u128 128),Z173⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R Z4500 u27 27) u91 91),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R u107 Z1818 107),Z5395,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2648,Z6073,Z2648,Z2648⟩⟩,⟨⟨Z341,Z3633,(R Z7837 u104 104),Z341⟩,⟨Z1221,Z4701,Z1221,Z1221⟩,⟨Z2021,Z5599,Z2021,Z2021⟩,⟨Z2781,(R (R Z6923 u16 16) u30 30),Z2781,Z2781⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z3825,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1346,Z4869,Z1346,Z1346⟩,⟨(R u43 Z2244 43),(R (R (R Z5687 u27 27) u91 91) u106 106),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2942,Z7252,Z2942,Z2942⟩⟩,⟨⟨Z921,Z4241,Z921,Z921⟩,⟨Z1582,Z5269,Z1582,Z1582⟩,⟨(R Z2484 u128 128),Z5770,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R u45 Z3111 45),Z7423,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40239 ok40239)
