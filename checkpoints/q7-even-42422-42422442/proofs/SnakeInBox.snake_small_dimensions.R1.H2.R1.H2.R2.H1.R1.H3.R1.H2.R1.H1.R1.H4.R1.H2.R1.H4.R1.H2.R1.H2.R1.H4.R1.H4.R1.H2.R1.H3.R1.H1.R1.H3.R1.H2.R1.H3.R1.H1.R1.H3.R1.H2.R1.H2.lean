import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s30231 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 57349) (lf 57349)) (node (lf 57728185999397) (lf 8264898036627138740254) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535523156041) (lf 129757338566764) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057873069) (lf 6567806592340562624548) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 900812293645844612) (lf 1144021517400522768) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 35737416605713) (lf 7527082322370501181480) (lf 35737416605713) (lf 35737416605713)) (node (lf 9003002017000365523092) (lf 747672308155727880) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367919587536) (lf 114361826410544) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10035389090457605750796) (lf 927848738507571264) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12953559213) (lf 8855392013067104190508) (lf 12953559213) (lf 12953559213)) (node (lf 1024093) (lf 12617613324) (lf 1024093) (lf 1024093)) (lf 139104664395965)) (node (node (lf 999887088878043286) (lf 6641584550441164013584) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 114912455598217) (lf 8855446067257749012544) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676933) (lf 1062963871201722448) (lf 15906676933) (lf 15906676933)) (lf 3162407))) (node (node (node (lf 1335443) (lf 3244397) (lf 1335443) (lf 1335443)) (node (lf 1342096881098178570) (lf 7527082316872943042590) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 62128917192777) (lf 14966620196) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855504637150434525356) (lf 882808892064038948) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 42334217707533) (lf 1134993975837745182) (lf 42334217707533) (lf 42334217707533)) (node (lf 16308936883) (lf 8855337967672552390696) (lf 16308936883) (lf 16308936883)) (node (lf 1827015) (lf 114358336749576) (lf 1827015) (lf 1827015)) (node (lf 16980549875) (lf 129754318340146) (lf 16980549875) (lf 16980549875))) (node (node (lf 936836693155233932) (lf 1144024267454660680) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1581244) (lf 9371810779537410097204) (lf 1581244) (lf 1581244)) (node (lf 1843297) (lf 93468018163726) (lf 1843297) (lf 1843297)) (lf 17114710238)) (node (node (lf 352291) (lf 9297933711458680799248) (lf 352291) (lf 352291)) (node (lf 8634004080183119200394) (lf 8855446071655795523656) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129454227529) (lf 91270202916902) (lf 62129454227529) (lf 62129454227529)) (lf 3522869))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964965) (lf 8265042151815214858270) (lf 59926403964965) (lf 59926403964965)) (node (lf 132505178579145) (lf 1826872) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192058063) (lf 882808892198256678) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1171471) (lf 1144021519011135528) (lf 1171471) (lf 1171471)) (node (lf 134702322573477) (lf 7084360466799689891884) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777865) (lf 103364831576076) (lf 1777865) (lf 1777865)) (node (lf 8523800691) (lf 1062963873886077008) (lf 8523800691) (lf 8523800691))) (node (node (lf 10671546515) (lf 1008922871206674467) (lf 10671546515) (lf 10671546515)) (node (lf 125908377215173) (lf 8265096207105371308084) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 12617777300) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244301)) (node (node (lf 6641602578041397330052) (lf 8855301925681393827856) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 130305886871693) (lf 9372081008709192351820) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638241449) (lf 134151156957232) (lf 15638241449) (lf 15638241449)) (lf 3375433))) (node (node (node (lf 1140924421) (lf 878296495001272336) (lf 1140924421) (lf 1140924421)) (node (lf 1062952877763674276) (lf 9371900839435329765406) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1745107) (lf 1071938084302340104) (lf 1745107) (lf 1745107)) (node (lf 62129856913457) (lf 936852087995236394) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 113810124955783) (lf 1135014320024813612) (lf 113810124955783) (lf 113810124955783)) (node (lf 3825639465) (lf 9371810775139363586092) (lf 3825639465) (lf 3825639465)) (node (lf 2056403) (lf 846770197829599244) (lf 2056403) (lf 2056403)) (node (lf 17114816755) (lf 129757942218856) (lf 17114816755) (lf 17114816755))) (node (node (lf 10671579275) (lf 1144046257687216240) (lf 10671579275) (lf 10671579275)) (node (lf 8486430125394151096454) (lf 9371846814931498893376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8929278100447367282850) (lf 9932570672) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391773)) (node (node (lf 15503515783) (lf 8855391997673941401616) (lf 15503515783) (lf 15503515783)) (node (lf 1695823) (lf 9372081028500401651824) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 1062957274937262148) (lf 16040943819) (lf 16040943819)) (lf 3539279)))) (node (node (node (node (lf 1106053) (lf 3539297) (lf 1106053) (lf 1106053)) (node (lf 57727649128457) (lf 6641602572536254922782) (lf 57727649128457) (lf 57727649128457)) (node (lf 53331750412361) (lf 14161510560) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091621) (lf 9002776810074652622884) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2885787659) (lf 864777994168983582) (lf 2885787659) (lf 2885787659)) (node (lf 62126769446953) (lf 9297969753449839362088) (lf 62126769446953) (lf 62126769446953)) (node (lf 974931) (lf 103363220209672) (lf 974931) (lf 974931)) (node (lf 7852679219) (lf 1540144) (lf 7852679219) (lf 7852679219))) (node (node (lf 88520417992845) (lf 1008913531800387648) (lf 88520417992845) (lf 88520417992845)) (node (lf 16980091053) (lf 9298167914032467279916) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 8781587004781436207116) (lf 14832804045) (lf 14832804045)) (lf 1139548160517701820)) (node (node (lf 106113677910161) (lf 8264898028930557345808) (lf 106113677910161) (lf 106113677910161)) (node (lf 8560262142083443769540) (lf 9372026958916594040896) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15369543845) (lf 15838904428) (lf 15369543845) (lf 15369543845)) (lf 3326247))) (node (node (node (lf 2483101701) (lf 3342703) (lf 2483101701) (lf 2483101701)) (node (lf 1342130965958639626) (lf 8855247890182446678046) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 101553901350691461164236816) (lf 14161362986) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1957999) (lf 12617809956) (lf 1957999) (lf 1957999))) (node (node (lf 112709673787531) (lf 1144001175226703902) (lf 112709673787531) (lf 112709673787531)) (node (lf 1990835) (lf 9298077839840896450600) (lf 1990835) (lf 1990835)) (node (lf 1777753) (lf 846754804666581004) (lf 1777753) (lf 1777753)) (node (lf 139104664576181) (lf 507960) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10403094675) (lf 954875282128011340) (lf 10403094675) (lf 10403094675)) (node (lf 565315) (lf 9298059832039456702516) (lf 565315) (lf 565315)) (node (lf 1585320401457315920) (lf 936852086116188174) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3252619)) (node (node (lf 1466531) (lf 7527082309176361648144) (lf 1466531) (lf 1466531)) (node (lf 59928820162629) (lf 9372026963314640552008) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282128667113555558440) (lf 882798996190953514) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3408193))) (node (node (node (lf 2617319431) (lf 3441021) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416781) (lf 7822338308443889827870) (lf 59926672416781) (lf 59926672416781)) (node (lf 132505178579089) (lf 130856045215854) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194319) (lf 127554489745446) (lf 16175194319) (lf 16175194319))) (node (node (lf 87420906365067) (lf 878307491996762156) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702322458773) (lf 7822230229749414133804) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007691) (lf 1062937482385784844) (lf 1007691) (lf 1007691)) (node (lf 16376463576) (lf 15839232108) (lf 16376463576) (lf 16376463576))) (node (node (lf 1237127) (lf 1135023667417153620) (lf 1237127) (lf 1237127)) (node (lf 7822338331541218279556) (lf 8855446060660679245876) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876163) (lf 129753110708332) (lf 1876163) (lf 1876163)) (lf 3375377)) (node (node (lf 8412526040113556504708) (lf 7822320286348798918672) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121510062301325) (lf 8855446074954330406990) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789159081) (lf 11946688562) (lf 132506789159081) (lf 132506789159081)) (lf 3490121))) (node (node (node (lf 40134926016521) (lf 900827137522073616) (lf 40134926016521) (lf 40134926016521)) (node (lf 11476983951) (lf 9298239963929923944478) (lf 11476983951) (lf 11476983951)) (node (lf 1744981) (lf 87970057420808) (lf 1744981) (lf 1744981)) (node (lf 62129722499121) (lf 107763548586026) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1187857) (lf 927848737702264884) (lf 1187857) (lf 1187857)) (node (lf 16845873331) (lf 8855337969871575646252) (lf 16845873331) (lf 16845873331)) (node (lf 2056347) (lf 103363488645132) (lf 2056347) (lf 2056347)) (lf 2056427)) (node (node (lf 19059130380) (lf 1144052856904466556) (lf 19059130380) (lf 19059130380)) (node (lf 57729259970569) (lf 8855355995265201438784) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258149) (lf 1062947378527305778) (lf 7047258149) (lf 7047258149)) (lf 3522845)) (node (node (lf 22542605918217) (lf 9298167898639304491024) (lf 22542605918217) (lf 22542605918217)) (node (lf 100948774286038799349235726) (lf 122604673761288) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1941613) (lf 1071971071261786192) (lf 1941613) (lf 1941613)) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3309923) (lf 1597573) (lf 1597573)) (node (lf 128104447402121) (lf 7600833264370896437278) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412305) (lf 129757338665068) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104396091565) (lf 103365099257892) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11476770955) (lf 900827138461597726) (lf 11476770955) (lf 11476770955)) (node (lf 11216124835161333661736) (lf 7600923341861002149928) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 974871) (lf 9127264264) (lf 974871) (lf 974871)) (node (lf 1126034063570387122) (lf 13959299120) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 114909770817679) (lf 1135014321366990912) (lf 114909770817679) (lf 114909770817679)) (node (lf 69823350956063) (lf 9372080991117006307372) (lf 69823350956063) (lf 69823350956063)) (node (lf 794719) (lf 134149814779916) (lf 794719) (lf 794719)) (lf 69827243663423)) (node (node (lf 105563922088080) (lf 6641602564839673528336) (lf 105563922088080) (lf 105563922088080)) (node (lf 8560262142083443769480) (lf 8265060189303468556360) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040927463) (lf 90170691289124) (lf 16040927463) (lf 16040927463)) (lf 3309867))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (node (lf 15772000427) (lf 7527136360068471586846) (lf 15772000427) (lf 15772000427)) (node (lf 114912858316945) (lf 14161510448) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856897103) (lf 9003074047650059616292) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 112711552868493) (lf 878296496611885096) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325255864371) (lf 9298113868637915480104) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510288969) (lf 765693309909024780) (lf 6510288969) (lf 6510288969)) (node (lf 16980549813) (lf 15838576696) (lf 16980549813) (lf 16980549813))) (node (node (lf 98966046916740) (lf 1008918479804039244) (lf 98966046916740) (lf 98966046916740)) (node (lf 1613893) (lf 8265060178308352278580) (lf 1613893) (lf 1613893)) (node (lf 8302034753247350751392) (lf 9529966606) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3547567)) (node (node (lf 88255274414891845003001860) (lf 8855247882485865283600) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100344827939109294114947140) (lf 8855365009061525962828) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789404873) (lf 11409817642) (lf 132506789404873) (lf 132506789404873)) (lf 3522881))) (node (node (node (lf 11208302727) (lf 3359103) (lf 11208302727) (lf 11208302727)) (node (lf 103915460059277) (lf 9371864810638310735902) (lf 103915460059277) (lf 103915460059277)) (node (lf 132506252353681) (lf 846753704886501384) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040911055) (lf 103365501911082) (lf 16040911055) (lf 16040911055))) (node (node (lf 113809185431687) (lf 954857689941966892) (lf 113809185431687) (lf 113809185431687)) (node (lf 12013854871) (lf 9371756731943835041836) (lf 12013854871) (lf 12013854871)) (node (lf 1827037) (lf 6567779557548658819084) (lf 1827037) (lf 1827037)) (node (lf 1900760) (lf 127556503011396) (lf 1900760) (lf 1900760))) (node (node (lf 153937533927446) (lf 1080987063388209219) (lf 153937533927446) (lf 153937533927446)) (node (lf 1630279) (lf 9372026952319524274228) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 90169885982756) (lf 1892547) (lf 1892547)) (lf 3522833)) (node (node (lf 10847144904496058220550) (lf 7822338300747308433424) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130305886822541) (lf 9298167936022699835476) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742795) (lf 1310776) (lf 7315742795) (lf 7315742795)) (lf 3440973))) (node (node (node (lf 110510650499207) (lf 1008885487810928656) (lf 110510650499207) (lf 110510650499207)) (node (lf 11409866894) (lf 7084324435803647606824) (lf 11409866894) (lf 11409866894)) (node (lf 134705007206597) (lf 1044923083607834632) (lf 134705007206597) (lf 134705007206597)) (node (lf 13577312605488510795824) (lf 129753781469226) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 26939175854089) (lf 1144013272338382900) (lf 26939175854089) (lf 26939175854089)) (node (lf 16845791403) (lf 8265060173910305767468) (lf 16845791403) (lf 16845791403)) (node (lf 6510321741) (lf 97865930522636) (lf 6510321741) (lf 6510321741)) (lf 1711436586065756252)) (node (node (lf 156136825372684) (lf 7084261372214724771856) (lf 156136825372684) (lf 156136825372684)) (node (lf 99135754527523827993837576) (lf 8265069192104676802624) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7852564549) (lf 129752305074232) (lf 7852564549) (lf 7852564549)) (lf 3473695)) (node (node (lf 57727649128487) (lf 9372080975723843518480) (lf 57727649128487) (lf 57727649128487)) (node (lf 131405666967695) (lf 116011094343692) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727060930637) (lf 1071986464424575084) (lf 68727060930637) (lf 68727060930637)) (lf 3359063)))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 1597575) (lf 1597575)) (node (lf 1044928033423917192) (lf 9297933719155262193694) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535388905489) (lf 122606552809508) (lf 44535388905489) (lf 44535388905489)) (node (lf 130307497500845) (lf 97867541135396) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1155085) (lf 1008895937332641822) (lf 1155085) (lf 1155085)) (node (lf 91882494649641645356941328) (lf 9298023796645367906344) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1777863) (lf 1062952875280138248) (lf 1777863) (lf 1777863)) (node (lf 68727329300533) (lf 15838576688) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 114909770817673) (lf 927851487487967304) (lf 114909770817673) (lf 114909770817673)) (node (lf 175926223028280) (lf 7822284277342989189172) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843423) (lf 103364831592462) (lf 1843423) (lf 1843423)) (lf 14093884494345342271550)) (node (node (lf 1008911880453079184) (lf 7600833256674315042832) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13893214411) (lf 8855365006862502707272) (lf 13893214411) (lf 13893214411)) (node (lf 16040911015) (lf 1062939682751217700) (lf 16040911015) (lf 16040911015)) (lf 3244337))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 8855301933377975222302) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353743) (lf 1062972119552196658) (lf 132506252353743) (lf 132506252353743)) (node (lf 13503521126143666995278) (lf 103365233475622) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 7527046280383705464964) (lf 918841537642201128) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1387172460461703204) (lf 9371954888128416448552) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14564368585) (lf 9933258764) (lf 14564368585) (lf 14564368585)) (node (lf 139104664461525) (lf 936856487249707076) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 116560313360516) (lf 954876383787122766) (lf 116560313360516) (lf 116560313360516)) (node (lf 97926681115943859833552900) (lf 8265069185507607035956) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843877) (lf 130851414065166) (lf 843877) (lf 843877)) (lf 3293449)) (node (node (lf 99517145063557) (lf 7527136352371890192400) (lf 99517145063557) (lf 99517145063557)) (node (lf 130306155323595) (lf 9371900864724097204300) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175145189) (lf 107762877497392) (lf 16175145189) (lf 16175145189)) (lf 3227973))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 130304812884133) (lf 9371873817837565493278) (lf 130304812884133) (lf 130304812884133)) (node (lf 8855446076609906966672) (lf 78074452492296) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856946281) (lf 97867943788586) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671480971) (lf 1008900880973979692) (lf 10671480971) (lf 10671480971)) (node (lf 1360022) (lf 7822284272944942678060) (lf 1360022) (lf 1360022)) (node (lf 1810587) (lf 8781388846397831544844) (lf 1810587) (lf 1810587)) (node (lf 17114833147) (lf 8781713142954398154832) (lf 17114833147) (lf 17114833147))) (node (node (lf 253979) (lf 1144037461594194016) (lf 253979) (lf 253979)) (node (lf 15503794375) (lf 7822320312737077985344) (lf 15503794375) (lf 15503794375)) (node (lf 1925283) (lf 93468420866090) (lf 1925283) (lf 1925283)) (lf 3473689)) (node (node (lf 11342766215) (lf 7822347307946563190800) (lf 11342766215) (lf 11342766215)) (node (lf 8707800064226900869260) (lf 9372081013107238862932) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846266603) (lf 134153036365940) (lf 16846266603) (lf 16846266603)) (lf 3408207))) (node (node (node (lf 110512261177481) (lf 1080953530431176720) (lf 110512261177481) (lf 110512261177481)) (node (lf 15973269646) (lf 8264916056523206393896) (lf 15973269646) (lf 15973269646)) (node (lf 9003002018649834406084) (lf 738665108900970504) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107217) (lf 12616925232) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 44531361882121) (lf 918839888039215168) (lf 44531361882121) (lf 44531361882121)) (node (lf 137451571331226) (lf 7822347323339725979692) (lf 137451571331226) (lf 137451571331226)) (node (lf 8389369941) (lf 882808890453426188) (lf 8389369941) (lf 8389369941)) (lf 139105067245805)) (node (node (lf 10551960982613777399830) (lf 8855148803294062952464) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128107132035271) (lf 8265096213702441074752) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443580645) (lf 1540244) (lf 16443580645) (lf 16443580645)) (lf 3195173)) (node (node (lf 31339370061861) (lf 7379454321087469649950) (lf 31339370061861) (lf 31339370061861)) (node (lf 8781650092566125297806) (lf 14161281172) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110016382146554406048989228) (lf 747687701318516772) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3539291))))) (node (node (node (node (node (lf 90117) (lf 3473761) (lf 90117) (lf 90117)) (node (lf 57727112224777) (lf 8855193846986918133790) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750412365) (lf 1212499) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127639757) (lf 765702100364902436) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 900812294115631238) (lf 878294296917508126) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 62126769446957) (lf 7822230227550390878248) (lf 62126769446957) (lf 62126769446957)) (node (lf 729159) (lf 8560036922513145774088) (lf 729159) (lf 729159)) (node (lf 132507124990160) (lf 127555966140464) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10035389090457605750792) (lf 954868685058244672) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16980123837) (lf 9298113870836938735660) (lf 16980123837) (lf 16980123837)) (node (lf 15101305045) (lf 7674728317161321299980) (lf 15101305045) (lf 15101305045)) (lf 1139548161054703836)) (node (node (lf 999887088878043278) (lf 7084306408210998558736) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 128106595131529) (lf 9298167925027583557696) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676901) (lf 13959856208) (lf 15906676901) (lf 15906676901)) (lf 3211559))) (node (node (node (lf 1597587) (lf 3342701) (lf 1597587) (lf 1597587)) (node (lf 1342130966025822242) (lf 7600869293167915466782) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 53331750363153) (lf 116011094556710) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298240007368015970476) (lf 936852087592583204) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5167751181) (lf 1134996726899245086) (lf 5167751181) (lf 5167751181)) (node (lf 12148170899) (lf 9371846801737359360040) (lf 12148170899) (lf 12148170899)) (node (lf 1826967) (lf 129751499767816) (lf 1826967) (lf 1826967)) (node (lf 16443662549) (lf 134152364916786) (lf 16443662549) (lf 16443662549))) (node (node (lf 936836693155233928) (lf 1144024269602144328) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12953551008) (lf 7527172400960118521908) (lf 12953551008) (lf 12953551008)) (node (lf 12986944728738600517712) (lf 103363622862862) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 140204511707358)) (node (node (lf 1351843) (lf 9371720687753653223440) (lf 1351843) (lf 1351843)) (node (lf 1679437) (lf 9298167929425630068808) (lf 1679437) (lf 1679437)) (node (lf 62129453998121) (lf 11141382182) (lf 62129453998121) (lf 62129453998121)) (lf 3211583))) (node (node (node (lf 13221666949) (lf 3375485) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964941) (lf 8855337962174994251806) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724066449) (lf 116012436914256) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175194343) (lf 12617826342) (lf 16175194343) (lf 16175194343))) (node (node (lf 43432789811215) (lf 864785690750451747) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915996881045) (lf 7379508371979579588652) (lf 103915996881045) (lf 103915996881045)) (node (lf 761931) (lf 882793497290637324) (lf 761931) (lf 761931)) (node (lf 8523800679) (lf 13960183888) (lf 8523800679) (lf 8523800679))) (node (node (lf 1237139) (lf 1008922871206674499) (lf 1237139) (lf 1237139)) (node (lf 125908377247941) (lf 8855392017465150701620) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 10738630718) (lf 1892581) (lf 1892581)) (lf 3326221)) (node (node (lf 8412526040113757855906) (lf 9298023783451228373008) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 130306155323589) (lf 8265096221399022469198) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108474212521) (lf 1310768) (lf 128108474212521) (lf 128108474212521)) (lf 3408201))) (node (node (node (lf 4899020805) (lf 878300893047848976) (lf 4899020805) (lf 4899020805)) (node (lf 1062944631225090188) (lf 8855446048566051340318) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728707) (lf 9933225992) (lf 1728707) (lf 1728707)) (node (lf 62129856716849) (lf 1044938479052324906) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 13892706439) (lf 1144021519279570988) (lf 13892706439) (lf 13892706439)) (node (lf 4362543145) (lf 7527172396562072010796) (lf 4362543145) (lf 4362543145)) (node (lf 1728667) (lf 8707628891700623392780) (lf 1728667) (lf 1728667)) (node (lf 17114816747) (lf 134155988795496) (lf 17114816747) (lf 17114816747))) (node (node (lf 1302683) (lf 1144046255204073539) (lf 1302683) (lf 1302683)) (node (lf 1646665) (lf 7600977398250670227520) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 129752305074224) (lf 1876069) (lf 1876069)) (lf 3440925)) (node (node (lf 1384489) (lf 9298113855443775946768) (lf 1384489) (lf 1384489)) (node (lf 61028331806735) (lf 116009215262728) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943787) (lf 13154648132) (lf 16040943787) (lf 16040943787)) (lf 3211601)))) (node (node (node (node (lf 1138821) (lf 3162467) (lf 1138821) (lf 1138821)) (node (lf 57728185999369) (lf 7084324430306089467934) (lf 57728185999369) (lf 57728185999369)) (node (lf 62127843434569) (lf 14966816928) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057823949) (lf 93469494558756) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 2885804043) (lf 864780749256523806) (lf 2885804043) (lf 2885804043)) (node (lf 62125695639569) (lf 9371756729744811786280) (lf 62125695639569) (lf 62125695639569)) (node (lf 778263) (lf 9127198728) (lf 778263) (lf 778263)) (node (lf 8255365235) (lf 507952) (lf 8255365235) (lf 8255365235))) (node (node (lf 114908697059469) (lf 1080969474624847936) (lf 114908697059469) (lf 114908697059469)) (node (lf 106115557138605) (lf 9371954890327439704108) (lf 106115557138605) (lf 106115557138605)) (node (lf 16980353237) (lf 114358605185036) (lf 16980353237) (lf 16980353237)) (lf 9335178535360133824700)) (node (node (lf 123705863954577) (lf 8855193839290336739344) (lf 123705863954577) (lf 123705863954577)) (node (lf 7969930299079227113608) (lf 9372081002112122585152) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449944167) (lf 15973122158) (lf 7449944167) (lf 7449944167)) (lf 3162411))) (node (node (node (lf 4630585349) (lf 3375473) (lf 4630585349) (lf 4630585349)) (node (lf 1417387) (lf 9297969747952281223198) (lf 1417387) (lf 1417387)) (node (lf 114912858317001) (lf 14966669354) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826572574827) (lf 107763145932836) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 112711552835723) (lf 1144001175226966046) (lf 112711552835723) (lf 112711552835723)) (node (lf 16308920467) (lf 9371864816135868874792) (lf 16308920467) (lf 16308920467)) (node (lf 6510288981) (lf 8707502790911056789516) (lf 6510288981) (lf 6510288981)) (node (lf 134706483601589) (lf 13153894456) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12013707411) (lf 954875276826345539) (lf 12013707411) (lf 12013707411)) (node (lf 1614019) (lf 9371846808334429126708) (lf 1614019) (lf 1614019)) (node (lf 123709890896033) (lf 1044938477173276686) (lf 123709890896033) (lf 123709890896033)) (lf 3293443)) (node (node (lf 29140078370853) (lf 7600869285471334072336) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388872717) (lf 9372081006510169096264) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282160193960348811304) (lf 1044928582776586282) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3440961))) (node (node (node (lf 2617368583) (lf 3473789) (lf 2617368583) (lf 2617368583)) (node (lf 59926403915789) (lf 8265060166213724373022) (lf 59926403915789) (lf 59926403915789)) (node (lf 132506252353737) (lf 1728700) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718443) (lf 129753513033766) (lf 17114718443) (lf 17114718443))) (node (node (lf 9731956875) (lf 900827139401121836) (lf 9731956875) (lf 9731956875)) (node (lf 1098981675319574692) (lf 8264952087519248678956) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 614427) (lf 10738565132) (lf 614427) (lf 614427)) (node (lf 1999080) (lf 15973449838) (lf 1999080) (lf 1999080))) (node (node (lf 3825393673) (lf 1144030866671910996) (lf 3825393673) (lf 3825393673)) (node (lf 8412634141899923931268) (lf 9298167918430513791028) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 130852622336110) (lf 1876131) (lf 1876131)) (lf 3408145)) (node (node (lf 1324080283297005574) (lf 8265042144118633463824) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 130306155323533) (lf 9298167932724164952142) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638012073) (lf 12617777208) (lf 15638012073) (lf 15638012073)) (lf 3539273))) (node (node (node (lf 4899282953) (lf 918841536031588368) (lf 4899282953) (lf 4899282953)) (node (lf 16040419495) (lf 9372026940224896368670) (lf 16040419495) (lf 16040419495)) (node (lf 12544200349672429731908) (lf 87970057486344) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 62129454063665) (lf 114360618450986) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9346855575561) (lf 1008905283517022260) (lf 9346855575561) (lf 9346855575561)) (node (lf 12684976283) (lf 9298059827641410191404) (lf 12684976283) (lf 12684976283)) (node (lf 9224371956932425629850) (lf 1062926485121531916) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2072701)) (node (node (lf 156136825372684) (lf 6198817656675055681552) (lf 156136825372684) (lf 156136825372684)) (node (lf 57729796874249) (lf 9298077853035035983936) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852630117) (lf 11946590258) (lf 7852630117) (lf 7852630117)) (lf 3359007)) (node (node (lf 57727112241189) (lf 9371954874934276915216) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929465358) (lf 122606285062156) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930667) (lf 13959954512) (lf 68727060930667) (lf 68727060930667)) (lf 3473749)))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 1138823) (lf 1138823)) (node (lf 128104447385737) (lf 7822194193255813709854) (lf 128104447385737) (lf 128104447385737)) (node (lf 62127843434513) (lf 1826976) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057627309) (lf 1098968476816900132) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13624254603) (lf 918841536971112478) (lf 13624254603) (lf 13624254603)) (node (lf 11216124826914660876304) (lf 7822284270745919422504) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 103367511432038938879508502) (lf 882808890184990728) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2007157) (lf 15570108464) (lf 2007157) (lf 2007157))) (node (node (lf 88520417976457) (lf 1144019869408149568) (lf 88520417976457) (lf 88520417976457)) (node (lf 174826644299806) (lf 7379562419573154644020) (lf 174826644299806) (lf 174826644299806)) (node (lf 778319) (lf 9933275150) (lf 778319) (lf 778319)) (lf 14093884496544902529118)) (node (node (lf 123156108132496) (lf 7084324422609508073488) (lf 123156108132496) (lf 123156108132496)) (node (lf 8560262142083443753096) (lf 8855355999663247949896) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257863) (lf 103365100175396) (lf 15638257863) (lf 15638257863)) (lf 3326251))) (node (node (node (lf 9463472261) (lf 3506545) (lf 9463472261) (lf 9463472261)) (node (lf 1400971) (lf 7600923336363444011038) (lf 1400971) (lf 1400971)) (node (lf 123709085573321) (lf 14966816816) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826572574799) (lf 129753378816036) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 112711552835717) (lf 864783498371137576) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987412517) (lf 9371900844932887904296) (lf 64324987412517) (lf 64324987412517)) (node (lf 794713) (lf 81373256089612) (lf 794713) (lf 794713)) (node (lf 16443547861) (lf 16375513144) (lf 16443547861) (lf 16443547861))) (node (node (lf 116558232961156) (lf 1080976073842098252) (lf 116558232961156) (lf 116558232961156)) (node (lf 46734412161093) (lf 8855355988668131672116) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714764448) (lf 107761669537806) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3178761)) (node (node (lf 99517413531813) (lf 9297969740255699828752) (lf 99517413531813) (lf 99517413531813)) (node (lf 100344237589254090412032012) (lf 8265096220299510841420) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789404841) (lf 97867272699952) (lf 132506789404841) (lf 132506789404841)) (lf 3547567))) (node (node (node (lf 13355786375) (lf 3383707) (lf 13355786375) (lf 13355786375)) (node (lf 130304812884139) (lf 8265069173412979130398) (lf 130304812884139) (lf 130304812884139)) (node (lf 8855446076609906966728) (lf 76974940848136) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17114718415) (lf 1098971775351783466) (lf 17114718415) (lf 17114718415))) (node (node (lf 10671497359) (lf 954870334929666092) (lf 10671497359) (lf 10671497359)) (node (lf 1458342) (lf 7379562415175108132908) (lf 1458342) (lf 1458342)) (node (lf 1810643) (lf 738667308461096972) (lf 1810643) (lf 1810643)) (node (lf 2056315) (lf 129755526299716) (lf 2056315) (lf 2056315))) (node (node (lf 1261056277933637640) (lf 1080987068958376032) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 5302198343) (lf 9372080995515052818484) (lf 5302198343) (lf 5302198343)) (node (lf 1892515) (lf 103365100077092) (lf 1892515) (lf 1892515)) (lf 3375385)) (node (node (lf 1384615) (lf 8265060158517142978576) (lf 1384615) (lf 1384615)) (node (lf 130306960629901) (lf 9371954912317672259668) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315742763) (lf 12617777214) (lf 7315742763) (lf 7315742763)) (lf 3457357))) (node (node (node (lf 110512261111943) (lf 1008895936393117712) (lf 110512261111943) (lf 110512261111943)) (node (lf 15973302438) (lf 7379472340983537303592) (lf 15973302438) (lf 15973302438)) (node (lf 121510330671253) (lf 1062937482117349384) (lf 121510330671253) (lf 121510330671253)) (node (lf 13577312605488242360368) (lf 130853293113386) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 44531361898505) (lf 1144021519816441908) (lf 44531361898505) (lf 44531361898505)) (node (lf 103366039781530) (lf 8855355984270085161004) (lf 103366039781530) (lf 103366039781530)) (node (lf 8389402717) (lf 103363488710668) (lf 8389402717) (lf 8389402717)) (lf 1711436586065690716)) (node (node (lf 19059671052) (lf 7526983229984559317008) (lf 19059671052) (lf 19059671052)) (node (lf 99135754527527676485877768) (lf 8855365002464456196160) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564517) (lf 1212472) (lf 7852564517) (lf 7852564517)) (lf 3490079)) (node (node (lf 31338833174537) (lf 6346436652957855711262) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532684431) (lf 122608164110348) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727060930605) (lf 15839002732) (lf 68727060930605) (lf 68727060930605)) (lf 3359067)))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 1204363) (lf 1204363)) (node (lf 127554691580040) (lf 9371720695450234617886) (lf 127554691580040) (lf 127554691580040)) (node (lf 62128917192781) (lf 116011094540324) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127393965) (lf 1044925280483213348) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1140957189) (lf 1008913529518686238) (lf 1140957189) (lf 1140957189)) (node (lf 1466419) (lf 9371810772940340330536) (lf 1466419) (lf 1466419)) (node (lf 1777815) (lf 12617580552) (lf 1777815) (lf 1777815)) (node (lf 68727329169461) (lf 16375513136) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 720655664502898824) (lf 954873085252239432) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 175926223028272) (lf 8265006135112823734324) (lf 175926223028272) (lf 175926223028272)) (node (lf 1827023) (lf 936836692953399310) (lf 1827023) (lf 1827023)) (lf 140204511707358)) (node (node (lf 123158188531856) (lf 7822194185559232315408) (lf 123158188531856) (lf 123158188531856)) (node (lf 15772262603) (lf 8855392028460266979400) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 1071946882005975076) (lf 15503777959) (lf 15503777959)) (lf 3309873))) (node (node (node (lf 10000375941) (lf 3277175) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 9298023791147809767454) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573265) (lf 14966734898) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203907735787) (lf 11140464678) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 918828891648401546) (lf 927848736896958504) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1387172460663054372) (lf 9298239969427482083368) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 1777877) (lf 738678309214519308) (lf 1777877) (lf 1777877)) (node (lf 139104664461493) (lf 1044942878306795588) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237015) (lf 1008919579315667022) (lf 1237015) (lf 1237015)) (node (lf 117111747322053) (lf 8855364995867386429492) (lf 117111747322053) (lf 117111747322053)) (node (lf 876645) (lf 93469226991658) (lf 876645) (lf 876645)) (lf 3326217)) (node (node (lf 99517413499013) (lf 7600923328666862616592) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912724082829) (lf 8855446073854818779212) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789388489) (lf 114359947362352) (lf 132506789388489) (lf 132506789388489)) (lf 3260741))) (node (node (node (lf 1140924423) (lf 3539327) (lf 1140924423) (lf 1140924423)) (node (lf 130303739076749) (lf 8265096195010743402526) (lf 130303739076749) (lf 130303739076749)) (node (lf 8855446076609906933904) (lf 738671711876317192) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856946257) (lf 103365501976618) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 113810124955787) (lf 1008913530458210348) (lf 113810124955787) (lf 113810124955787)) (node (lf 11946737814) (lf 8265006130714777223212) (lf 11946737814) (lf 11946737814)) (node (lf 1827019) (lf 90169349013516) (lf 1827019) (lf 1827019)) (node (lf 16980599027) (lf 129756331606096) (lf 16980599027) (lf 16980599027))) (node (node (lf 221203) (lf 1144037463741677664) (lf 221203) (lf 221203)) (node (lf 13490512007) (lf 8265042170506912530496) (lf 13490512007) (lf 13490512007)) (node (lf 1990851) (lf 1062942980480794666) (lf 1990851) (lf 1990851)) (lf 3490073)) (node (node (lf 15503532199) (lf 9298086833846011674640) (lf 15503532199) (lf 15503532199)) (node (lf 8707854109071898132620) (lf 9298240000213807661152) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726091) (lf 1540256) (lf 15906726091) (lf 15906726091)) (lf 3440975))) (node (node (node (lf 756683911430455428) (lf 1080971122617221136) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 35737416605737) (lf 9297933724652820332584) (lf 35737416605737) (lf 35737416605737)) (node (lf 8117540287063797563540) (lf 846766899026231304) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192074449) (lf 129749620293680) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 44533509398541) (lf 918839882200670272) (lf 44533509398541) (lf 44533509398541)) (node (lf 1126003272882405530) (lf 9298086849239174463532) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 761941) (lf 936852085981970444) (lf 761941) (lf 761941)) (lf 139105067245757)) (node (node (lf 10551960982613777399822) (lf 9297870661063897497616) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 114912455614601) (lf 8855392024062220468288) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241477) (lf 1212478) (lf 15638241477) (lf 15638241477)) (lf 3227941)) (node (node (lf 26940786647049) (lf 7527028273677414498334) (lf 26940786647049) (lf 26940786647049)) (node (lf 8781650092566125265038) (lf 14161510548) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110016824868412175078228012) (lf 8560036937906308562980) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3318163))))) (node (node (node (node (node (lf 90119) (lf 3490145) (lf 90119) (lf 90119)) (node (lf 31339370061833) (lf 9297915704756752678942) (lf 31339370061833) (lf 31339370061833)) (node (lf 62127843434573) (lf 1728660) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127639725) (lf 846770199440212004) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 900812294115631236) (lf 878296495940796446) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 62125695672337) (lf 8264952085320225423400) (lf 62125695672337) (lf 62125695672337)) (node (lf 974937) (lf 91268592222216) (lf 974937) (lf 974937)) (node (lf 132507124957392) (lf 129754989428784) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10035389090457605734408) (lf 954870336271843392) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12685058221) (lf 9371900847131911159852) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 107761535320076) (lf 15101305037) (lf 15101305037)) (lf 1139548161054703804)) (node (node (lf 999887088878010510) (lf 7527028265980833103888) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 128107668971721) (lf 9371954901322555981888) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547845) (lf 15570468968) (lf 16443547845) (lf 16443547845)) (lf 3227943))) (node (node (node (lf 7158066364012550996100) (lf 3162479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736873683535806474) (lf 7822230222052832739358) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 62127843385361) (lf 122608164356138) (lf 62127843385361) (lf 62127843385361)) (node (lf 9298226494919463764140) (lf 1044938478649671716) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 81000834017446539126980612) (lf 1134993975838007326) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16308936883) (lf 7822338313941447966760) (lf 16308936883) (lf 16308936883)) (node (lf 1630359) (lf 130851011411976) (lf 1630359) (lf 1630359)) (node (lf 16443662517) (lf 129754989428792) (lf 16443662517) (lf 16443662517))) (node (node (lf 936836693155217544) (lf 927853686511222860) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12953551008) (lf 7822320306140008218676) (lf 12953551008) (lf 12953551008)) (node (lf 12986944728738600517712) (lf 9529851918) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3187075)) (node (node (lf 1368227) (lf 7084360451406527102992) (lf 1368227) (lf 1368227)) (node (lf 59928551710789) (lf 9371954905720602493000) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282160193960349040680) (lf 93469226172458) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3391869) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 9298059819944828796958) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353741) (lf 129756533588076) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735759) (lf 107763280150566) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9961376916589078724614) (lf 864785697394393132) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 134702859460773) (lf 7527082324569524437036) (lf 134702859460773) (lf 134702859460773)) (node (lf 1007709) (lf 936836692819181580) (lf 1007709) (lf 1007709)) (node (lf 1684415537856004198) (lf 1062977068025610344) (lf 1684415537856004198) (lf 1684415537856004198))) (node (node (lf 10671546503) (lf 1008922877850550356) (lf 10671546503) (lf 10671546503)) (node (lf 117111747289221) (lf 9298113875234985246772) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925349) (lf 107762878152772) (lf 1925349) (lf 1925349)) (lf 3162383)) (node (node (lf 8412490009117514285188) (lf 9371810759746200797200) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912724033677) (lf 8855392031758801862734) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175145161) (lf 103366039699506) (lf 16175145161) (lf 16175145161)) (lf 3424585))) (node (node (node (lf 2751602697) (lf 864780748316999696) (lf 2751602697) (lf 2751602697)) (node (lf 1062952877763674252) (lf 9298167906335885885470) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1990867) (lf 738678308946083848) (lf 1990867) (lf 1990867)) (node (lf 62129722695761) (lf 1062952877561839658) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892837519) (lf 864790095440904244) (lf 13892837519) (lf 13892837519)) (node (lf 12685041835) (lf 7822320301741961707564) (lf 12685041835) (lf 12685041835)) (node (lf 2056395) (lf 93467883945996) (lf 2056395) (lf 2056395)) (node (lf 2089211) (lf 130857722298476) (lf 2089211) (lf 2089211))) (node (node (lf 1269907) (lf 1144046259834699888) (lf 1269907) (lf 1269907)) (node (lf 57729796874309) (lf 7822338327135587500096) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315726437) (lf 134150351650864) (lf 7315726437) (lf 7315726437)) (lf 3473693)) (node (node (lf 26940786663461) (lf 9371900831738748370960) (lf 26940786663461) (lf 26940786663461)) (node (lf 61028197556239) (lf 1004392885984198664) (lf 61028197556239) (lf 61028197556239)) (node (lf 15772246187) (lf 1044949473497514064) (lf 15772246187) (lf 15772246187)) (lf 3375445)))) (node (node (node (node (lf 1204357) (lf 3195235) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 7379472335485979164702) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523123217) (lf 116012436684880) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507057823917) (lf 801730896981262372) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9597722763) (lf 864777994370547742) (lf 9597722763) (lf 9597722763)) (node (lf 62126769446929) (lf 7379562412976084877352) (lf 62126769446929) (lf 62126769446929)) (node (lf 974919) (lf 103363220275208) (lf 974919) (lf 974919)) (node (lf 16846332147) (lf 13153894448) (lf 16846332147) (lf 16846332147))) (node (node (lf 88520417992841) (lf 1080971125838446656) (lf 88520417992841) (lf 88520417992841)) (node (lf 139100905971885) (lf 9298239971626505338924) (lf 139100905971885) (lf 139100905971885)) (node (lf 16980353229) (lf 129751768203276) (lf 16980353229) (lf 16980353229)) (lf 1139544861982818492)) (node (node (lf 123708011454623) (lf 9297915697060171284496) (lf 123708011454623) (lf 123708011454623)) (node (lf 8560226109437932765320) (lf 7600977402648716738632) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274535) (lf 16375775348) (lf 7047274535) (lf 7047274535)) (lf 3195179))) (node (node (node (lf 2483134469) (lf 3408241) (lf 2483134469) (lf 2483134469)) (node (lf 11611234443) (lf 9371756724247253647390) (lf 11611234443) (lf 11611234443)) (node (lf 123709085573325) (lf 122607492284464) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856929871) (lf 114360215797796) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 95117487743109) (lf 1144021518340046878) (lf 95117487743109) (lf 95117487743109)) (node (lf 1482805) (lf 9298086847040151207976) (lf 1482805) (lf 1482805)) (node (lf 5973385289) (lf 78074720927756) (lf 5973385289) (lf 5973385289)) (node (lf 16980549861) (lf 13959299128) (lf 16980549861) (lf 16980549861))) (node (node (lf 117110136283283) (lf 954875284275494988) (lf 117110136283283) (lf 117110136283283)) (node (lf 1630403) (lf 7600977391653600460852) (lf 1630403) (lf 1630403)) (node (lf 123709622460577) (lf 1062952875682791438) (lf 123709622460577) (lf 123709622460577)) (lf 3350935)) (node (node (lf 55528894341157) (lf 7822230214356251344912) (lf 55528894341157) (lf 55528894341157)) (node (lf 59928820162573) (lf 7822347340931912024140) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282160193960214593576) (lf 1062942981286101034) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3473729))) (node (node (node (lf 9597689991) (lf 3506557) (lf 9597689991) (lf 9597689991)) (node (lf 95119232770189) (lf 8855355976573503766558) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085524113) (lf 1827004) (lf 123709085524113) (lf 123709085524113)) (node (lf 16040943823) (lf 801734195516145706) (lf 16040943823) (lf 16040943823))) (node (node (lf 113809185431691) (lf 918841537910636588) (lf 113809185431691) (lf 113809185431691)) (node (lf 1098981675319574676) (lf 8855247897879028072492) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1007643) (lf 6272631652368769122316) (lf 1007643) (lf 1007643)) (node (lf 1999064) (lf 16376103028) (lf 1999064) (lf 1999064))) (node (node (lf 153935386165256) (lf 1080987063388209187) (lf 153935386165256) (lf 153935386165256)) (node (lf 8412670170696942895236) (lf 9371954894725486215220) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925351) (lf 1310868) (lf 1925351) (lf 1925351)) (lf 3440913)) (node (node (lf 1324114368224616482) (lf 9298059812248247402512) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 130306960629957) (lf 9372026966613175435342) (lf 130306960629957) (lf 130306960629957)) (node (lf 8855486620552901755048) (lf 114359947362360) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375437))) (node (node (node (lf 79791760605864921497911300) (lf 954852740864573456) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040419471) (lf 9372080983420424912926) (lf 16040419471) (lf 16040419471)) (node (lf 12544308438262711230546) (lf 103364831543304) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 13577312605488510992464) (lf 127554758180906) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 26939175854093) (lf 1008913530995081268) (lf 26939175854093) (lf 26939175854093)) (node (lf 16845873323) (lf 9371846803936382615596) (lf 16845873323) (lf 16845873323)) (node (lf 1810525) (lf 9395634188) (lf 1810525) (lf 1810525)) (lf 14020088513050675347548)) (node (node (lf 19059671066) (lf 6346391609265000529936) (lf 19059671066) (lf 19059671066)) (node (lf 99135754527527676485877828) (lf 9371864829330008408128) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693637) (lf 12617678904) (lf 7315693637) (lf 7315693637)) (lf 3408159)) (node (node (lf 31339370061863) (lf 9298239956233342550032) (lf 31339370061863) (lf 31339370061863)) (node (lf 100949364644900102929432590) (lf 1004392886252634124) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722712141) (lf 1062977066146562152) (lf 62129722712141) (lf 62129722712141)) (lf 3490133)))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 1204359) (lf 1204359)) (node (lf 92919873962120) (lf 8264916051025648255006) (lf 92919873962120) (lf 92919873962120)) (node (lf 53331750395977) (lf 1004396186398179364) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127590605) (lf 11006246948) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13624500363) (lf 927848736225869854) (lf 13624500363) (lf 13624500363)) (node (lf 11216124835161333661712) (lf 8265006128515753967656) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1777875) (lf 936852085713534984) (lf 1777875) (lf 1777875)) (node (lf 68727329415221) (lf 1071986461069115440) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 114908697043081) (lf 1144021520621748288) (lf 114908697043081) (lf 114908697043081)) (node (lf 1581121) (lf 7527136372163099492404) (lf 1581121) (lf 1581121)) (node (lf 1040479) (lf 765699907113009166) (lf 1040479) (lf 1040479)) (lf 14093884496544902398014)) (node (node (lf 123158188531870) (lf 7379472327789397770256) (lf 123158188531870) (lf 123158188531870)) (node (lf 1663051) (lf 9371864833728054919240) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 936838893184614436) (lf 15638257831) (lf 15638257831)) (lf 3178801))) (node (node (node (lf 10000343173) (lf 3195253) (lf 10000343173) (lf 10000343173)) (node (lf 1925291) (lf 7822284265248361283614) (lf 1925291) (lf 1925291)) (node (lf 132505178595529) (lf 1728560) (lf 132505178595529) (lf 132505178595529)) (node (lf 69826438324303) (lf 134151425392676) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 774698310208405636) (lf 878307491728326696) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64325255864357) (lf 8855446054063609479208) (lf 64325255864357) (lf 64325255864357)) (node (lf 729161) (lf 81373256155148) (lf 729161) (lf 729161)) (node (lf 16443547829) (lf 129754989428798) (lf 16443547829) (lf 16443547829))) (node (node (lf 116560313360530) (lf 1135019269370642508) (lf 116560313360530) (lf 116560313360530)) (node (lf 97926681079912863791333380) (lf 9298077846437966217268) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714698912) (lf 114358739402766) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3211529)) (node (node (lf 95119098552453) (lf 9371756716550672252944) (lf 95119098552453) (lf 95119098552453)) (node (lf 100344827939109294114947084) (lf 8855392030659290234956) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257865) (lf 10737877040) (lf 15638257865) (lf 15638257865)) (lf 3178821))) (node (node (node (lf 11208351879) (lf 3408255) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125901) (lf 8855364983772758523934) (lf 130303739125901) (lf 130303739125901)) (node (lf 8265082710607389065360) (lf 720654014831771656) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 9372026984762366017742) (lf 11408900138) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 113810124972175) (lf 1008900880973791267) (lf 113810124972175) (lf 113810124972175)) (node (lf 1458326) (lf 7527136367765052981292) (lf 1458326) (lf 1458326)) (node (lf 1810635) (lf 846766899294666764) (lf 1810635) (lf 1810635)) (node (lf 8523849851) (lf 130855037943876) (lf 8523849851) (lf 8523849851))) (node (node (lf 153937533927432) (lf 1135030262339436640) (lf 153937533927432) (lf 153937533927432)) (node (lf 6912860231) (lf 7527172407557188288576) (lf 6912860231) (lf 6912860231)) (node (lf 1990891) (lf 1062939681945911332) (lf 1990891) (lf 1990891)) (lf 3408153)) (node (node (lf 11342766215) (lf 9298077826646756917264) (lf 11342766215) (lf 11342766215)) (node (lf 8707854109071898132676) (lf 9298239993616737894484) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960491) (lf 127555966599272) (lf 7449960491) (lf 7449960491)) (lf 3490125))) (node (node (node (lf 92918464454789) (lf 1008885487811190800) (lf 92918464454789) (lf 92918464454789)) (node (lf 130853293572238) (lf 7527046293573482151976) (lf 130853293572238) (lf 130853293572238)) (node (lf 134705007206549) (lf 10738532360) (lf 134705007206549) (lf 134705007206549)) (node (lf 13577312604388730732592) (lf 1062947375842476080) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 44533509398543) (lf 900827140743299136) (lf 44533509398543) (lf 44533509398543)) (node (lf 137451571396778) (lf 9298077842039919706156) (lf 137451571396778) (lf 137451571396778)) (node (lf 794717) (lf 1062926485121597452) (lf 794717) (lf 794717)) (lf 14020088513050675347548)) (node (node (lf 1302559) (lf 7822131135164449013776) (lf 1302559) (lf 1302559)) (node (lf 99135754527527676485861384) (lf 9298086860234290741312) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6778560549) (lf 114361826967632) (lf 6778560549) (lf 6778560549)) (lf 3522847)) (node (node (lf 57728185999399) (lf 6641584558137745408030) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092566125297862) (lf 1062972117002059788) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722466349) (lf 15973220462) (lf 62129722466349) (lf 62129722466349)) (lf 3391835)))) (node (node (node (node (lf 1335435) (lf 3178861) (lf 1335435) (lf 1335435)) (node (lf 127554691563656) (lf 7084360459103108497438) (lf 127554691563656) (lf 127554691563656)) (node (lf 53331750395921) (lf 122608164306980) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298240007368016167116) (lf 1062939679261130788) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3020038157) (lf 1080953531370700830) (lf 3020038157) (lf 3020038157)) (node (lf 1482931) (lf 7527172394363048755240) (lf 1482931) (lf 1482931)) (node (lf 1728711) (lf 9127313416) (lf 1728711) (lf 1728711)) (node (lf 13724936101522781798452) (lf 11945836594) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7674566190327676371080) (lf 1008916280780783688) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 175926222979120) (lf 8855301945472603127860) (lf 175926222979120) (lf 175926222979120)) (node (lf 2089183) (lf 10738581518) (lf 2089183) (lf 2089183)) (lf 17114808542)) (node (node (lf 303139) (lf 8264916043329066860560) (lf 303139) (lf 303139)) (node (lf 13758980235) (lf 9298113886230101524552) (lf 13758980235) (lf 13758980235)) (node (lf 1071984270166769830) (lf 11007164452) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3424565))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416811) (lf 9371810767442782191646) (lf 59926672416811) (lf 59926672416811)) (node (lf 132505178595473) (lf 14161510456) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194347) (lf 1044926379994841126) (lf 16175194347) (lf 16175194347))) (node (node (lf 918828891447050372) (lf 1008913530189774888) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915996995733) (lf 9372026945722454507560) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101272265) (lf 765699906978791436) (lf 15101272265) (lf 15101272265)) (node (lf 139104664330421) (lf 13154877508) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 253975) (lf 1135020368882270286) (lf 253975) (lf 253975)) (node (lf 125907840344261) (lf 9298086853637220974644) (lf 125907840344261) (lf 125907840344261)) (node (lf 876647) (lf 10738630704) (lf 876647) (lf 876647)) (lf 3178765)) (node (node (lf 125906229502117) (lf 7822284257551779889168) (lf 125906229502117) (lf 125906229502117)) (node (lf 130305886871749) (lf 9298167931624653324364) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789388457) (lf 127554087092272) (lf 132506789388457) (lf 132506789388457)) (lf 3293509))) (node (node (node (lf 2751537159) (lf 878288798419763216) (lf 2751537159) (lf 2751537159)) (node (lf 130304812884109) (lf 8855392005370522796062) (lf 130304812884109) (lf 130304812884109)) (node (lf 8855446076609772716176) (lf 882786899952435208) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129856946225) (lf 1062942977796014122) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13892706443) (lf 1080971124496269356) (lf 13892706443) (lf 13892706443)) (node (lf 35737953542185) (lf 8855301941074556616748) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056415) (lf 765688905688498188) (lf 2056415) (lf 2056415)) (node (lf 16980599019) (lf 130855843250256) (lf 16980599019) (lf 16980599019))) (node (node (lf 221195) (lf 1135039060579942512) (lf 221195) (lf 221195)) (node (lf 15503843527) (lf 8855337980866691924032) (lf 15503843527) (lf 15503843527)) (node (lf 1990819) (lf 11409719338) (lf 1990819) (lf 1990819)) (lf 3522841)) (node (node (lf 1368199) (lf 9371873810140984098832) (lf 1368199) (lf 1368199)) (node (lf 8707854107422429315212) (lf 9372026976508780085344) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726059) (lf 129753110380606) (lf 15906726059) (lf 15906726059)) (lf 3457359))) (node (node (node (lf 900799099506311300) (lf 1135014318145765392) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055115281) (lf 9371720700947792756776) (lf 26941055115281) (lf 26941055115281)) (node (lf 9003002018649834406036) (lf 8560027915313891016712) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856721) (lf 458800) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 44533509398537) (lf 918841539252813888) (lf 44533509398537) (lf 44533509398537)) (node (lf 137450900242586) (lf 9371873825534146887724) (lf 137450900242586) (lf 137450900242586)) (node (lf 8389369933) (lf 1044938477039058956) (lf 8389369933) (lf 8389369933)) (lf 139104664527069)) (node (node (lf 10551960982613777367054) (lf 9371657637358869921808) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128106595147913) (lf 9298113881832055013440) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241445) (lf 1098986071150985284) (lf 15638241445) (lf 15638241445)) (lf 3309861)) (node (node (lf 57727649128485) (lf 7600815249972386922526) (lf 57727649128485) (lf 57727649128485)) (node (lf 8781650092016033906830) (lf 116012436586576) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091627) (lf 91270471270436) (lf 139104396091627) (lf 139104396091627)) (lf 3375457))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728186064937) (lf 9371702681051725103134) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535523155985) (lf 14161281080) (lf 44535523155985) (lf 44535523155985)) (node (lf 130307900154029) (lf 8707628904894762926116) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1006739467) (lf 878300893987373086) (lf 1006739467) (lf 1006739467)) (node (lf 35737416572945) (lf 8855247895680004816936) (lf 35737416572945) (lf 35737416572945)) (node (lf 729111) (lf 846770197561163784) (lf 729111) (lf 729111)) (node (lf 132506990739664) (lf 130854501072944) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 79724190736521) (lf 1008911880586788928) (lf 79724190736521) (lf 79724190736521)) (node (lf 16980091061) (lf 8855446056262632734764) (lf 16980091061) (lf 16980091061)) (node (lf 16980386013) (lf 8707800028486463782924) (lf 16980386013) (lf 16980386013)) (lf 1139548161054572732)) (node (node (lf 999886538786652302) (lf 7822176171160722800656) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 128107132035209) (lf 9298239982621621616704) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547813) (lf 1099008061383540844) (lf 16443547813) (lf 16443547813)) (lf 3309863))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 10994736873683535806474) (lf 8264952079822667284510) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 62128917192721) (lf 1062972119015325738) (lf 62128917192721) (lf 62128917192721)) (node (lf 9298240007367613317292) (lf 1062952877159186468) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 95117487743115) (lf 1135014319085289502) (lf 95117487743115) (lf 95117487743115)) (node (lf 1466515) (lf 8265060171711282511912) (lf 1466515) (lf 1466515)) (node (lf 999917878626533526) (lf 720654015100207116) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 139104664576213) (lf 1540152) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10134659219) (lf 954875276826345507) (lf 10134659219) (lf 10134659219)) (node (lf 1581216) (lf 8855337974269622157364) (lf 1581216) (lf 1581216)) (node (lf 1585320401457348696) (lf 882808890587643918) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227907)) (node (node (lf 1400995) (lf 7379508356586416799760) (lf 1400995) (lf 1400995)) (node (lf 59928551710733) (lf 9298239987019668127816) (lf 59928551710733) (lf 59928551710733)) (node (lf 108807456308923179341512744) (lf 103365502828586) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375425))) (node (node (node (lf 1006706695) (lf 3416479) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416805) (lf 9371846796239801221150) (lf 59926672416805) (lf 59926672416805)) (node (lf 123709085556881) (lf 129757338894444) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114734831) (lf 114360350015526) (lf 17114734831) (lf 17114734831))) (node (node (lf 9961593089371192508422) (lf 864785690951942188) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 134702859460757) (lf 7600869300864496861228) (lf 134702859460757) (lf 134702859460757)) (node (lf 761883) (lf 1044923083876270092) (lf 761883) (lf 761883)) (node (lf 16443580633) (lf 15570796648) (lf 16443580633) (lf 16443580633))) (node (node (lf 1302679) (lf 1080980471888609364) (lf 1302679) (lf 1302679)) (node (lf 8412670172896167502018) (lf 9371900851529957670964) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990885) (lf 114359947919440) (lf 1990885) (lf 1990885)) (lf 3293455)) (node (node (lf 8412526037914533249156) (lf 7527172381168909221904) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130306960662733) (lf 9371900865823608832078) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175145129) (lf 936846589766008882) (lf 16175145129) (lf 16175145129)) (lf 3457353))) (node (node (node (lf 4899086345) (lf 878307490117713936) (lf 4899086345) (lf 4899086345)) (node (lf 1062952877763625100) (lf 9371954882630858309662) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728659) (lf 765699906710355976) (lf 1728659) (lf 1728659)) (node (lf 62129722695729) (lf 12617859114) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7600770206283894702214) (lf 878307492533633076) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12685041819) (lf 8265042159511796252716) (lf 12685041819) (lf 12685041819)) (node (lf 1663131) (lf 76969572433932) (lf 1663131) (lf 1663131)) (node (lf 2056435) (lf 134156257230956) (lf 2056435) (lf 2056435))) (node (node (lf 1269899) (lf 1144052854756982908) (lf 1269899) (lf 1269899)) (node (lf 44535120437257) (lf 8265060184905422045248) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258181) (lf 1212464) (lf 7047258181) (lf 7047258181)) (lf 3490077)) (node (node (lf 31338833174565) (lf 8855446040869469945872) (lf 31338833174565) (lf 31338833174565)) (node (lf 100949364644900102929465414) (lf 122604673695752) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224444023324234301610) (lf 1062963872007028816) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3260771) (lf 1335429) (lf 1335429)) (node (lf 128104447402149) (lf 7527046288075924013086) (lf 128104447402149) (lf 128104447402149)) (node (lf 62128917192783) (lf 122609506451536) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091597) (lf 90163711967268) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10403029131) (lf 878307491057238046) (lf 10403029131) (lf 10403029131)) (node (lf 11215908654132547092496) (lf 7527136365566029725736) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 581655) (lf 1044909887320424456) (lf 581655) (lf 581655)) (node (lf 16443662515) (lf 1071971067906097200) (lf 16443662515) (lf 16443662515))) (node (node (lf 114908697059465) (lf 1135012670153392192) (lf 114908697059465) (lf 114908697059465)) (node (lf 1135012671898681516) (lf 9372026947921477763116) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1135030266232471756) (lf 130851279847436) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 2089087)) (node (node (lf 123708011454609) (lf 9371702673355143708688) (lf 123708011454609) (lf 123708011454609)) (node (lf 8560262138234951729288) (lf 7822338331533634011208) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449927719) (lf 765702107344224292) (lf 7449927719) (lf 7449927719)) (lf 3244331))) (node (node (node (lf 4630618117) (lf 3457393) (lf 4630618117) (lf 4630618117)) (node (lf 15772000427) (lf 7379562407478526738462) (lf 15772000427) (lf 15772000427)) (node (lf 132505178595533) (lf 14965735472) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826572574823) (lf 127554355527716) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 112709673787525) (lf 774711505823563816) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339638579237) (lf 8265096200508301541416) (lf 31339638579237) (lf 31339638579237)) (node (lf 729173) (lf 87970863480844) (lf 729173) (lf 729173)) (node (lf 16980549845) (lf 15570108472) (lf 16980549845) (lf 16980549845))) (node (node (lf 117110136283269) (lf 1008918477656555596) (lf 117110136283269) (lf 117110136283269)) (node (lf 1663171) (lf 7822338320538517733428) (lf 1663171) (lf 1663171)) (node (lf 1013431976714764496) (lf 12617629710) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3514795)) (node (node (lf 88255274378863047984037892) (lf 8264952072126085890064) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59928551661581) (lf 8265069198701746569292) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145191) (lf 1098971778305130538) (lf 16175145191) (lf 16175145191)) (lf 3506497))) (node (node (node (lf 10134560903) (lf 3539325) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125925) (lf 9298077834343338311710) (lf 130303739125925) (lf 130303739125925)) (node (lf 132505178546321) (lf 720652915320127496) (lf 132505178546321) (lf 132505178546321)) (node (lf 17114718439) (lf 93462246850602) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731956871) (lf 927848737165393964) (lf 9731956871) (lf 9731956871)) (node (lf 1098981675319459988) (lf 9297969755648862617644) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 104576584825608356753915930) (lf 738667307924226060) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16376463576) (lf 114362363281476) (lf 16376463576) (lf 16376463576))) (node (node (lf 153937533648904) (lf 1080987066810892384) (lf 153937533648904) (lf 153937533648904)) (node (lf 8412670172895966150788) (lf 9298239976024551850036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990887) (lf 765702106538917924) (lf 1990887) (lf 1990887)) (lf 3457297)) (node (node (lf 10847144904496058220550) (lf 9371846788543219826704) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 121509793800333) (lf 8855446078252865290324) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976939) (lf 129753110380600) (lf 7449976939) (lf 7449976939)) (lf 3391821))) (node (node (node (lf 92918464454791) (lf 954870333050617872) (lf 92918464454791) (lf 92918464454791)) (node (lf 16040386703) (lf 6641602578033813061672) (lf 16040386703) (lf 16040386703)) (node (lf 134704738771093) (lf 936836692550746120) (lf 134704738771093) (lf 134704738771093)) (node (lf 13577312605488510992432) (lf 9003074050948594499626) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 44531361898509) (lf 1135014320561684532) (lf 44531361898509) (lf 44531361898509)) (node (lf 12013887643) (lf 7822338316140471222316) (lf 12013887643) (lf 12013887643)) (node (lf 6510321749) (lf 8707664920497642422284) (lf 6510321749) (lf 6510321749)) (lf 1711436586065756268)) (node (node (lf 156136825372684) (lf 6641539514444890226704) (lf 156136825372684) (lf 156136825372684)) (node (lf 99135164195684672269221896) (lf 7822347334334842257472) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315693605) (lf 114359142055992) (lf 7315693605) (lf 7315693605)) (lf 3440927)) (node (node (lf 26940786663433) (lf 9372026932528314974224) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912858300559) (lf 1004396184787566604) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722662989) (lf 15570567272) (lf 62129722662989) (lf 62129722662989)) (lf 3539285)))) (node (node (node (node (lf 1335431) (lf 3228009) (lf 1335431) (lf 1335431)) (node (lf 127554691580068) (lf 8855211861385427648542) (lf 127554691580068) (lf 127554691580068)) (node (lf 62127843418185) (lf 122606552743972) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127590573) (lf 8707664933691781955620) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7453250302387237781643) (lf 954870333990141982) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11216124835161333628944) (lf 8855301938875533361192) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1827033) (lf 1044938476770623496) (lf 1827033) (lf 1827033)) (node (lf 64329148440629) (lf 1099008059235991600) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 114909770817677) (lf 918844288233209928) (lf 114909770817677) (lf 114909770817677)) (node (lf 35738356228145) (lf 7600923348458071916596) (lf 35738356228145) (lf 35738356228145)) (node (lf 778271) (lf 87970460073998) (lf 778271) (lf 778271)) (lf 14093884496544365527102)) (node (node (lf 1008911880453079184) (lf 7527046280379342618640) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5302231115) (lf 8265069196502723313736) (lf 5302231115) (lf 5302231115)) (node (lf 16040911047) (lf 1044925284241702948) (lf 16040911047) (lf 16040911047)) (lf 3211569))) (node (node (node (lf 11074084997) (lf 3277173) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 8265006123018195828766) (lf 1417261) (lf 1417261)) (node (lf 114912858284177) (lf 1826864) (lf 114912858284177) (lf 114912858284177)) (node (lf 69826438291535) (lf 93469628776486) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 918813498284261508) (lf 900827139132686376) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1387172460663054386) (lf 9298167911833444024360) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 15101272277) (lf 1062930885316018188) (lf 15101272277) (lf 15101272277)) (node (lf 16443416757) (lf 1540158) (lf 16443416757) (lf 16443416757))) (node (node (lf 954862087049461892) (lf 1144026468625399884) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 97926681115941660810297348) (lf 9371864822732938641460) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1013431976446263456) (lf 129751902421006) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3227913)) (node (node (lf 125905692598437) (lf 7379562399781945344016) (lf 125905692598437) (lf 125905692598437)) (node (lf 100344827939107644646129676) (lf 9298113888429124780108) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638257833) (lf 12617777200) (lf 15638257833) (lf 15638257833)) (lf 3195205))) (node (node (node (lf 13355835527) (lf 3473791) (lf 13355835527) (lf 13355835527)) (node (lf 103915460010125) (lf 9298086841542593069086) (lf 103915460010125) (lf 103915460010125)) (node (lf 8855378520966094717072) (lf 846754804398145544) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1974385) (lf 8707664936990316838954) (lf 1974385) (lf 1974385))) (node (node (lf 13892722831) (lf 1008900885470511148) (lf 13892722831) (lf 13892722831)) (node (lf 11946737814) (lf 7600923344060025405484) (lf 11946737814) (lf 11946737814)) (node (lf 2056413) (lf 8707601870102859120652) (lf 2056413) (lf 2056413)) (node (lf 8523833459) (lf 127557308317776) (lf 8523833459) (lf 8523833459))) (node (node (lf 1269787) (lf 1135030264486920288) (lf 1269787) (lf 1269787)) (node (lf 13893181639) (lf 7600959383852160712768) (lf 13893181639) (lf 13893181639)) (node (lf 1925315) (lf 11007066148) (lf 1925315) (lf 1925315)) (lf 3424537)) (node (node (lf 15503532199) (lf 9371864802941729341456) (lf 15503532199) (lf 15503532199)) (node (lf 8117504253868195217548) (lf 9372026969911710318676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960235) (lf 129754989854828) (lf 16040960235) (lf 16040960235)) (lf 3359055))) (node (node (node (lf 110510650499205) (lf 1008913528579162128) (lf 110510650499205) (lf 110510650499205)) (node (lf 15973302414) (lf 7822194198753371848744) (lf 15973302414) (lf 15973302414)) (node (lf 134704470204565) (lf 6125057697579801018376) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107241) (lf 11945787440) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 26939175837705) (lf 918839882200645667) (lf 26939175837705) (lf 26939175837705)) (node (lf 137451571396762) (lf 9371864818334892130348) (lf 137451571396762) (lf 137451571396762)) (node (lf 6241820749) (lf 9395699724) (lf 6241820749) (lf 6241820749)) (lf 1711436585663037532)) (node (node (lf 10551960965571011592206) (lf 8264852992934283558928) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128106595147973) (lf 9371873836529263165504) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 134153036267636) (lf 15906709733) (lf 15906709733)) (lf 3178789)) (node (node (lf 57727112241161) (lf 7084306415907579953182) (lf 57727112241161) (lf 57727112241161)) (node (lf 8191291231262545068174) (lf 14966423564) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68726792233005) (lf 16375873652) (lf 68726792233005) (lf 68726792233005)) (lf 3440987)))) (node (node (node (node (lf 1597579) (lf 3195245) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 7379508364282998194206) (lf 1400875) (lf 1400875)) (node (lf 62127843418129) (lf 1062972118612672548) (lf 62127843418129) (lf 62127843418129)) (node (lf 9298240007368016167084) (lf 11006312484) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5167521805) (lf 1080971123556745246) (lf 5167521805) (lf 5167521805)) (node (lf 12148170899) (lf 7822320299542938452008) (lf 12148170899) (lf 12148170899)) (node (lf 1728663) (lf 7674728314962298044424) (lf 1728663) (lf 1728663)) (node (lf 112434676543674628493180980) (lf 12617924658) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 936828446616682632) (lf 1135017070347386952) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953551008) (lf 9298023803242437673012) (lf 12953551008) (lf 12953551008)) (node (lf 1826975) (lf 846770197963816974) (lf 1826975) (lf 1826975)) (lf 140204511707358)) (node (node (lf 319523) (lf 8855211853688846254096) (lf 319523) (lf 319523)) (node (lf 13893197963) (lf 9371900862525073948744) (lf 13893197963) (lf 13893197963)) (node (lf 1908841) (lf 765703206855852070) (lf 1908841) (lf 1908841)) (lf 3506485))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 7600959365160463040542) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085556937) (lf 129757338239032) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735783) (lf 11140530214) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 918828891648401540) (lf 1135014319756378152) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702859460787) (lf 9372080988917983051816) (lf 134702859460787) (lf 134702859460787)) (node (lf 1843417) (lf 87970325856268) (lf 1843417) (lf 1843417)) (node (lf 9298262528114529304756) (lf 1044949475376562256) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 188423) (lf 1144027568137027662) (lf 188423) (lf 188423)) (node (lf 112713432342661) (lf 9371873829932193398836) (lf 112713432342661) (lf 112713432342661)) (node (lf 942183) (lf 10738630712) (lf 942183) (lf 942183)) (lf 3195149)) (node (node (lf 125905692565637) (lf 8265006115321614434320) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713566560397) (lf 9372026965513663807564) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638241481) (lf 129753110380592) (lf 15638241481) (lf 15638241481)) (lf 3342661))) (node (node (node (lf 4899020807) (lf 878294295977984016) (lf 4899020807) (lf 4899020807)) (node (lf 846771849111306380) (lf 9298113863140357341214) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 696403) (lf 936830095480979464) (lf 696403) (lf 696403)) (node (lf 62129856913489) (lf 11408965674) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671480967) (lf 1135001675037114412) (lf 10671480967) (lf 10671480967)) (node (lf 4362543157) (lf 9298023798844391161900) (lf 4362543157) (lf 4362543157)) (node (lf 1728715) (lf 765688906225369100) (lf 1728715) (lf 1728715)) (node (lf 2072827) (lf 134154378182736) (lf 2072827) (lf 2072827))) (node (node (lf 10671579283) (lf 1144046255204073507) (lf 10671579283) (lf 10671579283)) (node (lf 13893165191) (lf 9298059838636526469184) (lf 13893165191) (lf 13893165191)) (node (lf 1597603) (lf 97866467393584) (lf 1597603) (lf 1597603)) (lf 3375389)) (node (node (lf 1892519) (lf 8265096187314162008080) (lf 1892519) (lf 1892519)) (node (lf 8707854109071898083468) (lf 9372081019704308629600) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846282987) (lf 1310782) (lf 16846282987) (lf 16846282987)) (lf 3490127))) (node (node (node (lf 7379454313395251101828) (lf 1144003925214478352) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 62125695672361) (lf 7084360464600666636328) (lf 62125695672361) (lf 62125695672361)) (node (lf 9002984002601856041108) (lf 90169080578056) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507124990184) (lf 107764756545584) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10035389073414974177288) (lf 927847087293972544) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12953559221) (lf 8265096202707324796972) (lf 12953559221) (lf 12953559221)) (node (lf 761933) (lf 1062952875548573708) (lf 761933) (lf 761933)) (lf 139104664527037)) (node (node (lf 8191075032088930599054) (lf 6346436645261274316816) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 128107132035269) (lf 9371900858127027437632) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443613413) (lf 13154549828) (lf 16443613413) (lf 16443613413)) (lf 3326245)) (node (node (lf 31338833158153) (lf 7822176178857304195102) (lf 31338833158153) (lf 31338833158153)) (node (lf 1712209) (lf 129756533260396) (lf 1712209) (lf 1712209)) (node (lf 132507057873101) (lf 765702099828031524) (lf 132507057873101) (lf 132507057873101)) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p30231 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f620b0c8070ece05b2064c161019205fa7dfc4af08be3efa7f4cfbd08d929ee26085c50da122be53d89f3115e29dc3498faa9fc7214c4284fb581d605aa53dc8af14ee117c3498fb914f629c40c68a7909de3ed27e1c50d0c1e1c2253dcfb90a3e22bc53b845f0d263f8c53c84af09f611b43f68807109a3e5453d86b10a0e3f0a7f1c8af14ee1a4c7e04fe1828e3f4e14e82d49f73147c7dc4fbb8ffa3bc2457c6af14f61b5428a8693115e055c0b189f30a0222c45388fd31f7629e2457c6af14f622bc53c86d50a2a1a4c7dd4fdd846a15827ddc4f31fc122be3578a7b0d6e29bc3598fbb0d263f4c4578a709f73051c77948af8a023e54424883d0f3a21344038767115d22c61888fb8915f22bc45882df02da0adc0ac829b13e60bdc0a38f1703be0b6a7e9c5010a321b547ec818d13e605647e94fbb8d263eec53b86b70d5e3f747f18a7914f60c3c280818d1f6627cc53e8fe782b23f9636a8fd382da3f4c3b34fe39f7629dc3578a7b0d2614442798fb314fa1b547f0c6f1108a211c3ff8fda9fbf17143424fdd98263eec53b86af14f61a4c2808fb314fa1b547ec8a790de2211442387ff0a2a3f6e25985269fb312ec28185329faf1c5442888530f4e0c627e4c5191f313f1642388449f77117c34984fb1f6629f47dd8fc51f9229e47d589f3031a3e6453d86d5095e3f5623687ed1fa7201c42686f09fa3027c0338c4e9f5713ec22f81591f553f3e1ba8fcd8fce3f2e42387c29f9313ec22f8693095611b42558fb314fa13ec3f388470ffe14542934fc589f6117c349851f0a3227cc53c815909563ea23f4c83d0fd13eee7d98a7d14e23eec4f9851f1f6629f45388fbb13e6051c7798fc5061e3f1e15f82d49f8b3ecc53e8fbb13e61a4c35887011f873f0c5374fbb86223eea7e0c4fb1f813f0e27d845f1f8229e425f852f031625fc16f84af08da1f9c3f48847107a1d543b1815502e6019c04f8a73087e29d27e0c45f1f6b12ac7da4fbf88da05447dec7e7108e1d527ddc51509f6117c349815902da1d843b18847107a1db43f48179090e11b27dcc5150daa3e5442288470eda21547dbc17909221c527dacef10ffe211c3f3846c9f671b947d8c51d0e393ebe3f388470ed93e6625f8f989f5b13ec22f86931f5712bc7d4c46d1f4f1fa441e876302d93e9637885271e0f3c1c4224fa38a3a16bc2b086e30c761c6a7d0c4610d66177c2b04f9f8d421ab42b04773900e1dca7cecf0902d93e6e42387609f33141c2994f9786321dac42987a69f2b1b543784f9382da1dac429875e8c4f14643134f918d6e3e3e25d86cc835f00c40d74f8d8a120cec23d459b8b36129a7c5c6e50e393e2601d80bc9f0f08bc2b0475b900e1d6a7c2c09101693e0e115830e9f0315dc3104f7f894a0b527bec28f1047208c3bc40bf8dfe15fc31240bb8176002c05f4f7b8982129a112c08b04493de6281847c9eef13042e586ce9eeb13ac77683bf01791ef63fd87bc9ee70f041e984ea9ee304ac7b7c03b02610d6e1ad80249edb12e42534f6b8af217327b4c6770b993c4e0218f12902f20e440b4f6782ce0594012473f90821cfa7b2c50d0e0d3d8e3c78729039d3d86076828e9ebf074c10d4f5d82ca0bda3c0c781107e3d6e3ca828e9eb3160c30f4f578b1619842d24835906a210440a4f559e720a5a1a7c32b07a20d3a7a9c1a300820b0c0e44f51879a0ef427547318e621d72386c4e507b51c1638284d70e193d3e195834e9e9b16442e6469f86520ce434f87bb106f209c41b4f4b9046207a7a4c1a3007a095c0e04f2b8ba606847954f47852a1cfc411c8410f2d1cb639688229e8b20fc3c04f2b81120ebc79582269e87068c0228589038d17ee2b58329005e0ebc19c869b0bf51e1640e85f88e4b1e0439288130b491ca6394878487e70cb402b83f30b2e0d827a0c5d304453cfe30e85db8bb2176c2754f3d808204c279dc2911e731e0441f87949e6f052416c4f35811208ec110478d90821e3239ec78b0e793cce19580450b120d2a798c32b008a16241a641cd833e07323c5c83f0f153cbe2ee862087bf126c16c43d987be13541ec47b990721ee2796c1a3008a16240e2477b90721dea795c5f91e531e2c41f881c8c4f140c25b85308c47188c2a28626839f068402581ce9e4f214c3b54f258b021c0a1c9c04907251f1e41887c69e47146425e844d0a613c8628c8461096e129a78fc519097e14ca78ec519085a0e641fb4f1b8a363c0278cc5df0ca93c5e37486e70ac1170e2e181871e2b058401243938b1a07421c6c39309320e32789c32b08ee16141a745df8bc2177c2754f118ffe16b642387e68b5716b429c85aa9e1f13ec235816b1e1b1fa441e87629e1713d40b585251e131d84783c8470ffd1f7e1cb83b28e5f1cbc3ef448b8922122c38a4f058a360d5c1cc842b07ed3c0e36f822b06120be2780c35707f53bfe1ab851908660fda77ec519087e141429747238a3a1b94391826d05f13bee0a98ef98ed6214c3a94ef78e2a1f8e3b9880710b110a62f284ea85eb0d9c19a84290f6e21043f142f385ea13a417945c38282057c0c341b7836e170c10b46158c0618542b04ef5851a107c04f81008c2f181430b85609de7058c0c04ef18a2212ac27785269ddf13c4288841d0a4712cc2914eed811e024c2754eeb833a06ba774c03b016d) (ReplayFast.packedGroup 6 0x428c18e50cb8a3214cc29790c988a20642863c069020943160b690b79f361ea23acc4a90a0e14640aa8175115e04f47cc84bf214e06442978ac1089a11441708ad315ba12d42d190b70eb20542861c4fb02d942de28c85330a5e06441ff844d08762b4c56b806b20fb0d4c1b94751932622bc8368efd15ba2b5405d828b0ea11dae27f907c895305540ac88af216e430c171813d218a1dac42987530ebe054425484b5095e2b9c57f86af0a16409457884ff02d943160ac851702f20c4438e8b0a88fb12ec23e50c3915e055485b851705c604f481f50c1862242c285fc13d203142f627d8fa8a177068c16550b98da2164e2c984a6a16f055428b88af11922b6c46284f5027a12cc7ed8801107a1d5c0a882e115820c1c358874d053a05940b382d505960b340a49081216b010409950b3883610842078ad515a63c1456b4f8b85963e2c166472b800e1fec39550b189ea05647fac5171fe942be09e8150a15b113c09150ab95aa02ec04f841d1989427e3ff88470ec205ba7c5c04103891ebe1838dda82ab22bc3d785190a0e055450584bf214e14bc50482dd1f1625b41438e7c8e973e6c3a54f8b87fe114421d844d142e2844506835300d612d42d1814d06e61d663e38758933313fc84f47ed900e1fb23a8c09f19d90fbe3d9875082ab22bc0aa82e30a0e429c28c84bf1f32062c0aa81630dbe41fc0a38f8b07de22bc14385190a5e03640728c3509d6129c19787d71dfa0de41bd83a11d26322c2a285590406070c70a47d7915e020c0328c8a87df030428c852f07fe22bc4d185152156267c1448c35063a13ac25387a7072a0fbc1a8885313321f5c1f450ab87fe41b421c8445132a26644cb806b06a60e5c0a683e90ea642a642987d6a14f1b7c18386b10e0d42262c886548e9b1b7c3a64ff785120a1c4cf4fe9806602d20aac1630dbe22bc0aa82e115821d361838ff682ab14647cc88af0316264c0328507097e14bc1ff86df1fd21c0c364867d15ba0a2c0a6907f0eae030441e874d020505360aa848702993fa634986af15b2117c27d84af1fd20552402c18b13251ebe4579089060e423c5058a151412144427a82dd032a12cc7ed87ff100a20044238807107a1d843d7875702e60c740aa809905120a1c02c806b142e25b4092844f1419429626684c502d9428e0a8903b0f5511f6230847ca04b118481250a1813e101c0804f8d88c23e32417c831105d427e04f8172a13b126c366509b8b5e1b2284cc4a70d9217141b050978a1a1c0a847c147211d42268449095832a376a849c15702d9424635886cc88fb1abc23e508f82c63bce28f8ef3211b411c0c3508b895e0542844c1630dbe0be483f814704d20b62843c805100e1ebc18e4f978a2e3e5a842cfc50f51420e28090188e47058c391907e9def145477b4fd78a2a3f5a840c12f025a009283fc51f028e058c0c3507d813e05aa83dc39909d541e63538560a0ef14647c550758ece201c4264ef79dee05e2839c4d709b20bda7f6c4d909a23fb2838c3330fbd41be01980b88fe30234012449390a61fc4249506d8a32112c25e852e8f631ecc3d8506b90ae1f7641887dca0d3132c0b7506780ce054a832c6bd0a161c1a831c28d0639418605d905b813e332a829c6330cd929e678b8a78a06f0a741664a7d88ca13aa53cc2f705f20aa47ee4a738846019c650497f887a0fea457c8af12fe29e2537c505088a14ba4f9c303206d25fe27a8fb314fa14544bf905b13e525fe45786cb0b3e13d47d98a7d0a2a3f6c400883d0f8a1d5c366905314de06244bf84b3098229cc033842320bf0dcc82ec48f029d414e4578a7920a627cc7d98a7d0a2a13d482dcfdb20b31ffc423876120a9415e033814ea0ab05640b65053915e1b3424d9034a0a317f436e8702a09f15f40e1504d82be0092825c4b10846149223ec50b08f9412627a8fdaa08f034c0cd5045897e3de62308f789feb3fd47ed47758f661dd2821c505088e14c2537c8af14f229bc820c521032a066c815c51f028e058c8154a6f915e29bc53cca79207312fc3664a6f915e29bc6ed830f14ef0a7453ac6cd14e3126c16a4a6f94e2374445782df096629bc36684bb098229dc5398a750dbe40e281fc4f509663f6c0a8903d900240ee41e8756908b211c42286f2a0730c1c38350378dbe1c1a7cbcf9702f140d628f8ef29fe33fc43b550338dc61b842b05031807604c400d80bca05f11943708690a05b03541fb502988c240a2815c0d3030d40a6284847ca04f118423e5025867611e2811c43107320f5a810c5770c3d407e04c811aa03b118423c501b900e20127c0c5d70cee3e0280cc151202f05b480acf9b0ea9404e0ac813d1f2605e2808cef902a129d628884ef08be143453a8415066611ac7888522810b147432387208107020c0048084a01f141c3834fa38b723e8a806c76b10a61e9c18d4f698b2215dc7b4500b9d3e38a41578ea6a013167c36850078d461acc802c64b0c9e1582801c06706dd1c7628e86d90e39400622f846c9fff1a9435a85608e37191c38d48af915e3ecc53e4fa988be3ea27fec6d10af21afa7fdc29d05e53fe66e583171b6d3fde14e82f69feb1ff4429876b1fe704f40bc4fb78a2a3eda7f8c8530ff93fbe28f8fed828e06027dbc5270ffa214c3b588511f6d3fae3498fe4916314044584fd98a32)) (q (ReplayFast.packedGroup 6 0x2b6c457838d220e0cec56b8ad5080631bc88b8de4907f0dc43138adb02aa2b747958deb15ba106c8598ad5020e20fa795c62715b612ec6f5841b081e2b5456b833b06ae0e2a429c15515be140442983ff089e110c2268add15aa2b6c2f8911b1e1f1ffc7cd8fc5214a1bca429c3710976055446288c910a6171434286870bae3c2c312833b204a0e2435183590ac13c2e2bf86c890a70dc425d897f032a2b6c0aa8adf15ba214c8668113107e2b54311910a92ff140c297485395ba05544578adb032a43348868e91040a3ab2420c8c511922102423c143004921060a385c2907f142419d902507b20f5c2bf839b0c3d20f61d883e721521f3241dc6a31f4120e6289910888f3118423c432985be428a17ac32905e91446288903e9063145c809469f8ae21a7a2e1c51f0b8520a622f8f0e904f144478548258a0205b240fc2431e55206e13d8ff69023146c4bf48078a22412a0d7c575035d08960cf8224872707dc1c941a183423cd23d9c1a11e8105ee28b817a8397067c0e545298a2214a2110c1a10441089e0d08226844706841114229834208a219ac32906690cde194833686730ca419c43e98a260fa238ac5150e2905de28b817682fb145c0be47178a2a1c5a389c5150e250fb628983ec87cf144c1f343eb8a260faa0d8c19d03611e863d987a08ecf201c3b347c9900e1f22003c839000d1cde41c87368fef21043fb47b790821eda3bcc8410ef1203e420881e8fa720c43e9474f90621d3a3cec83d0f391c9e42387268f9f211c3e747f390a61fca3d2c7a510511fee3d2881a8f7f1e943df47478ff61d1a39cc7fb0e711b1641386c4901720fc405480d907e20923a2c83f0e891b1641d86c48a83203c2a0480b901615023fcc8110a811fde4068540899f1fe426747f58fee133a3f9c7f3099d1c9e3fa84ce800f1c9c003511d8b1a07460cf81d082f3145c0bc511b896614962888524a04b12e428490248e33145438c50438a32410a780c4351e0107260d181c8838f068c0e3434786560d1a1a6c32b06991a4623286908387068c0e141c5834607120e0c1a3038114d628c85348a67146429945318a3214c2297c5190a5d1206230848088f7118423d447f88c211fa1d0c32f07410d26195834886970cac1a543f78a360fda29bc5190a6d0d86196836087f3146c1fc43f58a360fd21fdc51b07f50ff628d83fc8e3f147438f41858a3e06120bfc51f02fd060e28f81828e4314743904ac1897a2b0277ec4bd1df9446619f83d6a20b441456e51178b3e080c1c68f2d1b29445601c8080a22700e41eb51118b3e1b2a0c3c51f030d443e1ac84a6a21b2b7456f8ca10886328e56a86230be2328a885c5f11db512a62f884a8a21305dc26583e8a20f0d5c21b8390a20b103c85980d715ad440e2f88df2a19b103c86690b2a2032b5456b85f1072e0ec2291c4b30a22054c81e8522a1ff0e641ed50f7898243d62e286c8a1cf00cc03d50e58232020a3a8c3710a0612ec3a84fa98a360d5c25347e78d6e1b32064c51f019111ae0a382d486e32b640aa837108d629ec2608adf1dfa1f9c7ed818b141643b425781591f513f5634d8fd49fb72b740aa90e7115d2b0628c8505087e14c23f3c37108d611b456e8519098205544578efd0a6e1134873446d8a321304225853688d70dc42608ad908be055456f850115b6144425590f486e32b6422f815515be140456984ad06e2126c25f8adb0a223f6c3ff88470fce11b434d8fd315810dc656c8ad3095a117c0aa8adf0a0222bc87b806b06e22b742d190e5100a211c3f3846b06662b543ebc50515ba1464457852f088e264c14587d6900b1f0c3aa814f091e04f41b98a0b084a2012872c8af15a62b742d1806b0a322b6456f88c921ca2b54821899301060a2c634437194de0dc41998ad486e301ac256845f08d61f9c42387c30eaa053c247900906e143f634d8fa8a1cb0e8c2f883330c4637b48728de0a1f721343eac8070fa93f5622f85011fa91fb63f6884ca1f31a4c3654a6f8a3229ba7e5c3530fbe0dbc7e587cea1ef2b4c56d8511095a117c0aa8adf0a0243d67ed87ff108e1f9c876846ca1e715f42e650f18daa140437850ef8b3e1b3a7d2c5111f4943b634986cc9f9b3f341b650498a224122875c50315ba055445786271e4610fc873c9930516439a874c5f11d91439e4c98add15be2b5431180bb0be2027c67550e58af60d1a7d4c5011f51149e2888526a1c7405c0a64761908e1d840b950e1888e06427f9c5171fe5413e0d1904ea1a343443d550df896a01ac77d47578f561244242883d0eae054286ec6dd0db6158286dc4d909d21c2a3e2c83d0f8917f630485fc8f974344400475d8eba0dbc3d987ca8ed31ecc3b450d98a0e41b2846c1470a3e13648468feca1af141c86550d580d626522fec5fd0ac13c063248f0090a3214c28a88510e29434e1708ac0a1a340ec0a650cf813e314a7dbc6d90e37147438d4ef79f6e121c2428ef6a15742ac4c9502d8a3e0d5c21b902c8303147c0c050cd81aa2b5a780c51f1e013e6605780249e030394780475988be11aa254c3970769055645786df02aa05d40ac84a90a32141c3ac8f99097e064429790cb089a111c17190cd027a3ec457b8aed09fe406625a9018a19b22bc18890cd05123a2a866c51715e613fc809447988f240941a08620a147) (ReplayFast.packedGroup 6 0x53c09d813d14160324826817e904f0dd48048adb104e282c1ba8fb8a03f429437848278f8e1ff479384b306ea05640bb88270182407a7afc8490de104761ba811d029712fc29b411d86ea2b6c25987c7100240ec81f837515b612cc7af814b0f8e1ff479380590239412e2c2834aa07f053c804c13d1fed047608e8ff79f72282a08ec159104e05dc04c80c10239208e775882305313f6e26583e89f4315a47754f118a4a3c448004f5f86ea3732345c4ff21160ccc34547f98e561fe27a0c57b06953cde32c83e69e6b3ef40a74ded83a609e2663c1d305b107660ec8f369947024405e4c1182b22fae2808f9c92ff01142c481c8918f0e5c1f348c39f3620923e3c4f52235150614e82d286eb0dd41b885410f8e2b6c2818447089a114456a8add11861adc3578adf0c460c3c87448c389761b2c80e90270b821d82420d01d204e04bc1a547c78a8214840ca811120fd1d86021834a8b4312ec367454186ea12ec2a0897f15b5001e00380a48a831484815819486eb2b6425784fb06ea15042d08ad51082149456d818b089a282c569813d0666053c345cfbd0eb116862a0811906ea2b6427d84af06e2111c221843115b62b4c56b911b06a620043e283730b3e3d7a2a0c37515b213ec25783710b422b542a0807915a60ccc3ac87eb0fde1f1c398905d06dd16862d087608c5b074c16945a186ea2b6427d84af06e2446c3ff88010b5a1f1481d9001029e1a4c2478f7715a6124e888837286eb2b6427d84af08be231c46180590c5a2b542a088410a4a2b6c0c5844d08a210ec5058ad315ba2b5c28b8159027a0ccc1a983970eb21f943f590a90fe6124c3e383e70d160db42d0837490832b5456c84fb095e0dc43ff85ad0eb2400419986931eee2b4a2a0c4fb095e0dc42a087590fca1fbc2d68f270ed21ffc2928adb0316282c0ac813d02ee05ac0608099023d150619883330a822b4a316c62d0222111c83f8194907f0f9c3ebc4cb02d918b6316876195b61d4625f86c58a0a14ba318c63307cd18b629081950c5a042483f462d80b214840ca80d3023d15062e5838c86f715ec1a343758c6218cc31686c50a81001e003874086e30dc425d837513261d441bd83ff0c4e2b6c21190ab084e1044569833b15ba2b5c2e2852386ae0e221bdc751115e0dd44c9806502aa2b7c280837108c212ec3b087d706f62b4c041852315aa02ec04f8c4e8a4712d42848445085e2b6c56b911b06a620043e2903b06de0cc479a437b9326019422585c508822b6c56a80bb2236027c4048c4f198e2fac1f7837b020a148c25347d78ea222bc1ba899300ca055456f850106e22b747ed828b18d2020c87588411e811d863a888af06ea264c032815515be14041b8862718de2b6c041911b215640f47a0475186ea0dc425d819b0ea20ffc4bf475186e20dd40cd8503115e264c032815515be140441f875115a612d43eb844508722b5456b809f1f960cc43b08f348faf0dd43a8837109761f5c7ed483f86e20ef625d897e86eb055456f850106e212ec457883f15a601ac25a8ca307fe0dd421e845115ae2b6c1a9911b10021f14804837286eb0ef40aa88af06e22b7c280883f15a601ac65184b515ba168c1ba83311822188c8818ad499470ef4457883f15a601ac0aa8adf0a020dc43138adb1946102420a8ad715aa14241cc8ded07ae3cd404c87618ec21d526f6c3bd06e2189c56d883f15a6328c2048ad7082a2b541cc88af00d63cb41a28ded0102013402983f69bdb319463581f918d1328e1de8371115e20fc569806b08c212ec6078c6f18e6020401a8d46877b20fc56984b5115e01ac0aa8adf0a020dc41de83ff194610f42288ad715b606541a9911b10021f1481d836f0662423479a4ca3877a046441f8ad3096a22bc035815515be14041b88add0b460dd41988ca318230ffc28484471e6a210656d903b1002446a1bac3ff06ea1f0c3e287cf1002149456d8447087644021dec8af107e2b4c035837109760ef44bf8adb032a102420a8ad715aa0354284839907ee0d7c8248801207621041a28f34877b304441f8ad3096a22bc035815515be14041b884bb1bda04344bf8adb223620043e2903b077a167c1b9837506a20d4c1988ad71e6a13541fb43bd95a612d403586870d0a175c1de8f350a1218942bf86ca9e6b12ec79a901c877b2b4c19880390b020dbc1a5835106a60ef41fb8ad69e5718a41fd4ded80d63282608c8af107e2b4c035837115ba304408681131bda102c20b842115ae2b5456d8f1d0a120e64029911507ad37b641f88af15a601ac56e85a3096a055456f850106e212ec4bf8adb223620043e2903b20bd379601a803908f531ce0a48053094d30465698add06e212ec650841708422b5456d85090a5d214e1a1901c907f055456f850106e2118425d88af10a620fc1ff844f0886113456e8ad50c462b6c2f8911b1822200c4178c7300b20dec1c38dbf094e37b4291c2070276148a639c8af18e637942cf8675040a373a6f2cc73115e37b41058dce907f214c1b884bb107e171479580590c4e2b6c2598461115e4124400903b1e822b546f2840315ae0d5c1c48f2d1fee0d5c28d903f1b2e07e47d0503f840e054c809c13b094d3fde6de8d9104023e860a9813b1f5137967958059115e37946dd820702993d068128f358d6e434c0a64f2b8c4e))) (q (q (ReplayFast.packedGroup 6 0x1efc3bf51618b020d2a8afd0a907d11f263e4884ca2bb05640bc436186c2129a8adc0c3219945663af8f272152231646281769e3b0d7c0718f1ca143428432e83b4a2af16141a35155a0aa454e7848526a2a3183c304834aa29f023405a514986ae0fd289ec7ff203f3e6c7e2901ea25b172c36850f989920ed21a4c03f069141c601f905f8b0a0d327fbc353118d1fae3f590009e9f061c681c0d901be009256fc0c115bb10bc1cc904c95b71b7c183870a9017171c368478590161e12408c64910212b66154869095af027c6814ad58b821582569c5891e9d264e3ee8802918b123c1f447d18806231a295c4cb02ed0ece1ab845886e33f8c85486d50c661c4c24683ec86df175c31040c98192264c295836f07660dc456f914f0a0e436456985330a6a019c25b83ff088a10e456c8ad515ae13ec04f83331f950dc61b7852b06e23f6456c43718a02231456983b306de03244c9852b06e2171c78f814b0a0a0ffc21c90f915aa2b5c3e8809f20e123161d9836f0a5611b21d9c36f0a5603244c98add0766109420f8ad315822b521d9c36f0a563f24896852b06de2b0456984b50192264c0338505097e14c42168ad706a6450c7fb436fa0be2b641d9836f06e2171c35786ca87672b7c56d836f229223121b7d05f15b244f428580c913262b6c56e84270f8e20043ff84b30d5e12ec80e833107662b548128ad300ce0dba1d9c09f076544f6064899315b62b742138adf118b2b6c3e3852b1189417e56d84f50966417c8a487c70ffe16b489e9000a0bf2b6c27a84b30192264c1b88add084e1f1c3ff88010b5a1f1481d90010d263ddc569806720be167c87c514f8a5612cc7e48ada9f9f0ccc27b8fcf0eb10dbe3e2903b06dd453601f834aa2971fb4376514987fe03244c98423083a10445698ad515ae0d5c1cc91478c920fd28a2c3e720d61c4a8a1c13d0186053c3edd03b0fb5450604680b8a27b0dc434991378b8e1b2a79ac6931eed0dce1a980c306e61f6a402cf3520010dce3e283728ea313e434d90008a5703244c9875107fe201489e8ad300ce12d489b819b0a5614b4222843915aa2b5c04f84ff1f960cc41998ad9227f1abc80e51378ea2032456f819b0a5614044c9913d15a6019c1ff84b5100a10e456b844515aa027c7e583310a5a0ccc56c901d017611ec89b82c71a0144de064899315a6019c187913718a144f640287510192112c0cd512f89721acc1a0901ca21b0ed4883c7d30ec92016886912f0ea2441c296852b06e2201456c847d0d5e407402186cb2277172c2e0834a900b03244c9910d15aa027c27f880521f21d8c0b950f9895e1fa487c9000900b441c25780c91326443456a809f15ba1d441ff83710b3e172c569806706660ecc402510da25e1d44883852d0a56443456c86af203a0f0c89cc6df0e05443688384fb0ea210fc8868ad2a263013403e512b8be244aa897d12f220e1d44296852b22622b643f380c913262b4c033830f193635e489bcde5226b01f4899c015026144c68978ad3220e1d4456f8501221b03244c980670a5a2b7425a86cd0da21a4c2cf910d200144be3a89107087e44b656a8adf15ba17c431180c9132602ec895c09f1a1944a63ee8770a24f1a4c8004493a002053c349848f0925449636a8712a247167c1c75121807200cc1ec4751a20e23243a843b389fe3e6c3e7816b09960eca88fc03b01693ef67de814ca22f0e6c2b0511585421a42683c4c90e251d460648993220e341c3a88ad5013e02ec685841914f62b4a888c5cf0aca169c2fc880f1029341e88380c90ea2341a886c5ad1009442e0b18186a21300d403e4d0795ba264c56a841f15ba2b7c4c98ad50176188c04f85f11a0d20e600d81308fb71dbc3ed8838a20f03240cd436f89761abc80e814f0662123c1b75105802601f2881c5e90ce144061ab83f6a1d7426c874d0dd0e0d434e07583e8a19b0d4c1f450b380720d22855cde500f940fe2bf861e94170e6c2754847811a02f2064ca0b01920ffc42388c98a0e2b82423c84706e240fc06483ff0b8e1a1434386cb0afe175c3124847a07e2b5450580c906e22b7420b840515a62b5c25e8079119105260a48846a11b12fc821505d8d2642f281fca0b0a0a03241ff8ae1897e14ba505c0c907fe0dc456d8a0b15aa10542018ad315ae01e45708ef981ae048a570c0c915b6282c56a841515a60ffc1b880791df217241c6840315ae065481680d5073e047c01f80bc94173be456d80c907fe40fc569840915ae0e6482e8a0b00b22b8456f860f0a1a0f6c083904c95c30e645704fcd827a05640bb4a0b89ea12cc09180c101aa282c09e8fcca0bb032456d903f15a6102456b83991df20ffc0ca80d5209b19241fc503f86e23be456d80c907fe01e42e4838d06620cec56c84ef09663bc43ff85ad0eb1402627a8fcd8a4e05643fe8f2702ed3be656d910501912b8627984b315c2030406a8a0b027a05640a78ef902ed2b861fc86290c8a2b8436a85270ffa20047f1903b0e2612440a748c98b96441a3f5c5ad0ffe149a397c3330eb20ec43e987ea86eb13dc1998fcd0eb104761f3866d0e5e20ca064c11d019211442238ad506ea3f243118add1f92440c56f48c59f72304450548278282009238ac6d50e29032656d84b3023a0dd41b888c511921f1c400903b104e01640378075021e) (ReplayFast.packedGroup 6 0x28c0b8416982d2131c0b946098a16182435c8702a3e313c429251ef807e47b604680b6a3d71a4c81251e98d0e0fc433f4481808212028f3c041008a11ea8f2c645087a1a128f1c82f0ce147868f085f30be22b128f0cb350bea2b3a86ad0d50ffd477e2d986430d09477626483e6a3af40748eb9026a3b7058c0c951d9a04e407409591d7808604c28eac4d709b20be28e9c44f0b920e428e8c09f083203fa8e7c39f004947361fd83f9094a472e27381869f1b12e47c651c989720e4278ac03b007e11ea0a2c577043105060a081850306051478a51c78196033c012406f80ea01bc0125055807a41528e2c4b30a4d470e3fd877ea38313941ea51a982c6060a7f8c4d91e0503461af80d107ed060603c91a882bf3fc488d414182be05040c047eb89de1faa8dfd163066946f61158264a3771ce440c51b9872e0faa834d069076946de11582f29e6f18cc38c4827828a209a318c417072e0d4c318472f882e0e5c79b872ea36b12f422685369ffb0c047fe51b382b23fca8d8c5550c410e161a98384a35717dc37951a98b92113c1c651a3893614ca8b2d1652352468c72851a98472091467051a3847e33a28b2ce1122ca38128cfc239048e39928bdc2411d09459611d8cd4a2870104895c5870391404609e90111fe50e16033914286f30e141bc84a6a1ab1f3c1da4dd99d9a3a7c1598e289b8b37146ec50558b06096c0e4501786661d623f6c7ed1f2937166e282b31b253ff611582f89f9f08ac12f4f29897a14ca587c78d0f2d2b966538c5501ee345a470c4272235234627a90548573032446882b9160223840c7899b097e29bc53d86d115de02ec57285c7013e019c0418c5291c32384509818923062c3a788c09f19ed2c3e57f8b0f16052fae39685f8961f051c4cd84f5160229ec16c8ae5100e019c3ff8fc51f662c148cd8ac9026a35cc6318f95056a020c1068d5695f317e4794822691c3460c8b28aff02b22c0c27a8beb0a4d201617f829d20e50ae606482b9031a063c468880511c12b9e81d908a9587405c0a74805895e12fc81c8a6f0d2629ec368859f0b8e22bc402896d141e283403284191f9d201625784fb027a3ed486a880491c3063c4cf818d235e285a46fc065029904e6286860f07a904d609c800d02690ae68d182b891b30394782449380ca438a15cc8d10192237c8b288e105722c2427d8a7b15d6124c4d0818911b1124e03388070846124a46cc4fb1432056409e8af90d261b2c0b685c70ec622bc81d806b029d235626085c507110ae636a916514f62b0c57388d911aa13ec8c58acb21fa1d4434d815902b605743f787e9142a1e843988769109206240a381730dea267416a809b00ce0a6c0a7814d057204fc170856f0e561df47754ac3a2ca29ec36a84fb1de2465c7ea87ff233e16b40c4814720020b5434986cb0d9a171c041917b054e2b0c8d48135159b019c63148e189f62c1c58686d51de23f543ff8acd0b5a400434982cc91bf2344064916509f62c3c53d8ffd1612237c4708b1115d63ec439086e10c8a3e8c57d86cb08121a4c7884ffd9ffa3ecc5854ffd9de2465c3ff85ad233e1d447d9919b15a12c3e7d98b0e95f3056485e48d181922be48959183031a284c4688b0502b240e43498b031fcb14047f248d385520a7435f48d191a2234c7fe512b8192460c895505d82b212bc82e90389ffb3ec437084bf1ff944ae0648af9031a063c25791ab12da12fc8cf86d122561f0c2cf85051dfa14bc50683ff085a019c83e8a10a35712bc0c791ab235f3ed48d6c69320713ed609e8159095e13ec40290010fca1fbc79387691f6a05da8bbc06522ed46ae0ac89a121fa462c4c8512b92da286432b8623017644ac50751a9895e26843a88990a34f00f405a4af995f2468e8c180c8a34303941fe45eb8bd61fe28cdc2ff20fe0a74169826905e52be68cd80c923422c0c57f8a13209206243fe899b084e3ecc83f8b0501820dc40728af8a343466c8b291a1142a2c240a391a305a946961f8845aa3473ecc14e8b0b15961b547ea51a1819213ec82487ff100216b481d90010d26467c0c4814705aa0b648d089a12346053414e9179159d468e0328067115e3ddc57551a1819241243ff919f0b5a1ff43a8814705aa3ecc83f829d01822644568842706e20394563519f89f616b4800869314321d4450482cd85fe0b328cec7a306253d662ee8f58a33705648cd8b0315fe2fac824519ba2ca466c0644f9d89f63e728cdc159232e2c2487e918b15950b368bd829d0d9e0b4c16682cb008215f410781c4a3333c24824519789f6416682c90489f3b3e748245195887219243425193a2520fb28c8c4d50a5d463e81d814e89271ffc40085ad0f8a40ec249518d885e0fe28c5c2ff064146262778524a3070c0c1904ffda3063ff436651878ca61c828c2c2ff053a0bcc16982d5046608d40ef81dd028600947ff82cd00820b2a8c1c6cd0da23ec439086b523031644819517f83a6076416982a7004945f60ee80248dc73ec439086cd0da21b8c37085910af215828bcc1d322f145ee24d8fd2a2f30b84457474d82c61d328bbc1d3115d42d614e874d059a0b2c09490b4a2eb00f40e4517383a6085a8b8c5d70ac114ae061852b07d545be11a82f8a2db030c07f516b818605da8b4d0331f61459e0fd8e7ca2cb12bc2598afea2c7)) (q (ReplayFast.packedGroup 6 0x4b8603c821aa09701049654f79896e3de48259274a363151c8d852df8346069c12f52dd8366097a7a0c37f1e814b6e09582f6a5b304ac16a52d78b06071a96ac0c307d14b4e09e916aa5a3125c27552cf83a609c2966c3ff024547c620191f0a597160c0e452c981ae3c6a963c09101714b162f4826483b7076c10d52c38b0e071a960c22b04ed4afe28d83571ed94a761158272886b10d494e52bd8c0215828bec27922fa09da95dc5f701420ed2451c43511454ae62018b7287670e3c1d9838c819b03340a4503383be40ca23cc4b908f14ade2c3870aa56b0a24146898ca567206c14088aea5630e5c061817722520fa287cc289050622ba3fbc6f3098a43e22f7c5f10ddd17b62f785ed0fed4abe3ea883295fb286c57e80c313454ab60e98149045a09c2955c1b304294aa61968463094d4a9e2fa86709d2f029c05680249ca73aac75883af19ed38267048e53048e08e47374e539d2e090472952a5887a3be2951d1f30386161c38142d78352069416b52a1809a00cc03f51a388be13dc39348a38c9245220c2c8a3114e00920c1c183030a13648d1529f81ae440621b9100a53b192478d529b887614c424c849b07ee139c0bf501789ee405a90fc1f1243d0dd6256837483c306940f0521b8476486a5c9cb8d17252e462078b90a44f00d403d51fd83f6489a8bdc23922f522c60ac88b0990314148fe4751812232020d7c4af0ea106760ce81aea4eb12dc93a51438592450a94cc2a5205d477631991dd0e2d3bde36a83111ded473e1fd83f906be473a7b6c4611ed920f61cb883ca52f43f42668fd4a52b058c28f86df0a1a13aa949c397242d4a463588704a51f12dc281901ca51b0cbc196843b01ae0fda945c32b065e141422383d4919f233c471863311b94a2625f85050a6507de02c811a83cf07dc0f35287892205e2942c5c7043504e62248138a5070abc940d27f1cba091c727527f8472090473d50bd895a42f293ec6df0e11249636f84ea923324942018415123124964928409122d04e6195832f027143562788403072e43548c4527b99ce33d411e8cde91ab0cac19688d4a4f312ec23d5277828e0b623f2c8fd066624121cfc93712460ccc4a540cd819a0e7c1fb472f86a613fc25a83330eb20dd43f290a90e5d452e27c914b2001148e21a8522a4eb140c23d5273813a027c5075271860a08ac0de825e95ab16dc56a4ff5895e42f2371c4bf0dc51bde1428c328ddf1bbc26286f6986717cc3384c25898a13347fa4c1d98663074612526f864249021a7c03f0b020d3a936c41916b549ae321863d0ac148760e982d68727012c90e419f833e0e4a934c05100f5499e08a80b4983b08e460e5265801e02f2623cc471866091c60e5203807a480a613c57d007a07125facc21185608e461b4bef984e2fbc1208bf4984f08fc1258c26982b2fb460a8243183d498e6178249187d2fce5f98c1d048a30ca930cc3717ee08ec615525f8afa084c92ec037038930662a68620857b0af416a434b84760d2a5f4c2710b3219525f3c3970daa264a5f2cbe917ca305c0ff8be697cb08140fc8be497d330bc60c81fb17d1496e1c3807e83c315440f08024a2fb08b48be481f8ada207a92cc5d3044d17e62e785f8a4af011c03652558746114a929c1d30429490628c851f24814946148924f8f321ca40e6524d809248d2925c08b044d492602481d0a48f03c414752458baa089a921c6610b16169a920c195181548fe0259234a47b012c0e5523b8096074291cc777246f3d140e552358b1e0742919c6070ac14476025911ca463056427a816aa45f1b4436685af1ffd46262559188a45b2a545488403151d48ae3fd8788a453022c910d221051d489e11c922380523baa1a5c089244508760168eea80733ccc1a58039043948961c08f32a44717541499221961e089a90fc04b0b1a48761498f3903a11efe29c853d0bf11cee3df873aa4370224113521985c2144290bc35308120fa2909c0e520fd2ec6019810723d92e4e9098b9308122ec290ac5790b22178c3518560971b106c5c64b91880a102c5c84b8d881e10845c65213880610545cc52118bae187289fc4bb0a1644fa320c64106ba0fd2907c509073210bc305834307a9483626086cea2db101c8b6520ba0023c343b54f0b8aee3c2a71ec4b10a51264e207863310ae1c4c242848d0a4a264c1f3485790ae21643ee901b07ce120c2924e1b99d238441258e849bf717043674c8f807215ec1c1834a990717742c1824f0c413206126803d017931f6089811907ad07ce12791f283cf079c70d8dfb03e631f20f3cc8103ce07fc6414c81991e07a471e4c778b02161438241f783ee07f40f8820918ed07de0fb820303d6320263cd20b1d1107de0fb8c78a41738a41228d00a41300d40405207801200540995205803e004405e52038b060712900c3ef101147fe04f8104a3fb10b429751fb8b0e070a8fcce2319f6091474051f7807a0702792ceed223d3a6e73b8e7d05620abc74d8d672286385235cc50b0d723c9480e509f8eaa38c67cd81689c27427c2924e099c1238c411e8e129bf3385466d82491c651e7e1578d9c83ef07dc6fc4161856e05843cf4e019c0247dc73a82391c2d47de11e82411c19393600d81369c03395c72682471c0147d67768f15016947ce2c181c282e700ec09b417189fe) (ReplayFast.packedGroup 6 0x3e6c3ff911a9e47062c7915201a40204029f9c03725c715f40e3507988ce118409b465fa0f23a4c32f8e90a0f3198c3308ed68c13142c30490790e050b2616492e2a7e3011c01380eb00d94fbe2b3819f27db0cd43db87829c3710447ed4cd5a1024112607ce1b19a9303642786f09733303460784ea90a310445cc431b8daa0c440ac81790636124442853eba1523f8c1f54ff38fc63fca27cc4f910614fa693c86bea7cf07f410e53cd810e0292948c051041a020270dd2911c36091467f52918496091c6744cd59c4e335470d43618b360d82419c309237920ae180831e861b0c34948442b9e0a0304146842a898720ac41990a92036446c29484c309060f9a94dc1290261428678a80b30571341e23084650d7d040e211810287d70fb41f5848d1a0d05fe06a929b0316135426c83f7094a05fa243c4110a561ff49e684868fc30e5c20380c309fe027c0ac81770fc21db43b887cf0e9e42829f2c36906694f8e07493ab16b610945c053e188a2052a9efc28d210e23829eec31105be0c629edc4f50a4d122e1888fe31e4e122a295d0a91e4e14aa243d11b0a52130c2434fdb89e6446a263cfdb0ffa131a429c6b30976214a94dc18b25353f0e1818fc2a02f12b480b52a1820e4a8284cd09b2131482e27d920aa3eb11848fa4ef789e63bda90ac1a724293a6e1568e9a8d1712bc3454fcb88023f2a17ac02b05e91cbe202872e9733109c2118b98a69b4d341eb53d98b6a1b229ebc685078619fa9eac39b0bcd4f3e25d93cea7a7172c1c742c185824f4634786bea79f1abc36653cb89e63c1a96ac4990da144a618886330e3110ae08080990855131e0618411279614a426384c3090605ec89492d4890f121c3f053cd898e446a3f0c0c30fc20faa9d9d11b1de24eca2dcc5b90d9d122e0bd817d099a122a9e5c41122363f6c3fe53c98b6a0d641c4485190a21e9a38ccf271fc61c5c38c84cd250d33561248cd4953f18cc5484987930e019c54f53c78082072281ed03d029d4f162bf86bea7871b543794fc38dbe3f0a9e0c6931f294efe01b912aa7131c6424691dc812f08cc04b5373a7124dcc5ae538988424e223b9d01b0ee647142638ff2a05312ec81453bd8b8a0e329d7d329275d3f6e8548f27018605f40bd848f1fb54eee09e817ca76f160c0d986208b7716ec9db53b9807a4c4a9dbc5b10ac14ed62fb83b4a767103c4ec53b1873a025a9d7cef10a52278c2138bd4a75b1dec10e53aba75626dc2138b5ca757108c21089c0a75313cc7ca53a783ba15029d2c0d7274710c49d0c39907f14e7e30d870a9e0f3c1c379539d8be61bca9cdc281050e22ba9ccc1df04e5463606083992319483e230851b073210bc320920ea0f7146c83d5397868a11ea9cac39911454e4e0208214a7230eec275538f83be09e2953c7b7102914ae061852aa2070a14953442b873210ac98383db0c52440a295c52b091e0fb29c6c1b504294c1e1cc842b2291040e0338102a41f483c9834a7d8ac23c5c53e48c5872e030c462538b822e1a1a9b9c42126e5454e27a915324614e262078b56a70f0304960435d86ba129a8aac4f522a94e168cb8b7aa707106c95c53818b3e19b29bfd2f301914df604c8168a6f702641f44021801e0084098502fa3b240ba85ac30721694de677680bca6ef40ec85753758842106c5aa537388122dca9b8cd9d03ca368a9b7c041026d46de18491b6a6db0a0c18d4f39849636fa0e5cf39039538f63d287888fa30d4c71e87fd21521f429b5c7a9063942b606090aca6d308ac13843e98236049406083ff07d14d9e7cd90a4a6cb05647cb52f3853a4bca9b1c15920214d863538ad8a6bf06ec12f535d83de49329adc1a9034e0bca408c0d710214d663098266a6af1ffc7cd88d0a6ab16042bf901ca6a733249a8c03b02651f863f0877502ed4d3e1eb83db269b160430f534b8a0217dc0b89349a0ea1bca9a3c0c102454d16349847ea687153430f534185360ada99fc5e924f6090c1248e4e9df704f477d8176a67b110c19d83d6a6771aac88a5339805206c299bc4470c4d4c5e26a8efea60311241ec52b3860a4c5a298d3010ffd111628284450a61206e40d92b321f2262a99ac09d02dd4cce141831ca5e70c148db500d9e2a02da376c3b125e61bb20bcd00d02f11fde2f88501013e107c0b787650ed21f4c42787f69fef10047fb5331a00a1c7a1adc33b09720d6c038838aa65f0cec1c6532d885a14c21a1c343251d4cae2b085ff073608d42f3532989e6149a993c22b259d4c9698d8b4ca64720bc42553218c9219fa98fcdc318ea07ec6ce515981860e5c8ac816ea63b08ac131531b8622377a98cc2890639443604f910d0ed54c5e11591d4a60b0e5c98253158c8e194c5e4530b81860e5c9855313849a4b1a988c581068d46ae27e91aa8d771aec3548560a61f0a0c953530d897a10cc297530b82fa44a498253098bca0e823efc4070fbd4c1e78b84eaa60b101c1f443b7a5e60eda8adc419072e456a981c4bd06ae10cc1c5435b865a0d6a980cfc50ddd4bfe0e98540a5fb12dc78a8f78a5f731cc91352f9a56a2aea97bc41f014217d41da52f580ce314a979c3310d264a3a978c2391c514aae0e992aaa5df09ec18e52ed80f20e42975c12507e2046a974c03d25852b4e0228ad2a5cf019c63a52e5810631d2971c041038d)))) (q (q (q (ReplayFast.packedGroup 6 0x1ef441b88190d3a17cc2d54cbd8f6e367a240c5090901319ea448d8f0bd208dca3b8cbd007a369ca4582372912363c2f49477197a00f46d28da728f236bc2b58d1518ce078c69d8f53058615f42c48dab1b520da433392a71b3f00ac1b4833727ca11a41d1813700363e2268ad4891b1e17a411b803724be36ac2b294771b4a32f43338da7291a078c1068d9f0b1a16944098f4524763454a47c107229d523611b8037291707041618d3aa913091c1208da48e4b16340258724a90f1edc3fd83350bea169aa42c58d0e4948ae91585a8a90751f4665947b047636c2a3dd47d28f608dc6d28cbf047e36dc6c8858329033d4c69e52a7a54e16aaa3fc5550c4951f611b80baa8f708dca3b80bb197951e6162912aa8ef51dc12482431b4951de6d6823b1b7d32f665f8cc9047a32f21b0c1dd06c151d668185c2a8e70a1c555547185be144223fcf2d08fd51be0c58fb88e330c4438c43eb8eea216c3b887dd018618cc1f55149897a10cc8c89148a25b1304896546d8aea0cdc8b1d163033912060228480a8d70d4c20683eca5770e5c95d542da85a4622a34c6db222946f611591bd021209da900c4f5013a0a04900542b8a1a186ca1554678a16118423e86af227e1c0c0218f5122c151960c491a8a8c7063c78f50fba1f61bca1dbc7650ed21f4c42786f30dde13241db431f83120c7aa30c171099a46aaa2fd19911a151760d98fcea8b713ec8004f5f8fd213347af545985be51640b487631f3640ec3d4814d01fa0c72a2cc0fb01f2515e868831ca13f427c0a6475d896a1adc80e83310eb9482e257920aa8ab1dac8b6d18f0ec51a7e04f869f0e9245b2a29c03300fa004c05b54518a0a10b41eb416b89f605aaa1bc5cb286d513e3a58168a213481c884475d8eba0532a26d081204d512e28584eaa89341d4878417b8a020c440ac831b288e03b47c9817aa88f0564188816f0ebe3c9c7f1915d09221c52863c27d218d510e2048dbaa403480488d515982b2027c2039158a87b03dc18e51a981a646a299ec57b0d9127462a1859113a10d6e19f84e709b2110c7c6933d02524a6c054835b21010cfe27384d908860cfc05783d6a86f13041c842c98b0e0b22a19c1a9034a0b4a9f2c56727c908967a2878b039e14f411247258e4a0742985c311027a4c2a9e0c61128554ebe2bb861ca687142419d83d4a673459412f80c8a65b0b8c0358fbc8f971f2c293519f862a4f3c15c51858d6244da8bdc6931f1d116e22c902508b541a60d481a705f90db61d8865906d9206e40d80c920d22a5c1428982a0d309f413f89c09ef732fc0758c689bff090c6ff4e278a864d0a2b9c573267138460d281a704e9381618881590daa3f5c2488f96995b027c6564b0189760d324f2cf7b0b99278e4f1919f22f639424f1ce111c4e08f470249e18ac23c5c4efc6a522291f56280809f278621343b387d520d126f68548fe3118e123438949ad8bee17c4580499b8a0a4cb2437c501273921b64f089bd10de21b44cd91851359274635f86ce933725d44ef84b3055a27844de8fb313ca04d427a89d113c61b5499487ff1f363f140b486f3275e0c046b3824913354ebe15689d9826a35e24e8c9e1230626f24bac9e1137a25d48c189e292eb27844de89d1031a25d40ac8fb313ca14044128769109e4f0481c49d193c226f425f85330a0a27447e489e31f66279436a93af060227644cd53af93c20c8c4de49d9817617dc0518cc9133612fc299850513a2028c2fb853707fe14043758623087219f44ec86cb072e1a4c1da90fb0de942c625f90909f6f14044184dd382c63c0a4f0d3af216227846e98fb713c9374e6e99432a77f0b7c6e853b383a645cc9df821a861b18441864dd3a75e50f418a874d060e25d40cb83111ba542c69d790b10e3a2792858d43d13be0c549d9819b2162510a9d9d437287a4ecc4ef5437a87a13d44ef53afa87a4ebc4f289e313be50dc4ba8ef782b23bda81ac147062a066c81a54458d2643c29d7c085287a277c25993af0ffe3e6ca1e89df062a066c46894439f7225d2a20c4e90e3550f6a1b943d13c60c54a1fc1911f9150f6a1e89e510de21b4371543da86e25d48d688b0a8770b7c7cb54398b6e1b42505ca0b0ac150de0a38fd3286550d609a8d72a86726b4a18c135285f0b7c6b94fa39f461b8438f42dd85ba4c629d9c31112ea41fc90980c113b24ecc319840f285b4fac3fe542b8dbe0c243845429853a0bf2a13c60b0ac150962818de51ef1508e2bb86caa84302ac05980249de7051c7794ff99ff2374a7b1c2910f321ca491f49c99ec608924c3c98700d601944e4541f8af60d32925c5d3249550761d483670669506e11b8620a833022492c54178c260f62936d26d137d5056009800b00fd504e127925e81df03bc65f4d1d9b8634740768ccaa82319742fc540f8cb617e20d8c5690361089e3c4879303a2001411351efa3de2ec41c5540d89d2061aa05c311106150260c591b4a80f1134a02c4bd0a5d419e25a9066a80703a403392e48c6317c428086d50c6221143ec4fbd9f7a405a462cfbd035d1a7e8548f2702b223120bfc43b02fd1a26344869e9ad735cc1578d6aa7fb07a40fd8e3a87674ff41d9845ca803326c1b48ebca7ff007c00880b8a7fb130425f845ca7f718cc9f553f9940a280c2f889faa7ef13fc2808bbca7eb) (ReplayFast.packedGroup 6 0x63c4354c5980ce316289ec44b11a9442628384bf2195441625f8a6e9a97113c46a493f8656252c89f896892730cac49c493d8c66352a49dc1951a9924e64ab913f12892406171931891770cac008802324ea4a3c44ac6b702611f9e3f38fb3127d1f9e49d8895117624f43f38901065644fc49c90c989f6502a49dc93b1f9712fc7de48bb917624ec3f38901097e38147e548e9895e3f5245dc7e712020b8c45d82df25fe23a2830c4bb1f7924ee830893f0fce240449d90c1211e2252830c93b20c2432438e893ca193225485ec4b326ae4ca2830c7e7211d40de17f90368fcf460c3f3501b8a3212fc9544fbb84264fca3f3c7e712723eec474893d0a92156c35f90391276404625592969f770bfc3f38011004604cc6bc47e789761f9c7dd4fcb9f7a22527ddc32b227e24f425d801100463eec09892749f7b147c0a392a89f7724ec279832b0022008c0989345189d3e2e27084dd094d3c464f78a6b01862f32784c50b20393bbe18183010c45345608b80ba99cf183495e4cdf8a0e14ba3d2c7a50f25334e2ed90208383010416181c08ae70ad42b94c67897e1b22627d13d20910b062c382c09623174c90d4b0d81da313a581cce719a608e466f4af595ea0cac89f4af58976319a575d0bb1f15282680d904882ab0fac504871d0a0e3f2425f81550192518c0c68aea82ab0c540aa912d23021b345768a1b0d261abc0ac90bd160928261f58af501922c0c16f82e3115e12fc84893cf2302282409a83111af52c266398de500f52c0e25f9091279e50d21bac35306e92bee8c0819095eb467c7e44aeb9f924f3c8644acf80ce3ef2354c6a928d1286616f93648e4741fc0b187210dca1c8c1369429061d0fae4d083eb161126864d0945f143126867dc814709ea12cc7f08acf241e062416c89a122f21f2a4d0d17713412ba615482d495c73f2c777475d813e3bbc78481688e331c647dd43eb87d60324571875c932b12fc405417d882605f21f5c3eb031a063c50c90c9134204f41de899515d63454574499587fe056425a9057070a1d5457d8f9b085a26521f5c4bf160612fc8218af527c20fac1b18fd90a6e10ec8824b03a0c226823aecb0d1ba21d740c58a1902b22c4465e9011160612d4281940715d51d766b984bf13423c442828efd190214bc5758afb07fe019c1a9875d22123242788c9a115ea02ec7884b0d961a286409e8b1126c92c3618a830f1bb612fc8d4818b0eaa40ec4d08f9b0f5605a4831809f161a29bc57a51a9829a3ee40c589a100ce2bac58883190f523e6c0b4809f1dfa2bd2855c6b72089416e7f190a90c66104c9c44b11a0b63ecc58884bf0a3226848d4922b14320c4481c82b908c2140c35b8fdd159e495c89681d303b242ac10a5257915e0b840328d7325f63242915d1a9031a483e0648ae31fc20c3c75351a9934212fc830c5330a0a418457a505b9f662c4482d91a914320c4419380c8a0b7062c0c78a1901920c447d98b1095d33bf45868433241e2bd2571c2e305be22bc97f8ace933f030483f469f880e1a7a4cbc4050be21b549e18633137a210a222c5f1083e1f521f5c99707d62ba425f93e108890fae4cb83eb25122b8a1f5c9971f922bac2f886570746188c6f9417d827a030c18883eb02f9265e794899f064e141c4cb8ac115ea46d405d905b1341265e06486571582141c31191b51be617c44cb8af3851a370a4cfc46d15822bcc8da80bb20b6267a68ac3151a29483e3f08afaa36304d46a649958ed62bd2191c2ff064511164ca844520c22b8a8c9c18b27c146060a38cc6a26b0d4c31980c3232645aa882cb0d16062bac3978afa9f7b0b7c7de50eb85be42ba864c191062a0ae282bc4b520ad419e1a9930a8fb7030c2068353027a1f6c8334fdda3ce44aa7bcc00f00423de27e5cf090ed510a621482fc9eeb16bc36842c5858a47ea7b2cfdd04ed370611a82fc9b730b7c69f4db38db63d948d84daf806a44d26d5d0152115369e01593e49b4b12ec3684da188860f6a6cfc72123023ec21f9c3f3030d34ee1998fca9a2b11b48368503057132f60ac84af202131de284920e98cf44fc357850b18ee43aa41bc303064520d60c68fb8903313fc8ac480d82b204f484147bd9fb243241de47bb88960ef23c4c4ff10611e0e2bb86770c3d073ea448c67047a073c6c8469d878a3d022d5c03f1ee916a62bd914c839f073c633823d1b7216ac633823d046e1624a4041cf98ce08f4a448d91039e319c11e8dbd0b56319c11e82370afa5202105c80d0c71073e6338243047a522411b81cf06c60da41b2820b1b22010465f8c691b76045429fd1050169082e633823d1a79073e2d58c67048608f4a4481cf1b2232fc7a482c31a79073e6339489041600ac0f1856d048608f46c88c69041a1a746d0858d2456073a105c5ab18ce090c11e9489046e16a429f858d1b2232fc6d0803d041a51e46da8c691b82082c15682b11a7a36cc09581308b53078c2d5856d18ce090c11e9489046e1e0c6c88cbf0d3a00f463485a91a7a20541618cbc8f07078c3c1856d18ce073c3c4881510321edc39c83350746078c633823d291236446d0947b041a03a492b8c688f13078c2b685a88f0715b43c194870f111a7611b8d91197e345c01b948e8b57319c11e8db6841715b4015820b0f760cd42fb85f50d3a20d42d547bb8f76)) (q (ReplayFast.packedGroup 6 0x19543f3869f10ae0ec41b6840309e20cac196911b0fa2130c3fe87ff1f3619c4894930f1246238c260886b0be225a4419893e8ce3100c278911b0ffa42a48dc80c10fa20cac19688f5098221ac2fa92c101910db62a48557080613c41cb832b0bd2187431086eb227e0db44c98671120a4e1ca164671862230921b6c40306560cb448a893f06da130c4918671098219d4144838f00f223021d8c5490aae154432a87e7080613c41cb832b065a18cc48a911b0ffe200c3e7882f110617a430e8621076244fc1cf84c10cea0e241c7810f258119d62cf85cb0cea0a2446048838fce18cc48a852108060cac196888312d217c476d8df308a604642608e99071e0a242e588c091071f9c20184f122361ffc3e78f9b0c660e5c375893f1066233c2fa80a3076920ce419809902b205aa42bc69f10ae220c442ceef0641220e0ac87e7080613c488d87ff1f36155c2a8865502e2233c18091bd1055215e2ab85510caa215a435ced9098637c433681192245215e29087e708060cac19684c31bea3b5476e8119022e114c68784c1075e4e041c747118266362a34fc8930d3e148444f87e7065600440118fb3115a2f9c453913f032a04cc49e469f913e1f9c7d988ad17ce460c45344c7890e04e43f38d4b1232215c263869f1126224439084b1115a47c43fe87ff21523f1494980c11bda4b0444188850e22223c8c1886a8e2309ec388486b914e1b548d5471186563a2c7468711066646ac0c2469f82721a7c24347c582b22092263c7c5098e12c49ab8528898f352c26389168f8b352c3e248579a9624643f386290d3e1f1644987d111211a7e6a5869f122e12c448c852124564d5c292469f9a962464263c4f11a8d121e09c87e7003e006443588b701ce268434f84c71f6618a43f38411090e224c45388ad0daa1f12263c4c7114e24d42789158898f131c46584f308223f6c3ff87cf10ad232e7d9893690af4aec7d992c111c5131e2798857082223547ed87fd0ffe42a43e784c72582456c95d8a7b1195131e20884c7062214848bc88fc91ab155c2a4889325824ffc44286250bee028465548578822030c44988a71f6613c445686d50f8a18a4960888525761f4c42591aa8f8b13c41cb8857137a1c4c3fe84850a491a7e4d08019003e039c43585210fce0cac19688d508aa13042e2838f00b21a7c06186eb030a224c2088011003e02dc04f918921aa20242f483ef23fe20cc44282812306223a34fc6eb08221a7c449818509e212ac292809f10120fbc07f469f865644fc2088ad723121a7c3fe88090a560fbc31480ff013a1f144664ad78d3e24b246ac41111aa2b5c0618d1b0a42460c0cb4ad78dd60cac008801f112606144488333016e2b5a684c8930be2229a4d0c52108b2006400f80e70fce21ac2088fb31342030c44f92a9115926862088d34916f04e443587e71a12058c7d99435116e460c2088969126a25741cb84f10c66264c26191030da63ff44d048b7a30622da747c38b0712172c03d4d098a42429c22c84f30fce21ac20880110aae007c2a88fb30caa02dca2e8933126e446c31987fd27d634240768e8ea8bb104404f8d0aa14f1bac45bc7e710d6104429080110ab6152400c8fbd1fc212ec26086bf08aa01f489b88b7194141867cd8998a06f027465c4ff186020c82435c7e710d613c4201903710f63fc488d87ff0b5a429c43e8fe110c606bc830886ca14f0cac89f886d202e29ec4344ff190d640dc43d94170fce219ca1a885d1fe221f477b90a69fe3100c195913f10da46243ff8f9b02b205c44308ff1278150d6290942983363ee281bc7e710d640dc43e8be7214f3ecc4404be789e22f9a81bc7e710d6100c290871d2552220209cd0370272429ca14886710ba3ecc8608880a85304e485394178a4245e60c98326a14f04e41978463252a21f425993290ffe16b47f08863035e22544365037a06e04e485384b30fce1044290922b112a149440483ef1f7241fc0cd80c1062a460445b80ff06420c0404e82b8a06f40dc853c1390a4200440118895032645e281bc4c11f7904e6a2f81389a8f4d5c88d4139a0563ecc3f38011004604e444a8133127a352c22488910812351a49ec8ad0fce155c2a88655127a227a5ccc5a320f91fae2048b98827340ac290819520563ecc008802302722254259889702664a5c3f588870d2640da09cc8ad0fce0cac008855700461544453913f0a1a04e48538655113e04dc3198d8aa81b0c14a2e48958656004401184bb0a12407444a92798a1249e2783c6d51e0d4fce195832f088e14141eb53e5831e3f626a2c4f502d913be058861e88f7142c1958011004613bc23d4caf8022006403e80231fb204cc657886d1fa2246a657c32b1a8a32bc199809f10d11f16308867e89df4f9480e436d881e462440087c50ffe1f3c27784b106a60e5c199836d0fa14f9635e8130a7a738cc686823f1ce14e260c5908ca6cb08ec66553459cce3a2411e8ec8a66f11240589416a633062c99b530ba4ea450c94752fb9f62051ca0652bd80ce4af426088f4a57b0cac196805900ce4f4c47a48b780ce019445b52a98fce155c2a886570c66195422c8edca4af03dc1a5418586560044011801f0032225c89f8184a45713d428084fb1271483e1998d7ea353252c4b2872f1245467e461876ca2f304cc6a6517791fa) (ReplayFast.packedGroup 6 0x238e5ae8419138103e601380f900d923769e5852891ab2c0c46a8e0f0476380a46ac245047e393a1a3c34722ae4cf2467c3171bb904061428100919b00ac9f7471180621c42465c50127850e1625a8384918300c4a364759895e1d6245fc4b7284922f62b6941c917309149f348058aea201245bc23d249522b61278f588ae707fc2b947838bae1e0a453c4af28b5225e01b9290912713d49fb48838dce4d8243ed28d027121ee12d9202812b025498448538a12214a435c139213121a6708917c90c713f49da4861883e440a42fc0b126b1216e03c91d290af140c97e483385863cf2402c03106711fd6389906b28d51f9e2a1854f0b6e369435f47e19b8637440f68da28fbb13fc3ee84cb09924d243b547dd89fe027c1da910d0fa6133442586f28fb7056499a47d183be0b623c4c033229d1dd63738ad88e3300cc048926688ff0b1423f47118aea46fc0ce469f807e0d3c1e891c922c119d62b78eea8ce3091c1248cba8aa314249cb40bf8bba02fa277c56f2445133e24f84ea898f3a4468582491db5123627a8c4e870b10341c244878a0e4f021f2c1910a69040604e8100873f027c97a417d8022006403e801f016e23f44338fd111e904e619580110ab6008c2a48487027205f41cf848d220a44f4449889107ca229c45d88970666462c44381370d7e1a6c6be448d82fa121c09c839f1f6622b43f380110aae008c2a88019113e1954319848d0a0a3bf4a31889100fa217445d813300ce3182246c89f0aae1524449848d07cb1bac7e48507099e27cc0c2818f02ae1a4c905885c873f121c0be81390fce155c2a8839f1f661954456839f113e18cc1f2448d8c3a342477243e58022008c45d8710873f0cac0088023220a44f44498891073e11441de88970266483a1cfd105112644f4008801f016e0644657417d82fa12341cf8fb312290e7e246817d02721f9c7d9815907ca131c1cf9105227a24dc277892306a64ac44408513831e4f82263cfb30dd63f2428389f3127e063c3498fb511010e7e09c83e51f66123409c84870fce0044011801f00320e7ca3180e7110222ec06181331a250e7e4b489650656155c2a485030a0a24dc30e85f10fc222040c791b5073e3782246c139098e123428185070ab6152481c88050d7d13c60c791b489df12fc1958011065a00641ff814b031e3a3c2779177081a245a277c407080221a2246c139098e14140be87e711fa12342028401121a44f447a448d82fa04e42638503120a117c27681590fce144c28389110daa141447e83970fea1fa48d188550fb21234486913d11ea1f942568758891b18cc463848d2249131e263817d027212fc3f3852f09e224142778451089a111c48688f50e5e23f2277c4c709e21f9c0be886701860064243801f01ce04e419584ef220a44f447a87e51a6513c645d813889df1c3c3f385570aa2243432a86331a71131e09c84bf090e1f9c00f801928c614bc07388bb07fe131c4ba8159027a13bc8828efd128e44d448d44ef8186004400f80b7195a24b2263d05d02710f9609d901a82fb05f409c8315090e1f9c2ab801f0a9200641f286571f66131c0738881287e030c209896909de24dc30e85f11a6d13be4408011003213bc21f892300fa3162277c1911a35131e32b85570a92131c49b844725164fcc46484ee898f1014263844d1176195c8d444c78746195c00885570046152446489690c3a22ec09985f11b010f96195801100323ecc4b29105227a265449b89231182020420082e300d61f6c4408451077a0e7c64f417d82720c5424387e7062205f426383e512ba2324a1f84470f1224ca1f2c315227a2654278845107ca23241de891f117e4cb44a444f1a27a441418a943f10fa24d4833891e898f05f409c84c70622004401184f108a20ef40998d7a89e322ec27c8946898f05f41888139090e1f9c00f801901ce131c0618d30898f0c44008801910f644f44ca807d10d2217c0358c9c82fb0c443f3817d098e44a43d393dd26da218c9798860898f1f9c1888139203604ec263831122b9133e28c832f08c6141c49244c78c6612fc195832f065a1dc43ba87dd10b63cdc38b848d0daa47741ff84050816232449a891f2086141463e838a87cb441425f90d7126904e609c83e51f66256a1f2c4f10daa04e42638909090e226c3f385130022008c9158159027a19c48c58131104a1d7c3b48c031e4e133c1f281768ce304e4243889b02b213c426389090fce19c453d891d096a462c476882521fa1d7c4a290a9112a3fdc4984671827a056438785570aa21954338919f02ed19c64a986eb0aae152406092c11bda236c30f88bd0be609fc74a44f18272131c484918312ad131e09c848711364c6c24383150329121e8158fcb206a121a261c36d0639121e7e5813912123fc409c902b10ee236c04e8011003e02d40088023231604c465c43b189fa265a1b6cae70f5504e6243902b02721f9c00885570aa21524263869f06da24cc20783b10caa24dc31984c309e223f43e387fd27d603049608ded0c42233490281c51172303c13f8303186624d2278c633081e0cac89487190ffa24b47ed913f12690ec63f38933081e1c7449a8c111fb50db609c8487098e3ecc3f3869f0aae154432a836d080613c488d87fd0ffe3c9c7cd813d02b205dc06092c102e223721b6c5570aa2))) (q (q (ReplayFast.packedGroup 6 0xa1404e8cea86e70dcc5d684390c6a24ac5c78ae109aa19040ac84ed1aee12fc03384b5125a24a4324904d232a1a0c06085c71df63f34552876d05c21b347cd8b2f0d4a1f6c67382b892570dcc5d6864922910dce1b98a7b171d0dce09e84b5081a019c1b9859f097e1b42493c63523062d923f1c63517663ecc8608bb88d2b1f8c1d346358d2a18d45dc46958d2a12262448bb68d2b42c431bd431165d18d649689290dc5122631a8489176518d67518a4906223eda244c4891dee2922244c4f3028e40ac909910b10da2eb406084111c361ff43ff93eb06e23f1431a863727524f0c900892712562bbc24492f30d2a2cba751cea3207f51bc4364ea39d4646045528ff785c63ace03294569d4740ac43682871d3b460455247cd85be3f845a346ed8c661b5427e85f1072e26f43e688430dd92e6625a806b17313866175809509d520168b188049c2f49d41e283bc9c1b3e7c3824dad9b5a01bc09140d181a20e647fb4173801a05ca6eecddd1d3a386415a8ea299a3334470682491c2d37766ee8e1f05663aca81ac60f227e010c87b9160a03f37cc6658db1103e378a80dd2cb22561c127fbc009002602f27edcf55223936b61978dac99233a2449ac9351ccd09ce6d5827283ff07fc70f8e15040a31fa0ffc1ff192207e464541ff83fe459a7e8c0c70e8e1e6a7e5ce6725e23a227dac32d065e0fd409c4faf85463d727c2c32d065e04e421e91468b63190c2d886849b3302446cc4f098ce23c227acc30324f9399634185910d0d1a9e28586db0d4e1c1a6d6c32d1b5a04e26d5c649027249aa6a8c159027a36ac0b5401d803a4992670c8a71f5e46ca49ac23b1a01006e49a801b19c208ec67f4ce19cca006e124823d19c1003600d800d0179305e60b8d508c1304d401086089e731184a254f09915e370c6d18e4f03e2413c6f74e4fa6e2370a707ce55048e39c26dfce0b1aaa38526d6c43d07ed307e60f8dac8c1343743044dad9c9e383a667cf45249933260e78ccf199236fa6ccc0330179333e0e78dac999308e46cc4671999e19c46cc82451991333e6c88f39197d24964928cce9c3b00dc92f912b0d95380e285897f1fba3c2265bd1431d2a1b2a658cd59049232c2499c9330476090c6b14933996608f465b4931926624c26ffcfdd203935ae8fd904f0d9530be0e98215185e044c0198f849aab08e411e8e3299bb08e41228ce4847f08fc70a4ccfa7a6333c1258dfe999f333c1208cdc987f385472a8c3984823a62617c21504e2044c3c44c1fa502380c11e8e1c982f353c11e8d5497db305c60f8bec985b35ac6ab4c1f983e091c61c82af187d307e61782af1859305e9318f59183e092460b4f59855e092c61c4f53826a359a79ecd511ac20abc6af4f378036003405a4f0d827a486211fce55047e33b2726ce99049633b2005c00b1c993b660488f889dab336c70a823b1c1500d601a81309ca3087c11c8e509b1b36346b982b51aad3a562be8f529d1f44dc8274e8b8b0e45d273dce9b1cbe08e411e823b1c3e3ac482a8cf69cbb083c8274e59a13a0b62728cd590482358a727d27f1c9d353e6ad8d59048e353a71ec03f283d37366fc8247048a34326e3c3eb050a26ca6cac2eb1ee5193e327872096072aac55e85f1157d232e36f850d273d1e1642687278ece05a238acd951b9a0abc6e345d18a1212ec80e4515827a41248049153100203ac8c744898ad61e121d3c3110e2a1b0436184890daa1454280815911620c6c58194470eda3f1439388cb0ba215ac12483a70f092c0e0ac8b02995f107c2f88cae9c6b02748634e1183163f22703c4bf1901017637282fc800f05a40b6814d004e05740ad806500ba001a6f0ccf11c3208fc72c4ddd855e0ac471a4da5828e3d3a6c0cad50d9535f6280901e9af74a3c3b090449aef10e40a546599e1a405a2fcc6590bf1354e2b6802f0669352e32c911098ab352c07a80fd18a9352e63480f31a2d34e62b482031dd530662a18c189a6f142483d4d358976129a699c13922d21952698c58304b23d4a587c23d01e222dc58782929a2713d49fa8168995f132c26690fb07692826504884c8dc31b846574d0f896e475a684c0092265124e170849298670b246194d05895643f2674d3550c3920e6005883899c7166c16d4cd780ce427a656c4bb1959333634d8faa995f40143904cad993e1acc3644c6198c21b32655c49b18c2427264fc57b0af2407264ec4bf207231862bc86d098b3501c0c84c339e86161c9f44c1180824b8a0a2c5830289300e9a6862297cf0d8416c4b0386224a1c38a4ae7893e0b5256cc6ff207d2b5e1248c4493e7137c23084d315a63cc41bf83da934307c488e42218eee1e2c110473d8e7a02924c9c4950da125d6230849d092a0e3c1c883c515a525a6230846726dd25962c386ce92bb15a40f5858d0b4d255e2c88956919b0da4466495788ca118c2bb91709293011c078806c928f00ec83c491d8dfe24724a2c49525a124fe2c7923f127b38f431c4937846e08f46708f53196124d67428ce904863942499d33f24f608ec72e4931a67e39ea492c925048a092411d8e06924b247c66b823919c5247e11e8247199924762bf8d068917122c3fe491b89aa0fd21d5c3ab1a0a3b3c1d68ed28757246c76d83ab1a19246e1d483af1a15246620c8c9e922f35b46a982b51aed) (ReplayFast.packedGroup 6 0x130a337c66f132f0c4427c466f8daa51bc27d8469095e3f544cb866f026a27d41448d668cdf1b54a3784bf09f60a749798fd31efe43e409d84c305c622bc74285f30876035c795866e9d0b1b5445789fd0be618cc3374997a8de4bfc0da8a210be2265c7428a230456035c9674ea59fde51bc7d984fb1d4a29ac257815902da4a5c3b18b5120764bfc835d0af05c62af2752cfb31d4a3fba003c5f1000d419e18a81d3198e18b47fc943302860c3c17292cf0196471c037938ca02b188c27d846902da1d8c81d908b05c622bc5818aab1a92028c9a94eb58ec60b8c9bb4ea5a8de41741b64e85862a0c3c3118e851d4a0c5c75a41b58c5a0aa46638143286607640e992ff0a0a111c04b87e322fe01bc10d821515aa06d44bf839b07ad0db62579297145a4bfc9798fd3140e286c09d82e306da4cca56ecadd10dd40161718a049fdf40ac18a81951bbf377c6e84ef5813e513c77a4fed8c3248ca75bceb7062e3a9a7e1d0eb202a430a7ccc5051f1710b487f4ddf9b860c5c6ef4f298066505405b4eff84c24ba4132437986f20d8277dc65302724012751c28725f24a5c5434989851a0a244c440d581aa4e8a337c4af0de6452c4258693105e43bc3374b9988162e6244bc387112d3a7622386c49d1f29a494b8a2880bb3e6c0b681570e420a742a0826b00b938f62f8866e9c37210c3794dc18be2429446e4d1d85be4d8a64ec2491b1131669798a12981b31647944bc381ca472c77f486190c24abc97b4affa5e62c12391d2f30e450cfe19f8f6687e70fcc296cfef09d23ec21f9c147087e14b47d8872109d20fcc7c54adda10a4cca564c5f507d518d678b8dc10ac106260c4918b1fe204d443686350306027c05d8cb88ee326b42fa8bd481ff1dc43a780fe831319040c4492d85c2237a0c4d18303110c8e2f8841f0fb9062631a832303063ee40c4886d0eba0c8c90986351f720624436818317a22f0c20387dd0bee24b2494c4e509ce0bda191caff0646517c52f432395fe3ecc82487ff1f360c8c3e286d5026a18d40c18bb909fe24a45648a25060208ac0ac8adc864718d40c18aff20921ffc5dc831525e60ae41914bb99f8a3e6ca304aff94b605645e8863503063ecc5e986d5269624b67f88afe8e97135427287068d7f064c6ed46358c6a4a2431a91050c6a141435f942b06061b7c38483150572063c436809d15c20f2c68046bf8c6a462c25f8efd0d9a318436886bf11a6153c31685cc8e4f164436846358c6a46c41918635925a062443683a308da1d2c7e18bd10a023ecc5e986d5231604d45a086351af21a4c18086f115fe213404e8726925b0e8c236874b1f86296c0ac8bd10a0202145e986d5231604d45a088250c6a1da43498c0c8e970e8c2368bcf1f662f4c3a5892d1fc204d45a08d6d05c22ee2496c3a308da2f3c7d98bd30e9624b44ec474b86060bfc1808bd1026a2bfc36a886f1ace2134142876710da20940c4815914b51b8e34383d51c7a0f6a2a9c4bf0dc6327400b8553034a003c0d186d10b9a01f410a46f790de4c8c37b410582d21d2c0824ceb8a0221bc83a933497734604557416789ae13941eb409781520e740b380cb012d2ede2ff942691970c244654bb58d2635f24b2c57d12c9217e99b8f4310bd2ece0cb8dda96cb0ff409c4add9f363f140b786f301324b1228ac0b326bd11b62368521211e11b45b285210306065428a8add1f6641245bf88090f6215040e992f315662ecc5824add95ba37445da90c105c64bfc4ff4bb5a0921ffc7e28b7d16f61b54437937e95bb412440487b10ffe3f1456e90c114be43c4349913725e627fc5098bb385c64bba56ed0490ffe3f147cd84b309ea2df451a86d5027a056480480c125e62b740648b6f0fb629ec379816f10da2d64124844928851456290846d032a2d9425981350a2a3ecc5d6cb7f14c22d1c5ec82df10192d96290908f16ca2e3e35890b496cb14840ca871d026a14545bf8db9168d145628a90c1165f36e45124515a092200481d84b3146a04f480491530a2a053c060809903ee21b2577c40f27d52a9617080069257181c117826488db460c495919b1f72062443683150966460423693290ffe3e6c19083011493122415c446d896613d45a28ab105c211b2495c18312561484496d433053a0b4c17f82f306464bcc11a81df04d6064c16693a502723ffa495c183230604d482487ff1f8a3e6c27a8fb30f8a24a45a28a250daa056419083010de605bc56485e90be6092c04c809d04922d0c436930112fe3852494d0490ffe3e6c7e284f506420c0446889288f8b2f643e28a609253429452f8a130de24e74349863514b91f8e0548f988c6f129488546359af20c043658e8f1b19122604e816883071224193818309132d9431b87e314923ecc5dc874d0911060e190863510da060c18080bb15de0274676827d1d3a064a31ac183176613d40c49059149111b603287ca8307060c31a8b6486e7418c3d5903b00ce05320c1c373149206340c18fed0a69060e2368373149206340c180d301ca115c7f68f2888db0dcc524846d232621b2236c373149211b40c68ea316c911b62368b8f01d2500c03381e318ea514c8598ccb1bc602744028d9d006e249e8988d1c86e70dcc436863516ca19060c7832686e70dcc31a8b65124e3fc45da80e9176e2bbc31180bb0be6)) (q (ReplayFast.packedGroup 6 0xc667eb8757063121064208c9f0d9d263623093551e7d1c0e23e86af0a16118428f81630dbe263438387030612176c81a8478931f41243ff8f9b131d271e1fb8138932f106c6e0427b84f62ee49b5498fa1263bca4c6c51f02c61b7ca3349858b8a4cba138c1a5034e09c23c2c1470f0925ae22193c892c750cc80346958bb6187a266c4fb132d0c6e1889447063603b4146869527750ca6248905685070b7c14193330c66133419447af8506359a27cc139238d04ee89382ca80b70b9416a405780b6015c2348315027644240ca87af236104ee02d80571f66258c4c284f921923bc4400903b1f821a4c87b813b200a2914502806b029904ee27d8ef10ffe16b43ac8fc51f3640449e181690bd20ebc04c8fc10d2643dc27d8ef10ffe16b43ac8331100240ec18a8521032a04ec17189fb260225aa09dc4690a2234fc09d8fd3026925ae4fa896b13f23f4c09d905689f33ecc02d805712c6261427c84bf220a29ec3668693131a0c44670498d914e1fa442490f1148a28149968a4e89f3263418884f9197a0b8c55b498d862a06542348a651402026c1718d3f0d26481c87b8a41241201ac6354985931a26148cb8a6d140e40441718a2d0a2204ec7e9498d897e441453d86cd0d263eac5038a51265a291a4c2c4fb1572299c1718159095e42fa4b1c05b08d2171c89b917311bf0b04316486b813e01a2398c2411a1919666d5832f234204e2243c0a313a504161258cc080af016c3fc805711920ffc28390d90dd6464c882851f08d21b7c24390b102c6055409a899501064a8c08280a312c5041632c939b013a04140338065153919664e389a9130a06ac0358c5a80d319640b4405780b61fe47d9806914f611a47f08135132a464c88280570d26229c3f787e90e621da442490f111be26344358169013e27324c6ca89265a2ca246fc98f1552275416f88de90d74cb4567898c80af12fc83f81470a3e30142538057242621aa4c7ca810c5e26a2034c9951fc2464c88290390d26229c3f7876914f601a2462cf8305f901a60348999139e4cb44c7406995560b8c5e08aab172a275c59b806911891d2625f90f48a47171426085228c57026498043bb8ffe3e6c3154375877602ea1a3c41f23fd0c5e35486b10a1a2b6c30a85b70d9d016e02d8a8711920ffc7e48507097e0c5c7d98469062a1d2409a8ae70322303456e8e9d0876046463183471afe43245218a4d14aa0da41ba4ae79c2211a409a83151ba6359c8c0881a95bb29ac7528b50950f1d242348135062a24ec3fcc315211d1d263fc805a8203104c080863327d61d224b1ccb9180a257e9c880ba8ff311a45c747a18336370a3c2c2d505b20a7c0ee94748efb28b416e8a068e570b8c6da46f58a1a408a18bc05b08d20c5c85881351ace11a409a86eb0506055434bc3091af10c5e2348315062e1bd40cd86968deb40ac18a819508d21a5e5c781351a790c5e23483150d2e066c18b469788d20c548158195062f1a5c09a8d43062e34fa34bc3071ff118be1438ff686db43b404d41b59fda0f641ed833d222d04fe98b930c80b718bc0da8fb300b604fc5f0836d169e3a945348147198e2d3c16f84af13da2aec7518eb286db13ec7f0940b14d104fe7d981b50c5e016c234813f06da1a5c369c135051a359a34bc1b50c5e3ecc02d813f06da13ec7f0940b0d164bfc502436d895e0db44d982df1d4a25ec8c09213256a276c194831d0c66133624887a70f523f8c7cd90a50e250db627d8fe1281625ea09fc46913e23ad483f8fe1018204d45a98ef517820b7c146945928ae019c5d5843f1add016e02d813f0daa13ec257940b11d20db42668e8f028e331c2578ea31fee2a1a266c4fb28163f84742436d92f23f844d8413f8daa11a409f828d0d16130c7a9829d25e618b4457413f8daa23a427d940b06da25bc8c09213130226ac14482e30c6604fa1b6cfe1053a4bcc316896d12d601861718adc80b713ec1b689ef12c6257c257869716a21a6c0d782df21fa1fbc3f488c5099a1e843b4805b1092019403082bb02d21df437a809d0ce91a5e25784fb1fc20a74535815902da1d8c316903b20d506de7bb862d03a606dc469436d88d212bc94b8697051a0db49798f52813713ec04d436d895e4a5c34b828d1fee11a418a836d026a0c3c5458afb1a810db618a8fe103220a7425792970d2e0a347fb851906da18b47e98ae702b204f44578143202a02742618d3d0a0a32fc3698f248d2f12bc27d89b51fc20a744be815902da1d8c316903b131e0b8c857468b85c6019486890628cdf02ac05988271e9d130e04e878510dd04fe18e84c30f4e12447f1912481373fd47af88a680b71cc43b4816d02d205740ad809b0e5604fc02d814e8c5f06d418a819b1bbd18ae6a281571de515c63668f6b0da106d63378fef28de3ecc75a90c91f663fbca37866f1d6a21f4534946f036a40145028289114a228427d831d0f4e1ea43d58fe31f3616b481d90a502da05a43ac88a7211605740ad802f0ae204ec248813f1fa61c4c515862b0c5e1a5c3fc41b5a8de13ec97f8cc7036a28ac09d8a4f05be1a2c7df8f3514893ad627d8a6d095e3a945a9815925fe2afc75a816c9d4b05642578fc2932f3e9c80b466f9fde21f4752866f132e51bc2578e851d1d1fb63f690009d0b4bfc9798fd31406285c09d82e304f6) (ReplayFast.packedGroup 6 0x9d2264c66d023a20b426488448907167404a8315032a120c3fc888711ba2486860813d28e22d4a46ecef7027a4124a38880916a223cc3d8906712022a2a443c887277e28aa443c4f5096641243fe87ff21523e6c4438a2905be51c441287cb02d2123c26580590132046c1f480d714a9221e82488090f621ffc7e28f9b0ffa3f8c85484b309ea240444382df28e220943e590a502d20c7424784910996016437980990cba049408d83e91bea44941f88a58910f221c83389f48ff30c540ca87d9027a1fe45ef8b4b062228623fcc7f9129a25441d38bdc8ff305649928fb7104a0c447cd895b20ce1ea416e8ab88fb30c540ca93bf144d1eb635186b30c971eb438f4483888a167402b80950906517c32547ada8663bea325c483062a0654325818514d2412440487b11202419c502464f8dca1c7c32981390976142481787f88c9713d418a81950c9628a416f9471096641243e5848f0ffa1ffc02c90a91f361c844128169099602641f492eb14a9192e18a81950e42194c09c906712c61c8432981390c9e1b9428e87750fb1120e3d68315032a120c5ed893912aa0564390900720ce1dd455b87f91202224c86244838a021eb40ac8315032a1c84314864b1692253c4a982df101a20948718483096a1d7c98a805917423c9c8549007204a3f345dd80c1259a231a325c64b0d461acca19868a919f0b7c25a880c8c971dd439081590ca604e483387f90c9521fe43f90b71049192e390864b0c52140425d86cf0b3e4ebc0b687651f3620bc3d4887f0be238f44678dce90ff2cc416e8aa68ff31b94429902900424cc23d6ca63113622643909007062a06543ba87210c52226c532889920ce1a2c3298a0110a6294c4808289149610143d685f123c51f6627a84b320921ffc4048f9b0f62424c4cb890120d22a0c4fd4785a5321a2e77d87208b3b3e44222c09500ae11142ce868b0ee30c540ca8fb30e561d5e86086d3168d1cae09a8b2e8d1725044a18bd114b6195c1d38fb317a5167602b8445012a167423684f50d161cac20d8d468e572d0c369c13d28e11a2e2368a5f14ba18de20d85f10966412446e93670ffd167602b8095088a166e5a08315032a04d46dc4445812a015c22286571f66166c2ce8a5f21822f622cec46d0b3a3bdc82487ff17722bfa2cec46d20921ffc5dc8c588b37296c5e8894312822f4c1d3c159074e0c447f9444580ae025418a8281088a11b2206c3a30c461032222c3a325e6188c0ca840d9be61dc44d683ea85032f3c18a8195053a18b49798aaf21f21caa04ac05720561fe404a87031192141c375851f02c61b7c6e9886d02aa02741408ced186a257a04ac057205602543fc43a188c22c2206cc14705ae1adc3c2812f20890256206850308c212fc28f809515c241b421c814717cd02562068fe1028e0b5c83f88bb0a0611840b184bf0a3e0c54909918101b210ac4c68445225e443c78b8a7909d60c3c04a83a10b360bf42aa82a71866369478a8262888b118425f8be68857484c0a38461097e147c77e8be687db35f43aa41518daa0fb49f587d90ea62a040a88491228910362068fe1132a29ec09a8083130e318a206c86d085610340c1859d088a3f8409a942f16851036436840d0b3b16745ea440d90da103421f859d1fc204d45a182df28b235ba2cecfe10da51036206842d0732039431b83f6881b1404436859d17362f14033840d06a63f8483f8b4301820b7c871814d0996457c3a9459d90da0a347f0859d164a460416f898728ad1676033828d28ae1a2c16f8756885710ac7f0859d1f6621fc281906d139e248417182df132a2a2a490c9210299273e0328067132a2a8a490d1050eaa40ec7cd87ab02d20c7404f899528e521fe7d9887f17c22d4c14682df063a515c3d480671f362eac0b48efd013e2f0243fcfb30a3e248443f82df139e274c5df809f028e41fc0b48f6d257e03043af8351179a42a498249d38a020a3434587f7063a2aac3d48bb51eed273e4e78bbf1752027c66b49cf8a020a343fb945700ce2e52490cfb30a0622ec25f8efd08c2214c4e7850102c6147c490896117522d440a3907f00ce51641ae80c1029a438c5e68753099642a4866492190a611840b1851f051a1a2c18e94570f52019c6be892115461a4c0a3835d13a5273e0b1851f05be23c4566487f8a022d443fb8b368b3b3ecc4f885030b3a4414570906d13ae0ffc21c89cf13ba0e5c83f8cad018235ec56790cc8b3b3ecc7f089b513e2140c0b184bf0a3e27bc43f89d7131a17c42ce4acf976a1f622cec2df1d61166e281912f117611840b18fb3097e147c8228d0f23b2049c17e8bc313f23c5c2c983590b36167243fcfb310fe140c45d846102c612fc28f88531dfa2b360a387cd86ba2f9a215cfb317b21f347f08b47026a21b4a2c842b17ae44140c18d83013e112c65c8b9f28a62b32215d4590a0212fc3fb828d0d16418c0c1837328ae2acc3d387a90f5a14145cf80590b9642a47cd874f105e10ac21f8391104a05a45e383510996434a554c4bb0d6e5132543c163150d2a76259904928b20b7c4048d130f961ec4a1e4a87a0d23d3a542c59b15071184429850914173c5c505498588822612540c4cb118527e678c8597094d0d7683d835d1e2d1fde04f8caf0fed275616f82e31509274e25d84611eee2f9a3abd1811505))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa0c34986b71f2a28a44268849109e0b7c3ad879d0f62053415b82bb063a0a6c0fd862d14050a0e00386eb113e227428184bf0a3241149478043062e28a468791d925360b7c093921d14063d0c16d81df0eea2a0c526898d04f6285c11582fd1e2e0d04521806b029a1d5498e8f9b26f9001e00383170a060c540db86af14563f641de8c0d20ee06441ff843b088e04445228a6d14ae293c25a863305060d4c27f8155063208ac48092cf140906de25f8315208a4a3c02181b6888b3c5c2148560800f140c6568315181a3f640c883bd088e35ec3498317023241dc00390f1109a1d9c7bc81110a021bac45d90930a0612fc28c898d088a144473e8eb105124fe2222c4bf0da21a8c281851903a61f9c10a8ad5107619b47ee4007945a294400382df0be2074c75882151d4e34c46b9443d83a6086c663917f255a032c89881910702189a1d3c14925b204c2003ca2d05be22a44558501140e1df43d487ab1f363f1481d90a50de64e7400343738eea15049d381df1ece103218dcf6715050c663d387a921523e6c41f43178d6e4114097928f097e0c540dbc1b71fb10a1e28184bf1e3e06de63383bd03223a747a0406182a612fc04a805700c242c42838315050230340db871d281605645a38b9f027a0b7c80c41b7826a29743d78d790612284a030c057012a054c030815920ee06dc7db813d091e3e5c5a282e325fe2ac20dbc159062a0c445ec8bd7050e2d1c3e28bad05be3e6c25a87a9173e0b749998ab3036e2c12143c50125fe2acc862890080c3297452f8061026a50bc5124061a0ee298436a92f325fe284c03089fe850313b427f85330a5e43840c1417b8976142c357847d227e414484d832b008642440fb90f722a218220a9c153012a015c9e78287050205ec38e8756850f05ec18a81950e550a060bd8b4114b6056438e8bd30622123a0bdc6b1171e12ec285847d227e1b3c23d8c9f025e0a043588307053a05ec575428188fa04bc25d86b10d9e11ec89f913b0d620c1c14e90bb062d05ee358829d15b6232c165860522c2068c2da89e082a7025402b815305020c6c0bd83191f660e9c21e89211f663bdc1b98445050e2a2a1b9c44511e20dca21ec057012a054c14083a7063605ec18c843d145613d425982df0f961d7402c8067149e2614522443d812a015c0a9828102f60c647d9843c888b13d454e428785c60a1c8439048887b3e3c349894d11b90e9e18d817b1f6611140bd831908b625ea18cc17b06361dc20bdc31b0cae05ec21e8085074e124c5a58bdf062220c416f84c50631124e295850102b21dbc5a68493157114ae7c78693116225641b943a793d621c443a83a713d110f60bd831b12ee22641b9862f14010dce7c785c703a64ecc35186b31b564a720bdc86d14b62f440bd808517a50c6e18d83731f22056421e437386363ecc7c8837289070194635440d853a15040d2863486e721b42368a5f14c210743ea85f718b10c6e1b9831b1f222f4218dc085081a3e44280894312820c6c5e9440d9f2221b21b9cf9114b50a0604a815300ae0a041b98315032e103424189211dee111457986d316a11116369844489070c540cb848314d22bcc4bd44838906116e27a917b189d1036a2f84f5090610345158a6912f60b7c9ef440d881a1b9427a845b189e1d74349864f1499116e390862909760a344708427100620bc339859f0f5a1b3a206c9790c6e25cc27a8c4f0d26193a1b9c095062a054c0cb8373081a116c98d8bde88b7116c0bd8af317b9116e98d89ea881b0c540cb8a6315e625da1b9c2810dca015c04a81530b360c540cb840d06e62f6c49c8955051a1c7c32990071796116c2098dba86e7015c04a815305020dcc206859b02b21c84314859d16924c54a2c88250a561d7a2cec5010fee1c84329813912c612ec3ba864f10fe24bc6fd868a881b015c04a815305020dcc2cd89e710e627a44d7887702b21c8416f880d104a12d47cd89cb0f52401c18e8f7713110dce2cd8a63144e25dc53285010fee292c14682df063a0dcc3d48a4123d635f2140c09502a6015c1408315032e3e446ed846d060a103221ec43d10d9120e52f84f510da11b43fb8a5c8503015c04a8f91050111164da8ef7136510f6571846c82a7025402b8445090616740a943e9827210f47da41f789761acc2dc41859b563d920a9c085062a06540c283e90fb243043ec813d096613d40ac93db201251c43ff880101822a2c7cd903b05c605bc0a9809903ed1f663ec876f862246cc3b7903b13aa38145a588311a3a053444984b500b226145d147d982b22d345ef8ab905be140441290e30ebe01640358f27174a42b47e643e99f1e1a4c1f490c1027a51c4479906687d305641f488b106222d2c247c13d28750fa64ad9066830b0c540ca81850fb213d41f48a2b200a12cc82494710f961ff43ff848f00b242a47cd92a502da05a44228a5687d30fa4288c2e305be27d21f4d0490ffe13d47cd87fd215212cc2889471104a1f2c0b4848f0996016404c812507d210f42278a3f00d627f2288d0490ffe3e6c3fe90a9096613d43e5816d02d2144402c84cb0132123c95283e9144506160428315032a3e3c349888711ba25340c29066929b28249d448dd89ea313c5364887862a065444d9066908b132c9bd482da33205a23fcc50927aa3fb47ee466d845e) (ReplayFast.packedGroup 6 0x94850911887cf10b40039105170e14140a380e9121e244425f851916be019c2128c5f17fa31cc1f346ef800e44145c38505028e12fc28c8b75082618cc378843f0ddd1bc60038b8716ea18cc2098b5f20fe03049f587c123022e6454c46ed8d3a1b54474903f0d3a1b544748501000e1bb40c187f7013e2dec0b489950ec62a4c81d892c8ddb1a7436a88e9026a12fc88285050dda10fc46c800716f6051c28c8b6f082618cc377cbfd1b16443c0b18f188ddb1b544748007220a2dec28280e9028e240c482813516b2019c212907f02a22dbc21680e118be2ff41f3c07d0dde1864890415186a60f9a0a6c007019205340a883eda8de270a0a8c1471e420d44281869d000e05445b5809f02d21d7c8548361257e2dd420388c70c6641b45c34361800e2dac04f80e916be0b5e2dc859d25e905460a38007121e22ec23084bf0a32214c3768007220a2e1c42980e9028e243c45d850308c21a745af80670dde05443198b7482a344140a3850308c212fc28c816313f21b820a6c5030d3a001c064814702a20b5c0a683611e464afc4dc86e713750d8625f836128de001c90989ba829b140c003814d1e4641b44e0414d800e0534a3789c0829b140c0039193132a32b44db89831af60b84035869307da053216bc1471176118425f8519000e4c64429886505ae1bb6887843f204a1a8c38d42d7800e4c644328853028e22ec2818461097e0d8437789ba82a3051c79086d50a02001c06486ed05ae1bc43fb871f257e2d8c319841306a21a94242800720fe49dc06081d302a20b84547471f8a021fdc0a38f2106a2001c5aa83e724262d8a378c0e906a214040038b6920c2027c3e181690eca1da43e9884f0de21a4c94783310fbe2dcc1ab8b5d11c612d480142d7828e22ec23084bf0a32214c16b910f087e40947c686a300421c6e7f6856107364d0a377c4bf0a32058c1ae4361828e118428c83e106c249da1f3c4250c661a942489057012b1d4c3aa90a91f3602541f346a58daa451438984cb1186215216bc14711760b5c35246ed8a02140c0039105132a41b46568d7b0d2635f43788755109a1d9c0b4809f11ee23ec5528a8e8dcf101437646e19b1636bc652469d800e2e2c34e8b7f0da712bc94b469d800e2e2c003869d28de271234ec501000e2454489869d17121fdc5b68efd0d4b214c0a3850308c212fc28c81630f991a760748503000e44144ca8f1f15c22db483690e5013e16744e78c528d1735e46d78c9a8ce70aa4235466da79e276232ccb1d0d362dea327c09f151d18fe184822b236e3c0c15486171dfe436a31dc23711aa307c7b980ba8c73041c04691a70429121e04e84868c6f02ec28491f48c6b4584133462f8daa21ba313c63315dd182627d84ff03050d2676783491a1518165998819167517e636f8d0119b61bfc68682411c3233922f7cf8705f116e66d788be8b3b12dc2818f15016e20e442b459b8b1e18e22a8cfb5239d14ae2b285f88a23092448f44fd8212453a23fc1c108fd054e196815284a3094476c44ed805234e2262c3af1aa5124e3739114820f041c3c440bf84a602fa247c4fb0eb111ee01588bc887b15a445c440d807e1a721dbc63f0c76191409c856086e713f41db43439b661c121a0c58b1a950c7628087da86372b947bd80f116190c66048900c858f3e341639024862f36ac9c7818485c73c5c935932a85bb479c12f42db8dce4cea15dc503096e146423091d91a1e1dd41a1816502860ade6718444853725fc9854289904e2a1a140c12f0aa109ee78a8e171e6e04c20dbc1d3062e45fa0bcc0e50c9210e48e641619e2a479c13141538a92156c32c409589962092030c32d065e2d9202bc6e11f61001e02b809502a6001c18a84bf0f7a44140c190cb2212202c0308161062229ec366869311622ac45ce813d23660b8c86f41619016136426b8a5f13fe0b8c13d8a130d9a1a4c87888490f3a4acc1158a2526820bf2030c4bf10160c5486584d70e3613643de828122122984559815905c61b343498061168e058414d88c520e5018625f894b0d6a1a947ba840c800f02540a98061000e05e40db86930d6e1abc15b8159062222c414442b7a0ee06dc35786b70d26001c0ac831517c225845a88501104a0b7c3b18f9b21c61e743d481d905762af40fd831c8513123c5a742838d9e327c1b94179812a054c03082b705061abc35b800705b60b74188815906320a2409e81788633123c54442dd862a0b7218bcde523ce085216ed43303b10b6e35b90770d5e2d4c16f8007027a259c281831503b22afc14490a3096a30345d54287a08a4a3c0218286856f02540a98061050650cc35b9077000e1a4c4588159062a076415b82db1f1a0b746be87a885bb240454588cf15450b6e28086eb02da35f43b487a9109e1bbc2f782da856f1adc37585030d460c540ec8c3320ee001c34988b10a0205640b68769109e1bbc2f785e90be61adc41c88bb074e140c25f83151e2a0ada16dcb0305ba2cda15bcfd9077a0644223931d15ed076635186b71176140c25f851903a6076415b927505b60c5c21e8fdd042d0c5e2db831b22750b6e0e98503097e37940228214856f331c0a181d30d6e140c25f81311bca4e4a141d03902a5001e0038503062a0a0c5348fc9119211f489f8c0d195a0644223876085071404003907714d6)) (q (ReplayFast.packedGroup 6 0x4f40ac817516162b440aa86d3104a06243af87630a064f94793903b13463f3482b8afd261a2bb20abcf931f9902ce0ac86d3104a02cc0c44095812a0c841808094815747640db91d6812b00d40ba8007012a02ac0ca8b1b03822e0c0ab8035012a02ac0038b1b03822e0c0ba81950a1612ec89f86af23b2475c0a1921d1e860c246e241c182b2001c369882516f202ce3b4884f22f643c2055c175000e07040558b1f0a0e3f24464910902a230340c8843b163a2c645898447162e1cbc58a40ab800e070447288e7027a056428b85010daa076458c845f095e05b43af87630ed21fcc81d87e9109e0e540a7848f0de60cc41d285e9162a14141ee83d5016602c4055843f22fe05320ecc6d50a02001c0e088e511ce05640ba87bd163a05b43b4884f21e21bcc34985f105762c520e0c1c1026a076434b813d02b2001c5be90c30ebe1d8c793903b04563f3484580c105c24b3c54c41d9827a056400386d50da620943af8f271fc608ac7e680c1259e4b04549862905c21c4c2429082838305640ba82870a0612fc16b81c102a2001c4878503097e076454c82dd09fe3a745b542dd85c2001c871806b181a2d7a16bc151000e243c45d850308c212fc28c89c305ae409c68791d905761dd40a1812906c244bc15b42d78322054400389c3121e140c25f851903b22a641d082e109050a1e28184bf02b220943b4884f21e21a4c0e0cd0f23b206de0a182d482bb08ac9b492cf03be18fa04ac03502ea001c5c280951716141c7e488c92212054460681910876111c5c48b7f16c22ddc3978b6c812b001c590813d02b205d4412875f1e4e3f34060809505c24c9c54d4095800e1b4c5bf8503210612d46068b60806b00d404a815b860619b20abc1350612350204ac095006905463578286829b039c4c1806b136d039e03380651519025600380c9061219b202fc6af026900d602f8095006a039c190413fa4262ce2075cf170bdd039e1808aca806b017c04a80e707d629940a382d506020c7c4f4803505c2460455b40e780be02540738a1514ce03ac4bb86d511d2062425d889b11320c0409f8a010456475496780cb036d04fe180889b1132001c1708d6d1cf23aa4684831304561e8c1798e5b0f1a0a9c0d08e9719e503ae07481931055039e07380eb027e51944ce413f81d2235c46d86d511d2062425d851f0a02058c0a3907f0ce60b6402a80cd01762bc43fb809f160e202c1908cb9115e070491381fe81d703ac07340359ada04ac01a40eb8daa23a40c484bb028e3ef416a82a701d500d66b68e79026200d401d8c8d01ee33ca075c30126b6058c7fe8da50456135c78a82dc81cf3fc458540cd88c22a1204ac095019a28ac516806312de063c9f291b080c7140425f806314521fdc5108efd1c0e1b1450f8a2307fe12d403390390da21a4c2cf90f10f9241f2031d105144229ec50f806700c621ac0c440cd812a12fc06680e712f6063c9f28513236a410c0a5818914d22914527843b0e5e295a073c8a1114a29b425f80e901d629a40738efd149e027c20f81690ebe1d943e9814d14ae10cc1ab813f23de342a0a6d0a9083e027c27f80070c660e5c82d89bd118e0ed436b83550bda4672073c0eb14d203a453684bf0a32291407380670a0a381c3458a570c661b8481c8c610da2341c2c88f190ae20b9c31640eba20a29ec073ca4f013e03a4522886b00ce0624070c5b90b3a314a066c095019a1b54474818927ca03847f8896c81c314040708ff1142e1fdc5078efd1c0e28340a88a1081c31b54474818927ca140c882906d0b7216740708a0d24e64bd2070c6d511d206249f291050a0641b42ce85b9077a10e406d88391a12039c1808d2f0d1603ac68040db9ace318c07b8cb8819b286c066830113b1033628093e512fa033453587f714a23bf4523806706021a2a066c97d0a0644148368a51148e16e42ce839e812b06347ec91b080c74f944b784b714de28842dc859d219d017e003805f146e001c031902b137d018e074942880bf001c06480db143a28ec51e86d511d228d4070897100be28c43de8a390dce28cc21d83bc80bf001c50e805f1dfa28ba02fc0070daa23a451a80e112e2441451c8853088e02c428184610a02222c44784bf0a32017c51983991f160f5c2f483450de621343b3882502ae0d7425280cc80bf12d436a8501000e2234444863308160d4c35284910d821b0c04a814f00b2018c02f811f01820dc43af8843104a43c4379815b02ba1a642f540e1800e1b544748a350a0603a40c88f1e81b712fc00380c901b62c7c59085010daa03844d2817f0316410c8c98b17162a2c7420286330be226f470d40e1800e2c7c28080e1162a1fdc58e814d1632026c43586930e922c4a0a6c007162a027c074850320da0b5c58940e1800e2c8458f9105163a10ac09a8b1901361a4c0708f7714fe0a2c6b340e1800e2c7c2158135028e441458e850501d2239447384bf0a322c4c033842502c641fc060814d162e10b40708c5f17fa01f4890861906b9053621286d50c660dc43fa87530651036e00380c9029a1bb41f6814d000e03243768b7d01b62dac04f886b02d22d7c3b187650fd21d3c45386931eee1d2454c8b87051601941a340db800e03240a686ed0d3a051c4878911026a12fc28286ef085a0e644cd83e71f523c1423380db01c2) (ReplayFast.packedGroup 6 0x15947448667007a023408580b9049a399c2e983a11c8609bc765867f2486162c22c881307c2082a1d0c58d0b4e1fec113439f84da3b2a1b9c10f00fd0dc60fc8ea686c300dc02691e9042601fa1aec591042643ca1aac23709d90d1e1028ea686533b0c764868707520ca21a2c58122990ca62d48ebc85eb04246ed42bb822e376a13dc0991d92099c1d7827a856f0eb41d78ec307023af214dc26d1a5d07660ec8ec684f73ccc75e419f833e326a125cecb1c86173c49f41d99342390a0e0d4011d8d06de5c88b97082e2eba066c0cd17b62b245de41ad8cce1594a4240cd819a2c1c2f88af0827f151c2aa861e812b001c27f850116d500d660b8e511a9d00860038035046e018c08086eb189a312c0d6813f036e04d4684802108d2142c0938b1b11da0254818803b07461f8c80d929b025638a474f8f5907a23dcc75e86f900621a2476641b780c635e20d6c10100c600d411b8d79012a00ec098901b0256402a04ac2371a0202548258c78812b08dc7648705049602520d5cf7716b505b66db8cc1048a364a082cdd7020a364a080c063064204020aac06719360546019853e820305440318035000e2c6c08089d9024f08dc14d8126820304046bc415180c6312c6268035046e35e409a815509763a240a88e2918f2091c818803b1d921424429929b0d29055609f80e9006a018c6bc8135046e195c74484bb02a238a463c81ad048e40c476483a30a1211241e883c11d86376c75e8c7d05ea326a0a8c135046e25fc8a18041203a04c494d84d725b504fe01a80631af204fc41c8135046e447c680848710a64f1c63c413f907204d411b829b024e447c63c4127896e140c1de8fd91d3a114408b81c0820308dc09a829b1c520ef41ff84b71072001c88f8d01013a076412589c513863bf45378c811d9214046d789b7138226ec1e194010c660d4c26440cd8be617dc5dd4063806a001c066806306062c8458d8507024e04d458c84af09f6040450e8c0d02b204f4589816d099a35343b18b15032240ec3f48447029e123c1b38d82820308dc003907f28de04044d290d9013a2c4c65c8067020e318a093c23706061b7c2838519000e11847ec83bd096e0a6c35c8127181a064408b8e9d08762c5405181b6824f08dc18186df096e1ae414d888308c2141c28c800711ca239c0a3816328de0adc4d291f505ca476404e8cdb19ca1bfc3984101800e2c7483f946f018203944d28101162d018e0668035046e0c3c0318189026a12bc27d8127169a2d2c3f686931cb21b2c53a8e5d05ca355c6ae82391acd049e11b830f031213ec257883520721a4c7d58a2b0fda28b2031c035019a018c5a68b4b0a02049c513815909763fac3664127969623ac4768461046e0c3c28f814702c651943398127097642e45414127935e2cc42fb87dd080e04fa031c237061e20d41de84b727ca0ffca1990391176018c368869302b204f4093859f02a226cc36a90f12696212c4d4882f220a381c4d889ab0be6414a0a8c3bd1fb208dc04e815102aa140c882827b169e371c6764155966a345440c8ced167a371c21c8b4e82a302740ac86d505ba4d2c6758e310d261db415d916b166610e4596412782b24f945a989b5063a02743af81551e4e2cdc8b58e07167d018e5158a2d00c625ba066c127060600d40938151019a04d46b982e1031208dc3698ab7225a359c5d1832912fe38746bf8c6306d236142be8e5d05a6234c72c40cd88c200d4093815103560b8425d86cd0d2603341ae880b09761b34230823728660d541a28cb708ea0d1c3118ad90dd217741cd9261047e3b5427582af048a0b9c678435d956e280455c81591fc90d5625d86cd046e359c194897f08fe3a2c93c880b1972188c64e4329985a0ca46ab40cd89761b343518c610da21184a1982370a3e051c7de816328ca11ac16c90b905d2033472e85610c6e121c65c834708ea176a0d5c2371ae639f40d58cb71c3d0d1641c9031007622541d34151846e054409a84bf20721b4463088d3185a39741694151846e14642308503096e4f9414d8151077a0d1441c911f0da231841a3867d0c3e334c2ee82e71bc20abc76a4347846e24946e682e51d350d166ab8c2d1ace0ca611c82e51ab9054611b829b27ca118428c815105d20b9c172863a8357310411b8247048a08e47588cf71cbe40c41768d9482f707bc6fe4151896e08dc14d93e50a32387c73e8e7b048a0bb431b8cf6824f00d40a8908f032a46c401a8151046e0c3c003908f032a12ec23e86af0a1605ec70191d723b22e04093921d152a06ac13f8d9082a308dc18784bf1f9223240a893cf0d9a04d437f8d892302064408b8cb90492359a0a8c8c91f92141c36f823725460ca40c88151022e04d465c8d67048a355a194c2370a0e1b7c95188c90a32001c0b1946f0e0604d46028d5709d606ac1ba90371305070611b81c0863f151ca3f427b896e09ea189d1ad05bb512418e42d785ae17cc2fa8b6a85af2e1c2fb8b68850f2c541998b1283b3001c04e80a313710706607916526aa3cba0dbc5f91af5056e4b2917482ab17dc1b940b385ca18b204ad1431c5100d601a8095036e02cc565815902aa001c064813d20721a4c7d590f10312210c42693e51e4e1d9c4c8916b0ed62b1c7038ac48167001c06480b302b60faa059c007016603220dbc0070192))) (q (q (ReplayFast.packedGroup 6 0x12c68082490192099c132821304da326c697859f004e0a3c3cb873f279a0e8c13d404b9d923a2400086691d86197476580050b9617042db85c703c60a6c1098c9b0396012c697810b2349072e0cf87510bc610c42fa865480973a240038ec91cce4d142e9829880033a2400285b70b8e001c7218ec903c6243433a890b0002340412480c904ce09940d982131936167476585f90bc62e1c56a83730cb21232000c5cb000e171c5ae8e891c863b240f1804b000234bc1098c9b0396067c136810b1d963b0c2e784090acd072e0248e89000e072a14dc40d1d7a3a240038ec9000a078c7148247033a1de43cb828f1bb603a40cd41cba68a072c14840019d92390c744804b1a5e001c0f18e29048e0324130829b19362ec41d1826d1d9600041d2840d1d850a6e123800705360e7a025c00703c6012c15b8e290426326c07881cb052d0ade00382470ade0a443cc87970ef61ca44079223033a48ec64d8ebd0f7e0e8c64742259a5a08f468f420b9eaa4d720d6c2251eb5067e048824d234d03ce0798e8081f3166c6db404d800e2702002cec91c863a240cf80051d8e199c0f880f9035a00dc10588af065234041328393099234bc136804d1d960d8c15b834087273a240f88d011d92199c76180fb243e262c27d8d2e86533a2476381f1115e067c764866701f206b455a8565017209347618e670652174c1b183a08417390c0028ec701f23a240f88ec9035a08dc9a282491e5a340475e80b90ea23b0c1d18512835b3a240f88ec90cce001c7148247115e099c1d4829106c61e649508729134234ba07cce89193607c402481ad1d910016721819f1d123b2424880f91936001410586690cba3b0c2158eca8417001c1908a96800b03e464d8ec91d121a940cf8491115e38a4133820b1d860e1c08a840d1e523af41d1800484171a943348ab506520d8c1c1820b1d790ca63348aa1254210541c98d2e81f3067c74484911d921a94003832901f23b0c14d8ecb0ce60d8c1bf8ebd09de340407b85a70e761312277c0f91d86001c352849105363b2c339837f1d7a00ac2b68363009222bc1268e670ba60a6469783f1021611641d18335246e1ed214cc0f1245103e602484910d4a001c33480fd156a167414c8ecb0f3219cc07c882c86533b2474486a5092222bc0038e2904c213bc3bb87791e8a1e5c9ae8ecb04da491c697429b8cba16720cfce891d92195c14d8ec70d0e19fc2c6856503e21c942d28d2f10263d143c5819f0d8209b405c8e671622340214dce891d92001c2e286a5092222bc3618c9b0d7219ec76183291a0209941d6839305350ca67618e891d924a84697839307460ca2361c5c509221a9432b859d1d9619ec76180fd05321e643cb877b0e521ee440784ef08f638a475e8f3307461efc92440b988fe02e2360ce8903e23b240038e29048e22bc130826d1a5e3cec4d046b99d923a2435288af0cae001c3418ecb070e3d8c697804d254200dc13346a5846e09241238d01184e38a234ec03725851a6611b80b48b4f01242d3469789761304798469589ae1c32345c00716d11a260038a968ceb001c5c046738afa3d32336d2d5286d18fe31f8ebb06d6324a31fc36506ce325a10ec58d0ad216948e1821c8c77118469a46378b1a1692079c0f31a4517e60d385e31c1917d63298139034e367a2f7c1a3245d17b62a789d08bd71f9c36545b9904e061a2b5c56b192a03d462b459b8b3634622d3c02700d9167e07880f71951167679d935c8b3703c4636458b848e3b12000c58b103a20847a2877b033a19d472080012469162e2b7941086c30da41b0456b81fa03c469445678b1e24f4926453f834e3c5a295c5d30486272228bc8cd1d7903e61b187b90e6e131407c8ebd06fe3b0a0f4c575006207a4024836727da48d2289c58d0cd6159c1b285a7102620547a287b703a2000419a44fb821a376a276c26d1ccd1326076921e88ff3b2476384c9022a15947448667074613b472181f10b1a121c733824d08fd13b601b8051041a01ea264c2370e324d121b9c6a31f1d0136026837288570e1c215449183da3a9a243c5d3044f2fac11343938cd203d41c982931e961efa1d2c1e5048e15bca07881d10423d143bd9235000219d2002ce2900623b2474482470ade084472181e50cea1ddc3bf8f450f161cb4a088ecb074a399c92c800524710e96136923d1a5d084602882110749121607e83a307a221ec75e81e306ce1214763866b254e369a242c02b03c6083c721804900da1ccc39a8f450f6e0cd429c81d0890750449ae852b0ada15ac7218ec71d7a3b34107804506fe4b0c35b905e88ff3a2475b846b8642032222fc3c51d7a15b41d19411103a20847a2878b0f724d746d38e431d8e083c613824d0f66399a22ecf131af111561d78ebd06fe3cca215c67b06b90fb60888dda87cf19ac7ed43a98ad216344ae8813102a3d143bc81d100023baa1d3cc9b1d7a50041b0c02b0ace25248dd92428497078c01981152626399c1258ec7040e3a9a125c5d3022a0e1c1d2845d08aa4a8402886570cf60f846978e431d9622dc3d2859a81733a240198ec9022a4c4c733934504960d8c1c380b91d8e34bc33388b70f161e5475b829084970454764845d08aa0f841b08d2f2642195c10983a50cf6014412543a58066045492d420b87521c4205ccec91d8e) (ReplayFast.packedGroup 6 0x17346978e8919360d1c0028e890642326c003800113060f8c04384430e7221ec641879b1a0224d47b04013993634bc02380051d120c8400380011c8607bc54b80131d8e268433586610b1a1e1c7618ecb03a21ce411b846b079621ec1b78e290b0200a4a00806c8027326c7448e4303de0c8400380051a5e22cc000857704f2175c2c88f6900560e7c69940059d120c8464d80010026001407480f701fa3404024cec31bb60f2c0cb80e508b1001602480051d863a24763866b0642001c64d836b0cda2d72024c01303c601241078ea704d238a474483211936001c7e593391efa00040ce85731d7a3b341e8845c809300042bb80051d86004c0f18e890642326c0038e4304163b2c22f80c909da01240038001051e07443cc87950a7214f43bd878b23fa486c714825b1a0100160098e890642001c002826f1d96022c763866107da2702045c013000a09a4002820f0026000419080072672042c1e58454800b004c0f18e89193600047218049000a3b1c10c858d011610ac641408b800e074411b8935011a042c8d340059936390c0248001028a004c0f18e890642001c0458ecb0b1e074411b80050bba408431083cb078e1b7c63c8707228635e2002c237000a24d2045c5d70b220fc41368655074a0d0c432810b2671004e74483211936001c0008d2f01e2004c763808b1d8619ac1b58b8113822d7408f838d07a21a7c5b483572571022e0098ec71d12326c69780f103c6001c00080c71d9619841d382970b020f0c3cc87950ef61e2c1aa8e670baa022c11440c7835a326c697826b0b3200042eb8e8901e2011c0f180b90b06031c1f083a90ca906b60098ec71d12326c69780f1008e078c00380011c8605147ed83e70b1a198476181d11d9608dc215836e8027004c6f64087800202e42ee8577010e0f2c12a8620810f38a40148e8901e2011c0038d0118f2021c7b083930f321e5c1f087370e7e0f8c92a80a48027326c69781e30026390c107826b017338a474480f1000e399c7e59229051e14ec05c40138b2200042eb85771d12326c69780f1008e078c009829b035a069c242856104961e0a0d6c5910002175c74480071cce06b422982371f961e0c0d1834088a7074429e922880273a242c880010bae15dc64d80f1008e078c19080070056114c0d384850f063e0428683cb0786004c09c86f510cd12160038001046e095412781d1051e34047148539275a1e62229ce8903c600040d680c70796114a241c24f1e5911fe09e84b320110d5600085dd190618841aa8e288727021c7e88f60818f3a2400380011cce022c06387450f2a0a3c49a83931f95114e1f0845283a31e040e8446b846e326c6808c7927e23cb4a00439f853613042eb8f0506ae0fdc1b7921107161d2c1cf86af069e4b7a015c36301e207bc003800106fe0f8c75e87330e6a1ce40158f450f6e1e6c91d828f0a7208dc19a83a31f01082e07e820a88bf3a24000823704da0dbc7e584851269115622c80e50d7d10ae1d183c30a2d082e331820a87c70d8c1bf894900563af21c9c3cb072506b60038e67126a06b219bc63f066d0ece2a183b2873f3e7c3a540c58bae0e7c2cc81a5018a3da21d9c54d0c49031621b84c10536031213dc27b082a100c5ab43a98b3206941d243418b0641541a08560874b194c699439f8bae4ebc058878287274edc82a437197262e845dd840117910d0e2eb81a30b0634ca1a0c6bb06850cde75f8c9506d23ae20dbcb8d036d0ca68ed84ea857708ec67d42b789761a8c364429b865a0cbc4e341f38aee17740d385c70b5e27840f94299812241ba148cc1b186209145f8427b96b610045b8424b8d420d0a120c57f2845072e1e583b2818b3e7c36640139f3e43a2000c00103a6000400980c5064209ac11580071d923a24765865d03962a5c13480c9103634bc35282491d8e3404104875119364e9423f8b7307c63b0a0e5cec91d123b2c32e80070cfe1a0c13486a51a5e03241268d0101da0a543cc87970e52203c44b8c9b09060e8c22a40c5818a074c00040c59c523b2400980c51d12091c11588ae818b38a41b88e888027001c76480011cce174c009865701e63a249a286690cce19747618ec71d9610ac107867304de326c1b1837f1a5e011c75e808b116e0a64078856d00561e3c3c882050f721d1c26283371aa20312079ce67000e3b24714824104c211aa05cc7990ef647f2009c3210002074c73380071d92000405c8e89268a0324132801304de34bc45b878b0f2a0a4414a80f101ea326c761842b08fe092a009c0b9000e4d1406482651cce3a9c01e800701923a246268c4b00020694079890d152e081c1028ec7193616542be85cd00a249a41be8e970286004a079cecb007a3a2476480010cfe1a0c1088c9b040a117c58782bb23da34ba05cc0071cce3b24714824104c20322013c56b01e63222009c57d13c900260048013016900061908000800b042c31c40019c863b2400281e300023b1c2c68e890cce009c68082490097001c928402780023b1c7648e890cce001c721800503c6009c02580b90d0e3b0c33a81cb049a067c08380e91fb634ba0e5cec91d12199c2b2858d1cce4d142e98487082a0e82025c001042e0012013c0011d8e3b2474486670aca390c00281e319360124a424001800e3b2400281e30b963a24000865d1d96)) (q (ReplayFast.packedGroup 6 0x58c82487ff1f8a1ff485483a90a3e13d416a81a905521f4406f863b15060fcc1a88b37260a2cfa06fd07f028e0b6413491810fa20b540d482a703560aa4909813901be3ee40b190490ffe16b43e78f9b07760ea427a8521031208747e0848f060203ac349833102ee06fc12f8261013219bc87385e9275e072c0b5920d14e6132c42883b5164510ae2158453891a1b4c3498f8f031110ae82487fd07760ea44da89b120fe484c0608627135510a6a22913687e745ec7ca43f188c234da1f6c4bb06e63dd454143e781a609da1ddd46507750f8e22785c5056e339c34343c79e6618d21ddc4f50a42263a1d4c52123160eec82443a785420b5210ec007149107ae0f5821c86e316dc2f542c384920b0a0e8c40103a106de0db837080c7017403141278172049a1b0c20906c10dee02e92dc81a313044b5400981a200221aac05d0a290d1602e8ffa8687017483242cf80ba0b3a165c05d05950c3e02e830e86830f441a241538abe054a18bc05d12390c2e02e8946860f01747a4430580ba49ba17fc05d24810b762a687f884e309c418b418584e2061216dc06110d104ee02e813a858f1ba421442c3926e144215fc1f10e4906b605c8e888357039409c8d0282ef1ba48b741578182189c15e40c78b9619b202ec30700b901b620a89b680bb02e402e8341000e017417f84f51fc2416451d405d800e01b402e80b9057e0bfc5c2409b800e2422036c06d05fe0d0a036c0070daa0afc03680b905fe241c06389bf013a3f841bd8159027a0b7418e934b01361a4c3af8b6716f21dd479388531b5605da04dc0070172026c0d6869300ca019c0d58a94818f0bfc05c8007057e242448385010daa01b47f0837b032a05649a58b670892031c5bc835505b6214c2d782e2818f031c02c934702ad0afe02e82ff057e3f8485e800714790afe003830505fe032415f8fe109e641243ff8f9b20b212244b842bf9fc202e417f8195060a032436a84f300da12cc824830b057e1ff43ff81a705d60bb47c286931e4e3e6c2d68fc517724f0c2f483a708da0b0c5188fcd0182277c0fb831685870bfc82487ff1f3616b41d3846d060a032481485d1058e0b0c1df8670858f0bfc224905918ee14241638a2f0fd628ca1d3c8d11462123c0b483310c550e966e68e4d1bf108fe11f8cdd1da90e7e2cc86848727112434186850b5e2eda185c4f32092073c783406d817201b4185834185fe0d02185c06d00ba02e418582ff000e2e12185c06d01720bfc33a806d06160bfc1bd83430172001c3178159109a1d9c8618f9116f10dee05c8007146d0d0e0038305019101b618582ff00da0dfa185c2ff0172423a15ec0e513b501b6036829d09661b5415f869314e901b600382ff00ba13cc5c48305019217cc787904880bb001c02e830b06f61c843c194330e420dec7c8830b00ae1ad4655857d1cb20af41358327006a0ae202ec0b900ba2424391829d060a1b943908541032a29c4064834304d601b436789650aee332215fc4f31f4901b6a1986b5057e01b41a1405da0921ffc27a805c86ff517c114437b8d961b4415f8a7086ab1adc2d0405780ae461c09c434393be192a1a0c007170508c6211841d16a905de8b58177231a2dc2105c1cf1be505be04c919902dd080e67683431d31074619984f7068102e683b80b8835f0ebc6f9417f814605a4883886282af05640ab40b98a42018c17f80b92162082a05cc0070406025405c8b6d171607441878b2102fe06bc0038b6102fe28f40ac8b211226245425f813d096a0dec8418ac316fe0b8403383bd1fb22a6c4e286d106e62b540888231259d06be0038a3d181a140c6668b7e82ff001c590800702fe2dfc1de8fd9031627141aa809f0eca1d3c3e981af16c2019c4cf91d0835f0ffc2258433171212a45bb417f800e06bc3f7876906aa05fca04919316ee2d843978b8886ab001c4cc89c483a3001c05c81d116fe3f84003905d1479074635b81d106a902e629080b900c50dee0038159099a333458943558d6e12fc1018503108107461de928f06fe1b2a05cc1d1097e1b343498203012a02e400384af1f561fb451d40b99f2202e40038b7d097e1b343498203012a3f9a009c4ad00250d1e8ab837b0d950d0e1d78e8c86830d4c41e4203840612fc74e4297800e2dd2137c007170d08a60038a3a8407080c25f91051dfa320409c85530606148417f81008407141425f85330a5e06441f98203041714840314203897e1414299819103a312fc0a38fc70d99031e0ac813d018d014e5f48276809f013c0298f20835b12bc8b68168818f12bc8b690c2818b12d456140b9800e28d2045c00712e1021e0038a2e80db40cc169404998d236f41018d90808f1dac5b5402ba8de28e2014c41327f5004e27b8d3a800b106c4dc40018642326c0008e89000a03a407b80f101fa34040248d2e800b004c00280291c8609bc7658e890642326c0038721068e2a5c4c18a9b01ae2a7a014c321000e001464d8e8903de260c54a8a97002600a4761840f01ae2a42014c00707da260a009c0051d120c8464d8007000234bc023801300523b1c1048a970cc23b2c2eb826b0b3202e42c1887b0752340449a865507c20e4a014ce8919360d1c0148ec3002600147448321000e000454b8a951306198c207811f1d9603145484029800a00042bb80130b2a) (ReplayFast.packedGroup 6 0xc0c8f08ff1019238cc74c82391ce209446c440cd80b603320e5ceef00ba3fc406483a5206230b41728034833311d4287418f9fe22494064418d9c024a0c6df417d8172403a0a9c611019104e66ce8dc9056637da07fc1a703464b7c8b280c8816b171c10b409b813603fc51480b5169206347ec80b5169203fc514818d016a2d2405c81351a8103fe04d80b51692056409c89b102a6140c07f8b27261a3bf430240ff82a602d45a483bd07fe12dc7f880c902b204e44d8809d027a12d403380ff16763204a2a8b3281ff030c07f92d282a7056409c89b1016a2d248d78b4282733fc406480b516924f940c784f11686423459384af16660ccc0518828816b001c02d8b1c8137001c58e407d89ae470203dc007163501967f88c91019101861d180a10bee188c05d8cfe804703940c8401f8a0e4c32008c01f0aae15240118ff100221884902801907d2008a00ccff1074a0322008c019002204e2011c01902720184008c4310abe0044011807a80c3001c1958065227e018404d801f003204e4197890d11fa241420d91890ffe16b494f901711e901ee16d829a80cb001c030801f0a92155c30e809b121a23f448885f1005206546f9406190fa006200fcf850033018400c801f0135006603d80110032019405a807d003e04e4195910508720ef400388f511fa1f9415e407b803e01ea030c065003e072c0be886700c2054c42e417d80ca054c03280b5003e0c3447a842300ce1484008801900fa04e40cc8c6f085e05f2186c1cb003e1484008801900ca02d403e806102a6066497388908397007c186888100ca02d449185210022006403e81cb25cd0c36032855b0abe15241db8720854f0c3406441cb82a6066205ac1390656148a030c4b306221dcc61288590e2e18a47da806107fe0304245852880cb007c032807b800e219a032c0190022072c03d801f000e243445a80650169072e00f81390a360044231832d0032072c02c807d0982172c15383ff0866026c91584b30a4a200481d9013029d072e00f8007121a4af405ac0b5013648ac01481cb111d02d600f81390656004401188bb260604cc47a8c5d084a1f942168c5e803f007c9098138803f0d447f88011003e02d406481390a360cbc2ab84630a920fa41dd861f0c420c0c36f850d064a0f5419443e99fe200442a4918b03910eee008801f016a099405c81930ce10d467f88011003e02d40648139065e155c196854900320eec451864902a601f47da84390326520c41b83512316189494281c91e11099660780c88037006c13280c887ab04e4195832f28a10eee09c842f0c923ed21d4c25519450dc61cd85db07a90cc622793bc81930cc400380c91f66018c1904331800e0cc21a8c26907f90cc602d80c8851308cc14441f583ea18da170c00716cd0b06003890a843b001c45941ab800e27da0adcbef182902ce9b28db080b7460c10e92ff043a02cc02d880b226e12ec1608a7080b70eec10e80b303560dc47f8912d064e0c84a1983eb0a42016c25d837306763e3c3688c6102b6135426b850922563974311801105a6158417285e7259e193408881b7098d02ce10e81ab1fe20fac19080b3064d08767f8832100ba35ac10e81ab077651947f883eb0a42016c25d837303ee3dd4198421d9fe2462c6b5918b286606ac1dd94651fe20fac02d84bb06e6318417088ef169e2a2413f8351186e188c713821c85c30fa41938ff107d60b841d4421d843a15c21f4d45f14090f1e15a8df6877700a4a0b43b592fe112498086870b7a45d2059cc2f016608fa1d4ce7d03fe387c089824519ed0d6e1218e5486a30c9c1d2811303fd0cee4bf8dfe866350cc1938dab03260fa42b08271046a042411f40d186760342180c6b70ba10b6e06b84f883b716dc0ed42cd89c213742c990dc857b019c48c42b98cca3a0a153c32d06560e2213ec0b9064109ce9ec861684b700a4010420983c6370c6d18e4f03de1a7463a41fb89ce13641eb825b07a9012602481fb18ca08246cb41e580860f1a0bdc1e504e64ff40bd41e584e631fc0f28c8484e7322c9fe8e1483f701240fe81fb18e109868ec8f5d23ad0876230850906b6282a0e5c4b3027a40f48e241bf827a415a0d5c45b00b502ae25d80aa82d3099c13281bd1f0d04ee673805d037a06ec6d5856105b608bc139826503ba1fc202dc13b031212ac27a8007064e0c8409a83010a4e0ae43ff8fc11f36359c34981690476427402d8d5c82d701747d7413b89ea06242558ef10ffe16b409d81578a824bcc1a281df04d60b34134823500c23ffa09dc1a9034604ea081d47d19d90016213800481d710445b940df8f3e3722014c521077650a47d9918301be41243ff8f9b077600a407584891fe20faa075d0490ffe3e6c3fe90a920fe030415e84f514f627343eb921680534124400903b0052037c3fe83bb01d624b483f92130182460455d8abf0c4e2ab2075c9f113da055c83f402981be0eec1d489b316a6412440483ef0ffa41fc90980c1167a10440148b4f14f646047f88b29151238d41f540df88a6037c824880907de0ea4075816b20fe030453d918116563fc4545810304fa2b420b5d0490ffe3f147cd84f51f720fcc7f8821c81d741243ff8fc507760ea427a89b5085229ec1f98981134e020c09a806b18c5037e2299213027241fc06081470856)))) (q (q (q (ReplayFast.packedGroup 6 0x3222b3ceff0191158611b93788abf08dc4234173846e05ca006c2370019156e49580c8803b08dc00e455790be0322004c23700110d561aa80c88aa708dc60c454d846e3a522a4c2371d15150e11b91a68a7f08dc72e4107846e041a29ec2371c3914ee11b8f368a6708dc8104529846e300a229c4530191149e11b904e8a4b08dca3c42c5846e0b121b7c23706dd148e11b85aa8a3b08dc4bf451b846e47ea28bc23722e9145611b912a8a273f3c0644511a5820322287d2ab0191140611b92ca89fb08dc82544fb846e4b1a27cd271019113de11b925e89e708dc61344f1846e3a6a277c237229d13b611b91f2899b08dc8a144cb846e40c2262c2371f1112d611b8f2c895b181c064425984b203220ddc1bb0191072611b81c884bb0974064425784ae0322184c3090191093612680c884ab0954064425384a60322127c24f019108be11780c8845b08b406441b3836603220e1c2370385071611b81c48957180406444798c2603221c2c2370c450c7611b8624817b08dc05e426384c60322189c61901910c3e30680c8837b06f4064425f84be03220efc2370c3d05a611b830e814f029c06440ad815a0322030c4a900c202ec01581df020203a428281690a6a3f840c84169885a10fc5b98b5d070a05a2139c61b0191077e25490b10041018605d84a900c209bc85880b913b105a67f08a3880c31bac05d84a9005602e40038b6902024bcc03041578db61be4139406181d201840644155877a140c25b80b908fa1abc89f86a702fa1c1402186dd078645841398478809b077c1dd402b8176013400380bb09522e24010802b21622e1a015c6eb058212fc05c802b031628e40aa8b69053a141422392f3274e0d144948fd3046a050c22c934e8057410c5b4802b02ab1b540ac934b092102c605880c882a305a406440bb89520ca40aa809b0c8202ec85889ec8177026c3208ff1019202e404e8d0101763bf40a88c9b2162019c5d341558652026c25481550c8221e40ab41559fe20324320831d106a0c4c05c8ff101921bac030809d149a3bf4680815514850c7618e919b14d50c7632080b91fe203243758061177e05d418e875f1e4e3f347038f10895319d44a78fb302ae0082251d11f0616002c2848eec892f374c0644491a5e60322247cc29186208e460d448b989a3dca244cec11c46091c74044859bae364c1238db685130334042805b00c500460088288859b004416641b5802206d2139c01104e505a6008816888db0044a10413b802204ea1f1c01107c50fb600883ec872700441c941f3802207ca235c0110bdd118e008853e88bf00442dc415d80220572138c01104e10a0e0088282830b00440c2444580221112171c01105c511760088fec81b3004406c445b80222aa219fc011067d116600887e288ab00446c044538022339a217c0110bf901be008806e885700447d14429802227821fec01119a90fce00885ba87d7004453e4149802205221f4c01115a90f7e008921487ab00447b34141802205021e3c01121b90eee0088ffe876f00447cf4371802242021a8c01110750d2e0088f16866700442e1432f80221852196c0110ac1009600880248657056470942679c4a162c741426584ce0992115c22b01910ca61568020864b001c518431786c61732188d37316b62dc42058b8082630c4425d8011062e15fc18894330d4604c42eb87270ac104c63908031026202e402e825b12750c5e0988031061e09646c64311826200c4187825900ba363461682e98afe4f42098c05d026204d2104c0b9000e082454a4131897604c436842219d5e387c72f8cf7087a022411042dd81f60d2a098c011286615dc09885910bae15841b9831085a74eac9f189be82630174098837302690b1e70a8e7d055e39da10fc19701bd0826003846d232e27da0d8cc4118420abc61d4131826200c405c872103620652100ce2d056a3b7a0d8c05d04b504fe05c819a826300c4187825900ba04c40cc813f278906666e883c71b3904fe05c86c7033200c41878259182637446ce898d055e0b9c6e441318022096411b805d28660e8c7f6859505b20b4c1ef849f09460b9c1748f51026a11a428491d91bc636741048804806300447f8813f019a032402e943300620c5c2bf8ad9278a12ec2eb85d90bba142416e823f07a23c549f48bf507a20f2c02e929b06e100c60668ff100ba06c409882010796087c04d80310f0640842ee8e551cd6198c739421f9bba363417382e905ca0c2c6158f728063033410083d1079604c40d883a31fe2389c02e809b0cbe00c42ee821f0c3d00c672f8e0b1cd239ac0188e6c843f03341e083d305d60bb44a29355062230146c584eb20f6147432a420183623fc4064823f0bba40843654131819a06c47f880c9043e08fc1e883c107960f4c02e820100760c2c188901d253604c424b849902560b1c7d9832709fa0fdc029431180ba04d2100cff10192359c11c8d5683633fc4064805d115a41546988d671aba08ec65c40b38166370a018c575006208041b291bf03610c367c78134858700447ba8ce6857b32c411e824319650ace49982c31ab1072e6b08249196903360e58eef1fe2033465b8d88819b0c0c7f880b901990a6e4998d5a84a3361c6b482b11ae1072e77781cb0031085e6688e75048a33ba0e5ceef0396017404d8ff100ba) (ReplayFast.packedGroup 6 0x6a4347832c84bb08f424341f183e20e820aec49102b9096625f80b902fa1c1484d86db085d094e21783c70e1108de2a581a30ab20c744f142318036150c0794101855a0402111c00716bd03ee7a1859309da0f6207ac595073d03be60d8c45048e30c2015c02b01de329c07d8d1681df03d4077422198aa36ec68d80f118dd087e1dd849281cb10e432480e50395080664c8c89048e31ea0edca8d08322a3a072c0e50872192446491050d061a142ee85770639039607280d70b1e06446bb41cb87f60fe424c919080ab023402a8024836f0f5417d419d858a067446f819d00ba1474266927902d2033425d880b058906760db8525006e01742a482c5099a068c37f81cb053617940ce41cb8e021bec37f81b700ba1524266829b17fe0bac60084ea836f06dc172862d058906de2f4805d0a9213342c382b28343339411e8d0c833b076c1db4161839635c2098c23728f901b601489be80bf017c7d9806280bf163c036869300ba04c402f8d4c8283199c6e14131891a0dfa076c00500ba50cc09a88391a120b94095847502c2009206fc0df1ba103ae07586630cd23b92075cedb0103197476e405786c60202016c0fb005a15d40038822800b0014139847906b9012634793e8800b012402b800504b201ec02e80eb0cfa03b41008eac81db0c3c0a9943327a21a3c25d82c281d7012402b805d061e054c36886cb09764f42024c04904b2014e616807a8093096403d82c700ae163c07582530172014c024867d04b2097403d821f0441012602b830f01d6113c3b080e901da163c33e865700a6094c12c825d017204c40ca804905261e643ca877b0f1606746d481a1198504c602b8679021e1442076c0570b1e014c12c80b901da04c408c82591b3904c60cb8d9c81db19f433c830f0cae094c12c825d0172163c098844f0ec203b2098c19718ca366c6c78cbb0092495a076c58f0cfa19e432b825304b20974074844f1c1603b43c58795052a0b7c0438e2b1c5e0da463f40ed8342088c2ea8cd881d7014c05c858f032a0964002871500f501b605c858f0329015e03d83090261014e029943300f6051c3e88ae908a604c2029c25900ba01ec37f830d1b1900ae6dd8cc501da346a002c007005602e42c78057000a49b420e806c800b015c029802b000a1c8403140058b1e02e400283ff083a100c4dd8f1b1e02030423f897080af163c05c80530056001423c815316ce26e4118841116c63c04192400580ae0014169405780ae26fc20f84a880af107420d89c0800b015c0759307000a2da2075c40f01d6270202bc4a916ce4c1c207402b80a60174015814100ae1c840804141800e00ac05c858f028209ec5ad84170952054c02e9433057a04020a0c02b00a60ffc05c858f028212a420292c916e1050602983ff1fbd00ae029858f028206dc015414184a6014c18483e7064a100c2c7825300f609dc06b8297000e40440a08b6e864b11e42c7807b064a0b7c5b581591a0a060c0a0c373028100ae390802a836f163c029825d0a22034c05c83ff085604346fa86631b85014e18480530c920d7202bc0b90b1e09cc170405380ae014c0db833300ba010c32181012866163c03d845f08061024208800713722dac5aa901107c6060a22fc58f052e117c0038b6288bf001c20e943300f602e42c7827b137640441f18b6e8667054c02141b78b1e018c068c657000e06da029c05708f2010c05c858f00a6001c207405388f2094c02b85d700a61954139858f00ba034c06883328857065409240d181a213042f6440f881e2dc420989be881f109c20789ba8623001c188435d826201ea0dbd383081e2d8a02bc6470ca602e402b83130afe15dc90681b680af50cc02b433381720c4416f83330952290c2048a54866702e41ae8333081629021aec421081e28fa199c0b914a60b7c5b8431583a6172c97042df82ea0c5403d80b905be06546e84141a866094c9cc845280f7050405c805d00f6050402e83031f6604020a0c02928be0502160cf9d16310af6322842b23c9050602e814100ba02e402d8a268283001c50e40d582c6117a04bc0972712010c014806301aa05042188399205a0004761835d1d8e19ac7444141800e51949c480970052018c0d180d3000200dc0a3800102820ccc08c807106223b0a06ad4652712025c021800700522e1406a80631d950356314863301aa2dc2141c2bd1ac501f628684b5038a0c1c03e92b6812f112406980d90346058c04b845e82af171c34040d9807a00dc08f40bb800e00a45c140aba6aa0c72030cef10d3614c2021c02b00b602ea015c02b008604040038043170e00a485e8a388087018400382c100850186003802b005228e49c2850b0d5e02aa021c4a902aa0182015c00701b228e40ac804300563e447ce8b7a8087036402e80e91766001c1608521097e018428186b7208a4a3c021828281b3001c01484a901b20182064c157019108de11b84a2863f08dc18f42c3858603222c9c23723ed06d60da80c8876b08dc1da433b846e0cea0f2c1e5019107ee0fd80c888db11b4064413b827603222c7cff101910ece11b83b28b1708dc8a043e387c603222b9c2371fd115c611b8d98849708dc1254299846e0a622b7c23724b90dd611b83748adb08dc88f415d82ba03222b5d40d019105860b080c886f70dec064445d88ba)) (q (ReplayFast.packedGroup 6 0x23247e48127286612fc13e80b904a61c140be86c90bba3c2c166941b028e4382129c2b30d5a50cc093817304a623247e484bf04fa02e42ee941b088e0ee414b81c305224a540c842539192094c15986ad0bba0f2ca0d4253919212fc05c870502fa0f2c7858553078d05ce05c8294824f50cc05c812704b21ab428386a104a612fc7ba412785f24414a1980b906120c7c1d981270b020cb42ee825f069e1eec1a04127a20a0c2418f82f901720c2c12f8173278a049ca3e4173a20a4a3c0b982fa8617441418484bf0bba3c2c18e430985f202e40798265061600ec184430b8122441405e4309817235e217dc0b905350be625f89950a4e146c36442418bba22b4882824085bf177415c85330d9d0ae62bf81de856702e4283927c852f50e41db41df8bba077a141c0eb1d1109ee23b847323b204e20a0c1411bdd092e05c8197203d091676986671da108de74c8ced1d1a3954017808928320ebc39e42238c06092c3588454842f069c11b41c9839219a415c41c99d7e199c74041bf9bae36dc1248cc080c70bc47b94061806e140202dc07b00c6016c03089f0834301747b8415b80f62fb4172815a81bf065406f418d807a15f40e44035806a3cf20b0c05d1f66096a0a1c05d05ca3dc413d409b813e026a075cdcd01d606841848d0081d70924764819d1dce01ec11d8e7105ca3a841588eb08187193c4c14047808e0a5c5c180290452030c23f4047970600a411484f5008e2d7c4038801207606fa023cb8304de109c014822902b21f1c3fe87ff1e4e3e6c7e680c11e0a011a066cb83045204f40ac80cd0f8e1ff44048f2707de45ac7e68297018210d43248b5f0a2237b471a8a98819b1074211841116d6088c9ca8296802301740b1816b00220be2029c143094d006600c8168806b085c6ab4019806a058417d807b00a6063417d816104a20a0c01a801901220bb417580cd00f60174185856d022e04d40d8850907e211bc7d9804301d61c9c78c4217848a091c67a82af042d00d60b082fb05ca09ec02e8f7100690a0e141816105f60b9461f428389e201ea128c16100f60acc0b082fb00f6382460f82b51b7d058617d807b033a0ca4186828302c20b7c12482e504a10a0e0ce854d0d95058603d828305ca05846b282b11abd0ca602e819d064b50cc2c985170a8a151c22a430d85f60c240d08cec8613067403d82e51a2233dc1588cf085bf01ec11d824905bd0bee018816885bf39bc6ad89310562395c095883285bb001c54a40c98e0a032438342d78346069c07942d387960e12167c00705ad0b2e14b840b04450b1e7ba832c858b0b2c43682c5058e25c42908101134a05647d68a768597148416281011f222692163c2cb00520b3c3a682c6859f0b2c01481011fc22692165d07700d90b167e481910336271416290b1097e3e444e1836d10d90b1e19489a4858b1c3c12d42c3807a162a082c19b02090b06048856d0535076e0ed898280fb00f403e42bb8596027a149c0291529086e02d80071389083e73f8c891d06233471c41ed8bc6175c079408b800e243a02dc1ed00b602e40cd8fb928be022a0f6c70f00c5061615d8495041e06141c1821b1809061610782bb030a120c614846115a6068c25a846508ba0f0c1a78f4300ba127424a839112ae16540f64185841e0aec25a858f008a11845698467030a02c4149813303362fe2149c2bb08c2083c25a818515a602c42c780451582138c233849f03220a4c02a81868527127c16c41858576118456984df09a636841ed843f0309086e16486ce830b083c15d84b50b1e0612107c20f08c20aec56981a31896017428e8257000a0a4c4f9821a8527137c23384d3070201cc23683da841f118415d8ad3093a1254107820d12ea0e441e182930b1e147402e82c08527118415d8ad3093a1254107820d072210fc14981858336118415d804508ce0612149c49d092a110c97641dd83ba11b20f6cc31187a2fc46118c49188607b414942c197e22b5c61842bd841e13ca15dc2bb00ba312a15dc2bb1f76264a15dc96917f225a45fd8495093a0e3c15d858f0172138c77981948577127c29f82d8830b04cc5fc40bf817e13b2032c2bb0b1e019415e8885017f067489b4065830a02fc03242bd8576163c8c584ec857702fc0c2823f0b1d0906120831c817f17740c2858f06420c0c05f831d0b0631e403d82b385ca3772156ce6105763a020c2c32100ba0014265905500f636340029183063e51f42bf80cd07660c9c084818485370b3c48b809e839f073c6a440e386be038c1fb4295855a3f2a143c3cb28f909c60488572809315fc1e88048813f027c03d832083ef19f413240e1818211fa04fc007013e2c6c01481f701d2065c03d8dda813f001c0fb9105162a027c07084390c920ef48a48b1916260a1c20c834881c3001c58b80e1000e441458a81f7080e01ec836844b0a0604d46ba40e1800e2c4c58b81f7220a2c5404f80e900ce004c0708b1883ef001c14a829b163600a450e82b306e611fc06081f704e10ace003829505362c6c0148a1d02b20b0214dc2b327c20a6a159c2b3052a4102159c08500410ab69a2905519210a6e00389a5052b021402d8020843f157410f402d848a00b2008c1a700210a4e33182dc80ab069402a427b924a098a12fd16504bd05de9ad834b05ee05dc154832c8353) (ReplayFast.packedGroup 6 0x3ca09cc3c5007e162a09bc00501e504c6279824c825315e40d4410f800a3b22076c005037d037e00291f881b7001463c40bf800a0cda05cc005099a31e400284cd0afe00ec06d80b90df21bf406f8553283602fc2ee8c1d0ac1037e05c86f9000a037c2338129091503ae0028fca81bf3dbc1a193508173001426680b91f95036e06d8005099a3f2a06dc03b0172183c1d440bf800a119424781a70bba0cb205cc57f0bba0ae418e83c107a600140d38091007615b405c82e3035202fc1dd813702ca31341f540bf899a1aac04f8005201502e60d3854f0c860e4a052c0050a163ce44a282ff06763072044c0050cf219f408a80859d7a3a246978ec71d960d8464d407b800a312a02fc0051d85017600282251a45016e0028dd4809700142bc846303520bda024c005268901060028dd9057500d60028dda805f0014017801880630014242402f858203ca00cc00504c90006002800080170a0c002c161000a163c7d98040800b00140b486df1f62017a002d18305120174005800520aa006430585ff00ba00bc01a8134803300c4002c089000a002c02e8549060e0ed4128400b81d6006402e823f017e00c2002c0050032017400580490b1e0c0c11f823b01d6067401884fd0bd2019404284810312036c02d4049827e002c0028ccb18ea012402580f71b85012e7d9821a80930064059858e80170174005858f0a763dbca3e8303005e152412d402f80f601740448d8d185a0f4c024400b8172066c6a680b90336001403d805d107204d47b8856d1dd211a412b83a3263e367409c880508ee378a002c0ed000a006402e943300f6163c0058bf719ee00bc66d818f056a0abc0328d111bc21bfc17382e907da00c2017c00b0b1e00dc11d400b8b1e017429e800b0112163a005c00b00f636340d08ddc801701942c7805d286601ec2bf86ff006217fc017804b03620294098856d09d20fb400540a582260c9a044c0191b7e056c707406d9b62367411c8dc28097017401a93d0805f00d406f4005805e026400c823f005e026400c800504c500be01b805d00963d0c04c823b000a3eec01780891be605040364089805e026401b823b039901b6002858f00320584125402f80da00dc02e804b038e158c7a192c3013208ec0028fbb01d2043c01782030756091408c81ae805f001c04480050b1e02e40c98245005e02943a087430f721cb419a833908d2065c77085a3052608220cbc07b0ba6199c2fd8ee28327001404c8019046d043e04c805d1f7600dc11d858f000a012c7a18007032604646e1810f1bc5064e34383d907562da2087c0e9000e01b401b805d00963d0c04c823b000a00bc08783af075604646f9410f81123d1c052406d806e01740258f43013208ec002858f1f7600647368e711caa064c7348667005e07c40fa800700da043c6908f47279901b600c80b900da065c6d841f5803200dc04c823b0b1e03a409f8db083e3006472a8e6d000a39c4333858f01321a1c1ec868a8097026401b823b000a01747dd8019041a012c7368e711caa38dc33384c91a4236c408681cd8b1e04fa0c9c019013200dc11d80051ce20e8c1d683af1cd64894734404b8132064c10681e3006e08ec002805d1f76012c0e68e931c763a642c685d303ea15940f882268477017428080ea839b08340258e3b00ba3eec749858d03c602e42c780051d3214ac3328d251d22043c3d0404b83c601747dd823b0486012c00381cd0cce163412e924f051d0976002858f017203a40cd8df2839b08ec002858f01123b842e9922101d204fc6f7404b848608ec00281e300ba3eec0e68ee10b1a012a0e6c243047602640c9820d03c601747dd81f516221e3c3c987290e5a073429c81f10f7d090e11d8005011202640c9820d00ba3eec7248e4b0cce15942e981f515f207c62e9824307460eb4799922506c63b5c72381f11d2107d602e8fbb041a207c7468ed11c8a1594588878f102e07d20c9c01900ba39f472f823b000a098c7588fbb1d5e199c0c98f43103e3aaa0c9ceb10aca199c2e981e3041a38fc2c681f104ba0d8c1d18f331ca5056e00c8dbf1aaa30e2075c01901d63a641ad8cec828700a42544019845603b41818143003200c4172805d00f602fc6164035a86600d20a1c01900ca177402e9433060600c43058135006b0dcc25d82c68033050c0ce819300ba50cc03d830305ca0bac0ad8035064e04d400c846106e611d425d86b31eea11120c9c14305d60c0ca1980b9064e006413d85790b5e171414a84d10a3e136c0c98289022e1b8c1b982e2852b0c0c193801905d609ec2bc819d00ba50cc14483ed026a037a13dc2ed01724e2c33f868728fa064c13683750792147c267818684b7163c02e832482870b9453a412b832a025c0cd40ed9f66017a06fc07b00ba30b49e88d8c80bf017412d804180ba02e40ca91b1097611a405c819500f6017414a80df03c600840208d9d04f6378c89f8169000a20144608df3082a0ebc68940418172065402e8833008204ac6e480ed0a2a017a076c07b1bee0ac46e840df852a017406f8c110592168206fc0b9032a0a5c0b48005097601ec0a180ed01bd050e05c819500f6050c09c4297897601ec02e86af0a1644fc8ec8f4302710a5623e816900be3e3a12cc52120ee0082129c54b0ab2187416b417d878a00fc27d417382e6))) (q (q (ReplayFast.packedGroup 6 0x5a406a870f21b21a2400380d91306148410e8a910c6623240aa843f0c122a3c1cb88610192008207ac16901b205d4a1f40d982d2001c06c850701ea2a5c2288ae081eb05a400380f5151e0364283821d0cae23240aa940708762a4c546872f152103d606c84471191036606c910502d20354387800715321a24290810114fe12fc24880f3868a17cc16f810e81b305a40038a99151e03640a58169000e03cc5498a9901b2062c57089f702b212bc87e8a7f053a0912079c169000e2a641de80d982d20354003844d087611445468a910c621a2206ac169000e41dc54d40c98a0e12fc46486b1054e032422b40a181d20e8c0508102817719f414c406983d2074c1b3823680c705a405d402982d200a2016c169032a05b2001c0d900c6000c882829104f200d2001c00301b201a40fb85c50cae05dc06a81af00be036c109802d0472079407940698006018c06c806901ab05dc10981f9031101a60b480070b8a16a404c8a8d151e035425f812701ea01a454940f5877a140c947867d08a20c6412f40d582d213fc00382dd05261054258832b0355000e06c829102d2042c23c806301b2195c12c81770352084c0fe815b01ea000c0a286490cf2035402f410b81b2042a031c5c703c60364a198657042605dc0d4810b00c60c3c0ad80f5000605146d582b7026a03ca001c5691eae204c40a878b0ef249140018fa082b715a412a81af087a07ac3bf81a10ff609ac7ab8144821706a4109856902ee195c09b867f04d609b40d082bf032d036632b82a901b20ab4144867f0d0e093400d82af02ee043c07a803502b6042c0cb42af85520364144867f0cae093412f86ca849b0934135826d02ee06a40d781a10992065a144c5c70511036606c82ad897e26543688289982203ca06cc2a9055a093c0b492d7006a0a2406982770cf20362156c16923020a22154c127053705a401a902b051103de0bb80f7035d0a6611c819d06ce017a01ac16900690a5e0b4800726e90a560b483108373036c2c381b90ade00020dcc2950372161c131800b03be1be40b4801105110a5628a8037000102e607980b900810a4601d818f82ee063c109428fa8fa06ba0e4c87b0415001600281c8842f001410b4223800a088a129c00504a50a2600290948507001416b40ef800a03ba13ec0050559083e002820e8193001406441ed800a07b2082c005020905b6002816c83ef00140fb4027800a009a100c005040108c60028230836f00140db41c1800a070213dc005091109e6002855684cf001413340ff800a03fa0f2c00503c90546002815084c300141304265800a0a4207cc00501f1098e0028c9084bf00142b3425d800a156a00dc0050035096e0028af484af00142894251800a2fca125c005188d0926002825e848b00148394243800a33f211fc00519f108ee0028d268473001475e4237800a39fa113c0050e1508960028704843700143844215800a3a1a109c0051c5108360028e20841300146ba4203800a302a0fac0051d0507c60028e3883d3001474041dd800a33ea0ecc00518a1075e0028db683ab001463641d3800a32220e8c0051a55073600282f2838f001473041bf800a398a0d8c005190d06be0028d008353001476341a1800a390a0cec0051935065e0028d2e83270924087418f848e043a0c4c0051d4d05de0028e8882d30014190402980522d6a032c0eb00c9058616c829f03b905160028eca81eb001473340f3800a35e2044c0051b9502160028c0880cb001413980f28077001401d80650bd231e47e5809100c6021404f947d017a13142b8803f02f60224228927501ca1a141c68629000e2a345478a9303a22a42044c005010a31e401d8fcb0ae205eca3e809f00c6019407a81170216022207ac68500be192406a4089800a31e401d8fcb0ae2024405e803f28fa0224091409f800a00ec33b808518f2027ca3e40d5800e48b204fc00505ea09e2042c00500c63f2c2ee81a7007602142bb859501ea0cb41548168810b00147e5826904d631e401d8685013e02141a0844f02f9018e0028c791f9617740d3803b00c60354134826b03ae03d42c085770d0a0224a3e40d58bba069c06a91df0ae2051407ac31d0d520cb206ac67d01a9018e0028fcb18f200ec031867d03a6035610c809f822a0a62031c005007631e47e580910bba027c03184c523be0354135868502520a6a06ac00518f23f2c8ef809f00c60bbc01d81770ae20512031c00502c100ee00284790bfe182c63c8fcb189a0f041e583d3034e018c8ef83eb02ca035400281a701220754012803b1af1035603180d50429018e00280d508f231e47e58c4d00f6018c07a816881ab001423c8c791f96313403d8063034e02441e983cb0782182c2ff818902d2462c06a406385de018a0c4d1df07d60594037857281ab44140028c7900663f2c048857301aa376a07ac00508f231e41e083d3220a462c1e583d10c1617fc07a80af006b066c01a40f5800a0c147e59105034e31e404880f502ca062416d869881eb00147e581a707460fac32180f51d8638a464d8ebd1d9607a47214189800a3f2c63c80910d32048c06ac0051f96069c63c8091021203540ca4169800a027c27681619bb202e46bc414184fa41dc0a0415b800a078c45b8b0f0f1e326c394820d042607620a0c007058904fe002803d04da) (ReplayFast.packedGroup 6 0x1fe2bb85dd01ee01fc08f867d2836034e223800080ff044407b836300fe0494069813506c617740ae9105028e0d1a088c5770bba044405d941a82230d8c03f85dd022244140aec8c90a6504461b1807f01ee0494069813480ff03dc2bb85dd01fe19f408885332836143436f8447077201fc0dc81d704fe004c1f485b70d220bbc10183ea81ef00d407b815c82c7143489c415d813a0762090c3c30cfa058a074c0e9017e0574a3e83cb021e080411e812082df043c100823d277206c20aec0e9017e05bc0008171011a05cc1e58efd021e008c123854302b905ce074947c82e305bc00080f101d208ec0e8836900463bf4a3e416f81d202fc0b18169806a05dc0ce829101e20b0c0cb4163888207040114161847a199c0df414383a6050c0fa4121833e06c208dc01f01d903ce120824e8137026c145828d01e500ae090802b0069022608d831b006901b60e4806c81030204334865b0429020604081e880b7016c103808882bf0814044415d8402099c1b4820c829f09ec12383670419050e1b48236817702ec0e0414186ae008a01ac141006903be287801281cb06f409b40dd897a008a05bd4050045010e83b80428133010c83b8007028602dca2f84a880ff001c0118043013202dc02184a909624f6c3ff8f9b02b21c74412814e80f7039403f807b026d01fe03f807b01ca006a03fd105087203bc26a803d209a037403f40a582d20292023c169008d03360b480cc82b705a4167415782d20b2a082c1690209022e0b4808a81a305a4068415582d20b820a7c16904dd05360b48228812b05a404a414782d21ef20a2c16911fd04d60b48194825705a4518412782d223e2085c16916dd040e0b48b70820305a45bf40f582d22e0a079c16914fd039e0b48b1e816f05a451c407f81ae02da03dc0ef232a01ec33b84392292008c88283bd26220a6203dd1950b8e10e48ca8677039644145d880e7021a13541fa835f229201fc01b807a81df05a421c852f093205e440883e481cf14dc29a8499123503660d281a3018f079c10c801281830a940db407b81ca0922017c0c1004500b6882802f00f60f4406381630059031e25a85c70d2e1b4203dc0c7220a01ec0b48019025603b203dc02f220a03640b4816300f50366017808f007e1a640b484b5005e023c1e280b9018e44140ab80d904da05940958dac81b305a406391050256082a063d441005d02e614183d101fd01ee0ca8030808305241d3402f8172010401781690a3a038417f8f50805f0104017807a808302e401d80b9079a0f0c02080d9018e171c9eb40c789ba031c79881a30d2e44dc7ba8350818f01e406340d9a20a00d205cc02f0015010601784b500820f0c00c4041805e12d4020807b84a20e9403d8f50816b13045804041805e12d4124869505e202e2017c3c507a2036401784b5008204dc7328462808312d41e88585026e0bc4020402f87a20f1401785890af604dc340826b016900be1e880d9078a00bc09b80e708c500be1e8802f079e03641e2851d0d2e137427082830b8e1a042ef86cf0d6e0eec838859710b500be06c802f034616241a58643005e12d42d983c507a21a02073c64302ad00be06c83d1078a00bc2c2802f0d1a0a0c09b84631b5616bc34040d987a2036407780e188c2061479840d987a20efc1e784eb02d20bfc28e824a81ab0eec36740bf817e03261c6802281871354272821a818337bc6f583651bc502860b4840b08022da204cc1690a5a411c97d40878be2043a041c4bf212205ca011c007004500a60b481908047008c83b85210042008c8588169004600a42908fb302021244589402982d22d7c011907716c21b5401489b7013a020c882828e810705a44db8b5f09862d72014c169004600a4a378a2e805305a45af80230a42056483b84bf16c21b540808b1309224d2c5aa910501e62d72011c1690052021ca2f8169000e2d6a00fc1690335004e003816900260b74149801f151e08740b490490ffe3e6c4fb847f018205640b4882502e2057454c401f803e008c0b4868900260b7414989f708fe03047828a8d084206546f58431029a4b92011c169003e004c14989f705ba2b7c23f401f82d2004c16e8a9100460ffc14989f709ea056400f898301c205a40098293032a27dc0ac82dd09ea05bc090402382d22a44009829313ee0b743e387fd1e4e3f34060880120761ffc7cd84f502b2007c4c18195027a12cc9188099023601640a7401f827a10440af916a802705a400f800701b2260c0098a91087229ec073808301923282009c169003e001c8828a8f01b2260c203839701aa1c3c29080131532040453f817f0921007e0b4800700262a6406a8689003e008c219843f15220ec4547402382d2004c06a870f003e001c2908a99020229fc34486d501b2260c10e80231522104c1d886330dee2a3c2828ac10322051c3e882d5074e05840da402382d2007c06c80a11582008c78240a182d2004c0038a990d1203644c18323151d007e0b4800701b2020c4c180e70339004e0b4800701b2260c10e801f01ce020c009815518c642c409a401382d2001c0508a91003e2a3406c898301ce08748828a8f0186004c12d8a92814305a400380d9003e0324041898301ce03d44fb8ca1087210b43448a8f092e0a1405040c982d22a344c1842503b6441454b401f803e)) (q (ReplayFast.packedGroup 6 0x1fe004821680fb00241c24079801209ca03bc3630699008e1c8802280e70e2c0114071886e008a037c077004501a62e2802280cf01e40114065867a008a031c5b5004501861be802280bb16fc011404d8706008a022c3870045010e0388022807b0d64011403b8982008a01cc55508d500be141815080530024294401f84560bf200ec023089a00d2008c44b0045003621f8022800b0014087400b823e00d2004c00900161b7c10d40098002007c03080370dbe00740178011001200d4014800d124d00be00e8262801b000400f80610b0600dc0e286df003a03fc039800c803f036c00ec001001209c4000801d003e183c0328061044621ea00ec00928f90036119816b00490026004806701b60004006800902322322006c00d001204d4131871d012e0132006c01d001a00e400c803b0079003600e8019005e00240118f3300d200340228042801b0d94006403b80f2000201cc00b227100be00e80190012002c01782270db21a5404b8447026900be061801900160f746d0803a803b019c004c0090416002402e801d0ea200c200ec001001200740c7805d01520a0c08a807d00de1b7c0b5401d80ba02bc00481630a2a00c2004c05d000200bc30786df0012119c0b282031ee5002604c80a9022a0074037845900260024038827f01060a540f4402f80ba000408a8033075203ac2c1887b00f213dc01c802e803b007c00e405d81da02cc0b686df000208cc2c180ff0ade01840b5806e807b1ac428d403b9e621af428e401f8346069c032400b807a142c286803b15a6002c02e8063003e008c021836500d308fc0c98236808707d40c98242803f002c01d803d0002010c283806301da04341ff84d900f2007c0c3813480c700f4286803b0002010c3a881130415017601d804589ee0002021c03d0a1a141ca3e811a807b00ec286803d009a098a01ec03b0b061434005850709aa00f42af804507fe02641b783f9008500ee00585070a1a1354031806900fe036c084803b0132010c880805c80ff51f406d40698a0e1434034947d020901a6031801900cf044c00040638062002c1ff85070a1a00ec06d80eb28fa15c404c8ef9008501760118297082e0552005c50d001651f4000811500bd002e286800b04c6036c026c0451905003626381190019011e0038047006a013407a8063029a022c02480e700ba001c02680f500c6053401184b122a9011e003804d00c60334023404d9f66013202ec3151e1a004a026c52101160084024c54100920d12025c22f0059012653b82350099011602286b10005011611281530522011413181f30d95011682a918510f500fe196834b018100b609b802d03da092413b8bb1020e12b2016d25303fe004a013cde71bd219746dd401f894a126c25a84f707110006022801f000200fc1e883410b020d3c23084b9003a02f41d4808f012600b401384a106b20ddc025852308e21b3a016c3850aa60f1c0524027808a007c00083d128fa0d041a784b9004e216c34f84f30075009e022801f00020d041e8844f02d1000601680270001010e0688155080a001c0814027805a009c00f80450086045c7e482d2808712fc00f8027005a3a7466f8384805b009c00f80bb0662008a013c01f008a00d40168027017e02342a1809f00020114016947d008601a477e8022808700d41428042805b007c1438044803f007c022818f007a00b4277401f80ba01fc022818f00ce0af40a18023009200b401a80f9010210fc00f4081805a51f4022407f809200b402283c528f90176022818f00ce0af4024802d006a03a409c83c502fa0174078816e80cf01140c78049005a00d4a3e819f07460f1403f84f30b96043c055802d006a019c011407f808a03a41074049805a00d40878045004e0234024854309de08c4100803f027e03f411b821508f609a43da817b199e07c2024c045005a00d4013808d0ada0822016c10f008a0034016804901320204002859100fe02bc05480910af6507c1e780b5018e063409b846307be0982063c10f000a02042c885f30506116c35b800901a6055c0f4823d018e071a048c00d00920a64011407f805a02640248023001a043c022807f01223ccc334806881a70f1c84b40c78bc61e148444049801a00b4024810e8123043c0f4827b047a1d440e3404980023bf425e8cdf02b500b60068045009200b414c82910122008a055c1d3047a06c2048c0bf030213ca03fc023008a080413d807f06d616a4133400d801a1124024c04505221d44024400d801a0004226844701550036022840d022e043c06380d3001a056c048913f0265024605e8091039d031e022803d006102ae011810f008a026405587511e6605840a140ab821e099c333817680ff0804087814f00d10116005804504c5012e26b85d9078e02aa022c0f70bba012c03f80fb017e047c2c08269019e506c0ef86df01c2011406383050a3903860708264808b03fc7a880c7008a0f5207dc07f01ee00042238c8301b501fe02580f700fe113c090802305223ccc05d407f823e09b4342404b833a15dc2ee80f701fe01fc0118111023e09a4092804b0a66172c2da832f043e070c0bd8012809701fc01180f70bba044408f80cf01fe09a4092833f01b616c42e483f301f6012c24941258aee1774a0d85c902ee06840f78012822315dc33e84432835) (q (ReplayFast.packedGroup 5 0x340579105013202b400a83d9009a001200ac079001a12b418980af003a03fc021806f01160a6c06e8519002a03cc1ea803f276200f4012846700a5005600680af04ad003614d9105013214140568011003a00240008047011e17cc08780150816003200ac00901be03cc13e40118536007400a85030022009c14d807b01560004015808b011e00a49d04027853602ac855812f025a1adc94788c900f6140c25b80a50456009c01680b904a500b62a8864d0ca210a2013d35501c9004614d80070021005614d80070022009c00a800109210056052829b0156005406e814123220fda00ac01d011e03fc0f1829b00f60294055802d005600c402b801501c6154427284e70bc21944019c0ff09f2007c152832c80630a6c03d802b0376095a016c5051e3a0e648898056804f029414d807b0156007400980b100ea023c03380270a0a4e841cc90ff00520f5c1898076804f00ac2b5401d853600747e48046803b0a6c01680ad003a001c0938048803b0a6c01680ab000e004414d802d0152026400e80ab004e1cbc017c0990536001c08590770c620402013c29b005a02b405480270536140c25b86eb005602640d9804b19d2021a016c14b053500ae041807c804308b41bd40118a4241dc01081450091000e00184bf002201a434386850bae190c06a4023807a008a013c0130fc2016c013802b03c600b47dd84f70b2a00dc0d28131282608b4020802e805b078c02d8027005602140e68fbb060a13dc2ca857d034a0a8414f82d102760c5c03089e4805702d40eb402783ae016c2ca8027026e15dc0d281e3005600c401a802d065a0924019805100da073409482ab05420664012809b012500c602d8027026e15dc12481e300da16540d281cd005a0b44094832d03320e9c155809b01220152015c05b004e04dc2bb824903c601b42ca81a5042219f404c8317051601c401d809301222f94015814906f100ae5f18205180d009e02d859503c609a40138089005602cc0224027804e4c7c018826b04aa016c1088682804f00c4135825500b602640ff8211004e19a43318df0806b088401a403180b600c42ee809f0101016e02d81d6816b057c0ea40b3803207dc2bb8316805310b41cc910500523e62006c00d016d02c600080ee80fb01f408740298bae00a2046c08d012e0dc201ac123006901c6038803480df01bc01a406780ce00d2021c043006902be0588034815b111c01a40ab887600d2054c4510069029e08c803480eb01d401a40a581ae00d204bc0cf0069024e0538034812302b401a408f822600d2046c0cb0069022e086803480db01b405940838012056a040c0090a65) (ReplayFast.packedGroup 4 0x104b20a6a000c29b00021244001910501320a140d64003892200040b9809d035d0006248829b00020014015807f000500060028011003a3f84003800b0012000404a8059011e029c006812b02b204f4062400d814610040ee400b801a004c255830f00160a6c05485af15c2135c26c80148017003400984ab00160a6c0f1800f01521a1432183bb18cd003e00b800f00ae0362009c29b002642c4023401381320a6c005801117321f0c2d6801320710036005800500220074003800d014201ac02f80a70339004e002801107c21a4c35b88a7005e060a006c2830016007414d80a91cca1a0c31e80130032023c0064013837a0cb425f8038801b04dc135817a8017004c00e80b1011e15aa002c011000a0d4c14d91050132102c00680af0a0a02b4115856b09f20d5400985a30036002c03b401b815e08ac00d85e904920d5412e80ff02ce0f5c0fd8033072a0e7400f811d054618a401281e1012e09d2005c29b001a0c0405c84b7050200140578021001a0c0405c829b215602bc056808d0015008635b804f07fa008402b4005800a0a6c28280dd001a02bc056802700ca02e4057825d0852018c011402780e6059c1eb80c9007a139c1cd805d002b41a421440058536)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30231 : (runProg 6 (evenMask 217) (s30231,get4 s30231 0) p30231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [40] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h10 h12 h14 h16 h30 h64 h76 h78 h87 h88 h91 h92 h93 h124 h128
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u29 := (R u93 Z1466 93)
  have u95 := (R u93 (R u91 (R u87 Z1609 87) 91) 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30231 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1004,Z5203,Z1004,Z1004⟩,⟨Z2050,(R Z6220 u10 10),Z2050,Z2050⟩,⟨Z2764,Z7412,Z2764,Z2764⟩⟩,⟨⟨(R Z191 u76 76),Z4048,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1215,Z5344,Z1215,Z1215⟩,⟨Z2206,(R Z6794 u88 88),Z2206,Z2206⟩,⟨(R Z2889 u88 88),(R (R Z7654 u30 30) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z377 u16 16),Z4564,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1547 93),Z5495,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3203⟩,⟨⟨(R Z773 u95 95),Z4786,(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1876,Z5779,Z1876,Z1876⟩,⟨(R u113 Z2554 113),(R Z7279 u10 10),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3813,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1063 u23 23) u29 29),Z5239,(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z2066,(R (R Z6348 u64 64) u128 128),Z2066,Z2066⟩,⟨Z2783,(R Z7454 u30 30),Z2783,Z2783⟩⟩,⟨⟨Z263,Z4245,Z263,Z263⟩,⟨(R u91 Z1284 91),Z5386,(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u107 Z2235 107),(R (R Z6873 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z2973 124),(R (R Z7729 u64 64) u128 128),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z403 u88 88),Z4618,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R (R (R Z1673 u88 88) u92 92) u95 95) u128 128),Z5616,(R (R (R (R Z1673 u88 88) u92 92) u95 95) u128 128),(R (R (R (R Z1673 u88 88) u92 92) u95 95) u128 128)⟩,⟨Z2435,(R (R Z7106 u64 64) u128 128),Z2435,Z2435⟩,(R (R (R Z3262 u95 95) u123 123) u128 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4811,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1939,Z5807,Z1939,Z1939⟩,⟨Z2640,(R (R Z7308 u16 16) u88 88),Z2640,Z2640⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1102,Z5280,Z1102,Z1102⟩,⟨Z2087,(R (R (R Z6568 u64 64) u92 92) u128 128),Z2087,Z2087⟩,⟨Z2819,(R Z7532 u30 30),Z2819,Z2819⟩⟩,⟨⟨Z300,Z4312,Z300,Z300⟩,⟨Z1342,Z5433,Z1342,Z1342⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z6923 u16 16) u30 30),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u43 Z3011 43),(R Z7783 u30 30),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u107 Z551 107),Z4673,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1771,Z5638,Z1771,Z1771⟩,⟨(R u49 Z2505 49),(R (R (R Z7179 u10 10) u16 16) u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3375⟩,⟨⟨Z930,Z4864,Z930,Z930⟩,⟨Z1979,Z5837,Z1979,Z1979⟩,⟨(R u124 Z2669 124),(R (R Z7341 u16 16) u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3652⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3992,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R Z1143 u88 88),Z5302,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6761 u10 10),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2847,(R Z7599 u30 30),Z2847,Z2847⟩⟩,⟨⟨Z344,Z4364,Z344,Z344⟩,⟨(R u12 Z1427 12),Z5472,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2323 109),(R Z6962 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3143 109),(R (R Z7845 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u109 Z659 109),Z4718,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1833,Z5760,Z1833,Z1833⟩,⟨(R u113 Z2521 113),(R (R (R Z7228 u10 10) u88 88) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3452⟩,⟨⟨(R u87 Z981 87),Z4890,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1996,Z5871,Z1996,Z1996⟩,⟨(R u113 Z2719 113),(R Z7379 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1008,Z5209,Z1008,Z1008⟩,⟨Z2054,(R (R Z6258 u16 16) u30 30),Z2054,Z2054⟩,⟨Z2771,Z7421,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z200 1),Z4213,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1219,Z5350,Z1219,Z1219⟩,⟨(R u43 Z2217 43),(R (R Z6820 u30 30) u88 88),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u49 Z2902 49),(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z381,Z4572,Z381,Z381⟩,⟨(R u93 Z1554 93),Z5501,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 Z2360 109),Z7024,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3208 u128 128)⟩,⟨⟨Z811,Z4794,Z811,Z811⟩,⟨Z1884,Z5785,Z1884,Z1884⟩,⟨(R u113 Z2558 113),(R (R (R Z7289 u10 10) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1068 u23 23) u29 29),Z5243,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2075,(R (R Z6446 u64 64) u128 128),Z2075,Z2075⟩,⟨Z2787,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z277,Z4249,Z277,Z277⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5395,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2242,(R Z6892 u30 30),Z2242,Z2242⟩,⟨Z2979,(R (R (R (R Z7747 u64 64) u92 92) u95 95) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z437 65),Z4626,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5623,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7139 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3322⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4830,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1955,Z5813,Z1955,Z1955⟩,⟨(R Z2652 u60 60),(R Z7325 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3876,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1111,Z5286,Z1111,Z1111⟩,⟨Z2091,(R Z6590 u30 30),Z2091,Z2091⟩,⟨(R u87 Z2823 87),(R (R Z7560 u64 64) u128 128),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z328,Z4332,Z328,Z328⟩,⟨Z1353,Z5437,Z1353,Z1353⟩,⟨(R u45 Z2309 45),(R Z6928 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R (R Z7793 u30 30) u64 64) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4688,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1779,Z5643,Z1779,Z1779⟩,⟨(R u113 Z2509 113),(R (R Z7184 u10 10) u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3392⟩,⟨⟨Z934,Z4870,Z934,Z934⟩,⟨Z1984,Z5843,Z1984,Z1984⟩,⟨Z2673,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2673,Z2673⟩,Z3658⟩⟩,⟨⟨⟨Z160,Z4016,Z160,Z160⟩,⟨(R u87 Z1186 87),Z5308,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2155,(R (R Z6767 u16 16) u88 88),Z2155,Z2155⟩,⟨Z2856,(R (R Z7617 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨Z353,Z4444,Z353,Z353⟩,⟨(R u93 Z1499 93),Z5477,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2327 109),(R (R Z6973 u30 30) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R (R u14 (R Z692 u10 10) 14) u16 16) u30 30),Z4732,(R (R (R u14 (R Z692 u10 10) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u10 10) 14) u16 16) u30 30)⟩,⟨Z1853,Z5764,Z1853,Z1853⟩,⟨(R u49 Z2526 49),(R Z7244 u10 10),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3458⟩,⟨⟨Z992,Z4896,Z992,Z992⟩,⟨Z2018,(R Z5992 u92 92),Z2018,Z2018⟩,⟨Z2734,(R Z7385 u16 16),Z2734,Z2734⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3773,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1025,Z5215,Z1025,Z1025⟩,⟨Z2058,(R Z6280 u16 16),Z2058,Z2058⟩,⟨Z2775,(R (R Z7425 u30 30) u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z226 65),Z4220,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1223 u23 23),Z5375,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u43 Z2224 43),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2942 u123 123),(R (R (R Z7677 u64 64) u88 88) u128 128),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨Z388,Z4584,Z388,Z388⟩,⟨Z1582,Z5508,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7036 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3226⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4800,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1888,Z5791,Z1888,Z1888⟩,⟨(R u113 Z2602 113),(R (R Z7295 u16 16) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1077 93),Z5269,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2079,(R (R Z6458 u30 30) u88 88),Z2079,Z2079⟩,⟨Z2793,Z7484,Z2793,Z2793⟩⟩,⟨⟨Z289,Z4256,Z289,Z289⟩,⟨Z1311,Z5406,Z1311,Z1311⟩,⟨(R u43 Z2247 43),(R Z6904 u10 10),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z2985 124),(R (R (R Z7765 u64 64) u92 92) u128 128),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4632,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1731,Z5627,Z1731,Z1731⟩,⟨Z2483,(R (R (R Z7151 u64 64) u95 95) u128 128),Z2483,Z2483⟩,Z3339⟩,⟨⟨Z907,Z4834,Z907,Z907⟩,⟨Z1964,Z5819,Z1964,Z1964⟩,⟨Z2660,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2660,Z2660⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1129,Z5291,Z1129,Z1129⟩,⟨Z2095,(R Z6722 u30 30),Z2095,Z2095⟩,⟨(R u87 Z2832 87),(R (R Z7569 u30 30) u88 88),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z333,Z4346,Z333,Z333⟩,⟨(R u91 Z1400 91),Z5442,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u109 Z2313 109),Z6935,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128),(R (R Z7826 u64 64) u128 128),(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128),(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128)⟩⟩,⟨⟨(R (R u12 (R Z588 u10 10) 12) u16 16),Z4695,(R (R u12 (R Z588 u10 10) 12) u16 16),(R (R u12 (R Z588 u10 10) 12) u16 16)⟩,⟨Z1784,Z5649,Z1784,Z1784⟩,⟨(R u113 Z2513 113),(R (R Z7190 u10 10) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3399⟩,⟨⟨(R Z960 u27 27),Z4877,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1988,Z5855,Z1988,Z1988⟩,⟨(R u49 Z2687 49),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3674⟩⟩,⟨⟨⟨Z174,Z4029,Z174,Z174⟩,⟨(R (R (R u87 Z1195 87) u88 88) u95 95),Z5317,(R (R (R u87 Z1195 87) u88 88) u95 95),(R (R (R u87 Z1195 87) u88 88) u95 95)⟩,⟨Z2198,(R Z6774 u16 16),Z2198,Z2198⟩,⟨(R Z2864 u64 64),(R (R Z7629 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z359,Z4466,Z359,Z359⟩,⟨(R u93 Z1510 93),Z5483,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2331 45),(R (R Z6991 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R (R u14 (R Z696 u10 10) 14) u30 30),Z4774,(R (R u14 (R Z696 u10 10) 14) u30 30),(R (R u14 (R Z696 u10 10) 14) u30 30)⟩,⟨Z1861,Z5769,Z1861,Z1861⟩,⟨(R u49 Z2530 49),(R (R Z7253 u10 10) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3464⟩,⟨⟨Z996,Z4903,Z996,Z996⟩,⟨Z2032,(R Z6066 u30 30),Z2032,Z2032⟩,⟨Z2748,(R Z7392 u16 16),Z2748,Z2748⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1038 u88 88),Z5220,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2062,(R Z6312 u92 92),Z2062,Z2062⟩,⟨Z2779,(R (R Z7443 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨Z247,Z4234,Z247,Z247⟩,⟨Z1227,Z5380,Z1227,Z1227⟩,⟨(R u107 Z2228 107),(R Z6852 u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2964,(R (R (R Z7684 u64 64) u88 88) u128 128),Z2964,Z2964⟩⟩,⟨⟨Z397,Z4596,Z397,Z397⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5611,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7059 u16 16) u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z828 u76 76),Z4806,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨(R u109 Z1918 109),Z5798,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2614 113),(R Z7303 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1096,Z5273,Z1096,Z1096⟩,⟨Z2083,Z6520,Z2083,Z2083⟩,⟨(R Z2810 u23 23),(R (R Z7503 u30 30) u88 88),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z296,Z4284,Z296,Z296⟩,⟨(R (R Z1332 u10 10) u30 30),Z5411,(R (R Z1332 u10 10) u30 30),(R (R Z1332 u10 10) u30 30)⟩,⟨(R u107 Z2270 107),(R (R (R Z6916 u10 10) u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2989,(R Z7776 u30 30),Z2989,Z2989⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4652,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1756,Z5633,Z1756,Z1756⟩,⟨(R u49 Z2490 49),(R (R Z7171 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3357⟩,⟨⟨Z923,Z4860,Z923,Z923⟩,⟨Z1972,Z5827,Z1972,Z1972⟩,⟨(R u124 Z2665 124),(R (R Z7336 u16 16) u88 88),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3635⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,⟨Z1139,Z5297,Z1139,Z1139⟩,⟨Z2099,(R (R Z6747 u64 64) u128 128),Z2099,Z2099⟩,⟨Z2841,(R (R Z7587 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u87 Z340 87),Z4351,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R (R (R u91 Z1411 91) u92 92) u95 95) u123 123),Z5467,(R (R (R (R u91 Z1411 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1411 91) u92 92) u95 95) u123 123)⟩,⟨(R u109 Z2317 109),Z6943,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3134 109),Z7837,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4706,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u107 Z1818 107),Z5755,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2517 113),(R (R Z7215 u10 10) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3436⟩,⟨⟨(R u91 Z970 91),Z4883,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1992,Z5862,Z1992,Z1992⟩,⟨(R u113 Z2712 113),(R (R Z7368 u16 16) u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3682⟩⟩,⟨⟨⟨Z186,Z4034,Z186,Z186⟩,⟨(R (R (R u87 Z1199 87) u88 88) u95 95),Z5322,(R (R (R u87 Z1199 87) u88 88) u95 95),(R (R (R u87 Z1199 87) u88 88) u95 95)⟩,⟨Z2202,(R Z6781 u88 88),Z2202,Z2202⟩,⟨Z2869,(R (R (R Z7643 u30 30) u88 88) u92 92),Z2869,Z2869⟩⟩,⟨⟨Z366,Z4558,Z366,Z366⟩,⟨(R (R u93 Z1516 93) u95 95),Z5488,(R (R u93 Z1516 93) u95 95),(R (R u93 Z1516 93) u95 95)⟩,⟨(R u45 Z2335 45),(R Z7002 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3189⟩,⟨⟨(R Z747 u16 16),Z4780,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1869,Z5774,Z1869,Z1869⟩,⟨(R u113 Z2550 113),(R (R (R (R Z7264 u10 10) u30 30) u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3489⟩,⟨⟨Z1000,Z5199,Z1000,Z1000⟩,⟨Z2046,(R (R Z6170 u10 10) u16 16),Z2046,Z2046⟩,⟨Z2757,(R Z7399 u88 88),Z2757,Z2757⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3761,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1005,Z5204,Z1005,Z1005⟩,⟨Z2051,(R (R (R Z6229 u10 10) u64 64) u128 128),Z2051,Z2051⟩,⟨Z2768,(R Z7413 u92 92),Z2768,Z2768⟩⟩,⟨⟨(R Z192 u76 76),Z4192,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1216,Z5346,Z1216,Z1216⟩,⟨(R u43 Z2212 43),Z6801,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R Z7655 u30 30) u88 88),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R Z378 u16 16),Z4566,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1549 93),Z5497,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 Z2356 109),Z7016,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z774 u95 95),Z4789,(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1879,Z5781,Z1879,Z1879⟩,⟨(R u113 Z2555 113),(R (R (R Z7282 u10 10) u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3817,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1064 u23 23) u29 29),Z5240,(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z2067,(R Z6366 u30 30),Z2067,Z2067⟩,⟨Z2784,(R Z7455 u30 30),Z2784,Z2784⟩⟩,⟨⟨(R u14 Z267 14),Z4246,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1286 93),Z5389,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u107 Z2237 107),(R (R Z6880 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z2975 124),(R (R Z7732 u64 64) u128 128),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z404 u88 88),Z4620,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R (R Z1674 u92 92) u95 95) u128 128),Z5617,(R (R (R Z1674 u92 92) u95 95) u128 128),(R (R (R Z1674 u92 92) u95 95) u128 128)⟩,⟨(R Z2456 u64 64),(R (R Z7109 u30 30) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R (R Z3263 u95 95) u123 123)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4812,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1943,Z5809,Z1943,Z1943⟩,⟨Z2647,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2647,Z2647⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,Z5281,Z1105,Z1105⟩,⟨Z2088,(R Z6578 u30 30),Z2088,Z2088⟩,⟨(R u87 Z2820 87),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z309,Z4329,Z309,Z309⟩,⟨Z1350,Z5434,Z1350,Z1350⟩,⟨(R u45 Z2299 45),(R Z6925 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3016 43),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4675,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1774,Z5639,Z1774,Z1774⟩,⟨(R u113 Z2506 113),(R (R (R Z7180 u10 10) u16 16) u95 95),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3380⟩,⟨⟨Z931,Z4866,Z931,Z931⟩,⟨Z1981,Z5838,Z1981,Z1981⟩,⟨Z2670,(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),Z2670,Z2670⟩,Z3653⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4000,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R Z1144 u88 88),Z5303,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z6763 u10 10) u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2850,(R Z7600 u30 30),Z2850,Z2850⟩⟩,⟨⟨(R u87 Z345 87),Z4368,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u12 Z1430 12),Z5473,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2324 109),Z6967,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3145 109),(R (R Z7848 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4719,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1837,Z5761,Z1837,Z1837⟩,⟨Z2522,(R (R Z7234 u10 10) u88 88),Z2522,Z2522⟩,Z3454⟩,⟨⟨Z989,Z4892,Z989,Z989⟩,⟨Z2006,(R Z5966 u16 16),Z2006,Z2006⟩,⟨(R u113 Z2720 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3765,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1009,Z5212,Z1009,Z1009⟩,⟨Z2055,(R (R Z6260 u16 16) u30 30),Z2055,Z2055⟩,⟨Z2772,(R (R Z7422 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z206 1),Z4214,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1220,Z5351,Z1220,Z1220⟩,⟨(R u43 Z2221 43),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u49 Z2904 49),(R (R (R (R Z7666 u64 64) u88 88) u95 95) u128 128),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z383,Z4574,Z383,Z383⟩,⟨Z1556,Z5502,Z1556,Z1556⟩,⟨(R u109 Z2361 109),(R (R Z7026 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3209⟩,⟨⟨Z812,Z4795,Z812,Z812⟩,⟨Z1885,Z5788,Z1885,Z1885⟩,⟨(R u49 Z2576 49),(R (R (R Z7291 u10 10) u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3826,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 (R u87 Z1070 87) 93),Z5245,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z2076,(R (R Z6448 u64 64) u128 128),Z2076,Z2076⟩,⟨Z2789,(R (R Z7473 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨Z283,Z4251,Z283,Z283⟩,⟨(R u91 Z1296 91),Z5396,(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u43 Z2243 43),Z6897,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2982,(R (R (R Z7753 u64 64) u92 92) u128 128),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z440 65),Z4627,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5624,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2476,(R Z7140 u30 30),Z2476,Z2476⟩,Z3325⟩,⟨⟨Z894,Z4831,Z894,Z894⟩,⟨Z1956,Z5816,Z1956,Z1956⟩,⟨(R Z2653 u60 60),(R Z7327 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3877,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1114,Z5287,Z1114,Z1114⟩,⟨Z2092,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2092,Z2092⟩,⟨(R u87 Z2828 87),(R (R Z7563 u64 64) u128 128),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u87 Z329 87),Z4336,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1355 u92 92),Z5438,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2310 45),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R u124 (R (R Z3100 u92 92) u123 123) 124) u128 128),(R (R (R Z7795 u30 30) u64 64) u128 128),(R (R u124 (R (R Z3100 u92 92) u123 123) 124) u128 128),(R (R u124 (R (R Z3100 u92 92) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u12 Z573 12),Z4692,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1780,Z5645,Z1780,Z1780⟩,⟨(R u113 Z2510 113),(R (R Z7185 u10 10) u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3393⟩,⟨⟨(R (R Z957 u23 23) u27 27),Z4871,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1985,Z5845,Z1985,Z1985⟩,⟨(R u124 Z2674 124),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3660⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4020,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u87 Z1187 87),Z5309,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z2177 u10 10),(R (R Z6769 u16 16) u92 92),(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨Z2859,(R (R Z7622 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z354,Z4450,Z354,Z354⟩,⟨(R u93 Z1500 93),Z5479,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2328 109),(R Z6978 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3158⟩,⟨⟨(R (R u14 (R Z693 u10 10) 14) u16 16),Z4768,(R (R u14 (R Z693 u10 10) 14) u16 16),(R (R u14 (R Z693 u10 10) 14) u16 16)⟩,⟨Z1856,Z5766,Z1856,Z1856⟩,⟨(R u49 Z2527 49),(R (R (R Z7247 u10 10) u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3460⟩,⟨⟨Z993,Z4897,Z993,Z993⟩,⟨Z2020,(R Z6040 u16 16),Z2020,Z2020⟩,⟨Z2736,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2736,Z2736⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1031,Z5216,Z1031,Z1031⟩,⟨Z2059,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2059,Z2059⟩,⟨Z2776,(R Z7432 u88 88),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z227 65),Z4224,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1224 u23 23),Z5376,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u43 Z2225 43),(R Z6849 u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2946,(R (R (R Z7681 u64 64) u88 88) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z390,Z4586,Z390,Z390⟩,⟨(R (R (R Z1593 u23 23) u27 27) u29 29),Z5608,(R (R (R Z1593 u23 23) u27 27) u29 29),(R (R (R Z1593 u23 23) u27 27) u29 29)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7052 u10 10) u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4803,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1889,Z5792,Z1889,Z1889⟩,⟨(R u113 Z2604 113),(R (R Z7298 u16 16) u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3831,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 (R u87 Z1082 87) 93),Z5270,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z2080,(R (R Z6460 u30 30) u88 88),Z2080,Z2080⟩,⟨Z2795,(R (R Z7485 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨Z292,Z4274,Z292,Z292⟩,⟨Z1316,Z5407,Z1316,Z1316⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R Z6905 u10 10) u88 88),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u124 Z2986 124),(R (R (R Z7768 u64 64) u92 92) u128 128),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4636,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1742,Z5628,Z1742,Z1742⟩,⟨(R Z2484 u128 128),(R (R Z7157 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3351⟩,⟨⟨Z920,Z4836,Z920,Z920⟩,⟨Z1965,Z5823,Z1965,Z1965⟩,⟨Z2661,(R (R Z7332 u16 16) u88 88),Z2661,Z2661⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1130,Z5293,Z1130,Z1130⟩,⟨Z2096,(R (R Z6730 u64 64) u128 128),Z2096,Z2096⟩,⟨(R u87 Z2833 87),(R Z7576 u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u87 Z334 87),Z4348,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R (R (R u91 Z1408 91) u92 92) u95 95) u123 123),Z5464,(R (R (R (R u91 Z1408 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1408 91) u92 92) u95 95) u123 123)⟩,⟨(R u109 Z2314 109),(R Z6936 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3105,(R (R Z7829 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4696,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u43 Z1789 43),Z5652,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2514 113),(R (R Z7193 u10 10) u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3432⟩,⟨⟨(R u91 (R u87 Z967 87) 91),Z4878,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1989,Z5856,Z1989,Z1989⟩,⟨(R u49 Z2688 49),(R (R (R Z7362 u16 16) u30 30) u95 95),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3675⟩⟩,⟨⟨⟨Z177,Z4030,Z177,Z177⟩,⟨(R (R (R u87 Z1196 87) u88 88) u95 95),Z5318,(R (R (R u87 Z1196 87) u88 88) u95 95),(R (R (R u87 Z1196 87) u88 88) u95 95)⟩,⟨Z2199,(R Z6775 u16 16),Z2199,Z2199⟩,⟨(R Z2865 u64 64),(R (R Z7631 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z360,Z4468,Z360,Z360⟩,⟨(R (R u93 Z1513 93) u95 95),Z5484,(R (R u93 Z1513 93) u95 95),(R (R u93 Z1513 93) u95 95)⟩,⟨(R u45 Z2332 45),(R (R Z6992 u30 30) u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R (R (R u14 (R Z697 u10 10) 14) u16 16) u30 30),Z4776,(R (R (R u14 (R Z697 u10 10) 14) u16 16) u30 30),(R (R (R u14 (R Z697 u10 10) 14) u16 16) u30 30)⟩,⟨Z1862,Z5770,Z1862,Z1862⟩,⟨(R u49 Z2531 49),(R (R (R (R Z7256 u10 10) u64 64) u92 92) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3465⟩,⟨⟨Z997,Z5193,Z997,Z997⟩,⟨Z2041,(R Z6068 u30 30),Z2041,Z2041⟩,⟨Z2749,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2749,Z2749⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5221,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2063,(R Z6314 u30 30),Z2063,Z2063⟩,⟨Z2780,(R Z7448 u92 92),Z2780,Z2780⟩⟩,⟨⟨(R u14 Z258 14),Z4236,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1254,Z5381,Z1254,Z1254⟩,⟨(R u107 Z2230 107),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2965,(R (R (R Z7687 u64 64) u88 88) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R Z400 u88 88),Z4600,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5612,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7062 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4807,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R u109 Z1924 109),Z5803,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2617 113),(R Z7304 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3855,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1098,Z5275,Z1098,Z1098⟩,⟨Z2084,(R (R Z6532 u64 64) u128 128),Z2084,Z2084⟩,⟨Z2815,(R (R (R Z7511 u64 64) u88 88) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R Z297 u78 78),Z4288,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1333 u10 10) u30 30),Z5413,(R (R Z1333 u10 10) u30 30),(R (R Z1333 u10 10) u30 30)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6917 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z2990,(R Z7777 u30 30),Z2990,Z2990⟩⟩,⟨⟨Z512,Z4656,Z512,Z512⟩,⟨Z1768,Z5634,Z1768,Z1768⟩,⟨(R u49 Z2491 49),(R (R Z7175 u10 10) u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3359⟩,⟨⟨Z926,Z4861,Z926,Z926⟩,⟨Z1973,Z5828,Z1973,Z1973⟩,⟨Z2666,(R (R Z7337 u16 16) u88 88),Z2666,Z2666⟩,Z3637⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3886,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1140,Z5298,Z1140,Z1140⟩,⟨Z2100,(R Z6749 u10 10),Z2100,Z2100⟩,⟨Z2843,(R (R Z7588 u30 30) u92 92),Z2843,Z2843⟩⟩,⟨⟨Z341,Z4352,Z341,Z341⟩,⟨(R (R (R u91 Z1412 91) u95 95) u123 123),Z5468,(R (R (R u91 Z1412 91) u95 95) u123 123),(R (R (R u91 Z1412 91) u95 95) u123 123)⟩,⟨(R u109 Z2319 109),(R (R Z6945 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3137 109),(R (R Z7839 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4708,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R u107 Z1819 107),Z5756,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2518 113),(R Z7223 u10 10),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3437⟩,⟨⟨(R u91 Z971 91),Z4887,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1993,Z5864,Z1993,Z1993⟩,⟨(R u113 Z2713 113),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3683⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4036,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1212,Z5325,Z1212,Z1212⟩,⟨Z2203,(R Z6784 u30 30),Z2203,Z2203⟩,⟨Z2872,(R (R Z7648 u88 88) u92 92),Z2872,Z2872⟩⟩,⟨⟨Z369,Z4559,Z369,Z369⟩,⟨(R u93 Z1517 93),Z5492,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z7003 u30 30),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3191⟩,⟨⟨(R Z748 u16 16),Z4782,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1870,Z5775,Z1870,Z1870⟩,⟨(R u113 Z2551 113),(R (R (R (R Z7271 u10 10) u64 64) u95 95) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3491⟩,⟨⟨Z1001,Z5200,Z1001,Z1001⟩,⟨Z2047,(R (R Z6198 u10 10) u30 30),Z2047,Z2047⟩,⟨Z2759,Z7406,Z2759,Z2759⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3762,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1006,Z5206,Z1006,Z1006⟩,⟨Z2052,(R (R (R Z6230 u10 10) u64 64) u128 128),Z2052,Z2052⟩,⟨Z2769,(R Z7414 u30 30),Z2769,Z2769⟩⟩,⟨⟨(R Z193 u76 76),Z4196,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1217,Z5347,Z1217,Z1217⟩,⟨(R u43 Z2213 43),(R (R Z6805 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z7656 u30 30) u88 88),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R Z379 u16 16),Z4568,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1550 93),Z5498,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u109 Z2357 109),(R (R Z7021 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z775 u95 95),Z4791,(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1880,Z5782,Z1880,Z1880⟩,⟨(R u113 Z2556 113),(R (R (R Z7286 u10 10) u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3818,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1065 u23 23),Z5241,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2068,(R Z6416 u30 30),Z2068,Z2068⟩,⟨Z2785,(R Z7456 u30 30),Z2785,Z2785⟩⟩,⟨⟨Z270,Z4247,Z270,Z270⟩,⟨(R u93 Z1287 93),Z5391,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u107 Z2239 107),(R (R Z6882 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z2976 124),(R (R Z7737 u30 30) u92 92),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z405 u88 88),Z4624,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R (R (R Z1675 u88 88) u95 95) u128 128),Z5619,(R (R (R Z1675 u88 88) u95 95) u128 128),(R (R (R Z1675 u88 88) u95 95) u128 128)⟩,⟨(R Z2457 u16 16),(R (R (R Z7117 u64 64) u88 88) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3318⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4828,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1949,Z5810,Z1949,Z1949⟩,⟨(R Z2650 u60 60),(R (R Z7320 u16 16) u88 88),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1107,Z5283,Z1107,Z1107⟩,⟨Z2089,(R Z6586 u30 30),Z2089,Z2089⟩,⟨Z2821,(R (R Z7551 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R Z321 u23 23),Z4330,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1351,Z5435,Z1351,Z1351⟩,⟨(R u45 Z2300 45),(R Z6926 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3021 u27 27) u60 60),(R Z7787 u30 30),(R (R Z3021 u27 27) u60 60),(R (R Z3021 u27 27) u60 60)⟩⟩,⟨⟨(R u107 Z556 107),Z4676,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1775,Z5641,Z1775,Z1775⟩,⟨(R u113 Z2507 113),(R (R Z7181 u10 10) u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3382⟩,⟨⟨Z932,Z4867,Z932,Z932⟩,⟨Z1982,Z5839,Z1982,Z1982⟩,⟨(R u124 Z2671 124),(R (R Z7344 u16 16) u30 30),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3654⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4010,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1145 u88 88),Z5305,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6764 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2852,(R Z7601 u30 30),Z2852,Z2852⟩⟩,⟨⟨(R u87 Z346 87),Z4430,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u93 Z1497 93),Z5475,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2325 109),(R (R Z6970 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7850 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4720,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1849,Z5762,Z1849,Z1849⟩,⟨(R u49 Z2523 49),(R (R Z7236 u10 10) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3455⟩,⟨⟨Z990,Z4893,Z990,Z990⟩,⟨Z2012,Z5972,Z2012,Z2012⟩,⟨(R u113 Z2726 113),(R Z7383 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3767,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1018,Z5213,Z1018,Z1018⟩,⟨Z2056,(R Z6270 u16 16),Z2056,Z2056⟩,⟨Z2773,(R Z7423 u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z221 65),Z4215,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1221,Z5373,Z1221,Z1221⟩,⟨(R u43 Z2222 43),(R (R Z6839 u30 30) u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2924 113),(R (R (R Z7672 u64 64) u88 88) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z384,Z4576,Z384,Z384⟩,⟨Z1563,Z5504,Z1563,Z1563⟩,⟨(R u109 Z2363 109),(R (R Z7033 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3210 u128 128)⟩,⟨⟨Z813,Z4797,Z813,Z813⟩,⟨Z1886,Z5789,Z1886,Z1886⟩,⟨(R u49 Z2579 49),(R (R (R Z7292 u10 10) u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3827,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1071 87),Z5246,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2077,(R Z6452 u88 88),Z2077,Z2077⟩,⟨Z2790,(R (R Z7478 u64 64) u128 128),Z2790,Z2790⟩⟩,⟨⟨Z285,Z4252,Z285,Z285⟩,⟨Z1307,Z5401,Z1307,Z1307⟩,⟨(R u43 Z2244 43),(R (R Z6900 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z2983 124),(R (R (R Z7758 u64 64) u92 92) u128 128),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z495,Z4628,Z495,Z495⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5625,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2479,(R Z7141 u30 30),Z2479,Z2479⟩,Z3328⟩,⟨⟨Z901,Z4832,Z901,Z901⟩,⟨Z1959,Z5817,Z1959,Z1959⟩,⟨(R Z2654 u60 60),(R Z7328 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1127,Z5288,Z1127,Z1127⟩,⟨Z2093,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2093,Z2093⟩,⟨(R u87 Z2829 87),(R Z7567 u88 88),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z330,Z4340,Z330,Z330⟩,⟨(R Z1356 u92 92),Z5439,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2311 45),Z6933,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R u124 (R (R Z3101 u92 92) u123 123) 124) u128 128),(R (R (R Z7796 u30 30) u64 64) u128 128),(R (R u124 (R (R Z3101 u92 92) u123 123) 124) u128 128),(R (R u124 (R (R Z3101 u92 92) u123 123) 124) u128 128)⟩⟩,⟨⟨(R (R u12 (R Z586 u10 10) 12) u16 16),Z4693,(R (R u12 (R Z586 u10 10) 12) u16 16),(R (R u12 (R Z586 u10 10) 12) u16 16)⟩,⟨Z1781,Z5646,Z1781,Z1781⟩,⟨(R u113 Z2511 113),(R (R (R (R Z7187 u10 10) u16 16) u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3394⟩,⟨⟨(R (R Z958 u23 23) u27 27),Z4874,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1986,Z5849,Z1986,Z1986⟩,⟨Z2677,(R (R Z7356 u16 16) u92 92),Z2677,Z2677⟩,Z3671⟩⟩,⟨⟨⟨Z164,Z4026,Z164,Z164⟩,⟨(R u87 Z1190 87),Z5312,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z2178 u10 10),(R (R Z6770 u16 16) u30 30),(R Z2178 u10 10),(R Z2178 u10 10)⟩,⟨(R Z2861 u64 64),(R (R Z7626 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z356,Z4452,Z356,Z356⟩,⟨(R u93 Z1501 93),Z5480,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨Z2329,(R (R (R Z6981 u64 64) u88 88) u128 128),Z2329,Z2329⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R (R u14 (R Z694 u10 10) 14) u16 16) u30 30),Z4769,(R (R (R u14 (R Z694 u10 10) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u10 10) 14) u16 16) u30 30)⟩,⟨Z1858,Z5767,Z1858,Z1858⟩,⟨(R u49 Z2528 49),(R (R (R Z7248 u10 10) u30 30) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3462⟩,⟨⟨Z994,Z4899,Z994,Z994⟩,⟨Z2021,Z6044,Z2021,Z2021⟩,⟨Z2737,(R Z7388 u16 16),Z2737,Z2737⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5217,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2060,Z6300,Z2060,Z2060⟩,⟨Z2777,(R (R (R Z7433 u64 64) u88 88) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z239 65),Z4228,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1225 u23 23),Z5377,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u107 Z2226 107),(R Z6850 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2953,(R Z7682 u88 88),Z2953,Z2953⟩⟩,⟨⟨Z392,Z4588,Z392,Z392⟩,⟨Z1625,Z5609,Z1625,Z1625⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7055 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4804,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1890,Z5795,Z1890,Z1890⟩,⟨(R u113 Z2605 113),(R Z7301 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3843,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 (R u87 Z1083 87) 93),Z5271,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2081,(R (R (R Z6490 u64 64) u88 88) u128 128),Z2081,Z2081⟩,⟨Z2801,(R (R Z7488 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R Z294 u78 78),Z4276,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1322,Z5408,Z1322,Z1322⟩,⟨(R u43 (R u12 Z2251 12) 43),(R (R Z6907 u10 10) u92 92),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u124 Z2987 124),(R (R Z7772 u30 30) u95 95),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4644,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1754,Z5630,Z1754,Z1754⟩,⟨(R Z2485 u128 128),(R (R Z7162 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3352⟩,⟨⟨Z921,Z4837,Z921,Z921⟩,⟨Z1967,Z5824,Z1967,Z1967⟩,⟨(R u124 Z2662 124),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1131,Z5294,Z1131,Z1131⟩,⟨Z2097,(R Z6732 u16 16),Z2097,Z2097⟩,⟨Z2834,(R (R (R Z7577 u64 64) u88 88) u128 128),Z2834,Z2834⟩⟩,⟨⟨Z335,Z4349,Z335,Z335⟩,⟨(R (R (R (R u91 Z1409 91) u92 92) u95 95) u123 123),Z5465,(R (R (R (R u91 Z1409 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1409 91) u92 92) u95 95) u123 123)⟩,⟨(R u109 Z2315 109),(R Z6937 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 Z3108 45),(R (R Z7831 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R u12 (R Z591 u10 10) 12) u16 16),Z4702,(R (R u12 (R Z591 u10 10) 12) u16 16),(R (R u12 (R Z591 u10 10) 12) u16 16)⟩,⟨(R u43 Z1801 43),Z5753,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2515 113),(R Z7198 u10 10),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3433⟩,⟨⟨(R u87 Z968 87),Z4881,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1990,Z5858,Z1990,Z1990⟩,⟨(R u49 Z2694 49),(R (R Z7365 u16 16) u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3677⟩⟩,⟨⟨⟨Z179,Z4031,Z179,Z179⟩,⟨(R (R u87 Z1197 87) u88 88),Z5319,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2200,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2200,Z2200⟩,⟨(R Z2866 u64 64),(R Z7639 u88 88),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z363,Z4556,Z363,Z363⟩,⟨(R (R u93 Z1514 93) u95 95),Z5486,(R (R u93 Z1514 93) u95 95),(R (R u93 Z1514 93) u95 95)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6997 u92 92),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R Z3183 u30 30)⟩,⟨⟨Z724,Z4778,Z724,Z724⟩,⟨Z1863,Z5772,Z1863,Z1863⟩,⟨(R u49 Z2532 49),(R (R Z7259 u10 10) u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3467⟩,⟨⟨Z998,Z5195,Z998,Z998⟩,⟨Z2043,Z6088,Z2043,Z2043⟩,⟨Z2750,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2750,Z2750⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3810,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5237,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2064,(R Z6316 u30 30),Z2064,Z2064⟩,⟨Z2781,(R Z7449 u92 92),Z2781,Z2781⟩⟩,⟨⟨(R u14 Z261 14),Z4238,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5382,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R u107 Z2232 107),(R (R (R Z6862 u64 64) u95 95) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2968 u60 60),(R (R (R Z7696 u64 64) u92 92) u128 128),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z401,Z4604,Z401,Z401⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5613,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R (R (R Z3260 u95 95) u123 123) u128 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4808,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1925 109),Z5805,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2626 u123 123),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1099,Z5276,Z1099,Z1099⟩,⟨Z2085,(R (R Z6534 u30 30) u92 92),Z2085,Z2085⟩,⟨(R u87 Z2817 87),(R Z7526 u92 92),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z298 u78 78),Z4296,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1339,Z5414,Z1339,Z1339⟩,⟨(R u107 Z2273 107),(R Z6919 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2991,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4668,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1769,Z5636,Z1769,Z1769⟩,⟨(R u49 Z2495 49),(R (R (R Z7176 u10 10) u16 16) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3372⟩,⟨⟨Z927,Z4862,Z927,Z927⟩,⟨Z1975,Z5830,Z1975,Z1975⟩,⟨Z2667,(R (R Z7338 u16 16) u88 88),Z2667,Z2667⟩,Z3639⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3984,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1141,Z5299,Z1141,Z1141⟩,⟨Z2101,(R Z6757 u10 10),Z2101,Z2101⟩,⟨Z2844,(R Z7593 u92 92),Z2844,Z2844⟩⟩,⟨⟨(R u87 Z342 87),Z4356,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1424,Z5469,Z1424,Z1424⟩,⟨(R u109 Z2320 109),(R Z6959 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3139 109),(R (R Z7841 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4716,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u107 Z1827 107),Z5757,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2519 113),(R (R (R Z7226 u10 10) u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3439⟩,⟨⟨(R u91 (R u87 Z979 87) 91),Z4888,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1994,Z5865,Z1994,Z1994⟩,⟨(R u113 Z2714 113),(R (R Z7373 u16 16) u95 95),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3684⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4044,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1213,Z5326,Z1213,Z1213⟩,⟨Z2204,Z6788,Z2204,Z2204⟩,⟨Z2878,(R (R (R (R Z7651 u64 64) u88 88) u92 92) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z372,Z4560,Z372,Z372⟩,⟨(R (R u93 Z1518 93) u95 95),Z5493,(R (R u93 Z1518 93) u95 95),(R (R u93 Z1518 93) u95 95)⟩,⟨(R u45 Z2337 45),(R Z7004 u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3201⟩,⟨⟨(R Z749 u16 16),Z4783,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1873,Z5777,Z1873,Z1873⟩,⟨(R u113 Z2552 113),(R Z7276 u10 10),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3495⟩,⟨⟨Z1002,Z5201,Z1002,Z1002⟩,⟨Z2048,(R Z6210 u10 10),Z2048,Z2048⟩,⟨Z2762,(R (R Z7410 u64 64) u128 128),Z2762,Z2762⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1007,Z5207,Z1007,Z1007⟩,⟨Z2053,(R (R Z6254 u16 16) u92 92),Z2053,Z2053⟩,⟨Z2770,Z7419,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z195 1),Z4204,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1218,Z5348,Z1218,Z1218⟩,⟨(R u43 Z2214 43),(R Z6809 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z2892 u88 88) u128 128),(R (R Z7657 u30 30) u88 88),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z380,Z4570,Z380,Z380⟩,⟨(R u93 Z1552 93),Z5499,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u109 Z2358 109),Z7023,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z776 u95 95),Z4793,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1882,Z5784,Z1882,Z1882⟩,⟨(R u113 Z2557 113),(R Z7288 u10 10),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1067 u29 29),Z5242,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2069,Z6436,Z2069,Z2069⟩,⟨Z2786,(R Z7457 u30 30),Z2786,Z2786⟩⟩,⟨⟨Z276,Z4248,Z276,Z276⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5392,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6885 u16 16),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z2978,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z434 65),Z4625,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R (R Z1676 u88 88) u92 92) u95 95) u128 128),Z5621,(R (R (R (R Z1676 u88 88) u92 92) u95 95) u128 128),(R (R (R (R Z1676 u88 88) u92 92) u95 95) u128 128)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7138 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3321⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4829,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1953,Z5812,Z1953,Z1953⟩,⟨Z2651,(R (R Z7323 u16 16) u30 30),Z2651,Z2651⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1108,Z5284,Z1108,Z1108⟩,⟨Z2090,(R Z6588 u30 30),Z2090,Z2090⟩,⟨(R u87 Z2822 87),(R (R Z7556 u64 64) u128 128),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z323 u23 23),Z4331,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1352,Z5436,Z1352,Z1352⟩,⟨(R u45 Z2301 45),(R Z6927 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3092 124),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4680,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1778,Z5642,Z1778,Z1778⟩,⟨(R u113 Z2508 113),(R (R Z7182 u10 10) u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3388⟩,⟨⟨Z933,Z4868,Z933,Z933⟩,⟨Z1983,Z5842,Z1983,Z1983⟩,⟨(R u124 Z2672 124),(R Z7347 u16 16),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3656⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4012,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1147 u88 88),Z5306,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6766 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2853,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨Z348,Z4432,Z348,Z348⟩,⟨(R u93 Z1498 93),Z5476,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2326 109),(R (R Z6972 u88 88) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7851 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4730,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1850,Z5763,Z1850,Z1850⟩,⟨(R u49 Z2525 49),(R (R (R (R Z7237 u10 10) u64 64) u88 88) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3456⟩,⟨⟨Z991,Z4894,Z991,Z991⟩,⟨Z2017,(R Z5984 u88 88),Z2017,Z2017⟩,⟨Z2731,(R Z7384 u16 16),Z2731,Z2731⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3771,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1019,Z5214,Z1019,Z1019⟩,⟨Z2057,(R Z6272 u16 16),Z2057,Z2057⟩,⟨Z2774,(R (R Z7424 u88 88) u92 92),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z225 65),Z4216,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1222 u23 23),Z5374,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u43 Z2223 43),(R Z6843 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2928 113),(R Z7675 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z386,Z4582,Z386,Z386⟩,⟨(R Z1571 u78 78),Z5505,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R Z2381 u78 78),(R (R Z7035 u64 64) u128 128),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3211⟩,⟨⟨Z823,Z4798,Z823,Z823⟩,⟨Z1887,Z5790,Z1887,Z1887⟩,⟨(R u49 Z2588 49),(R Z7294 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1072 87),Z5268,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2078,(R (R Z6456 u88 88) u92 92),Z2078,Z2078⟩,⟨Z2792,(R (R Z7482 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨Z286,Z4254,Z286,Z286⟩,⟨Z1309,Z5403,Z1309,Z1309⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R Z6901 u10 10) u16 16),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u124 Z2984 124),(R (R (R Z7762 u64 64) u92 92) u128 128),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z505,Z4630,Z505,Z505⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5626,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2482 u128 128),(R (R (R Z7144 u30 30) u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3337⟩,⟨⟨Z906,Z4833,Z906,Z906⟩,⟨Z1962,Z5818,Z1962,Z1962⟩,⟨(R u124 Z2659 124),(R Z7330 u16 16),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1128,Z5290,Z1128,Z1128⟩,⟨Z2094,(R Z6715 u16 16),Z2094,Z2094⟩,⟨(R u87 Z2831 87),(R (R Z7568 u88 88) u92 92),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u87 Z332 87),Z4344,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1359 u92 92),Z5441,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2312 45),(R Z6934 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R (R Z3102 u92 92) u123 123) 124),(R (R Z7822 u64 64) u128 128),(R u124 (R (R Z3102 u92 92) u123 123) 124),(R u124 (R (R Z3102 u92 92) u123 123) 124)⟩⟩,⟨⟨(R (R u12 (R Z587 u10 10) 12) u16 16),Z4694,(R (R u12 (R Z587 u10 10) 12) u16 16),(R (R u12 (R Z587 u10 10) 12) u16 16)⟩,⟨Z1782,Z5648,Z1782,Z1782⟩,⟨(R u113 Z2512 113),(R Z7189 u10 10),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3395⟩,⟨⟨(R Z959 u23 23),Z4875,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1987,Z5853,Z1987,Z1987⟩,⟨(R u49 Z2682 49),(R (R Z7358 u16 16) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3672⟩⟩,⟨⟨⟨Z173,Z4028,Z173,Z173⟩,⟨(R u87 Z1193 87),Z5314,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2197,(R Z6773 u16 16),Z2197,Z2197⟩,⟨(R Z2862 u64 64),Z7628,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z357,Z4464,Z357,Z357⟩,⟨(R u93 Z1509 93),Z5482,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2330 45),Z6988,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z4771,(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨Z1859,Z5768,Z1859,Z1859⟩,⟨(R u49 Z2529 49),(R (R Z7251 u10 10) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3463⟩,⟨⟨Z995,Z4900,Z995,Z995⟩,⟨Z2026,Z6052,Z2026,Z2026⟩,⟨Z2746,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2746,Z2746⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3795,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5218,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2061,(R Z6304 u88 88),Z2061,Z2061⟩,⟨Z2778,Z7440,Z2778,Z2778⟩⟩,⟨⟨Z244,Z4232,Z244,Z244⟩,⟨(R Z1226 u23 23),Z5378,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u107 Z2227 107),(R Z6851 u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2956,(R Z7683 u88 88),Z2956,Z2956⟩⟩,⟨⟨Z394,Z4592,Z394,Z394⟩,⟨Z1630,Z5610,Z1630,Z1630⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7056 u16 16) u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z827 u78 78),Z4805,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u45 Z1892 45),Z5797,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2613 113),(R Z7302 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3847,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1095,Z5272,Z1095,Z1095⟩,⟨Z2082,(R (R (R Z6492 u64 64) u88 88) u128 128),Z2082,Z2082⟩,⟨Z2804,(R (R Z7500 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨(R Z295 u78 78),Z4280,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1330 u10 10) u30 30),Z5410,(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨(R u107 Z2269 107),(R Z6913 u10 10),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z2988 124),(R (R (R (R Z7775 u30 30) u64 64) u95 95) u128 128),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z510 u78 78),Z4648,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1755,Z5631,Z1755,Z1755⟩,⟨(R Z2486 u128 128),(R (R Z7169 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3353⟩,⟨⟨Z922,Z4859,Z922,Z922⟩,⟨Z1968,Z5826,Z1968,Z1968⟩,⟨(R u124 Z2663 124),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3884,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1138,Z5296,Z1138,Z1138⟩,⟨Z2098,(R Z6739 u30 30),Z2098,Z2098⟩,⟨Z2840,Z7584,Z2840,Z2840⟩⟩,⟨⟨(R u87 Z336 87),Z4350,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R (R u91 Z1410 91) u92 92) u123 123),Z5466,(R (R (R u91 Z1410 91) u92 92) u123 123),(R (R (R u91 Z1410 91) u92 92) u123 123)⟩,⟨(R u109 Z2316 109),Z6942,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3117 45),(R (R Z7836 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z618,Z4704,Z618,Z618⟩,⟨(R u107 Z1815 107),Z5754,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2516 113),(R (R (R Z7201 u10 10) u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3434⟩,⟨⟨(R u87 Z969 87),Z4882,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1991,Z5859,Z1991,Z1991⟩,⟨(R u113 Z2708 113),(R (R Z7366 u16 16) u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3680⟩⟩,⟨⟨⟨Z180,Z4032,Z180,Z180⟩,⟨(R (R (R u87 Z1198 87) u88 88) u95 95),Z5321,(R (R (R u87 Z1198 87) u88 88) u95 95),(R (R (R u87 Z1198 87) u88 88) u95 95)⟩,⟨Z2201,Z6779,Z2201,Z2201⟩,⟨Z2867,(R (R (R Z7642 u64 64) u88 88) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z365,Z4557,Z365,Z365⟩,⟨(R (R u93 Z1515 93) u95 95),Z5487,(R (R u93 Z1515 93) u95 95),(R (R u93 Z1515 93) u95 95)⟩,⟨(R u45 Z2334 45),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R Z746 u16 16),Z4779,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1866,Z5773,Z1866,Z1866⟩,⟨(R u113 Z2549 113),(R (R Z7263 u10 10) u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3488⟩,⟨⟨Z999,Z5198,Z999,Z999⟩,⟨Z2044,(R (R Z6100 u64 64) u128 128),Z2044,Z2044⟩,⟨Z2754,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2754,Z2754⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3811,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1042,Z5238,Z1042,Z1042⟩,⟨Z2065,Z6336,Z2065,Z2065⟩,⟨Z2782,(R (R (R Z7452 u64 64) u92 92) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u14 Z262 14),Z4240,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u91 Z1283 91),Z5384,(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u107 Z2234 107),Z6863,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2971,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2971,Z2971⟩⟩,⟨⟨(R Z402 u88 88),Z4616,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R (R Z1672 u88 88) u92 92) u95 95),Z5615,(R (R (R Z1672 u88 88) u92 92) u95 95),(R (R (R Z1672 u88 88) u92 92) u95 95)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7098 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4809,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1931 109),Z5806,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2628,(R Z7307 u16 16),Z2628,Z2628⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1101,Z5278,Z1101,Z1101⟩,⟨Z2086,(R Z6556 u92 92),Z2086,Z2086⟩,⟨Z2818,(R (R (R Z7530 u64 64) u92 92) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R Z299 u78 78),Z4308,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1340,Z5417,Z1340,Z1340⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z6920 u16 16) u88 88),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z2997,(R Z7782 u30 30),Z2997,Z2997⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4672,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1770,Z5637,Z1770,Z1770⟩,⟨(R u49 Z2496 49),(R (R (R Z7178 u10 10) u16 16) u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3373⟩,⟨⟨Z928,Z4863,Z928,Z928⟩,⟨Z1976,Z5834,Z1976,Z1976⟩,⟨(R u124 Z2668 124),(R (R Z7339 u16 16) u88 88),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3641⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3988,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R Z1142 u88 88),Z5301,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6758 u10 10),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2846,(R (R (R Z7596 u64 64) u92 92) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u87 Z343 87),Z4362,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u12 Z1425 12),Z5471,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2322 109),(R Z6961 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7842 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 Z657 109),Z4717,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u107 Z1828 107),Z5759,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2520 113),(R (R Z7227 u10 10) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3451⟩,⟨⟨(R u91 (R u87 Z980 87) 91),Z4889,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1995,Z5868,Z1995,Z1995⟩,⟨(R u113 Z2718 113),(R (R (R (R Z7376 u16 16) u64 64) u95 95) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3686⟩⟩,⟨⟨⟨Z190,Z4046,Z190,Z190⟩,⟨Z1214,Z5342,Z1214,Z1214⟩,⟨Z2205,(R (R Z6792 u64 64) u128 128),Z2205,Z2205⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z7653 u30 30) u88 88),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z375 u16 16),Z4562,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1546 93),Z5494,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z7005 u30 30),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3202⟩,⟨⟨Z772,Z4784,Z772,Z772⟩,⟨Z1875,Z5778,Z1875,Z1875⟩,⟨(R u113 Z2553 113),(R (R (R Z7277 u10 10) u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3496⟩,⟨⟨Z1003,Z5202,Z1003,Z1003⟩,⟨Z2049,(R Z6218 u10 10),Z2049,Z2049⟩,⟨Z2763,(R Z7411 u88 88),Z2763,Z2763⟩,Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30231 ok30231)
