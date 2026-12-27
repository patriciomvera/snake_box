import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1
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
private def s32470 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94560953065500) (lf 57349) (lf 57349)) (node (lf 130303739125925) (lf 8265006135112823734324) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085573321) (lf 8707709956493916209164) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192107241) (lf 114361826410556) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1646729) (lf 1116999922857476160) (lf 1646729) (lf 1646729)) (node (lf 134702591025317) (lf 9150593976835685220424) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564368585) (lf 828750302298963988) (lf 14564368585) (lf 14564368585)) (lf 9187586568371679461560)) (node (node (lf 10805715081) (lf 9297969740255699828752) (lf 10805715081) (lf 10805715081)) (node (lf 139100905971885) (lf 134154579869812) (lf 139100905971885) (lf 139100905971885)) (node (lf 1990885) (lf 1062947379332612146) (lf 1990885) (lf 1990885)) (lf 3457297)) (node (node (lf 12953329809) (lf 1117002666804314140) (lf 12953329809) (lf 12953329809)) (node (lf 8560262142083443769540) (lf 8707601867903835865096) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16712081641) (lf 127554355527716) (lf 16712081641) (lf 16712081641)) (lf 3359067))) (node (node (node (lf 1597587) (lf 131952334995484) (lf 1597587) (lf 1597587)) (node (lf 166033638113318) (lf 9371873829932193398836) (lf 166033638113318) (lf 166033638113318)) (node (lf 8855446076609906933904) (lf 7674512145478718750734) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 68727597867123) (lf 8707908152260916215888) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 24740957921293) (lf 1008922875703066708) (lf 24740957921293) (lf 24740957921293)) (node (lf 8120639541) (lf 9298276019115222040654) (lf 8120639541) (lf 8120639541)) (node (lf 1007691) (lf 6789203541226405904404) (lf 1007691) (lf 1007691)) (lf 2056435)) (node (node (lf 10182981059645083369476) (lf 9150512881256066826256) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953559201) (lf 1004406082405629994) (lf 12953559201) (lf 12953559201)) (node (lf 7047258181) (lf 12617777212) (lf 7047258181) (lf 7047258181)) (lf 3490079)) (node (node (lf 10773348923200854310916) (lf 1135030259721961500) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13624713357) (lf 114358336749576) (lf 13624713357) (lf 13624713357)) (node (lf 16846250155) (lf 101166478721066) (lf 16846250155) (lf 16846250155)) (lf 3244397))) (node (node (node (lf 10000375941) (lf 1135001675037114412) (lf 10000375941) (lf 10000375941)) (node (lf 16308936883) (lf 7600959383852160712768) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834406084) (lf 8781397854696597929998) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 136905641205941)) (node (node (lf 5301739535) (lf 1117024662070427760) (lf 5301739535) (lf 5301739535)) (node (lf 12685041835) (lf 9372063005305799114848) (lf 12685041835) (lf 12685041835)) (node (lf 9224371956932425629850) (lf 114359142055956) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1139548161054703836)) (node (node (lf 12416458901) (lf 9372080975723843518480) (lf 12416458901) (lf 12416458901)) (node (lf 15369674949) (lf 14161510460) (lf 15369674949) (lf 15369674949)) (node (lf 15369543845) (lf 6567806592340562624548) (lf 15369543845) (lf 15369543845)) (lf 3277113)) (node (node (lf 1908901) (lf 7379562415175108132908) (lf 1908901) (lf 1908901)) (node (lf 1062970471896088716) (lf 801728703997820940) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 139104396091565) (lf 127554758180906) (lf 139104396091565) (lf 139104396091565)) (lf 3506553))) (node (node (node (lf 7305658333200028598407) (lf 1144013272338382900) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339638464533) (lf 9298113881832055013440) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728663) (lf 12751847438) (lf 1728663) (lf 1728663)) (lf 16712130803)) (node (node (lf 44531361882121) (lf 1116971880478375952) (lf 44531361882121) (lf 44531361882121)) (node (lf 35738221977645) (lf 1004417075643023374) (lf 35738221977645) (lf 35738221977645)) (node (lf 2089183) (lf 1062940782262845478) (lf 2089183) (lf 2089183)) (lf 1148555359906676926)) (node (node (lf 221195) (lf 1080962874132037660) (lf 221195) (lf 221195)) (node (lf 44535120453701) (lf 738678308946083848) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454227529) (lf 101166076067876) (lf 62129454227529) (lf 62129454227529)) (lf 3440975)) (node (node (lf 24741897609229) (lf 8855392013067104190508) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 6936723446222775697420) (lf 1712209) (lf 1712209)) (node (lf 140203773485263) (lf 8560136028093227171896) (lf 140203773485263) (lf 140203773485263)) (lf 3539327)))) (node (node (node (node (lf 1138821) (lf 98966985670684) (lf 1138821) (lf 1138821)) (node (lf 15906218149) (lf 9371810779537410097204) (lf 15906218149) (lf 15906218149)) (node (lf 123709085573265) (lf 7674728317161321299980) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194321) (lf 8781713131959281877052) (lf 16175194321) (lf 16175194321))) (node (node (lf 9597722763) (lf 1144021520621748288) (lf 9597722763) (lf 9597722763)) (node (lf 134702322458773) (lf 9298239987019668127816) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711950553) (lf 10738630676) (lf 16711950553) (lf 16711950553)) (lf 8523849851)) (node (node (lf 3422724115) (lf 7822284257551779889168) (lf 3422724115) (lf 3422724115)) (node (lf 1581121) (lf 1826976) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 104465953980472) (lf 1990887) (lf 1990887)) (lf 3195157)) (node (node (lf 123158188531856) (lf 1008919572671741980) (lf 123158188531856) (lf 123158188531856)) (node (lf 8560262142083443769480) (lf 7674611221371986198536) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449976939) (lf 6936741474914936373286) (lf 7449976939) (lf 7449976939)) (lf 3440993))) (node (node (node (lf 1409359877) (lf 138549404860444) (lf 1409359877) (lf 1409359877)) (node (lf 1974445) (lf 9298113875234985246772) (lf 1974445) (lf 1974445)) (node (lf 1728707) (lf 765699907113009166) (lf 1728707) (lf 1728707)) (node (lf 68727329169461) (lf 129756331606096) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9887652997285959254020) (lf 1135023667417153620) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12953526453) (lf 9298167936022699835476) (lf 12953526453) (lf 12953526453)) (node (lf 1810643) (lf 9002812830075578630164) (lf 1810643) (lf 1810643)) (lf 68726792364093)) (node (node (lf 14295408773) (lf 9150539902853831098384) (lf 14295408773) (lf 14295408773)) (node (lf 1614019) (lf 1062965522482430002) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 13154648132) (lf 7315693605) (lf 7315693605)) (lf 3227941)) (node (node (lf 15369347237) (lf 1144046255204073500) (lf 15369347237) (lf 15369347237)) (node (lf 14027366541) (lf 130851011411976) (lf 14027366541) (lf 14027366541)) (node (lf 68727060930661) (lf 8707709972986590625834) (lf 68727060930661) (lf 68727060930661)) (lf 3408241))) (node (node (node (lf 13221666949) (lf 878307492533633076) (lf 13221666949) (lf 13221666949)) (node (lf 31339638579237) (lf 9150485886046581620800) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002017000365523092) (lf 7674647253467540111374) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664330421)) (node (node (lf 113809185431691) (lf 1135043456478969976) (lf 113809185431691) (lf 113809185431691)) (node (lf 12819259563) (lf 9372081028500401651824) (lf 12819259563) (lf 12819259563)) (node (lf 6510321693) (lf 765702107344224292) (lf 6510321693) (lf 6510321693)) (lf 9335178535360133824700)) (node (node (lf 12416458889) (lf 927836086473162780) (lf 12416458889) (lf 12416458889)) (node (lf 1630279) (lf 16376291444) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 8560054952304818077732) (lf 7449927751) (lf 7449927751)) (lf 3440961)) (node (node (lf 1515657) (lf 8855301941074556616748) (lf 1515657) (lf 1515657)) (node (lf 12322920481182758551622) (lf 1044923083876270092) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16980484269) (lf 6936804531906789441586) (lf 16980484269) (lf 16980484269)) (lf 3375485))) (node (node (node (lf 1188989884648439812) (lf 927847081589604387) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 64325524299813) (lf 9298167925027583557696) (lf 64325524299813) (lf 64325524299813)) (node (lf 2023623) (lf 8707800029585975410702) (lf 2023623) (lf 2023623)) (lf 17114783975)) (node (node (lf 79724190736521) (lf 7084324422609508073488) (lf 79724190736521) (lf 79724190736521)) (node (lf 68723839311917) (lf 14966489108) (lf 68723839311917) (lf 68723839311917)) (node (lf 193520556802136) (lf 828755800662409258) (lf 193520556802136) (lf 193520556802136)) (lf 3293443)) (node (node (lf 51131384569869) (lf 900825483422728220) (lf 51131384569869) (lf 51131384569869)) (node (lf 44535120437257) (lf 828750301493657608) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196222757368004680) (lf 8707709969688055742500) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3244369)) (node (node (lf 59926403964941) (lf 8855446056262632734764) (lf 59926403964941) (lf 59926403964941)) (node (lf 62128917192783) (lf 6936741460621285212172) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080995317913796814) (lf 8707800052675719594040) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 864770297587589136)))) (node (node (node (node (lf 1138823) (lf 109962102112284) (lf 1138823) (lf 1138823)) (node (lf 103915460010125) (lf 9150485879449511854132) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399313) (lf 8781587004781436207116) (lf 14027399313) (lf 14027399313)) (node (lf 1085498367919587536) (lf 15839248492) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10403045515) (lf 1135017070347386952) (lf 10403045515) (lf 10403045515)) (node (lf 9002857884217955877012) (lf 8265096221399022469198) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2040025) (lf 6936714443421567451156) (lf 2040025) (lf 2040025)) (lf 8523833451)) (node (node (lf 12013723795) (lf 9298023783451228373008) (lf 12013723795) (lf 12013723795)) (node (lf 21475369020) (lf 950373881590972452) (lf 21475369020) (lf 21475369020)) (node (lf 1925315) (lf 1098979474886524984) (lf 1925315) (lf 1925315)) (lf 3440925)) (node (node (lf 417827) (lf 1144027563506122780) (lf 417827) (lf 417827)) (node (lf 1925323) (lf 7231970428395444469768) (lf 1925323) (lf 1925323)) (node (lf 7449960491) (lf 8560136018197622521894) (lf 7449960491) (lf 7449960491)) (lf 3539297))) (node (node (node (lf 4630618117) (lf 810742501865848876) (lf 4630618117) (lf 4630618117)) (node (lf 1974465) (lf 9298167918430513791028) (lf 1974465) (lf 1974465)) (node (lf 64327135043605) (lf 1044923084010487822) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641320629) (lf 130857722298476) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11610988683) (lf 1080987066810892384) (lf 11610988683) (lf 11610988683)) (node (lf 16711622837) (lf 9372026969911710318676) (lf 16711622837) (lf 16711622837)) (node (lf 1827019) (lf 9002839851673342902292) (lf 1827019) (lf 1827019)) (lf 14020088513050138345532)) (node (node (lf 1237139) (lf 9150593946049359642640) (lf 1237139) (lf 1237139)) (node (lf 11953940559313576148996) (lf 14161477688) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906709733) (lf 1071984265401319528) (lf 15906709733) (lf 15906709733)) (lf 3244331)) (node (node (lf 1368103) (lf 7084360466799689891884) (lf 1368103) (lf 1368103)) (node (lf 15906611397) (lf 6272532573176966791180) (lf 15906611397) (lf 15906611397)) (node (lf 16175177963) (lf 7674728333653995716650) (lf 16175177963) (lf 16175177963)) (lf 3506545))) (node (node (node (lf 1006706695) (lf 954870335466537012) (lf 1006706695) (lf 1006706695)) (node (lf 33538661834773) (lf 8265069192104676802624) (lf 33538661834773) (lf 33538661834773)) (node (lf 1540295949653000262) (lf 7231970431693979353102) (lf 1540295949653000262) (lf 1540295949653000262)) (lf 9298276040563618382004)) (node (node (lf 927820697673220230) (lf 774698303697944592) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16845791403) (lf 950357387305697292) (lf 16845791403) (lf 16845791403)) (node (lf 15101305045) (lf 1062939682751217700) (lf 15101305045) (lf 15101305045)) (lf 210015244730486)) (node (node (lf 972878685320429716) (lf 1116987273641295900) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 13893181639) (lf 7231754255613330292744) (lf 13893181639) (lf 13893181639)) (node (lf 15638257863) (lf 6936777502612443775012) (lf 15638257863) (lf 15638257863)) (lf 3195205)) (node (node (lf 1044936279761125512) (lf 8265042159511796252716) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12322920480632667160590) (lf 6272631652368769122316) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523751535) (lf 9002857882564526833714) (lf 8523751535) (lf 8523751535)) (lf 3506557))) (node (node (node (lf 1122439) (lf 954868685058244672) (lf 1122439) (lf 1122439)) (node (lf 134702591025331) (lf 9372026958916594040896) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777753) (lf 127552879132686) (lf 1777753) (lf 1777753)) (lf 13872496543863466164280)) (node (node (lf 10805715087) (lf 9371720687753653223440) (lf 10805715087) (lf 10805715087)) (node (lf 68723570810909) (lf 116010423418930) (lf 68723570810909) (lf 68723570810909)) (node (lf 8302034753247350751392) (lf 1044928582776586282) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3211529)) (node (node (lf 10478164998020038606860) (lf 1080969471201902620) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 99135754491495030974873608) (lf 1044923083607834632) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 132506789404873) (lf 7674728330355460833316) (lf 132506789404873) (lf 132506789404873)) (lf 3473749)) (node (node (lf 59927477723149) (lf 9150666019036560490540) (lf 59927477723149) (lf 59927477723149)) (node (lf 53331750363153) (lf 6936777489418304241676) (lf 53331750363153) (lf 53331750363153)) (node (lf 1974385) (lf 134152767569976) (lf 1974385) (lf 1974385)) (lf 900827137522073616)))) (node (node (node (node (lf 1204363) (lf 116559171977244) (lf 1204363) (lf 1204363)) (node (lf 2886000655) (lf 8265069185507607035956) (lf 2886000655) (lf 2886000655)) (node (lf 132506252353737) (lf 130851279847436) (lf 132506252353737) (lf 132506252353737)) (node (lf 16443662515) (lf 8707908145663846449220) (lf 16443662515) (lf 16443662515))) (node (node (lf 7453250302387237781643) (lf 1080977173353726030) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 170432221610022) (lf 9298167932724164952142) (lf 170432221610022) (lf 170432221610022)) (node (lf 761883) (lf 6567806583544469602324) (lf 761883) (lf 761883)) (lf 2072827)) (node (node (lf 29139004465157) (lf 8855337954478412857360) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953575609) (lf 14966620196) (lf 12953575609) (lf 12953575609)) (node (lf 1597603) (lf 1044938478381236284) (lf 1597603) (lf 1597603)) (lf 3359007)) (node (node (lf 1466531) (lf 1135023662652096540) (lf 1466531) (lf 1466531)) (node (lf 15772246155) (lf 8781496930589865377800) (lf 15772246155) (lf 15772246155)) (node (lf 15906726059) (lf 6936777505910978658346) (lf 15906726059) (lf 15906726059)) (lf 3211625))) (node (node (node (lf 9463472261) (lf 954870334929666092) (lf 9463472261) (lf 9463472261)) (node (lf 1466419) (lf 9372026952319524274228) (lf 1466419) (lf 1466419)) (node (lf 102762974726246480931749908) (lf 6936714440123032567822) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 139104933028069)) (node (node (lf 774698310208405636) (lf 1135030262339436640) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 2039993) (lf 9150666047623862812768) (lf 2039993) (lf 2039993)) (node (lf 1728667) (lf 12751896596) (lf 1728667) (lf 1728667)) (lf 139105067180221)) (node (node (lf 12416376981) (lf 9298239956233342550032) (lf 12416376981) (lf 12416376981)) (node (lf 15369576645) (lf 1044938474622967868) (lf 15369576645) (lf 15369576645)) (node (lf 15906676933) (lf 15973220462) (lf 15906676933) (lf 15906676933)) (lf 3359031)) (node (node (lf 1368201) (lf 8855247897879028072492) (lf 1368201) (lf 1368201)) (node (lf 1062970472298791108) (lf 81373255860236) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 15906726061) (lf 8707800044979138199594) (lf 15906726061) (lf 15906726061)) (lf 3408249))) (node (node (node (lf 10134610055) (lf 1116991674574110772) (lf 10134610055) (lf 10134610055)) (node (lf 64324987412501) (lf 9371873836529263165504) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023641) (lf 9002857862773317533710) (lf 2023641) (lf 2023641)) (lf 2023543)) (node (node (lf 1187857) (lf 927820693310242832) (lf 1187857) (lf 1187857)) (node (lf 1126004373065121946) (lf 14161117196) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 16980353237) (lf 828753601639153702) (lf 16980353237) (lf 16980353237)) (lf 140204578824383)) (node (node (lf 1269787) (lf 900818886352863260) (lf 1269787) (lf 1269787)) (node (lf 13893165191) (lf 6936615357632695353352) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 6936804524210208047140) (lf 15503777959) (lf 15503777959)) (lf 3342661)) (node (node (lf 15772000427) (lf 9150512896649229615148) (lf 15772000427) (lf 15772000427)) (node (lf 8191291231262545068174) (lf 7231862344203410636812) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192090831) (lf 127555295051826) (lf 132507192090831) (lf 132507192090831)) (lf 3408255))) (node (node (node (lf 1122437) (lf 1080969474624847936) (lf 1122437) (lf 1122437)) (node (lf 134702322573461) (lf 8265096218100487585864) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288969) (lf 738678309751390228) (lf 6510288969) (lf 6510288969)) (lf 136905641238745)) (node (node (lf 114908697043081) (lf 7822230214356251344912) (lf 114908697043081) (lf 114908697043081)) (node (lf 16980123837) (lf 122608164274236) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 828760198708920370) (lf 843877) (lf 843877)) (lf 3244301)) (node (node (lf 2342938) (lf 927851479636181020) (lf 2342938) (lf 2342938)) (node (lf 128107132035269) (lf 6272631650169745866760) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803301) (lf 8781587017975575740452) (lf 136905372803301) (lf 136905372803301)) (lf 3408215)) (node (node (lf 11611234445) (lf 9372080991117006307372) (lf 11611234445) (lf 11611234445)) (node (lf 14027448521) (lf 8707691942095406694412) (lf 14027448521) (lf 14027448521)) (node (lf 62129722695761) (lf 107764756545596) (lf 62129722695761) (lf 62129722695761)) (lf 1080971122617221136))))) (node (node (node (node (node (lf 90117) (lf 94568939094044) (lf 90117) (lf 90117)) (node (lf 130303739125901) (lf 8855301945472603127860) (lf 130303739125901) (lf 130303739125901)) (node (lf 132505178595529) (lf 8781496932788888633356) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107217) (lf 8707908141265799938108) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1138699) (lf 1135012670153392192) (lf 1138699) (lf 1138699)) (node (lf 103915996881045) (lf 9298167929425630068808) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711885013) (lf 846764700808478740) (lf 16711885013) (lf 16711885013)) (lf 1121531562716496056)) (node (node (lf 14026940553) (lf 9371756716550672252944) (lf 14026940553) (lf 14026940553)) (node (lf 1135012671898681516) (lf 134155385176180) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1876163) (lf 1098976176351641650) (lf 1876163) (lf 1876163)) (lf 3522833)) (node (node (lf 15100813457) (lf 1135017065582231580) (lf 15100813457) (lf 15100813457)) (node (lf 7969930299079227113608) (lf 6936723444023752441864) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175145161) (lf 129753378816036) (lf 16175145161) (lf 16175145161)) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 131954482479132) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 166033638080526) (lf 8265096207105371308084) (lf 166033638080526) (lf 166033638080526)) (node (lf 696403) (lf 81373390077966) (lf 696403) (lf 696403)) (node (lf 68727597867093) (lf 9003056057440805912656) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9887580933094851559428) (lf 1008922877850550356) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8120705081) (lf 9372081009808703979598) (lf 8120705081) (lf 8120705081)) (node (lf 614427) (lf 6936777493816350752788) (lf 614427) (lf 614427)) (lf 2056427)) (node (node (lf 12147925139) (lf 9298086833846011674640) (lf 12147925139) (lf 12147925139)) (node (lf 12953526433) (lf 1062965521945559082) (lf 12953526433) (lf 12953526433)) (node (lf 7047258149) (lf 1556640) (lf 7047258149) (lf 7047258149)) (lf 3522847)) (node (node (lf 10773348927598900822020) (lf 1144037459110920220) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15906463885) (lf 8707908112678497615880) (lf 15906463885) (lf 15906463885)) (node (lf 15772246187) (lf 7231970447087142141994) (lf 15772246187) (lf 15772246187)) (lf 3342701))) (node (node (node (lf 11074117765) (lf 1135014320024813612) (lf 11074117765) (lf 11074117765)) (node (lf 1089970077883973778) (lf 7822320312737077985344) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 8117540287063797563540) (lf 6936741461720796839950) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 136905641074869)) (node (node (lf 122887) (lf 1135039060579942512) (lf 122887) (lf 122887)) (node (lf 12685041819) (lf 9372081019704308629600) (lf 12685041819) (lf 12685041819)) (node (lf 1810525) (lf 127553281785876) (lf 1810525) (lf 1810525)) (lf 1139548161054703804)) (node (node (lf 14563942549) (lf 810742494416699420) (lf 14563942549) (lf 14563942549)) (node (lf 14295801989) (lf 14966816828) (lf 14295801989) (lf 14295801989)) (node (lf 9003074085041038983332) (lf 6789167521225479897124) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3350935)) (node (node (lf 12416491657) (lf 7600923344060025405484) (lf 12416491657) (lf 12416491657)) (node (lf 1062970472298741900) (lf 828750301762093068) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16175177901) (lf 129753781469226) (lf 16175177901) (lf 16175177901)) (lf 3539321))) (node (node (node (lf 1122313) (lf 1144021519816441908) (lf 1122313) (lf 1122313)) (node (lf 64325255864357) (lf 9371900858127027437632) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827015) (lf 7674728318260832927758) (lf 1827015) (lf 1827015)) (lf 17114800375)) (node (node (lf 1225023080250851340) (lf 1134986279256293392) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 35738221977629) (lf 116009215361044) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843297) (lf 1098969579281874982) (lf 1843297) (lf 1843297)) (lf 3162371)) (node (node (lf 1269907) (lf 1116991671687872540) (lf 1269907) (lf 1269907)) (node (lf 57729259987013) (lf 747685508200841224) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 7231970443788607258660) (lf 66528037642313) (lf 66528037642313)) (lf 3457359)) (node (node (lf 59926403964965) (lf 9150539918246993887276) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750412361) (lf 91268860657676) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773452495) (lf 9002857885863061717048) (lf 140203773452495) (lf 140203773452495)) (lf 89619861569552)))) (node (node (node (node (lf 1204357) (lf 107214463729692) (lf 1204357) (lf 1204357)) (node (lf 12684992653) (lf 7822320306140008218676) (lf 12684992653) (lf 12684992653)) (node (lf 132505178595473) (lf 107761535320076) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175177961) (lf 129754989428796) (lf 16175177961) (lf 16175177961))) (node (node (lf 10403029131) (lf 954873085252239432) (lf 10403029131) (lf 10403029131)) (node (lf 6936804533563976614036) (lf 9372026963314640552008) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1843417) (lf 6272631656766815633428) (lf 1843417) (lf 1843417)) (lf 8389615731)) (node (node (lf 10109185075051814354963) (lf 8265006115321614434320) (lf 10109185075051814354963) (lf 10109185075051814354963)) (node (lf 175926223011896) (lf 950352990869733412) (lf 175926223011896) (lf 175926223011896)) (node (lf 1892547) (lf 936849888300892216) (lf 1892547) (lf 1892547)) (lf 3277077)) (node (node (lf 303139) (lf 1080977167783411740) (lf 303139) (lf 303139)) (node (lf 8560262142083443753096) (lf 8560054936911655288840) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8255283307) (lf 93469628776486) (lf 8255283307) (lf 8255283307)) (lf 3473761))) (node (node (node (lf 2483101701) (lf 138551552344092) (lf 2483101701) (lf 2483101701)) (node (lf 12953428113) (lf 9371900851529957670964) (lf 12953428113) (lf 12953428113)) (node (lf 1990867) (lf 846764700405825550) (lf 1990867) (lf 1990867)) (node (lf 112434676557187077582389300) (lf 134154378182736) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9887652997286160605188) (lf 1144030864524427348) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12953526453) (lf 9371954912317672259668) (lf 12953526453) (lf 12953526453)) (node (lf 1810635) (lf 97866467393556) (lf 1810635) (lf 1810635)) (lf 14020088513050675347548)) (node (node (lf 14295670933) (lf 9298113855443775946768) (lf 14295670933) (lf 14295670933)) (node (lf 1630403) (lf 14161428530) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 1062963872007028816) (lf 7852564549) (lf 7852564549)) (lf 3260709)) (node (node (lf 12148056197) (lf 1135043453861691420) (lf 12148056197) (lf 12148056197)) (node (lf 15906611409) (lf 134149546344456) (lf 15906611409) (lf 15906611409)) (node (lf 68727060930605) (lf 9002857878166480322602) (lf 68727060930605) (lf 68727060930605)) (lf 3441009))) (node (node (node (lf 13221798021) (lf 900827139937992756) (lf 13221798021) (lf 13221798021)) (node (lf 31339638579221) (lf 9298059838636526469184) (lf 31339638579221) (lf 31339638579221)) (node (lf 729159) (lf 8781451897892126474254) (lf 729159) (lf 729159)) (lf 134705544077493)) (node (node (lf 113809185431687) (lf 1135043458626453624) (lf 113809185431687) (lf 113809185431687)) (node (lf 12819194011) (lf 9372081032898448162936) (lf 12819194011) (lf 12819194011)) (node (lf 8389369941) (lf 846766900637040676) (lf 8389369941) (lf 8389369941)) (lf 1139544861982818492)) (node (node (lf 14564139169) (lf 954857684640038940) (lf 14564139169) (lf 14564139169)) (node (lf 5302198343) (lf 16376389748) (lf 5302198343) (lf 5302198343)) (node (lf 7449927719) (lf 8707628904894762926116) (lf 7449927719) (lf 7449927719)) (lf 3506497)) (node (node (lf 1908921) (lf 9150449846254446313516) (lf 1908921) (lf 1908921)) (node (lf 12322785372643846045710) (lf 1062937482385784844) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 9298240007368016167084) (lf 8707691962986127622194) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3391869))) (node (node (node (lf 1188989885118226438) (lf 927847087293972544) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 64325524299797) (lf 9371954901322555981888) (lf 64325524299797) (lf 64325524299797)) (node (lf 1630359) (lf 8781587005880947834894) (lf 1630359) (lf 1630359)) (lf 2039929)) (node (node (lf 88520417992845) (lf 8264916043329066860560) (lf 88520417992845) (lf 88520417992845)) (node (lf 68723839311901) (lf 116009483894820) (lf 68723839311901) (lf 68723839311901)) (node (lf 193520556802128) (lf 846770199171924010) (lf 193520556802128) (lf 193520556802128)) (lf 3350935)) (node (node (lf 10478020865789331144716) (lf 927847081589604380) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 57729259970569) (lf 846764700003172360) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196226605860044872) (lf 9002857874867945439268) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3375445)) (node (node (lf 33538124849165) (lf 9150593961442522431532) (lf 33538124849165) (lf 33538124849165)) (node (lf 53331750412305) (lf 7674611223571009454092) (lf 53331750412305) (lf 53331750412305)) (node (lf 1144046262788374734) (lf 9002947957855609290808) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 864780748316999696)))) (node (node (node (node (lf 1204359) (lf 109964249595932) (lf 1204359) (lf 1204359)) (node (lf 130304812884133) (lf 9298059832039456702516) (lf 130304812884133) (lf 130304812884133)) (node (lf 16175079633) (lf 114358605185036) (lf 16175079633) (lf 16175079633)) (node (lf 7852679219) (lf 16376119412) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476787339) (lf 1144024269602144328) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424645268) (lf 9150539936938691559502) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761939) (lf 8707601874500905631764) (lf 761939) (lf 761939)) (lf 17114833147)) (node (node (lf 7748434236364146507923) (lf 9371810759746200797200) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 21475369016) (lf 1004417077119418404) (lf 21475369016) (lf 21475369016)) (node (lf 1925283) (lf 12349341752) (lf 1925283) (lf 1925283)) (lf 3473693)) (node (node (lf 1351843) (lf 1008922871206674460) (lf 1351843) (lf 1351843)) (node (lf 1663115) (lf 7674692286165279014920) (lf 1663115) (lf 1663115)) (node (lf 16040960235) (lf 103365233573926) (lf 16040960235) (lf 16040960235)) (lf 3309923))) (node (node (node (lf 2483200005) (lf 878300894926897196) (lf 2483200005) (lf 2483200005)) (node (lf 1974417) (lf 9371954894725486215220) (lf 1974417) (lf 1974417)) (node (lf 102762974726248130400632900) (lf 1062937482520002574) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664576213) (lf 134156257230956) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9731940485) (lf 1080987068958376032) (lf 9731940485) (lf 9731940485)) (node (lf 16711622837) (lf 9298276022413756923988) (lf 16711622837) (lf 16711622837)) (node (lf 1826971) (lf 101165002326036) (lf 1826971) (lf 1826971)) (lf 14020088509751603462204)) (node (node (lf 1237127) (lf 9298167898639304491024) (lf 1237127) (lf 1237127)) (node (lf 97926681115941660810297348) (lf 14966784056) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 15570567272) (lf 16443580645) (lf 16443580645)) (lf 3457325)) (node (node (lf 126455045701766) (lf 7600869300864496861228) (lf 126455045701766) (lf 126455045701766)) (node (lf 14832672909) (lf 6936615359831718608908) (lf 14832672909) (lf 14832672909)) (node (lf 132507057873069) (lf 8560172049193664806954) (lf 132507057873069) (lf 132507057873069)) (lf 3195253))) (node (node (node (lf 2617319431) (lf 1008905283517022260) (lf 2617319431) (lf 2617319431)) (node (lf 64325524299827) (lf 8855365002464456196160) (lf 64325524299827) (lf 64325524299827)) (node (lf 1777875) (lf 7674692289463813898254) (lf 1777875) (lf 1777875)) (lf 9150688575524852891828)) (node (node (lf 113259362508938) (lf 810727101253779472) (lf 113259362508938) (lf 113259362508938)) (node (lf 855787295240175770) (lf 1004406080392364044) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1843421) (lf 11007164452) (lf 1843421) (lf 1843421)) (lf 210015244730478)) (node (node (lf 972878684649324680) (lf 1135001672419213340) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 15503794375) (lf 7674476113383164837896) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 8707664933691781955620) (lf 16040911047) (lf 16040911047)) (lf 3227973)) (node (node (lf 1400875) (lf 9150485875051465343020) (lf 1400875) (lf 1400875)) (node (lf 131405666967695) (lf 6567779557548658819084) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211023) (lf 103366038880306) (lf 7584211023) (lf 7584211023)) (lf 3539325))) (node (node (node (lf 13490004103) (lf 954870336271843392) (lf 13490004103) (lf 13490004103)) (node (lf 103915996995749) (lf 9298276011418640646208) (lf 103915996995749) (lf 103915996995749)) (node (lf 6510288981) (lf 129751902421006) (lf 6510288981) (lf 6510288981)) (lf 13872496543863466033208)) (node (node (lf 114909770817679) (lf 7084360451406527102992) (lf 114909770817679) (lf 114909770817679)) (node (lf 68723570745373) (lf 122607493185586) (lf 68723570745373) (lf 68723570745373)) (node (lf 1013431976714764448) (lf 1062942981286101034) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3293449)) (node (node (lf 85837127663780156267462668) (lf 1116998268757737500) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 99135754527527676485877768) (lf 1062937482117349384) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835915977) (lf 8560172045895129923620) (lf 136904835915977) (lf 136904835915977)) (lf 3490133)) (node (node (lf 11068532865973856010252) (lf 9298239971626505338924) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 62127843385361) (lf 8707664920497642422284) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856946281) (lf 12752224316) (lf 62129856946281) (lf 62129856946281)) (lf 927848735286345744)))) (node (node (node (node (lf 1335435) (lf 116561319460892) (lf 1335435) (lf 1335435)) (node (lf 7449436199) (lf 8855364995867386429492) (lf 7449436199) (lf 7449436199)) (node (lf 123709085524113) (lf 134149814779916) (lf 123709085524113) (lf 123709085524113)) (node (lf 16846315699) (lf 127556503011396) (lf 16846315699) (lf 16846315699))) (node (node (lf 1155085) (lf 1117005970372755534) (lf 1155085) (lf 1155085)) (node (lf 170432221560870) (lf 9371954909019137376334) (lf 170432221560870) (lf 170432221560870)) (node (lf 680011) (lf 6789167512429386874900) (lf 680011) (lf 680011)) (lf 17114816755)) (node (node (lf 46731190509573) (lf 9298059812248247402512) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953575585) (lf 950362886608748582) (lf 12953575585) (lf 12953575585)) (node (lf 8929278100447367282850) (lf 1062952876890751036) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408159)) (node (node (lf 1351717) (lf 1144030862041055260) (lf 1351717) (lf 1351717)) (node (lf 14027415749) (lf 103363220307976) (lf 14027415749) (lf 14027415749)) (node (lf 16846282987) (lf 8707664936990316838954) (lf 16846282987) (lf 16846282987)) (lf 3228009))) (node (node (node (lf 10000343173) (lf 1008913530458210348) (lf 10000343173) (lf 10000343173)) (node (lf 3557187603) (lf 9298276004821570879540) (lf 3557187603) (lf 3557187603)) (node (lf 134704738771141) (lf 8560027918612425900046) (lf 134704738771141) (lf 134704738771141)) (lf 139104933028053)) (node (node (lf 1171471) (lf 1135030264486920288) (lf 1171471) (lf 1171471)) (node (lf 12819341491) (lf 9298240000213807661152) (lf 12819341491) (lf 12819341491)) (node (lf 2056395) (lf 8560226080294565445652) (lf 2056395) (lf 2056395)) (lf 139104664527069)) (node (node (lf 10805764233) (lf 9372026932528314974224) (lf 10805764233) (lf 10805764233)) (node (lf 13490495621) (lf 1062965523153518652) (lf 13490495621) (lf 13490495621)) (node (lf 15906676901) (lf 16375873652) (lf 15906676901) (lf 15906676901)) (lf 3424567)) (node (node (lf 1908903) (lf 9150395803058917769260) (lf 1908903) (lf 1908903)) (node (lf 990906280788394124) (lf 738678309214519308) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 139104396091621) (lf 8781587021274110623786) (lf 139104396091621) (lf 139104396091621)) (lf 3424633))) (node (node (node (lf 11208351879) (lf 1116999922052169780) (lf 11208351879) (lf 11208351879)) (node (lf 33538930286629) (lf 8265096213702441074752) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777815) (lf 103363622961166) (lf 1777815) (lf 1777815)) (lf 8523817079)) (node (node (lf 9346855575561) (lf 954842291477118992) (lf 9346855575561) (lf 9346855575561)) (node (lf 1126003272882405530) (lf 14966423564) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 2072797) (lf 846768000148668454) (lf 2072797) (lf 2072797)) (lf 140204310388927)) (node (node (lf 237595) (lf 927840484519739420) (lf 237595) (lf 237595)) (node (lf 15503777927) (lf 7231763262812585050120) (lf 15503777927) (lf 15503777927)) (node (lf 9076870068535266164902) (lf 7674674287159932289060) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424585)) (node (node (lf 1053936882281627786) (lf 9298086849239174463532) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8781650092566125297806) (lf 7674584201973245181964) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735783) (lf 129754318340146) (lf 140203907735783) (lf 140203907735783)) (lf 3441023))) (node (node (node (lf 1187977) (lf 1080969471201927232) (lf 1187977) (lf 1187977)) (node (lf 103916265447589) (lf 9150539933640156676168) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120967257) (lf 747685509006147604) (lf 8120967257) (lf 8120967257)) (lf 1121531563521933528)) (node (node (lf 10805715085) (lf 8264952072126085890064) (lf 10805715085) (lf 10805715085)) (node (lf 12685058221) (lf 116011631378500) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 846774597218435122) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293453)) (node (node (lf 19193348110) (lf 954873077803057180) (lf 19193348110) (lf 19193348110)) (node (lf 114912455598217) (lf 6936714436824497684488) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712016101) (lf 114360215797796) (lf 16712016101) (lf 16712016101)) (lf 3424599)) (node (node (lf 15906218155) (lf 7379562419573154644020) (lf 15906218155) (lf 15906218155)) (node (lf 15101206735) (lf 101164465455116) (lf 15101206735) (lf 15101206735)) (node (lf 1657386792662171728) (lf 8560226102284798001212) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 1116999919636250640))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 94562496643100) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12684992677) (lf 9150449850652492824628) (lf 12684992677) (lf 12684992677)) (node (lf 114912858284177) (lf 103363488743436) (lf 114912858284177) (lf 114912858284177)) (node (lf 16175194349) (lf 8781695117560772362300) (lf 16175194349) (lf 16175194349))) (node (node (lf 1006739467) (lf 1135014321366990912) (lf 1006739467) (lf 1006739467)) (node (lf 134702859460773) (lf 9371954905720602493000) (lf 134702859460773) (lf 134702859460773)) (node (lf 1777877) (lf 1062937482922655764) (lf 1777877) (lf 1777877)) (lf 1121530463204868280)) (node (node (lf 14027071633) (lf 7379562399781945344016) (lf 14027071633) (lf 14027071633)) (node (lf 17114341567) (lf 1310803) (lf 17114341567) (lf 17114341567)) (node (lf 1876131) (lf 11946688562) (lf 1876131) (lf 1876131)) (lf 3522835)) (node (node (lf 15101075617) (lf 1144024264971190300) (lf 15101075617) (lf 15101075617)) (node (lf 8560226109437932765320) (lf 6936741458422261956616) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16712016073) (lf 130852890460196) (lf 16712016073) (lf 16712016073)) (lf 3375457))) (node (node (node (lf 1089541) (lf 136350381572124) (lf 1089541) (lf 1089541)) (node (lf 1581229) (lf 8855392017465150701620) (lf 1581229) (lf 1581229)) (node (lf 679955) (lf 738678309348737038) (lf 679955) (lf 679955)) (node (lf 68727597867061) (lf 127557308317776) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9887652990688889487364) (lf 1080980471888609364) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 66524816023605) (lf 8855446078252865290324) (lf 66524816023605) (lf 66524816023605)) (node (lf 1007643) (lf 7674647256766074994708) (lf 1007643) (lf 1007643)) (lf 2072701)) (node (node (lf 14295408787) (lf 8265096187314162008080) (lf 14295408787) (lf 14295408787)) (node (lf 869299194305118368) (lf 14161362986) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852630117) (lf 1044942876427747396) (lf 7852630117) (lf 7852630117)) (lf 3178789)) (node (node (lf 88255274414894044026257412) (lf 1117024657037197340) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14832771269) (lf 127552476479496) (lf 14832771269) (lf 14832771269)) (node (lf 9224444023324234301610) (lf 7674692304856976687146) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3285391))) (node (node (node (lf 13221601413) (lf 1144021519279570988) (lf 13221601413) (lf 13221601413)) (node (lf 1482805) (lf 8265042170506912530496) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406036) (lf 8707628892800135020558) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139104664461525)) (node (node (lf 5301723143) (lf 1144046257687216240) (lf 5301723143) (lf 5301723143)) (node (lf 12684976283) (lf 9298276037806919712880) (lf 12684976283) (lf 12684976283)) (node (lf 6510321749) (lf 134150351650836) (lf 6510321749) (lf 6510321749)) (lf 1139548161054572732)) (node (node (lf 12416360585) (lf 864785690750451740) (lf 12416360585) (lf 12416360585)) (node (lf 15369543813) (lf 1827006) (lf 15369543813) (lf 15369543813)) (node (lf 7449944167) (lf 6936741473815424745508) (lf 7449944167) (lf 7449944167)) (lf 3375425)) (node (node (lf 15637880997) (lf 7822284272944942678060) (lf 15637880997) (lf 15637880997)) (node (lf 1695823) (lf 846764700271607820) (lf 1695823) (lf 1695823)) (node (lf 16980484325) (lf 130853293113386) (lf 16980484325) (lf 16980484325)) (lf 3187075))) (node (node (node (lf 1188959098322862084) (lf 900825489529700416) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 64325255864341) (lf 8855446067257749012544) (lf 64325255864341) (lf 64325255864341)) (node (lf 2023647) (lf 107761669537806) (lf 2023647) (lf 2023647)) (lf 16712130791)) (node (node (lf 1225023080250851336) (lf 1143993478645252112) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 68723839311925) (lf 122606285127700) (lf 68723839311925) (lf 68723839311925)) (node (lf 1585320401323098192) (lf 11141382182) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3227907)) (node (node (lf 1269899) (lf 1135006070465789980) (lf 1269899) (lf 1269899)) (node (lf 40136939708425) (lf 765699906710355976) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196226605860044900) (lf 7674692301558441803812) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3490127)) (node (node (lf 33538124898317) (lf 9298113870836938735660) (lf 33538124898317) (lf 33538124898317)) (node (lf 62127843434569) (lf 6567806579146423091212) (lf 62127843434569) (lf 62127843434569)) (node (lf 9372026984762366017742) (lf 103366441533496) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 107212047613968)))) (node (node (node (node (lf 1335429) (lf 105564055535644) (lf 1335429) (lf 1335429)) (node (lf 15906349229) (lf 8265042163909842763828) (lf 15906349229) (lf 15906349229)) (node (lf 15101206729) (lf 8560226075896518934540) (lf 15101206729) (lf 15101206729)) (node (lf 16175177937) (lf 130854501072956) (lf 16175177937) (lf 16175177937))) (node (node (lf 11476770955) (lf 1080973874818842696) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424759972) (lf 9298276015816687157320) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711885001) (lf 6567779561946705330196) (lf 16711885001) (lf 16711885001)) (lf 8389615723)) (node (node (lf 10403094675) (lf 8855301925681393827856) (lf 10403094675) (lf 10403094675)) (node (lf 175926223011896) (lf 950362886474530852) (lf 175926223011896) (lf 175926223011896)) (node (lf 1892515) (lf 1044936279357980728) (lf 1892515) (lf 1892515)) (lf 3375389)) (node (node (lf 319523) (lf 1117005965339246620) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 8707628889501600137224) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 7231970444888118886438) (lf 7315742795) (lf 7315742795)) (lf 3490145))) (node (node (node (lf 4630585349) (lf 139648916504604) (lf 4630585349) (lf 4630585349)) (node (lf 16174653585) (lf 8855446060660679245876) (lf 16174653585) (lf 16174653585)) (node (lf 1728659) (lf 882793497424855054) (lf 1728659) (lf 1728659)) (node (lf 139104933028083) (lf 129757942218856) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 95117487743115) (lf 1144030866671910996) (lf 95117487743115) (lf 95117487743115)) (node (lf 136902151184565) (lf 9150666041026793046100) (lf 136902151184565) (lf 136902151184565)) (node (lf 2056413) (lf 6936804515414115024916) (lf 2056413) (lf 2056413)) (lf 14020088513050675347516)) (node (node (lf 117110136283269) (lf 9371900831738748370960) (lf 117110136283269) (lf 117110136283269)) (node (lf 1663171) (lf 14966734898) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 13959954512) (lf 7852564517) (lf 7852564517)) (lf 3309861)) (node (node (lf 15369412773) (lf 1144050653250650140) (lf 15369412773) (lf 15369412773)) (node (lf 14832771213) (lf 720654015100207116) (lf 14832771213) (lf 14832771213)) (node (lf 13429734148749317144620) (lf 103365502009386) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3457393))) (node (node (node (lf 7231862348606289805445) (lf 927848737702264884) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 64325255864371) (lf 9371846814931498893376) (lf 64325255864371) (lf 64325255864371)) (node (lf 974937) (lf 6936804512115580141582) (lf 974937) (lf 974937)) (lf 9298276040563618513108)) (node (node (lf 79174434898054) (lf 1144050657881211000) (lf 79174434898054) (lf 79174434898054)) (node (lf 16845889707) (lf 116009215295500) (lf 16845889707) (lf 16845889707)) (node (lf 6241820701) (lf 882795697656070180) (lf 6241820701) (lf 6241820701)) (lf 2089087)) (node (node (lf 828750302433935496) (lf 1008900880973791260) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 6912811079) (lf 720652915320127496) (lf 6912811079) (lf 6912811079)) (node (lf 16040927463) (lf 93469494558756) (lf 16040927463) (lf 16040927463)) (lf 3522881)) (node (node (lf 1908873) (lf 9298023798844391161900) (lf 1908873) (lf 1908873)) (node (lf 12322920481182758551566) (lf 1098966279404814348) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1957999) (lf 9002839868166017318962) (lf 1957999) (lf 1957999)) (lf 3416479))) (node (node (node (lf 1188989885118226436) (lf 927847081589628992) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 64324987297813) (lf 9150666030031676768320) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023575) (lf 114358739402766) (lf 2023575) (lf 2023575)) (lf 66528306077753)) (node (node (lf 9731956877) (lf 9150359758868735950864) (lf 9731956877) (lf 9731956877)) (node (lf 33538661785629) (lf 122606553661476) (lf 33538661785629) (lf 33538661785629)) (node (lf 193520556769360) (lf 882798996190953514) (lf 193520556769360) (lf 193520556769360)) (lf 3514795)) (node (node (lf 10478164980977407000588) (lf 954868679756480540) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729796874249) (lf 882793497022201864) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196226605860028488) (lf 103365099356196) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3391829)) (node (node (lf 59927477723173) (lf 9298167914032467279916) (lf 59927477723173) (lf 59927477723173)) (node (lf 62127843434513) (lf 8707628891700623392780) (lf 62127843434513) (lf 62127843434513)) (node (lf 1144046262788341966) (lf 114361557975096) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 864770297789153296)))) (node (node (node (node (lf 1335431) (lf 113260637044764) (lf 1335431) (lf 1335431)) (node (lf 130303739076749) (lf 9371846808334429126708) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206673) (lf 127552744914956) (lf 15101206673) (lf 15101206673)) (node (lf 16577896691) (lf 8707800059272789360708) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476885643) (lf 954876383787122766) (lf 11476885643) (lf 11476885643)) (node (lf 3825623079) (lf 9298113889528636407886) (lf 3825623079) (lf 3825623079)) (node (lf 761931) (lf 9002749779680795328532) (lf 761931) (lf 761931)) (lf 16980599027)) (node (node (lf 1220629) (lf 7822320286348798918672) (lf 1220629) (lf 1220629)) (node (lf 175926223011896) (lf 1062965521542905892) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990851) (lf 882808891795603516) (lf 1990851) (lf 1990851)) (lf 3490077)) (node (node (lf 1368227) (lf 1080980466318344220) (lf 1368227) (lf 1368227)) (node (lf 15772278987) (lf 8560136001704948105224) (lf 15772278987) (lf 15772278987)) (node (lf 16846266603) (lf 129753513033766) (lf 16846266603) (lf 16846266603)) (lf 3342691))) (node (node (node (lf 4630683653) (lf 864785697394393132) (lf 4630683653) (lf 4630683653)) (node (lf 16174817425) (lf 9150666023434607001652) (lf 16174817425) (lf 16174817425)) (node (lf 102762089264516544363790356) (lf 1071944681774759950) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104664576181)) (node (node (lf 11611021453) (lf 1117015863829921888) (lf 11611021453) (lf 11611021453)) (node (lf 1581241) (lf 9372062998708729348180) (lf 1581241) (lf 1581241)) (node (lf 1728715) (lf 9002857866071852417044) (lf 1728715) (lf 1728715)) (lf 139105067245805)) (node (node (lf 10805764245) (lf 9371954874934276915216) (lf 10805764245) (lf 10805764245)) (node (lf 11953940565910645915652) (lf 104466221785148) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241477) (lf 1099008062188847212) (lf 15638241477) (lf 15638241477)) (lf 3457327)) (node (node (lf 1368229) (lf 7822230229749414133804) (lf 1368229) (lf 1368229)) (node (lf 15906414733) (lf 78074720927756) (lf 15906414733) (lf 15906414733)) (node (lf 16980484331) (lf 107763548586026) (lf 16980484331) (lf 16980484331)) (lf 3252619))) (node (node (node (lf 9597689991) (lf 1008913530995081268) (lf 9597689991) (lf 9597689991)) (node (lf 29140480991253) (lf 9150512907644345892928) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827033) (lf 8560136005003482988558) (lf 1827033) (lf 1827033)) (lf 9298262528114529304756)) (node (node (lf 113259362508934) (lf 864770297587531792) (lf 113259362508934) (lf 113259362508934)) (node (lf 1126004373065187498) (lf 950373879980359692) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 16980386013) (lf 765703206855852070) (lf 16980386013) (lf 16980386013)) (lf 210015244697710)) (node (node (lf 972878685320429704) (lf 1144008871808172060) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 13490512007) (lf 76974940848136) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 9002812838871671652388) (lf 16040911015) (lf 16040911015)) (lf 3260741)) (node (node (lf 10994736873683535806474) (lf 9298059827641410191404) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 131405532684431) (lf 6789140486433576091660) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523735119) (lf 8560226096787239862322) (lf 8523735119) (lf 8523735119)) (lf 3359103))) (node (node (node (lf 13490004103) (lf 1008911880586788928) (lf 13490004103) (lf 13490004103)) (node (lf 99517816152213) (lf 9372062987713613070400) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973385289) (lf 130851414065166) (lf 5973385289) (lf 5973385289)) (lf 13872496543862660726840)) (node (node (lf 14026940559) (lf 7379508356586416799760) (lf 14026940559) (lf 14026940559)) (node (lf 12953559221) (lf 122607895838776) (lf 12953559221) (lf 12953559221)) (node (lf 1013431976714698912) (lf 1098971778305130538) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3326217)) (node (node (lf 10478164998020038557708) (lf 1135012667535654940) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 99135754527527676485861384) (lf 1098966279136378888) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16712016103) (lf 8560226089090658467876) (lf 16712016103) (lf 16712016103)) (lf 3539285)) (node (node (lf 11611234469) (lf 9298276000423524368428) (lf 11611234469) (lf 11611234469)) (node (lf 62128917192721) (lf 97865930522636) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946257) (lf 7674728343549600366652) (lf 62129856946257) (lf 62129856946257)) (lf 1008913528579162128)))) (node (node (node (node (lf 1597579) (lf 123156241842204) (lf 1597579) (lf 1597579)) (node (lf 7449436175) (lf 9150512901047276126260) (lf 7449436175) (lf 7449436175)) (node (lf 132505178546321) (lf 6936642382528994508814) (lf 132505178546321) (lf 132505178546321)) (node (lf 9224480056519836713138) (lf 129755526299716) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944059559947) (lf 1135020368882270286) (lf 15944059559947) (lf 15944059559947)) (node (lf 1515577) (lf 9150666037728258162766) (lf 1515577) (lf 1515577)) (node (lf 1007699) (lf 6936741465019331723284) (lf 1007699) (lf 1007699)) (lf 17114816747)) (node (node (lf 46732801187861) (lf 7822347307946563190800) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559225) (lf 1062965521677123622) (lf 12953559225) (lf 12953559225)) (node (lf 7315726437) (lf 1071960076145508412) (lf 7315726437) (lf 7315726437)) (lf 3440927)) (node (node (lf 10773132750418740527108) (lf 1080987063388209180) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15906513099) (lf 8707745983091911983112) (lf 15906513099) (lf 15906513099)) (node (lf 16040943819) (lf 97867943788586) (lf 16040943819) (lf 16040943819)) (lf 3309929))) (node (node (node (lf 11074084997) (lf 1080971124496269356) (lf 11074084997) (lf 11074084997)) (node (lf 11289920812058490978322) (lf 9372062981116543303732) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 134705007206549) (lf 8707601871202370748430) (lf 134705007206549) (lf 134705007206549)) (lf 139104933028021)) (node (node (lf 139279) (lf 1144037461594194016) (lf 139279) (lf 139279)) (node (lf 12819341483) (lf 9372026976508780085344) (lf 12819341483) (lf 12819341483)) (node (lf 1663131) (lf 8707800032884510294036) (lf 1663131) (lf 1663131)) (lf 139104664527037)) (node (node (lf 12416458903) (lf 9298275985030361579536) (lf 12416458903) (lf 12416458903)) (node (lf 125908377215173) (lf 1071972722408276028) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547845) (lf 6936723459416915230756) (lf 16443547845) (lf 16443547845)) (lf 3506487)) (node (node (lf 1515685) (lf 9297969755648862617644) (lf 1515685) (lf 1515685)) (node (lf 1062963874826322060) (lf 747685508469276684) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16175177957) (lf 114360618450986) (lf 16175177957) (lf 16175177957)) (lf 3449251))) (node (node (node (lf 13355835527) (lf 1135006073083625524) (lf 13355835527) (lf 13355835527)) (node (lf 33538930286613) (lf 8855392024062220468288) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728711) (lf 936853185627815950) (lf 1728711) (lf 1728711)) (lf 991351)) (node (node (lf 44531361898509) (lf 1008885487810871312) (lf 44531361898509) (lf 44531361898509)) (node (lf 1126004372394033306) (lf 116009215311886) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1843423) (lf 936839992696242214) (lf 1843423) (lf 1843423)) (lf 1148555360443678942)) (node (node (lf 1946378259) (lf 954862082686615580) (lf 1946378259) (lf 1946378259)) (node (lf 8486430125394151096454) (lf 7674485120582419595272) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 8707691955289546227748) (lf 1908841) (lf 1908841)) (lf 3457353)) (node (node (lf 1417261) (lf 9371873825534146887724) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125265038) (lf 8707601870102859120652) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192058063) (lf 134152364916786) (lf 132507192058063) (lf 132507192058063)) (lf 3473791))) (node (node (node (lf 13490069641) (lf 1080971125838446656) (lf 13490069641) (lf 13490069641)) (node (lf 103916265447573) (lf 9298113886230101524552) (lf 103916265447573) (lf 103916265447573)) (node (lf 8120901705) (lf 765699907515662356) (lf 8120901705) (lf 8120901705)) (lf 1121531563521933496)) (node (node (lf 114909770817677) (lf 8855247882485865283600) (lf 114909770817677) (lf 114909770817677)) (node (lf 16980091061) (lf 129756533358700) (lf 16980091061) (lf 16980091061)) (node (lf 1892581) (lf 936846589766008882) (lf 1892581) (lf 1892581)) (lf 3375377)) (node (node (lf 2342926) (lf 1008916274136809500) (lf 2342926) (lf 2342926)) (node (lf 128107668906181) (lf 7231862342004387381256) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241481) (lf 8707908128071660404772) (lf 15638241481) (lf 15638241481)) (lf 3490135)) (node (node (lf 103915460059301) (lf 7600923348458071916596) (lf 103915460059301) (lf 103915460059301)) (node (lf 16174948559) (lf 7231970430594467725324) (lf 16174948559) (lf 16174948559)) (node (lf 1657386792662138960) (lf 8707800054874742849596) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 1135014318145765392))))) (node (node (node (node (node (lf 1106053) (lf 107213926793244) (lf 1106053) (lf 1106053)) (node (lf 11611185293) (lf 9298023803242437673012) (lf 11611185293) (lf 11611185293)) (node (lf 132506252353743) (lf 12751831052) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194345) (lf 127555966140476) (lf 16175194345) (lf 16175194345))) (node (node (lf 2885787659) (lf 1144019869408149568) (lf 2885787659) (lf 2885787659)) (node (lf 134702859460757) (lf 9150666034429723279432) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101272265) (lf 1098966279941685268) (lf 15101272265) (lf 15101272265)) (lf 2056315)) (node (node (lf 7674566190327676371080) (lf 7600923328666862616592) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 17047224511) (lf 1728672) (lf 17047224511) (lf 17047224511)) (node (lf 1925351) (lf 846777895753318456) (lf 1925351) (lf 1925351)) (lf 3178773)) (node (node (lf 123708011454609) (lf 954876376337989660) (lf 123708011454609) (lf 123708011454609)) (node (lf 8560262138234951729288) (lf 7231889363602151653384) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150666052579048063176) (lf 134151425392676) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3408225))) (node (node (node (lf 872488965) (lf 136352529055772) (lf 872488965) (lf 872488965)) (node (lf 1417361) (lf 9150539922645040398388) (lf 1417361) (lf 1417361)) (node (lf 1745107) (lf 747685508603494414) (lf 1745107) (lf 1745107)) (node (lf 66528305913909) (lf 8781713142954398154832) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9887652997286160605194) (lf 1117009268907638868) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1405189058732695604) (lf 9150593983432754987092) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 12765696388744587329562) (lf 8707664924895688933396) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 68727329366077)) (node (node (lf 12147925125) (lf 8855391997673941401616) (lf 12147925125) (lf 12147925125)) (node (lf 565315) (lf 14966669354) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 1062957274937262148) (lf 7315693637) (lf 7315693637)) (lf 3195173)) (node (node (lf 12148121765) (lf 1135039055815114780) (lf 12148121765) (lf 12148121765)) (node (lf 15906513093) (lf 129751499767816) (lf 15906513093) (lf 15906513093)) (node (lf 1941613) (lf 8560136020396645777450) (lf 1941613) (lf 1941613)) (lf 3375473))) (node (node (node (lf 11074183301) (lf 864790095440904244) (lf 11074183301) (lf 11074183301)) (node (lf 33538930286643) (lf 8855337980866691924032) (lf 33538930286643) (lf 33538930286643)) (node (lf 9002984002601856041108) (lf 6936777490517815869454) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 139104664461493)) (node (node (lf 647183) (lf 1144046259834699888) (lf 647183) (lf 647183)) (node (lf 16845873323) (lf 9372063014101892137072) (lf 16845873323) (lf 16845873323)) (node (lf 8389402717) (lf 747687708834709540) (lf 8389402717) (lf 8389402717)) (lf 1139548160517701820)) (node (node (lf 14564139157) (lf 900814488306286620) (lf 14564139157) (lf 14564139157)) (node (lf 8412670170696942895236) (lf 15839518828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 7674611236765148987428) (lf 7047274535) (lf 7047274535)) (lf 3408193)) (node (node (lf 15637717129) (lf 8265006130714777223212) (lf 15637717129) (lf 15637717129)) (node (lf 61028331806735) (lf 882793497290637324) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906676909) (lf 134151828045866) (lf 15906676909) (lf 15906676909)) (lf 3219847))) (node (node (node (lf 9740205138888510980100) (lf 900827140743299136) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 33538661720085) (lf 9150593972437638709312) (lf 33538661720085) (lf 33538661720085)) (node (lf 1826967) (lf 8560226076996030562318) (lf 1826967) (lf 1826967)) (lf 17114783987)) (node (node (lf 1225023080250834952) (lf 6641602564839673528336) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 35738221912093) (lf 14161182740) (lf 35738221912093) (lf 35738221912093)) (node (lf 1585320401323098192) (lf 801734202898137130) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3285391)) (node (node (lf 33537050976269) (lf 1144013269854748700) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729796874309) (lf 801728703729385480) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282160193960349040712) (lf 8560136017098110894116) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3539279)) (node (node (lf 59927477723179) (lf 9371900847131911159852) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535523123217) (lf 6789167508031340363788) (lf 44535523123217) (lf 44535523123217)) (node (lf 1144046262788374758) (lf 12752191544) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 810737552788455440)))) (node (node (node (node (lf 1597573) (lf 107215269134364) (lf 1597573) (lf 1597573)) (node (lf 15906218125) (lf 8855337974269622157364) (lf 15906218125) (lf 15906218125)) (node (lf 16174948553) (lf 8707800028486463782924) (lf 16174948553) (lf 16174948553)) (node (lf 16175145169) (lf 134153036005436) (lf 16175145169) (lf 16175145169))) (node (node (lf 13624254603) (lf 1117002671837872200) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424759956) (lf 9372081006510169096264) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777865) (lf 6789140490831622602772) (lf 1777865) (lf 1777865)) (lf 8523833459)) (node (node (lf 12013707411) (lf 9150449830861283524624) (lf 12013707411) (lf 12013707411)) (node (lf 175926223011896) (lf 1004406082002976804) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990891) (lf 1062950677867495480) (lf 1990891) (lf 1990891)) (lf 3391773)) (node (node (lf 352291) (lf 1135020364117164060) (lf 352291) (lf 352291)) (node (lf 1695947) (lf 93467615510536) (lf 1695947) (lf 1695947)) (node (lf 7315742763) (lf 7674692302657953431590) (lf 7315742763) (lf 7315742763)) (lf 3514795))) (node (node (node (lf 2483134469) (lf 139651063988252) (lf 2483134469) (lf 2483134469)) (node (lf 1581201) (lf 9150593965840568942644) (lf 1581201) (lf 1581201)) (node (lf 1744981) (lf 936836692953399310) (lf 1744981) (lf 1744981)) (node (lf 136905641320661) (lf 134155988795496) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 9731940491) (lf 1080987063388209187) (lf 9731940491) (lf 9731940491)) (node (lf 1515701) (lf 9298239993616737894484) (lf 1515701) (lf 1515701)) (node (lf 1810587) (lf 8707691946493453205524) (lf 1810587) (lf 1810587)) (lf 14020088513050675216444)) (node (node (lf 954862087049461892) (lf 8855446040869469945872) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1613893) (lf 1062965522885083192) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 1062977066146562152) (lf 6778560549) (lf 6778560549)) (lf 3326245)) (node (node (lf 8412526040113556504708) (lf 1144052852273938460) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15906513037) (lf 6051171644292049518604) (lf 15906513037) (lf 15906513037)) (node (lf 139104396091627) (lf 12752076842) (lf 139104396091627) (lf 139104396091627)) (lf 3482023))) (node (node (node (lf 1105927) (lf 954862087988478004) (lf 1105927) (lf 1105927)) (node (lf 33538661834789) (lf 7822347334334842257472) (lf 33538661834789) (lf 33538661834789)) (node (lf 974919) (lf 8781478919489890746382) (lf 974919) (lf 974919)) (lf 9298276040563618513076)) (node (node (lf 927820697673220230) (lf 1144052856904466556) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12013887643) (lf 950350790235832332) (lf 12013887643) (lf 12013887643)) (node (lf 8389369885) (lf 936838893184614436) (lf 8389369885) (lf 8389369885)) (lf 1720444884832141422)) (node (node (lf 972865490509791368) (lf 1080958476085461020) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 4899528711) (lf 6936606350433440595976) (lf 4899528711) (lf 4899528711)) (node (lf 16577798375) (lf 6789203550022498926628) (lf 16577798375) (lf 16577798375)) (lf 3547567)) (node (node (lf 15637880969) (lf 9371810775139363586092) (lf 15637880969) (lf 15637880969)) (node (lf 12322920481182758518798) (lf 10738565132) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 69826572574799) (lf 101167015591986) (lf 69826572574799) (lf 69826572574799)) (lf 3441021))) (node (node (node (lf 9731907719) (lf 927848738507571264) (lf 9731907719) (lf 9731907719)) (node (lf 101716973740197) (lf 9298239982621621616704) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002143725928598) (lf 9003056021156922195982) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 13872496543863466164312)) (node (node (lf 9731956873) (lf 9297933711458680799248) (lf 9731956873) (lf 9731956873)) (node (lf 68723570810925) (lf 116009618112550) (lf 68723570810925) (lf 68723570810925)) (node (lf 1013431976714764496) (lf 936842191719497770) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3178761)) (node (node (lf 10478164998020038606868) (lf 1008911876090232860) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 99135754527527676485877828) (lf 936836692550746120) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803303) (lf 12752027684) (lf 136905372803303) (lf 136905372803303)) (lf 3424597)) (node (node (lf 59926403915789) (lf 9371954890327439704108) (lf 59926403915789) (lf 59926403915789)) (node (lf 62128917192777) (lf 93467883945996) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144045712696983758) (lf 129754720993336) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 878307490117713936)))) (node (node (node (node (lf 1597575) (lf 113262784528412) (lf 1597575) (lf 1597575)) (node (lf 8707709974640019669132) (lf 7822347327737772490804) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16174948497) (lf 129751768203276) (lf 16174948497) (lf 16174948497)) (node (lf 16846332147) (lf 9002947964452679057476) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624500363) (lf 1008919579315667022) (lf 13624500363) (lf 13624500363)) (node (lf 170432221610034) (lf 9371900865823608832078) (lf 170432221610034) (lf 170432221610034)) (node (lf 1007709) (lf 90169885884436) (lf 1007709) (lf 1007709)) (lf 16980599019)) (node (node (lf 29139004465171) (lf 8265042144118633463824) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953575613) (lf 14161313828) (lf 12953575613) (lf 12953575613)) (node (lf 1990819) (lf 936852087324147772) (lf 1990819) (lf 1990819)) (lf 3522845)) (node (node (lf 1400995) (lf 1117009263874179100) (lf 1400995) (lf 1400995)) (node (lf 13893197963) (lf 8707709954294892953608) (lf 13893197963) (lf 13893197963)) (node (lf 15906726091) (lf 6789203553321033809962) (lf 15906726091) (lf 15906726091)) (lf 3178857))) (node (node (node (lf 4630814725) (lf 878307491996762156) (lf 4630814725) (lf 4630814725)) (node (lf 131954281644176) (lf 9298239976024551850036) (lf 131954281644176) (lf 131954281644176)) (node (lf 102762974726248130400632852) (lf 10738581518) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 134706483601589)) (node (node (lf 11610988677) (lf 1117015865977405536) (lf 11610988677) (lf 11610988677)) (node (lf 16711688377) (lf 9372081013107238862932) (lf 16711688377) (lf 16711688377)) (node (lf 2056403) (lf 103364025614356) (lf 2056403) (lf 2056403)) (lf 139105067245757)) (node (node (lf 10134659209) (lf 9150666003643397701648) (lf 10134659209) (lf 10134659209)) (node (lf 14295834821) (lf 1004417078730031164) (lf 14295834821) (lf 14295834821)) (node (lf 16443613413) (lf 15839002732) (lf 16443613413) (lf 16443613413)) (lf 3162419)) (node (node (lf 1515687) (lf 8264952087519248678956) (lf 1515687) (lf 1515687)) (node (lf 15906611341) (lf 6051198665889813790732) (lf 15906611341) (lf 15906611341)) (node (lf 139104127639725) (lf 8560226092389193351210) (lf 139104127639725) (lf 139104127639725)) (lf 3375481))) (node (node (node (lf 13355786375) (lf 1080962877555081268) (lf 13355786375) (lf 13355786375)) (node (lf 64324987412517) (lf 9298086860234290741312) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777863) (lf 8707709957593427836942) (lf 1777863) (lf 1777863)) (lf 9298276040562678857908)) (node (node (lf 113259295359110) (lf 900799095143366672) (lf 113259295359110) (lf 113259295359110)) (node (lf 1126004373065187482) (lf 1004417075508805644) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1810645) (lf 801732003874881574) (lf 1810645) (lf 1810645)) (lf 1720444884832141422)) (node (node (lf 972878685320413320) (lf 864790088797028380) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 15503843527) (lf 720654014831771656) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 97867541135396) (lf 16577781927) (lf 16577781927)) (lf 3293509)) (node (node (lf 11611234443) (lf 9371846803936382615596) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092566125297862) (lf 6936714439023520940044) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735787) (lf 9002947954557074407474) (lf 140203907735787) (lf 140203907735787)) (lf 3383707))) (node (node (node (lf 9731907717) (lf 1008913531800387648) (lf 9731907717) (lf 9731907717)) (node (lf 134702322573477) (lf 9372081002112122585152) (lf 134702322573477) (lf 134702322573477)) (node (lf 8120901717) (lf 134149948997646) (lf 8120901717) (lf 8120901717)) (lf 13872496542763149099064)) (node (node (lf 9731940489) (lf 7600869285471334072336) (lf 9731940489) (lf 9731940489)) (node (lf 12953559213) (lf 116011094507580) (lf 12953559213) (lf 12953559213)) (node (lf 1013431976446263456) (lf 11409817642) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3195149)) (node (node (lf 19193348110) (lf 1144019866924613660) (lf 19193348110) (lf 19193348110)) (node (lf 128106595147973) (lf 10738532360) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257865) (lf 8707800041680603316260) (lf 15638257865) (lf 15638257865)) (lf 3359063)) (node (node (lf 12684992683) (lf 9372062976718496792620) (lf 12684992683) (lf 12684992683)) (node (lf 12396716465226540187664) (lf 6936804511016068513804) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 62129856913489) (lf 8560172059089269456956) (lf 62129856913489) (lf 62129856913489)) (lf 1080953530431176720)))) (node (node (node (node (lf 1335443) (lf 123158389325852) (lf 1335443) (lf 1335443)) (node (lf 7449403407) (lf 9298086853637220974644) (lf 7449403407) (lf 7449403407)) (node (lf 132506252353681) (lf 855765302590472206) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007157) (lf 130855037943876) (lf 2007157) (lf 2007157))) (node (node (lf 15944059559941) (lf 1144027568137027662) (lf 15944059559941) (lf 15944059559941)) (node (lf 4362543157) (lf 9298239990318203011150) (lf 4362543157) (lf 4362543157)) (node (lf 679963) (lf 93468420816916) (lf 679963) (lf 679963)) (lf 2089211)) (node (node (lf 10182836931262867980292) (lf 8855364976076177129488) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115557171361) (lf 14161330214) (lf 106115557171361) (lf 106115557171361)) (node (lf 7852597349) (lf 1098981673909780540) (lf 7852597349) (lf 7852597349)) (lf 3473695)) (node (node (lf 10773348927599370608674) (lf 1117015860944044060) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15906463941) (lf 8707800026287440527368) (lf 15906463941) (lf 15906463941)) (node (lf 16040943787) (lf 8707691958588081111082) (lf 16040943787) (lf 16040943787)) (lf 3342697))) (node (node (node (lf 13221568645) (lf 1116999921515298860) (lf 13221568645) (lf 13221568645)) (node (lf 12148170899) (lf 9372080995515052818484) (lf 12148170899) (lf 12148170899)) (node (lf 134704470204565) (lf 90169483231246) (lf 134704470204565) (lf 134704470204565)) (lf 136905641205973)) (node (node (lf 5301739535) (lf 1144037463741677664) (lf 5301739535) (lf 5301739535)) (node (lf 12819341467) (lf 9298276029010826690656) (lf 12819341467) (lf 12819341467)) (node (lf 2056347) (lf 9002947938064399990804) (lf 2056347) (lf 2056347)) (lf 139104664395965)) (node (node (lf 10805747849) (lf 9372062961325334003728) (lf 10805747849) (lf 10805747849)) (node (lf 117111478853765) (lf 12617146428) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 91270471270436) (lf 16443547813) (lf 16443547813)) (lf 3211577)) (node (node (lf 1351817) (lf 9371756731943835041836) (lf 1351817) (lf 1351817)) (node (lf 1062970472298791052) (lf 765699906978791436) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16980517101) (lf 8707908131370195288106) (lf 16980517101) (lf 16980517101)) (lf 3473785))) (node (node (node (lf 13356032135) (lf 1135014320561684532) (lf 13356032135) (lf 13356032135)) (node (lf 64325524332597) (lf 9150539929242110165056) (lf 64325524332597) (lf 64325524332597)) (node (lf 2023635) (lf 1071961174449176590) (lf 2023635) (lf 2023635)) (lf 1040503)) (node (node (lf 44531361898505) (lf 1080943082922541072) (lf 44531361898505) (lf 44531361898505)) (node (lf 1548349) (lf 950362884998135822) (lf 1548349) (lf 1548349)) (node (lf 1827023) (lf 1044926383753330726) (lf 1827023) (lf 1827023)) (lf 1148555360443547838)) (node (node (lf 221203) (lf 1008905279020367900) (lf 221203) (lf 221203)) (node (lf 1646665) (lf 720657313366704136) (lf 1646665) (lf 1646665)) (node (lf 66528037642341) (lf 9002839860469435924516) (lf 66528037642341) (lf 66528037642341)) (lf 3359055)) (node (node (lf 33538124898341) (lf 8265096202707324796972) (lf 33538124898341) (lf 33538124898341)) (node (lf 8781650092016033906830) (lf 90169349013516) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735759) (lf 7674692312553558081592) (lf 140203907735759) (lf 140203907735759)) (lf 3506559))) (node (node (node (lf 13490069641) (lf 1116998271643877440) (lf 13490069641) (lf 13490069641)) (node (lf 134702859493557) (lf 9371900862525073948744) (lf 134702859493557) (lf 134702859493557)) (node (lf 15101272277) (lf 801728704534691860) (lf 15101272277) (lf 15101272277)) (lf 1121531563521802424)) (node (node (lf 14026940557) (lf 9150395787665754980368) (lf 14026940557) (lf 14026940557)) (node (lf 16980091053) (lf 129757338665068) (lf 16980091053) (lf 16980091053)) (node (lf 1925349) (lf 1044932980823097394) (lf 1925349) (lf 1925349)) (lf 3408145)) (node (node (lf 19193348110) (lf 1080973869248479260) (lf 19193348110) (lf 19193348110)) (node (lf 128106595131529) (lf 8560027915313891016712) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803273) (lf 8781695104366632828964) (lf 136905372803273) (lf 136905372803273)) (lf 3539287)) (node (node (lf 95119232770189) (lf 7822284277342989189172) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448465) (lf 7674692288364302270476) (lf 14027448465) (lf 14027448465)) (node (lf 1657386792527921232) (lf 8781587031169715273788) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 1144021517400522768))))))
set_option maxRecDepth 524288 in
private def p32470 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f0e08e84cd0c4e3baa3e6c7cd0f713f0638a878f0fa10dce1b9866e9f7f39240bc4f9989c23e627dec4ad095e0b5a7ddc4230c4610da7dcc1791f6f3b4c1894fb389ba3eca7dac3d301a53ece24584f29f633b441884faf890a3d4a7d6c07d1cc93e2e26e8f8a9f5715ac3dc4fa980ee01bc0114fa78c4e19ca77ac65b1de93b9e23d84c71dcd1ce63eb87388eef1f5c3bb84509f4b199c334851a9f4712947874445890a11127d0c61f0ce53e7e26e8419090e13ba3a6c74f0e993e763ee87638f5e1d8a7cdc5bf082e0efa7ccc6930dbd3e5e32484d90d893e560ad8f9389923cb27c8c2ab02993e3e23d8f8d899213a277ec4dd1df93c7e3688f1f09d13e2e20f84f49f1304ac2224f8788fa3e162b1867489cb11e41f784e49f0710ac2604f819c72008a7bfc40b07b90dce22783729efb136c7b04f7b8af23de428d4f6185f23d827bcc5af0d2e1b027bbc6891ecf3d9c0bc4f7588f20fc42734f7389b211127b8c3111edf3ca43a24eb3884e3aca391c74f0e453db6269841509e13dae1348d568e771ef439d4f698cca198428d4f6785aa3c3a76aced502f13d963e687cb0d613d8e26a8f618d321b127afc7450e961e363eb878f0e321e347aec179093213a27adcf0b1e1d3b4676887d49eb3177c1eb4f2f9e5e1c627abc3d30bd11a6e34e869b0a353d56215869b0c393d4e21384d708893d4621384449e9f0cdc2204f4d87fe0e3c1dd4f4b8e8a0c427a4c74b0e4205ea7a3c5310b953d1621384409e871e3c3c64f41899a3b2a79fc4d50d893b962bc8ee49e7b02f40be4f3b882613ba79cc6310c82146a79bc66309c218b431c86931e6d3bae2118eea9e6f1b7479ac5d70bb6146a799cf2b1c753cc624881509df70b9477d4f2f8fae1e12796c4e91e571e14794c7d70e3205e2793ce3b1e4b0c3c3c6878f0e953c8e246857f0d053c8626e84891df93c7e3c28f1d8fae1f5278dc6891c761e1478cc7d70faa3c3a78bc6991e2b136c2df86c69e271a247874ef9823a3be2788c7851c753c3e32f86d09e1b1b44785c7d50fae1d141874f098ba21b4a783c78709d13c1632f8ef49ddb13747764f0386a20e22780c7cd0f953bfe3e7876f086d3bf626984f29df71abc72f8e3a8edf1ef43b74ef9899a3bde2118473086e15b471d4ef58d123b343688ef38f961f343ec4ef18d3e198c777c4e1060a1b7a3b6c76d0f9a1c6a776c4891dbd3bae21b876f0f7a1c440b74ee98a9a1b72773c6af09d2397e72f87ca9dcb198c270856f0a361a742eb86dc8b37109c31f859b0a353b8e31686390a351c863c787209dc339840b7470f8f9a1c3a76fc4d509e53b76236867e9db719cc76cc78d0f1e1f0276bce431dab0c3c769c7191da31f5c3a24ecf89c2198c36f4ecd8d121aba765c15b1d93390c0b78ec78e321f5c386439982ca0e642604e8989ba3a22762c4830cfd068601b81a09d87135c19b84428ab3023474545578ab2155c2374ec18b3e179a756cead0c32008428d4ebf88d60e0a75ec53d087e195a75dc0ed01710f0e2aa859f078606ca75cc4910cc61a0275bc53d0c9d3ad62a685e68e7f1c9c3e3873e9d6713442224eb1891a16143404eaf8126076a19ac32706693ab60cc82710c32090a3abc7830ead3aae1d183b709813aa61a983889d4f1af41814ea58a8e15a2751c35500453a8604380a89d3f0c9c21883328d0b012421f812e8cfb19f422c86848f371ed43cd4e9d8b26172a74dc16502c6008a37bc7c70ded3a6626d86c48dc71b8c00247a380b6076c28381b28eab14ec2e5452b864e14ac21883348e6f064c0238283035d1c2e1d8839f09811b9e3e287368d9712ec1df46c38d8612b4365412182121d54373870b02411bae37587a28f2b13ec37587948b2f16542cb84c09d2f064c29f8619035e002c1214e958b32076a749c329009615041a343c38022076a1dec3c309560ef2748c48f07111bee3c186fa9d1f1be43a9c7b50ea53a363d087298f6a1ca2745c59f03b53a26268847f09e13a1e35c820d0b953a1637e8e838fae1c62740c5350b0d0356228871d0f7a1dea069c0d30022035273fc61904ee194a73ec097098139ee30c85330c9939e63dd87bd0e911d763d7875c9cef1374243841b09e139d626e842708fe11ba739c4dd091213ca738c4dd07f60e3c1ec4e5389be394a737c08d03f202e2736c37d06ee11ba735c59f0bd116862d081da9cd30b6c2cec6a30d42146a1c5c35306aa06ca1c2c38b08ae0e122cdc59d0b361302733c48f02a5399624781548adb1e1c2b5c7cd0ed913e62b684f90ad5398e266843502da1dbc3de87109cc31c3c72fc7cd0f0d39761cb83de9cb706f46664765837a2eea376c6ed0ec9394624384dd0802394425584ee9cab121c20083511ca239541c483950a9a160c2f34e59855e04ac0a94e5789be0d441c783f907b1395626e84011ca70d441ee4e5186a2137420083d89c9f1a7c3704e4d89ba103426984ee8bdb0e3c1dc45eb8bda141c2f54e4b89220552724c6d105ab1c843c787de82af168c260414d82ae116c0a642d385aa12fc1694e478a66161a722c5b50b8a146a721c15b02f13906234845901020e1a71fc5f70bea380a71ec07b029d38ee23984c509d138e6045808f098138de28984ff008e06ba71ac10f04852f660c581a096a32f64017802b16a12f665ec802716f9) (ReplayFast.packedGroup 6 0x5f41e690cb8ec61c7a864c6970981431e34c84c09fe7187c7f950c58b9e1b3a861c3b9008a0d1a860c4d509dd42fe02080b8a17b0e4428d50bb9fbe189c7e850b99c8a0e441dc50b789421b3a85ac4a50da142ce7418f1d1f473e8c0bc50b1872a17641eb50af8d1242b632d86cea1570b442604e49817a39240be46e588460e241c28349065e1b942b58432a153142432650a781263a2a852c71d0ec2410a851c3491ce142868458f0ea13f196c368509d8baa1b5280bc61f202d426e1a883d8a1333f6434b86c4a11f187c847509787260eea84ac65b1e3d424e1a583ca86e7188c2b18372a12314dc2e5508f865e10ca846c3910981422e3ef90898e4205f2843c48909dd421622b84eea10713143118e3b0ada10ca840c4c909d2056c83fc7851d0605da83ec07f091a1614820507b886a3c1e2b58f06a0f3131431390628f630f3c7ce86d28ddb1bb43d850778cb641d634486d0a0e73f843574f7f891a16147bf8386a0e315ac3bc8365086941be2ae8680a0db3eac219506b871e0f5a32bc5d3079d194632b85010ca141a624484f6a0cf148c5ec5065898a188c831c4e70ada10da374c6e909f5418639087df1dd5417e24384eea0bb15742b183851381414e829866ea0b7134423f84eea0b3196c3448fbe9d8712047615057809615040d750559db213b2829c44f06dd41462b18676a09f1e24276504d8eb61dec2b1836f089e19d281cc5df206f1a4c36e5035a0721b727bfc4690d013d662c2867c9df712843584ef788d21a0a002c00501493bae2e886d49dcb0e742604ead89a613ba743c5850709398e3448f08800b001437c4e5986a20e023ebc4d109e51f1e01d803f0885015e02b846e8f8b0d047a247bd8ba617ea3ddc4690701166e317859a8f6b121481a47b389223b923d7c4cd1dd51e962638efa8243093409047a38846398a3cfc4c51ded1e4e0cc8eac8f1f09ac81b478388063d623c0c4df1efd068629781a08eff065c3d143c3832e0f0a3a7c5951d0d08f62428e588323064411e41d5831e0752198c32706610cce1938332833f062c0cf41a58316069221bc423086d10ce21184328873108c21c41a38316068a0cec18b0339042e3a7810a8e0b1e3c38247158f1e1c52002c7b500091df63e387b28ea31f1c3a847098f8e1c22393c7c70e4d1cce3d787328e031ebc38047798f7a1de23bdc7bd0f75129e3eb84a68e871d0c3cf47598e861d62379c7830de51d063d287408dc71f1437144fb8f2613ea253c781094d11463bf84508ef31dec22847058efa1142372c77908a1042e382810a800b1b94002504b84e2044630c811104853d3e24084d71e9d0cf626c833c9dd313847744f6d89ba3db2824c1871f153b7e2708ede8a5700d42954eaf832e3aba2acc1970ab139fe29f8e7e9d2f09dc74b438b832a0e2a2d0c1970b41393e2708e4e9cbb137c72e41af832606ba1a3c329068d1876215861c822710b408941b3832a06ca27ac4dd09e913ce26e84f289e3137427844ef89ba13ba224c4270891110e2138442888f109c22343d989be0f6227bc4dd09ed0d76195835c83b7065c0ed43db89be0f6a1ebc4df07ad0f7626f83dc87bf137c1ef46dd89c21b72370c4e10dc1090e0cc82429c6b066471a46df89c21b7a815c4872055411e3498ece9eab199c7aa50458262053a7bdc67f0cfa3f643308f7aa08705dc25183caa0830d442028388a07f0e3c1df503d8afe19ea81dc41107050cf6213864506793ba63348ee8a07319143198f348b5f16bc7d2503784ca09b46ac503582a205540928fa8a0670cbc1c15031871a026c1df502f8cc63ddc4e7502d865e169c1de4eff8c523bfa815c4dd09a6103427850278c52409a77fc423099e0bc477f50298ee61f4277fc6af023a3bfa772c663056619fc34186311dc93cee2698f3aa04f133c1788eeaa04b11ac1c450238cba19ca810c38f203f134c1fd83b8a03b056c7bb501b8f7219ba80cc63d0cfd3b467688312a02f04547a846978d2e1a5428d475b8f7a1d6a38bc74f0e2d3e7e26a8f9e8fab1f5c3ea86d0a02b137476f4f2d9e5a11347df50138c7a4046159867c9f1312147c4500f8166008a21ac4230869403624584d51e77137479d500b8e1e1d1a804c5cd1ca539362458e4c9cef060c73b5007822a3dce2418f729dd70474775500582b63cb2800d0010cf5400e331867ea003180415d86c29fff04740b74ffd84b2094c0b746e9800a1e0c3744ffb85be3c527fcc7850e331f5c38c8e429f1319247c44e8b832e3a2a222c42709b211127fbc1651feb0e4c2604ff38846045421b4ff18992056c7958fef88f613a27acc3511eb13fb61c18feb88d6053a7f4c70f0dfd1dce3c787728e071d3c381475f8fae1d7a7f3c69905fa18f43624fe5807202e274ac1971d293f8e33d8f551dc93f86252849702dd3dce2138f729fbf108c23b811d0c4e133421b4f4f884e3d3a761c4271d853f763a683148f5b1ebc3d64edd88b63b727edc4db0b7e1b027ecc6650ade19ea220c4db0d810cf619e84409ee718ec7b94f89884e13647c44fd789b61b1a7eac4031ca51cd63d787348f9b109c7c447cb8f9a1f2a7e9c0bd1e933d241884fd19f5619ca7e7c38f09813f3625e83c09f9718cc28d4edb88f638ec3138eda9f93049c0114fc785c60c3a78fc4c70d123c7a7e2c70d02e1)) (q (ReplayFast.packedGroup 6 0x10c05c477f81261dfa8b5c5310d8545a620883848eab16643aa516789123cea8b2c69905f23c528b1c08d03b5458671d915fa1661e128aec3fd07b5456e19684c0a2b314fc3265153865e0eea8a6c4c509cd452e2ef83d6a2773a0c3c28f74a2270b5436a51118ba60f32883c0bd01c943a632f8f1e8b47168c04b81daa1cf1cf439d87211f471f6c7d150e3808606ba2bec5770afa146a27dc4fb0eae0cc282ec57d06720e027d5c0bf21c60f3273ac5850d05390605f8176939f1d6439749cd8bc6178428d48358dba17344d8435d86ba11ba02ec05d106a27262458efc938b047465b49c388663eac33749c1855e05524a2c66f0e0b1c143e048e99e26197c3bc87da80bb017441a905b07c225140ad818311d2393420983fb138227244e180bf069605dc38f85d30ec60f3a02ec83509163cec4e4805d1389272e26a8fe680bb20d402e84d5091613bc1f08423128a056c0c188e91c9a0fec4e089c308ea02fc1a589cd139620d40c1905d11d127361a5883509aa122c27783e1220e26c202ed0e71c8220d44a2815b030623a44e4805d139e416c1f083fb1c9a270c4e085cf017e0d2c4d8c3cf0caf1d9c391817680bb272441a8e4109a227344a2848b20b60f841fd8e4d13862704874805d1396158c32b8443025626c418182f11c8e381a32bc9cb08fa158c30f834b106a060c47480bf065e44e43b0865680bb43a441a818311d2390482d83fb138602fc72689cd128a122c321866313620c0c1788c5b057244ec34181351cea154402e835ca1d320d472084d1139a25142458f51025605044d8830320060bc44e586251c1d391e2998e47205f14243274e41a1ce40bc41a818311d239041fd89c3017e43a472689c1069627144e584770846444a720c9c9138a40bc4e58477106a27340c188e9017a43a47208063010227041f98372a1d325140ad871d02ed390681789cb138a1974720502f928a27340ad90e9205e4482874c835030608da873c835214b122c79d505d817e444c8524e41939227343118477106a2514267815b030623a405e81770e361c742b5877b086619bc197905c938f117c33f483787260f0241ac9c7106e20d48748e4121ce3dec4e58f89136245341508d12938f271c4a284c9106e20d48748e4121ce3dec4e5847b2296187c888514b906e20d48748e4121ce3dec4e59153022a271c23d84d90b7e251426484e90f0e1c3c34c914b0d91454e4e38837106a43a472090e71ef6272c23d8f89136213642428f510c3e41cc87490e7138e25142648837106a39047bd89cb08f6454a8aac7230f85439e4e389cd098e45548735157a26e398673084e8a2ab27348a68e4121d212144e38583010225148aa814d1cca04ac235846d13620c0c1c382f1087e341c34082a11395455626382b9055e272c4d8847b0c4a444688891538f8245467a184e8a29f185c327514d9c82451e11981889ef7136431d8f7aa26b022405c50e7938211e487350e5a1f6054a826c469071139064e390e9226a25142648e411f1226c44e49147139611ec27487890ef6413430f843f229a43944e082a120a14396888848501024394732514da26a04fc8748e411f12413421f861f128a271c4e484c9228e272c23d84e90f121dec4d88237229a0a8433b514d820a41728a5c2df226d45261a883d6a09b43a42428e4109b23d141978945138e27242649147139611ec27487891f1226c47a789c107de0a848265147a1d2121472084d90c763d1415c8835106e0d0433f86610cca39148a2c6970d8144d68748e4109b2272424289c71ee6110c7a889cb065e187c23d913513820fbc2b1904fa272413a8a1c0710266053a8a0c789227b1dec839c2a1204539064e490e9138e2734263913d022a04ac094894513620c0c178914113960ae472089c109ca1e1c3878f012286187c83951439bca19f4707857b04c606bc6b6514185e2131c23d862509d21e1c7acc70f1e0241ca720c485057216147ac8683087e390289ec9c71392273426390e9090a44f44e5847b09d21e243bd875b226a27041f78563227f135c7a984430c3e0cbc829513da1d20ae489dc945139a121426b8f53088618fc321834313620c0c0d782f1196e37941308d6ca2731dec3ad9052a26f056c0b751359d8643a2899cf4309d544c6038813321e516be2dd85aea25f1164236814ea25b124415c9121225711b40a85129897a0efa893c58120253dee24882b91ef5449602291238a7a0d1a890c4910b020ae4341511f8196008a783cf07086d44761a38539077d446e02d81b29a1f19b4687511989b616fc86951178d320bf43645115a1e611b434145ed87fa17b2889c65d0ef1444614e9022a21f198c341510d8b4e17fa885c2b9221301ec0a651078b9a173c4e791058d26440e33186dca203018c14e814ca1ff01ec0aa50fd88ae11ac0a950fb80f6062287cc65d0cdd43de2bd851a86e71d6c3bd8372a1eb0e3c1ef50f389220ae40a950f18696195a877c28b1cf60a4a876c46d02a943ae3b1878aa1d3271c4e284c508e6439e8028944a1cb11ac32e83870aba19ba871c4a302ed438620984f48faf11fc3eb50df865e187c7a250dd8b0219f286dc54d0bd143667e88436a023160480850d789760f0286ac0bd02ed434e34c86c0a18b196c86250d18c860ac433f50cf8d3e1b7a866c6dd0b9a) (ReplayFast.packedGroup 6 0x49be21f8346a1ef15d487b46b388ee10da356c6ad092e1aca936c5ab0bf549ae2458edea0cb11ec8325269899247b2933c4c902b648fa932c15b017e0fac83fd07f09d5498e263915fa2be13aa930c7230fc2427292fc7851e3a485a92ec34707712d1692e8b44a487119c22a9242a4bb1384584831b060d496e57c8aff03da2bb292cc199032e0b6a101c08d040548c632f9230a4af3d7c189525588e647b2929c0fb0311494659381e115b5184e07880d28323184c0c8524f83de2d1a384c7090de14936379872ca49729dc2ea8a56a493090430e52478b1216b2032c72d0de60192922c0db0149490e15790fe8c57184c3155241899211e48f6523f8d123cb291ec0d901a548ee2a28566a473137c27086010bd548de2dc851aa46b056c264816ca29b11cc8a652338be217aa0cec02f033948c6873829aa45f1244341522d84ba09846b5522b851a10fc1454e8f80620cc474780a2a45300ac5ec405f80be016c1ec52278b3207ec7574f578a524894746ce8d0b59180e2c985550c063d5a912c02f17b1488e033921f8eb21bd2650d21f1942099c6a7521f84a2093c647521989163db60c18f6ca42f1754369521386960f8c1e5520d891606140a84a8788f611e45434dcb8c32090a6a9cdcb04c2092c6a94dcb9aba09546e551eb9912334c1308d12997b32f46bb82611bd1432624184d90c763d122eec5dd06ae0f5a7ccc4d7071e0ff42de834107713ca626d90c89a830dfc29a803f068d2fb629885370cf52f4e23c83e309cd20fe23c84ec907311f42b191388f2715ec34047039046158c40942d785f20b5c3498fd685af136c6a08bed0a2200742e481db0b921a4c17c86c505ae3a5c16942d78b921a4c17c8d4117da3e6436285a7001e144400e85030cd20b5c3c9870306491e4e07d80b88e071e4c16942d78d260be478a84e11a822fb41968f9908be130436283290a22008428182d70cd2199c23684590dc2411c1dd83e110722f4c3c98243064a3e5c13c81050e060fec2f4470382b217340a980631e521c0c3fd88a7104e131423980a124311c0e23d883f114a208c3fc914d01421c0a794c81f0fea02840738f290df920fe23d91eb09d920f63d6878a907335045f68f990d260be401086e10b9a199c22c9047107a20fc90b82431f2e20e4403921108ee133441d84e723d747ac3c54da986be161a6ccc00d003602e26a0c19705f206641694bf18a7214f43614bed8d260be45f68be589b617143634bd397a62fc46cc81eb17c92fc60ef81e117e12f4e6a08d5103ca2f4a6b4cd691a9a2fbc0f58dac9ad335a40f281df17bd35a69098d6c97b72f6c6b281e117fd2f6e0f281df17b5352e6d28beb03d6351a600cbcf03d6334a5f6c2f91f321a4c370921f1f492f5e5f68c0117d2078c5eb4c0183d248325f6cc011ad207846d44bdd97ba07940f58d4a97bb2fb40ef8bdca44307a46fe521f8b26167c8ed86c6a43b03b407f83d8a437024406642d784720be434982d71f7b3ef436342d78d261b842c982f904720b5c17c869323660be411c8fbca0c711cc831521989ce1c0e07387030f21485e17c82d2a42b0fec2775213980a07846d65211830a4052907cbbf03be2eea906c1ef1a89482e71c90bea413095c66252078492334a8cdd19b0ce9481603880229b3713247654bf39b3648140f181e117e548166a981e917a5366e6cd8d4103de2f92901c019025d480671c903501713f0e23b8fc2a3ff0104097511b8aaa446a0bad1a717b105ae0b5849902e947f626c85bb0c8a1b028fdc3cd23f3125427351918b06464224dc49b0ef147de023804b088547d628585110bd147ce27f85e8a3e3031c0be51ef8cba11ec8cc91eda2be13a22d7c6c70b5e1b1282ac47b07de41547c251eb8f5a17ea8f4c2f302e10b5e16982d702ca076a8f3c4c709cd47960cc819705a5478e38f87630e3a02fc1a5877909360f2a8f0c4a10791477e30c91dd8a6e193a18fc31f09e5476e25684af05b1444e8898e42a3b310748ebc583071147563908e42a3a7045476145578aae06ca8e8c3970045473e2838586a06b010402284428b5f1a4c2d79034a33f010c8cf51cd81120342777c69f1ddd472e0ad8f32a39312ec1dc51c788b611ac1c351c586b2032e06583d8a38714f41c351c18a1e194a783c4c51e0d46fe1298296a37b273c19847cb8ce61f2c35951bb89b646ca8dcc56700ce1bcc3ce50bb88ee42ea8dbc5c10d8d46d634c91b38b921b1a8d6c4d3235946ae1a591aa8e0b1c1433a4fd18c463f42870c4d321c146c62b18d32a35f170436151ad882a13d27e8cfd1086546ae06389b0a353194469d51a78e521be28d2c6250c46288a8d1c047234314fc0d75197892e13a22a8c5510a9e11ba8b5c53322d53dae8cb91a11ed6374a8d0c25304ae35b28cbcd87232e383a8c0d18109cd467e29d8215035d4676339919b9db2139a101c2031d29466624c84971f7d465e1278ddca32b11dc31184cb21b11e563ca872ea3270dac694519186a2100c1c4518f87ea13aa8c6c4c9231711ec73051899ebe0c3a8c3c6470d8546162ef906aa30702f463051818faa1e128bfc6931e2915b62b68fdea2fb136c2df83b8a2f7188c3395179891a15fc1c0505982b641628bbce4322eb1c843ef91738cbe3baa3b6c1790eda10da8b8cf010d5d45be72689d4a2db))) (q (q (ReplayFast.packedGroup 6 0x40b681686aca6b70e3c1ff83bea6b311ec1519256a6af1b3418483071a454cce2459332a6ab1d34188506d865e41b29a9c2af1a254d461748310a663056c1758fd2a657034c61b52c78ba61bb23e3c0a102e10cfe2d586ac809b0cfc3e3903523ee01327aec4690db93d260638f4894173d749958a0b147e4b1c8f78a30a58f3d74963932b9eba4cac4e482a320ee1f7c7a1934f26620bac4af534f88f64d1a979c4cb25e54cae5058f5d2652259a8b4c33700fa45a2505cf5d14160a8c9958a3108f6495a995cf5d14164b1e81584d3142613d41f0841507f624049a18a1ea563134c1fd92b120d5282e7ae8a0b265646a623d9339268d3fd674d8ff494171a7c7ae84e1235243848158623269e4b1c5058e79854619741898e791f0d4d3e269861f084e3a2494d839b098205649a6c2a31f7146a633587d723514cb61fd84f09fbb3a6c2604f5da58227241528fdd269a11f47ae932c8e7b094c32e873ca69b0a949a6847b1ebb197499382530e7b0a5c39e8f430e423d729a6c61f15063d3c8d24fdda5822724152934d08fa3f74171878d13413f7623e8fdd26194d3696089c9054a4d3417189a108f61e3698687b70f1a1f029a6c30f0e8a3a0c0be80bb018e4d3423d8f5ea69b2a0c72b8a98a693194425d84ad229e0d049a4534b897612b47a78337229e4d2629b83b8a68f131c274534588f64672376c5fd0dda0f3a9a1c0bf268311f432e91e302f93f767ee87c2a5830b9415292c11ea3126476a4eb788863adc7a8533f9f8205c299ec56308fa1dec1b7844f1f0d4cee0ad8fd2a65b4cb44d053398f221d3499bc2a306254cd63d68712a667107c27b53318cb61a24786532f8c4a34ea996c2e325594cae4af932985d64ab2993c47b05464622992c2a111e54c7e0409190a34b4c7c8d28a30a647181436e51c3891e020415781a721fa4a8c14990ef23851dc623e8770a643018c0a6531f848a46943138aa8a63b191c31a851a938711dc4e1531b890e1004277531985aa427a829c2df18ad1dc621987710ad61d743dc9052a62f1674260531585463eda759c47f1d654c4e243835108020e0a751c32b1d454bee31292faa1bf02f437e80e28def17341eb46778dee1bc21b7c77b0eb619dc86f836ea62315740e8530f9d0a038a986c65d054619ca985c2a31da94c26149853725454c1e31186ae9ecb1d1c2528f648c8b19147a851b78d2646da982c07f07114c0e28b864ea05f13f481753019bc6099c6af4ca1994235646e4825519594bfe0d983570aaa0f7a97ec5030a16161a97dc62314554a3e285832b0a220cb494752f996322ba412a8b2ca1cf439c14b52f7808e4b6a97ac08901994b2e78e917289e70c1496584f2a5e711dc7dd52f18d4e38b2977c35500ea0e1a976c0bf07954bae27f850f0c99329e1248ca6a5d3115426052e78c324b22972c5370a721122971c47708fa29e2970c35507114b7e30f9062a5bb15ac7dd52db8a7606ba96cc0c9223d4b5e7418f3c9f471c747d152d58d261b1a969c3051c9d4b461828324a59f02f407152cd817e20d2965c459219d4b2629f864e9cfb138434f8e7d05b14b1e31186251449470627f91c0a58b064c14552c3894a05ea960c2e5061e3b543a384a51e020b9431286aea57f001c00480cc9e07121c2008f029f6f02f47db817ca57b045430f829298af3b542528f0c8fab196c1898fb90e8a12943ea49dd9d063c740bd84a5213d23c64ee80bf11e1311662286250c4627fa622ca070c4e298261ecc57187a077c6225045890a0494822506d88ee41b2089c23f02254aee2298461029d044e0988112a25711648954feb88ae3faa7d3c4771f4d01b640c881b004501ae09592b8800301ac000806c8ce319c42268676a0db41b433b52b9855e442295bc081256b0abc0a6509b880a426a959c66704854ac622b84f0a45b3c743bb849d213d3d5e0f78f569f0b11e47c2507988f641e2828c47920a11e9631487a4a0c71314831513784ca48b2841c4732105434624190d0884b132489b410b884a042a950c4e1254149be29e926ea42b134c90a47838912400a0d0c4e10f05062e0c581a0a4e311fc9385211891648428d1c2892345421e26a9086867b120419e4f9785fa3e5a957c2411ea94ab61518ed6a55711dc77f5157823a455a8e8c3dd07b60d648e852a989ca0fbc3c587ad0bfd4a9e0c287d68dc319a4333869b1e6a1b82952c3e306960f22951c293051618643264effa04e129477f5157898a11cc8ab52a188520cac248866308dd4a7e94f88510c46217a94fc6270c4a22a294ec4650981407e194832d203d4a6e23f84d11e894a4e19685110656142c2049292a5330ca419684d3082a0ee294bc41124fd4a5619485150a0612142218f450256193a949c5e707ad4a462338154a51f179c1ef528d897e1b1a945c5d30baa231a6a5c3290656123c1c34bdb97b6352a944c00f003a02e4943c41722f9066e0cd8bd703da2f72165c2cb09814a1634c86c68edb13343b6528387fa45f2940c3e122fb0ca4196917ca4ff0ca4195807d091e0e0a93dc40b24f549f6194832d09b616fc1e0527b865a0cac8a5517986520cac8bc52798906110a93bc2b71e611db608e815b0ed93d06171811d1e8149d631e927389220acc8014e5985f6069c146439781920e5c1ec440388063962938c4d10885) (ReplayFast.packedGroup 6 0x1f48419219061a11ec372815b099213a43c287871d061c3c8b4848f00fa44247f581cb07113eb69bc8411252e123c03e9219061a0d8495690d910ea3eb286cd0d902b64de403e841108f6132427487850f0e3a0c38792b922d3045491a809b22d143669bc807d091e4ab41b08411252e0c344068fada572049c15792431f5a11842358133071241740118577072602bc7948091020d41b61f48a408dcb123c4ab896d12de189c150865d08ee131486c86e5022a1574836427f8d26270c8bf827f050e05329c6c2af26c94dee0118393015e4472841d219061a0d847c4848504664de403e929708223d3c19b861f0706420c1a88875108e21e4435880d08f6197415083e9099246729bcd219061a291423d8f9512d13afe75f8fac9f0311840998f808f0311f43c0456d8ada38ea9a9c2a126794c0e16a817ea45b187c83947819d063c74916817f0daa0d241a580bb0b9a1e0452850ed88b243b27c9c47b1f254ab60988123029d44fe2e7896aa17311ec9345009880a4022841c4db082201fc7a783370c660e142bb90b90af91b8637086de9ff70f841ff938114a13efe1c791c493a30f8c529445183c633aa186c9d1061a114432e82a326053e2e242914308860d0c0114451a27e0c340ad89d108fa0d8484182e31ff64ab426a848b1f1613c432e8a390812390c50d8fbf0e460d2c24e8450a55b08cc51691ef14713fee171926b1ff63fc45164ffb8d263fea841d2ad06193c367869083061d1e360878047025d1cf61738f70861b27441b082330e7a0c343c69353054a48644d1865b1f0e1edc78e8eeaa6a7486439e913f12bd1e3690c899c861b49ac4ce935312be0a9432e8f870f861d34113878d06194d4e2b1926b103a207c23e8f89055e4ae49b281231326108c32e82a30e0a0d241a5898907fe0e3c1cb911fa23e0f6239ec2a30e7a274423e9353160a4d2a9a9c23326a62582937c04924dd4dde3a58f43107d4d7e32e8f86a6970fbc27653039c8645547c35151a2a21d2a96ec4db016a17249ad49d1a4322742089c123022527464e8919582b64d328c2c0c91cad27469ac89d105460c4c3a28e8302fa02ec0638e57131144fe1519352a13f11ec84f404d891e04a402649d186c24d644be865d05464ab472182e305ce1c7450689d10ef61cec7c4829725c608e4339861f26bd427e3a2874b1e3a3d0c84f4edb8cb63b6a880c2af03a1420e3a3870f1fc141967978f8e9f1713547c550338c3e3aca3c6c95f05c2253239ec2a508f6462439e878c9fb702ec72b4fd185fa3c5a13fcfdb04fe3c527c2c15b1f712c163c8874d06250c56170831493871a4c7ed49458eba1e2a1b0d21914160d841b9ca691fe225d21b0ca0b160a108c311847724320dcc7c28a650cba0d841ff841114a229141a5856312890d8690c84770c46132c2118fd1148a158c33789c30f6e1ddc1b08d2c9fa311dc31184cb00fa123c8194fbb8b9e17ac69c4f858cd62c1423b8623099610bc71d8d3b0f0e19442b591011f750dce1b99219160a11dc31184cb0846282c20b90831fa23e1432e90650f6e1dac8398fbb1402440608a92b8a0cb3c743bb8f1306920d2c8c28a6aa0a3059c5e74f85882e056c31184cb1f0a38ea819c6e50aba19bc83687b9022a4b727e8c3732432282c9814373a4322c1423b86230996282c9bd823312e23f444b483ef09ca41943c481150ef60dcc88090509fa311dc31184cb082201f4247865d1fa21b9414e855d1f5a270c2359032a107105c582807d091e11dc31184cb27193e168418787065e1c3c7809379077a169c2e193770d592c1650592191f0a296c4b6847b098e056c9a387850f0e3a0c3879379227e2974582934b14860fbc69683ff149e0d2c8ca534b882201f48b4d38f020d44fe50592191f0a25b40ad8a5b098e11ec9a387870e1e4de43c28e83082e05dc05d807b020d3e1690c8a0b0cd6135c11991691f0a133c89f847d00d64d2c5008a650c4a0bc4150865d20e6158c3e587b90b4e16ac780805d0d5e02d424e870506964d6c528513f948a11ec035934713f61e24312913c9f0b19ac8b48233090a4864505937b12e211ec26393930f121dec3ad865d12d2158c1f78f85227e0a840958956a2d310448b4539389ce13941f0916912d146168c28a50a69711f49b8530382b64e1c52251699d8604a40958f4f22d24d2c2999302a723137c1c78f990bba16742609369a38a3a6a9a5c48509ae109c761833700fa4d2c092838308c63a8c71c839326d141b67f5814d07060a74836538f817605da9c6c65d0b061b929c5c6dd255e3cd29c4c5390a6e3d129c3c47b1e564d1a9c2c62520e54e0e1f293818696031c963537f8a72172a9bec46908b2160c982537b941625ba9bcc09b016a05c49bbc2f300b9415632e9054a6eb11ec9b8cff9268d465632e87769fdb141c2e547c1a6e21f027e8c48f098e11ec8ca8fd1268a045419783e11fd94dce32e9344a6e33d0c9a7536f8a26172a9b6c34307750cfe177833ea6d70f842fe536988220cdc1dd517b88ee45ea805c311201605c2684c3071a114d9e01581a2a13f465c84f411382c6044a88ed11d0775282e1518a0aa6cb01e4093814ca6c7187c2ae867094174d4c5055361882a3a229afc2af1cb14d761ff8396a61f4c3c0bd464b882e0ef2061c0c30dc50d0632583410891)) (q (ReplayFast.packedGroup 6 0xdac6fc541984f238d28cdc47b233548d626492350e1e1e1c275541788f6420283fc15b20fd3e460c0807d1f215056290836b0002487e90f83309db311ec2b184e51db219ba8fec42d084e04ba7e5c4d923fa3f2c360541380a2009c06d80669bc714742a3836d0bf2159a3e6c4850f9937363e98ecc9abf357c6aa8dd104b637326afcd5f1ad609246f14d5f848e093c6af5411a75a2caaa07c15b05d63dc2a06c47b09d9502e3af8f1d0da140ce08a9032a813121426b8eb6a73b1994330851b1dc64e72a03c5df22095016248867ea807195493c864e9e7f1a4c79f54019d0639029ffccc51be209846c353d5884e10ac32a50b78b0a3c0e0408f029f570c2406546d1879e0f3422790b681ab035436887db0fbe1de4390849f02fd0356252849d01aa05fa24ac3eb1f561e149ea8494a7fb1a7c36e53fb804e14749fcc36b06614fde10092daa26744cc8b94cad81b24d9452283f314c9323e6568cb104d2323a9fac2b7245d4fce26c863b1ec14fc67d88f12a7df056c7b8441f883e41a29f6c66322413c96792918ea2b31664757428fa2b20a3a9f5c62920c53cde14f830a93873cdc4e153e99d0605f27d5c75f1d063eaa1cbc71f072e1d8c22583ce892b13ac24a8656a7cf131c27552eda7361e1497653e5802a006c06653e3a1ee1a0a3e2c63f09061f128cec47323394df620e937ca5c711ec9715201884e48028f1c3e723c544e623e9138a6ff4dfc1dd43cb88f20fc405f83caa7c318ec7a753df84ee4f7630c865498db034c6364ef788ae3bda9edc5d127954f662e793c8a7af38ec2ea93ca9c7b138471e519987ea463c8cc84eca5db02fc1f593d109da126424a844b02f6432c97653d5893213aa32bc0bf0cae0f321e5c34b079546662269198a7a70fc441f53d187d613ac9cd87848ae715cc9e7c3530701410e1f580bf08f23dd41a5878507961d7c82153cd853e46228b8ced5061e12948b88746a7971e149e4ce831e3a1b4c2528178a78f14fc32a4f5b8d120b9414f8f5aa78b199434153c38c520cfa9e0c0dd09d54efe3c284eaa77b3cf49ddcf2f09d54ee602381aea76f468c97b86c8a76b14dc32a53b38d56097c35853b18d121ac29d7c6870d5d484e0639212a75b10b42158242a75711741ec53a98d12422690b87df018e42229d3c35707b141b672b89fc84ff41b413f8a46a0db0fbc83653a58b561ac29d1c4831ea544ce89987dea74314f41dc539f802e007419580cd07b14e762bc867ca7373a0c9ccc0bf02f94e5e0409394a2bb0abc8ae5395891e471c0a95393834e0a2a50bca1707d228929c7c3930131456e214915aa6f7177c8a55159a2b20a2a9bcc3f509d94d969b2890507ea291a9b9c3c1077a0e3c210536b9a9a360c0f48bdea6cb0fc41f7890ca6bb131c76653178b7e103c1dc52c58856194a961c19925894ab60398e66a4870ffc8fdc38f07b547e62e486c89cbf397c358519d898a10ca8b4c5ab1c1545760408e66a2970e3c8ae46e5884e137c1c783fd0bba1b927e7c4df1f9d450e74192c2a23f0d0c22150eb9bca37bc0f38da08927137c1c783fd0bba17b42de85b1092543660638922a0f338043538e28a0ab395c2c34ffb86623fd63a887989f5b16ac2ff4f9b8c4619ba7c1c38f07f2452271ec38f0bc6124a1e5c71f1d061d8c3c291f90795274696b87848f031b742e6839702f6126425184e721d60f32372cf99262d124e28d859d1f050e5e38f8e830ec61e148fd436f871e0ff48a541a1871e0682065c07b01950d8626d8f9a8197032c372847d24320c341b78a0106c2296c313839720e50d863729219061a0dbc1198a650ac6032c500887510ee0d8426d904512de056c32e82a11f0e1edc3dc87bf1d061ce438787ad0d321e0408a8129092605fc14c80bb043e4dac083449390ea21dc23e809b016a02bc02e802305da05cc2498705069629441ff8fbe8f03121421384431c7a450c7c5834308ce3fd21cbc7b90ad63f7c4b7436f81961b9423e830d04660dbc4e88115072e1e04730c3ef1e5527461b7823301961b941869109053a41541cbc9d112e10dbe11980cb0dca11f41b084db061a12148228397022a04a47308ffb101e20341b783ff071e471401180af1f593fee18686e508fa08cc8228361072e04540948e611e57056c2648f2b09cd0dbe23e897112ae25ac32e856305420d2c1b787050f12124c2724e6187c20fbc13f897110fa21e41c78e61238a026c0118fad8192041a1cbd045090a136c8848feb1ea6110c14e861f06520e5c9b984c9101a3eb49ae8f8a9f5b11f44b8896b0cba158c1a5919d09261c121cbc48508860ca41f083ef04fe21e41cb8f8a93a3280c2b68a5c8f0325c44ab896d07de41e213fc3ef13a1032e03d83611f121b9426d9219061a436413f8a650ac60abc95c936502463fec90c887510ee0d7c9bd92190266055422b938314a20e3c065427f861a0d8490c90d912de056c7c48a5b099a1974372847d09b616fc13f8a6b25721e0408a876b1f5a10da86cc6e508fa08cc7ca83611f121b9423e830d101e25b440689710cba108c26284e50f0a1ddc1a4834b12d60abc95c936507fe0e3c1cb8123223d420e2b192a89cc3132473092349f5b187c88b46e5a4320c34841937900fa10447d690d91402296c313847720e61ee42b58fdf0dc943667d693790822) (q (ReplayFast.packedGroup 6 0x7748d1853f2342438c012804b007a52dca5681c1036a4fec6798c851a4e34bc670818f010e0c9c02980690dde1b8c0848e971a014fee0f48ced19e233541b593fb2977014ca5cc7590dea01a2a5bcbcb178e2d340e081b50a4e2f245de836b296b014ca59d21f00d1528ea518bc5177e079c5e554b1999233440f38ccaa95f10c46944451a95e07b422854af99e6077c68d54ad96e607a45b254ab99ee078466954a9a95233240f58ceaa95307940f08ccaa94f143c32a54a5852a33527fdcffb0ad134d60de867c9a5f34bc1b58d269a1f34d46878d2ea947528c67981e51a35528e0f881e919d552860e0949f9a765276699866d1a25526e469862511c5526614291a0a92f01eca435495817e056c05080e328021bf2a49c183019552460958eb28da31c8c3f0871f0ec602fc2e786d09e13435416a8f08866714bc19989cf939e062aa47c3f3291b441c05e93e90df9522e33190030d26441431686830d8e164c87b54878922521a978c65f25e152261a583e7079d1ec62ea87b0a90f0ae40aa4fe38cc63f8a9bbd37706253c1e3118f06a90b198c8674187830e1f5aa41c2ad200542ae16790aaa903190c9d1547f9d064352a3ec4d307f60eeaa3dc5851b6151e626c84c0a28b122c26a84ef0c764324a2b94050cfa199429a83a7228951de0c18eeca8eb12441598152a8e7136c2e49432a8e3060c27b533f8e321c32766d33f1d9951be03c8152a8db190c3e6546b85a60b640b18dca9d0b435474292cea5a3061415582f525a147a605091e8a8d34b5c86f54678c3e1ab2a32c1311e61518e25e84af08220cec05983baa7f30e3c72b8351077603a41c14db1891a0e22631c52127f12d766338b5d06d6318a5c4cdb106d62e226b8c36b1ae12d460168b50a89b1744a268312a8c3135c19b83b8a8bf38346d6945d8436364aa2bc7d702823aca24dc71f0ec61c741a580c709360f4230dd3ad1c6a186c260543f810239929b3c131024650fa7b1c3a70d85054617e8f62829f053c0e48150a60307340a652c781824b1a978d1e302fd4a7e42482a11101216e94f885aa30f0dac74740578266015a7ffd325121d3fb627e8fec9f0331145398a5f0c522812453c52d26cd216e453885b0c52232a71fc1311f0138267048e3f1bf617cc6fe4e099bfe38142fc8e088a9f120c26c854e9d8f3b1c4934e7589b638e26e4d2f11c5d35660ad8f66991f383c3368e068f1f323c3c793009a9f09a46a7425384a6357a4d8c9b1049a098c6a849b19ab2095c6e4492d860a0b5a2ddc5bb230d24ae1a583e7017e26c2494c29f1dad249e2668ffe924b136c2e49116923b124415c8e748a3f0b8c6cd414b8052147c1b5843106663fd42b4413d829604f423749098a5207bc91248f991f235dc2938d7091f314bc2948e1491b7247448489151252249c47c88db125a0c1416b892b0ca2189470948db924e23e448a8929123a242449282df05f224ac46d944f8d12189426786af0f923c7483b4925924e23e448a892928ae249448a892909aa5172492d44f1249515e49586510c4a383c17888daa89f2474a138908924b249448a91ef1251249e48e890928ae0c144968231124e513c8b9545da3de2492a2bc91d12120aac17a891512520c9446d818502b63e4c492532d89a64cb29d2c4cf05e64e92a28c4db1fcd513e3ef87211c86236a48ac91d1212236ca27892509921244778892d24d242cc23c8785122a13ac1f080810b0a41349fa544f923a24240c28f20a88b198471a5013825e054a48ed451288a24b446d891d124e404c3c287911e3a1d3478786871f8e23e417e8f149f8f0a7c7e35013923a249ca28944f11b6515c49284e91f1e11e449489150afe404c47c9443853e510a48ed44f288a24b446d865f28ae249477591330fbe0f841f783e91e86245448e8f8f091e0d44494858528b702041c45445a8a2516ca228928a8b7515ca27892508f60a8c58284e8a8b30b7ca255457a89e249426488daa12b11ec84a545588f245468a88310a8a7031c0c48c36a88b49d4a2288f8a89f513ca28c92b281e236aa27c4d5289e3e1446d544f85460a7c4948fe711f151369e48744a8970a8c187508da11a146aa24c3fb23f53c3632f8f0c86170c2c769ced323e1511e33193fca88b3bc4484829f11b6510e1718ed6a8830ae4758543f85663cc285ac2e51e6d1a5e3a28f5f1ede3c7422690b48a9f1b1433e867f0a9e1a5aa1ecdd31ada092415b8de4a877382c6b6943983c636b2a1bc4d5286b1704a19c69905fe1b1aa18d3c91e95374614f8ed49ad716f428d4d558a6219f268fc0b1016e008a27dc32709f532a66548c831a3e09946834ca99952320412f8c86995309741358d1097bb0da419844f7891613da1fbc5f5078e0fda0eac0870b1e07525ebcd5517ae2f74134824f195135566e88d551ad609646a84d5584a209ac6aa4dd1991a32441298c9497bb2f5c651825719692f5e136826704aa37425e8cbd717ba07c40f38bd0a85f148c0d1542d9a4250ae18b8d22a853060c7d94073891e3a8c01180730705509e0c28fb2a84b01f424784d7066e3b0c208804d0706049475180af212d439e32f90e6a847508c13082551b9d508e659824919555086084811ea83f322412a8d04a83b5074a0f8c9704a2355aa0fc267049e32aaa0ecd6d196e09546e9541b9736) (ReplayFast.packedGroup 6 0x522c5f889be8803122c26a84ef080225444f29215129127965f8939b12aa1d1493a8313053e250a200ce79266e251c3a28401273625224eac48b09aa13bc02e80d913aa101c4f280bf27361d1418882df01a6318430692d5060d279602e8949288646544d9912713b1275602e894f288646544dc8fe713e126f62e680bb2891239e24989bd13b6017426a944313aa239c8ca8fe711d9276e0c188d093ab060c4dec49312a7122c80a48ef87120e1419d8ea290870d2c1f285cf23c242b2420c2d521a91c6625e83b88927124c4fa89ed0e3238ea249c9e5198e27544a9815b13ea27b42648ec3024a04a408a84d7066e26f447788431082124c27592350f0a026c7418cd707f239044ed4493937a23bc4fa89ed108621041f083f507d601cc4f989db02ca124a66bd09700e533560958ec2998f26f447789f513da1c649e944478256111a38cc7190f0926f64de822f00b927e69e48f1093eb45bc269848b09de27e44fa83e108260fec4f985632702276a4dec9bd12a5320e23d80bd2101318e9aa8790937b26f4631921913d926f64fc89ed0992331c3c8874d19063f1c4de4cc793f227b44208e3b09d2279423c942513a9320e4fc89ed12a6132438c87851c7613a44f2847902563b0c4ea47198e32254a63dc12b2901318e9ac89f493f33c844fc818311dd309e09390fc97e30fb45b849f992a6056c2448e4d13aa2f044ed834b07ce02fc79d89f316e227e4331869f10692f06244921496eb0204a434b718da24e625b7c4d307f613d25b4c65f0da92d9e7d886d296c702fc9784b5f89a6509a5abd1f7234124ae32e91e302f91e5e14f830a82af055c16e4569899615a23bec61928310f2e05f83cb02f915be332856f0d051d960e0828c8ddf1a5474c46e7830243fa372c5d70b4916be24186828ad311d421b452b88220efa20fc183083d149626b86e4828f432431d84d917e2426209cc147027211ba27cc15b12550a0e23e91e284e7136434985ae831f18bc79a41218a6218042e541098b26181484840478dde334c0238d290506063c09086ef009607742a081af04e607a40da810909f20ea45e18bc1052a2ef227ccd0b19fa0a5466e410983ba06d40e08541009606bc139810919fe343414a8cde821307740da8541037e012c0d78273048a526439b81e90bf214943be8b5718f6338c66b836d09f21e5c37381088a4b14945b4852b16cd14961b680531bc61e5c3ce86e70de6149414a8c8102123442292c27b18fd0a0e0c780470242079c2d381dd294634546838541037e438c0e081b516d6346466d80530752345c1b68de30f3a1bcc14a8cfb04ea320c13dc02900d1063e023812103d21bbc2d381dd031e06f4a58418f99a61d9413d90e30a82396a023c6ef008e06f466940478dde011c669414b8432331a023c18f008e052c0ee81c11a1a4c8439b82830a0206d466f8e35052a33fa0c7c04716c606fc0e08b70808f052c197812103d21bbc0ee852506d60d9c023818f037a07245b04047808e2eec2b48041226a309410c877c808f0a0c8d18047037e2d345b7856901720eb400c812f0c5712147a2418f8a4a0dac377818f18f206fc5af452b852a1df20c7c6ef031e334a218d12b245d063e292836b065e169c295818f0c5610c4315855d037e2da4336826516ea19f45134b7589ae1122295c52506d6052c142852b0c5706fc5ba452b8a4a0dac29581bf16d114ae0a582730a4a0dac29581bf16cd15a607b80ff16dd149609081e90dde07742928025005a1df42b48bbb16c203dc89a8219184915a63be81e9037e086431545258dde04840f485250ad2151c3be80510a4e52ca2b4ccd30a8e07740da8bbd0ad2309a292c5250296149c09081e903ba2d8c5ab8ffa96c71bbc6694b57837a06d466c8bbd0cda010ca4c8ce28efb1df45b181b516c11df60dc81bf198d149609081e90dde0864292862b037e334a315c1dd16c22d345ab856980860222292c0532972318a0a5c12103ce3482090c1210ad233a2090c6ef1992169c0da8cd5024218ac0c741218dde33240908ceb038233c40da8cd50a8e149467681bf16ca1df414e85a719ea3dfc12f814b0d4e19b43618a3a8243149467685270efa0d7c3778cc90b4e04840c781c1037e06d467a8cf116ca33543368c7d8a8e34ba090c121050600d463e45258dde332429281bf16c914962b48ce90dde332402581dd0a8206bc2928cf504ee339c0da94a48ad31bbc0de8cc88a4b1bbc6648525036a3352292c5250dde33243be835f00a615a463e802900d21bd43a181c119e219b475245698dde33240ee804b0a8215a40d7477d8dde33240da81bd19aa33a43be8e9f19d915a613a85689d3f012c0ee8541035e18ac1a38c8589ae1f323bec6ef1992070467881b519aa151c6428b650a3a06f467485a71d3e33ac75d814b19ea18ae13b8569852a339a0a5c24506d6147433686a7029615a463e879904ea1df43158ce69d77169c3778cc9190a06f40e08cf10a3a06d466a85471d3e33ac5b2836b19d2063c67a825f0cda19f45084e9f96ca0dac0168ce90242063c67a866d1a5f15a4680c7990ea23382090c283050a31f467a8e9f050a33d4218827304f6339c0908ce899c300b4631452b806a10c4090852a990b1bbc0df8cc88323004405c410982120642044c0891d751bbe0f18cf6831f))))) (q (q (q (ReplayFast.packedGroup 6 0x1f743b183cf29120f9420987f889f30ad4373441f89a641242094419a5323a6444743cb8ff60f2c0a888171132233c444866327fa21342e68419083e203c43384f90fdd233e5af83ca91330f2c26988989183031c635489d818e30d244cc7fb0796122427784151132054440b87ef017e005c00e80cf07961fec8b386cd02a21444285887d0bca173c63a4899a84e0f2a214c4dd065a10a426a90c6909b1fec288850b0cc617a49fe483b8996227240bc151018e0c243fd83cb0a22142c40b883b0cc64ff48b385e89077005c285801d01ae054428885ef060e2304417481782a2031c00e801701ae0c241e587fb0a22142c72187230fc2205c789883b0bde0c1c62f85d3113120ee3fd85110a16213240bc7fb0a22142c40b883b109b198c9fe91210bd120ee00e801701ae0544288850b0bde0c1c46088ce902f005c285801d01ae0f2c3fd81510652003c2888021219213547f3812f102e17bc18388c1183e213408e8862902f0f2c3fd916718950f2e1e587fb02a220ec45f8ef110ee24543528817103e3d0493a8854922b3bc443b88bb103e056c1758f4890770f2c41d901d103d20ee1e587fb102e22ec40f815b28a22154721871b0e1e249c176947310752276172889c8da30fb4368488da8164efa445d3cb107d1ff606385d50c970e5c0be43cb8ff60f2c3258151018e0ca444587fd2192245444693d70ffd2236325832911161ff4864891508e61a640a886630f020fa4446488b802e192c00e80cf09c6054406393a90ffe313c61b43cb82a21fec32584e30796313c4618cdb105e3aec732888b2086224a66dc1510baa1252627cef103110f2e00b864b003a033c0a883eb09c6030461783cb08da336c89084208797054406080170c960074067850b0a224a842f78c350ba6175446383cb1126222e2079178908b031c0bd464b8c96138c0a888c3108a313c417865f11161a248c084791de5222e27188c324aa1fca422c64b19c6222c467884d09b63f9ca398863108a0bb48ab488b82b649a47998479252e222a671c4e31186192c0a893a919c63c46063907e9e0f135c93c4f059c860fa49dd464b8d3e05441948511003a142c00b91030bd2035c302864b01f6031c61b4ef3a52e204a447c329065a105426983ba8ff71fec90c88b702a24a5c44783e308f23cac4134d4f8bd2353a460c5d518bd1fee0a888c1116e209c26492650ff53aee0ad83eb017e0e5c0bb48c18ff6054405f8017003a033c288850b104e056c86a871f0ec6104c46085e907da174c6359489081a223a752c62311453a7e0638c749d3302d42e54e658ba6231a72dd28b1869353e2e98c349a630fac1f487f8986334c461885cf1a9702fc3ff4cfb99f64052697cd83182e07846e14d0d817e31da685cef327612c9e0f18b2699ff135c94a4cfd881e170ca304cfb88b247d481b4cf5a4e2468c94d4cf18ba646aa673c6af1e02406a209c329001e0cb400e84d31e763934209847f223a0ee42e180b899c70f8c1f48893112a231a66fc5110a1608d42f44c4f87c60fa440988951045312e8fa91049883317c18c8c4b189e0a546204bd188f20f8c795419b83362f4266ecd5f19ba353c4d84cdd9abe097c4d84cdb810216146a548c39136207c26784cd102d222e194888b2192224244dc4c71135229690c87e4913f4a2493e489d8c523c1244cd167118d22360a883e107c60fac44c888d24fe1fe244dc4c9098a1fca44cc15107c60f8494091791121225e19488a52192230a20cc41922f1225620e917890df464c699484d865222b486488ce902f0ca445d90c911451fce194800f0042007400b806d219220aa18fc41322f9054666d8897102e0c7c4378cdf113a135466e889902a2226ca218fe71099054666d8897112a205c0a8889f0cb6056c0c187f3108321047754cdf902e0c7ca07886e912b205c0a8889f19b6225c2458e430e461f8478990151139054666d8897102e0c7c437832902b6054444a9271025621341718dd082a30c7c4378cdb112e205c7a0884d02a2226c93a940f1139337666d90a5112d054618f886f102e3d044268e430e3a1dec23b865d05464ca444e8fa102a1336e66d889b063e21bc40b832902b6510c4268f33112a111e321844699b73fc440b4bf9890a110a18fc31f113a24b444f8bf9113648448f78896863f0c7c3c28e831c86205a18fc81717f2226c18f8f8f112d32c623d8f06863f205c0ad831f25a23ddc44f431f97f21a9466c85150a06193444d88950c46122c0078021109a04bc178811d054232c465a84d3063d33662689294888f12142234bf997f2336400785150042140c66d8897025e0adc908920d0caa3b7266dccdb1de2227a66dccd922c22252228c45129612fe65fc94511139336619490c9113a2fe6778889f0d123c3c3ef91d5102d2f9e23a86290f5d28861f18a2097ab2f545f381e317f1335e257928c998f1a647de4caf8ba629624fac4d91e8927ce2cb8f46914f098c45349ed9cca123c81249e5891219ea4ecc53f27bd275623a85631f35051e0a389b386524322473d347089a41d20a3c483028d20ce6a98cae9063136c7e744018926484424984d500ba239c24589d509de0f84200815b1c86510c8ca8f851ee21c7c14e82df0f5a20c434c86c70b4e17ec90a85d313b120c624584d51fce485441988311366) (ReplayFast.packedGroup 6 0x13643225137855e51ba81ec48d0cc640f27acc4cf1eb1406624882b3203144ae2f99246a23f06fc1d38e9303820e2287fc46f01e22c1a30ec62d0c3943be26d83bea1b303b48e64e6d8cf61a0c15893d48b0f14d4736846f0b0e120c1a34cf3808e2f2c67981e119a1430e26b8fce8db7120c23740918a9a164c2f386db0db248e486c90c301221c2a86cc5351cda11bc2c38483257e0d1a863c4d7207d430e02c80cca15f136c1dd4737891a0e0a109c53b04261cda856d0910b9614ec129433386d60cca84cd1e31c8141fe6b0824b1aad410e2399026a02b410c1294f819f02405281bc483206d41d619580cf19f6357c2ef83dea06f40dc31f867aa09351fc38647c188f618943e09072a08705045eb50378a6a14cc7a24e6188f23982812c329254204d493c501f88f611cc559501b89923dd244fc89f0621405e33184890f0614cc34150158ca2383a809c4851d6d3fee1af83329f7b133c34384ad0e1e3c040b790170d5d3e861fd838f218640fa7cec2e512851e7e12f825d0f3d03ce07981888f270ac43c944a9896a12a41e04f9b852a2caa7c5c2fb00b93dfe37d80a4834b14b40d24f4988c2114c0a94b1d852a2c722b3cff50acd3c46213842d08c2114c8094ef388ba114c1c383a907113a9629185470acd3a7e314862513c53a664dd8623136939f63028e5b8b2617a2591c04123f92c5635e8e5a96172c8c58a81e716152c8e0f681df16450fde22992e880cb00ac13080650345037e06f83f69ccb056c3448f089cb714dc9ea4e3d89fa13fc2f34d5f802e00740664cb585720b3434149b1812603323c7c78f1c7a44dc64882631969094e12989b11abd3376186818884a7094c66e4e3d8f1e44dc12d825f1929184e078831b0312122c90a861280d349340344e2989164852166c663060d0b2e16682ca8ed3009c070806687ef2f741b487530ed20fda6ebc3670dc9353e05e90d89a9727348824b9f86d62e7a44cc02d28291b9601b88988d3b1a743724333806e0cca4e1ccdf13852f762938bdc989f136c62743358a5e0cd23aac2010ea9279633189e48243164c0904b5180c62d42618c32d1861282e3528a0a9a634a3c0674d0da526033a3e2c4d70f8933ee93d80ce99c7407c0674cdfa506033a66dc5e11c7932fe26b8f8a98df1a7c9c54c4f85f246d2625c1651cf930d626d931698634e7c0674c1f88f24d2a48ac07f23b10cd601b83348d9f1b3c467cf9d291116be27e85090cca15d42d786549153056c8f448a59f720c4c24c889f8e963d0c8c747c785ce1f1a44ec039226903e601c808d01f202e244cc52f237a062a449c52917b1224669c8d370be634ca447c25504b2361a425c4d7223d1ffe27f94a68ff7482464b47f59bae32fc1258dea8fe314a491445f5982638a40f78d7a883f34e469685f51a6d0f2e9b084d32056497218fc4c920fd03161738310800b0214062800482a3060c999411b88d236c206bc12f004604cc3da409f899a027c08d816c819f05441e5831f102e0f2c06b831f083e033c43b93291175033e0a883cb01ae0c7c20f866b0a2a0074281801719b21934a4980cf232a221443987ef0c46343220fc7f5083e0c7c0ad80d70796054411787f123de352ca0b47f587960c7c7f892d319be107c1828151003a005c06787f5017e31823f8c8bb1eee22fa381cea511751b9e0d390ee883f145406b8503079619ac20f8cd90c99107e726832925360c7c0ad80d7001e00840c2841f11523ddc45692d11dde04bc15a912a883f0c7c0a883cb01ae108c23b841f069619742f2c77908531c74721441f88ee056c448902710964b447bb8892883314442818418863f035c18f882b083e207c1e5866b02a2003c28a8021003a140c00b8cff0c9a01b43118429252e204c1f180c7046a19ac38192fd1c4603d463744298796035c4158017003a0084007806d0c46145433585030c9a05440678d0d0fc9107e06b831f10560f2c0a884d3083e208c0c288a5243240ac27980bf0dcd0c7e40783cb01ae0c7c40f81510cba0a8c214871d23e110a6415866b0ef645ec66c881a863f035c1e5880f050746a441540d7863e035c141947300b90a0e8b28282863f0a0c0ee889e81af0a0c18f80d6861b122c86040d7803a005c14180d702a24a1c184945285070f2c0a882830852179449687f1116621f418692ed0ff11fc62f2892d08520a0c1e585110196005c00e80cf02a2142c3f880bf1a9d1fc60a887f50ff61f922f2c2830a22142c2f28151003a005c06b928b113910a614185110a1610a42f287f10ffe0f2c0a8801d002e484444485cf0196033c3f780bf18691ffe908887c8fe3144428585e50796054400e80170fe23eac06787f9017e396a3f8c3090a22142c2f283cb02a2007400b80cb019e393418480cb0cd64bf4618856311262fc43f8442999f60a0e1e582830ffe223c151842902b23ee2447d195103d1ff6a39840085071ffc3fe83cb02a221dc21481590cba0a0c90c87ee85073904726828310cd1ffe1e587ff1fe2208a3ffc7fd079611ec0a883e926b23cac40747fd83021ffc49687fd02a1213605080e28fff1444285892d0bca21343ff9211117d213690888b28fff05442e7801d002e3a7c07880ce8ffb1ff43ff928b09291ff669887fc902f031ca0b47fb87d2132478846e7905e204c2e7834b215e)) (q (ReplayFast.packedGroup 6 0x3cf414e8e830e461d143c287e10622463c9f3917305be130c4cc948b13350c2e4f3896d09f22654513899b0cc628a44cc830b12ba0acc03d8a2b08f225ec2088585288251ec1c590fd05120742515cf5f26a2089c4a5430b853e0b941858312945313e44ca89e712da289c4cd927512ba51cc14f894b06260b84185c7451ebe0c2c7418479130e05f47ed897a944f45cc3ef87211e8647c460f898720fa25ea4f3c4f9132a279c4cb847b045e236c50bcf3d1e5e4de24f3c4f9132a3bc44cd91730fbe1c8479e822f11b513e627c896d13ce266c9ac93ed132d279e50b865f1c92279c344895d1fa2266250bc8db21661e144f3895d1fa226649a38689275211e4850898712f602ec1c7835124b9279e32f829f1eb6315c968899889f345944cc84c713ce266c182869f25a61b7c2ef845908da261c9e884f911b5279e8b289991e261f7c3908f3d046a236a4f0c0c721e126d689d90d48e7b16c46b546f7871e0ff437b439785fe47da166c40f010251ea08dc11b059a1cf41cb8e431d061e147c788aba81e2aca1cbc73d072e0bf4455917f02b63dbc7218e830f0a3e3c55880c511b6089c4f148ab899229ec8f7865f23da444c23c85cd0baa22aa1cbc73d28860e5a39ecff114bd0e5e9ac8a26859b0b341cb92750e7a4fb4a0784c9155e390c741878509d6463c27283e911b629f483e8a948e7b132443888730f66390c52e8e830f0a1cf42754397859a056c4da82df05fa3dc41cb49b5859a285c4da89e113ce3cb4a078ab693cf18f48fb49e1a7de0b9c4f0917713cd285e0ad8f17072e3dbc18882e705d6124c55b934b045a236a4dac15b14ba298c2e893c90f0a3e34456c44d20c205e2427c2e305d628a21cbca6324ce2982166c2cd072e213c4ff940f1451213ea21815b0992297453081791d061e149f3873d89ca0fd41f48a4311b641f45274397859a056c1cb8a291eee4fb45154397859a1cf4a42815b2886298c7bb8a60859b056c16682df109e0e5c8238f71142d0e5e17f815b1ede0e5c4ff80c513690e5ea21830702b60e5c0bc484f8e7a138c8a38d228e7b4fb418343978d32136c82382bf1be244142e68663092221c452e82b90cfe18e466d8397149d0b360ad8f17059a411c42788ad11b64b7450b94430e7a26d250bca5d22ee298a456c4c9115a510c98b8a2a915b29749568a62909f132442794431456289450b9132909f29745318a4f07d244ca166c4db0922138c18394730572213c45682cd05da21460c48d20909f213c428948a859b51cc16688ada8860172166c2ed09b61a6436385b51e2e12440ad84c9060e0b3488281790e361c3c0b8809b0572247465a8ee90bd20e3c1ff911d001a003ca45411b823622b408d8a92990717fc353866e952729ec7c888db1526320c5584a93a5a617342ef849519062a4a7c8c18124692ac655683f523f129ee7f88ab4915b13240ad88ad23da3ddc80f48ada2ca132432f91ed23de444c23c8aad0b9a173c455ca7b1f062a4a08dcef126064d5455b811b15624e2c0898ff9115622b460f93e714fe0f841fa83e911b62a5c7c8838f230a47147e4538b9de2046c5588a2b05e2390c7418d9b0f0a04549f383f511b60604885411b9de20adc7218e830f0a3e349f3847907c229fc040811aa6ab08c49818f2d82b61324796868922ee2aba9a5c4c902b63cb49768689152a197c8f6911308f217347c18a7ca6073bc415b84db0d32459417c8c4f1ec249ec5f2862d0b6a4c0c45688ab1c8a3da42ba922ea6070be47f384c9045e236c981931705da4ca66909321863637ca98bd2ad14494c0e95689e0a5fb1c3c3c38f8ca01f02bc80752f1a3d212949d252e9a5961f22968c2df1e2d4ab61fa9132a54302841768170a533174488952938f6e41ca947cb0526f14a362e89430a2b715fc820c07d20813f4e4e893e69d3f0a8c3ea47b182b60b8c7e946b18d121ec2355c6890cbe3c3c3ec87db1e021cec35586b1276646fa74cc34b0f63031c3d84d9f8ba2174c55149cf89a63f3a19ac9cf0669357674f8e989a87301470581e91b592f566a18d9f17aa07846ae4df1819e137c8ad4dcf9be2373c6ab82631bb945f669d826d191137c68be8d6104ae37c28dcc0530a8e46e22adc45708b2156a945c6530ade146a944c69905b549f6196927ca50f12bc16d528386560cb41eb80cea50347c44c6527d86564974067527b85f24a12932c42728f1497620583d8a4ab003400f812e96af004c003812e93eb121426c905716ae27d27a2c4d908913ad65ab8f44994f164c3008eb49067329c419507fa84641fc64b400b8032002c05c518ba31605c2901c009240549369ff8cb39966098c1328c96996732cc1368d60a48f14fc87150a989fa42a291cc3211a6d48d61828d22a41b27449a75209825605328fcc0bd063d46ce25f84af236547de34c91f589b647e28f1c7d10e2a05aa8f0c4bd02c61a141e04077830201dc0a651d982664ab236cc4bb0db20f7a8e6c4d709063d128dac5c909b64dca1cbc3e9018e0e5a370c69f0dc1410624790408daf0f5c1ec85cd01764c0c36b411b9e4615fc08d51a9857246860c4814ca3271a7c16e518186221d143a58f1d1e86239a6cec3f30bf92fd65fa8d5703c236728bec249049a361a8bcc1db0b460594260516f821a0bf40974d4397aa07a40f78d428c8b) (ReplayFast.packedGroup 6 0x472c5614efb853e3c3276fcc631c7537c60ad8df11e663ddc5184df19e6628ca5b3c5d10d122d9a53cc2fb092509f62e88b66824f3d04093827d02b629e447f84cd1be205e438d870f0f8e51cc4dd4df194f2049c13e8df111fd29e690c8a789db30bfc8d74ec79e8228ba724ce3b0f221d347e34df1a66228ea550c6291eb129e6093827d02b63d047998a2e916b177c7ea4301860246ea093c8b5024e1fe69f794730d39049e3fc88b504fa4fbc16f82eb1c861c6c38f870f0ad61d8c38087ad034e089c49e812702db08a45624127855e056c245842f09a629e41e68aa1071e049c08a930905264e849514127899a05b404d812694f30fec2068aa113c22a32093c2af1196232421783cd15420e3c81f83bb26120cbc0938439223a187c9578a789503171c91b47f9916a4fbc34ec2e705d610022ddcec706021a4c3fb91b70b8216ec25587f91e6a1a749fe48b5899a37c408993ef05d60b7c724827d061210bc45a88b7157e056c15781a7044e0624498938d04522ae48fb82230c8e50fc540834707e646d404d8e849d8f18d49574e4984fa4fbc17391cb13d537c6239900499cf049c89b4835818e0d2c1f2883493c30f944f048b989a60fec81f46d98db21b723fcccd724b109f69f6827c86bb004c098835c8fef0cb483a427d917237c413e87f702b6198c34f84911e82247450784f3242a286a3fbc27d0cc6124493a92150d3e056c99d82eb153e13cc7268a8884fb09f490c8ce684fb09f415987830c62198c24887f7202e1fe40ad93fd0b9a273448f891d123210248d54df19172198c2488df1053a3e12559c509156537c6341855d27fa1734721871f0f5a12446b5c5fd08130f84756427d8cc6124415986830f06060ca389429081212b425786dd1dd201ec0a6827d04f239ac16d4ce79e8223f265ac69b2205320e171815b189f3b1c86a4a99939a034a111c69f09c21184235813300463a6c0eb83930162130416d8217013209042dc85c70756034c28d85e307ad039606083ed044603942fe81b100c64c4245cd1cb11722a647a08a2c953349d4a078aba9173472c45c4005800a450a45cc8b916e24fbc17382e328e626da45cc66327fa124415986830aba19fc318864120324fbc17588b91176273454c9383123a2a0a5b8ca9127dd2ad67e086ac84fb0a1c13e87829567143c2f44ab18b921102556c36d23712a9e2448f6c95230b8c1758a30915718f415887828d3b3e940ec869c8b0f08ac2c388ab155a2974a49931511b522ae2c38aad1fe22a922c3c22b0b0e22ac5484a978ba6278e06094889157297c0ad88ab156a4a3417389e3044e236c8ba90d4915722ac46d933b05ce0bac4f19473156522ae24581831dbe22aa548ca7f0b0f4654115858714c6196c548921911b62a560ad88408b0f161c1158a9124d6060c4ded473046d161e548822b14c2056ca4988db0b0e0b54531458784562a44a4988db02b6122c26e8a61099e21cc438865d1c861c6c38e871f0e1e1dec39d87630e021eb426988a900ba26f414e82a113fe0bec0d38a9514860204206902b23860f3409a8127149e0d4453c8f032626142421586670b0d2a56267847d0ac60fcc641866f257a05ba4dec4d30cba524c46d848b10e621c44de8297148608e420683cd149e29e478193631ea926f632e856307e63e1c3db87bf1d061eb472081770bfa26f45274a93a2aa390a548c22b14f929fe08d8aa6879b174c1f680c10bf60f3407185a7206129f608d8a5a8f5317ec3d387a90ebe3c0477d83cc94f33e0c1a8905d139927b678e8e6293bf518c74d48cf85f64e4a2d2c3950b4922860c093328fb704cc0aa4077824e01da367c4791e5513ce05f834b07ce20d217bc5d50182233a115c22b242208ac45090e120563c8426984f32432122c46d84f107c20fec17b89951332265c4cd897b130e277c344865b017e1b3a17bc8db0fb627b417b8ab293db056c4f6901d155e2dc454a49ed88fa197484c8a9693bf17342e792b1130d228e26782f10c4a339a450c18504551f6e53f901d14f90bde80e8ab4845708c411542d5a1aa0b5483b422b8236264c45188a1154a2a4c5588a230456136c496869905f22aac2e882f7154e124415b8c4f13be49ec7b08be505da16d47718f691c1a1f2e2a6868285ef24b4555815b0cb63bac3ed87df0ef61c84150817f1f0e02ec0638a791cae2a42115c11b13262a9455482f7154e3bc411542f78236264c5498ab114462aa41788aa50cd64694328865d05421f2c4ef82f71c1d1f2e17884cf0b560cfc3e587d10f9e4b8c38a877b115219c446d855d082201f415a89ec95632a9455884db125a3f9c5558aa70cb64a62558caa9154a48d4115caab0d12399478988db0fb208ac7808ab09527046c552899302b6060446d8cb514462a4c4968aab1e124b5c24b870d2542313c4ef4a939446060446d8aa515520bc41908e6515563bc45498aa6996b060446d811b154a264c0ad8cb509b624b47f38aab154e196c4204cb582362aa417a899326420bcc11289de95634e944ef4a938ca2469470740e782d63fa40734a7b899e4e947e091e89457158c1a592c6945311ec9474a2787ea4ef24f3c61f1db1206e264918e89f30284805430b810246a208dc11b13ce0c2c4cb935912d90c2e4f3896d09f22654248830b11b60fd440c881b114a))) (q (q (ReplayFast.packedGroup 6 0x1fe48a28fc710ad1fe67e38a368a3f18fc72187230fc21344a368f130a3e510c51c451f8c7e147c08a927106520bac0ad84d128da109c24484dd0d3e416c6e8885710960e6c8988fdc8d873a6c3d8463fa81e1fe431f90870c7643241d386c3109f0b7c9f7463f89a251b431f47f9a81e390c38f876302b61344a36866306161a7c73990250ff21b7481b94290c5e213c171885d139a287c72689e11425213e6e885cd0c5e198c42e8901139a353c50f9489123a284a1e4c3f30696424c1e480db0be60dc23fcd4570f0518fe72187230fc2510c8b98a3e8a3f0bac64142cd80fe3a1a0c7c1270ff2049c062818f27de0bac5578e4322ea2ada0c7c4890cc64fbc175884f155e390c15993fd0e3e48bc2e687ad0aba35aa093c127031e231c16642e7a19218ec19484831fb213647bc85bf0d323f2a166c127031e031408d91271429063e09380c5031e0b3431f869911ea3dcc26481150c76147c76582e7115a0e5c4dc48ada4d2056c45648f5861613247b981150c76136428f8ecb05be0b9c36485c9137d18fe185863f1ee6045431d885f05c60b9c1cb89b690bf056c76584971ecd0c2e31d8aa8859b28840c7cf8902363e2493a8aa522ee2aaa093c127018a288c18588f5099224a417182eb109e217c42e89011c863a0c3c28f751426063c1668f8527a217347c18a1e831f198ca23818f207924a647a93ed2676510c4819267120123d65488a9d27da4074494430b824e288c55184c906160b8c1758a37144e2402185d33b09920c2472194431d963a0c47e81150f0a0c2c60f88f4831f15e40c741278466049a494c9291465320e2678eca8c7f510c5194579890618fc2bc867a8f8f01f42bf90fd0f8d31762bf87c6926f177ca234127824e288c55184c909063174a218e43146e401474182eb08f21e1476b8ecb141e13ac14e893698bb4fbc17182eb190641f462e4937822a01f42c283e1126d320e2648f05143d31767308a1296e304a44254aa98572120c8014aa394462dc254ed4431461288e63d81269443046c50ad4431445049e0628126926f43f41c44127a81e049a492c5df2205231e31d91188f63109c3e284d70c8f16748464639884e128c1c68fbd0981165e02583848ae708646d644f987b2033a180c4110ae50b3617182eb147d05b62cb85ca824f046c55440c586021ec4093815b02da0c0416680c5099a503c51d84f909aa50dc17f8a3517e2287496b88ad0b9247dc1fd838f0ed6423c1dc416d82da13341668301024e191c27c9437018a10bc7c285cd0ba2175431c8a9c82db13341668301024e191c27c80c51f0a17440b64647a03a049a31cc2fd23ee17247c1864715450c0609382cd018a4fbc175869d060224f4a1b9177126d0c0616682270d39049e0628127059a0c04175869d28e62b2a180c0c5024e18e41668183099a3b2c76b8115053a4422166c2cd018a3b1c8e583008f5f3dbc1464301818a1ebc1758abf0d320b9c18089ea8f5f1ebc166c8b305991ebe062812706121ebc55f82fd060e37ca3d7d01d059918e699d893e8b83123c98f42cd818a049c8e58ac0818b03148b382cd024e03143d791cb1e82215442988c702b6124421783090cbe390c38d871d0e1e1cec49282df05ce26dc2e094351db218e43168307198e476c11c81d9052e0a749454925899a0c240b7811509220ae4890912d08da4392463cf411be11f1e03e841d1b611ebe06293ef224e08a42db42cd818a049c15c9167118e4b4446391271906056c239912121ba11a4166861f0f5e21844318a15273a3cac3e383e12161231e8b3815b281e3ccc56142cd88d20b32462c1ef178922c623991508f8f288451944038afe100a2dbc2e705d6124a062c1270f8e03142db9477210e0f844e58f4d1df61a9447e815b1d0a02843fe45b78f8e031409389cb0b6e3cbca3b8f03210d03163e388b1024e031446288b388e613348f648b1824e1f1c06288b1145a3bec46248b18566124445888b318b923164628a391c922af2462c491056623144638c5c818b049c06291772396320a062ce451c761e1478e87c7024e45cc71d87910e9a18f406289251e1139163e3812722ee39127c2c65f2225391645e88bf0566124462ecc5d0c7a136c88b85c51c8a16d47b485750d013d367a08a389e5f1a94a3984cd1e5d13e60ad84f88b6f1a644e584d509224fbc16f82e30d3a1b14363886310c218e431685b71ed23e1414e93e28dfb0fb437e4f09a39627ba37ec84d0b9e502c37e4f039e063bec32f91130b9e0fec47b4f039e82240a641cf41146501be099806f02a9317634c86610482187254fc65f0b9e444a544c4db1e992a0654083bd077e0ce485e47c79e063c24093940f0f8e24e4564815b21aa1c8c3f084230cbe42748898a9f0b9a42dc54484750bca0d247aa47c7824e3c24781940f22ee1f1a551c4d31f412a3e23a85e489f31a7427c84008f8f3e443e38c83147d1f1e7c8815b0566133421783091c861c6c38f870f0e021cd43d687c70926069c18380bd09a62a8c85b83fb071e2a3c1f98e8518ba026c95f911c95472a8c6cf80e49f2345dc4a04f6f9fe60a2a7aac3fb20d53cbe34e8401062213e43a284a51e313cb683785fe954304745504f0da7b638ea2f2c65f0bc93c2690c8f029df704741718efa9e07049c9f782eb1e06472c8bb8aba9e07) (ReplayFast.packedGroup 6 0x34845e78d3b0d6e4802343c0c522ca29aa2ecc359018a29ac0c0893515820cfc0ee815b14663f0c115848509b2028417c8b43180a1a64900433f958228cc0628a6b06b22b0c2ec8935067e08ac7ef876f0f9e4f0c11a8abc867f28cc5608ac30c4a22f41ac8233157a0cfc3e7877b0d0e35aa2ecc625099e22fc45e80c514d6056c9508a8d1f861c4438b8abd04561dec3e986ad0b4e1764542868788fa41ca2ecc9290bb1189e34381851e42484424592a70c4e28fc51e921925f6240c5468f3b1471189e90892a70ca208ac0c2811d0c4e29ec4508aaf24322502557d219127e24ec7ef90292785228611588a1155d29ee0ee80d90142321c5e688ad801647fa343c15b018a221c5ee88ad0d0e26cc843947714c60f8448984cd02e21c4c38092ce8d0f22b45ee80c51412056c0ee8a770606133c3438a63023a05cc38b87d32786459c5384687818a29dc26886871ce522b606280a111591a1e24584dd02b607740628183122602843e187130e2e1ccc3e9916714e216ac19f8a7b03e6187c13186871d662a940a08bf697bb031453a94930ffb122c0ee8f3b046d0d6667a87fd06b22f744db89ef203a217c249811d27e608aa6f8c9290d8536c680e8aba9ad750945424cf58ffa0d645ee89ef13d626dc150944f09262f9e17c8abe97bb08943fe4abf856a37923fec359018a017455f8bdd0ffa031453580c517ce299452d8a0102b6249c965870c97bb1ff47b98115018a217c5354abf86b20314500815b14ce2f741ac80c514ce29ac50082a1018a056c7b390b321ce125c3868fe11ffa045455f847d1d8629123fec0c514d2407453543598ffa0d6266cca05292623ca663c0c503063f0c48749b3936645125f8c15b156e249a55fd0b325252ade859870c956b4074249435996be0d62557c93f0ce7197455a4359818a0d64503901d14110f2696b870c86b30f2433989cf09160d6455780c5203a29bc5f8921514ad0d66062901d110a220c5398f85157e17342ea835914ad19ce15c867287930f2455b89cfa2ce273a55bcab707912abe90c8aae956f0314183901d14e60a846f343c98ce6459c1e44673818a2adc33949cf818a40748bb8a6e8793031453b8a71079222b690c8912879303142678889110e12240ad81790e361c3c550816f14c604544948fbd22623a6c1e446d18da2390231cc8ad02a90f2626780c5091213740ad8e430e361c7438f84d30e1e3c04550875b0ec605bc0b88a63022a109c93c8e4d0c723acc4e7832f149a187c52c83c90d592ade1508a748ce7056c0628a7714ea2adc312865d02f2031438d871d1eb21dec08a86731d8611f452647fd8d4a1ff2641c5d10baa294a622c38f28c10c8e1918d20955f0314557890e97cf0bfc78b4bdd9f86296a5b8d2a700b92b2e0628b5f00b9189e314862715950d6621389290a4a3d5425f8358957f031432e8c45156e2afc5308ab5140d2afe2678ef4956f031432e8a0914c62ad615090ba955f031448888f3289e244a33ac65d054619d2555c61f0c461f342c3449b88fa126a554c61f19092a9626b920094ff002453f4a29854628a2551c0811ca9101e203830c953b0f94421c56310852a467d88eea81cb174c0724a8d8b562ad43e14a7f87264472515c3ed1455288e7858eea944311fc90a80ce9087173c2fe87a70ebe3c744214a1d85464c923c9d28323a119063208792942b147489540df805a037a03bc2ab00ed28460159066913b1a84924461d8cc21872074c0e91139278e13b92e6937300b45ee496d845625b2494c48516e123d62ed85d70bbe033c28d48c9a20a175c2ed9407019e3b8a463c0f51f69153e31d854e879710541e548ad88ce38fa454c2f117cd215e20293f88f87133c454469d9d860a1c7a745798e1e47a2111d30d0f861d34a2540c5a32a0312093d05719e9031611180c5024e15e431fc48b1e76161a171ced11dd5088e11188570af2036423f83091e7626f2111c57908fe088c9f78f3b05c50bae16784c0844715e423f8b71024e336442b80d927de0b7c175869d0c7e232409581131c863b0c38f8723151a1c043f083f3034e45cc8838acb00c6088c11e48578af213444568f892852215a456c127115a503c49e48ada43215e2096c12d109522363878f0102de40cc356485988fe3db21acc9cf06b23a6a427c5d513c51fe62df85d9881e01cca3045a58bb207642d245b787d617544464579909e15e42db87f910ae510c09392691f0a4bb423c85cd143a3e0c50845798b6e1fe42648127109e22b4242857923da3e14a2184791422175403e91911439215e093885880e70e4c7618337081e0494039484f8b6e215c2bc88c7109e45fa463c5b70c7e4fba2dbc8ad0b6e08a42bc45b79f1216dc9f748ad824e031453f48979d86274a171c0c5024e161c17182eb146a3e245624859a88623fa42bc127288628f22bcc579024e215c06281270b0e15e43fc94430992049c42c8e43144e3a0c47f8785183e50945084857a88628d231fc1270c7d1fe60939443145d18fe17182eb147515e606281270b0e3e242bc863f281e2b1231fc4c9018a049c2c38f8927de0bac2db8a27044e24f22bcc127018a161c7c4940f157d063e33185790c5e18fa093c12722ce063a31fcf35288d147e2ce81570a35063e093818f09a20314a36863f1c863a0c3a2851f112e)) (q (ReplayFast.packedGroup 6 0x1dfc2d18a848eff009c26b83a51d2638041af80e12371191e5cd8d6d0efe191c6c94a8d947e283e5468aae8c8f38340298e0b0ea6078c6d681ef180a07745578b4316822a34076808d0c8e283a546c0450111283e7008e0b1bf226e41b48759217e1bd413d8cb68c8f3abc288850f0a0e13fc0768197011a0eb432380b9000e486a3bfce0b0ea635b40f18dad03de301429481dd1c1a06ec70385f30efe316c51f83a91c0247ec3088a0e947f2e6c5468df88ea7382c5608e07179a1d4c50ac1bf17351d4e5e68e0d142a1e843a9879b16822d0c6708df9036a364c6f18e01147e517a5e6ce0d142a1e843948d6d14222e6c5e68dad037251725eec02f1d412f3650a87a10e5235b45088b9b179a364c484821f180a316c0fc80e8979b35b450881b917352d8e0fc9162958703dc01c8e6e9583383456081bb1b252b0610f8abf98b623164628df2956f375c6fc4aaf843e316a54ecdf305920a546e94a9b804e0214a098677014528fe1cd83a5147d2a36a0d8ce11fea28ca542cb41168628fa53dcdad147f0b2c6f94a3d81e23482519c5f32475287e50a8e0c94370d9c1984a1386ce148474749238a3a461a043c087010a248c6d64a0f878e262a4e7c1051a41271610c8c5a928306fc0e0885e926b034c4218c5a9247489c62d491f8cbe315a48cc3d31cd523163098d208db3177c36c48bda27e25da456cd931143087c706485fa836381a3ddc5d10f75214e2e885d31535210e05e80c7120d1f4e05e80c711b11eee4d485d313211ed60f08c048eeb23543b9c0bf12d51cce4b9862312d91c562e888e48a03140428785ca896b47241de83b9096a482a0b9c4cd25e61dd43b787170f9e05cc25293068d57133c7664687808e346a1accd1b118a332a19fc1dd046d07ce34492e9274905ae9c4816c824f07cc11781f3024e05ac1ac871502b61a1c15b873305f2215442988fb01420cfc35547338e2a07cc343835903ba4fcc115811d05f21a6465b84db1ec24edc3168e3528791a1e0ad812702d60d6434388fb01423d9c85984971f891a1e38a81f3024e05ac1ac82f90d0e24c41508abe8e2b049c0b583590e2a28c434389328e2b40740b546ab845613343554713890a176682b8eb483e7049c062816b03e6176438a87130466299406280cb14ce056c8b987df2216525c390813102fe04bc8ff80c700922a245284713818a032c3898a668e2b049c062835902d62804343890a8bb3049c0628a0102d617645f88a5a8bb317640f9816b0e273dcc08a885e8bb3049c0c480c502b607cc500816b14ce3f0c52d80c510ea24a42138a670cb6056c26d88770d32176437ec3ff071e4da47e745d994a2153e930884483e7049c062815b14d23ddc0b5412782d60d640939211030a3c840f981850916134c90c902b265a13c41f0854f0bb2284c50f88431475176634493a50f921f4478e87150f8623fc86288f68a9f0614245932d20563cec90c81f302b628d450788fd143611f45b141f383e6061424584d309e20f84996902b24321764343893d1246210c48d41f389163cec90c81f30d0e24e20f9c1850916134c27883e1265a40ac79d92190d121a1c48c8e99123d049e0b583590a9e049c0f946ab956e05c2093d0870912077406291671eda0fec09386ab140623cc4fe80bf0df91aae3438bf111b5049e77680c5024e26cc7b9863b0332211c0a08dce83e7153c355921902b640342c384cd018a07cc66c83c981420f240b841f38b0e13540ad87130916161c0ad80c520564cb427883e103e63f0ca4a8a548e27313c66346ab90b2153c80680c50d5633645018a05018a11fc726921513f627f41f988428d57153c80680c50d0e11fc90a890f121a241c7268a9d12091a1e0ad90b31ece1c3424b92a08a9f273c2a74627821e47fa2ecc4cf0b561aaa2a7d21903ba0c0c0628f8109163ab40ee8303024e24a42a78d6d014230141d780b91c160234a1c454f82b603147bb891083e7243c4838905108624320b5c359018a189c535816b03e6153c9f9822f14660314535822b023a077449a80a1191222b45e7454f818a29ac15b88bf117a28cc1ac81dd03020be449a80a1180a002c19f822b23fe271219fc7c50a9d07ce0628a6b02d60adc2488a3306b22b0c267833f03e608ac08e86290bb224d41188abd27861f443b984390ad20cbc542807d08223afa2ecc15b15421c6c86a41f3867e2b0c267816b018a29ac1ac81f3056e22fc45e82310bb22b0c55e85ab117a509454289290f8a22fc0ee868715360f9406385d30f511a1e26b842709be0ffc1c791c5218e3a6c0b645d9815e1ed40988133201d07ce213833f15860314535816b056e124445f88bd14660d640ee893501421f0c38987330f8a135c49485d9157a16ac54681f304c6344a2ecc56f179e2c2405c859d1c710cfe56184cf018a29ac0b582b7092228cc0ad8359030224d43e187110e2e1dbc3e9833f0456047431493c3115210e455e8a85065e3c8c2bf840f0f750cfe5618359018a29ac0c089350f861c5c3e980a1099e05ac15b849114661f1449481dd035e0c846b68b43180a37945528263275d05ae1ac8a3315820cfc2ec8687157a05ac49a80c5045e29aa0b5c0c514d6056c06c80a11f8608ac24284d91142187c222811502d63d3c542416b82d61c4424283f326a5228626c81dd1612) (q (ReplayFast.packedGroup 6 0x6e42738b9a821703cc0dd8e070066382c70685890be6042c2c68225045e1b8a085c0f30376381c7058e0d0be6162401986eb0c2a38342f9805f018a07e408585a301da03fc62d8e0107b60f1c52946eb80be031411982290216191c02e46e38216191e0f78c048c2b3d5c6024033806606d407940339ada191c70580f3037606e47038b9b0be638340198c0509cf139c30a464781e606d47058dad0b1e03cc6b681e30b19185688d8c5a8b1b06e40518b9a8b17185496444a7915a2daa11dcb57226106460038190833f07740ed40f3a65203ca0aec4db24f5042e28e85591cde38340228039147d03ce7058d9300be03140ae8c0501e606fc0e48d6d1bca07bc02e8a9d042d03ce0ae8c051b26042c7038e0b173608ec07985f30bf23834700819f1b5a08644638c5a833f381c70585f91c0217c40fa89cf046d03ce0de8de51736017c06280f31b5a07d402e80a1033e3804253823307fa24d2253c9cf112503ce02f80c503d2017410c8229044e316c44980e101e508ee0ae8c050216381c6c98e0b1ada07bc484872f0dd61d0c2738de318b638044638a1e82bb042c7038e0b02ba03dc01c8e6f0066517a0aecd9302ba081c02180890c8d05767038d931ada057411d8dad0a8a07e4706821f18b603b411b423b9736078c2c78a1a82bb14741148033151a3832085c4a70b0a16043358d93031a017c0628e0b038207340e588c51ada2e6c6f28c0503de2424017805300ba1c94395872d044e1d0437984e718b6162c062887b0ea2224c523809d27a61b8c3c882a702ba045c11d810a894f364c0c6805f018a382c59f81c1039a35b45cd8053118a30140f7890900ba1cb411482270de6129c2738c5b0b17162c079ce0101e634822c5c0e10ed20fbc48544e792121cb437d81ef00562502253c9090e4a07bc01580c510f61d445368893099211ec070809d09ce028c37187850b1a162c0ae84a6918b364c462864798b6191c4504a7b866e3a0250ac08d03fe45b2509c20721c527166d2922117fd2506042924492471a4c8dd48ad978a036c615489391be031448647f183ba02e238cc4af0e311e8602980dc8f3b1e64363479b8906123474946cb895a1b2a3ccc4ad21ad1dfe25791288ea32994062899c8df315040258229035d1b6e77b947a8c07180c6fb836d1721180e1b383691729151e2a38e028b5b2dec5cb81e31709159e2b28d51049632422b2c24904c2328a0bac1751bf9151e6b381e31b4d14a621386da82eb36940f18d6481d3167c86d40ab8c5e3b12053cc39188e095460e4003814e000c05540dd804e019a051c5291d1a1fc2041c0d90199017e2a3805f0382381c0df8b9b010630140438027036a364c02980dd074e3804070836d014619dc03340dd82ea151c02f8209037e18140e08e07010630140438df92836148474780d9265208da041c1bf17360ed40e08df91c0e06d44a0802d19c252ec6c9405f9ada151c02f8b9b0aca38040418dad01ba301401781e117ba1be43948bd90a46073470340dd8372364c4e2820f01d1020e2a3817516822d0c0fd922704063a542aa8c5b180a020c26d83b101ba04846fc8a131c0d15962a3817516822d0c1d383af075637e460285551b5a07845ee91a7031515562c9860503f645e434c869f1c7a172a02fc06300be364c2b3854702ea2d045a1819703f6489c1018e950b46316c602801d012a1dfc298854d1e52048202fc06302ea151c2aa8e7d071e159402f81b28acb151c0ba83af0c06301462d81bb0efd151e2a38a1502ea382c4568e070066301428e80270aca364c2d68e010bf2038455645ad915a381c2b28d9302ea382c0198c0516822d0c2d68c5b010a036c4918df907360e9410c8a7a8b5b231c0ba4565836a151e6b681751c1622b47038033180a00bc0f789090e5a1bec0548085157d00ce0198d6d040e010c0da8d930a8a36b410c808918b5067e0298de306da1e643ce87510de6338413d82951bf232dc6e9827520ad00ce2a28dad0b1e078c50d8b9b0372364c2a385451b5a078c2c7851d0432316c02a90d907a638042fc85ad0f421ca43cd8893033e15940198cb7054205146f24a1b8a3a2844396872f0eae1bac67085ad1bf217e41d48e00915b22b40e08d6c915b05d40dd8d930c8e30142a686071c1607bc01789090e5a1bec5ee80ab015236b40428e6b18b60f4c8638e01077a03846a08b9a8c8f15142b3cdad118a27122a2c59f16c505d6706864702ea364c10f8c5b244e517a0bac1b50c8e38346b681751582381c2a28d93115a316c9138dad03c230141d783b50ace38046fc87570bee0d9c3ce8ea4915b151445645678a460ebc1da8e011bf200dc50d45459c1a2b0470385451ada148c0ba8647150a36b40f08c05075e0ed47008df90bee00dc1b3856706612a165608647244e316c1018c0503721dfe7038b9b01b62a6c1b6941b074e38020bacd6d0c8e2b04703852302ea36b43bf8c05141f2f748d392248eff0ebc1da8ab71c0105d66b68ac10efe191c6b68e070a46080c74a8c05010600bc0ba80a88eff191c0ee820f03f630146d68bdd0df21ca4a2f81bb1c0e1d4e29192248c8f382c3a986470efe36b40f181bf1ad91dfe0df8e0b1ada07bc5618c048c8f1d4c0ee8e0d0c8e1dfc6d681b528b91dfe5cd8e0b036a364c0e08e070a3a17cc51f8a0f180a) (ReplayFast.packedGroup 6 0x390c38d8f010d5a17fc31184d714b50d0609583408bd3031c84045798142462a279c3e913190d96267836487ab133c9a785790f0d0f3e82487c2878f0c8469d43c38b56397c9a7438d808e34da1a0c4d706810d9640d87870e1e3c04978434f83921a0a1a6c41b28e1046694689a6805300a4a10411792b220ec4bd40e7991252bc69d409d854a1f52002c0e7013a0314002848b242a3cec2698b5f2852393434f81170d76224c483890f02b6198c41a411781ce1a7c04e80c5000a122c90a80cf09a613bc1f08b5f2852393426e811714aa290443594852206056c42182bf261e028402e947305f60ae452b89fd0f0622a42d7859b149d045e7268b5f09a6122c90a809d01ce1a7c06284ef07c250a426e81170cc6521442182bf02b6525427992cd00ba112ca3982fb219a292c4fd838d1dfe13042138a42822f39345af84d30916001404e80e70d3e031427783e105be29240ad9495273613cc02e870d0cb2199ca3982fb213229cc23a84cf0c7e05bc08a9408817f291c529815b017d039e04e80c5000a134c24584ef07c248545af94291c9a039c35d890712261fac487834b0d6224444d988db08462a3a073c09d02b6031400284d3091613bc1f0921516be393416f811714b22954520886b02322144a3982fd136601744fe8a4f0142108c08e847501ce1e8c1b285e48233122c90a8b5f1e760274062811714a6399452c4117813a0314269848b09de0f845af84e305be525402e82fb024d02fe42790cb10890276002848b242a134c27783e116be50a472680bf013a25cc46a896912d61dd4331869f0231027605f800509a6122c27783e1242a3cec5af94291c9a1a7c04e88d7112623644708663106a031c08b411989e6045e25190cc817f134c24584ef07c2485479d8b5f2852393405f896912d61dd43b4834b079e1d9c391817c817f122c79d84d316be50a416f809d11264a34472409d85be017a002c00509a6122c79d8b5f285226f2002c3c302b60314269848b09de0f8490a8f3b16be50a472682df113217a418181dd013a1aec48388f30fda1fa44888a1d1152001446d409d82b6031433580bf14ae27f4520886910da195c26792ab0c4a11f42b183c70cba161c33888a30e1e1bcc7ac87b7093a1a2c34681710b52045c08c8777013a0d341a786e8817f4e6c3e480bf2682056c0628a4b13f6133c31282a10d5e1ab425083d48bd322641e180c509a6122c90a8b5f285239342f486bb120e158c9c145e991320f0c06284d3091613bc1f0921516be39347c580c5292a295c2f48a4091330f0c06284d3091613bc1f092151e762d7ca148e4d1126291c9a18a52878722645af84d3091650a446a8e4d12d23cec4b8921507852266269848b242a3cec5af94291c9a0b7c44c8e4d05460c3c3a287490ef622849af88d691434e6c73c89789133224c4bf898b111b11f405f892a90f726ac0628a7290a3263c0628a568f7329bc06289a68f532ad44eb41f3818a07ca2f4c5630bd11da645e89708e870d2436b474193021a744cb47279a163c4a388d1bd03451bce267888c8de31344a3646bb920a031446b469b87f60e3c8a94657854227f22ffc66b155517a63e193351f5915ce27f91ce8a47320c657416b884e05aa1eac3ed28021edc1ea8670800b18940ad84cf0ac60f94338933d0f6e1ee438887cf1eb205c43578119022e00121eac5f30cad0f1e38d87b90ce2158c520815b1c810f0e515896a83e70bec0f9805c841f3b4c18940dd8b564d447b884991ec9029616f8b6681231eac2ff408789964c1a02fd2d71e9501464d685d5131900ce01980d926522142019d329173600cc02892271b5a017c0dd81b51c0e35b401583c7046e07741078a11180a1cb40438f7e80bf00cc02892271b26517c1e18e011736014c02893290066017c703836d147a08dc0ee820f180a021c01380a50cee037202fc0330b26489c6d6805f018a2d0429881c10a9a329c6b685e907aa0f1c3f7890d0fd6242c11b8fa50d360fbc0ee86df0dca02446fc43c780be031411380ed0f6a01721e1c03300a2489c6d6932900be031407a890b09920f0c10d8e0c878703d448683e10176169c2e683d3046e241c2e487a9122101469948b9b00be031462d85731b2606ec70380511c1a0f0c70085f706da0f1c5238e5314a50f0e2b98d930376381c0da8d6d173600ac37940518ae6364c0dd8e07036a35b42918b9b005606dc6f28c5b00a200cc1e18dad0d7638041b680670de21c9ca1788a704c209247078cb70efa374a1e1c1fb07851aee3a08b9a8ae7316c2b98e071142316c5cd8b43168200cc10c8dad0aaa22641d88df88ae7316c4508c5b0ae6072c5a18b410066164c2a682191b5a07ec2aa81210dc6329c35d85e88ae700cc5a18b41043e15cc70646f39736316c0288033074e37e4a0d86f28e8300ac01983af180a0784912872d0df625022b9c3ab0aaa15ca371c5310a9a415473e46038c061b8a397c0c512fd1cae62181e1187118b63168b4e8c2b185440e472594da03144d246f3a446338235dc4ab0d760f6422b90028ddf299c062899e8dd74b0c79c46e39bf62e4c1b58df48c5b2e140f08b7a8c2b031443a44f986560cb427c458d8b321a648bc45898c625012273c62d0ddd042e29b8d5481e752a45e2403381e606d46b68e0b0066042c2a28c0501e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24fa3e8c7af1a4118de31b92ae8f930ee410183ba8d57056c264935d0d561f243e88e831e864f040bb4301866e3d3c18084110c5e2a0241dc8ff23de240a12fc25f237d0f5e8e5822a84f306640c983d6847b121411e8ce7240909c613c827123b1207628585110bce4a0a3fcc32f272d01ce66a80728b6f19744ea44c3818216da039c48f0986103c26b83371e9e01cc1dd934919fa2a923f6c3eb14a51fa60cc819305190c8e18e83228fab481c68247c79a26341414a8ce48f63001c00980d68f5f414464447a3833214140c985170c9a0a323bbc4590cce3ada3bac42721851cfe241873e8ed311ec7c7861f22811d9e1f7856323351d9615882928e8f30545fd866d18351d066478de48e7f15bc05587b08a4717c42914073865a01ca399c0051c0d130e66f84c2851f117c14746f3850e3a9a2b2c25b0ac91b9e14381268db7147451945a58d461692180c48d06011ac6143922a8d2b3e244fa40ab8cc202aa148c28705210a4e1438292851b0a1c146428b850e0a2a181c2870605187634a861c8d3b0a1c58a468d850e2c8a345c0051e7d195e14392c28c6312bc8f045af850e1b9a2c4c2870ec901ce4948072898724a43fc43d7850e1eba1aec42d06b9055e3518156851f114c736406b80d60a3a1eac28726110f3e03592a2878700146f9437385e22a82032c05300c90bf62d7902e85f7227487b868085eb161436d428785fa01aa0f9cf8914b9021e1c783ff26b64714807406b800a01ac0f9828680d7021c0f9806b05ea0a12043c2df010e088e34b8310810f07cc16f82fb05ea124c4ba84c902b6021c1e48910810f07cc17a897502b61324043822310f6196c7f7854f0f0a21449e489dd0816173405d91fa844707cc17a8975056607cc17a808705be366c08a87c72482292a0f9c373000a01ac11181f306e6088c035800505ea29aa1b9c22305ea0b7c9f88005203a25ba153c81f018a21da111c06b05be131c1538223018a0dcc4d6847b22a10dce1538223018a01ac1b98c7b13350dce11182df0d19088e03582a7098e021c16f82fb05ea221c444805d12ee056c1118a75269e0f543c2878712261d7c387856b1e0210940b881150136105c3458a63084e121426b8f531f7a24a434e861f0dfa29347738a590942484a111c06b054e0bd411142a785be460417a868905be0a9c933865712e50a9e9338f1b18f625b2052cbef03de3532043c005010e0294143c2f506e50296043806b000a029417a8a6b03e703144d14119895e3f32052c2f5010e0464002896f014a1d4208cc005010e0bd40f98750810f01ac04382f5050a0bd404382df0f7204644ba828710f64f6c7c7428798f63c345304119818a0462142ca77018a26ba043c087050a0b7c9f84285810e031403589a900d6021c06282df05f603744aa408785ea021c0358223050a40744b8428580d6021c1118689098e0b7c17d805d0b564ec478c87c8844725dc0ad8c7b1e66298a043c2f500d6088c344828508f6021c9348970810f1a2426382df05f6021a142cd5912e5088e16f8a7512ee29c423d82fb1f1a01743c385ab1e021ab431185ff09ae046a043c3c300b901ae043806b000a088c142406b80d6021c1428287018a001440e881f0f650a1e14280c5010e130c184800505be03743a8408780d64fb40358285018a0b7c17d808706223d7c2398c7b1331021e26380c505be021c8a8847318f62652043c4c7018a454423980dd18f6252a035c285018a01ac04382fb12a10a1617a828527da1ac2142c087000a0a145338a6514d225bc0ad82fb00ba0f3c03d80050cc6124417d805d0b56056c26782af05be05e438d871f0e1e3c043b1816f022a43f414394670d010a1e33184910c8221d443b82af0b0a29144f08a5107fe0e3c1eb858913990a1615786b1050a06540c9888310f2131c17d805d101a16ac1b287eb00f607442ae858525522192142c6b1050a0ca4407844702b63ccc439428585f608dc3588663055e48bc3588663055e0a1c1429404850f1ac42c282fb0cc61244320805d055e511c09094050c620a1c4e6827f2572041407d85f48347068c39f82a68dd3453441e926c8d6301ac7c545e991ea511a261c0050d61021e26180050bd2031433580870d630bec4a645e98cd6021c53c934f0f221d34a2c84c38cd60bd40438f8a86e729a4111c0c5134101ae17a806b10f6021e043806b06e611ec06282df0546088c793861f22a2266426187cc86e701ac04380c5000a2682043c06b000a0bd41b9406b8dd2021c2f482f512e61bcc47086b100d6265a379d3510e963d0c002899f1c764f4c3a046e9810e17a417a800505be25cc0c4899f098e037439286b1132e04ac24286e9053a01ec87e891528aa2602374c825231211e4a1289808d630b7c4b98005133e1a3626388b0810f021c9a787910e9a17a417a82df28964d3c3c28e8302f2129432bcee70c3e3214399463f941625ba043c5e905ea001416f896f05464c2c1878499094a1d1c78080870d5e2aa44c945e9818a0bd431f888110fe0014533869f0cae243c8e58a5f084e121434e812d09ae292437e84790bd2295232bc15b018a0d943e187250e1a3a0c0bb8e4101764dec52a463fa6ea18fc17a82330cad1a2e23b8623205a10ca32bc005018a056c1e7c3cf121518fe7f8800505ea031416f87510b56) (ReplayFast.packedGroup 6 0x66e3f7887d144e21da0bbc0cf0fa20ff46184161842e066c01a415f8d2e0c3a08fd41f19a5042623984c509d21e443a6889f0f3e0c4a02ec3db07ba0e5423483571e72030a01ac11f006a057c0bb403582c200d4062805d02120f5c9f98ef102b605e474187851f1a11e419b87a882c3042401a80c500ba3bc40b08035018a01741eb811f02ef27bc08f8035018a017480e865f1c86124c39191650fc23bac4f44161821243240b08447049d05860848c7b02c20424864849324ce00d20b0c03502ee04248648493137e0bc40b082ab022a442a155cd9b006905de01a80c500ba0604084844702c30424864824f0926135c78391cd0c3e00d40bb82f102c105de08a80351eb21e1c9f383e102ee137c1c784b50776169c04d91e30d5905de2678f590e36056c21281770e2e3734478424f8926047c01a884f136d061663b86a718e5058680e89be82bf00d4062805d1de2042601a810902be05842498185109e26ec82c89be830b05840848035018a01740c2824f085e061c4ed8a4f11d9093e062849314ae19446ae8d3a830b057c01a8109018a01744db89eb05420c1415a8de682c300d4062805d125a057c08486a5080226dc4f58035018a017409389ef0ce6252c26c8713054205820afc0351fe200d408489bb02be124c178815b1eee27dc062805d07ae05e46cd92351d0604540c0878511da406c44b415f806a031402e810913760f5c34a815f17ce031402e892d13ee0586873824f056a35820afc035018a01747ca847913a60f5c08489bb0d2a132414e808102be27dc17c9329048e48c40d881d10b0608bc41e415f818a24b402e4109806a031402e811f021227ac1eb8f89018a017403b84928213047c01a80c500ba04242498f8907ae24b44f7917722ca27a2084c035018a017408f8109129601dc062805d045e23ac0af80bd060a18dc6308341126a4b4a0afd01d13dd042601a86a5018a017408f842f0c460f5c82c89ef006a031402e8305023e0f5c1558287064a3bbc969818108b211b433388eb19ce02f47098c61021219347da91350a7a0ef208fcacb006b00d41178184806b00d44a6811f12a212247b68184823f00d44a69493030900d608f8951006a01740af849302c2255417d8949080611cc53b894a88071a2492f934685f705844aa805d006a047c4a8815f09260bec874818508f2456c4a342fb85f606120b0c05d006a047c4a881850d3e05844a4892505f7253c1f7907d128d058634f815f0926201c40183e307d2251c4a7848d0afe440c81e910f0bb6175c0c7829d1e72252c7ce8f2682bf201c401815f129e3dec4a58e3b0f221d3478b82df0621057e1f08185100e200c1f483ef1292251c26d838f091a45249f091c510ae17344a589df067227e466d8954823f4d6402e40c385620bea01ac40312aa017401a89430186124c9ac895106160a7c4a58b052299030e02e840312aa00d44a182e518c64f9a01ac185100e20144008803048a4d644a882b30922198c93a87b318f6124c4a7894b27ce1e143c387910f163a0c2b5874d0f5a05e40be816102be47c4188894920fa251c24a8569233a00d408f80c30e0d125630f86a71e59100e201849524c6124a24acf8922c2252a201c05d12860a7c0c2944d0466253a0c2c8d1092a25340c28947046f27449e9418594f22544468848d13a229e44a88495129a06144688e3b046e252c1fa83370806253a53cca79092a253423d88d103123cf4741878526f208c44a74a7994f225544689315246a017253cc49523de253224ac49514ae2dbc0c24495830a12545e08950892b4c544684237a29a4f9c9e9940d1296124c4a393e112a1061653c849512aa252446880c101a6061411b939b0e8908de2008309100e200c189831105ca250c15189510f6608da0c2c05d030a30da53cc94911a24bb44a64495929223442ea8a79092a253253cc8d101821004344908b242d29de4a4880307d60f8c4689425128d276e4a587d713b6295e0c2805c93b7252c52b80c513b5295e98a8b70949f017418292d308fe036426884ef1f6a460a4a5c22b00ba03144a54a3f818a0c243dc82e512c128f6a1d8a3d1b06079c6a64a3d83be07b46e14a33989a31543368c5890f321e406288209013211c062880894570fb41f38a46943f02bc1c990ee943b494458c4a1b9632493c56d4a11942207b40f58bca94232eec0f88cd093eb07946d049f184c634ea4eec6230c52258a4ebc42709ae02cc7ee40f3a952483c07949d58b56420a4e7ccd31a6e07bc5e749b385e2513a180c0b509ae0c022b2c4d70c550b3619b841105990976650856504ba091c64647cb8cca1f2a498c8e107ae24c24d7c3d711a526ae1fc8c44928326a44ce91ef134924fe8ba8f3c926b4f946af8a989257197454a48c792ca0f5c51848c58aea4f1245ec07525c11f6e03887da916347543ef48ad8526043c14648a985be1b9a453c45708d60552451c56b022a15a2450c3f5268922661ec83db06ae3b02436cfa5219d21a660b86a71835213e17881268fa3357c698407784620f5c143815b0992089463d87d100ee4ca41799387107b27c451388ec80ef0c14155812b0cae044c2428287084e01dc0c0920900de040c07784f90046135c62547d187ae0aac63d8287025620f40c0920901ee1f4241ec15b099248fc9c38ac7144e)) (q (ReplayFast.packedGroup 6 0x66400a888305e2133c0bc871b0e1e05bc0668115017a029a123c01710ea211c0c18246813b027400b824f10fe0aac40688471366220c09382ed063351cc01a424f802e02744068847050600140c9819906324054776824e8633005c04e880d108e0a0c30f831910e21db423a8e4d10c90c6600b809d101a211c31d824e813b0aac14180c5002e202418c809d104a005c404800503260664a0e8f6b0c76495218cc0c51eb620a2123c7d7000a064c00f800d033204bc1238bd68557005c44380c510590a9e44787fa84bb09742b34283802e1852127c84f1105091e28b85050caa3bb432941959012005e00b831d064206540cc87c6802f479412781970326066418c8283002e096c1238d568507064c0cc8d6d1ba6092418c8de4849f08bc11887e70036005406680bd049e08c40ed8225006a144c0cb81930a0a21742e585ab1879093e0ed8513032a14340cc892d10c2179c2e88c4083b7076c0bb8b5f1459085e1cb8034830f13f48f9417782ee280c0c3822f11f9061e0c38a3702ee280c4968a3923de28d49f991611449061e0c381db82ee280a0c3c187147240744b041879de2483451a4181a7d21d120bbc0c512c105ce25691c882130604010c0211401033e90c8021045e2802010c0c512bd005e11280351ac237940ef8da0801f005c06780212422207c496882f23de003a00bc01700421364067892d001e0ca4084847b1f1218ac30f8f8d02e61e2489e886282e7042485c800e8213005c0108f890042033c4969211044a00d442a80eb85da049a067c021001e033c194817703b6042406580eb151104260b980c510fa008400b84d9001e042419482171f1218ac30f929f0cba061c93582a7099222820edc80f065a008400b80cf09be05dc349926502b24d34007417782ee203c1b780170042003c7c4809d101505de0b981770fa1061e00b8a21031105de0b980c510fa003c1b7865b002e008426c8329252e343443382a70c5613244f3417399be008207ec47f242900860848cff002d007611280350642273a007c109001e008445b400f8656089400b800f003a061c05c82aa80430cac1128109104e05cc46580170a221454010801d00ee407412188cd060a4a5425780fc82e704240b988b724220caa0b9c109104e0cac264892d119a457c7c283e10b9a4a0a00bc01702e60aac87080eb0825005e00b824f02e5005e0b9801708320e520b9c1770212005c0b985150a0619341958283101e221443981db0ada212469d8cb1050e06240758e0f02ce306a141c1730656005c0bb80c505050cae0848827018a22020edc17702e6005c08480c502362214311888082ef0a9c0b9c173103e05cc112803502ee0d040ed85ab1045076e1ee82250a22140c00b83410b96033c196832b243a076a1eec2250a22140c00b83410b9605dc0b98035001e007405c84c70212033c19483bd07f2209c41189d51025076e11280350a2a042428180170c9a144400e8c171c66216c1438e0b03ca076c6e1434182ee05cc28a85030a320d0447a92d2868308ac78d882e82ef05cc00b882a82e7089401a801707ae22ec1798109116e1c0c11585150a061934007802102ee0a1c0978855035e3f7c08e876f192a05cc3e781ef0d5905de1128035002e0f5c45d82f3021222dc38185150a061934707401782120d041ee80c5002e22dc1eb8880802f0f740628341002e05dc15388891f1e056c3c28e8325964b5c0bd887d042e02ec93e4177802e05dc8b2881d07fe033a1eec341002e0424417882723de207a1a0c01719be093e68687d0802f0d04127881f0042005c007801d00da24b44078e3b0f221d340849337104d0e5606785150656140c7aa89351ce10d0606780050d26003c19582ab1ce246ec044424f925a0314067800f065621cc26d834119c60aac1fd8e710b92093c89a4341a3960a9a127c0eb09e903f60ed919281d703f407584f882130d041278109019e144428583ff25063bc42f34341849e042406783ff0682421c20c43418212033c1ff824f09f202ec153834110fa203c93f886707de0c7a1a0c2a70212033c1ff824f09f20cac19480c5104603c40778d2d0e6e0fbc409424fa2ce0e540848cfb049e08d4444424f872a0cac067810919f6102c196834110ee459412788bb103e1a240ad86d686830e540848235101e499c1a04395821222540628813018a042467d882f06120a9c23c889b23d90dbe44480c5105d0d0666f8884842f1f9406287ee83370c8467941098212033c49b81768213042477887d08213145428c850302120d040cd80c50fca20ac14f82e5042e230c1538f251eb6208c2f4882e833704241ca8491019e2214996880f099e033c0ad8f7711121a7c492819a868304241ca8491019e0ca41958341101e212444284cf088e21cc1ee82a71e3622241b7819a87bb4cb40674341872a124406780c50fca202c9968021018a005c007801d0652111c03682a713a238ea084c3951dda0ca486488c3054e042406288730682033c3319039033504261ca8eed054e1a9406787e5101e1fcc8b0882f0cc640e493a88230212202a1cac3951de205da1cac21703110d068b08888842f085c15542fb89224452155c0cf06520cb4a3e424f8cbe22fa10bc177019e003c195801d002e1fdc06680b9044a39c4461819b018a207c3f28a271045) (ReplayFast.packedGroup 6 0x7dc01a40b1816200d20d3c1a7006916ce2d98034845308a401a45c38b8600d22e3c5c7006906a60d480348b9707742e5430383ba0c0a113c227006902b6056803483af075c01a481f9042076c14f881e9043272c74f8724903f0c4c8598744903b1a3c34480c509a6122c2778e4d242a0f844bf8e99131502fe1b185490d22122c34789711c9a485405f4815a3ea00d22e4c5c90069204e4b881db101f03ac18c47f98aba1fe2405d05b000a18ec7b190c88ea326540628a5c8d231a442a48893154e0d8a05ac0b500691a462a483631126524c392468f94e203144d4454996be0d8a27dd0bf0d1a480c26b8e3886c7267404f8abb0ea2089401a8e430e361c3c11787c3125d027e4ce8751125a2af426d880b1fce2ae4457822f1f1224bc115847708461794266815b0cb6136c8598f671f0a1edc386876b0a921a44347809f1ec2187c219866f0a420d8c27d480b8ea2089401a81db133a0bb4496812690130b8479b48078ea21ee40ed8971147e25c42638663053e4f348b884790c3e51044bf480585da366a401cc7b0456200c1eb8473098a47b44d44803933a36c455e40b9832202e436b808d05b120060628e3b27a626549f0897e8ff71ec434047f781ee3f923f9cb9b171e07945aa4195979e07c469b409d813a092c0ca405d8b3e146a007c00f00b91fbe00789d68603003c18047e7801e347a3f2c00f10d908f6007823c8187003c061473f801e1cfa043c00f010d1bae00786ea8dfb003c37e47d1801e32d23e7c00f1be11b0e00786c28a3f003c28f418f801e063a3dac00f13bd1ece007900e8e7b003c39e47b1801e3da2370c00f0dc11ea60078d4a81af003c06b4273801e09ca3cfc00f25b11d3e007931c8e6f003c7f14717801e32fa292c00f0a491c1e0078c6e8e07003c87b46e7801e3ca236bc00f1d3515f6007857c8d4b003c4e64697801e3ce233fc00f1f51191e0078ee28b37003c2cd4639801e3e922cec00f0b3918de0078e688a37003c28d4023801e008a2f4c00f082e135c2139390814b34bc9b581e30149179e5c985f71729176e282936e8baf114c23081548adb15b46be81df1b7d15b60f681e71a91159e1798a828a3b04c43424519801e03dc059863887730f0407f83b88a2b11ac22d903a81d7091407542ef85de0b844ba45119d160582285c27f148a29441f28a648a0701ec088815289f314dc9ee44b58082083418144958a1238d2249ce351b9d10660c484191a2511269b28cad1215046e8ab811a883306243ea441396662c641248b2c880735ec1318e2a878f344c4f88cd284271244340416b85be0f5c3734041844a1404143832100824ed40b590570426039c115416b844a14041438041276a05ac1cacdcf06df38d4926416b878e0894280828700824ed41908d3b07460edc1438041044a14049da8317064205ac0858edd0e9e0dbc0b191ff24ed0dbe1b7810b072a05b20b5c16b08050f1e1438041044a14049da8317064210042cc8f470cfa0f1ca4e816b12c5100e14380050456277446343979b0e078460d416b850e001416f83d7024e4694a428a2e80830894280828709ae01040b592e5072e172c82b8599080105ae02084d7044a00d41098403090a4e240b585cb0b322872201c21300820b14200c321044a033401a43dd982a36040f08dc0872f135c78391dd0891010614383b5044a140402091dd0ac901061da84d7084e0c841128fed0a020a1c08592790e9e2c24007804109ae0034361920b1c721ec21cac3f7138d0dbe22a84650cfd0d661b6851d23710d060078fed0b96144c2c98cb4865b0cb40ef87b4865b35b40f28bde85570aac6b68bdf03e2360a155c2ab0c8e382a155c1ed05550caea16830d99a6077c67b42ab83d6305a141ca1106b1096612c8d1083d30c74926419b844a066c01a41959916324c0f48bb6813b027412a82611aa6078c6cb409d9066078c64d82491931007e5888b130981005e18e8dce802b011c695400d803e005c00a800d1106211c04e880d032606641788d9b022a41fa00fc015002e065415c887e801b005400b819510fe211c04e8193003e00340cc880d050621c40978473023a0aac6cd830d0ed90a0e00b8015101a02740ca887f108e064c0cc863b267e0a0a155c19303323dcc63f8c7910e2095c77c4195802a005c0ca8883013a11ec4238193033220342b68f8f10e21e1c3c4870f0ef648b4141c445022a109416f8f6a832b005c00a88470f82027200ac19505064b0404e8283098e005416f81950556031414f8825279a3d6c8b88479105a187c81e88108653500c22440cd99ee334c0f08bce802b00540ca809d018a20a41728329105a1a7c0668dd086530b948c0430d85be187c80a42ab802e202404e828305ca031441084c7018a3dc4946915106220564416847303021a7c40c80c7084e430c40a4283802a0314414424f99a6341412b8d3a802b00540ca80c5013a20b434b829f0625005600a93590139005600a8247818a209200ac0c5013a005c0c9801f001a006c0cc801510120c2c097806d283a11cc26280a785be454204ec283000a027434f80a7019b065c0cc815905b5029e053801710120a7c7dc40a7802e21d400282470fd62034053830d07c2056c002819703324a240bc871f017a1c0442691b30069029e00b880d02b61fac42381930036))) (q (q (ReplayFast.packedGroup 6 0xaf43cb880913121d14741873902fa021c4cf865d053208645928830810f0a1c00684910cc6441430e85e10bc61ea43238bed0881008632f801d053e414a00ec287000a00740108005050e007417c8a3105be257c0938ef1145e0c8c002801d050e089417c8a3125a63bbc4af85cd0bbe19640ad8a19018e05fc38d849b0e1e28343e1937d11f5007600e8287014e255c00e8287014e028450384c70446281413f8a09010e23cc16f86ab02b6187c45989ff1e9e4e8c4fd81151dc2406a050c287014e00741118a0504fe282404388f305be152417f84c90142056c459817113fe1c3c9f08787203627ea13fc287014e007404388f304fe28141e4920d140d0f2614380a7003a09fc502808711e60b7c2a482ff0992056c2bc427f814e0074143808704fe281c17f8601067d09fe053801d050e021c479869f098e4f444fe8925144e076a043c287014e00740438a0504473fc41114087850e029c00e827f1412088c006852503b6021c17383c8810f0a1c00e852503b6029c13f8a0904460f24053801d050e27fc239842304fe282411185e5069231744fd834b010d149614380a7003a09fc50485251e1a27fa292c287014e007413f8a090446056c26482df247e366c8038a0684ff521400e8287014e088c29289ff0922003416f82bb1b3609fc0c7c18f0e6d14968e5822284ff045400e8223050e0c2c18180a70906109c34f800d006a135c42586fd13f609fc3674087810e27f21e4d267140d088e111801d850e00741e4822f11a50f2614382f9003a25941e48ef1241a258a00ec22f05be08941e484e10d3e0f5c2928305050e003426b86911dde1b8422c85bd0bb20072348c2df044a0f24270869f07ae149417c8691056a0102348c4d7044a0a1c002801d10aa176424093728a4b056c264809b112e05c423892fc879308bc17c8287001a0f244b2896711a645847bb832325da25740ac852512b50f2617c828702b60f244818f7712010f260ad84c9044a0b7c1e44323844a0be414382df03b616ac191804124711a3e42a83c08c0300344e14223814e0a1c4ab40a7850e031416f80a70446259a053c0c5050e1a3c18483030c02258c00682df00be234c053847308f2257401a8958814f0a1c062868f12ca131c053468f850e1804062896305be0c2c76f895c8c030b7c99345e99c7625722a4c28705f2255a074c60101d114a629d85ca82af055c43944fb837e00ca221c53b0bb50d8671d89ed0f09097e15887030cf908ae115898907ca25f2115c3ef07d225e20f9c523018a1eea0bbc7b10a51021e143800d071e136c2df8361010e02cc34c842d0df902fe26b8f9908160e3c8e285dd09be16742f487ef26d901de05f854900ee26a40bb9161045505de05f854900ee26a432f84e3128208bc46f93f3134e1a2478f92ed214211e44c580bb1cae25fa03bc17703b602fc2a483d709c63e2403b8803159247bc562417782ee02fc2a483d7044a07cc12f8ac9045e24ec3e1870f0f0e3b0c9e98a8a84bf056c26482252166407438692a1045e24e20f9c0bf0a9205dc1eb84d91ee607cc9348471150e0cdc22141f3817e15241eb8f73158e1da42224177822a02fc2a48805044902fe0bb80bf140625c40f98a6f05e2049c0bb897103e629bc933868e83e705dc05f8a0312e21a3c34c865f03e6056c0bc91ef0e361c74536870f0e7613ec52e84730eda097c49344fb89b23dcc31d81150d8a0b7c6cd41f382ee204c05fc17712e213ec05f815b1e6607ca27dc17712e222c4347817714de1a24787868e82ef13ec34880c502ee4d644d241778d1e13ec0bb8691100203147c4881c90031a3c27d81770d2203144d38c7b1e3626520bbc4fb0d2205dc062868f10023d6c4d348018d1e13ec34888bf02be13ec348817705c20c6227dc4fb1002207c45fc29f02ed207e40080c5103e0a8c4d2481f89f61a3c0628c7b103b45844ca480189f61a3c062881d134a2004189481da13e0c4a400c0c50e8a1d2c78e8f431002239c4d344fb86c60314347881d103e269a0eec1dd09f502e60ee80b88fef07743fb451183ba14422edc1dd1d390d060ee8340860307742ed4035860200d22ecc1dd0bb11f9e3f38034844b089401a48bb83ba3fb245bc1dd1fc922be0ee8d98832307740c8458d83ba1632450c923006914060ee8500913f07749dc471383ba1c4a34ac1dd0d29226e0ee90be912f077455245a58b4a00d244ac8cf006916ee2dd803482db07740b6488f83ba3a52444cab1006922168dd803491030774905487d83ba491a43bc1dd22d921ce0ee917890db4b7401a400b83ba002a433c1dd1e8d218e0ee937e90c3077485645af8b5e00d207cc1dd01f121760ee89f290b707748ac485783ba5262090c1dd02411bce0ee86f281130774044485583ba415a426d4330069168e0ee85a2845b08b401a484983ba4242423c1dd25b520f60ee92f69067396401a482f83ba429a416c1dd1d1520ae0ee9134904f07748d1482583ba3aba2acc1dd0ab1208e0ee8e968b4307742d045b98b7200d2410c1dd1c6d085610a80348413082401a41af83ba06ba106c20d0069081610280348423084401a42ff85fe00d20ffc1ff0069081e10380348417082c01a40b7816e00d2100c201006907f60fe803483eb07d401a41fb83f600d20fcc1f9006907660ec803483ef) (ReplayFast.packedGroup 6 0x4242f486a50e6f429450046a5821217a44ab801d001a499c50386a513fe051c8f78a048d4b04242f491cb12ad17a61178497821223cc24b8901125a17a424b8901021223cc00e800d1076051c4d74497892e17a685288fa892f0424479849712064b4c77885df11fe234c40b88f6892f499c469440b9a4234dc0f68cd2821317a40ed90a50bd2076c062849712ca0424469840b0612257c0c492ed1416256c49b89628bd3031408488d308164c5479e8fb712c61c7c14e87ad0cc61a7c881922f123a17342ae8d9d12b1125e062810911a6102c00693151f6e258c14e8663092248bc39b86330aba16140ed895b27062562084c0c5092e258c18480cb26b2042224bc0c5092e076c2058663126e256c06385e9123a25622f4c49703b6102c34f80c502a2257c1f184790f01125e062849712be03643cb80c5092e2a9c4af4497818a17a424b840b0d3e0314006801d0f961e14741888b12ca2f9427386a4911703143e587910e9a4d4411346a5a3e21a944ad47cb801a38ec60f87cb12b9125e06280d908161a7c24b895f22061e5e4b187971f55125e06284970bd34d644b14497a88e102e06289670816076c24b85e912b20fbc2e8888a8bd3125c20581db018a259c2f488d327b646622f4c497018a22d43c285e9001a509245ac40b03b603144b393e927b24f2405d900912b5125e067840b03b60314469893f12cd102e062840b214a257a205c0c512ce125c05e88d3018e256c20580bb116a1e149e485cd23f522d60068e3b017e257224bc0c5001a00749f487851c7622d44ae8965028e258c7f78499092e4c640bd48b5a116239a459c48724291f2ea1289588c67441480187cb0bc2191a19ec3371e9e30d419e86330722146a458c1e1141d1fee3f487fa8eef198c3bb419b83360582084c18302110bbe17682ee84f309e40064029849600a2444c22f292516ce379820c80bb065c02e45a58b6616923f4c7e90019195e32b800c8f77066430c851a8e6f1a4c76788c90e6e440c3319000822f031408b40d7801a035a371c6050dc5037617480dc8dd70a1c37547798f7601da24ec779093e12747b347798cbe1de47d1484f817a031c49044ad895a4a1a3d4c7a911a9212e52080c512f1204e142881312ed207e06282f305da281a043c08714912076122884e902703144278a089013260c0628a4a900f175484586d4900b018401148039c7221da3d1c7a3001920061b3836d170e077c5be47ef96162c9459d81e316191fb65cd8bab0d4e2e9a3eac96905e2292a3d4c913203a24423cbc18311a51da636b82da80bb153402e4157858a055a39cc69311111a4600e82250f821a449b889728d23089400e87c108f229242398a5f041a25cc34889ab14a91a46112801d02b6410c16f87c11b36297c08a8ec317a2292230ec2870c3a0ae434886ab9b961df4a324691840a187400e86598faa344a30ec225000a089c0c446018572084a2bcc1490531152631c93fc8a4b007435e827e89e73604661826d1c5d126e6a68c9f04da371a238c2bb1a45095e00e828728222c5c12b8b488793031453e43ab99a60cd46944323843634fa18acb2d1632095c5a5430f87563b9215fcd3919ee086c67241418282093a153c24f003909fe1538d5704fe377214cd17d19a50a5e6bd8e2b04da330213fc26d1955088e22482231f0608ae0c787ed1219088e1b18f83031f063c52883ed1215063e1fa83e9120d046e00e82df023505fe28580c50455057e3178f4e824f0014010850a814f2bac571825515e102860028021121500d65768ae504aa2bca010c01d053e0c2400282df0142049c99380a7057200840c48d088043028406282df003a0a7c093815f264e029c0108287001a4f347938479133600d44c241278142007414f80c5000a0b7c48f89a2824b049401140a18042031400e80050142049c4cf92c105fe2682093c02105fe0b7c99380a1003a0a7c062830910f6131c9e68f2722e211e44cb861f1e9e2602050c0c50142001400e829f00420bfc4d082df1daa12648b8862913260c3c3a28e8302b21a7c3ba91f11311028600e829f00420bfc16f830f0e963d0c3a287391daa12640ac84eb01420a1c00682df003a4f34238829f089a0a5c11c818f06121a7c0628005100e463c1f481270eea08aa093c2870d3e0084062800d0eea00d446c40a1803a0a7c16f830f0e8a1ce49e6844d052e08e423c84710e963d0c76a849909d63c9c01082ff1d0605f405d80c506120a1c0068005133225ec8b8861f0e6e201c1f48e57130d008600e829f018a0c2416f80210142049c331830306164f347938479123a25ea093c2df003a0a7c010815f014203141848303279a3c9c23c899b27c22612050c01d053e008416f93270142029e06282df02be26b2050c0a105be0084993801d053e03149e6830f08f21d14741817d0176260445a928081430b7c0109327018a269409382df0042007414f8315014e4f343a284791d0602847ed817c824f0b7c00e829f1ea1029e16f8021264e007414f80c5062a1d2c7a184f309d5028616f8021264e021e06289808043008404383090605021e06280051346021c823869309c2007414f80c5000a0b7c4cf865d101237443a2874902b21ce43bd829704720b742d192651f4e264a043c01d053e0314184800505be0c1c15f86990576)) (q (ReplayFast.packedGroup 6 0x243c4828e470ac637820b5c56f0a3504769f681468143235408e890f0cba09147ff81470d261fac0b588db06960b7c00280a105fe06248c684c9084a045476184850d2a111448286450d7a1d9c2c4890d057a1b821a5c4d9121e23540a386931c861c743bd86c50c3e0d2c23e847b120a3934485434ba046243a0b5c11d121e235432e82451ffe42ea08ec1470d260174485830b11b611cc46a811d1b361db416f82ed0c3e20520a3c34b1216244c25b834b12162354264849d11b6244c0b587eb203a457c7c289110b9a051c111449d8696242c23984c523da244a1a5c7a906961b4446d434b91aa244c2cb8bc1120e0d2c4828f9f153e24321a5c5971782241c4898475069612722cbc42311aa244c48784771f0a17942e68349101e24141a58596901f23547cf890d22ee244a368c4e311aa1ea47c4880f11e5165e7aa890681fb393407e89fd0f0213440a881db2852165c479805d02b61b445044597940a27ec07e89fd09a250a444688f2807b00f42cb425d84ba0a2c0a8483596c22dac0f68b728b5b16b445a81ed03be2e32415c87b05d21baa414ce1103ce36ba40cc1890bd11f664fa87468f0737bc0f88bfa879f0f3c328476b818a263c7ad89908e27238c14088e48dd721ec179897285070624141463783d62b62314c28d02a116260238cf315fe225a0b5c16b1225144e6c28dc503c23062277c081220112a63a0835d03ce3702204c1e519ed0d7687582ad9c6619b4716405d9de2122490a805c84bb09746504279837a20aa02ec2790cc6429455384890d3e440c0c38ab3000a0ae448e8683118a15740e0805d1cb6058404d840928d2224c35d938111b109e633190a5154e122413c869f2206061c559833f000a138406282b9123a1a0c462835d0382017472d8161055a04cc3f342ad800a122413c8aa7214a1a7c88182b9118a396c331868303822acc0c3805d02c2026c48e8843069e0ab4879877d0c6e12b40ac84ef07c24c3c4498907106a24121a7c1cd069d0f463b183d0855b1e0c0e589e484f3393400688ab214a122400282ad068212a440684cf154e485413c8c7b10e109e643284750fd6003443582b327361dac13c44a989123db40628811001a22ac0028489214a0ab41a086630fc6031400690d105622064265847504f24b5c3b543419052031444142ad801a144c0cb8193003614342828225055a520c1a086eb02c208bc44d42b7908603143e94281818a3d6c8749095021211cc4708c7b11b505ae140801d05be008415b84a90b1205ac488915711b6401c6cd416b85020adc25484c905be1b3417c816b23da11e46cd91d31235162614084a90b120be48f7893c8b130a0401084b7a3de243a254d01d056f0084140801d050e0b7c46a822505f2238c3448f0f0fb23c049ae861f293618a447088db056e135c9d180ab0e26124a140c0050d9a22a446e4061837e0a0402181bd1e923c4413a80608503070c2138e93095208240de8281166220f40da82751f362c7a140c1bd037e3d22103c0fb067d0716062898513f225f2044c87d040d01861038043032612e425b842d08ba118434682db036a023401181bf011201820e1c88b03860a1c42a82048387109c4458541085611842c481c51a82070c14086550c9a0a24a3a41c39116109c6a081c3104e3d22140c4b7110907160e2845d08a6516a0e2c5890386109c44585410856117c22981c50d0619320e2c88b074e12dc7eb41c39116150425b845d08a6070c14081c507124f541d38fd68b1306f42c493ad04ea11848ae490188ba114c20893048b13222c213845d08a6162488f81b512062cba2c4cb311116245c42a8589037e06d4779890103e22d02480c90115a1245e25b84b903ea0b6a481cb1d1651240614a8ace91db09dc14382da81330264011488b8382117422981bf070d20ae0e08682814f029c0218a1510562c9456e81b504322bba053caeb111600743468303014e2b8c160826d008e2c0435e8afc91172404476888b15ed24064638a15008e2bf2476c203164907a60f4820311d907a600e869d0d1a07a418148fd95b2163247dcb171632130247bc7410e8e07ac6b08d870cda360247acb7f03be2e2a478c29117ae0542476cb41164a077c58b48cd8a0e13f446648eb82562fe2473c537229e3aaa3c7c2930f1e054246bc6990171231e57e8aeb03da2bda2b3c8c707ea0fcc2b3897c918f231c1f7893305e623721ebc91707ae235a46fc9b107bd234e1b58ce1005a52e2468cd0719d207945e148cf885a0434385468f8b461a9434748cd89061fea465cb450b19213e687884f186523266778d1703be333a463c91b05e6235a461cd7503da3882402c46108ba10b4402445b88ae116c03048bf9bbe37a40f68d5a82eb05d445f81e703da351a45fcdb903be35da45acb7903ce2e0241dcc0f03ca36e2395c72b1075222e0ef8aea865b0cb46d0483b97622ebc0ef8bb2902f001426a92848adb168c16545478ada151a3e5c4d507ee43023cbc1e7182d1e06084895682a308c40a8473781b21fc2352c88f00124fda2f4c30d1a41125e5b281df16c10546084801d02a23c5c503415182124294500895702a2499c9f68a0882a3042439b8109140a11ec0a8801d1e7a47bc7418a090f0a45fc9a38a0682a3125c0a881090bd21a94504895714024fb47f88a048d4b) (q (ReplayFast.packedGroup 6 0x9fc20c4039807605ac09f8129037e00e40e4801d050e02b406b810f0cb105ae00e81bf039241fc0b581c90576379a0b5c01d037e072483f816b057635ba0b5c01d04c206fc0e4907f057632e2094c1bf007601040e4801d050e066c0b580f706061fdc09481650d32023c73a84db03ba23ec1308ae682d700ec07b81bf007601040e4816b0606025c35e86e082d706fc02081c902d600720cdc1bf007601040e48017003a2ccc6d08d6103c637bc07b809702d716cc9264097850e0c0c35c81dc807706fc01d81c917f600745ef8261177204fc5e74041839200ec00b8287001a0074112809715b62fec0df8bdf0336098c1248c1b17ea1af416191df09f21cfc0204097837e025c097c017044a0c841c6409783920edc1da8097003a49342818dce812f0ebc11281c9050e003400e85370d7a01042d881f702d6104c11a81dd113612fc9a4873f240500ee0e481bf003a00ec16e907e8077025c17f803b04aa01e430c813f050e5024328403b84aa025c0df8287057a00ec0878685025e10bc1d542bda3d6007213fc01d0efa47aa12ac1bf003a09540a2857884ab06fc00e924d027e0f1a04bc1bf0136005c200809683fb005c1cb416b850e477c0b593dc83ef0074143859b20fe05ac8ef4097837e005c04d80a50b66026c0df8017037202940fb86050a26025c0f0832283ef06fc00b809b014a00740e481f70b66025c92681e1027e334a0fbc09b037e005c05281c905f2010204bc0171a9a00746e3849b04c605146d04089850e1af434e88e6802f005c0fb4035803a2d2c47d826d15d1005e00b80350de607f201ac017063a0be41188040802f0074160803503fa09fc00b4035858e0b1414385a3006a215c29f8009033e143c03c864f0ca61afc1fb85d8806b168c16382c5057a0b04143800d003a022435f807907ee025c5b184ff0a0e143c8e087670a3e40d473783b901f610fc01a4097811201e435f85a3058e0b141608287143649948e0819f2406007497c8255012d022618182f906420c74160801d0cb20a1c044868f10ae135c00484b482d70a1c00680ab090605aa13fc1fd056a07f4160801d0642092c14381fd044a21544108259033d07f613f81fd06060a1c13f81fd058e1a942204661a25e433a13fc2c1003a027604e827e8b370074143907f27ba4932231c4630aa6166a12ac01d16562c5c12a8ae68c8f1164826463d83da35ea318c5370939187651e822482c700642d185a102c613022bdc2251ad20aac118849c89cf231432344b58ffe067a24ec5990b95124e1d3905a888b00143498f9710b20034139833e8863227428d43c1893a1e3a1a5c9c5107607c40f38bea81d703ac08d4157838234d20a0cd71174102760a08dce80f3124400e82b900f2027433e8edd02a6071c926409d869601e415c8491000a0c5c1e090f305f63d2423381c10c3a062418180fb0d7e1af435b815701390f0603c83170696001487d431785720c5a1a5c07905720c8418bd3010861082e002818880f30f04105807904620c0c11440798782082c03c84e685bb04fc32c407989220ae424986830cc2119423683c10efa082c25a8445050e0034112822f06420c5c3ed9487287e1f3c03c926f24061ffc36b834b033e1e6416e449385720f0410584b5088a1244143800d000a16140e6857b24de167424982251de208bc19083170fb6521c45386ab08ce077431883bd26e60b7421084ab1d82237a249c3c10416139a1e0c2b9003a0a1ca02867d0cc20704249420b85721244143863b0d7e1af435b820b23c21afc15c863b09221adc10586bd088a0a1c006864707220f049378049123a47f494e44e78606187212fc5b509ce18f412f43d787ea0fbc1eb4777852200322b7c2750f1914868158e9284cb023484b42598aca480a126c125090a1f6a125c259049a321c1258d02849b09341328c7e845714842b7418f8456063c1b1469180a6234a075c01d01d61b4208dc0eb0042046a313c0611005046e348897281d7007408d80ea84b333e412c8c808ae318ac8b74503850e18ac313433d89020cf419b8571279d02765ea801d050e140c04e8bf28edb03ec1c6409782ca38e4260809701491d9e21392c4825300742098b4716320b04593412582520492382c287021e0aec95986de8d230074002896d0d2225da370c01d000a06245818aed04c62bd2368c29f054225ca348cedb12dd1916002896f0d2225d22f2c00514ce1a4443d4519932e031452f420b850e480c006820b113603ec28c4597853a1fd4132824d1949076e0a881da85df207c17787808b13130447d826d15cd15be1b58c7c89cb0c0c25bc69908810cce328842f1a520ccc6698ffb1c8d0cce6698d2916ee0ccc699449da49a00720abc2bd0582055a222c49105722312212c8850b921e62034c02b00d248a21cbc3971b8d0d2e2368459116e226c0a9413d8a1605fc1b4872e823b28ac52983f314810286050891111aa0bc40ad813d1216410c3e088db121e0d2c08e811512162444267890d1c863a0c3c284e51d8624121a5c90b1b36235209ec8d502b6028448882f1099e051c122805d121e3ffc32e84d3139204f408a8ec8827b244446a82f1028e0174487815b1f86236c2138005048a138480992711d661ddc28490a51d8629ec4868905069611f42b1813d16720d24382434b921a) (ReplayFast.packedGroup 6 0x3d8418c811b0f76066431a8f89125a1a641da83af0b7e0c6c07d82d903224844002932900ee043c12b921b07ae049c2f588531b0a077c6e2411b800a0c6c16940f3800a17a2067c0ad28a2033a06bc0051bf636dc0ef8d74819f081c18c80cf045600146b480fb0195033e002820701e616d409e80ad168a0c6426d86990d8a1d3c6b480d7075e0e8c1da80cf016603dc07d8eab021e46b436b835b04a606ec774811b00ee0e0c0bf4253821e0e140bf80cb0e49092603d9100840f04f44de40f3800a04f40b08319040e0014079413d800a0c642df8a3c824f0e3c9d34101800a345a067c0b3243a117437e40ad800a04f409380cf015a0c6451e8d690b7e03fc07680fb0746043c03b91ad02020b84176896f07de0fa44b4909b12d504f600280cf063228f42df833e824f0014067831909b61a647eb81271ad20ebc27a80fb19b9049e0678319000a054440c8d69020203ec18640cf863204347be86b5000a033ca35410d800a28f418c40f388a20c6206bc127164902b605682d70632033e18d832a8067001401940ad819e001412a8249063201ec0568450819f001412a80f3063102b612482550d26138405680b3015e05342eb80d7021a3aaa056c00522fe0c6412481b7039601ec12a82530d26003426d80f3015e02cc07f80ed076a02b44648805070a033c37e8005027a142c1708d1482030014080803284ab00148bf831904aa0cfa12bc48f01020d4c2be838684ab095418c40cf83b6033c08483ef07d241b44fd425581f6092a129c00522fe0c6490c833e849700146b4410181ee04040794249800a45fc4de424783321dda11ac0051e2908ae123887e8427044c33f402d800a35a444780950b46136c34c88fb03d62b6c47e4017844a07040da81bd04261e0c01681f11b2a005c14a88231bb500b66058c17182a2d545f1852706d600b4a5a4213844a14ec109849d09b6082a109c0050fe636d46c586910419084660581e51b6908366e081e51829082e030853b11961272102c005265107f60028b9a83ef00146c941f3800a35b20eed0cb23e1075638988dc833703144be416b86be49ba0a7c369243e504a09cc0051c15011e3fe869f027222bc19f80470b7a16c431c9322808f0cfc09c8189000a064406292f526f6210c6158c33008e07b450a8c2482730cfc0028189018a1a7c0b5814f012604e414193ed038206fc0de814d114e43b441386df0db20014421884f185607c45d641398d3e4c8c0c481390cce19a439e416b800a528c0798605037e4ff40de90ec829f05ac34f814f105a1b720a7c0050312031422c846d0cc6053c0cf888f09fe3484141889f0dd606f414494a082d70cfc0a9c00522fd04e60028193032e03ca097c43f087a0992094c00515be2cf410f8b1a824f001458b81df1681046e07680f708b5043e0028d7b1c02077c6de40eb800a28f42ac82aa81cf00148b440cd800a3462056c005106a2dac447849680af04cc02b8152814f001451e80050076023444d88f1214a08c42d185a1059e02b41d68189014e496c26040ad800a00ec046889b0ab21e3c0e58610814b00141298628814700142054089a88a084a03cc005147901066c281ed1c6100ee00282aa8073001418382d2806b00846e181f117dd00860f28796803b0dac6e04017974e38747168d95055a08aa002c079002e0894002802105fe1912002c017006a00e417f8a93003a031400b8225000a29a401d82df02b63f0c52d8287001a4e1423e9425148900e67f88035802e031411282ff0bc9005e02083030d32007414384db0072005c8cf83a30d7a022429282c3006a3aac2c48b48811300e400b83b500820c0c35e8287233e00ec05984db0d32007434685030ae20c547554017807600e400b876c8073010418186990076005c00e82870112029435e85bf007203340568dcf0e0a028a056c287007601041818039019a005c04480a50b7e16d42e280ac819b136c34c800d151201248fe86fc815b01041818017014a1af450e8287001a028c2a4863904ae39f42a981388147010400b80770bd607cc2894039811201041818017014a1af40fe85bf0b6a171450e84db0d3200e4143800d003a0014659852505860aec2c487e5071e0e741cf8077052e05fc0e5838481130104181803b002e0a1c42a8a8901121af41de8097820a0e32044c03b00820c0c26d8287037a08cc0e088550d32055c36085c50b6a20f47a280970576022204bc03b007200741258105272a049c2cb8dec81130104143800d0fca03aa020c22f007700ec190820b007700ec00b8bcf19ee01040668cd3041a34dc0ea87310e522422020c2052856005c1438303071a21540e086bd107a06f433e8f4501ce527c28c403b815a00ec044804100f200e400e8287160e2c2404b912f029a3fac08f829d20960aec2378661090a194408d82fe812f334c01c8b77002e33dc1438097041a0bfc69b8ebd0b1e028c2f88332812f2c2400b8097071902b602084710076022402082a681130a1c108887d233e1392020c20b00770c841128039050e00ec43e885510ee0ad412c814c80770894005807900720074143803b113647fc047808b090a135c18e815508ce186c6e78089025d00ee1128017003a0a1c1c6919f063a47aa01cc16b027e06fc0e4801d078e06fc0e48039008205ac09f801d000a))))) (q (q (q (ReplayFast.packedGroup 6 0x46e08d810e82bb09b413141438016051c17288e2827b002c3ea82e5101103e600580f8825f37641288cc2823709a41338cc4821f361c0f9826b192d03e60c4825681d7069c3b2404f8016492a020c00b05dd00b6005850b02fe03144bf898b07c60d8a014c0c51315002e11782b50015009626d80f9005a0c7200bc6990406175a005c017044a002c03c822516be00a42d1800b002e029c0878025007602345b1889b0b424bac12e8427168a135c17540298016005c1128029060a03ac7274029821e002c00b8225007602342a2889b116e43f41028041032201dc2d192f507be013c014410f8016042e34c85d680172d7c00540f9821602b2005c00b002e089407c8283021e02b426d802d06060c742b6410f846203e414180250016005c112824b0af6166416486310a621714146812e81f3005c112810f023603e42cc8231117618c44338293002e08940cf8011036604fc0e8411b8016005c112824b0462002c0878599004a046c8ef8017044a140443385cb0c5a14e42b2893106de076c4b18a2f06ca28ea08dc00b021e0c6c0128017044a0b042cc811b10ce21242e2812f8c5a076c4b18a2f14760d9447f411b8b32089412e80a50c1a067c0979202821f136c00b80ad168a0894005810b8b1a00b418140f982ba002e0858203023603e45af8025002e080c05683b5076e08948ef800b0486140431591ff0781042e1128017040603ca07cc017040603e4079822481f32d7c1018017004a02b41da83b701f223ac1ea40f98406005c112889b0322022c09f813502862d1405683b7044a07a4118855710ba0742012c025044a08c409e810b093a3bc400b80f90b0a08140ae83af00ee159c087415d802e092c11240f9844a08c445d83010216167424e8017051e4fd4232824b076e220471c88b705f500960ae8225004a08c400b80eb00762d8c046819101f2141c44d92f5036607442c2842121fa43d2012c205046204f47788017044a009403c803b011a01dc45b82f50acd009613d866b044a005c2fa8175011a179c1848e6f1136009402288f90c7a32f40d18d7682bb005c103413d802e1a642eb82250b6a02b426d81971ec2139c22984550b1902e60cb824a811f19f434186650d2d00862c7835d04a6095433684a8802f008418d8017044a285404783b70719023e0108225002e21dc0b280b9011e0c6c0de81bf0c4e0fdc94840b98042005c112887702ca02e450a831b04621a8c294838c8173018426d927b0d322d1475540178042081400b831b044a2f3c0f881e51a6e191467b404389821ad40b6402184622d7c021822509f6005c01082c10eaa04f2021c22502ba010c0c980b90c321a8c294415d942a08144148224809f0bcc3bc40299a9e367c63a401782ba06fc102821103823e2411881ab0552008434c8193044a136c7b0820b104e0b042ec85b30636013c00b87af22460d7c6828c89005217a2010c21104ee3df40df821104ea09bc87e84f5044a00d416882cf00c22d14010804b0a8207042d184c109ae0e94748834680430814112802109eb084413782750a762d140df8645040a193c27a86028c9f0c6c0a6464584621d52301c6030c9e09dc3e686448c9f06fc0e080168c8b09bc13a819300960d1c8ec86d68c0714ec27a8061044a08c40b64211844a06fc10281c110aa005e0da8231044a005c0e981e50b660844106869117c500860108231002d001600286028c7300143ce425f800a097a2bdc0050af518d6002872a89530014254435d800a0d7212ec00504b90cb6002832c869700141a5462d800a23da212c005084918a600288c68c3b00143f745ad800a16b230dc0050fd9186600288d68bd3001446845e7800a22fa2f2c0050c59151e002854682eb00140ba44ad800a12b22ecc0050ed1175e0028fd689f7001427d45c5800a21822dec00510bd16ce00287f28173001405c4511800a14422cdc0050bcd165e0028a328b1f00143a044a7800a129a2c4c005114115e600286868ae300149444559800a4b5229fc00519ad09ce00282728a6f00146544527800a3822292c0052839147e0028f168a07001483c44f9800a2f6a27ac00523b51396002916a896b00145f0449b800a34f224bc005161d11c60028ad288db00146c84467800a1b1222cc00517f911460028c50888300146fc443d800a368a20cc0051a29104e0028d8c881700143644401800a1b1a1ebc00518a50f1e0028dfe877300145cc43ab800a38121d1c00518050e760028e0c872f001468e4383800a2c32199c0051a890cae0028d6282c300140b04325800a3272191c00516410c860028b36863b00145a14315800a32da186c00516690c0e0028b4085ff001457c42f9800a37ea16fc0051b1d0b760028bfe85b700145e242d9800a2e0a16bc00516d50b4e0028c54858f001461c42c5800a2eca161c00505b50b0600282d2857b001467542bb800a3622155c00517d10a9e0028dac852f00146d54295800a2d62143c00518550a0e002832484ff0014602427b800a3802132c0051c0d098e0028e0e84c3001462d4259800a37ca12bc0051a4100a6014870904f509560f38dc684a700148754207800a187201ac005006a350a09ece1103e2301a086cdbd03ca304a067c66d1b8d02b600280ad0bd20c62056c005063235a4002810d0b8a16d406784db015a) (ReplayFast.packedGroup 6 0x2c0b780c5023a1c940cd81910622054c43d882b04561e14741817d017a089c470422b8016131c0b780c50456307c71d918f010e1464a1288e0832301440e287450e963a0c7a18c1f02fa3f6c043415380160474392819b00a207140b780c502a614647c4878105c21b44452886d11c1054e005872502de031471d87851d0611cc34c8051038a285c799817d11c2056405d838f10620ffc9d5411d8016066c02881c502de031408e85cd02a614640c8812d10f6131c12188e104a6021c23c84e90f0a3a0c118425380a207141a884811229090e0cd8051038a02f40be8e830f0a4f4c7c180868323002c0a9851902de03144d68191001601440e2822b017d054e0cd816f018a11cc262815323da26b20a9c153033508c6121817c823b05bc062819b00a2071408e89ad0bbe3e0c0b780c5033604744d68231001605bc062819b023a26b428c815382a638ea121c0bb26f508c6005819b010e11e4096887b268e054e3c28e8302fa02ec028937b03890476005816f018a01440e2822b13f24f2428c878500e61f7c390817d017a02fc47040738daa1b4c226919680a3002c0b780c5078a04740cd813d0e4a01cc028413d818e0fa42e9864a80e7002c270811d0336031c0a9887b098e05f4741878517a6021c005811d033608ac71d8072823b002c08e8231081a04f4043405180a226b411ed089094a081a118d4710462031c1e28c6c8463002c08e816f018a0fb41f288e1069a021a039c519284a01ca117d02b010d085e2068086840f031c84488450a9e128438f844f07a105be005816f038a081c48789730456085c0cd91cb0a3250945e8808682df05bc10bc00b040e486448742118d1223a432f874282df05bc043819b08f2002c7ca897282df002c4b985c10e4a22cc0cd8ff902dd081e00589730456081c0cd815b042e08441f083f507e21c9404381a114ea499c86a8a731d060cf43c28e3b0a310846005820712e6066c108800b042e081c06c8189044b0fe469642178016081c05e80d90312066c4b981c501a60fac75d8c2f0ba61c94207800b038a25cc103819b07d608463678086840f002c4b990a50e4a38a40e285d3040e056c72691ab010d081e00590a50e4a0fcc0eece4d010d0716005898d018a29520b7c00b018a08ac40d8e3b183e05bc48741b3a84a021a0cdc00b0ddd05c61c79149010d05be04394250a3104f60ee89e08197002c065412d8d263e5c0068272823b4294392411782da1f42043c12d022e0474043872e825b021c08e80c50259045e108811c810f002c09e86bb022e066c1fa811d018a05c4043816f1fa6260a0b8c00b022e04f435d819b07ea047499c940c822f002c08e8117018a261402e8087038a04f608e80c5027a260c06e8226827b002c09e808702df04740628117130a0c2c4bd805d033638ec3c8874d0f0a3a0c40891f1062606cc14e84910c6504f608e8889040d045e08b821712a605c208bc22f044a0474062897f0462045c0cd813d021231ec1b0897a827b045c0cd813d02dd045e08b82170fad045e117811d018a25fc112897b099608f478987dd0f5a08c408b82b3022612244088217271a1f6c0d3802303ae134c99680b114fe06cc0b083e10b4e1ef211ec5ab05d21c9a118c00b044a085c08e8a0b010d08be08e90a50421089608e80c51305085e0b8818300161aec08e80c5127e04b20e2d3150d7505c60058171023a031436682070422021c4bf85d1038a25ec63d878105c204f431d821682e3047406281710a3e4a344bf4171823a03140b7819b025a04740628b67130505be08e80c513061a24271821104fa25fa096d0a512fd0476005811d0d764864112411d801608941178a43023a1bc40438231149a11fc268842709ba2194089869f025a3fdc01181330479047600589691c86002c4fd8243027a25a452584cf045e290c05e815b044a1c6c38f870f1e021d8c0b8816f013604548528eb3148e187c35786ad0942169c45c81b3023a4442121c00b044a08bc52184d11016021c1188a4d0ab211142e4422f801625a40ad82250486292402e8a4d21aa1c8c3f0822f1496398c8528a46845f002c112824314920174526865f045d090e121800b044a08c452684770cd625a4266842f02b6036452590270c4627ec1298a47008e390c38d871f055e069c2b587010e6a1eb4979843301ca045419781b307aa4082129d0a50449090e0058231149a0364112800b214a0cfc2c44231801625a40ad865b05aa292c117c00b017a25a40ad82251082201c523840703650896005819b12d208947f88086844b08bc00589690016066c72187230fc2056c43293ed044a0b9c7998a42845f002c432800b045e3a0c7218968845f002c3c2870d148e066c4b484c91c76206c0ad84eb14861aec285842718f6135c49489fb045e292c7b9886d022a0bb40b7422f801625a480e8a4d0d3e1bf2112c00b14963c4c52642118016031428f8983040e021c108878127da3d6c4c242118016081c04393ed001603141038087042231ec4bd42118336147c06289831e362612103d3590337002c0cd8a44840b4b2c86f41e980160cfa0d9c00b1095068e23c80c527a64d1c4714191801606249ab417f801603140bf88e325da21420bfc6cd05024bb43b58c7b021105b633185e10bc61a5ca0241658d3217620aec15d0629)) (q (ReplayFast.packedGroup 6 0x162413c404d804e429414780dd028e017402880a1046a094c02381a70cba390c38e873b04720a6c0d8814304821dec089869f0502137426985ff0cde11dc23e88db010e109ca4884ef0afa0e6402682710045050e2ae856309de021a084c05d00a1037608480c501ba197c47241098286009c08480c5214a0a3c51180dd11c9050e0a18109004e031447290a515220a3a0a1c02700ba0a8c0284109818a0374472865f004e4294147814302f209ec0844179804e272c74f80508287031406e88e5004e42cc3a288e302861a247bb81092142127c05d87d315464cdc04380510de2236c23a90a311d103760628027214a0a3c02e80510cba4cdc15187450e92083c741877b11b205f47c380bb1ca2021a013c0dd004e05e428f828e82f305e434c80dd028e031447288dd0e2a27e411588da84f70a7c0a380c505c623920bcc05101ba051c062935911b9037606e827b04a6056c0bc80a1046a31ec79988da82f3014406e827b1fe2094a06ec0c511ba03740acd3ed26b2014206ec0c511ba1f8c0c4828f0616021c60f87850f223a0c3a6935902f205f402881590176124415c82b701ba18cc47140dd89220ae43ed80c50fc6037485a810926ce4e3401187e703ae4e3a185c28f018a1a7c09e88d90616042414f8fb924ae0564239877511b50c2e9ac8051018a1f8c159816d1f050bae2438086851f0a3c154d219055100a6014827485530bac12182a906160c12154c2a905ce5092185c2eb0486472c1b142eb85520b9c185942505d50c2e1b182a91c761e1474180c502fa02ec72b91f113150aa61b1831100ee0314154808708f20b9c9ac8051062a0ffc1c7830b02b2126425284e90f0a1a7c741877502fa265405d83d908ae117441882cf0f4a076c8fd80c38cc617842f1869701850c2e1b1807702f23ccc74182eb0f0a0c2c9a382ce862b0d8c062808708f2262c01684ed0f0a3a0c3af817909464a92188c363010e11e47ca824285530aa418885cd0176031c9218274855317341548363010e11e406284ed0f0a3a0c0be80bb018e490c4c542a986c6021c23c807707c200b48fd80bb062205f47418785268e0b3c882935905510c461b1808708f24204121403993220314139400b801600e2184c00b24a5011e0058046860f002c8d0430580160f22181c00b0da1028600580a0828f002c0a340fd801603f215bc00b056d0bee005834085eb002c3b942ef80161e02142c00b05090bb6005881285d7002c3a842e7801621e20c7c00b031d088e005822285c3002c22442d58016142a168c00b0c290b3e00587b88583002c31f42b580162142156c00b0a450aa60058724851f002c449428d8016210a0c4c00b03110a0e005880c8503002c3f5427d801621d213dc00b121509e6005891084ef002c4b542758016294a139c00b14b109be0058a5084db002c531426b8016296a133c00b14d109760058a6084ab002c4b7425380162352125c00b12e9091e00589768487002c4b84235801623ca0eac00b1401067e0058886832b002c18340b980162972052c00b14d5022e84283d880f316640cf885b001200643c940758a0638aa013c00b028e03140ea4021804201d4022808b004d01d603a8021214a1dfc20b800b0312065407c407580f2008425f84b3097212bc85283b50b62182c43980a510aa06f40df82330172002c0288075019d06de2048bce81731e6c04740a5896612e425f84af10e6092a03cc193032e02940c9819700f102961da824a804f08cc3f84021804e029401081c3168a1c2a010c027014a008412140a5804e16c429c8021046a029405c87b12241029611a80210172009c01083a70a7208d42df824b05a2167412a80a5039206da052c0a50d6242a20dbc027074e16fc11a8255004214e4305824b0d42223c004860507620e7c129911d0c9a091c0db80a484ab05449a4809c84a70abc35842358466009c29c83a7046a3a4c0c98583036a06fc30282470b39033e3a3858f03ca1f64067820c848f156c754423590aa009c1d890a5055e06fc12987cc804f091c0de824710aa009c2078e93074a1f340058247004e429420b81bf00e9009e1198247004e21542c0879b202209e432181bf0c8e3a4a013c021048e17c40da81c1037e08d413f81f703fa099409c827b004e03841ac4235848e00843658235038218442a081bf037a014442a8b4503861e0c12e8035105a20bc2cf8ff709ae3a4c85486471cae09542f7425d8e8e07c41564255832642943838253801601d2123c0210075090e1218adb163207ac18e4243873e08c601d83b10e1623ec31b8302814f10fc32a406b8b5a05d41b68546804308cc1da83a9214a029c42a806b142a06f40e081bf004208c432182f5224908c642a86810c8e31ec7494021801601440108075904e4682035c0a7142a029c3cd83b5037a0704035802100a101ae05381bd0f36215403a88270c2e09dc21d857100d5029e1da80451cde01e203ac3b507420ea402283b307ee08c422e842d084e070c30e8243032e02340538023224a01d48eb42438462090c0e1c42703863a4a121c3b501f618a2118c3a107662d14260422b89b218ec23341c580fa021a0cdc385010d064628281930a2e1934123416f895612ec20041539a6634b41b38d28811f0ac4047411d8102021a028c11d0916014490a81c4823b) (q (ReplayFast.packedGroup 6 0x22e2037c00f04960bec03782850cbe42cc3c280c3134247bc71d8051133231ec177829f18ae01040ac80bf0b8626ac0d1808682b301bc142824b001e030c4d091ef00a242cc3c28e3b133208cc0bf40c3a14a003a037c00f00de42944d0406f801e0564125400f801e0b3c03782b501863eec14240c380de0ad4061802704964e6c976874513424cdc08440c3859e01bc15a80c3027a2682037c15d004e07cc061806f1341030e007824b00ba060a037c2cf049607cc0ae8027001e0bec7d5805103c6021c60f83ef26ee1e14741817d01760a7c24882ef292e4e34061806f08d639720f1c40503c507de1f78d2c83c7092c0078fab00a2078c69641f3801e065469141839f5601420aec15d1342003c5b7415d82ba08dc043415d859e0fd4112800f801e0a140f98183004e24fc0ae41f3801e0a144d08189216647bc02881f30466269a0f9c7851c76307c4cc82cd010d003e125800f1342060c02e802703df4c54028400f89c6003c0f6c0d90311003e12582fb004e4d64028849127da0b3c09e82b503c641f40438c1f26ee1e1414f8e8305de05f405d80c307fe003a0f1c3ef20fa021a0aed0a5134d046e0208044821f043c08d815c83c3123c04341af8d2e1ec4218414f90de2dda094c2b1051501be9b38491056601bc011410187ae0f1c10f82de81ff0e1404388c301ea07b40a040f5973e385206fc0df06da0d9c5be81ed1739037e07a81ed1ae635fc5bf80df187503d65d183691c3103a61c2808716ba0db41b38b5a819b300412b406795aa07ac00f4065898a41ea022c04500ca019c0e080cc80cf0194033854501d2181c07a857901f6019c30381e881eb14c40f740e980ca019c022800501fe18240f4406780ca011403380cd800a03fc11c81e880cf019c0dd81f703d1019e03280ed037608ac0338065040606ec0768045019a03a4228821f082503a609c80fb01da03fc08080df050d0336074806480cf019403380f5019a07a4074c0fb072d033603380f5019a07a2015c02b0a5e0da438840cd80ca03b407d820e80cf07cc09c81e3054d0196066827101d20b1c032833300ce086424d4067808a019c0dd800480cf03a40668065035e07f413882c701b60a5c0134065835e07f413880cd01d20b1c06d8027043a086c0338599019a03a41c18497008a0874002806510cd03a614a821d008a03a410d800481d3053c0338295111e168c2cc8271043a011443381bb04a61a6454490af01d2041409482ff1fed053e0d781fd04e2033431a80db004e0784022843d0a5e2d440a784f9052f0414a55427180ce489c0d7821d019a07a407894aa835f06bc162821d03d203c416d41af843a06bc11ac0d903d107be05685da835f009c13881fd008a1164033800505ba0da404380bb0376161425a86e3043e0e8a033c21d03fa01140668b51027208d40d780050bea26e41b487590dea07bc0dd81e9096a0364029806683df04e44dc87590dea0da40f780e103761e8424d41af819a08740d781e8852b08740f44271820a0b6a11ac45903de0caa10ec0cd007603d602280f4819b011411a80cd01eb18343058004819b09fc0fe80cd03820114002827103d203d410e4271810e099620881e8819b07f402280db004e070400280cd04b3104404340cd819a009a11ac235006608d402281c1000a0964043841b03d1096611a81c103d203360228005020a033211ac04503820014304813903fa08d42208265073a340436d421b820a0962032c2530b19011614a802100ca0aa410d804501fe03ec01980dd04e214d41d083ca84e304e4293854502ea17e42a3421b80ca00ec0198e4d10b23a4a0d7c105139d0196032827104361a540564065852a09c410d8021076a14e41cf83010bb6172c1d3833706861654043806524de06bc0e0829b09f2233c13d8493005909ee3cf83da835f06bc14b81b5037a00cc13d83c706da0eaa13dc2a926c203c4a24827b00a20174151c779018a0ab213dc56304f6165a032c021074e14e42ed829504e20ed403281af8bca0ee40e0859b0551019610d8021066e021c1a183b1074e14e42ed839f052a09c41da81af038201920d7c297035e06d4a40803326c20aa402880f10ac60eac236821f05a50a5e27c836d07b909c610d853900420cdc1cf83a7093a094c91384270b1a1374270858d113200b4190421b80420ed429c82711d260d1c0048049074e0ec41cf888f00cb021c27c80ad0bca0db443185db07ba072c2b9851303760cb415180650576078425a406584360aac19280e1004e019429682970cf23db401942a38666086c24d4271874e09c214dc4710646078424b427180420ec41384295804207a2140c02308b623ba13dc21f08d909e622e842b0afa0e22138d05f006509be1c3808684d309bc062898884b346b4019425389aa00ca120c40f010d08e620785bd010d033616b80cd06d6106211ac0210b7908ae16c83b9043e0a5210ec2d306d611420fbc1f70c0e0e7410f826104ae184c12c420f850e087415e41a5801a0acc3f44005870a00140434179883a021a0a3c27707ca0fa4043902b04a9050e13481a481bb3a2429040a186d6021a026c0c718d1011e1a88086804f03740508235055e009c0a3805d00a2094c0238e430e3615ac0268833112a187c08a812b11b61334359404d81ba094c0a38047009a) (ReplayFast.packedGroup 6 0x390c38e877b0b6e19bc027861f0d15028602885f10b0e11dc32e83f3099a108c0ad80bd1c86523c1e1930f0e361c740b3907080ff025403e80c500ba06540ad80a1010e01fc01383f3017a10a4721893f07864c3c3b7871f04da026c0b481670ec611d426989e1086a1a6c139407f80fa51dc027807b00fe089a050c07d018601f402e80c51c8624fc38f84d3081a1d8c38087ad079a42dc139409580fa025490c847f018a416c90a83a70752034c1468c73176a09840b38c23087e12dc63b86a7009d025604a807d09a2031494d88eb01fa028400985c91099028604384e30be2013c40e82f100ba014472385630e65027e2f88e772636034c14682ad0bd631d204ace4d00f902062f8803280ff0bcc022407d818a025403f8305239609f404f8051012e013c3318e430e360dcc0ea82b3010201f4050816d07fe0e3c83591fb0192044c1098c2704f501f6159841100fa3ac42c2947b071643f414482488103025404f8051018a01fc18291cb012e013c721871b06e607542b584cf031202b430f80b3017610e4197858516ea02048e340bb822a4ada059c027018a472c721871b06e607542b585f1010e0b842b4948d022a018c95a40ad812a027c02880c500fe0c148e58097009e390c38d837324e6075203fc09f00a2025c02784cf015a190c006869f0166289c730807e8167190c00680c503aa0bc407c892909ae109ca1286fd014102b604f80511e9e021c73080c52746045404b804f099e31ec0ea82f11d950286043815b0be2031413482d519e1027e062865d1c861c6c38e8e830ad61dec3c28f8f013e021c2b1847d1f0e19bc150861f01420754642826a813f0314040809f060a133423b867303aa0abc0508437086604541978e670a2a0c1a050c61f0c46013c0098738813f123c062827d09c2109c26b8ec3066e3d3c095861f0d3e075415086710aba3fdc9778124812f004c2c44095a2ee056c06280a5033e13247998a271cc20c1403fc1b3004d01be151807680cf012c36b870a807b3a4c1d38e90804b0e140128086803f03fc0224017808a035c1c280871712077c0a040159c5a2e9c1b58e1c8027147c0f4801f002e004c01e8015069500f600f8017012d00b60e08174803f005c05681c1003e07a400b80ad037e004c2088385076a01ba00fc1e9010e007c00b80ad037e01140678013055200b412f80510ac608341d78e24805b005c016401f802e02b40df80130382467c42a803d010e009400f8017015a06fc0de883d029900f600b80ad0382211c132803c803f04140f44017802e136c085820b09b61a64085807f008a168c447809507ee00242cc81e90026007c0828b4510e611844e091fd2575007e44780950d32168c26d801f00ce07ac56b858c80ff01ec0f440738b46137c44c83d907b6178422e887280df04340224025808a009403781e51711009617c8c0d03ca36da009c025002642940f440138026021c012802707ce0fcc1f884db013e16fc01085ed04d1010e022804300e60da46b981df1b6501ce47a8044808720040224025804a042a016c1c10159009634c801307c2136c03f8043097212cc25e8025235a416c07d911d215e012c0394025819e08cc00984db004a02cc37e802c804b004c1f090af004a3a4c3248854808701fc06783e10086137c4188fbf071e10b403087b3014242ba021c233002601fc1f0802d210e1f2c82d83930086168c73f82c280ff136c23340738b1a02b2021c88f0159004e1f080bb046601fc5a280cb0026057405681c1070a0e7c1da854100c2136c021807282bb02ec03f83e1019602b40e0838500260ed40da8045019e1ed445e845b01e206da009c0cb015a02ec03f83e103820e1442a84db143e004c365877f11da102a009c0cb015a02ec03f83e103820e1442a803d036a033c0768281002608fc0b240cb817601fc5a280cf07c2136c2d187c90676032c229846108be1174480827921fe06ec2cc8a1f1009032e1f084db0b461f2419d80bb00fe2d1406781630b1a287c2958ea301f651ec0658050819f064c0cb80ac817f09dc1f4825481770f840f485bf0042160c61a83bd070a0e4c45b40a18d6a08c2039c1bd00e5005607d801480e7055c067805080df30245a98c0d070a0282027c06f018a057413380bf050a01cc01380bb24d23e1423c804f0ba2021c820857f00ed01ce03780c502ba056c13384c9017e0a144da84c325ae435404382b50f0a1c8c7c187e10b9a01ca0aec0bf214a0b3c142806f02b6057415a85cf040d05760ae80bf050a01bc7c185cd1f09057690c815d017e0a1485292cb059d057685282cf004e02fc14285d1010e0fcc0ae82b50f4e17ec2d390a5059e02fc1428205013622e20aed0a5059e02fc14285cf047902ee05f806f018a02ec133815d02f7429403b415d82ba009c05f806f050a24ac028415d80de031405d82671112014205dc0bf050a014432d806f09923fbc3c28f1d1d0601bc06280bf050a056c36a817b0b9a013c05d92cb229601da05fc06f018a02fc13384c902ba021c23c900482bb01bc06280bf02b6099c0ae8f9300a1057605f806f018a0bec13393ed059e056c26480c5144e3ccc013942504b902fe05f8159a432009a061c34d004d02fe037815b00ba014472180bd0e3e1eb47268087214a223416782b507e6158c987809b221a)))) (q (q (ReplayFast.packedGroup 6 0x141c38180cb013a0ef4029800f01420bbc027804100a2189405a83f31c55027603e8053001e142428380a1001a0274065870301720bbc027804100a218940e5816907e6100c6f540b98382027603e8053001e141c27e80a1013a2154177804f01ce06f40df81690ff602e41f980510ac6189471140a78cf6029a073c04f001e1e6c053c0510c4a01d471785f91c65027603e80a105de14240878e3501390106027804101cd014e0a8850909fa02840538053142605bc0af850909fa028426b832882df029c029871902e6141c5b184950585057e32a810e814f014c1de409d8a1213f429280a70139054e91e80bd15c1050e6358c670be631a209dd0450e2d04a60f08485021903ce235813b010d035603f8600819f1f6c01140cd83da0bac87e8086808706640c981290019005e00b8043033502e605d808680ef03ec11a90a5061101a61b58bc8808f14ec0b28200805734b4015906904ae01a405c8013009e030c02383f500fe01dc007404784ae02e4009804f05d20bcc0348d2d013e003c0a385ab008e34dc014906b01da057c06640c780fa095205cc05f1a5a02e41fa8168817300ac8348069017234b40b483ed04d2011c03f811d010d01a6015906904ae34b4034800f07e60fbc1f28269071e0294027816901870bcc174825480d301a4061802102a501a601590690a3e013c2f882571a5a170c69b86a71a76027c1f383f105a209a41c785a500fa177434b825505ca076a015c02b001e01a411480c38c16070405140698056003c034805f00ef00840cd81bf01e6028c10180cc80d300ac007815300a70084114402b9a5a00ac0298d330bf2049469b40538056049401584e516122c1c20f816f0a7e1534067402b80a2013c0a180c70056107c69b854d0b5616a403b81c1039a06ec6698b7719ca014c034402b809e01440a180c702b634b406a80c31a52095c0e081cd0396334c5bb8d1304b600aa06ac5f107e636a4095816881870ed45e780c301a6035406b8b77223e03840668168818f2c2458385f11a5a34cc2fc85f70ac6157c69b8d390aaa33dc07980c7076a05745e782090302334a079cd29033606fc66980f30dc9050e0288d2d028634cc2fc85630abe34dc69983b707622f3c694819b00620cc40df8757019a334c39687528287013c12b85f100a2060c69c841f037633940c6854b09ae0edc1d88bcf1a520c9c0188189025642a410481fb1a76334c67b852d028618842c88794831301dc0e080cd0dca334a0c1c54d009e01dc26b818302420ec469486e50382334a0c1c04f04ae34b469b85ab0d4e07340b48d3b16ee39ec07084ad0a8a2f3a0adc2570a6214cc0ad40778be234b41f98da90a6214d403b8d36830301f4458417980fa0bba0adcd370d4e34ea08bc2eb042e13c2014c38f005101de2d385ab00ed044e2458eac820f4294007409585ee0252062c1790335029600980b502b5025e29e810c80ef02d41de405f8452003a014c04707b1003e0528077012e041c1b180c5001e0a3c0f68a0b00a2198c26382e727a200a405e805f147e0604189829d092219044628116820f0294147807700ba07ba06cc0d90225034606c80d0804f041c013417f84b2009a0bcc179004d05f60e28026816b02d4013417b882e009a0bac415004d05b61ff8026820b041401340fb81f6009a076c0ed004d03c607880268207040c01340f781ee009a0b4c227004d02be05780268193032401340ef81de009a067c0cf0dcd01e60cb807882cf21a413f406588e60192074c55d01d10596009849c82c7004c212415f8026110a0aec0130bb5056e09290ee8283004c433412d8026172a08dc0130235010600980408257004c45d412180260482092c0130b91044e1af8420821b0d7c1a340878712021a085c381010d03fe1fc808681fb0de404340f986f6021a06bc337010d03561be808681a70ddc04340cb8aee021a063c339010d030e1bf808681830d5404340bb86a6021a05cc48d010d02ce006851a815b0ba402240a580fa090a04bc09700ed0286009831880ff1614043407d80fa429403e807f013f08cc01340958baa2da203fc07f018e0f1406c8189265501f603f83c500fa031414782a9018202541b1818f063d025603e828f00ee01fc02e80511c9a2234043407f813e01f403f82a9051e01dc04a8087018a0d8c0c4815b017a30dc7999417063e02e402882230f8a057c49a407f812a021c85280a10b8209a401c926700fd028604a80870342429413493ed1c8641940284095812a027e03e80c5214a38a413a4095812a01f404f80a108fa11e402893ed06c5028604a809f00fa3e541b193ed00a2390c38d871d0e1e1dec0508151014a013c11487c305e6011403dc07b004d02860628673270a028413540a5802616ea050c12d009d027e06280a508f23e5204ac095013e1b340ca807d00ee031492080a108fa11d4028826b0a3e31ec027881d03a902860ad83fd071e0284013851f045a013c179830d0421028632f80bd01aa3e141a486f6813f4904134409580fa1b340bd407f8a3e013a03ec07d243201fc04a807d0142021c02885f10b0e11dc266865d1c861c6c38e856b0ef6027c027862325e645ec219866f022a0a743fc409f818a004c2c484d5013d028603e802700fe0254050807f00a2158c04a85f10b0e11dc32e807d032a) (ReplayFast.packedGroup 6 0x3d2000c001000e085a000c007000200e4114806303da003c0328f3d262a1c7c02887010e6a1eb415c80e501fe09a2032c0f9001e0cbc51480510572053408a806501ae03fc09e80e880c7031c00780fd01f20cbc0f68063029a04540328a17127e038423d80cb087e3ae40284063818e0ae4157805102f21f04050804e80b3186c0b380db0309015e0f682be807305fc003c007020a001c01c81ec807f49341498178800f08a401f83a7000e01440078563011e065c23e807500b200e41f08001065e015c049813700c6024409d80968127031c028875d0f7e19d202bc3a700a2003c2b1847d07c20cbc02b84b70122013c03191e7128a04da02bc47d065e187c827403f800e0144007805900720f84000832f007e0e9c1a180910c3e015c0508051001e158c89c878908fa013c01991e70d521dc4073409180a2003c2b184b7009e00cc0878dc902f2072c149408f8002023a003c001000e023e1d383a902c1001e11481d9032e01d402c80390002024c003803f07360d141a1816901b2020c048809d056206bc2ba808e813b05e405093dd023d024607580908127000402c80930592348a049c11f02f2021c148407582d208a41d3805900020ea40b0809300e9024614c8178811f000497f81d080eb003c04781cd00e9023e18b8089a362014203acc3716ee036c5e7405980020e9c1d280590752075c0b0405982d601241d3803900020ea41cd81690452036426f816100ea020c02c805501120b2c691408988a627048fe407589be05848698075160e42aa03ac00f009e093c0bc8833028a072c15884a700a2158c6e44053982a31c406d8ba4807300e409288170073041c029804f074e0ea40ba83fb0002058403a86a703a6065c1f080890122014402e8039013a0b9404781790a6a15d40ec81ae813b0254065408f8912065c172817903b2023a01cc5f100de03d401c82e51cc605e43ee82b10e6a1eb411085fd03624c42048c32f10721d8473c807e8113013c029832f074e05d41fd80750d4e17c41f08063007e07340e48089026e1d6c3ae87ab0f7e17f4037805d00a211f487c4089874e0ea41d2839b0002058426e856300a219f40b58097010e109c0bc90ab20fd021e321809680ff2a5c07a4075a47a02f463940578ac620e4048405382ea0fec001402f805e002e8d380a8800702f491e82608003015c000800303da0412001c00b034e000c15c81bf1c9614740a6400b82ae000e00083e100ae069c050804f02f20cbc02886250452003c001826305ca031c23d91e70f0e1e242b58839233a035c07040038452069c05080cd0ca1000602b81a7014205e404e800b000208a400140018382069c08e8001013a05e42a0804b0252028404384690452013c053800e801702742a0804b0252002c08e807f01aa11a4043400b834e0ae40008053013a150402580a1021a135c7d780ab0a1e051c0ff80b500ea4fb42c08089001501d6027800f07e601d2055c1a70a8202ac0594001813a015c0d381790a82012c0508193042a170c2dc8001021a000c15c87b11d89000e007804f00a218941318e2b05ca0fbc0634001809e047406980510c4a02e45d58c1b000219dc00140d38f62035204ec2090139033621f80d7001e015c0d38179014201444f1902f14f6158c0df812f006502760d381790142033432880d7025a1be40de809d001d03360d38057009615040c982b9019a04340b584d70c5e44c40a380b50fce07b4a3240cd834e028406b823b278e276430b804b0326054202bc541009604a40d380a10386064c26e815900ae0ae409a80d7023a08bc10b807f0476021c07980cd08d215bc06993c70c2e05460fa85d8828f014c0a383be826b1504025810d034e028402b82b909ba064c0ab843f0c5e44c417e86c280af429400784d309ba069c050804f02f2150402581290386014431281dd021a158c0a9839b00ae3ebc77e813502a238ba02bc5410096028426e81290386064c75e914f0b16130436b84dd037a015a0a9d0a5001e05641f985410096043409480a10386054c75e89e3205e36a465d82f904a237520a9c4f7214a003c0ac83f309ba3ebc711813502a315446d44147872202ca088c7c10221050e1728256813b02746f640d38d02034c237413786e2112c1ba408d811a1cda03ec07d028d02fe03e80be825b01f4181412780fa0bd2088c07d058101b603e806c821701f414140a980fa02a2001c07d000503d603e827681d301f44c340e780fa264a070c07d12d9032e03e8246817714e409640b998362eac0708e2a813b0fcc0b4405380fa142427e80a1013a195481784830aea014c007800d05de013c020816901ce02c405d80cb0172035c08540b9817a0fcc05c40cb8a0e13f426f812702ee016404140b9801a141c27e8153247a05dc05c8c6702d604dc07440bb80fa0d6c1ab85530176034429383f30195039e03e80a100a6003c0208169009e0bbc28484fd013a195426b902f0aea00343bf83bd077e431c06b843f09620e4c1f980b906b6118c06885270197050c17282f4817301f4177850709fa00340bb8111247a02f462483d704a2308204ec07d013a0ef40508053001e010405a804f05de02e438c81730a1213f450981f9019607240cd8005058638d427983f3174203d41b586a71c2d032e03e839505dd02e603e8509001a)) (q (ReplayFast.packedGroup 6 0x2a006c0010032111c00680170012004c0588005057207b4126401980320014004801303da005c08a80a1009e02dc05883e1057212443ed801b0246050c0bc401b804601b416892df034900660028009002607b400b81150142013c05b80b107c2042c06380e120c64fac30f8179034e0ac44568491019d005e00281ed014200241d68013016e02c40008bf9002e04c409980230086064200bc009075a00045fc8013002a02840278017023a00647988089038e056c2d7809d007d006608e81cf0572022200bc14d009e0abc5fc948702f219449978050802b004c02f400180260002008c5f10041003e2f8806e801717c46d44009802a002c002923d00120044299800b0026171c0d4816109fa246400283fb001e07b444840118012002c00985c70352058427e89190002058c02780050a8607340ad86131c9e00a41fd81ec8017004c00080090b8e001400a800b042e0fec0b1804f004e14cc0e68059002d002e00980090b8e0054002800102c6013c0058533039a0164019400b802600242e38011002a00043cc800b01fe04740f0818700723d74137400b8026000400880090b8e150c0b18015000a0464007879901b20e3c3ba800b05723bdc91783df0cc638f2005c0510ca2158c1228d81182a31c470d819d006e002a00ac01304510046004801303510026002802d001203fc008400980320024016802500260004002801507a6020c02a805b003600740b0814f0396348c16487c6803b00140fd8056802b00641fe800f005a004c000801b003e07ec0178015175a2efc10c8bbd037206ec0348b4c802b001400e8cc9184a00540dc814a803b00c4297818b03021cb461486fb003900be0028c2d178e333467680db03022db42b081cd1a49007e00c801b005a004c0008bcf003e30b46938ccd010a00bc484401f805a004c0188cd3186e002c0c5401b8026000410481f50f32046401d4019805a0014008d23d017a30da004c013000a0044004801900360e4c00f923d00c5007e00d8009002200b400980010dae075c01d8799041234a45e78cd3003e33da01dc4df007600b40098775058600f40b081bd034e27642b7853702f100f60168013000208241878acd15f62c9400f8aea8077004c00081628073004c000800500de03642f58e1f0dca361201ac1ed000900b600281ed004b0014852821707f6003c012802900ba01442b1802d00a636a4283850d0a9a1522016c00507f648f2014c06f0bd630645d480db247a31d2012c029024a004c2dc84d300023ecc09f814917f2195c0128209079e00fa014c0130002134c41b90a507f6085c00281cd00e20344013c0bd0041009624487b1069d00860078c710042158c08485ea804331cc63885f318e9002e042800a803f14bc0c0401d810a02a200bc03903f900565b08c2501b62eea009c005046a1834009803b00ee028a009c005046a0084120860f0c1a06fc022801503ce07c400980170356046a00bc005002e00741b5808d18150076002808d16a9005e002808d1829004e6da801d171d001600280170026049426d80b5000218e200bc04f000a05ec007816d02fe05d41f0810302d2011405685ab018620fc3c587ad000e17ea002c025000a027c007801f002e009c00380f507ca05a40958e7d18220f1c0f281eb1b76011c6bc4027800a027c007801f00520094092804f000a027c0b4812b015a0ba473e80ef03720402012c01f000a009400b8027077900a61f783e502b209a2013c09f001e05a40098041009e16ac09c82e9000e03d41f28e211c4e17d41a585631cd6061c02581bd00a2043404388cc804b001404f800f003e005c0b481c1039a004c2fa804f07ca02b407a4005800a0734002801f002e00941de90c70a6a0434025803b02d10096002838f014a013c04f800f002e07042988169015a04840b291fb09f203c49588064800b0e3c052804f013e003c00f80170052009c1de83bb09ae01ec0b48005015a030c07083ef004a1ba42e68078804f01ec01a80270a72027c016906b08ae11ac0b489c10235009e00b8035004e032400f90c7009a0434024804b007a3fac835403d802e00f2026c017004e13fc2a08161104a05a201ac38f09be005c01a86cb0efe01342a0823102d1013600b8035218e03c48fd801f021a0024025803d8a2205a201ac0f123f6027c29c802d82ba05a2014c38f09a613dc078808a803f05a400b8013009e027c007817d008a02b400f83bd01ae038401a85a3077e134c061802d0b9a1ba405f882f005100b6009804f02e2019400386e8803f004c02780ad02162d14007801f0b2616542cc8171000e144c0e080610336035c03380c10079007e0a080bb0335005e00b80b50026013c057809f01da03ec07b800f015a007c03e8029071e0f641f78457265a031a00fc01f23f603d400388c0803f20b4090802c802f02d4009804f015e01d404f800f01da03ec07b811b015a013400b81ad1a5a0fbc03e80c723f605748104017808a005c2a2820301be007a026c013009e02b400785ab07660ed4047806b0b4201cc07a807d0099023e0228013009e03740fb80c280eb02d403a802102fa031203ac0b50026013c007817d008a02b40cd83b301ae038407680fb0052045c03e80070dd2030a032c0c707de05c405f406383ae1b5c04c403984c2036c13f40078ba6) (q (ReplayFast.packedGroup 3 0xc17280f5012a0bb2003c00102f2002c083821707f6028402783e1000a014423e85630c4a0024338866f054a113c07a8127000e1bb2004c00b020e00140008179042e0fec050804f0f6e1d7c03f82e500050006006800b055e00241d6800111d6004c0d38107042e0fec050804f075e026c1f08005247a000c05e801118e6319461f80e30b5e1a9c19a88a30dfd0036005810707f6001402e923d017a0654007923318bd002e050800d00a2013c0058179006a0442005c0a1002a00340048013002e0ebc1d680b70162000400288eb02460abc3d1802300e204cc0f68081009e055469b81e10d4e022469d815b2152) (ReplayFast.packedGroup 1 0xc00081128007000400281ed00550006005821707f602840028001000e01740bc84e3009e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32470 : (runProg 6 (evenMask 217) (s32470,get4 s32470 0) p32470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h23 h27 h64 h76 h78 h79 h84 h87 h88 h93 h102 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u31 := (R u27 (R u23 (R u15 Z1589 15) 23) 27)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u43 (R u15 Z2395 15) 43) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u11 := (R u43 (R u27 (R u15 Z531 15) 27) 43)
  have good : Claims4 f s32470 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4129 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1128,Z5612,Z1128,Z1128⟩,⟨Z2080,Z7005,Z2080,Z2080⟩,⟨Z2867,(R (R Z7786 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z4580,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1348,Z5808,Z1348,Z1348⟩,⟨(R u107 Z2270 107),(R Z7178 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3102⟩,⟨⟨(R u88 Z396 88),Z4836,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1563,(R Z6286 u16 16),Z1563,Z1563⟩,⟨(R u113 Z2508 113),(R Z7349 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3395⟩,⟨⟨(R u76 Z820 76),(R Z5162 u78 78),(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1884,Z6789,Z1884,Z1884⟩,⟨(R u84 Z2672 84),(R (R Z7482 u64 64) u128 128),(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4174 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R u23 Z1170 23) u24 24) u31 31),Z5637,(R (R (R u23 Z1170 23) u24 24) u31 31),(R (R (R u23 Z1170 23) u24 24) u31 31)⟩,⟨Z2100,Z7047,Z2100,Z2100⟩,⟨Z2947,Z7833,Z2947,Z2947⟩⟩,⟨⟨Z261,Z4674,Z261,Z261⟩,⟨(R u27 Z1417 27),Z5850,(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u45 Z2309 45),Z7238,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z483 u12 12),Z4886,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u88 Z1665 88),Z6416,(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u49 Z2525 49),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3465⟩,⟨⟨(R Z906 u20 20),(R Z5185 u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u102 Z1976 102),(R (R Z6873 u64 64) u128 128),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u113 Z2725 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4362,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1287 93),Z5754,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2202,Z7092,Z2202,Z2202⟩,Z2987⟩,⟨⟨(R u23 Z310 23),Z4712,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u93 Z1497 93),Z5867,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),(R (R Z7282 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u76 Z603 76),Z4903,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u102 Z1774 102),(R (R Z6598 u64 64) u128 128),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2558 113),Z7412,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3585⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),Z5464,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R u102 Z1994 102),(R Z6921 u16 16),(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨Z2775,(R (R Z7626 u64 64) u128 128),Z2775,Z2775⟩,Z3863⟩⟩,⟨⟨⟨Z139,Z4466,Z139,Z139⟩,⟨Z1321,Z5777,Z1321,Z1321⟩,⟨(R u107 Z2234 107),(R (R (R Z7151 u31 31) u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u107 Z3028 107)⟩,⟨⟨Z366,(R Z4765 u78 78),Z366,Z366⟩,⟨Z1530,Z6148,Z1530,Z1530⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7316 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u45 (R u15 Z633 15) 45),(R Z5123 u78 78),(R u45 (R u15 Z633 15) 45),(R u45 (R u15 Z633 15) 45)⟩,⟨Z1838,(R Z6764 u16 16),Z1838,Z1838⟩,⟨Z2640,(R (R Z7452 u64 64) u128 128),Z2640,Z2640⟩,Z3683⟩,⟨⟨Z1101,Z5495,Z1101,Z1101⟩,⟨Z2049,Z6950,Z2049,Z2049⟩,⟨Z2827,Z7736,Z2827,Z2827⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4138 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1134 88),Z5616,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2084,Z7016,Z2084,Z2084⟩,⟨(R u88 Z2876 88),Z7791,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u65 Z221 65),Z4588,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1353,Z5812,Z1353,Z1353⟩,⟨(R u107 Z2274 107),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u1 Z414 1),Z4862,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1625,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1625,Z1625⟩,⟨(R u113 Z2512 113),(R (R Z7354 u16 16) u31 31),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3413⟩,⟨⟨(R (R Z827 u78 78) u79 79),(R Z5173 u78 78),(R (R Z827 u78 78) u79 79),(R (R Z827 u78 78) u79 79)⟩,⟨Z1888,Z6812,Z1888,Z1888⟩,⟨(R u49 Z2682 49),Z7492,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4182 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z5641,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7055 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2965,(R (R Z7839 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R Z272 u38 38),Z4688,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u84 Z1450 84),Z5855,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2314 109),Z7246,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3178⟩,⟨⟨(R u76 Z500 76),Z4891,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6518,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2529 49),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3491⟩,⟨⟨(R u84 Z922 84),(R Z5189 u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u102 Z1982 102),(R (R Z6882 u64 64) u128 128),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2745,Z7601,Z2745,Z2745⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4432,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1309,Z5758,Z1309,Z1309⟩,⟨Z2206,Z7122,Z2206,Z2206⟩,Z2991⟩,⟨⟨Z330,Z4722,Z330,Z330⟩,⟨(R u93 Z1503 93),Z5871,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2333 45),(R Z7294 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3209⟩,⟨⟨(R u76 Z608 76),(R Z5095 u78 78),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1784,(R (R Z6710 u64 64) u128 128),Z1784,Z1784⟩,⟨(R u49 Z2587 49),Z7418,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3616⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),Z5469,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R Z2017 u47 47),(R Z6927 u16 16),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u102 Z2780 102),Z7688,(R u102 Z2780 102),(R u102 Z2780 102)⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4561,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1325,Z5781,Z1325,Z1325⟩,⟨(R u107 Z2238 107),Z7159,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 Z3042 107)⟩,⟨⟨Z380,Z4803,Z380,Z380⟩,⟨Z1534,(R (R Z6232 u64 64) u128 128),Z1534,Z1534⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z7322 u16 16),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3325⟩,⟨⟨Z691,(R Z5148 u78 78),Z691,Z691⟩,⟨Z1850,(R Z6769 u16 16),Z1850,Z1850⟩,⟨(R Z2652 u20 20),Z7457,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3691⟩,⟨⟨Z1105,Z5499,Z1105,Z1105⟩,⟨Z2057,Z6962,Z2057,Z2057⟩,⟨(R Z2836 u87 87),Z7755,(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4154 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1138,Z5622,Z1138,Z1138⟩,⟨(R u102 Z2088 102),Z7024,(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R Z2887 u128 128),(R (R (R Z7814 u31 31) u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u65 Z231 65),Z4616,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1358,Z5838,Z1358,Z1358⟩,⟨(R u107 (R u76 Z2278 76) 107),Z7193,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u65 Z446 65),Z4866,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u31 31) u64 64),Z6326,(R (R (R (R Z1649 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2516 113),(R Z7360 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3454⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5177 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 (R u102 Z1924 102) 109),Z6849,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u49 Z2694 49),Z7534,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4318,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1245 84) 88),Z5645,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z2175,(R Z7063 u16 16),Z2175,Z2175⟩,⟨Z2976,(R (R Z7850 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u102 Z283 102),Z4694,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u84 Z1454 84),Z5859,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2319 109),Z7255,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4895,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R Z1754 u38 38),(R (R Z6566 u64 64) u128 128),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2549 113),(R Z7389 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3521⟩,⟨⟨Z936,Z5433,Z936,Z936⟩,⟨(R u102 Z1986 102),Z6888,(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R u102 Z2763 102),Z7612,(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4448,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1313,Z5769,Z1313,Z1313⟩,⟨(R (R u43 (R Z2225 u11 11) 43) u47 47),Z7138,(R (R u43 (R Z2225 u11 11) 43) u47 47),(R (R u43 (R Z2225 u11 11) 43) u47 47)⟩,Z2995⟩,⟨⟨(R Z349 u87 87),(R Z4753 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u93 Z1510 93),Z6058,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2356 109),(R Z7303 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R (R (R Z3234 u31 31) u47 47) u64 64)⟩,⟨⟨(R u76 Z614 76),(R Z5099 u78 78),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u107 Z1815 107),Z6724,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2604 113),Z7435,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3633⟩,⟨⟨(R u84 Z1039 84),Z5476,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z2022 u47 47),Z6933,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u23 Z2796 23),Z7703,(R u23 Z2796 23),(R u23 Z2796 23)⟩,Z3878⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z4566,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1337,Z5785,Z1337,Z1337⟩,⟨Z2242,(R (R Z7166 u64 64) u128 128),Z2242,Z2242⟩,(R Z3074 u64 64)⟩,⟨⟨(R u88 Z387 88),Z4812,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1538,(R Z6250 u16 16),Z1538,Z1538⟩,⟨Z2483,(R Z7327 u16 16),Z2483,Z2483⟩,Z3352⟩,⟨⟨(R Z695 u16 16),(R Z5153 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1860,(R Z6774 u16 16),Z1860,Z1860⟩,⟨Z2660,Z7468,Z2660,Z2660⟩,Z3712⟩,⟨⟨Z1115,Z5503,Z1115,Z1115⟩,⟨Z2067,Z6983,Z2067,Z2067⟩,⟨Z2840,(R (R Z7768 u64 64) u128 128),Z2840,Z2840⟩,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4166 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z1160 23),Z5633,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2092,(R (R Z7035 u64 64) u128 128),Z2092,Z2092⟩,⟨(R u113 Z2928 113),Z7823,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z244,Z4660,Z244,Z244⟩,⟨(R (R u27 (R Z1385 u11 11) 27) u31 31),Z5845,(R (R u27 (R Z1385 u11 11) 27) u31 31),(R (R u27 (R Z1385 u11 11) 27) u31 31)⟩,⟨(R u45 Z2301 45),Z7216,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z476,Z4872,Z476,Z476⟩,⟨(R u88 Z1656 88),(R (R Z6348 u64 64) u128 128),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u113 Z2520 113),(R Z7365 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3460⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5181 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1936 109),Z6853,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2714 113),Z7579,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4348,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1254,Z5649,Z1254,Z1254⟩,⟨Z2180,Z7073,Z2180,Z2180⟩,Z2983⟩,⟨⟨(R Z294 u78 78),Z4702,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u84 (R u76 Z1459 76) 84),Z5863,(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u109 Z2324 109),(R (R (R Z7271 u31 31) u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3193⟩,⟨⟨(R u76 Z594 76),Z4899,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u102 Z1769 102),Z6581,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2554 113),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3572⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z5439,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R u102 Z1990 102),(R (R Z6916 u64 64) u128 128),(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u102 Z2770 102),Z7619,(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4458,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1317,Z5773,Z1317,Z1317⟩,⟨(R u107 Z2229 107),Z7143,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2999⟩,⟨⟨Z353,(R Z4761 u78 78),Z353,Z353⟩,⟨(R u93 Z1516 93),(R (R Z6098 u64 64) u128 128),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2361 109),(R Z7310 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3252⟩,⟨⟨Z618,(R Z5118 u78 78),Z618,Z618⟩,⟨(R u107 Z1828 107),Z6739,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2617 113),Z7444,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3641⟩,⟨⟨(R u93 Z1077 93),Z5491,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2044,Z6939,Z2044,Z2044⟩,⟨Z2816,(R (R Z7726 u64 64) u128 128),Z2816,Z2816⟩,Z3882⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4574,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1343,Z5802,Z1343,Z1343⟩,⟨(R u43 Z2247 43),(R Z7173 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3092⟩,⟨⟨Z392,Z4832,Z392,Z392⟩,⟨(R u93 Z1549 93),(R Z6260 u16 16),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u49 Z2490 49),(R Z7343 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3375⟩,⟨⟨(R (R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31) u47 47),(R Z5158 u78 78),(R (R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31) u47 47)⟩,⟨Z1875,Z6780,Z1875,Z1875⟩,⟨Z2665,Z7476,Z2665,Z2665⟩,Z3718⟩,⟨⟨(R u88 Z1124 88),Z5508,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u102 Z2076 102),Z6997,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2852,(R (R Z7781 u64 64) u128 128),Z2852,Z2852⟩,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4130 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1131,Z5613,Z1131,Z1131⟩,⟨Z2081,Z7006,Z2081,Z2081⟩,⟨Z2869,Z7787,Z2869,Z2869⟩⟩,⟨⟨Z194,Z4582,Z194,Z194⟩,⟨Z1350,Z5809,Z1350,Z1350⟩,⟨(R u107 Z2271 107),(R Z7179 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u88 Z398 88),Z4837,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R Z1571 u78 78),(R Z6288 u16 16),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u113 Z2509 113),(R Z7351 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3399⟩,⟨⟨(R u76 Z821 76),(R Z5163 u78 78),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1885,Z6797,Z1885,Z1885⟩,⟨(R u84 Z2673 84),(R (R Z7485 u64 64) u128 128),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4176 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R u23 Z1173 23) u24 24) u31 31),Z5638,(R (R (R u23 Z1173 23) u24 24) u31 31),(R (R (R u23 Z1173 23) u24 24) u31 31)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7052 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2958,Z7835,Z2958,Z2958⟩⟩,⟨⟨(R Z269 u38 38),Z4676,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u27 Z1420 27),Z5852,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u45 Z2310 45),Z7239,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u76 Z488 76),Z4887,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u88 Z1668 88),Z6434,(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨(R u49 Z2526 49),(R (R (R (R Z7376 u16 16) u31 31) u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3467⟩,⟨⟨(R Z907 u20 20),(R Z5186 u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u102 Z1979 102),Z6874,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u113 Z2726 113),Z7598,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4364,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1304 u91 91),Z5755,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2203,Z7098,Z2203,Z2203⟩,Z2988⟩,⟨⟨(R u23 (R u15 Z317 15) 23),Z4716,(R u23 (R u15 Z317 15) 23),(R u23 (R u15 Z317 15) 23)⟩,⟨(R u93 Z1498 93),Z5868,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2329,(R (R Z7286 u64 64) u128 128),Z2329,Z2329⟩,(R Z3206 u128 128)⟩,⟨⟨(R u76 Z604 76),(R Z5089 u78 78),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u102 Z1775 102),(R (R Z6600 u64 64) u128 128),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨Z2574,Z7413,Z2574,Z2574⟩,Z3613⟩,⟨⟨(R u84 Z1029 84),Z5466,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u102 Z1995 102),(R Z6922 u16 16),(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R u102 Z2776 102),(R (R Z7629 u64 64) u128 128),(R u102 Z2776 102),(R u102 Z2776 102)⟩,Z3864⟩⟩,⟨⟨⟨Z141,Z4468,Z141,Z141⟩,⟨Z1322,Z5778,Z1322,Z1322⟩,⟨(R u107 Z2235 107),Z7152,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u107 Z3031 107)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4766 u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1531,(R Z6170 u16 16),Z1531,Z1531⟩,⟨Z2435,(R Z7318 u16 16),Z2435,Z2435⟩,Z3317⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5124 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1840,(R Z6765 u16 16),Z1840,Z1840⟩,⟨Z2645,Z7454,Z2645,Z2645⟩,Z3684⟩,⟨⟨Z1102,Z5496,Z1102,Z1102⟩,⟨Z2054,(R (R Z6958 u64 64) u128 128),Z2054,Z2054⟩,⟨Z2830,Z7739,Z2830,Z2830⟩,(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4140 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1135 88),Z5619,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2085,(R (R Z7021 u64 64) u128 128),Z2085,Z2085⟩,⟨(R u88 Z2879 88),(R (R Z7793 u64 64) u128 128),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u65 Z225 65),Z4600,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1354,Z5813,Z1354,Z1354⟩,⟨(R u107 (R u76 Z2275 76) 107),Z7189,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,(R u45 Z3111 45)⟩,⟨⟨(R Z429 u11 11),Z4863,(R Z429 u11 11),(R Z429 u11 11)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u31 31),Z6298,(R (R (R Z1646 u16 16) u24 24) u31 31),(R (R (R Z1646 u16 16) u24 24) u31 31)⟩,⟨(R u113 Z2513 113),(R Z7356 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3417⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5174 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1889,Z6813,Z1889,Z1889⟩,⟨(R u49 Z2686 49),(R (R Z7500 u64 64) u128 128),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4184 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1241 88),Z5642,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7059 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2968,(R (R Z7842 u64 64) u128 128),Z2968,Z2968⟩⟩,⟨⟨(R Z273 u38 38),Z4690,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u76 Z1451 76),Z5856,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2315 109),(R (R Z7247 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u76 Z501 76),Z4892,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6530 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2530 49),(R Z7384 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3493⟩,⟨⟨(R u84 Z923 84),(R Z5190 u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u102 Z1983 102),(R (R Z6883 u64 64) u128 128),(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨Z2749,Z7603,Z2749,Z2749⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4436,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1310,Z5759,Z1310,Z1310⟩,⟨(R u43 Z2212 43),Z7125,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2992⟩,⟨⟨Z333,Z4724,Z333,Z333⟩,⟨(R u93 Z1506 93),Z5872,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2335 45),(R Z7298 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u76 Z610 76),(R Z5096 u78 78),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u43 Z1789 43),(R (R Z6712 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2588 49),Z7419,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3618⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),Z5470,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R Z2018 u47 47),(R Z6928 u16 16),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2782,Z7693,Z2782,Z2782⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4562,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1326,Z5782,Z1326,Z1326⟩,⟨(R u107 Z2239 107),Z7160,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3052⟩,⟨⟨Z381,Z4808,Z381,Z381⟩,⟨Z1535,(R Z6234 u16 16),Z1535,Z1535⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z7323 u16 16),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3328⟩,⟨⟨(R Z692 u16 16),(R Z5150 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1853,(R Z6770 u16 16),Z1853,Z1853⟩,⟨(R Z2653 u20 20),Z7459,(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3707⟩,⟨⟨Z1112,Z5500,Z1112,Z1112⟩,⟨Z2058,Z6965,Z2058,Z2058⟩,⟨(R Z2837 u87 87),Z7757,(R Z2837 u87 87),(R Z2837 u87 87)⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4156 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1139,Z5623,Z1139,Z1139⟩,⟨(R u102 Z2089 102),(R (R Z7026 u64 64) u128 128),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R u49 Z2902 49),(R (R (R Z7817 u31 31) u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4620,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1359,Z5840,Z1359,Z1359⟩,⟨(R u45 Z2298 45),Z7198,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u109 Z3134 109)⟩,⟨⟨Z455,Z4867,Z455,Z455⟩,⟨(R (R (R (R Z1650 u16 16) u24 24) u31 31) u64 64),Z6328,(R (R (R (R Z1650 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1650 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2517 113),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3455⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5178 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 (R u102 Z1925 102) 109),Z6850,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u113 Z2708 113),(R (R Z7538 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4320,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1246 84) 88),Z5646,(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,⟨Z2176,(R Z7064 u16 16),Z2176,Z2176⟩,⟨Z2978,(R (R Z7851 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u102 Z286 102),Z4696,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u76 Z1455 76),Z5860,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2321 109),(R (R Z7256 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4896,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1755,(R (R Z6568 u64 64) u128 128),Z1755,Z1755⟩,⟨(R u113 Z2550 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3531⟩,⟨⟨(R (R Z988 u87 87) u91 91),Z5436,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u102 Z1987 102),Z6892,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨Z2764,Z7613,Z2764,Z2764⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4450,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1314,Z5770,Z1314,Z1314⟩,⟨(R u107 Z2226 107),Z7139,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2996⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R Z4755 u78 78),(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,⟨(R u93 Z1513 93),Z6068,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,(R (R (R Z3235 u31 31) u47 47) u64 64)⟩,⟨⟨(R u76 Z615 76),(R Z5100 u78 78),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u107 Z1818 107),Z6725,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2613 113),Z7440,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3635⟩,⟨⟨Z1042,Z5478,Z1042,Z1042⟩,⟨Z2032,Z6935,Z2032,Z2032⟩,⟨(R u23 Z2797 23),(R (R Z7704 u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩,Z3879⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4568,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1338,Z5786,Z1338,Z1338⟩,⟨(R u43 Z2243 43),(R (R Z7169 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3075 u64 64)⟩,⟨⟨Z388,Z4828,Z388,Z388⟩,⟨Z1539,(R Z6252 u16 16),Z1539,Z1539⟩,⟨(R Z2484 u128 128),(R Z7328 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3357⟩,⟨⟨Z696,(R Z5154 u78 78),Z696,Z696⟩,⟨Z1862,(R Z6775 u16 16),Z1862,Z1862⟩,⟨Z2662,Z7469,Z2662,Z2662⟩,Z3713⟩,⟨⟨(R Z1121 u24 24),Z5504,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2068,Z6988,Z2068,Z2068⟩,⟨Z2841,(R (R (R Z7775 u31 31) u64 64) u128 128),Z2841,Z2841⟩,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4168 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u23 Z1161 23),Z5634,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2093,(R (R Z7036 u64 64) u128 128),Z2093,Z2093⟩,⟨(R u113 Z2937 113),(R (R Z7826 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z247,Z4664,Z247,Z247⟩,⟨(R (R u27 (R Z1386 u11 11) 27) u31 31),Z5846,(R (R u27 (R Z1386 u11 11) 27) u31 31),(R (R u27 (R Z1386 u11 11) 27) u31 31)⟩,⟨(R u45 Z2306 45),Z7217,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z477,Z4874,Z477,Z477⟩,⟨(R u88 Z1659 88),Z6366,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u113 Z2521 113),(R Z7366 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3462⟩,⟨⟨Z883,(R Z5182 u78 78),Z883,Z883⟩,⟨(R u102 Z1970 102),(R (R Z6855 u64 64) u128 128),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2718 113),Z7584,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4352,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u27 Z1257 27),Z5650,(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨Z2195,Z7077,Z2195,Z2195⟩,Z2984⟩,⟨⟨Z300,Z4704,Z300,Z300⟩,⟨(R u93 Z1493 93),Z5864,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2325 109),Z7278,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3201⟩,⟨⟨(R u76 Z596 76),Z4900,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u102 Z1770 102),Z6586,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2555 113),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3575⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z5440,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R u102 Z1991 102),(R Z6917 u16 16),(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨Z2771,Z7620,Z2771,Z2771⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4460,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1318,Z5774,Z1318,Z1318⟩,⟨(R u107 Z2230 107),(R (R Z7144 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u43 Z3005 43)⟩,⟨⟨Z354,(R Z4762 u78 78),Z354,Z354⟩,⟨(R u93 Z1517 93),(R (R Z6100 u64 64) u128 128),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z7311 u16 16),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3255⟩,⟨⟨(R u45 (R u15 Z622 15) 45),(R Z5120 u78 78),(R u45 (R u15 Z622 15) 45),(R u45 (R u15 Z622 15) 45)⟩,⟨(R u107 Z1830 107),Z6741,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2626,Z7447,Z2626,Z2626⟩,Z3654⟩,⟨⟨(R Z1091 u87 87),Z5492,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2046,Z6940,Z2046,Z2046⟩,⟨Z2818,(R (R Z7729 u64 64) u128 128),Z2818,Z2818⟩,Z3883⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4575,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1344,Z5804,Z1344,Z1344⟩,⟨(R u43 Z2248 43),(R Z7174 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u88 Z393 88),Z4833,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u93 Z1550 93),(R Z6266 u16 16),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u49 Z2505 49),(R Z7344 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3378⟩,⟨⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R Z5159 u78 78),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨Z1876,Z6784,Z1876,Z1876⟩,⟨(R u84 Z2669 84),(R (R Z7478 u64 64) u128 128),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3719⟩,⟨⟨(R u88 Z1125 88),Z5608,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u102 Z2077 102),(R (R Z7000 u64 64) u128 128),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7782,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4131 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1132 88),Z5614,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2082,(R (R Z7008 u64 64) u128 128),Z2082,Z2082⟩,⟨(R u88 Z2870 88),Z7788,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u1 Z195 1),Z4584,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1351,Z5810,Z1351,Z1351⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z7184 u16 16),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u88 Z399 88),Z4859,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R u93 Z1602 93),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2510 113),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3410⟩,⟨⟨(R u76 Z822 76),(R Z5164 u78 78),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1886,Z6809,Z1886,Z1886⟩,⟨(R u84 Z2674 84),(R (R Z7487 u64 64) u128 128),(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3758⟩⟩,⟨⟨⟨Z35,(R Z4178 u78 78),Z35,Z35⟩,⟨(R u88 (R u84 Z1238 84) 88),Z5639,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7053 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2959,(R (R Z7836 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R Z270 u38 38),Z4680,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1426,Z5853,Z1426,Z1426⟩,⟨(R u45 Z2311 45),Z7242,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3158⟩,⟨⟨(R u76 Z489 76),Z4889,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1674 u128 128),(R (R Z6446 u64 64) u128 128),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u49 Z2527 49),(R Z7378 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3488⟩,⟨⟨Z908,(R Z5187 u78 78),Z908,Z908⟩,⟨(R u102 Z1980 102),(R (R Z6877 u64 64) u128 128),(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨Z2731,Z7599,Z2731,Z2731⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4368,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1307,Z5756,Z1307,Z1307⟩,⟨Z2204,Z7103,Z2204,Z2204⟩,Z2989⟩,⟨⟨(R u15 Z318 15),Z4718,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u93 Z1500 93),Z5869,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 Z2330 45),(R (R Z7292 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u76 Z605 76),(R Z5092 u78 78),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u102 Z1776 102),(R (R (R Z6628 u31 31) u64 64) u128 128),(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R u49 Z2576 49),Z7414,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3614⟩,⟨⟨(R u84 Z1030 84),Z5467,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1996,(R Z6923 u16 16),Z1996,Z1996⟩,⟨(R u102 Z2777 102),(R (R Z7631 u64 64) u128 128),(R u102 Z2777 102),(R u102 Z2777 102)⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4554,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1323,Z5779,Z1323,Z1323⟩,⟨(R u107 Z2236 107),(R (R Z7157 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4767 u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1532,(R Z6172 u16 16),Z1532,Z1532⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R (R Z7319 u16 16) u64 64) u128 128),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3321⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5125 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1841,(R Z6766 u16 16),Z1841,Z1841⟩,⟨(R Z2650 u20 20),Z7455,(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3686⟩,⟨⟨Z1103,Z5497,Z1103,Z1103⟩,⟨Z2055,Z6960,Z2055,Z2055⟩,⟨Z2834,(R (R Z7740 u64 64) u128 128),Z2834,Z2834⟩,(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4150 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1136 88),Z5620,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u102 Z2086 102),Z7022,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u88 Z2882 88),(R (R Z7795 u64 64) u128 128),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u65 Z226 65),Z4608,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1355,Z5814,Z1355,Z1355⟩,⟨(R u107 Z2276 107),Z7191,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u65 Z437 65),Z4864,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1647 u24 24) u31 31) u64 64),Z6314,(R (R (R Z1647 u24 24) u31 31) u64 64),(R (R (R Z1647 u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2514 113),(R Z7357 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3451⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5175 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1890,Z6814,Z1890,Z1890⟩,⟨(R u49 Z2687 49),Z7532,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4186 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1243 88),Z5643,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7061 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2973,(R (R Z7845 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z276,Z4692,Z276,Z276⟩,⟨Z1452,Z5857,Z1452,Z1452⟩,⟨(R u109 Z2316 109),Z7248,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3180 u64 64)⟩,⟨⟨Z505,Z4893,Z505,Z505⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6532 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2531 49),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3495⟩,⟨⟨(R u84 Z924 84),(R Z5191 u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u102 Z1984 102),(R Z6885 u16 16),(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨(R Z2757 u38 38),(R (R Z7604 u64 64) u128 128),(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3829⟩⟩,⟨⟨⟨Z87,Z4444,Z87,Z87⟩,⟨Z1311,Z5760,Z1311,Z1311⟩,⟨(R u43 Z2213 43),Z7128,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2993⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4728,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,⟨(R u93 Z1507 93),(R Z6038 u16 16),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2336 45),(R Z7300 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3211⟩,⟨⟨(R u76 Z612 76),(R Z5097 u78 78),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u43 Z1792 43),(R Z6715 u16 16),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2602 113),(R (R Z7422 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3619⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),Z5471,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R Z2020 u47 47),(R Z6930 u16 16),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2787,Z7695,Z2787,Z2787⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4563,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1327,Z5783,Z1327,Z1327⟩,⟨(R u107 Z2240 107),(R (R Z7162 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3067⟩,⟨⟨(R u88 Z382 88),Z4810,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1536,(R Z6236 u16 16),Z1536,Z1536⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z7325 u16 16),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3337⟩,⟨⟨(R Z693 u16 16),(R Z5151 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1856,(R Z6772 u16 16),Z1856,Z1856⟩,⟨(R Z2654 u20 20),(R (R Z7460 u64 64) u128 128),(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3708⟩,⟨⟨Z1113,Z5501,Z1113,Z1113⟩,⟨Z2059,Z6967,Z2059,Z2059⟩,⟨(R Z2838 u87 87),(R (R Z7758 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4162 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1140,Z5624,Z1140,Z1140⟩,⟨(R u102 Z2090 102),(R (R Z7030 u64 64) u128 128),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R u113 Z2921 113),Z7819,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4652,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u27 Z1362 27),Z5841,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u45 Z2299 45),Z7200,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3137 109)⟩,⟨⟨Z459,Z4870,Z459,Z459⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z6334,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2518 113),(R Z7363 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3456⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5179 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1930 109),Z6851,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2712 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4330,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1247 88),Z5647,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2177,(R Z7065 u16 16),Z2177,Z2177⟩,Z2979⟩,⟨⟨(R u102 Z289 102),Z4698,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 (R u76 Z1456 76) 84),Z5861,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u109 Z2322 109),Z7263,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3189⟩,⟨⟨(R u76 Z592 76),Z4897,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1756 u38 38),(R Z6569 u31 31),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2551 113),(R Z7393 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3540⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z5437,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R u102 Z1988 102),(R (R Z6900 u64 64) u128 128),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u102 Z2768 102),(R (R Z7617 u64 64) u128 128),(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4452,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1315,Z5771,Z1315,Z1315⟩,⟨(R u107 Z2227 107),Z7140,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2997⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R Z4758 u78 78),(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,⟨(R u93 Z1514 93),Z6078,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2358 109),(R Z7307 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R (R (R Z3236 u31 31) u47 47) u64 64)⟩,⟨⟨(R u76 Z616 76),(R Z5101 u78 78),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u107 Z1819 107),(R (R Z6730 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2614 113),Z7442,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3637⟩,⟨⟨(R Z1067 u29 29),Z5479,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2041,Z6936,Z2041,Z2041⟩,⟨(R u23 Z2807 23),Z7718,(R u23 Z2807 23),(R u23 Z2807 23)⟩,Z3880⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4570,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1341,Z5787,Z1341,Z1341⟩,⟨(R u43 Z2244 43),(R (R Z7171 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u88 Z389 88),Z4829,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u93 Z1546 93),(R Z6256 u16 16),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R Z2485 u128 128),(R Z7330 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3359⟩,⟨⟨(R Z697 u16 16),(R Z5155 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1863,(R Z6777 u16 16),Z1863,Z1863⟩,⟨(R u84 Z2663 84),Z7474,(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3715⟩,⟨⟨(R u88 Z1122 88),Z5506,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2069,(R (R Z6991 u64 64) u128 128),Z2069,Z2069⟩,⟨Z2843,Z7776,Z2843,Z2843⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4170 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z1164 23),Z5635,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2094,Z7044,Z2094,Z2094⟩,⟨Z2942,(R (R Z7829 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z249,Z4668,Z249,Z249⟩,⟨Z1413,Z5847,Z1413,Z1413⟩,⟨(R u45 Z2307 45),Z7218,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z478,Z4883,Z478,Z478⟩,⟨(R u88 Z1662 88),Z6386,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u49 Z2523 49),(R Z7367 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3463⟩,⟨⟨(R Z904 u20 20),(R Z5183 u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u102 Z1972 102),Z6865,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u113 Z2719 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4356,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1279 u29 29),Z5651,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2200,Z7078,Z2200,Z2200⟩,Z2985⟩,⟨⟨(R u23 (R u15 Z308 15) 23),Z4706,(R u23 (R u15 Z308 15) 23),(R u23 (R u15 Z308 15) 23)⟩,⟨(R u93 Z1494 93),Z5865,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),Z7279,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3202⟩,⟨⟨(R u76 Z597 76),Z4901,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1771,Z6590,Z1771,Z1771⟩,⟨(R u113 Z2556 113),Z7402,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3578⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z5441,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R u102 Z1992 102),(R Z6918 u16 16),(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R u102 Z2772 102),(R (R Z7622 u64 64) u128 128),(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4462,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1319,Z5775,Z1319,Z1319⟩,⟨(R u107 Z2232 107),(R Z7146 u31 31),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u43 (R u27 Z3009 27) 43)⟩,⟨⟨Z357,(R Z4763 u78 78),Z357,Z357⟩,⟨(R u93 Z1518 93),(R Z6106 u16 16),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7314 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u45 Z625 45),(R Z5121 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1833,Z6742,Z1833,Z1833⟩,⟨Z2628,Z7449,Z2628,Z2628⟩,Z3656⟩,⟨⟨Z1095,Z5493,Z1095,Z1095⟩,⟨Z2047,Z6942,Z2047,Z2047⟩,⟨Z2819,(R (R Z7732 u64 64) u128 128),Z2819,Z2819⟩,Z3884⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4576,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1345,Z5805,Z1345,Z1345⟩,⟨(R u43 Z2250 43),(R Z7175 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3100 u128 128)⟩,⟨⟨Z394,Z4834,Z394,Z394⟩,⟨(R u93 Z1552 93),(R Z6278 u16 16),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u113 Z2506 113),(R Z7347 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3392⟩,⟨⟨(R (R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31) u47 47),(R Z5160 u78 78),(R (R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31) u47 47)⟩,⟨Z1877,Z6786,Z1877,Z1877⟩,⟨(R u84 Z2670 84),Z7479,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3722⟩,⟨⟨Z1126,Z5610,Z1126,Z1126⟩,⟨(R u102 Z2078 102),Z7002,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7783,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4132 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1133 88),Z5615,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2083,(R (R (R Z7015 u31 31) u64 64) u128 128),Z2083,Z2083⟩,⟨(R u88 Z2873 88),(R (R Z7790 u64 64) u128 128),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u1 Z200 1),Z4586,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1352,Z5811,Z1352,Z1352⟩,⟨(R u107 Z2273 107),(R Z7186 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3105⟩,⟨⟨Z401,Z4861,Z401,Z401⟩,⟨(R (R (R Z1623 u79 79) u87 87) u91 91),(R (R (R Z6290 u16 16) u64 64) u128 128),(R (R (R Z1623 u79 79) u87 87) u91 91),(R (R (R Z1623 u79 79) u87 87) u91 91)⟩,⟨(R u113 Z2511 113),(R Z7353 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3412⟩,⟨⟨Z823,(R Z5172 u78 78),Z823,Z823⟩,⟨Z1887,Z6811,Z1887,Z1887⟩,⟨Z2675,(R (R Z7488 u64 64) u128 128),Z2675,Z2675⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4180 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1239 84) 88),Z5640,(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7054 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2962,Z7837,Z2962,Z2962⟩⟩,⟨⟨(R Z271 u38 38),Z4684,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R Z1439 u12 12) u20 20),Z5854,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R (R u45 Z2312 45) u47 47),Z7244,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,Z3176⟩,⟨⟨(R u76 Z499 76),Z4890,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6448 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2528 49),(R Z7379 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3489⟩,⟨⟨(R u84 Z920 84),(R Z5188 u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u102 Z1981 102),(R (R Z6880 u64 64) u128 128),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2734,Z7600,Z2734,Z2734⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4430,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1308,Z5757,Z1308,Z1308⟩,⟨Z2205,Z7119,Z2205,Z2205⟩,Z2990⟩,⟨⟨(R u23 (R u15 Z320 15) 23),Z4720,(R u23 (R u15 Z320 15) 23),(R u23 (R u15 Z320 15) 23)⟩,⟨(R u93 Z1501 93),Z5870,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2332 45),(R Z7293 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u76 Z607 76),(R Z5093 u78 78),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1781,(R (R Z6700 u64 64) u128 128),Z1781,Z1781⟩,⟨(R u49 Z2579 49),Z7417,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3615⟩,⟨⟨(R u84 Z1031 84),Z5468,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2006,(R Z6925 u16 16),Z2006,Z2006⟩,⟨(R u102 Z2779 102),(R (R Z7632 u64 64) u128 128),(R u102 Z2779 102),(R u102 Z2779 102)⟩,Z3868⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4556,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1324,Z5780,Z1324,Z1324⟩,⟨(R u107 Z2237 107),Z7158,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4800,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1533,(R (R Z6230 u64 64) u128 128),Z1533,Z1533⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z7321 u16 16),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3324⟩,⟨⟨Z688,(R Z5126 u78 78),Z688,Z688⟩,⟨Z1849,(R Z6768 u16 16),Z1849,Z1849⟩,⟨(R Z2651 u20 20),Z7456,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3688⟩,⟨⟨Z1104,Z5498,Z1104,Z1104⟩,⟨Z2056,Z6961,Z2056,Z2056⟩,⟨(R Z2835 u87 87),(R (R (R Z7747 u31 31) u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4152 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1137 88),Z5621,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u102 Z2087 102),Z7023,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R u88 Z2885 88),(R (R Z7796 u64 64) u128 128),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u65 Z227 65),Z4612,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1356,Z5816,Z1356,Z1356⟩,⟨(R u107 (R u76 Z2277 76) 107),Z7192,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u65 Z440 65),Z4865,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1648 u16 16) u31 31) u64 64),Z6316,(R (R (R Z1648 u16 16) u31 31) u64 64),(R (R (R Z1648 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2515 113),(R Z7358 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3452⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5176 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (R Z6817 u64 64) u128 128),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u49 Z2688 49),Z7533,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4188 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1244 84) 88),Z5644,(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨Z2155,(R Z7062 u16 16),Z2155,Z2155⟩,⟨Z2975,(R (R Z7848 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u102 Z277 102),Z4693,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5858,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u109 Z2317 109),Z7253,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z510 u78 78),Z4894,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1731,Z6554,Z1731,Z1731⟩,⟨(R u49 Z2532 49),(R Z7388 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3496⟩,⟨⟨Z934,(R Z5192 u78 78),Z934,Z934⟩,⟨(R u102 Z1985 102),Z6886,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2762,(R (R (R Z7611 u31 31) u64 64) u128 128),Z2762,Z2762⟩,Z3830⟩⟩,⟨⟨⟨Z88,Z4446,Z88,Z88⟩,⟨Z1312,Z5768,Z1312,Z1312⟩,⟨(R u43 Z2222 43),Z7134,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2994⟩,⟨⟨(R Z348 u79 79),Z4732,(R Z348 u79 79),(R Z348 u79 79)⟩,⟨(R u93 Z1509 93),Z6046,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2339 45),(R Z7301 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u76 Z613 76),(R Z5098 u78 78),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u43 Z1793 43),Z6722,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2603 113),Z7434,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3620⟩,⟨⟨(R u84 Z1035 84),Z5472,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z2021 u47 47),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2795,(R (R Z7696 u64 64) u128 128),Z2795,Z2795⟩,Z3876⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4564,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1335,Z5784,Z1335,Z1335⟩,⟨(R u107 Z2241 107),Z7165,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u88 Z385 88),Z4811,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1537,(R Z6238 u16 16),Z1537,Z1537⟩,⟨(R Z2482 u128 128),(R Z7326 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3351⟩,⟨⟨(R Z694 u16 16),(R Z5152 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1858,(R Z6773 u16 16),Z1858,Z1858⟩,⟨Z2659,(R (R (R Z7467 u31 31) u64 64) u128 128),Z2659,Z2659⟩,Z3710⟩,⟨⟨Z1114,Z5502,Z1114,Z1114⟩,⟨Z2066,(R (R Z6970 u64 64) u128 128),Z2066,Z2066⟩,⟨(R Z2839 u87 87),(R (R Z7765 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4164 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1146,Z5632,Z1146,Z1146⟩,⟨(R u102 Z2091 102),(R (R Z7033 u64 64) u128 128),(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨(R u113 Z2924 113),Z7821,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4656,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u27 (R Z1383 u11 11) 27) u31 31),Z5842,(R (R u27 (R Z1383 u11 11) 27) u31 31),(R (R u27 (R Z1383 u11 11) 27) u31 31)⟩,⟨(R u45 Z2300 45),(R (R Z7201 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3139 109)⟩,⟨⟨Z465,Z4871,Z465,Z465⟩,⟨(R u88 Z1653 88),(R (R Z6346 u64 64) u128 128),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u113 Z2519 113),(R Z7364 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3458⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5180 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1931 109),Z6852,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2713 113),Z7578,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4332,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R Z1251 u87 87) 88),Z5648,(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,⟨Z2178,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2178,Z2178⟩,Z2982⟩,⟨⟨(R u102 Z292 102),Z4700,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u76 Z1458 76),Z5862,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2323 109),(R (R Z7264 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3191⟩,⟨⟨(R u76 Z593 76),Z4898,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u102 Z1768 102),Z6580,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2553 113),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3553⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z5438,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R u102 Z1989 102),Z6902,(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨Z2769,Z7618,Z2769,Z2769⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4454,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1316,Z5772,Z1316,Z1316⟩,⟨(R u107 Z2228 107),Z7141,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2998⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R Z4759 u78 78),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R u93 Z1515 93),Z6080,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z7309 u16 16),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,(R (R Z3237 u31 31) u47 47)⟩,⟨⟨(R u76 Z617 76),(R Z5117 u78 78),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u107 Z1827 107),(R Z6732 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2616 113),(R (R Z7443 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3639⟩,⟨⟨(R u93 Z1076 93),Z5480,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2043,Z6937,Z2043,Z2043⟩,⟨Z2815,Z7721,Z2815,Z2815⟩,Z3881⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4572,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1342,Z5788,Z1342,Z1342⟩,⟨(R u43 Z2245 43),(R (R Z7172 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u88 Z391 88),Z4831,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u93 Z1547 93),(R Z6258 u16 16),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R Z2486 u128 128),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3373⟩,⟨⟨(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47),(R Z5156 u78 78),(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47)⟩,⟨Z1866,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1866,Z1866⟩,⟨(R u84 Z2664 84),Z7475,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3716⟩,⟨⟨(R u88 Z1123 88),Z5507,(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R Z2072 u38 38),Z6992,(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨Z2846,Z7777,Z2846,Z2846⟩,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4172 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 Z1167 23),Z5636,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2095,(R Z7045 u31 31),Z2095,Z2095⟩,⟨Z2946,(R (R Z7831 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z258,Z4672,Z258,Z258⟩,⟨(R u27 Z1414 27),Z5848,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u45 Z2308 45),(R (R Z7226 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z480 u12 12),Z4885,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1663,(R (R Z6398 u64 64) u128 128),Z1663,Z1663⟩,⟨(R u49 Z2524 49),(R Z7368 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3464⟩,⟨⟨(R Z905 u20 20),(R Z5184 u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u102 Z1975 102),Z6870,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2720 113),Z7593,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4360,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1286 93),Z5652,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2201,(R (R Z7081 u64 64) u128 128),Z2201,Z2201⟩,Z2986⟩,⟨⟨(R u15 Z309 15),Z4708,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u93 Z1495 93),Z5866,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2327 109),Z7281,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3203⟩,⟨⟨(R u76 Z602 76),Z4902,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1772,(R (R Z6597 u64 64) u128 128),Z1772,Z1772⟩,⟨(R u113 Z2557 113),(R (R Z7410 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3582⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z5442,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R u102 Z1993 102),(R Z6919 u16 16),(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨(R u102 Z2774 102),Z7623,(R u102 Z2774 102),(R u102 Z2774 102)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4464,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1320,Z5776,Z1320,Z1320⟩,⟨(R u107 Z2233 107),(R Z7149 u31 31),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨Z360,(R Z4764 u78 78),Z360,Z360⟩,⟨Z1519,Z6134,Z1519,Z1519⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7315 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u45 (R u15 Z631 15) 45),(R Z5122 u78 78),(R u45 (R u15 Z631 15) 45),(R u45 (R u15 Z631 15) 45)⟩,⟨Z1837,(R Z6748 u16 16),Z1837,Z1837⟩,⟨Z2639,Z7451,Z2639,Z2639⟩,Z3680⟩,⟨⟨Z1100,Z5494,Z1100,Z1100⟩,⟨Z2048,(R (R Z6945 u64 64) u128 128),Z2048,Z2048⟩,⟨Z2821,Z7735,Z2821,Z2821⟩,Z3885⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4578,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1346,Z5806,Z1346,Z1346⟩,⟨(R u107 Z2269 107),(R Z7177 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u88 Z395 88),Z4835,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u93 Z1554 93),(R Z6280 u16 16),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u113 Z2507 113),(R Z7348 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3393⟩,⟨⟨(R (R (R u15 (R Z750 u11 11) 15) u31 31) u47 47),(R Z5161 u78 78),(R (R (R u15 (R Z750 u11 11) 15) u31 31) u47 47),(R (R (R u15 (R Z750 u11 11) 15) u31 31) u47 47)⟩,⟨Z1879,Z6788,Z1879,Z1879⟩,⟨Z2671,Z7480,Z2671,Z2671⟩,Z3724⟩,⟨⟨Z1127,Z5611,Z1127,Z1127⟩,⟨(R u102 Z2079 102),Z7003,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7784,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z4048⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32470 ok32470)
