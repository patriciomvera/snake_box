import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s37345 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227925) (lf 140748494700580) (lf 57349)) (node (lf 129205167038635) (lf 1116992771199623222) (lf 129205167038635) (lf 129205167038635)) (node (lf 100344237589254090412032012) (lf 1008908581716361246) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117024664621465828) (lf 1044957719029415956) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 7379382255801213173892) (lf 3408201) (lf 1153025970560024632) (lf 7379382255801213173892)) (node (lf 8929061901273685835922) (lf 1117015865977405536) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8855446076609906933904) (lf 1135019267827138636) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1080995317913796814) (lf 1062972119417978928) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14295408787) (lf 3539321) (lf 14295408787) (lf 14295408787)) (node (lf 855786745484361882) (lf 954868683783176256) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711884953) (lf 1135017069743407176) (lf 16711884953) (lf 16711884953)) (node (lf 139104664576213) (lf 738665108095467528) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1302681) (lf 107214867202072) (lf 1302681) (lf 1302681)) (node (lf 7822338331541218279556) (lf 900822190256619544) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 9298276022413756923988) (lf 1892581) (lf 1892581)) (node (lf 1135045111048913082) (lf 828759092217905164) (lf 1135045111048913082) (lf 1135045111048913082)))) (node (node (node (lf 1335435) (lf 3227941) (lf 1062940778772791334) (lf 1335435)) (node (lf 11879669903) (lf 123157785895008) (lf 11879669903) (lf 11879669903)) (node (lf 43435743043599) (lf 8855337962174994251806) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943819) (lf 1004396186532397094) (lf 16040943819) (lf 16040943819))) (node (node (lf 1207006482449645572) (lf 3539285) (lf 140750642249788) (lf 1207006482449645572)) (node (lf 1499191) (lf 1080947483117223960) (lf 1499191) (lf 1499191)) (node (lf 119311307415701) (lf 1080966177365033014) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107241) (lf 950373882933149752) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3691241495) (lf 107212987195422) (lf 3691241495) (lf 3691241495)) (node (lf 12953575611) (lf 1117004867438575692) (lf 12953575611) (lf 12953575611)) (node (lf 1827019) (lf 1135043458022473848) (lf 1827019) (lf 1827019)) (node (lf 974963) (lf 1153011673687425032) (lf 974963) (lf 974963))) (node (node (lf 1351843) (lf 878301993499017246) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 7822320290746845429784) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 1004403881100640264) (lf 7852597349) (lf 7852597349)) (node (lf 1153060609204256988) (lf 130849266171916) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 11074084997) (lf 3211569) (lf 7010591507102250238000) (lf 11074084997)) (node (lf 16040386703) (lf 954870336271843392) (lf 16040386703) (lf 16040386703)) (node (lf 53331750412361) (lf 9298275992726942973982) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127639725) (lf 140752454991910) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 113810124955787) (lf 3195235) (lf 1153049060707205182) (lf 113810124955787)) (node (lf 105015642841255) (lf 12483657872) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777863) (lf 9298059833138968330294) (lf 1777863) (lf 1777863)) (node (lf 141303419314385) (lf 122609505796156) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 84628054252196339615170568) (lf 105564056191040) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1441187619047669808) (lf 1135043455203901560) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101305045) (lf 8855392024062220468288) (lf 15101305045) (lf 15101305045)) (node (lf 113643491687329514818043960) (lf 7010591485112017682440) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 127005875298439) (lf 107215270019136) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912455598217) (lf 9150539907251877609496) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547845) (lf 116009885581324) (lf 16443547845) (lf 16443547845)) (node (lf 141303419248833) (lf 7674638246268285353998) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13355835527) (lf 3309885) (lf 8781695110963702595632) (lf 13355835527)) (node (lf 16174686353) (lf 1135017070347386952) (lf 16174686353) (lf 16174686353)) (node (lf 123709085573265) (lf 918839888643194944) (lf 123709085573265) (lf 123709085573265)) (node (lf 9298240007367613317292) (lf 1098994318964588586) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14027202705) (lf 3457393) (lf 1153055658985029712) (lf 14027202705)) (node (lf 8120705081) (lf 1008906381753581622) (lf 8120705081) (lf 8120705081)) (node (lf 8120901717) (lf 9298239977124063477814) (lf 8120901717) (lf 8120901717)) (node (lf 9224480056519836713138) (lf 1098994320709419076) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1532059) (lf 131951059927107) (lf 1532059) (lf 1532059)) (node (lf 1613893) (lf 918828892184739864) (lf 1613893) (lf 1613893)) (node (lf 193520556802136) (lf 9150512912042392404040) (lf 193520556802136) (lf 193520556802136)) (node (lf 9445854497302812360920) (lf 9002947931467330224136) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 7046897701) (lf 107214867447862) (lf 7046897701) (lf 7046897701)) (node (lf 5167996939) (lf 1116987276192055326) (lf 5167996939) (lf 5167996939)) (node (lf 9076870068535266164902) (lf 17181597708) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3318163) (lf 140747420958740) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286727) (lf 3375385) (lf 1153035864822644772) (lf 286727)) (node (lf 8633913990596238000266) (lf 1135014320695902262) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130306155323589) (lf 7379562407478526738462) (lf 130306155323589) (lf 130306155323589)) (node (lf 1117024664621449416) (lf 1004399484933111844) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 900803498022609028) (lf 3375437) (lf 1153029269094957112) (lf 900803498022609028)) (node (lf 12013838485) (lf 1135039060579942512) (lf 12013838485) (lf 12013838485)) (node (lf 942163) (lf 1135023665873649748) (lf 942163) (lf 942163)) (node (lf 62129856946225) (lf 1099000916437008432) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10268876933) (lf 3391869) (lf 10268876933) (lf 10268876933)) (node (lf 1126002723126591642) (lf 1135012668878323776) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 761883) (lf 1008919578711687246) (lf 761883) (lf 761883)) (node (lf 139104933028053) (lf 828737101985054728) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12953313433) (lf 954852741401444376) (lf 12953313433) (lf 12953313433)) (node (lf 1630279) (lf 1008908581313708056) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 9298276037806919712880) (lf 1876131) (lf 1876131)) (node (lf 14020088513050675347516) (lf 1062946276330831884) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1089541) (lf 3162407) (lf 1153049059096592422) (lf 1089541)) (node (lf 16040468647) (lf 131954483085424) (lf 16040468647) (lf 16040468647)) (node (lf 12322920481182758518798) (lf 8265060166213724373022) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1941613) (lf 1004400584578973734) (lf 1941613) (lf 1941613))) (node (node (lf 43432789794823) (lf 3539287) (lf 140751447654460) (lf 43432789794823)) (node (lf 34638307680295) (lf 819742003264143390) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002018649834406036) (lf 7527136373262611120182) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419363561) (lf 1062965522885083192) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671546515) (lf 89620802043934) (lf 10671546515) (lf 10671546515)) (node (lf 12819325111) (lf 1080977169931173966) (lf 12819325111) (lf 12819325111)) (node (lf 2056403) (lf 8265042170506912530496) (lf 2056403) (lf 2056403)) (node (lf 16712130803) (lf 8560036922513145774088) (lf 16712130803) (lf 16712130803))) (node (node (lf 1351717) (lf 107214867251230) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 9298059816646293913624) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693637) (lf 950367282642059272) (lf 7315693637) (lf 7315693637)) (node (lf 210014909087806) (lf 140750642249740) (lf 210014909087806) (lf 210014909087806)))) (node (node (node (lf 13221798021) (lf 3162419) (lf 1153022671488221232) (lf 13221798021)) (node (lf 1071953479747289230) (lf 1008913531800387648) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 62127843418185) (lf 954863188104085558) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057823917) (lf 950360687853895722) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13892706439) (lf 3228009) (lf 1153035866970128452) (lf 13892706439)) (node (lf 9076653869361651925142) (lf 113261241565262) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023635) (lf 7822347328837284118582) (lf 2023635) (lf 2023635)) (node (lf 9445818464107210014928) (lf 129757338239036) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10268893321) (lf 109960827043907) (lf 10268893321) (lf 10268893321)) (node (lf 12953526449) (lf 7084261376612771282968) (lf 12953526449) (lf 12953526449)) (node (lf 14832804045) (lf 9150593972437638709312) (lf 14832804045) (lf 14832804045)) (node (lf 141303956300009) (lf 8707691939896383438856) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 2617548809) (lf 112163273670732) (lf 2617548809) (lf 2617548809)) (node (lf 128107668971721) (lf 9298167903037351002136) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449944167) (lf 116010825220108) (lf 7449944167) (lf 7449944167)) (node (lf 1157563658807279808) (lf 1062927584633257998) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 1122313) (lf 3408193) (lf 1153052358302613552) (lf 1122313)) (node (lf 1466419) (lf 1080976073842098252) (lf 1466419) (lf 1466419)) (node (lf 114912724066449) (lf 1116998272247857216) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856897103) (lf 1004400585250062384) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10134659219) (lf 3506547) (lf 1153052362060709992) (lf 10134659219)) (node (lf 12416639129) (lf 105565599694912) (lf 12416639129) (lf 12416639129)) (node (lf 6510288921) (lf 927847088837476416) (lf 6510288921) (lf 6510288921)) (node (lf 68727329415253) (lf 1062977069569114216) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12550627475) (lf 136352529252472) (lf 12550627475) (lf 12550627475)) (node (lf 97926090784102505085681668) (lf 1135001674298916888) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17248821457) (lf 9298167929425630068808) (lf 17248821457) (lf 17248821457)) (node (lf 9445854497302006923448) (lf 1153051256106614792) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 7046832137) (lf 878307492667850806) (lf 7046832137) (lf 7046832137)) (node (lf 13758980235) (lf 7379517371482252951582) (lf 13758980235) (lf 13758980235)) (node (lf 8121098345) (lf 950352989393338382) (lf 8121098345) (lf 8121098345)) (node (lf 3227913) (lf 8560036937906308562980) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490073) (lf 1153014974235623462) (lf 77978150488493595035746308)) (node (lf 130304007577765) (lf 107215270133824) (lf 130304007577765) (lf 130304007577765)) (node (lf 990906280989769924) (lf 8265006123018195828766) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7449960491) (lf 1004407181514620964) (lf 7449960491) (lf 7449960491))) (node (node (lf 2885787659) (lf 3440975) (lf 1153051259327840312) (lf 2885787659)) (node (lf 16443187365) (lf 819738704729260056) (lf 16443187365) (lf 16443187365)) (node (lf 1990867) (lf 1117024660526923888) (lf 1990867) (lf 1990867)) (node (lf 62129722695761) (lf 1004403883919212594) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1745045) (lf 3359103) (lf 1745045) (lf 1745045)) (node (lf 21207416893) (lf 1008916277358231624) (lf 21207416893) (lf 21207416893)) (node (lf 614427) (lf 1080980471284629588) (lf 614427) (lf 614427)) (node (lf 139104664461525) (lf 7674485120582419595272) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1581201) (lf 1080971123154092056) (lf 1581201) (lf 1581201)) (node (lf 5302181895) (lf 7527136356769936703512) (lf 5302181895) (lf 5302181895)) (node (lf 1990891) (lf 1004392885984198664) (lf 1990891) (lf 1990891)) (node (lf 141304224768237) (lf 855785088431357964) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 1153018273038991402) (lf 4630585349)) (node (lf 12819194023) (lf 138550948364323) (lf 12819194023) (lf 12819194023)) (node (lf 8191291231262545068174) (lf 8265069173412979130398) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68726792429645) (lf 122606687060006) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 9961593097067773902854) (lf 3375457) (lf 1071986461069115452) (lf 9961593097067773902854)) (node (lf 93696104730989123407757334) (lf 918821195066474526) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 974937) (lf 8855301946572114755638) (lf 974937) (lf 974937)) (node (lf 141303419363505) (lf 1098994319904112696) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12282159239) (lf 13087637648) (lf 12282159239) (lf 12282159239)) (node (lf 864796144299327646) (lf 1080980468466057300) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 2056347) (lf 7822338327135587500096) (lf 2056347) (lf 2056347)) (node (lf 16577781943) (lf 1153014972222357512) (lf 16577781943) (lf 16577781943))) (node (node (lf 15369347237) (lf 927848736225869854) (lf 15369347237) (lf 15369347237)) (node (lf 99135754527527676485877768) (lf 9298077831044803428376) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6778560549) (lf 1062965519663857672) (lf 6778560549) (lf 6778560549)) (node (lf 141304224751841) (lf 140753326931980) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 2617319431) (lf 3309875) (lf 8707746005082144538672) (lf 2617319431)) (node (lf 1450033) (lf 1135014321366990912) (lf 1450033) (lf 1450033)) (node (lf 114912858317001) (lf 1135007173199233078) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104127590573) (lf 950363986388828202) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 97316511015049) (lf 3260781) (lf 1153052359644790852) (lf 97316511015049)) (node (lf 1515577) (lf 136350985748600) (lf 1515577) (lf 1515577)) (node (lf 1826967) (lf 8265096208204882935862) (lf 1826967) (lf 1826967)) (node (lf 9445818464106941382832) (lf 17181696060) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14563877001) (lf 113259361976387) (lf 14563877001) (lf 14563877001)) (node (lf 1153027620231119024) (lf 8264852997332330070040) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1810637) (lf 9298276011418640646208) (lf 1810637) (lf 1810637)) (node (lf 141303956283609) (lf 140746615652360) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 7046832167) (lf 123156846370912) (lf 7046832167) (lf 7046832167)) (node (lf 7969930299079227113608) (lf 819749700785061918) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040927463) (lf 116011227922444) (lf 16040927463) (lf 16040927463)) (node (lf 3187075) (lf 1153029266276384782) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4899151881) (lf 3522881) (lf 855785088431390776) (lf 4899151881)) (node (lf 1378164161560985618) (lf 1008919579315667022) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 132506252353737) (lf 1008916279237279816) (lf 132506252353737) (lf 132506252353737)) (node (lf 13503521126143666995278) (lf 122607358148656) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1220629) (lf 3277173) (lf 1220629) (lf 1220629)) (node (lf 12953526425) (lf 116560715972692) (lf 12953526425) (lf 12953526425)) (node (lf 15101272277) (lf 1116998273187381312) (lf 15101272277) (lf 15101272277)) (node (lf 68727329300565) (lf 1099005867393450088) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14765211796) (lf 878288798956634136) (lf 14765211796) (lf 14765211796)) (node (lf 117111747322053) (lf 7527091320773662916632) (lf 117111747322053) (lf 117111747322053)) (node (lf 942181) (lf 9150593979034708475980) (lf 942181) (lf 942181)) (node (lf 8389615731) (lf 792714901499052044) (lf 8389615731) (lf 8389615731))) (node (node (lf 163834346430498) (lf 954870335600754742) (lf 163834346430498) (lf 163834346430498)) (node (lf 1679437) (lf 8855256897381701435422) (lf 1679437) (lf 1679437)) (node (lf 136905372803303) (lf 1004403881503293454) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260685) (lf 7674638258362913259556) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 1153018272770555942) (lf 1597573)) (node (lf 129753983303844) (lf 112163273785420) (lf 129753983303844) (lf 129753983303844)) (node (lf 1062970472298815684) (lf 7527172388865490616350) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16846266603) (lf 1071979317867429924) (lf 16846266603) (lf 16846266603))) (node (node (lf 147335430619140) (lf 3391829) (lf 140750239547452) (lf 147335430619140)) (node (lf 134152768077988) (lf 918817896531591192) (lf 134152768077988) (lf 134152768077988)) (node (lf 102762974726248130400632900) (lf 918836590779400246) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510992464) (lf 122607895019576) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1677910023) (lf 3473791) (lf 1677910023) (lf 1677910023)) (node (lf 4362592311) (lf 927853683088670796) (lf 4362592311) (lf 4362592311)) (node (lf 1810643) (lf 1117015865373425760) (lf 1810643) (lf 1810643)) (node (lf 9298276040563618513108) (lf 6789140484234552836104) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 303139) (lf 107213927727134) (lf 303139) (lf 303139)) (node (lf 15503843527) (lf 9150449835259330035736) (lf 15503843527) (lf 15503843527)) (node (lf 1597603) (lf 950356287525617672) (lf 1597603) (lf 1597603)) (node (lf 1153060609606975724) (lf 1071957873766367244) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 2483200005) (lf 3244331) (lf 7674728333653995716650) (lf 2483200005)) (node (lf 16040583339) (lf 900827140743299136) (lf 16040583339) (lf 16040583339)) (node (lf 1712209) (lf 9150593953745941037086) (lf 1712209) (lf 1712209)) (node (lf 13429788191944845590604) (lf 1062965521677123622) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 113809185431687) (lf 3490145) (lf 140753863868476) (lf 113809185431687)) (node (lf 135802102669491) (lf 1080950781652107294) (lf 135802102669491) (lf 135802102669491)) (node (lf 974871) (lf 7600959378354602573878) (lf 974871) (lf 974871)) (node (lf 132507057856689) (lf 122608297689148) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 31337759285257) (lf 12483584144) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738356228145) (lf 1117015862554853472) (lf 35738356228145) (lf 35738356228145)) (node (lf 8389402717) (lf 7822347334334842257472) (lf 8389402717) (lf 8389402717)) (node (lf 66528306077753) (lf 8560081958509419560968) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10847144912192639614982) (lf 1116999920575774750) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107132035271) (lf 9150512885654113337368) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241445) (lf 140752454746120) (lf 15638241445) (lf 15638241445)) (node (lf 141304224555201) (lf 6493992582353198022670) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11208302727) (lf 3522871) (lf 8781587024572645507120) (lf 11208302727)) (node (lf 11879686289) (lf 954873085252239432) (lf 11879686289) (lf 11879686289)) (node (lf 123709085573321) (lf 123157785968736) (lf 123709085573321) (lf 123709085573321)) (node (lf 9298240007368016167084) (lf 1044957720505810986) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 114910844559503) (lf 3211631) (lf 1153049061915164752) (lf 114910844559503)) (node (lf 3825655833) (lf 900819990696493110) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002143725928598) (lf 8855446061760190873654) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 7852679219) (lf 140752455188542) (lf 7852679219) (lf 7852679219))) (node (node (lf 2080595979) (lf 116561319952468) (lf 2080595979) (lf 2080595979)) (node (lf 614467) (lf 819749700382408728) (lf 614467) (lf 614467)) (node (lf 1826975) (lf 9150503904843137646664) (lf 1826975) (lf 1826975)) (node (lf 141303956185305) (lf 1153029265873731592) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3825606693) (lf 138550008840227) (lf 3825606693) (lf 3825606693)) (node (lf 8560262142083443753096) (lf 927836091842150430) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911047) (lf 127557509644300) (lf 16040911047) (lf 16040911047)) (node (lf 3252619) (lf 7674638249566820237332) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110510650499205) (lf 3227973) (lf 8560145035292481929272) (lf 110510650499205)) (node (lf 12550824083) (lf 1008922877850550356) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609906966728) (lf 927853684967718988) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175194343) (lf 950373882396278832) (lf 16175194343) (lf 16175194343))) (node (node (lf 1243039678052057092) (lf 3408249) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1116998273120780440) (lf 138550948528252) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101272265) (lf 954873084648259656) (lf 15101272265) (lf 15101272265)) (node (lf 13724936103172250566740) (lf 140753327874156) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1288063580369010710) (lf 878301993096364056) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 117111478853765) (lf 8855256894083166552088) (lf 117111478853765) (lf 117111478853765)) (node (lf 843843) (lf 8855446078252865290324) (lf 843843) (lf 843843)) (node (lf 16980599019) (lf 140748628738060) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550774955) (lf 1008913531129298998) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 900822190659272734) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388489) (lf 1004392886789505044) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211535) (lf 1153018272636338212) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 90117) (lf 3277077) (lf 8560226089090658467876) (lf 90117)) (node (lf 129204227498123) (lf 1116999922186387510) (lf 129204227498123) (lf 129204227498123)) (node (lf 100344827939109294114947084) (lf 1080966175754420254) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080992019110461640) (lf 1004393987374891044) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 900799099506311300) (lf 3424585) (lf 7674728341350577111096) (lf 900799099506311300)) (node (lf 12416606373) (lf 1135030262339436640) (lf 12416606373) (lf 12416606373)) (node (lf 8855446076609772716176) (lf 1008919577772163150) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1974385) (lf 1071972721602969648) (lf 1974385) (lf 1974385))) (node (node (lf 10268876933) (lf 3187075) (lf 10268876933) (lf 10268876933)) (node (lf 1126004372998078634) (lf 1008911879311720512) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9150593986187708924056) (lf 954875283671515212) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16980549875) (lf 747672307484426248) (lf 16980549875) (lf 16980549875))) (node (node (lf 1302673) (lf 878307490654584856) (lf 1302673) (lf 1302673)) (node (lf 8412634141899923931268) (lf 918836588766134296) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 9150666047623862812768) (lf 1925349) (lf 1925349)) (node (lf 2072701) (lf 882802288551657484) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597579) (lf 3260709) (lf 140748628918310) (lf 1597579)) (node (lf 16040468651) (lf 123158390063200) (lf 16040468651) (lf 16040468651)) (node (lf 12322920481182758551622) (lf 9150485867354883948574) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040943787) (lf 950356289538883622) (lf 16040943787) (lf 16040943787))) (node (node (lf 147339658502148) (lf 3359063) (lf 1044949469739221052) (lf 147339658502148)) (node (lf 34638441930803) (lf 1116976280136253464) (lf 34638441930803) (lf 34638441930803)) (node (lf 134704470204565) (lf 1116994974384062518) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363565) (lf 1004417078461595704) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671562903) (lf 89620399390744) (lf 10671562903) (lf 10671562903)) (node (lf 106115691405471) (lf 1135019265948090444) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056415) (lf 7527172407557188288576) (lf 2056415) (lf 2056415)) (node (lf 7986896951) (lf 6494001586253917896712) (lf 7986896951) (lf 7986896951))) (node (node (lf 1368227) (lf 102265184870430) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 8265042148516679974936) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258181) (lf 116007604027400) (lf 7047258181) (lf 7047258181)) (node (lf 7986864191) (lf 17180360716) (lf 7986864191) (lf 7986864191)))) (node (node (node (lf 13221568645) (lf 3244337) (lf 7231952435987167510576) (lf 13221568645)) (node (lf 16040583311) (lf 1008911876090232867) (lf 16040583311) (lf 16040583311)) (node (lf 62127843434569) (lf 102266796605494) (lf 62127843434569) (lf 62127843434569)) (node (lf 130307900154029) (lf 950356289807319082) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13892706443) (lf 3228003) (lf 1153052359242137662) (lf 13892706443)) (node (lf 100617327796375) (lf 105564660170816) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023641) (lf 7822338321638029361206) (lf 2023641) (lf 2023641)) (node (lf 141303419314353) (lf 127557509644348) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10330573028832560988168) (lf 105562780491840) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1441187618913452080) (lf 774706007527112728) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15101305037) (lf 9150539929242110165056) (lf 15101305037) (lf 15101305037)) (node (lf 13872496543862660726840) (lf 7231952413996934955016) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1035927981061849222) (lf 109962706837576) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668906181) (lf 9298113859841822457880) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547813) (lf 116010288283660) (lf 16443547813) (lf 16443547813)) (node (lf 1157563659344281824) (lf 8560081961807954444302) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 11208417415) (lf 3326269) (lf 1153049059767681072) (lf 11208417415)) (node (lf 132504104607917) (lf 927853686511222860) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178595473) (lf 954868685662224448) (lf 132505178595473) (lf 132505178595473)) (node (lf 1957999) (lf 1099000916034355242) (lf 1957999) (lf 1957999))) (node (node (lf 936845489248256136) (lf 3482023) (lf 8781713156148537688168) (lf 936845489248256136)) (node (lf 66524816023577) (lf 1080963975791640630) (lf 66524816023577) (lf 66524816023577)) (node (lf 5973385241) (lf 9298276005921082507318) (lf 5973385241) (lf 5973385241)) (node (lf 2007157) (lf 140751649931332) (lf 2007157) (lf 2007157))) (node (node (lf 10671579283) (lf 131954482741360) (lf 10671579283) (lf 10671579283)) (node (lf 46734412161093) (lf 954857689203769368) (lf 46734412161093) (lf 46734412161093)) (node (lf 193520556802128) (lf 9298086864632337252424) (lf 193520556802128) (lf 193520556802128)) (node (lf 9445854497302812360888) (lf 1153035862943596552) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7046733833) (lf 864791188308672547) (lf 7046733833) (lf 7046733833)) (node (lf 7181295691) (lf 1135001674701570078) (lf 7181295691) (lf 7181295691)) (node (lf 1908841) (lf 17181696012) (lf 1908841) (lf 1908841)) (node (lf 3326211) (lf 1153051256911921172) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548871) (lf 3408153) (lf 8781713118765142343716) (lf 548871)) (node (lf 97318390292645) (lf 105565599039523) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960662733) (lf 7527136360068471586846) (lf 130306960662733) (lf 130306960662733)) (node (lf 1925227) (lf 1004400584444756004) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 3391821) (lf 8707800052675719594040) (lf 1138699)) (node (lf 16443138213) (lf 1135043458626453624) (lf 16443138213) (lf 16443138213)) (node (lf 679955) (lf 1080987067414872160) (lf 679955) (lf 679955)) (node (lf 62129856913489) (lf 140751649767472) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14295441557) (lf 3416479) (lf 14295441557) (lf 14295441557)) (node (lf 9224227823600260169882) (lf 918844284810657864) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 680011) (lf 1080977172749746254) (lf 680011) (lf 680011)) (node (lf 16980582645) (lf 936823494652559368) (lf 16980582645) (lf 16980582645))) (node (node (lf 1253521) (lf 954870333587488792) (lf 1253521) (lf 1253521)) (node (lf 5302198343) (lf 1080966175351767064) (lf 5302198343) (lf 5302198343)) (node (lf 1925351) (lf 116007603634184) (lf 1925351) (lf 1925351)) (node (lf 14020088513050675216444) (lf 1071953475719790604) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 872488965) (lf 3211559) (lf 1153051258119880742) (lf 872488965)) (node (lf 12819243151) (lf 136351925076003) (lf 12819243151) (lf 12819243151)) (node (lf 12322920480632667160590) (lf 8855355976573503766558) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 68726792478797) (lf 950360687585460262) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1215988393071165446) (lf 3359067) (lf 1062977062656868412) (lf 1215988393071165446)) (node (lf 93694038668630720082395158) (lf 102265185763358) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9002984002601856041108) (lf 7600923349557583544374) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192074449) (lf 1062972119954849848) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12282159251) (lf 86871082819614) (lf 12282159251) (lf 12282159251)) (node (lf 105015911309471) (lf 1117005966950203470) (lf 105015911309471) (lf 105015911309471)) (node (lf 1728667) (lf 8855337980866691924032) (lf 1728667) (lf 1728667)) (node (lf 16712130791) (lf 1153012773199069192) (lf 16712130791) (lf 16712130791))) (node (node (lf 6778298373) (lf 878307491057238046) (lf 6778298373) (lf 6778298373)) (node (lf 57729796874249) (lf 7822338305145354944536) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693605) (lf 950373879711924232) (lf 7315693605) (lf 7315693605)) (node (lf 210014640652350) (lf 140751447654412) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 882795696851320965) (lf 3195187) (lf 1062946276330930224) (lf 882795696851320965)) (node (lf 1071961176731369614) (lf 1080971125838446656) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62128917192781) (lf 1008906383632629814) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091597) (lf 1004403883382341674) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13892837519) (lf 3309929) (lf 9003056050843736145988) (lf 13892837519)) (node (lf 9076626847213796245654) (lf 116559776448596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728663) (lf 8265069186607118663734) (lf 1728663) (lf 1728663)) (node (lf 9445818464107210014896) (lf 130856849883196) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10268876937) (lf 109964250185800) (lf 10268876937) (lf 10268876937)) (node (lf 141300197695665) (lf 7379409281792660979736) (lf 141300197695665) (lf 141300197695665)) (node (lf 16980353237) (lf 9298167925027583557696) (lf 16980353237) (lf 16980353237)) (node (lf 141303956299961) (lf 1153022668803866632) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 7046750245) (lf 113262785298510) (lf 7046750245) (lf 7046750245)) (node (lf 128107132035209) (lf 9150666008041444212760) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274535) (lf 122607894986764) (lf 7047274535) (lf 7047274535)) (node (lf 1157561459784024256) (lf 140747018305550) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1677795335) (lf 3440961) (lf 1153055656837546032) (lf 1677795335)) (node (lf 1378131176212152338) (lf 1117004870861127756) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 132506252353741) (lf 1135012670757371968) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584211023) (lf 950360688256548912) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013707411) (lf 3178869) (lf 1153055660595642472) (lf 12013707411)) (node (lf 16711622839) (lf 109963646206024) (lf 16711622839) (lf 16711622839)) (node (lf 8120901705) (lf 954868686601748544) (lf 8120901705) (lf 8120901705)) (node (lf 68727597867109) (lf 1062977070374420584) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12550627467) (lf 138549405024380) (lf 12550627467) (lf 12550627467)) (node (lf 97926681079912863791333380) (lf 837769596450029592) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9445746397716005191888) (lf 8855365009061525962828) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 9445854496202495295672) (lf 1153052355618258952) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 7046897673) (lf 900827140072210486) (lf 7046897673) (lf 7046897673)) (node (lf 15772278987) (lf 7527091324072197799966) (lf 15772278987) (lf 15772278987)) (node (lf 7584161865) (lf 950356287928270862) (lf 7584161865) (lf 7584161865)) (node (lf 3178765) (lf 1153012775078117412) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1106053) (lf 3522841) (lf 6789194543922755797030) (lf 1106053)) (node (lf 96768634470564) (lf 109963645616163) (lf 96768634470564) (lf 96768634470564)) (node (lf 1062963875027697860) (lf 8855301933377975222302) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8255266859) (lf 1004410480049553444) (lf 8255266859) (lf 8255266859))) (node (node (lf 2885804043) (lf 3457359) (lf 1153052358839484472) (lf 2885804043)) (node (lf 16443187349) (lf 102264783110168) (lf 16443187349) (lf 16443187349)) (node (lf 1728659) (lf 1135043457082949752) (lf 1728659) (lf 1728659)) (node (lf 62129722695729) (lf 950367285460631602) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14295408773) (lf 3383707) (lf 14295408773) (lf 14295408773)) (node (lf 173731159212093) (lf 1080973871396290632) (lf 173731159212093) (lf 173731159212093)) (node (lf 1007643) (lf 1117009268303659092) (lf 1007643) (lf 1007643)) (node (lf 16980549861) (lf 7674512142180183867400) (lf 16980549861) (lf 16980549861))) (node (node (lf 1843345) (lf 1116999920173121560) (lf 1843345) (lf 1843345)) (node (lf 13893181639) (lf 7822284261949826400280) (lf 13893181639) (lf 13893181639)) (node (lf 1925315) (lf 950350789967396872) (lf 1925315) (lf 1925315)) (node (lf 141304224719085) (lf 882806686598234124) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 1153022671085568042) (lf 1409392645)) (node (lf 11476983951) (lf 138550948364355) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092566125297806) (lf 8265096195010743402526) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110016824881924623630630988) (lf 1004407181648838694) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9731956875) (lf 3408225) (lf 1099008059235991612) (lf 9731956875)) (node (lf 93696104730988573316399126) (lf 927828394321231902) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 729111) (lf 9150449851752004452406) (lf 729111) (lf 729111)) (node (lf 132507191877809) (lf 1099000916973879352) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6715326495144419672198) (lf 100065222246435) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1581121) (lf 1117009265485086804) (lf 1581121) (lf 1581121)) (node (lf 9224371956932425629850) (lf 8265060184905422045248) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1117028513516142774) (lf 6789194527430081380360) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1026915284114751620) (lf 954870333990141982) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485861384) (lf 7822347312344609701912) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906709733) (lf 1071972718918615048) (lf 15906709733) (lf 15906709733)) (node (lf 141304224751809) (lf 140753461166092) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 2617368583) (lf 3359031) (lf 1153029268558086192) (lf 2617368583)) (node (lf 7583834161) (lf 918844280247222307) (lf 7583834161) (lf 7583834161)) (node (lf 123709085573325) (lf 105565599924288) (lf 123709085573325) (lf 123709085573325)) (node (lf 130307497500845) (lf 950367284923760682) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 114908697059465) (lf 3309933) (lf 1153055658179723332) (lf 114908697059465)) (node (lf 4362543159) (lf 138550009004156) (lf 4362543159) (lf 4362543159)) (node (lf 2023623) (lf 8855392018564662329398) (lf 2023623) (lf 2023623)) (node (lf 9445818463007429755056) (lf 1004417078864248894) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7969822186296669536392) (lf 113262785069134) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1597507) (lf 8855148807692109463576) (lf 1597507) (lf 1597507)) (node (lf 2072797) (lf 7600977402648716738632) (lf 2072797) (lf 2072797)) (node (lf 141303956283577) (lf 7674701293364533772296) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3825524745) (lf 123158389948512) (lf 3825524745) (lf 3825524745)) (node (lf 8560226109437932765320) (lf 102266125402142) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577798375) (lf 122608297689100) (lf 16577798375) (lf 16577798375)) (node (lf 3195139) (lf 1153035863346249742) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740205143286557491204) (lf 3547567) (lf 1062950674377441336) (lf 9740205143286557491204)) (node (lf 12550856883) (lf 1080977173353726030) (lf 12550856883) (lf 12550856883)) (node (lf 123709085524113) (lf 1080973873275338824) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192090831) (lf 1004407182319927344) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46730922074131) (lf 3342709) (lf 46730922074131) (lf 46730922074131)) (node (lf 16711688377) (lf 123157785739360) (lf 16711688377) (lf 16711688377)) (node (lf 14564368585) (lf 1135012671696896064) (lf 14564368585) (lf 14564368585)) (node (lf 13724936103172250681444) (lf 140753059438696) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1302559) (lf 94568939978776) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 7600878297068635340824) (lf 125907840344261) (lf 125907840344261)) (node (lf 827427) (lf 9298167931624653324364) (lf 827427) (lf 827427)) (node (lf 1007731) (lf 882786895388639244) (lf 1007731) (lf 1007731))) (node (node (lf 1342130965958639626) (lf 1008906378532012067) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 59928551710789) (lf 9150404802561591132190) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789404873) (lf 122605076447246) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293453) (lf 8560081973902582349860) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 7010591501604692099110) (lf 1138823)) (node (lf 129754184655012) (lf 113262785413198) (lf 129754184655012) (lf 129754184655012)) (node (lf 1695823) (lf 7600959365160463040542) (lf 1695823) (lf 1695823)) (node (lf 15906726091) (lf 1099000915631702052) (lf 15906726091) (lf 15906726091))) (node (node (lf 1207006482449645572) (lf 3424597) (lf 936856480001851452) (lf 1207006482449645572)) (node (lf 134152768077972) (lf 927825095786348568) (lf 134152768077972) (lf 134152768077972)) (node (lf 102762089264516544363790356) (lf 927843790034157622) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510992432) (lf 1004407182856798264) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3691192343) (lf 3506559) (lf 3691192343) (lf 3691192343)) (node (lf 4362592287) (lf 954875280852942924) (lf 4362592287) (lf 4362592287)) (node (lf 1810635) (lf 1135030263882940512) (lf 1810635) (lf 1810635)) (node (lf 2023543) (lf 7674584199774221926408) (lf 2023543) (lf 2023543))) (node (node (lf 319523) (lf 819741997224189982) (lf 319523) (lf 319523)) (node (lf 13893165191) (lf 9298023787849274884120) (lf 13893165191) (lf 13893165191)) (node (lf 8929278100447367282850) (lf 1004399483054063624) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1153060609606975708) (lf 140749836845068) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 4630683653) (lf 3260715) (lf 1153035865225297962) (lf 4630683653)) (node (lf 16040419471) (lf 918841539252813888) (lf 16040419471) (lf 16040419471)) (node (lf 44535523156041) (lf 9298167906335885885470) (lf 44535523156041) (lf 44535523156041)) (node (lf 13429788193594314358860) (lf 1062972118746890278) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 113810124972175) (lf 3514795) (lf 1153029269497610302) (lf 113810124972175)) (node (lf 105015777091751) (lf 1116979578671136798) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104419557378146326) (lf 7822320307239519846454) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 141303419347153) (lf 116011630624828) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10330428896601853558792) (lf 12483428419) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738222010417) (lf 1135030261064368224) (lf 35738222010417) (lf 35738222010417)) (node (lf 6241820749) (lf 8265069192104676802624) (lf 6241820749) (lf 6241820749)) (node (lf 13872496543863466164312) (lf 8781442887394336833544) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12282290311) (lf 1134996726899245086) (lf 12282290311) (lf 12282290311)) (node (lf 114912455614601) (lf 9298086838244058185752) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443613413) (lf 122606552645644) (lf 16443613413) (lf 16443613413)) (node (lf 141303956250849) (lf 6494001589552452780046) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 13355786375) (lf 3178813) (lf 9002947953457562779696) (lf 13355786375)) (node (lf 16174686381) (lf 1008916278633300040) (lf 16174686381) (lf 16174686381)) (node (lf 132505178595529) (lf 131953878990960) (lf 132505178595529) (lf 132505178595529)) (node (lf 8855504637150434525356) (lf 1062965521945559082) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11879456905) (lf 3285391) (lf 8781713142954398154832) (lf 11879456905)) (node (lf 8120639543) (lf 918834389206007862) (lf 8120639543) (lf 8120639543)) (node (lf 1777753) (lf 9150593966940080570422) (lf 1777753) (lf 1777753)) (node (lf 111830139851395719213236274) (lf 950373883738456132) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1302683) (lf 123154966773795) (lf 1302683) (lf 1302683)) (node (lf 1614019) (lf 102266125352984) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 7822347338732888768584) (lf 1843297) (lf 1843297)) (node (lf 141303956185273) (lf 8560226073697495678984) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3288637449) (lf 138550008840259) (lf 3288637449) (lf 3288637449)) (node (lf 1663051) (lf 954857689606422558) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 127558314950668) (lf 16040911015) (lf 16040911015)) (node (lf 3260675) (lf 1153018271562596372) (lf 3260675) (lf 3260675)))) (node (node (node (lf 110511187370117) (lf 3260741) (lf 8707718987882426777656) (lf 110511187370117)) (node (lf 16308986035) (lf 1080980471888609364) (lf 16308986035) (lf 16308986035)) (node (lf 8265082710607389065360) (lf 954875282731991116) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175194319) (lf 1004417077924724784) (lf 16175194319) (lf 16175194319))) (node (node (lf 1243039678253408260) (lf 3424633) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 105015911276715) (lf 900825488254632000) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711950553) (lf 1008916280176803912) (lf 16711950553) (lf 16711950553)) (node (lf 139104933028083) (lf 140753462091886) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1288063580369010702) (lf 102264782217240) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 125908377247941) (lf 9150404799263056248856) (lf 125908377247941) (lf 125908377247941)) (node (lf 942187) (lf 9150593983432754987092) (lf 942187) (lf 942187)) (node (lf 16980598971) (lf 792726996127137804) (lf 16980598971) (lf 16980598971))) (node (node (lf 11611234443) (lf 1080963973643681827) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162573) (lf 918836589168787486) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835899593) (lf 1004393986301149204) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293455) (lf 8560118002699601379364) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 155653) (lf 3293461) (lf 8707800041680603316260) (lf 155653)) (node (lf 12550758539) (lf 1135007169977434147) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323595) (lf 1116994972773449758) (lf 130306155323595) (lf 130306155323595)) (node (lf 1117020816129425608) (lf 950352990869733412) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 900803497552822404) (lf 3457353) (lf 8707746009480191049784) (lf 900803497552822404)) (node (lf 12416606357) (lf 1135030264486920288) (lf 12416606357) (lf 12416606357)) (node (lf 696403) (lf 1008922876307046484) (lf 696403) (lf 696403)) (node (lf 62129856946281) (lf 1071979318672736304) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1253525) (lf 3219847) (lf 1253525) (lf 1253525)) (node (lf 1126004372998078618) (lf 1080969473349779520) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 761931) (lf 1008918479200059468) (lf 761931) (lf 761931)) (node (lf 16443662549) (lf 792708304429219848) (lf 16443662549) (lf 16443662549))) (node (node (lf 1581215) (lf 900827138058944536) (lf 1581215) (lf 1581215)) (node (lf 8412670170696942895236) (lf 927843788020891672) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 9298240000213807661152) (lf 1990885) (lf 1990885)) (node (lf 68727329366077) (lf 936845484885409804) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1597587) (lf 3309861) (lf 8560226090190170095654) (lf 1597587)) (node (lf 12819243175) (lf 131953878499363) (lf 12819243175) (lf 12819243175)) (node (lf 12322785372643846045710) (lf 9298059819944828796958) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 15772246187) (lf 1004399485067329574) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 3424599) (lf 1062963868517138492) (lf 1171471)) (node (lf 31339772796967) (lf 1134990678645768216) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406084) (lf 1135009372893577270) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107217) (lf 1044951124375568440) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10268893319) (lf 83572547936280) (lf 10268893319) (lf 10268893319)) (node (lf 12953575607) (lf 954876380364570702) (lf 12953575607) (lf 12953575607)) (node (lf 1826971) (lf 7600959383852160712768) (lf 1826971) (lf 1826971)) (node (lf 974951) (lf 6789149491433807593480) (lf 974951) (lf 974951))) (node (node (lf 1400995) (lf 102265521422366) (lf 1400995) (lf 1400995)) (node (lf 57729796874309) (lf 8855337958876459368472) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258149) (lf 122604673794056) (lf 7047258149) (lf 7047258149)) (node (lf 210014909153390) (lf 140750239547404) (lf 210014909153390) (lf 210014909153390)))) (node (node (node (lf 11074183301) (lf 3260721) (lf 7674674293757002055728) (lf 11074183301)) (node (lf 855780697633505422) (lf 1008911880586788928) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 62128917192783) (lf 864791195556511798) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091621) (lf 1004399485335765034) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10671480967) (lf 3309923) (lf 1153055657777070142) (lf 10671480967)) (node (lf 7010591510958326464662) (lf 109962706681928) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777815) (lf 8265060179407863906358) (lf 1777815) (lf 1777815)) (node (lf 132506789224625) (lf 127558314950716) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10330573028832560971784) (lf 107215269789760) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953575609) (lf 6715326495137909162008) (lf 12953575609) (lf 12953575609)) (node (lf 16980386013) (lf 9298113881832055013440) (lf 16980386013) (lf 16980386013)) (node (lf 13872496542763149099064) (lf 7674674271766769500168) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 3288653861) (lf 109964250415176) (lf 3288653861) (lf 3288653861)) (node (lf 119310502109321) (lf 8855446045267516456984) (lf 119310502109321) (lf 119310502109321)) (node (lf 15369543845) (lf 122607358050316) (lf 15369543845) (lf 15369543845)) (node (lf 1157563659344281792) (lf 9002803819577788989454) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 8781713125362212110384) (lf 13356032135)) (node (lf 132503030833297) (lf 954875284275494988) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085556937) (lf 1008911881190768704) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584211051) (lf 140751649718314) (lf 7584211051) (lf 7584211051))) (node (node (lf 1204243) (lf 3506545) (lf 9003074085033454960744) (lf 1204243)) (node (lf 8120639513) (lf 1116992772810670134) (lf 8120639513) (lf 8120639513)) (node (lf 6510288969) (lf 900825491073204288) (lf 6510288969) (lf 6510288969)) (node (lf 68727597867123) (lf 1062965524495695952) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10671579275) (lf 136350381768824) (lf 10671579275) (lf 10671579275)) (node (lf 55531042086981) (lf 1008900884732313624) (lf 55531042086981) (lf 55531042086981)) (node (lf 193520556769360) (lf 8265096218100487585864) (lf 193520556769360) (lf 193520556769360)) (node (lf 9445854497302812229816) (lf 8781695088973470040072) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3825606665) (lf 864791194952532022) (lf 3825606665) (lf 3825606665)) (node (lf 13893214411) (lf 837769596852682782) (lf 13893214411) (lf 13893214411)) (node (lf 7047274569) (lf 1004392886386851854) (lf 7047274569) (lf 7047274569)) (node (lf 3350935) (lf 6494001601647080685604) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3424537) (lf 1153051257985663012) (lf 155659)) (node (lf 130304007577771) (lf 105565599850560) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306960629957) (lf 7600923336363444011038) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976939) (lf 1004403882979688484) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739467) (lf 3457357) (lf 1153035866164822072) (lf 1006739467)) (node (lf 16443138197) (lf 711652313672171544) (lf 16443138197) (lf 16443138197)) (node (lf 1745107) (lf 1117015864433901664) (lf 1745107) (lf 1745107)) (node (lf 62129856913457) (lf 140752455073840) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1220741) (lf 3441021) (lf 1220741) (lf 1220741)) (node (lf 21206925373) (lf 927851484065415240) (lf 21206925373) (lf 21206925373)) (node (lf 679963) (lf 1117005969768775758) (lf 679963) (lf 679963)) (node (lf 16712114405) (lf 140746615259144) (lf 16712114405) (lf 16712114405))) (node (node (lf 1581209) (lf 1008913529116033048) (lf 1581209) (lf 1581209)) (node (lf 4899528711) (lf 1116994972370796568) (lf 4899528711) (lf 4899528711)) (node (lf 1990887) (lf 122604673400840) (lf 1990887) (lf 1990887)) (node (lf 14020088513050138345532) (lf 140749299908620) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1409359877) (lf 3227943) (lf 1153052357631524902) (lf 1409359877)) (node (lf 16040583345) (lf 136351925076035) (lf 16040583345) (lf 16040583345)) (node (lf 131405666967695) (lf 9150503881753393463326) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727060930661) (lf 1004403883113906214) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1216014781350232070) (lf 3391835) (lf 1071984262045827132) (lf 1216014781350232070)) (node (lf 93696104730989123407855654) (lf 864777999537930270) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002017000365523092) (lf 7822284278442500816950) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192074417) (lf 1071972722139840568) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10671546503) (lf 107212988088350) (lf 10671546503) (lf 10671546503)) (node (lf 12819325087) (lf 1135020365459718222) (lf 12819325087) (lf 12819325087)) (node (lf 2056395) (lf 9150485886046581620800) (lf 2056395) (lf 2056395)) (node (lf 16712130743) (lf 7231889363602151653384) (lf 16712130743) (lf 16712130743))) (node (node (lf 1315106069256880132) (lf 900827138461597726) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 99135754527527676485877828) (lf 8265060162915189489688) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852564549) (lf 1004417075240370184) (lf 7852564549) (lf 7852564549)) (node (lf 1720442135784570942) (lf 140753058463756) (lf 1720442135784570942) (lf 1720442135784570942)))) (node (node (node (lf 1105927) (lf 3227955) (lf 140749300006960) (lf 1105927)) (node (lf 1071961176731336846) (lf 1116999922857476160) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62128917192777) (lf 1080963977670688822) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091565) (lf 116009885728810) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7600770206283894702214) (lf 3178861) (lf 1153049061109858372) (lf 7600770206283894702214)) (node (lf 9076653869361651826838) (lf 123156846215264) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827015) (lf 8855364996966898057270) (lf 1827015) (lf 1827015)) (node (lf 8892402629997261095088) (lf 17180549180) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 101715094446217) (lf 112159850332227) (lf 101715094446217) (lf 101715094446217)) (node (lf 17248559289) (lf 7526983234382605828120) (lf 17248559289) (lf 17248559289)) (node (lf 1810645) (lf 9150666030031676768320) (lf 1810645) (lf 1810645)) (node (lf 136905775456441) (lf 936823494652952584) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3825606695) (lf 116559776604244) (lf 3825606695) (lf 3825606695)) (node (lf 128107668906121) (lf 9298239960631389061144) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449927751) (lf 14160461836) (lf 7449927751) (lf 7449927751)) (node (lf 9482761497348356702400) (lf 1153025967741452302) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1677795333) (lf 3473729) (lf 1062947375842558002) (lf 1677795333)) (node (lf 1378164161762451490) (lf 1135019269370642508) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 123709085556881) (lf 918844286689706056) (lf 123709085556881) (lf 123709085556881)) (node (lf 7449960527) (lf 1004403883784994864) (lf 7449960527) (lf 7449960527))) (node (node (lf 12013723795) (lf 3195253) (lf 1153052362329145452) (lf 12013723795)) (node (lf 136902151184567) (lf 112162669461580) (lf 136902151184567) (lf 136902151184567)) (node (lf 5973286937) (lf 1008911882130292800) (lf 5973286937) (lf 5973286937)) (node (lf 68727597867093) (lf 1071984269629177960) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269909) (lf 138548129792067) (lf 1269909) (lf 1269909)) (node (lf 97926681115941660810297348) (lf 7084369463003828371480) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 9298086866831360507980) (lf 843877) (lf 843877)) (node (lf 2056315) (lf 1153055654153191432) (lf 2056315) (lf 2056315))) (node (node (lf 1400875) (lf 927841584031383587) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 7822239229252087496734) (lf 13893197963) (lf 13893197963)) (node (lf 8121032777) (lf 1004399483456716814) (lf 8121032777) (lf 8121032777)) (node (lf 3195149) (lf 6789194542823244169252) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 7674638259462424887334) (lf 1138821)) (node (lf 1062946280693907620) (lf 109963645616195) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1062970472298815690) (lf 9150449838557864919070) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7181262891) (lf 1004417077119418404) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624500363) (lf 3211601) (lf 1153055657374416952) (lf 13624500363)) (node (lf 16443023509) (lf 864774701003046936) (lf 16443023509) (lf 16443023509)) (node (lf 1744981) (lf 864793395250855990) (lf 1744981) (lf 1744981)) (node (lf 62129722499121) (lf 1062965522482430002) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1237015) (lf 3408255) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 1117002668415320136) (lf 1564735) (lf 1564735)) (node (lf 12765696388744587329562) (lf 1135023666813173844) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 16980549845) (lf 6125057697579801018376) (lf 16980549845) (lf 16980549845))) (node (node (lf 1843393) (lf 1134996726496591896) (lf 1843393) (lf 1843393)) (node (lf 15503794375) (lf 8265006119719660945432) (lf 15503794375) (lf 15503794375)) (node (lf 1925283) (lf 1004393985495842824) (lf 1925283) (lf 1925283)) (node (lf 141304224653533) (lf 936849882931986444) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 2483134469) (lf 3162411) (lf 1062942977796046890) (lf 2483134469)) (node (lf 16040419495) (lf 138551552852092) (lf 16040419495) (lf 16040419495)) (node (lf 8781650092566125265038) (lf 8855392005370522796062) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429788193594314408036) (lf 950367284655325222) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 113809185431691) (lf 3440993) (lf 140753326932028) (lf 113809185431691)) (node (lf 101717107957927) (lf 954849992085504030) (lf 101717107957927) (lf 101717107957927)) (node (lf 974919) (lf 9298023804341949300790) (lf 974919) (lf 974919)) (node (lf 141303419347177) (lf 140751649833016) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1253401) (lf 100065222352950) (lf 1253401) (lf 1253401)) (node (lf 35738356260921) (lf 1135023663994601556) (lf 35738356260921) (lf 35738356260921)) (node (lf 6510321749) (lf 8855355995265201438784) (lf 6510321749) (lf 6510321749)) (node (lf 2039929) (lf 7231916385199915925512) (lf 2039929) (lf 2039929))) (node (node (lf 1368103) (lf 1008913529518686238) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 8265069170114444247064) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443580645) (lf 1098994316682887176) (lf 16443580645) (lf 16443580645)) (node (lf 141304224686305) (lf 140753863868428) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 9597689991) (lf 3424567) (lf 8560226095687728234544) (lf 9597689991)) (node (lf 167133284139057) (lf 918844288233209928) (lf 167133284139057) (lf 167133284139057)) (node (lf 132505178595533) (lf 109963646435400) (lf 132505178595533) (lf 132505178595533)) (node (lf 139104127393965) (lf 950373881993625642) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11879456911) (lf 3342701) (lf 8707908152260916215888) (lf 11879456911)) (node (lf 35737953558553) (lf 102266796376118) (lf 35737953558553) (lf 35737953558553)) (node (lf 1630359) (lf 9150539923744552026166) (lf 1630359) (lf 1630359)) (node (lf 1990771) (lf 1044957721847988286) (lf 1990771) (lf 1990771))) (node (node (lf 1269787) (lf 116557896908835) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 9150296712871999160344) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 8265060189303468556360) (lf 1843423) (lf 1843423)) (node (lf 136905641238745) (lf 1153025967338799112) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 7046897703) (lf 131954482970736) (lf 7046897703) (lf 7046897703)) (node (lf 8560262138234951729288) (lf 864785697058848798) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 116011630624780) (lf 15638257863) (lf 15638257863)) (node (lf 3219847) (lf 8781713106670514438158) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110510650499207) (lf 3178821) (lf 140749836877880) (lf 110510650499207)) (node (lf 12282388627) (lf 1117005970372755534) (lf 12282388627) (lf 12282388627)) (node (lf 132505178546321) (lf 1117002670294368328) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175194347) (lf 950367285326413872) (lf 16175194347) (lf 16175194347))) (node (node (lf 46730922074117) (lf 3252619) (lf 46730922074117) (lf 46730922074117)) (node (lf 16711622809) (lf 131953878761584) (lf 16711622809) (lf 16711622809)) (node (lf 16711885013) (lf 918844287629230152) (lf 16711885013) (lf 16711885013)) (node (lf 13724918087124272316500) (lf 1099008065611399276) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 34636696870927) (lf 107213927677976) (lf 34636696870927) (lf 34636696870927)) (node (lf 112713432342661) (lf 7822239225953552613400) (lf 112713432342661) (lf 112713432342661)) (node (lf 876647) (lf 9150593980134220103758) (lf 876647) (lf 876647)) (node (lf 1007723) (lf 792723697592205324) (lf 1007723) (lf 1007723))) (node (node (lf 1342130965958639626) (lf 1008906383028650038) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 42336231399437) (lf 9297978755151535980574) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835915977) (lf 1004407180038225934) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326221) (lf 8781442902787499622436) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 8560118003799113007142) (lf 1204359)) (node (lf 11879669927) (lf 116560716128340) (lf 11879669927) (lf 11879669927)) (node (lf 44535523106831) (lf 7822320294045380313118) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906726059) (lf 140752454975524) (lf 15906726059) (lf 15906726059))) (node (node (lf 1207006482449645572) (lf 3473749) (lf 1062957271447273532) (lf 1207006482449645572)) (node (lf 134152365310100) (lf 954846693550620696) (lf 134152365310100) (lf 134152365310100)) (node (lf 102762974726248130400632852) (lf 954865387798429750) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510795824) (lf 950367285863284792) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2080563219) (lf 3539327) (lf 2080563219) (lf 2080563219)) (node (lf 4228309023) (lf 1008918476381487180) (lf 4228309023) (lf 4228309023)) (node (lf 2056413) (lf 1117024661466447984) (lf 2056413) (lf 2056413)) (node (lf 991351) (lf 8560027915313891016712) (lf 991351) (lf 991351))) (node (node (lf 352291) (lf 819744752982736926) (lf 352291) (lf 352291)) (node (lf 15503777927) (lf 7527172385566955733016) (lf 15503777927) (lf 15503777927)) (node (lf 1876069) (lf 950357387037261832) (lf 1876069) (lf 1876069)) (node (lf 1153060609606910172) (lf 114354578489356) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 4630814725) (lf 3309867) (lf 1153049059365027882) (lf 4630814725)) (node (lf 12819161231) (lf 927848738507571264) (lf 12819161231) (lf 12819161231)) (node (lf 53331750412365) (lf 9150666011339979096094) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091627) (lf 1098994318696153126) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13892722831) (lf 3539297) (lf 8781587032269226901566) (lf 13892722831)) (node (lf 101717107859607) (lf 1134993977180651550) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777875) (lf 8265042165009354391606) (lf 1777875) (lf 1777875)) (node (lf 141303419347121) (lf 122608700391484) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10330573011789929414664) (lf 13087752336) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1441187619047702584) (lf 1117024658647875696) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389369941) (lf 8855365002464456196160) (lf 8389369941) (lf 8389369941)) (node (lf 13872496543863466164280) (lf 1153018270757289992) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15503646887) (lf 1135014319085289502) (lf 15503646887) (lf 15503646887)) (node (lf 128106595147913) (lf 8265096191712208519192) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676933) (lf 116009617113100) (lf 15906676933) (lf 15906676933)) (node (lf 141303956250817) (lf 6494019603950962294798) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 10134610055) (lf 3244349) (lf 1153035865627951152) (lf 10134610055)) (node (lf 12953460881) (lf 1008916280780783688) (lf 12953460881) (lf 12953460881)) (node (lf 114912858284177) (lf 136351925502072) (lf 114912858284177) (lf 114912858284177)) (node (lf 9298240007368015970476) (lf 1062972119015325738) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14026940553) (lf 3342703) (lf 1153051260938453072) (lf 14026940553)) (node (lf 66524279136281) (lf 927841588460765238) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288981) (lf 9298167919530025418806) (lf 6510288981) (lf 6510288981)) (node (lf 16443662515) (lf 1044951125180874820) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269907) (lf 123154966773827) (lf 1269907) (lf 1269907)) (node (lf 1630403) (lf 864785696656195608) (lf 1630403) (lf 1630403)) (node (lf 1585320401323098192) (lf 8265069196502723313736) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141303956054201) (lf 8707800026287440527368) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 7046832165) (lf 138551552737404) (lf 7046832165) (lf 7046832165)) (node (lf 5302231115) (lf 1008900885134966814) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 129756532932620) (lf 16577781927) (lf 16577781927)) (node (lf 3285391) (lf 1153022669609173012) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110511187435657) (lf 3293509) (lf 8781505964177399201848) (lf 110511187435657)) (node (lf 102816619585683) (lf 1135023667417153620) (lf 102816619585683) (lf 102816619585683)) (node (lf 8855378520966094717072) (lf 1008918478260535372) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16040943823) (lf 1044957720908464176) (lf 16040943823) (lf 16040943823))) (node (node (lf 10268876947) (lf 3449251) (lf 10268876947) (lf 10268876947)) (node (lf 102816351084699) (lf 918839886764146752) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711885001) (lf 1080973874214862920) (lf 16711885001) (lf 16711885001)) (node (lf 136905641320661) (lf 140753864646772) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1288063580368977934) (lf 102265521373208) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 117111747289221) (lf 9297978751853001097240) (lf 117111747289221) (lf 117111747289221)) (node (lf 876611) (lf 9298167936022699835476) (lf 876611) (lf 876611)) (node (lf 16846315707) (lf 140748897206284) (lf 16846315707) (lf 16846315707))) (node (node (lf 15772000427) (lf 1080963973643788342) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 927843788423544862) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803273) (lf 950352989795991572) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326223) (lf 1153022670682914852) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 90119) (lf 3326229) (lf 8781587017975575740452) (lf 90119)) (node (lf 15772115115) (lf 1135007169977540662) (lf 15772115115) (lf 15772115115)) (node (lf 130305886871749) (lf 1135009371282964510) (lf 130305886871749) (lf 130305886871749)) (node (lf 1117024664621465800) (lf 950356289404665892) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 900803498022609030) (lf 3539273) (lf 8781532985775163473976) (lf 900803498022609030)) (node (lf 16443187379) (lf 1117024662070427760) (lf 16443187379) (lf 16443187379)) (node (lf 680003) (lf 1117009267364134996) (lf 680003) (lf 680003)) (node (lf 62129856946257) (lf 1098994319367241776) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14295441557) (lf 3375485) (lf 14295441557) (lf 14295441557)) (node (lf 1126004372998013082) (lf 1116998270368809024) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1007709) (lf 1117004870257147980) (lf 1007709) (lf 1007709)) (node (lf 139104933028069) (lf 801715503818178568) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1843359) (lf 927848735823216664) (lf 1843359) (lf 1843359)) (node (lf 8412670172895966150788) (lf 954865385785163800) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 9298276029010826690656) (lf 1876163) (lf 1876163)) (node (lf 14020088513050675347548) (lf 1044931877552914444) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 1153035864956862502) (lf 7158066364012550996100)) (node (lf 11879637135) (lf 131953878499395) (lf 11879637135) (lf 11879637135)) (node (lf 12322920481182758551566) (lf 7822338308443889827870) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 9224444023324234301610) (lf 950357389050527782) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43432789794827) (lf 3490135) (lf 1071971067906097212) (lf 43432789794827)) (node (lf 34638441930791) (lf 94568604368926) (lf 34638441930791) (lf 34638441930791)) (node (lf 8117540287063797563540) (lf 7379562420672666271798) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107185) (lf 1044957721445335096) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12282175639) (lf 107212585435160) (lf 12282175639) (lf 12282175639)) (node (lf 12953575583) (lf 1008919575893114958) (lf 12953575583) (lf 12953575583)) (node (lf 1728715) (lf 7822320312737077985344) (lf 1728715) (lf 1728715)) (node (lf 974903) (lf 7674593206973476683784) (lf 974903) (lf 974903))) (node (node (lf 1466531) (lf 102265185132574) (lf 1466531) (lf 1466531)) (node (lf 44535120437257) (lf 9150485864056349065240) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852630117) (lf 1004407179635572744) (lf 7852630117) (lf 7852630117)) (node (lf 210014909153342) (lf 936856480001851404) (lf 210014909153342) (lf 210014909153342)))) (node (node (node (lf 13221666949) (lf 3309873) (lf 8560118009296671146032) (lf 13221666949)) (node (lf 1071961176731369638) (lf 1008911876090257472) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 53331750395977) (lf 900819992575541302) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057823949) (lf 950357389318963242) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 113810124955783) (lf 3342691) (lf 8560226106682844512324) (lf 113810124955783)) (node (lf 9076653869361651925158) (lf 112161729937484) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728711) (lf 9298077847537477845046) (lf 1728711) (lf 1728711)) (node (lf 141303419117745) (lf 129756532932668) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 84122774184073) (lf 109962102702152) (lf 84122774184073) (lf 84122774184073)) (node (lf 17248559295) (lf 837756402310299672) (lf 17248559295) (lf 17248559295)) (node (lf 1843421) (lf 8855446067257749012544) (lf 1843421) (lf 1843421)) (node (lf 136905775554793) (lf 8560117987306438590472) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3825524773) (lf 112161730093132) (lf 3825524773) (lf 3825524773)) (node (lf 128106595131529) (lf 9150593950447406153752) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892455) (lf 116010422517772) (lf 1892455) (lf 1892455)) (node (lf 1157563659344150720) (lf 1153018271159943182) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 7305658333200028598407) (lf 3375425) (lf 1153051258790969392) (lf 7305658333200028598407)) (node (lf 1080969475564863632) (lf 1008918479804039244) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 132505178579145) (lf 1080969475228827712) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584211047) (lf 950357389721616432) (lf 7584211047) (lf 7584211047))) (node (node (lf 3422724115) (lf 3359091) (lf 1153051262549065832) (lf 3422724115)) (node (lf 12953526455) (lf 1135007171320184886) (lf 12953526455) (lf 12953526455)) (node (lf 8120967257) (lf 918839889582719040) (lf 8120967257) (lf 8120967257)) (node (lf 66528306159701) (lf 140752455336016) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12550660251) (lf 136349106503747) (lf 12550660251) (lf 12550660251)) (node (lf 46734412128261) (lf 1116987275789402136) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101272273) (lf 9150593976835685220424) (lf 15101272273) (lf 15101272273)) (node (lf 9187586568371679461560) (lf 8781713103371979554824) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 7046897713) (lf 864791188510081078) (lf 7046897713) (lf 7046897713)) (node (lf 15772262603) (lf 7084369466302363254814) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642313) (lf 1004393985898496014) (lf 66528037642313) (lf 66528037642313)) (node (lf 3547567) (lf 7674593222366639472676) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548875) (lf 3473689) (lf 1153055656032239652) (lf 548875)) (node (lf 130303739125925) (lf 105565599064128) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132676) (lf 7822284265248361283614) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742763) (lf 122606552842276) (lf 7315742763) (lf 7315742763))) (node (node (lf 1812045835) (lf 3359055) (lf 1153049060304551992) (lf 1812045835)) (node (lf 12416491669) (lf 94568201715736) (lf 12416491669) (lf 12416491669)) (node (lf 1728707) (lf 1135030262943416416) (lf 1728707) (lf 1728707)) (node (lf 62129856716849) (lf 950360688390766642) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14295408773) (lf 3506557) (lf 14295408773) (lf 14295408773)) (node (lf 173731159212093) (lf 954873081829687368) (lf 173731159212093) (lf 173731159212093)) (node (lf 1007691) (lf 1008922877246570580) (lf 1007691) (lf 1007691)) (node (lf 16712114389) (lf 6493893499862860808200) (lf 16712114389) (lf 16712114389))) (node (node (lf 1843353) (lf 1080953530968047640) (lf 1843353) (lf 1843353)) (node (lf 6912860231) (lf 1135009370880311320) (lf 6912860231) (lf 6912860231)) (node (lf 1892547) (lf 1004380791356112904) (lf 1892547) (lf 1892547)) (node (lf 14020088509751603462204) (lf 828760191729549324) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 2483101701) (lf 3260711) (lf 8560081977201117233194) (lf 2483101701)) (node (lf 16040468623) (lf 136352529596536) (lf 16040468623) (lf 16040468623)) (node (lf 8781650092566125297862) (lf 9298077834343338311710) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930637) (lf 116009617293350) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1216014782356905994) (lf 3318163) (lf 140753058463804) (lf 1216014782356905994)) (node (lf 93696104730989123407855638) (lf 900806796556959774) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729159) (lf 8265006136212335362102) (lf 729159) (lf 729159)) (node (lf 141303419363537) (lf 1071979319209607224) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12282224791) (lf 11544060048) (lf 12282224791) (lf 12282224791)) (node (lf 12819292319) (lf 1008922874427998292) (lf 12819292319) (lf 12819292319)) (node (lf 1663131) (lf 9298059838636526469184) (lf 1663131) (lf 1663131)) (node (lf 16577880247) (lf 7674611221371986198536) (lf 16577880247) (lf 16577880247))) (node (node (lf 11611185285) (lf 918841536971112478) (lf 11611185285) (lf 11611185285)) (node (lf 99135164195684672269221896) (lf 9150503878454858579992) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564517) (lf 1044957718224109576) (lf 7852564517) (lf 7852564517)) (node (lf 141304224751857) (lf 1071986461069115404) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1006706695) (lf 3277107) (lf 7674728336952530599984) (lf 1006706695)) (node (lf 1071961176328683662) (lf 1135012670153392192) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 12396716465226540220488) (lf 1116992774689718326) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507057627309) (lf 122606955495466) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9731956873) (lf 3244397) (lf 1153051260133146692) (lf 9731956873)) (node (lf 9076653868811560468630) (lf 131952939237488) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023647) (lf 9298086854736732602422) (lf 2023647) (lf 2023647)) (node (lf 9445818464107209818288) (lf 17181597756) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12416393353) (lf 112163273441356) (lf 12416393353) (lf 12416393353)) (node (lf 17248559281) (lf 7822131139562495524888) (lf 17248559281) (lf 17248559281)) (node (lf 16980353229) (lf 9298239982621621616704) (lf 16980353229) (lf 16980353229)) (node (lf 141303956283625) (lf 1062924286098374664) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3288653833) (lf 116561320181844) (lf 3288653833) (lf 3288653833)) (node (lf 8560262142083443769540) (lf 9298275989428408090648) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927719) (lf 14965768204) (lf 7449927719) (lf 7449927719)) (node (lf 3162371) (lf 7674728318260832927758) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40133852209157) (lf 3506497) (lf 140749434224690) (lf 40133852209157)) (node (lf 11289920813158002606098) (lf 954876383787122766) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 132505178579089) (lf 927851485944463432) (lf 132505178579089) (lf 132505178579089)) (node (lf 7449927759) (lf 116010288382000) (lf 7449927759) (lf 7449927759))) (node (node (lf 7748434236364146507923) (lf 3228021) (lf 1153055660864077932) (lf 7748434236364146507923)) (node (lf 136901614297241) (lf 113262181089358) (lf 136901614297241) (lf 136901614297241)) (node (lf 8120901657) (lf 1080969476168351808) (lf 8120901657) (lf 8120901657)) (node (lf 66528306045013) (lf 1099005866588143720) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1810581) (lf 138551552508028) (lf 1810581) (lf 1810581)) (node (lf 97926681115943859833552900) (lf 7379517368183718068248) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876645) (lf 8265096220299510841420) (lf 876645) (lf 876645)) (node (lf 1024123) (lf 792711602964119564) (lf 1024123) (lf 1024123))) (node (node (lf 163830118498314) (lf 927848737836482614) (lf 163830118498314) (lf 163830118498314)) (node (lf 8634004080183119200394) (lf 8264961087021922041886) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807751488355205487820872) (lf 950360685974847502) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3244301) (lf 7231916400593078714404) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3440927) (lf 8560081975002093977638) (lf 1204357)) (node (lf 129754184655018) (lf 109964250529864) (lf 129754184655018) (lf 129754184655018)) (node (lf 1062970472097464516) (lf 9298023791147809767454) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040960235) (lf 1044957720103157796) (lf 16040960235) (lf 16040960235))) (node (node (lf 909820593553129611) (lf 3375445) (lf 1062953972912341052) (lf 909820593553129611)) (node (lf 101167016476820) (lf 900803498022076440) (lf 101167016476820) (lf 101167016476820)) (node (lf 64327135043605) (lf 900822192269885494) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129454063665) (lf 116010825252920) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2080579607) (lf 3441023) (lf 2080579607) (lf 2080579607)) (node (lf 35738356211743) (lf 1135017066924834888) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827037) (lf 1080987068354396256) (lf 1827037) (lf 1827037)) (node (lf 16443547861) (lf 6493992579054663139336) (lf 16443547861) (lf 16443547861))) (node (node (lf 1008911880251703440) (lf 1135014318682636312) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 13490512007) (lf 8855301930079440338968) (lf 13490512007) (lf 13490512007)) (node (lf 1990851) (lf 950352988990685192) (lf 1990851) (lf 1990851)) (node (lf 9445872513900345131228) (lf 1062950674377408524) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630618117) (lf 3195179) (lf 140748897353770) (lf 4630618117)) (node (lf 12819193999) (lf 900825489529700416) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092016033906830) (lf 8855446048566051340318) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429734148749317144652) (lf 1044957720237375526) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9731956871) (lf 3473761) (lf 140753461166140) (lf 9731956871)) (node (lf 101717107957911) (lf 1008893187614048286) (lf 101717107957911) (lf 101717107957911)) (node (lf 581655) (lf 7527172402059630149686) (lf 581655) (lf 581655)) (node (lf 132507057856721) (lf 140752455139384) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 31337759301653) (lf 107214598701110) (lf 31337759301653) (lf 31337759301653)) (node (lf 35738356260913) (lf 1080987065535823968) (lf 35738356260913) (lf 35738356260913)) (node (lf 6510321741) (lf 9298077853035035983936) (lf 6510321741) (lf 6510321741)) (node (lf 66528440393785) (lf 7674638242969750470664) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 6912663591) (lf 1080971123556745246) (lf 6912663591) (lf 6912663591)) (node (lf 110514274869385) (lf 8855364980474223640600) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241477) (lf 140751649439752) (lf 15638241477) (lf 15638241477)) (node (lf 141304224686273) (lf 6493920524759159963662) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 10134560903) (lf 3506487) (lf 8707800048277673082928) (lf 10134560903)) (node (lf 12953460909) (lf 927851487487967304) (lf 12953460909) (lf 12953460909)) (node (lf 114912858316945) (lf 116560716202068) (lf 114912858316945) (lf 114912858316945)) (node (lf 9298240007368016167116) (lf 1044951123436044330) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14026940559) (lf 3162479) (lf 8781695128555888640080) (lf 14026940559)) (node (lf 66524816023607) (lf 864791193677463606) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023575) (lf 9298113876334496874550) (lf 2023575) (lf 2023575)) (node (lf 7986913395) (lf 1099000917376532542) (lf 7986913395) (lf 7986913395))) (node (node (lf 2080595987) (lf 116559172468820) (lf 2080595987) (lf 2080595987)) (node (lf 581699) (lf 9297870665461944008728) (lf 581699) (lf 581699)) (node (lf 1827023) (lf 8855355999663247949896) (lf 1827023) (lf 1827023)) (node (lf 136905641238713) (lf 7674728314962298044424) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7046750217) (lf 136352529481848) (lf 7046750217) (lf 7046750217)) (node (lf 8560262142083443769480) (lf 900814494077878302) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257831) (lf 116012436029452) (lf 15638257831) (lf 15638257831)) (node (lf 3227907) (lf 6493992585651732906004) (lf 3227907) (lf 3227907)))) (node (node (node (lf 110511187370119) (lf 3195205) (lf 7674701319752812838968) (lf 110511187370119)) (node (lf 16308953267) (lf 1135020368882270286) (lf 16308953267) (lf 16308953267)) (node (lf 132506252353681) (lf 1135017068803883080) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192058063) (lf 1004410480854859824) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1243006692703223812) (lf 3375481) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 136902151184537) (lf 136351925272696) (lf 136902151184537) (lf 136902151184537)) (node (lf 14564368537) (lf 927851486883987528) (lf 14564368537) (lf 14564368537)) (node (lf 13724936101522781798484) (lf 140753327775852) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1288046537603203086) (lf 819744752580083736) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 125908377215173) (lf 8264961083723387158552) (lf 125908377215173) (lf 125908377215173)) (node (lf 942183) (lf 9298167932724164952142) (lf 942183) (lf 942183)) (node (lf 16980599027) (lf 936839987327189004) (lf 16980599027) (lf 16980599027))) (node (node (lf 1342130965958639626) (lf 1008906378532118582) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 59928820162629) (lf 864793393640243230) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803301) (lf 1044957718626762766) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162383) (lf 9002803831672416895012) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 1153022670817132582) (lf 1597575)) (node (lf 12819243179) (lf 116561320296532) (lf 12819243179) (lf 12819243179)) (node (lf 61028331806735) (lf 8265042151815214858270) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846282987) (lf 950352991003951142) (lf 16846282987) (lf 16846282987))) (node (node (lf 147339658502154) (lf 3490133) (lf 1071964470836232252) (lf 147339658502154)) (node (lf 134152767963284) (lf 1008889889079164952) (lf 134152767963284) (lf 134152767963284)) (node (lf 102762974708232082422267924) (lf 1008908583326974006) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13577312604388730732592) (lf 1004410481391730744) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2080563207) (lf 10939924547) (lf 2080563207) (lf 2080563207)) (node (lf 106115691405495) (lf 1080976070419546188) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810587) (lf 1135039059975962736) (lf 1810587) (lf 1810587)) (node (lf 8121147447) (lf 8781388844198808289288) (lf 8121147447) (lf 8121147447))) (node (node (lf 417827) (lf 819741998096760862) (lf 417827) (lf 417827)) (node (lf 8486430125394151096454) (lf 7600959361861928157208) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726437) (lf 950360685572194312) (lf 7315726437) (lf 7315726437)) (node (lf 1139548161054703836) (lf 129749620326412) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 10000343173) (lf 3326251) (lf 1153055656434892842) (lf 10000343173)) (node (lf 16040583335) (lf 954868685058244672) (lf 16040583335) (lf 16040583335)) (node (lf 62127843434573) (lf 9298239963929923944478) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057873069) (lf 1099000915765919782) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671480971) (lf 3162467) (lf 1153035866567475262) (lf 10671480971)) (node (lf 135802102669479) (lf 100067102031926) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827033) (lf 9150485880549023481910) (lf 1827033) (lf 1827033)) (node (lf 132507057660081) (lf 116012436029500) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10330573028832560988180) (lf 105562780467235) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1441187619047702576) (lf 1135039057157390448) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8389369933) (lf 8265096213702441074752) (lf 8389369933) (lf 8389369933)) (node (lf 13872496543863466033208) (lf 7674647250169005228040) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15503515783) (lf 105564660326464) (lf 15503515783) (lf 15503515783)) (node (lf 128107132035269) (lf 8855392002071987912728) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676901) (lf 122606686879756) (lf 15906676901) (lf 15906676901)) (node (lf 141303956119745) (lf 7231916388498450808846) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 11208351879) (lf 3277117) (lf 8707908134668730171440) (lf 11208351879)) (node (lf 16174817457) (lf 1080973874818842696) (lf 16174817457) (lf 16174817457)) (node (lf 132506252353743) (lf 900825490133680192) (lf 132506252353743) (lf 132506252353743)) (node (lf 9298226494919463764140) (lf 1071972721200316458) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 114910844559497) (lf 3375473) (lf 1153052360450097232) (lf 114910844559497)) (node (lf 4362543129) (lf 954863186225037366) (lf 4362543129) (lf 4362543129)) (node (lf 5973385289) (lf 9150666024534118629430) (lf 5973385289) (lf 5973385289)) (node (lf 16577880243) (lf 1062965523690389572) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269899) (lf 123158389719136) (lf 1269899) (lf 1269899)) (node (lf 1663171) (lf 900814493675225112) (lf 1663171) (lf 1663171)) (node (lf 1585320401323098192) (lf 8855365006862502707272) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 136904835801273) (lf 8781587002582412951560) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3825508361) (lf 102266796531766) (lf 3825508361) (lf 3825508361)) (node (lf 7181279307) (lf 1080958479173025822) (lf 7181279307) (lf 7181279307)) (node (lf 15503777959) (lf 134154579509260) (lf 15503777959) (lf 15503777959)) (node (lf 3293443) (lf 1062930883168141332) (lf 3293443) (lf 3293443)))) (node (node (node (lf 684626317392527492) (lf 3342661) (lf 9002866893062316474424) (lf 684626317392527492)) (node (lf 133603213631667) (lf 1080987068958376032) (lf 133603213631667) (lf 133603213631667)) (node (lf 8855446076609906966672) (lf 1080976072298594380) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16040911055) (lf 1062965522348212272) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220755) (lf 3506553) (lf 1220755) (lf 1220755)) (node (lf 138001260109995) (lf 927847086018904128) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564270233) (lf 1117002671233892424) (lf 14564270233) (lf 14564270233)) (node (lf 16712114419) (lf 140753864745076) (lf 16712114419) (lf 16712114419))) (node (node (lf 8191210140077751713934) (lf 102264782479384) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172896167502018) (lf 864793393237590040) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106994141370981130044981282) (lf 9150666041026793046100) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16846250171) (lf 801737494051029004) (lf 16846250171) (lf 16846250171))) (node (node (lf 102815948431499) (lf 1116992771199516707) (lf 102815948431499) (lf 102815948431499)) (node (lf 100344827939109294114947140) (lf 954865386187816990) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150666052579048063176) (lf 1004399483859370004) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3178773) (lf 1062939679261163556) (lf 3178773) (lf 3178773)))))))
set_option maxRecDepth 524288 in
private def p37345 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23be41a87d122f921ee1ad83868fbb21ec024835b05fa3cdc7a6833b22fe3d847ae878522d606c42d387dd07e20e1c402849509e623bc1448f3f23071b648c186f691df36ac8ad47dd85fa3cdc7a6833b22fe3d847ae878522d606c42d3831310ba217c3ec87dd11de234431c863b0af646321dac35b22fe3d847a68f5d0f0a169c17e8f37034236ac6d686390c76182c341869321ea3d6c2e8859b0c02180c39483b50dc214b4340823b086121ee17e8f371e9a0cec8bf8f611eba1e148b581b10b4e3c2c7ab8355006e0ff48c28f1305123cfc36c887b06d60e848c787dd11a218ec341869321ea3d6c2e88602a31f3d748bf8f6105fa3cdc7a6833b0f0a217c187487ba2fe3d847a68f5d0f0a169c17e8f3710f221ec3ec87dd119e23c431d918d8de61a0c34990f50e6a3d6c8c5c5d10c01462643d918791b623c28c2c3fd006e0d543c285a7092e0c4c1b7914f10b945ae8bf8f61228a46047ab80451e26125c8b5518391de1f6442e8312a3030bf479b81a1036616e40f38f5aa2ff3d3478582fd1e6e0a54148828b1e263d1479f80330676067c073830d10b621743e887d9109220043ea82d901ed45f63f5809891ab1f9446a517b8ba21d3c300482d8fb220b2463c57f0fca231a8bcc60f03e145de32b91758c32186c29941c18b36009c0e0859b004e1cc409882cca2e71e4c7b151579e16455604881eea293241441b42fd85fa455c17e9149033a45ca8a4d15505fa45247a28f0b1e9a0cd410e84191e5d45c68b88848a2e7087479742fd85fa3d323eac0e704d50bf68aa8f2705fa3d4c3ea8f2f22923d1419a82a70336088c1108f5f1e22173c02981b9105245c63e8916f90b60c328a9c7dd109d1f568aa91491e8a0bf47a983351e4e066c785841981220c340f7879510b50bf6793819b08323c4c8aa91491e8a1f547ae821f1e5e0bf401480491e163d5c04885a907fa454c0508f3f0fd6039c15287d1109209aa17ec2fd1ec2170c8aa916d834206ca8b4c6bd1ec51f5679382fd1ec23d8c2e1819b22aa45247a286bd0f26196430586170c3a3d7c79785cf04563c44049805303e620dc3ea882b03720a941458f3ea2cf1e543f54c8190561f5441b81f2900b0d6c02485c507051f861ad80490b8a0e1217ecf2722aa45247a282fd03aa3d6a330c7e110090bf620c8f1322aa45147ab84970b5a459c79f86e3034216e40d980151e1632047b1916b05fa45a47978783012219841f89152a2d73c2c7ab8dab1eba104c1fe8c7b0a9a12b28b4d155228a3d5c20c8f13092e16e48b38f3f034206cc7858c811ec600542d6819b05fa3cbc048915307e2196c2c5860b0c021cd437c81f311d61e56481883485fb187432c82090f2a0bf40b84c819e9a3c2c7ab86e30d721b0c7ae84130f0a0ff46408c7b0a9a1e828b3c19b08323c4c8aa91491e8a039c36c82a504de21243e8887511d645147ab83550b5a00ec24b86f506da1cd439c83a11eb63d8c3618606883345540d0804508323d748b2c5bf0365457e41589051095455e1128f5288333c2c20c8f2f008a45540d081b322aa45247a285b91eb6075410e8f26883302448ab8f4c8827106428d8412a2b3449c0b85155a2aa3d5c2e282111eba3d34785820b1e5e06bc048860f22ae3c4c8ac8f3f05163d842d38f610f0a3c4c01980910c1e36ac8af863922c702848b0c8d30fe722bc3f9515f86b60fc41c1838722bb13cc8adc54d09514566019835b0122067407381f5106a1f443f587ff014203e41f88495070d455e307819d051e0a2414a8f451e7e3d842d387850db207d441a88390fa21f6442d88eb109a0c3c37982d704d94556785820b1e5e02441088f5d0c1e06741fe8037227f07d441a87d1227d454e01b835505120a2c7898f61092e02841b791518fde453e47a8878a29345147ab914900520114789828305223cfc7b0819f01ce1b6424b914d81f2451c3ff514b812202828a4d1451eae06840d9828f05060a442ce85bf1e263cfc7b08f4d1eba039c24b819f0db21e1437b88eb228f1f444248270a28b068402485c50365450e47a8820a28316ac01c81aca27f1fac05048c38fb2230c2bf513d8c6e20d448188cc8cbb19742c18660a277244c40a5137a27644dc224843b165144ee89b8b13087e2c3289cc2db05ca2db289bcb19163e110c58551358bd631d2899c1af021a0a7a442c71d0e860d0447d88fd10d5182647188848c0f18242c08606a263155424684f109b144be0e881c51e3944b62aa845307ca10c2888c557222144ae1e183b509b139de73b8e7509b137466e88dd309b1187e30f8680a2070c241ecc77f0efa166a0b2d10302fe059401343d387b213041e9462186b6128c2e083868c3f188430f8532a25313fc0a9512782ba057c01351259166448e4858898a243059404b511f921622ca88ec3ed086d446e25c87a6a233155c1c983e508a210c288bc77b222b07e418351138aaa1164888c3930869443e1c9855508b210c2886c55508ca150c2b5510b8ef61e7a884c3e5081d441e7918f3303aa3ce2882c8151226202244ac7a710ef206c45d891a860721dc482889486030c0c2988300a20704a40b1817ea2031904328859aa1ff13bc16e873ea1fb0c5c87b50fb8d161a1c85550f989ba14d42b050f7824205e287acf5f1eba1a2479b50f389d21572878c19d03e1) (ReplayFast.packedGroup 6 0x3c6c0e382251e4d01968d08f53058603b47a281a705fa3c6c6d58dad23323d3419a8c4505b20a9c16d81e116ba3c9c6348f5b0a02175c0e1806500c613643a48f62a33309cc8cc51a38e9e3d8a8ccd19923430d3c7b151999e9a03b47a28f53066a0b0c62951698d721b7e2d985d70c010b0e0768f45058645a479742c381da3d1417e8f1b0dbe0bf478d8199044e0894788809303de20d448182c31e15465e7af8f1103e718440f9518d80ba136242fc8db10bd07ce04981f2a2d30bf478d821d0dbf071c79346398aa61e6a1dac2fd1e3606641da42ff8aea06e2076c2fd1e3646340768f5d05fa3c6c1438f610b5e06640d6882111ea217431c8f4c83eb1e5440f40ed81da0bfc0b081f485ff03b436f82fd1e36066417f8f2f050a0a1c7898f61007216bc0d6881f120620d41dacf0b22d207ba0fac6df05fa3c6c6d58dad03ea0fc41da8f571e1616c401e9169232d21f6457887ca32f0bf478d81990142465c3f751698122023479782211e2107d607686df03ea08341838f2f1e16467417e8f1b006a066441c88f510420a1c8cc41f583ea187436f82fd1e36087479391690cb616cc0e58f5aa33b0bf478d8199045a45340f851999ec216bc0d6518d80720a1478948f1833206b20facf2f1e160bf478d86df033200d404888f10cba1ae43538f5b1ebe16940fa48f185fa3c6c01a8f4d0dbe36ac6d6878311e2463432d861b0aa614ca8c6c2fd1e3606642ce81ad104223d442e831091e3024417e8f1b006a066435386450c7a3d7c47881f58c2246640fa48f185fa3c6c6d58dad0b6216947ab8f5b076a1ae432d46398f0a0c421c3c053037103b647882fd1e3606641438f610b5e0a147898039035a2094457887d1046236c401882111ea1fbc467881f120620d47a686df034e36ac6d68f0b23423c9c0e58f5b231a46741408017004a039407680f9092a125c7ab83870b6e0e1489585d30b350e1e2c1863907e20e1a8cec2fd1e360a1c7b085af050a3c4c01c8dab1b5a0bac15b82b90c0e0e84895919ca3431b7c8cfc229043a3d7c8ca8f2e8c73182c17e8f1b0b5e02840488f2f0c3a18e2478c6df050a3c4c7a682871ec223c439a827705fa3c6c0cc85af007206b441088f51046236c7b1834b05f204d440187ef1e1603dc00680988f331a143cc5191872e009a478c6d50b22161417e8f1b033216bc01c81ad1046236c478882111ea1fbc37987830f0a3d8c7ae86bd0cae19641f8820d1e16452c797518d85fa3c6c2d786830d5a1ae47af8f5d0f0a464236fc1a705fa3c6c0cc8dab1b5a3cdc0e281dd1e4e3d6c15a85d7038600740328063231a0a0414282870b0a1b7c7898f6109b200e42d781ad0ebe209430288af074244ac43e919d9eae466e1aa849706d9463679b82fd1e36071479382b5034e07747ad85d70386017c788801f033209ec14282871e263d8401c85af23363cbc0d68207103e20842cd890311ea16cc41a885d231a3d728cdc199012607bc8ccc839232f23d441081aca2ff024c8bf51958c2243c28c9c2fd1e3600d478551918c1a18d28c7c08d0131463617e8f1b033245e479782fb1ea63d3419b8785061d45f68be8820a2ff06640f747d98d06195a161c09105fa3c6c01a8199103e0b0c0f9856f03590b0e40f82fd1e3600d47a9819910721f6442682c31e4e06b42b885af038e3d847a282871e7e0aa413648f389e61362161c81f05fa3c6c01a8f5311e63d6c8bf82c31e7d46163ab8f44a3031a8430142c38bae068c17e8f1b033236ac6d681ad0b3a16ac2d785b11eba3d847ab86dd06b6166c31f86010c061d1c89582c300c6070a8bfc8f31eb6175c0d1881f05fa3c6c01a8199035a15c42ce85ab0b5e16c413682711eba3d847ab82a10546039c0e18f451e26004c3ab86210c9e1802479c81f05fa3c6c01a81990b4a06b2464c06503851f9602386208ed71f9447947638ec6130c3b5416b91ea23220b4c16b02d2009a8b5c19d066e1062003c00703e5455e48287ec8c733d743c28638a29b18447af47cf8f9e00423e9c7d30021451e2df86588eb3200447a885c881b039c138436f86aa16b424b836e876b1034203853285fb45fc7b082fd1e8a1d641da80451e2645fc7b080491eae125c01482fd1e8a0a0c79f819f01ce4532424c9031091204e19b830c8fcf050c3eec7e710250ed68bf8f6105fa3d141da87598db21d621dac2fd1e8a0ed43acc2831e7d0ed63ac8f13033e09a4073914707691f462968414876b45fc7b08f4d0fa23d743c285a70eb23c4c46688eb0dee125424b8f5706b617141c383f1076a18e43078f2e8fa31d6478982fd1e8a45fc7b081a10b7e06cc10782831e5e3cfc0ce86d901ce09c48ab884d11ea20e23ccc60d0b9218d42bf88cd120622fa3acc2fd051e3d122b9c7990a3a1e8217ed17f1ec206846d58dad1e161f742df82fd0ade15c42b985a10b5a3d6c7ab9145041e3cbc04881f3106a20e43e887d90fd621348b58f1305123cfc1368f6305420a9435a87591e4d45ae785809110f300cc04c42fd8fba0bf479b8f6303ce3d6c35a82fd1e6e45fc7b0916b008a3c4c0248f57092e079c7ad8f4d06aa00a43ee85bf0676073479385d70c060e841b6887922fb1f6442e830c8eb3175c0e1860100c601943ac874909b145ae78587dd2302083c797819d1e9a0bf479b833b0831)) (q (ReplayFast.packedGroup 6 0x1dec8a6520f8a3a147c182520d890a1bb424e520b8e2a12a22e3c1790b8e0d02904c71d0e7d481e13982e90535481624e8899113e242c45d88f9122a243c901c73b0f4a1a143c35201a24623e28ffc4e7104314e4410515d891a45728fec48506c61262429c91310a547ee47c873ea3e704fc8f98808a3f33cfc47b51f78716228e48988a3097547d613482aea2b712348ad51f39226205448890f723e3144c785487391fa21ca8f7c55508e213e42b551ed82c20cc2439c8b50ac121c643988709127238c44951eb8cd6108a8f4c5510c96479e2378414a3cb1c542a5879aa3970c748e551e38f4e3d142b051e184d20b7415751df89d647762f387428aeb09cc14d8299021a15d22aec4e5089a15726d6c3d91b59476e24885329b5b0ca4182830704fe36b28ecc5d70c05475e2318434a3ab12d41d851d38e5a1d928e8c76f1e15473e2a1846b0ad5473625b813ca3971dbc8dad1b521ed47262a584a8a2ff219c43789131176205445c917f02f1471e6d58117117a05e440ec87310394716139872d06520b228e1c2af10ab23f442a51c1827e46fe45a91bd91fa20328ddc62f21dd46e639587290b3546de2a391a0a36b21dc78551b38202009a8d8c553235d17762ee8178a35f1dec3cd51ad90ce21bc48988bb102a22e40bc91ab8a1215822cec59d122144fe89f8814811302240bc51a98b66180a8d3c0bb0861469624685490951468e2a88170a3431234254519f86e212928cec55108ae0f9420843db87b6105a8ccc48d0949465e45d88b8a327041c254510585d61d92044d105027d021e0438013011146162a2879aa30317442d99180a2ff12cc2b051738dfe1c342cd515f84e60c028a6c273060944fe48988b0a23f158445890f59226205448888289ec309cc0b081710a3a3d7e1948304905f138c242882e90b321cc42c4f5da1f20cf445c88bb10dd3d4e27e85fd0ed120d641a88989e9b1dbc87c8f0b1e8b22c479fc91312213cde2a7864b0f393c9e396812f1e3709cc17582c89e271c9c18c87a69e2322c487c4f0b8e4e0c743d34dad840e166a6d5c4e90ac132063d389111226219c19e41039166158207ec10301fa009a464c39307ad226e4858908910322644858880909f23f444d484b890a137424e8837a24a43e241ac90b122920be24e813f10572264485880a9053446c0bc48218f16158440dd11f1211204613982c88fdb1bec383859a8ebf22ec40d46218e7e177e45c88bb11fd177619e85c7902a167648988668aef1dbc3c545758b7206ca2b8c4f30a9a129a2b6c54906e2129a206c2e309de050a1dac76f0f510bfe2ef85dd09b10a9e0d185df119107c60fe859a81db23fc003c8bb1021001600280ed1ea6001c79b83371e9900160038f3705fa3c6c0cc82ff1e8a001478881c51e4e09041198f5f1e5e18440f88837120a210412a81dd0d0643d47ad83b51ec500160038f3705fa3c6c15382ff1e8a3d8c20688f50009103617f8f451ec6001c79b82fd1e3620e4421917f04aa3cbc0ee8683046a3d6c87a83b58bae1d6c0d5c5b30c0100160038f3700ca3cfc17e8f1b0332208442681dd1eb6175c002875b0b6a180435a81ab1eb90bfe0038f3705fa076478d40059ec216bc36c8004849f16d430041ad920a1fb48c7400780ca3cfc0d68f610db20bf478d85af0332093c79780071e4e089c2068f11012607dc41c88f510422134002c00504e10b0e3a6875f09b1001e1278f2f00ca3cfc0d68f610db20bf478d80ed1ea60664154826d109e236c417883b05863c441178f5f0c22173c00342c38126014c17f81f6849f019479f81ad1ec21b6417e8f1b01da3d4c0cc8221043a088c7888f271ebe0aa402985cf04da457c0dc41ad85fa3c6c2ba82c30b3a16ac2d28f5d1eb61ae40d6820d0c3a45cc32c41ad8aea0b0c0768f5300ca3cfc17e8f1b1e5e093c78882271e4e0ed4154883911ea15c40cc81ac849f03b42b682fd1e3615d416185a51eb616ac7ae80a5049e468c8b4456d8aea0b0c2b680ed1ea6019479f82fd1e3606641118229045e3cbc7938f110552014c0498c81037115d60768f5300ca3cfc17e8f1b033215d42068f27055215dc7af8223045e3cbc7888053012606e44158905106e07ba2bbc2fd1e3606642068f270aea019479f80ed1ea60aa43088f2f04423c4402981b910562414425857b04d9103610e8229229a3cba161c0ed1ea6019479f82fd1e360664161840d05520a8c7938f45043a08a41138f2f1ebe3c442e480931eb607dc3ab883922d223d47ae8821035510362e382fd1e3610347af82291e4e172c7ad85b50d5a071c8c28600881b15dc0328f3f05fa3c6c0cc85cf1e4e08741138f2f1e22024c0fb883911ea06b6426826c800b00140d64387833245e2161d19300ca3cfc17e8f1b01da3d4c0cc81ad103e240c414883503e2467c7978f2704420aa41c38f10800f001c0dc40ed858603b479742c385fa3c6c10f82311e6e0a9e0e28f2681db0bf478d819901da23d441c919d1e6e0714793823f047a465a0d5c2fd1e36066415340ed81da20840d542a78526450478941ab85fa3c6c0cc9193035903b642680651e7e0bf478d81990ae203b42068f1281db0bf478d85af1ec216c47ab81ab0ade0664023862107e23c2c048913e80cb0bf478d80ed1e8a01940ec8f3680cb01940768f4505fa) (q (ReplayFast.packedGroup 6 0x425eac71f21fd2d7628092508ae312342b8436f80760dba0f9c19d03e527062ab911c86ff0d6c1bf438586b60e12370c4910dc103be24980ee8387068c0e1456b8aaa15aa256c48d0959129e24684a68957123425543ef86be0fba1c0c35b07010e0e1ad83828863155c218439f86ba0e7a104c1a5041110ce2ab8432885f155c21744358aae10d221bc557086d0a060d38280937f0cac91048b989f244320d9c1b303262b0a44cc0430821205627e85fd0ecd06ce63488b916ba06cc561480d825e0cbc0bfc55902fd06ce63281b318be205487c88b511fa2034459890b113214d403884e92536050c09e82d901e23114629848502c209cc14d81710dc615446308498902b318c254c4f5095106ce4df84fd138217f423a81b30ed2134c396872b07ae0f3c6228075228a0b640e18ffd211e072c80f41b388ea17f427e87af252a31942748c6b0a721584459890b113213f44df8485102a0b64622872d0ece1b8c386849d093203c41b083d300f206cc14b827318a5205629c8c67090a13a42b088b312162264458891309fa045c40a9277188a01a439683d30ece0d843718498938313f46329165252a26fc4e08bd518d64a962a984fd0e161d943b1879b0e5617ec9314bd589fa2f5416c8c450e5a1d943b485b50bea26fc4e08c5302c236b25eac18317aa045c7a68c53188a09cc194920f2549459627e9165252b318c254c54d091a0444254516598ce319487c88b1122626fc08b929518d6154c629877b102a3114385827322c94a960b090f9116a23f440684e9027e4a8e0788170902b1c9c18e8814a52b1e0c3e4528b86c60eba634cc6511724a2c634929516b94a86225862f21b94a6e08b8c66a52b13a463585390ac222d447e880d05a20bac622811b027e03c494d8c63091a4a5294dcc6b05d6311494d8ac2a53f05dc2888424a53b0f741ff529b9e9a319a94ac54d09531c3c254529189d2050c8df90f2a5172d7427e8c5f09ea4a2c631527789d24a2487c4797a4c61e5c1c14c69a4ee31a2947c3e5082949de27a8c6316ba49dc62f928b80e20b4427482eb188a43e408d92898fce22f293dc4fd0f5e17f43b0527789fa31a65ae82eb2416311463190f91162244c56187272522319e0c18bd48f431ebc2a9870b245a1e6c3d09262917331945ae8c69251e31ac29c927b0a720b9427492892516158493b88b918ce22ec2f488ff0e894a4e8fc873ea5171bb4631848d251549de944853905ca13a44df89c10ac249dc45c88b518c622ec47e848d0a9a044447f880d094e4a2c3a2873f06f2178c25c814300d22b0c23a83d7072e4562944c53905ca13a42798c630dda4a4c63385e925114a4e279927718c54a3e6348b5d25264a3c62f529398ca4a546348b5d2416318c87c88b112264a4a94cc1bd0bc14a56632929518d14a5e06e8086a51f1c749388117251d4a562798c6321f222c44898b5d25271c74948928fa51e2f52948c117102a314c18a831d02c248446225277890a14e427490f9116622e445a890b117623f444c88ff101a49da947c18315854a362da87190b1a1802945c54d0dc60444254527785ca1bb424c873f0e8a0d8425c85e3028601a493b83d2a4171534246811124154a2625287448f43191438987a0a50f155c1c984d8a50b0ef426c52838bc60f3a630c36318c14a0644f890ea39f15548e7527f8b72180a8e2c2f5024e471293ec881075949ee62f92799b5622e445a88bb11fa23fc406924aa4ef11d4561524b89de0b9403885ed249549d616d871f0e7d49ce484878aa4e313bc17280710bda050c0768742a4df045c0bc526d88824922935c70b0ec949a62ce8340a4cf03c48d052658bda1d0a931c7790eee166a930c51f24bf14c43cf525d81c2099a441c8fd110504ee8df813aa4b7166c3f687290ec149662768142a4631514918525780e22b12925d24b0285495621d8c7c9223244c48887a6909b23d442652538bbe1d0a882c72d0e16441288fd11f096612c444a52518e5a0bbc3b4524f8e160bd43b1524d892613621edc699084618a41ed51a78ab20e4c22e91a6a33f0b6c8c9c71f0e8521ce27b91928937121424d44a590e623ea1bbc4a5233e0ddc32d524b89721d0a639c5e90bda31ca924c38b076145963cf8299053601148b251c989ea4722923c2d3248b094c1a0524386c60eb291bc299246e0a6a913c31b0e3a0b8408b84ef244e20523efc011115e1f7a8c9c7152325490608b813ea47f1ad43cf523d863a43da91dc329242148e624280f1093948de02281b2913f22ec44f488f9226223a91ac77b0e161e6a919c5d10d0105161298ace82770514259813aa4631ed48f751c9891a47228cfc48d233d15b6246856c91c3238c470522f898a135c3b247978c961e5a916c72b0be21d828e4c709239148ae4338340a32712342a59192a20f405c0f59106a4531ebc79b52279226219c47b880906821d0c0f48142a42b116c8884909a42a242290bc4ef242d4896900873ea44708d416251b3821a009a089c113236548862ac812f02ce05fa90fc4d509a60b2290ec7b704be0d4290dc1612421478e29c876f23c5205640a891102f2486628987a6a40b14f49025217827e03b439f5215921623e2163c301043a0b1616284d7058d48163b7871d090a13843769204a3ab475439d4895912a05e2909c31f2423) (ReplayFast.packedGroup 6 0xd349bd462d83664d6c9ac878b0366064427e83a10c594de626284c3063e2042316c1b326aa2b4c9ab90f90dda1dbc31688b2a6cf4ddc0d9523d8dda480a627d367189d1e2e3c581b326f24e045b291e11896484c62c51e1830a2f7408b855313a2274c393831d18b205843bd938523c21e6c37192a5191a2f5478588f70a2644ec91e51e18ef60d1c3d9830523c232329c2c85710aa1d7c9c1c91723e14e069c0878aa423059c908538183664dfe9bb81911582484e0b09212a6cf3cfc89d91f126cd4dde9aa93771e214de69bc935aa6f74dec62c81610ef64df61438304a6f746c462c5379a6aa43e445882e726ef3cfc89d935f23e24d829bac6170b354dce2ef8bd48f1706cc9aa81b30f164dc60c88ad2858f0c7c13982c706a14dbe455887d06d54ae600a92b8a4071dbc38e9202a6db45441b5536b85ca17a43a2536982aa05c29b3c18517c1314610383068f1706cc9ac8c5103664d6c87c88b307421e2c9ab86ed26d11e2e0d990f911664d9c3c59360a6d31dbc316478b83660e843b7862d0dc64da2316c89b224614f424c849d0f161e1c01d830d0c5e18b442e914f06d54da63968767032224bc2ba8ac0a6cf3d349af536583222a3a9b1c32506a14d860c88abea6bf06440c28aa6a6bb076c8245359a6b22d8c2748c84a6b3138c26e8b6498a34d549ac935b21f222d445782d105ce17a43a2919f0dda31429adc19115994d66179935783222b429aac19115954d4e2de8382873f0e7c26c53518242474439388a5122d4d3e1b08416a6534ca40bb534d918621729a5c3e9082d4d26463804f00214d1e1c9842ea68b22bc441911ca62f18bc98b83fea6871ca437053418a5e105299fc5c107094cf61c58c6aa67714d426e844706c64ada081c10309394ce62a8919d07ca4cde1c285bd08294cd60bf9333817e031401352c388aa0f9496143e1a61a1e7a1efc3e107be0bf2884c4552211237633d88dca66309fc370532f8e4e4aba8eac883115e4752996c5c510f54cae44988b6a65312dc2124ac3887a31aa0d9c1b303162b0a993c66b0852109c25b851102ed4c9679f888f0ede19ac3d284b508514c8e296879ea643224c48c87aaa63f489424e531d8cc61e92940d2810f0d4c6e08d87270fc6246c3d253198cf610ba8e6c3b30762125c8e653178a1e1e1a98ac85f0fb54c4e2a99311822205c2987c4b702854c362968416a60b05843bd9304a6171c2c3b152ff8ede1c7497f5309922e046c4525307a4c614ca982c79d0f3614cc2dd861b0cb548e63719238a6071dbc3d2530189721cfa97fc66b0f494bf62698768a5f7192c3e88f36a5f30f9c2cd52f78e5e09dc37052f58a1e1e92941c36125054bce89d8f3f23e347c491e52f189e2482a91dc161247523b627888eca5df166c339c3eb0ce610ba976c6730b354bae3b792e98e3a1e92973c329217d3c2e78591f917a94a9e0b3817e9103220424c412b82564a9a96cd2d901da2f52967c31d259e3c2a972c4e90bce0ecc1d884b7096a04f424b873aa5c71c743d352e186c2104a933c6e324cd464e16e9192a5bf0e4c21852dd89e6482a96dc3e908214b6608d82dd02854b5e38e91e2a5ab0e2c21252d380860e028eac6ed0bce4752968c5bb0cb1239e09888e6a59f246c3af817ca59b13ec3dd856aa59713ec3d8856aa59302f421952c782aa4a8a962c87b0b7a17043cf52c38cf610ca960c76f0f0d4afe371879ea57b14d437690f9224b449424c52bb8936040e8918102a57315448ac52b78936448c459855ea4fb14ec1b1927d09354ad60948026a5670c54958c71d255f1dbc3d352ad89d21592633cc6707a94aae04b8026a553178c3b352a784ea03ba94dc5c1070548069008498a52b0f9421751fb89c61bb429e849d105e448c25c91faa4a30f7421252218a6a1bb48ebc55f224a12728bcc12901dd242e48584ac85fb1f7c455406580ca0bf414c511da23a1cea8b2c62f0d3145563718bd4a1ff22bc87f910d06c21b8c25651418f9e1ffa89cc6ed17a944be2ef8564a23b12d41d6510d8bce1d1287fc883115e179c1d684b50e8531ae1ee842298d309cc1624c6789a61d9a632c0470705318e314841498c310142994c5f82ae49ba629c7d70fdd31163f980a292271cb43b3490b900a0a7a482c393079d240e331843491fb00fc02184a691f704c447ac05b09b123b62a0856a91d3098436648e78256009a471c62f07fd0dde24683768833067420c41658ab20592425c535109523762ab91d691b70b8489c48d7839e44ba3eac19f0fa923160ce9154917706748bc419983324502137c19f04dd09b60cf826c84e3067c138426b833e09aa0dcc19b037107be0ce81ee83ef06740fb436b86aa0daa1b6c35506d90da61aa8368893f121424f449d890a127224cc48509311f8e45d87e28faf23d43eb480191ea20023f4c8f50fd122a648288a88fa724143e948c1920a23b2446c8e31119229647e88a4915f23f447d48a79216229a445c90b111522b648988ac8a2b244c28a486590ca237243fc86510fd1fee45787fa9007236c401457f920615fa3e7c9030f9d22fe48188d68fef240c3fb46db91d21b6a456c8e70db515fe45f857e915723142bf48a9918215fa28ac8ab0a29229e4568514897722a425d48a5914a12ea3f1c8a7097500463f180108fb71f6c00847d78fae)))) (q (q (ReplayFast.packedGroup 6 0x38caa36c059004d51ae1a38e8ca8d30c7456a54678ba2155c30b86a10d015196341942ca8c7190c2cd54618c9a1f2aa2fc28f02e151760828152a8b71494a2cc51702e1515e14a8170a8a714942919452a8ab1da43b285f122e54d9626e9364a8a709cc18442ad855a3a9c73681dd1c190ace090831d270a0aca156c2ad1cfa078470442ad83b2079c70b42ab855a12e4155545183ba078c799544f89fa1404042544d806e512e1b591510135512604881f6a88f1ecc9355445871611042124d6b819626fa6afcd5f1aae11046b55443889611142268d529abf10f42238d5ea85b185c32b414780ae051ca16544189ea152c38491988cef19dc1cc842ea60f153c983543f878e16dc021838498cf13f4633543d90f60f42a1dc4e5282d50e627285648f33167c3cc5437888a19aca1b87a5096212d42af932b084550de48c891b1126465c21184af0abd50d633591eb0e4e4c82a19c0430b6e0f1c1c154318c3a16fc107865aa85f03742085135820e129a7f2c8e1116d3c8e1d085fe9e2b16f42e08572992332440ee81d103d23c52648cc9103c6072c7914c919fca3c5a639cc73226a3242a16c03f010903ae14f80eb050150ae54085e714b950a60a5807ea84f05b429954258346070c00f9100a3af13748eb54238a6e494a9e5d3cb0e853f960eb8fe4a4a7139c2f492530ac15086550844b1531507e2738560825314142af40c189aa04a409680c10861507629b855ea83714dc225855e818f031c060c0c1004d50660228049094d4f0e090871f09ce0c749e19267a70e15828a0c02d24de05f4286815902ae013c45280f906ae45028eec8af237a499a897c4e7089a44bc8ee54178a72157aa0ac80301f1504e277813ea4cf13bc9338bd4a823143c2115267a4ce04faa07d1010f39503628e851f060d502e3b7873f23f21e92a04c393085a0f5a330c3ed004d15b621a843309aa14bc0bf450b89e615b2245c0b3016e009a1d1c4470a7213a4948813f005a0e8c1d488a30a16122c1ff862b1156198407c52e5a5ca43daa03c39b017210c2a02cb8b089611145c18b85233a2a4aa01c7b71e6d500639391e2820714d408151798e4e0aba0b1c16322f118863108560a7ff07e410b53fd8caa1e729fdc42d08fd4fe61ee8426a7ef19343ce53f583f20c029f9c77b06094ad609692b4a3d711241ee838b23d548963769224a7e301a41e85225a44a12629f7d1430fdd4fb623a83d2a7d7193410d40e981d204ca9f0c4e727c14fa632682148113045c04453e7808e21ea9f2c66b17094f8e28385609e8b3d142af53e189c213bc5de43c98a7612721dcc3c9077213629efc5d50ba613629ebd3d708614f7629a849ca7b7137427184df17454f665e084e91af54f5e121842ea73b16d49ce53d588a210429d4c7272752157a9e9c11b027d4f4677c87851dfd4f3e1b1849aa5271dbc94987a6a79b1cfc9e5c5df0abd4f26376931ea78f13bc45791bd0e8612e409f53c5812607ba9e1c5090a0e22529e0c32122294efe0fc8212a77b07e418453bb89c21bb429e931ea3871c9c8e18916a773452442053b78726116c1eb53b5862e04848d6833ca76711a407153b1a6e615822b8c379021e15c29aad355079d4ebe3898572a75b235431b52fb8a8a11ac97d53ab863e09cc907538f85da1cb49c753a9922222c29d3c5f10ec54e962a7864b081d4e8e376873ea74313f42fe83cea73f11bc07153978fbe4e5a9cec5b30ae54e6e0658436a72f199445553798afe21d28a3c61d228d4d6e39682ed26f209cc3b3829b053201142dc916c8aeb06cc0ca857493a3146c2b545758aea06cc9ad89d0a6bf1edc385835126be15ca9add35b272e4e661739376a72f484c62d5377864a48729add37726b54e2687c9387a5e622c29b0c45508654d7e35c8762a6b3154c91a535786420c129aac04310f5313e1af853293a34d649af8c4f03664d544e989d118b2058418f827305ce4e1c9b0535583664d540d9819115a614d40d9819121f222cc89193570dda12740788ac1036605849b0c31f05ce09cc182829b052e1df42e18718989f06cc0c28c4f16c62d945b48b431e9a2d62627d35f036606146278c85191e2f746258c8d0ede1bb47854c4fa6be06cc0c2935926c22f6c6278be2a6c34d7c0d9819126b24d846448c8718921c7c9c45361a6c206ca627c1b321f222c445a8c4f115e1bb49cac71d27270b9439f538ba272177c87c535f836615d49ac938b26bd4e461b08410a6ff1ef4176937ea7170bb40c88acf0f7a4dfe12f9362a6bf06cc9af937f27154e3e3de8f52a71b0bcc1a8538b99123214624872727130c748f1537f836606449b0536784be0c841a85361a6b62b4c7a69360a6cb14d42af52e5a27e43e22bac1b3032a06cc9ad81b326fe15d2316c7b3246915d62ba935b036515d60d9862d0aea140c9b382ed03224de456051d5a3aa04e48864575836615d49b281b326aa06cc9ac862d032243e445988b5224622bc44191bd0a6a2b4c56286ed089a1274886813925c94e1e18082c501fe04349c0c20526f706ec01345758aea4d9a8f0c31f125f09cc907878a8aeb15d40d9478b82c205c2163c2e7058d15d60c8892f12624d5c56082ed0e5a058418f8273060a0b143bf81bd22e615d43b3462d83661e2c316937f16ca478462582e726f231628f0d1e1068a) (ReplayFast.packedGroup 6 0x4f040c68b6a91a3514c29185251c9e4f0465182d90a46149472793c1031a2e32422c30f041e514ca2e8e4f06661bde73b8e448c775294878463583ca36e2187c30f0627149414a9458861f514ca2e81b10342393c1998523099e145c25f8313092a52848cc86e106b618d418786f70c763aac0e68e3a861f148c28b879f28ba14949e083330a4215541a887c3061e166c0fe91a88def08c410b463b9c6e38fca5685a7108a3a4471686d9039e1bdc6d09187078e50cc468860707e21a0c31d484583ca07347148d950db20f1c37b8607230e1a0c4224635892a517472783331d123a0473487850b4e460a189ce4f035e06c4a2986350a46145c3cf945d0a4a4f04a358313292e32941a385230a4a393c9e085170f3e3adc16d8d2086270c4c3008e37298e52d2a1ec34728790c4ea2e8333068e0c4aa1eceb7039a3902189d3d10d060c4c42f8845908a095231ac5230a2e1e7ca2e852527820ccc2aa83510f860c3ca1e94bb28ee39cc74d81cd0c6a38caa5dd4cb29763a22a65c635295b38fca568785039a3aaa31ac521099a145c25f8059296a1b0430283d1082a21ea187c6830cf20c3c31a9477292f525c3c28eab03ce073477885d71c75525e7598e3f03ce175c77854778ab2329418e8c068c6b3a6ca4d81cd0bae38ca187ce891d023a143c285a70c1a18d4468885f061d50f60e1943d1c6e39b471281d51cf950f62ab8521099a156428b84bf0d521b043028247049a07ec0668415019e50f2a2ece711d32079c0f281cd1d8a3694a648e30a8a7393c1929425899e1344731d4530591397673187851cb946a633a86269cef10646e24e4fa84a534c2ac8e4f1cee39cc19882eb28b60a4c8d494da9cef39dca2d8e4f29a6133426784d1097e0a3c1498213046208cc7088ed71ba237d49f7c5af255700d4751c08d1d3f4fbc4784e779c9e5094a6985591cee0cc4175945b051e525ca668e1c9cef38cc0e294a71c21393ea1294d30ab2516c72794e50662532ca4d8e729c9f5174a2d8559021a03fca1294d30a4a14840d18e4f1ce639b41988231047a06ec04b802713020b7c5084e4f83465174a2d85550ab2043407f8197284a534c2928521099e134472794b5299606eca7382c9290608c40718217012e1adc0138a1104a628a2727d4d30aaa1564a2e945b0222393c0d1810d01fe065c2928521099a12fca7580dd00b2021473b949b079e08c41ad92aa9cef01640d1942529a6175ca1f8e771d3e07ec11880271d360cec5084e9fa84a14942908217012e009c508948d04a60cec35a8dcb1d463a7c1fc8a689c9f06d474c8eb928ee373c0f381e5047a08fc7278ec51b4a37cc76581f3287e20f475e87f329db00dc8c754eb819e5222a2ed45d0296516aa74d4670d5251e2a2ec4d1097e5172a73c2890582384474d81df1b4d539626784d11c060a2416554cb8ab20cc47398e9b039a0794a654e379c6e38b40e88ea69c6f07340f38e36a9373a6c0f38ed4a8a70a24a2d54258a4614940fc8309284a0a24a2c5425a936148c29281f9061209ec0d39453099e155425f82ad042a380c2d985d7284a070c00f859b0c7e1f243008765051a516aa4dc5230a4a07e4a4d8308a9c7163c0df8026a9c338246cd81e31cf9537e2eb81c2a9bb133425f85d70d6e0f4430254db8aaa1f1c74654d98512084aa6bc05900aa0922a46d48d1da153560ee8ec4a9a714942918315222a524ca6a9475062a1564a69831b13515356a4983150a4a133c26885171422534c16682c9034606ec13a81710512043401381fb0425534e26784d128b60a3c142810d01fe084c16781a526f707ec9bd51a98a46155428b879b28c21e7a73bc5210a2e104420b83cb08de46a270ace151cee076473d83f91b8939de6e583f91d4538566dd83f91c29384e26684cf09a212fc7098e7703b23a7aa49c55929265204a498c94a9a320e42e78053105a06e2a67ce091c8a37b474280350b5e07d60f981f511e1380e7018e6d1c12071c7124e03a99e380c0ec8e2ca99f07340e28e0ca99b071472054cb9c66369ca64c5d7298f01640e154c58c1e07da776ceed03ce3abaa61c1e91b2153061a68e8ca97f0d1473954bd862602643f988609c7f3acc0e68e3ea9771e1474054b5a97652d46d754bb83d2079475354b9a97207140e78d90a97336540ed8e02a96f183431b54b583ce07a46d0514d8a4a148c8a654b39c1e39c40e28e30a96352c40f581df1c2d52c66d781e11b2152be6dc81df1c3952b671d87851c7d3bc677587851de14ee69dc8254a7a34f4476854aba95652b470181dd1c6d52b60e881c51c2d52ae7048e7d03963892a54c5230a2e4fdaa53c5250a2e517aa52c83b10be0c32a51c5250a2e4c42a50c517097e0a2414591a0a93f0e8423c549d84b25222a3ad4751ce20cd4736549b8a4a145ca4cc28502e1525e2aa87cb27d61f1aa4ac4e51a4d524e2ac949186360c645f253efa7de0262a47c7f3231d52262928517291205c2a46ceb706763a32a45c5550f261f22a44c5550ab204140cb5487803e166aa42c76f223d520e26784d10ab20cc411e82caa9030c745fb547f8ece1f1aa3ec331044a0b2aa3dc09303ed51e629185550a2e1f243e5870b0f3d51de71882311d7151d619b83391d3151ce30881f6a8e315543e182f30f9151bea37822b044a379aa37cdf5044e)) (q (ReplayFast.packedGroup 6 0x522ca2d8289246d23462df80ed0e8252242678555097e038ca2d86bb052a1d9c3e542ad814a0c3c20c86f7193623441568e0d006a0ccc35a948b1d6616bc75148d1814a0c3c20c86f71936234470781d91ce1234605283330676380c15694e90d6a522c7448231299d1bde19988d10ded326e6e58dc50676373a468d479291203b446886c10b721d0407148d18a4a145ca2b8523099e155428b84bf0f3e51fa3a0c04122d91bde199947929121b7c06e86f70e8209cc701823f29921b323a0c55906620b0470146f78a42145c199948901da1b7c06e84150a4a133c268855905320a5c01f80ff0fca1bdc19882cb034606ec11880971c26009c70a89c88def149429183090462380a20cc30f014a0ccc292852308321bdc31dc63b043e0c2237bd48901c2036c2928523099a133c2aa84d10a2e12fc0d38171021a03fc146879f0d7a1f2c3b3822500ce16cc2928521099a12fc10f8097004e163c1ad83d10c051066199855508321f2231dc4cf09a21564a3e441986660984a44430f861e374c6e583351b9d0c3e18794750831176e18d8bfa88330c3c189ce731d360cec75c430f86665224189830f1db10c4e06d8313035210642ed94b11d35176e0d485db066a36840f18ea68bb752c474c4419811a0ccc2aa86c30f961d3c20c8e9903be369220cc035083216bc74f44199dae0cd4759431381c2036c19980ed0a42133426785550a2e12fc18986bd29161f2c3b394e90b66176c20c914507a2104430186358b16196a20cce11066a3832189c0db28f2106436183132962383220cc5230a2e1e7c20c45db8aae14842668517097e36947608e0f1d96107c8a28ebd07a210441fc83a71aa510662678555097e1f1c3e486c30ecd0c3e75b83351da103b60768257293903b6727830f01da176c1488419069a36e40ed8e1c8bb703b4727830f05e60b9c291852527820ccc31d87411ce2176c31a8ddb041e1bda2edcd9b1c1253840e48e25068a39c46ed85db1d191d060768e4f061e0bcc1738c9b043652e43a085d70b6618040e194dd0c9e004ca51887a908b07f40fd94e3290e070a3a0c7411b5e076c70b474183ba530a31dc30f1c9e145c291834d0f35176e2eb88448b1b09142ed868081db03b420cce4f29820c3a076c0ed1c9e0c3c173858d299218ec3a093d108320d146c847419c9e0d34187463b9c9e0c3c1a68e4f061e0b9c07685230a4a4f0428b879b28ee0d1476c458d8b1a18d618783451c9d16362c680ed1c9e0c3c17882e70a4a134431d81d111a218d470887411c652346727830f05e20b9c29284d11c1e38c43a0c1a1035e0a0c147805901de070c3a081fb29c521062ed81c28c6b03b42c6863b03a2393c18782e7066623440d281fb193652ac6dd8059046608d40e18de51c32163c34682551086210442691571b1a0a1431a8033231d363670d829d1c1600fc36c802701ca09c264dd4a7061d2346727830f05e20b9c29284d1042606840d78283051e03bc3a08dbf22d638823a0c059038601fc2ed94e30166092a31dce4f061e0b9c29185252782385c7628ed50e82083c31d47418a46145c778879f28ed1636727830f05ce06a41a6841881db393c18782e7052203b473894b31c1e5324a6a40ed8b1a0c3c1488e4f05ce106407646359bf207140ee8dfb299238022c6c30f05261344292828701de0a4472782f305ce145c25f86350f6e1d04a5581a300b2070c10985810b1a163c0fd871911fa009a3a0c6b5043518d6187829128e21e4c10d44199c3a07140ee8e4129923bca076c30f0526149414382910dc6393c17982f105ce0b4429193c1066639a46ff94bf00d2156420c85e3299238941548ca316d62f9438e84ef022e050c07687408833382401c8e7d0b4a45f4478430f8a46149472793c10aae133c26884bf061e23440d081af0c6a1d9c3b4828b052a1ef420c8e6d1cfa39a40ea81eb1c4a366c02c8347059239cc0e182a30bb6326c650866b1d091066268852501de12fc2678769066638dca5a8059068e526c16481c329c607eca2e841903ce18ee6ca8e58883310646e546359c8a38ec727863b064a175c0e18059046251741998d8d068e18d420cc4191c9536366e581e51b19391671d8e4f0c760c942eb81c300b208f411f82311b3639147428ded012607cc41e87f31b8a38fe01580989c77393c31d83471d1a393ca1e863b91a2393c26784bf061e511c2918525278213441a8874f0c760b34a2e8d911bb652b4a3b8e9b039a38ca6edce731d1238ec7404d91841e519c123463b9c9e0c3c1a8874f11a206c40d084cf097e511c291852527820ccc2eb8d911bb651740e1801f00be516c14486e10b36182c0fe824b28ce38fca3b863b1cb938fe7398e9b03ca369a71dc78528ed38b65c38f4d168d38a61ee876f286d376ea1288d09b2323442eb84cf09a2016473181c291a30c3c72782ad1c061b7c2eb805903860c941a8874f053e052c01f819100fd0c3e727830f055a380c2eb86df00b2070c19283510436211635a81aa8dbf1b7c4228e0903be366a422c1e503b2364236fce6d1c1a076c6d0430f9c9e0ccca29830f041e21144688e4b1b96024436f8e37296a3a9c02c81c30bb63bb4308868d277207da36fc6df068e3ada36fc6df06a136568b58dda8dbf519c35a86df048d2346a2988d105ca0b6c29185251c9e) (q (ReplayFast.packedGroup 6 0x12b295ec18d25794b7e0d082969627111c5894ef189ee3bc295ed2fb26be4af49af92df0ef6058408b871d26d6336416e9385063a0abc1349356a6d71c7496793c311623cfc96c831502c21dec18381f918994d7e909819115e90dde2798376a5f7064455c52df9a2e4f0c65052db8aa6044438a890aa5b320743d352cf8a6e36aa965d3c315c54af65e293c316f14ade920929ba37e36aa83bc629257d21b6470886c9dff1bb477f48c989f2116446448d98ad241da442c31b122212cc44248a991522362910d13b1e7e4882640c1610ef64ef22eec31b0bba144c64051f3823647ca93ec1610652445a488c71d06360d042e388670a262442910c31b24234b8c289926ea40341142b49048a3cf44ec79f817b0a264b8a8ebc32918d146a627782e30e85464e1fe904e921324243c3518788922bea8c1c161222945f61ae848f09b118d60d585b30c6945ee6e884f725363bc26f8c0b7037637c28a6d08921220ff47cd51359f020fe4822510da1123e6c1fc908ca1af057c1f68096a12b069c0d182ca9fbb42547ee8497211137c61cb80669bdf37c46f784d8a02f112c21f8b269103121429d88a68e8b22041d6473d8e7a12c43a24fe98cf64d1a77fc53b09c2179c1b192010e8937ee2708dfa8dbb0a7c14b86dd05013bce06189c0934326744d08026937726ec4de80269de3041c8ad4eed817a3b6622e92de9daf1b8c31c4ed58cf64442765c53f06c64892762c6e31d83151c278811123413af618c8ad49d7319ac21f869c9d6714ec9e74eab8e3a502a753c7b525f53a8e27792d89d3f13bc9b54e9b82424b3a74cc4df24f93a46272910c9b4b18746d24e898346538a742c3192901357ea218d5e9d0316d48bd4e7d807e50a273bc1e128a139ce29a91d69ce34f849ec4e6d85e64d7a734c4dd2579398e2779192915b15448f34489891222b236dc4890db5326e2e08c9a9cbb1dbc7894e598aa24b6a727c32b2421392e26e8535256d36362788d8c9c8b15149654e418ef6479271dc66b28221ea271bc76f0636447a330c43508660e6c3304e338aba113445b88e10d3d23ce24688f29c6311041c584229c4b059c2ac877b0a9e14ca710c35b0a9a129e08884a69c3b0f74a224e1b886e11e2700c35b06ba163c2c384f31c0138663d98e178e1615ca70ac4e909c629e2707ce0f13b9384e2c985871c1a1964708c35b06be154423784109c1f272431789d49c1b15446fc4dd18a9a3742705c4f10a824662701c35f06ba118405e84309c0318041e74dcf88d2373a6ffc35b1ba11e063c085329bf71bb46ca4df986b60d7c20b4df78aae378a6fad0d520aa1a2486b4df388d210426f3c5310f39372ea158a7e91af32446e588d71fd2076c7944de584ae4d8a25cc4b902f1378e2a9835f091e05843bd85329ba710e46df8dd31bb7376c21e844714ad376e531844114a9374e1ad835f2749374627b91349b9f0d6c1ae807d09fe0f426e5cc911e723fcc0e490169b7f0d6c1ae93a09b7714048824db989ea36be2a684a69b4f1404247835d0e5a049c26c4da5841a196a6d0ca3b06c629026cdc2e3282502d605a83ed0861365629e92810939241622d89049b2307e410a8d8f85160c026c6c541094d326e25183848f1f07e40d882128f131e24283878e91a3139c910481d8a0e144c8e346f7903a24743d446df831a15d233ac6790cea166a076c2ad01da06ca31dc5e10b35189e0d381a506110ace39382b28a2f189c2cd44d18eb61f2a267c05900fd13368d68340897f13749334313a8ea0c4a156c4cd097e0ab419984d10a2e516c18985250a4618ec14484cf290518eea7586de8a2f37c46f9833b1bd913461999489099a12fc15680d501b637d46f88d8f0c76077c6f244cd897e0ab41999475291203546f883351be512fe15683330a4a148c28b84cd097e37d426886f7292513466fa80ed229a156446844bfa94e133419980ed0ab2134425f914d11a30c6c5e944d1899a1494291851709a21bdea4c830489a3529c2668333292612fe70884bf2912369c06a81db1ce51336292851728be1332267c237061113361568333099a133c1158de4899f0ccc15684cd062a133c64d8d8f039251ba267c333055a08ac266c4cf099a37b425f8d9b039208f471244cd899a07740ed81c51bee363c37b8de6899f379470484cd847a52e425fc5550ab2053c0678196855b0ccc29285230aaa145c15688d1099a1f1c175875b0ea612fc0b88285051e0c14184821f046252aa25fc5590662524c292851702e20a3c25f44cd91a20ab4052833301da149429184cf0aaa134428b8d8d02e20a4c142828f0dc21e7c18284bf29260bac16781bd0f96068c35e863d0d4619142cd824b0046082225fc4cd099e134425f8dd11dae4fbc7084d8da912149429185590a2e05c40c58285051e36341988309043e08c417c875b2955363629185170a4a05c4149879f051e155415d82eb0f961af435a94aa9aa700d474f48d1855a149428b8171051e234470e4c9b8aaa15640a780db032d23466f185250a2e2344149817091a34fbc77f46f785765322156c2ad0ded18ee292852328b60a2431d46f7866603b4a46948901b6516c37b81a1052a0a2491b85b91d6e36e40f58ef28def52bc75b4419888250e2187c5b90e810ab620c830f014a0ccc07686f7055a06842df88d10d6a) (ReplayFast.packedGroup 6 0x444619516b8c3a195a862c58b0cad129619981730949424e26184c5059140fe02a807ea01f1c747f1c76f28e130ce0ca8c328b23160c2c887189d471c747654c339fc630cc3c1833302e60fc4541862f03224a34849834d068a0d2490e90ef217241ac862865d05ce3a8c1078fb522d640fa751d00f03b63a8c54f5093a51a0ccc0b98a830c5e3f8c619878307e2485c849829f277a4f46108865ca1270d4414f9093277b43bc9e89090a1271e0c39a85bf0cae50b42c581ab21260c949de53d18dda0b945de528d866605cc541862f1fc64f84619878307e21cd4371900d27a20b441a68349251a419c873868d1d554f467f18c33066605cc54192170e6a0fc43c1900d0dc64f4290ec6ed165d403690e945c9fc706540c8849518660ccc0b983f1150618bc90b93ed283a3f8c85a834920ce0b9c9ab900d00720c3442e9143100223c407d81db0dd63a8e7518ae0a83b1e0c2a692c90cae187432e93570692084a9abc54d05224d5a9f6d217066605cc541862f0a9a30cc29f83f123421b8c9f693d18c5e424429f93d106a2095c1728b64a7db1e0c32e825706a24f4618a93a1a742241c9605093a092424c346908ea77b0b9416d8b76a59316ec2de84aca43b16142c88656a42f30cc39a87830f8530ce19981730d0612960ca92bd094a2a0c61993d1259203c490e871f05ba046c9de8191242e2af29dec1911555487690e8191157a484c554521d83222af455481110aa61edc273853701e20b9c2b088b111663cfc891921d062a4b8c3b6879b17fe1b8c1e452c983221dbc0788111156a23446fd83f71cd130ce0788b5125921c7c16e811b186630ec90b8c0098670b7438f80f12776044461952c997de4b249cc8c3aa5932d44078811128ea30ca541ca83277a4b229bbc43d28394b269bb92c8a7b3178c03493eca6ef2a0c16e84ef094a03c48f9c31d23e52a0e2528a8328de4ddc0c88a90a6ef4af42528a8328de4ddc9ec82e7063e03fc086827324260c041628997132a4e029ecc2e727b151c6484873ea7b30c7c08880ff021a09cc18082c5034a4f64a05c98b27014ddea37940b05ce4ddc5c7540ba8de0444a05546fa59e139c07888b5237a4786172924095072a0c5bb8b89063e09cca384a83a57a1294a2d80ff021a47845418cdd0f6e4f9c149936695070b9c1399213063e0c041628a8515064e028f0c4a5021a03fc088945b09de03c429f91e128ea3344139831f060251bc16254758e3a0b949dd546f834a29e49c05217a42e1b8c9f351e185a20b9c38e93c919a11296252945123c21294a3792c8a8e30c040fc8b64a8df0b74a35c4ef02421c7c18e938527060ac445791bd1cc6075c0a154678a9a4d5e8ae9356a8bb16ec38c545b83222bca9c1c8172705516616e871f115e21545ea82af0dc609a414d5453873610daa28c191156d4e960fc824aa593064454f526588c619ec964424783f2091a8f0c4a524ca06448f08af2a4cb0644570490b8192009a252d3a5257a12949e184e70e3e51445a58537088e157c45a88af24ca0fc44858b570f6e4b6c5a791251dae1dec5a3490b8e3e2d2c45a88af24ca0fc493a86e30dda2d3c2a6890aa4cb0b4493254518322514205cc39b017214bc218545189ce5144a0e8447155d514645a88af1cc617b455753b18a9a12b2252d3a5257a4f0c9e8819109ce4ec42528bd50dc62af43db94478aa651163cd94438a6205c2252c5370949509629b8560a763139c29b93b10dc61bb48ae8ab4a8174f645c353d183222a329d2c191257a4f44a05942523c22a4c1f8854d05ce4e94485543d835e086aa15c63f0b35509656a94158a9a1e2aa05d3d122ba502c8f08a93274b1c7427386e30a6e4e92095c15d0255502e9e8915d0dc6153427385370ac21e2ca058b6aa7a34f440c8942523c22bc23edd4150fb54dee126937b049550a621e8b24a84b14dc2738561285215d4a12942b16ae484c5a3542b91623cfc9588315125e2d1aa12c53709ce15844588f3f284a50ac18a831f068e4b8c3b68c070aa64fdaa15c26305ce0d443db8abca85350a42ba832504c60b9c49783510f6e4f645c7542984be0b9ca129363068e1edc4978af8a84b14dc27385610dda502e45a88af27294f460c893d0a7b31bb49ec53d18e3a4f426c8c3211b214fbe9be921ca72722d445786ed27254f4656f8ad527a214dc2738561116a22bc4588f3f15522b9c54893e725b21b8c18a873f05a248729f3c7b723613fa622d8fe8a7a314dc37693d127b22d129e8c4e7274b158445a88af272534f621e8d3ca57b4af40c2818316094af695e93d127494f663b784e70a6e158473491ff11660d9c89183f3241a1d660ab830d0eb203da9e8c18b16094e9695e8d4718262e5c9d28d4f27a232c496788b11e7e1c7496c8cef062a486a9e8d2bd1826351c9dec4e70a6e499a9d2d2bd1a8e4b3c45a91bd115e4e9437186ed1a8204448ad84f3249634aa9d2d2cf116a22bc2739394a5f716f49f3488180b2020a1f9c89b224614fc27086ed09320fcc4405125888e0d8c892855ea57b4af497d46218e3a188295ed2bd27494ee621984370726120a9d2c191166d4e8679f92b0a6d7095c1a852bda6d64af40c887830e6a4d7e3e193a0a3434d7c8d053a1858e2bd21f9c3f30f0d4dae0c892caa6bf13cc48552bda57a064459f5357900a))))) (q (q (q (ReplayFast.packedGroup 6 0x7e4a064efd8e3e0c5c7314ed785ae0b8c5be480b887a49421c8c80b031e0e42593c31d1929256e1b18918894b14ec1b185e709492466270853b093123262a6810702e122760829206909f0c2428e81708fff19340d946258f9a3bf2252c4eb0c490e461c887ff101604142a9889c87230e4425288c90ffe2cec5978b370a7e1bb4a3547ff8316202a252c4a5109e202a1c8c4a5101604d476b884f1192464427f818b1676256c4ae8b2f0a7e1c743b793cf09c21bb448a89171232246c9d0912307e622bc449875f093212740ab81590e760d8401d83f701ee178c3ff89050f9e2c9c08f839101524a7a8c8c18b16212326464880a9daf1294405884f11923b5c275880b0a7e0c6c95889152246062ca308b2e9daf062c59d48c98a9a041c0c5889d8f162bca446c12705d2054a427c18b16051c4e38987030b35202e2528ed72322202c42781931536504c18d888d152e48c45508a93290210fc335871d0f5624644498c6b095e4a0c48b488d86361c7454d888d154219ac99091ea911b2a6c21d84eb07ba151c3da92f1153a14ec1b18a930ef646c437184990f3a2274314888d07fd213ea09880b0326213c5508a930a8e0fc438e831b236e477c54b94bb11ee0b8446454d58dc61cea464c39308b213e454e84e10e7e1d0c37185e31192442aa5dc71d1e7e479ca5d87aaa3bf477ca40c2d724762a428efc71d23be22bc547938324fa2a42427c1932826202c1f892310f6a117c54b88ed09d60c6c54e853b06c62a4c8d891af0dc642ec24c884f27060ca45485191894a464476b54139016504ca4054a381e20a7a88ec4f908b215aa312c499113a448c30488f922390fbe31283eea827064c8c8880b236e504c54e546b8c5e4e82a09c1930a7e151c9e78a93122a058489192a31219232646485bd079d4c460b09310a79f0c6c95853c991060eb29d0c31b274146de40581931dfe2a4a8c8c80b03262a52807c069201d443621c910c856f0adc26c518789e246da807c4f9072611641e84e998652528a436c35d2321202e436880b02c2045c2a3922110124a8c6cd480b85ca202c436816109de403c74c871d032613bc8c39283915e17a43a15187a7063a8e91d8ad69d331c740c9854716023a8c584480b85ca3a640c9886d201e202c9188b04901713e42a391870a76058440584711a9e4a8c8fd480b8e3a121408b84ef0f1603c4a09880910161f74451912312020e2424d92830e85461e0c98b00a01f21b477fc16129a93a8e29d92a327913a66436816129aa151c751819305ca3bfc8c3811709de1e2c0788b011d32504c40491bd29b93a6629d85e7279e3a6489184b511f2477a77fc2e509de2c0429d8eff1a5e18bc376900e9dff3bfc5844f0b82c251aa751c2e510da064c0b094d509de3a8c5808f0b1a561ed438e91b10dc61cfc47b88af29bb48449c183152436329a785c53b06c63c2c37191b10f6a2c12785c4ef0932448c47c92089d4721b40c9816129aa2c2458086ed1d461dbc7858ca729b709cc0d9832927e93a8e2778ea2a9ab0444a35c54702e121b6913946a868721b41a1535582ee144c97448c988b20e4c27c935511911e661ff87990759534e73194cd90d60d02a5fc0a7015218ac17e547185c613bc38e831b28e152ee0528663222551ae0c98ae8a8c31bb48fe531f8c5e1e1a76bc4a528d62e54a5d94cd179252fc90b8bbd0a760b842a99217177a52cc07893e10ef61cd491d8b770e3e4c7c3718ed728c2442aa67c64d22155336a5d946b094a2e5490b93e1177a1bb438e831b2562532e48b94c3915e0b8439f54c18e3e0b5c39f54bfa8d62d92a5dd46b171152e63978674a96b4e0c731c2e3115e46f442a8e62a9670584a58c55302e152be171811724224e1447b88091cc70ac473181d7081952b623a80e2a94f0444a53546ba44e51aaa51c27327e9528628e9442a8d70b9425294a3294248eca358caea94b14bc0b854a3822e12941f88d4b294a32bc38f876f28ea3c2c13494a2a9570c7465754a78e2e456aa52c4a51a9613bc1f894a104e61c74a51873f11ee3cfc0d992b1062a4fd2a51c6e30dda34fc0889467053952862528ceca42344ec79f9210a93b1c44322879ea937117488854978dc64572a49c31b19d923ce47388f2894b0634252548b8a4e10daa44c5870b1e1802862c58121891e062cb859306be1e02a43c5870b1e17faa41c20d0cb952060c98aa4894b0654252547f86c62baaa3ecf3f0f554cb6024932ca8f30d8c5c3537d86c601c47ac51af9e2a0dfa619c1610aa61dec1a6834526fa46ba252c4a528b605846198333064251de88b8574a8eb4e1418e82aea8e31cfc47b913b1e7e4864937541d82ba0a02075c0eb053130ce61986e31d82507490bc16128dd12962529216a83b129461986e30a9a50741a68d1b0f3614c4a37c11128bb15340b8541d87e230cc37193bd8a9a04448d04c33832a044461948f3872e23ca104c61d041139060d081a5042530ce2a684a507e24ef40c88b3b18660d3472053ed863a327a9dec4a5277a0ccc0b98a830d061cd468d871525ba17a4303834d21d54ef62a684a507e230cc90bc191167530ce38a91a0894b065425292170dda064459744a5832a1292486c4e12419129690b8c33094a14fc078862f0ede37ec3c38bbd121a4a364578e9ea43b16f430d8656a42f) (ReplayFast.packedGroup 6 0x4adc17182dd195915d62ad8173066606440c685750d062a0c79b8a99251a4d544cb5393a1f22e1a946cf37031a064494649979e6e06340c88997152546ae8cb8564932f06440c68f37132e4a32631c4670d99265e18f94f302c215440c682e7025609cca86830506020b143b6852d2a6a03c4086940b18c6265c9c04f378ab6063419981730aea1a0c54181911e6e2bb40c885750ab6063419981730d062a0c9e18f372356484c64c81610ef64f9c19093eea357156c19981730d062a0c576855b066605cc3418a8323561c74591935f16360c7c088892ea3574f0c56d4f378aea4e4c9cc8191272615d43db8f370ef646aa9e3d3c315a94e4e0c89393278e154438e855b29764d7c9889536a78f06449c9871d278e4d7ca86831f12ae2564173812b04e6475c0dd83012a6a46ce10291b2a78f06449c9950d03224e4c2738b3521f222d4a9a91bd2a594d861f29360a7271c742738af924a222d48de935f15e2045ca98850b24e22baa9afc4e72726494293ac4e724a222d445786ed24e94ca6447913b0a26143c9945355a73215d2965c10d0f1515d62ba81912596156c2ba81910e6a4d543c1935ea6ab15d40c88b3f24262bd2901c3e508a2548287fc4e70bce541c22688b5278e43fa2bac18d03221cd42ad857524064d543c187c3058e4a329aac575031a480c39a950929c20584190911729f1480e2ba8161032254bc9aa946f09ce494445a88af1166226c4588f3f0a72480a9aad355022250542ba5355a6aa54bc2ba819128ee156ca9b93c329762b6c2259539aa6639caa3bc6e32a5e15d40b0818d03220ccc2ad94bb23620d1ca3b5355aa5e15d42a89355262254e2a9dd0a90f0a4372a9cc4e724a222d445788b3113622c479f85390322480e90186ed2a6f4f0c56f53558aea54349aa553582c2468a9aad52f022e0644a9a844d088a4f0c56f8ad915ba43e444991191162198c052913b1e7e4d52a9ad52f0aea139c2b288b5237a06442ad94bb2a4a54ce07894b2aa5f15d439a95098ab6484c3e182c68aeb06440c6857515254c5e1b093169217030c48545758aea0644576844b2a1254cca9788b0aa67139c2b288b5115e3a7c0c885750dc64424578853524a70b9438e9252aa63139ca96c0f123c115d60c681911526139c2ba925111620644a96952fa8d24842a96c57503220b9c2739251116a22bc39a855b0f061f0c17285e91d3e4adc84786ed01e2181c2858af0a51b4f0c54845758aea06340c88a928aeb15d494655298aa254b292fc5510caa497c8d1528d83222be48d58191251a2bc438a9528a51b43e494688b4aa5b14bc20b4575832215d48d5c11709ce1c74a34881d242246aaa95c509112915d637181910aea2be4a94c551022212b4173829f0aa254a429891a2aa531e7c32a9144a69f19548d1855101e24d3c725552789a6019a2bac19115e215d42989526a723154407893910935549e87c88b5237a1544951952589ce47822bac6e30aa206340c8833315f21e7c32a8574aa4706f4126550d8aa24c429dec8e7059904ae07f812aa2130b9c9de4899913205c2449c3e508a24d1a40cc3e50aa619543ce8573082a11448844129903244ec44988b102521092884c5310a5a54340b8467388aa0f9433b8557072619cc8ed864706e644228edc59b07b2476aa90c55106e21042812c5512049547e2a986390dc6409624c849d06c203c4801d4a5082109f608891e50a625172077c27d01dd3d6e7ad900303924092a8ec2592a01546e1cc84d89a7b112c69e55198bc61a628cfc5e9233d5356a6a879aaa2f16f443d5515a57a34d2a88d3e12a2234c4a89d3c316d934c692091bd116a542487c8d30aa230e44699550f85ae0b8c5bb550d882e542e0238c9aaa134b3c1c85507889a1592a6ec8f729ba23fa044c0892482142494d5505871650e4458888f1585540e331950186524e9299cc457267151e6a3c8b82a9ff048418b817ca77f09649df54dd9e7e465ca6e54fd86ce0bf2442c2530bd22212a7dc1af042553e69e18b58a9ef1d0c34687aaa9eb3cfc89d831b25c6144c0bc4df180ea04c46f854f3834e06941804efda1fa3bf440b48dd817a2372a78c64f04ca086aa77c5b70c0153ae1c5843b075d53a62ad8390a9cf017c0e151998b7a16ec8cc54e5a9ca11342208d0aa9cb33dc2228cfca8fb51f445848998aa214bc44c9126a31b14bc4564dfb8aa214bc893837d08210186030918c98c723446fd843918c5471e29c91c69fc71c747f154e3887a33a27f1d225240e0fdc7f152b78a724ada9d1c4e12745129637684a4a62f14fc98b4ecb89d63b2aa70d3c316f953769f192e2a9772cec9e18ae6a66f107c5dd48eba66e10422bfc57f11d552062378412a8d7139c92888bd10e2477e45a88af1162214c8ef4efd822e3bf2a30cc9d0a16325c22690fea78f03c49e3541987222a6247ec0a502f50de62d888f080970de447e941900954cf621d933ca443139c18d871d022e488440e91ab916246ac44a541389ce49429e6c53d12194e861b88dd091e70dc42858e590ae223cc08953018e3e04841578857232e1d7c9805321a98223dc47f913b232e4c068d590fca507193c20a52518a721582918c539240f139c9e651eb89664c028efc71f05ae0c5c09082b10e8607441a0469b88ea1b4a252c44909490d0e1a1869aa36f)) (q (ReplayFast.packedGroup 6 0x26245d9889525c6106408a891b17421d7c1b9817b014a09849d983c5287e0edc36694b909b13a469108bc291d305cc2ad8575032e3a44273867324a202d4a8692e08ce705cc2ad8575032e11bc05a8551116222d4457867323d2192c29688e8932b139c9108b87257e3b5a474cf3f09ce1e7c371871d06361eac39d86630bc623a2339c8b11e7e05cc2ad8575032e11bc05a87370e6a1f1c4ca93cf0ce63cfc910871d0636479c3d580a50cc64d845dd844125cd265679f93cf25c119ce2ba8551016a05cc2ad819708de492c96f88b511623cfc4598e1102c24c049e78f3f24421c7418d91e7132a1eac3399336a6031cd42ad85750f8e46f405a8fab22463cfc2a883f109ce1e2c0789355279e2f0c9ee8e4b0636479c377808d28994b7e0b9855b0aea065c74880b50aa24b7c98892e1a4422e3a96fc8b11e7e4f3c05a527581e21e2a925d1d523bf48845d451d591623cfc9e74d2f9a5e2bea8c6c5e70d3137ee20b841307ca1202697c44d160922b6237864b0826542c3cf40b5816a04140c585510aea22b2527c6e30dda3bc46754a3f834e4b7a456c78b15d102e603b9128816b1cdc095857509ce156c0b98197149e02e445690f90aca541c51f8a411a4e10e42228d39233a0f941c99407016a0dd401348ad916a46f42ba81730ab6065c52780b90aa222b42f38dfb1a5e2dfc6799531116a22bc341855109ce156c0b8853121fb1cd438e87cb29a937ee22688b5115e139c62180f10f1633ac5bf86ed23a922b645a91bd0aea05cc2ad8197149e02e434184e70e6a22b46978ceb19ca2dfc67995311166448c29a84690aa2156c0b885310f96547a697c8b5237a22cc89180b90d06154427387350ab61e2c3e580f1231a14d424e86e3236243f2456c8b30aa2310c078878b19d6339423488ac988714e4459912309ce48348c640b989ce04442858c4324a21594a838d2f0872111451c8a37262637ec05c8d249e6f02f422b8d2b87ca10ca527c1730ab615d40cb873709ce3cdc52792510ac243e428485071726351408b8ceb24361c7418a8894949f15d40b9855b032e34ac45a91bd115e3cdc527924b172d293e45a91bd1166448c52750fdaa4a2e6a695c8b3224615d40b9855b032e3cdc2a884e70e6a43f46778d2b1a821e2c2348535272222b43e5852d2a3e353a87ec8b5237a22cc89181730ab615d40cb8a4f8e6e139c23790fd01e2463429a88ad093a126c37183610826192c323864f19e62e6c527827324820b4491b518d916a46f427391e1172543f623785510f1633ac4568cf3294a47a2456c5352246139c4564f3789ce310c9288551262233bc6798e91a3d214bc9894c438aa24c44088850b19ca22d48de88af24962dfa486c6550f3d201e27382d7062e04848d683410e3e477c2b0850921fa205c45788550e8607441584737a7861cda251c413082a128c9914737900e062c2a8857509ce310c39b80f102da0444990934f27ce22cc45a9123237a4d545be8b750caa49d429a843925c2126a39bcc43100e062c39b855109ce1e2c8d1815526be502c8c68ca127ce22c445988b5260244ec89188af0a6a3cdc48686ed05c640947488469192d502e2a884e7092a142c9f78ca126024944a838cc0a6034c0445a53ef8e2a497a9afc5510f1615d464a4c43900e062c2ba8c4301e20444990935f27cf43e49ccd22116e94d7e99088b5237a2d649aac1171b354d3e273890d05c64ada77ecefd16f94c865b68cad21f222d48de9524988715443c58c42a603139c5b582e328c14a3629c925110361e3293ac6550aa24d3c739852d257d463639b85510aea1cd42ad8655234614c43e5879c9daf14d424c4c9b8926124414048078aea05cc2ad819718ee2b5239bd3c31dae1cdc403818b23d214b4297864b0aa24c4c3cf81710dc603c4910884b16e90a368f483e90a5e14b4325846f082638442a894b30f3e011c64d862701fe0a340138309060a01d411b826101c5201e56a81730ab615d40cb8ed70e6e1544325877b0f3e1b8c439813509ce1c7418d893512662b7c29a90f9109622c445988b522763cfc89188af25c61eac24c873b0a261dcc3ba85c90076168c0bc88c7023a201c07b4ed7a7861cdc32585510aea139c76b846f23d2104c2968c9529661e7c07884a30dc6040c6564ed78aea2b5a39bc5750e6e3b5c0c594e10aa24634486d46b09ce494445991230a722dac3c5931101e224345ba518d8aa22db493a8b9326222dfa76bc1730ab615d40cb81050aa2139c76b8b0915ce0b5c18b932126021b8c1348ef1053a2b4c32791a3036206bc2979529082a119c1c24ed78aea3b5c574946b15a93b5e0b9855b0aea065c63bc1052a692a0e9e18ad68e6f15d42ad8173026a1cdc0cb49978c9e463239bc71d0e6d22b637690248e6f1cdc2a88997115a33cc2738a8321f23452541c8b1116a44ec8de8f37258e2a0a456c9970e6e1544088850b19e605c409a8ed7022e139c0aa852f115a193c79b8817227622bc8de88b10e86050c2b283ab18ed3cde87e8ca4932f1cdc9af899719d651ac64e4997822215440b881550a5e471c456864f063606ca39bc46f0aa2139c988878b01e23bf429c9251256e265c45982e305ba1cdc891902519593bf62738a83237a22d42b090f90a12351477e8cd69507045c6cd924105ba32d24cbc4e726be) (q (ReplayFast.packedGroup 6 0x62c4038ad48fff0c6c27388070ffe14dc2b088b124222daa1e4c2e507920fce08294b287930b9491d83a30ab615d440382e50aa602d427387350ffe14dc2b088b3116a448c8de83f301e204449aa939911d20f243e586e3221619345ac47ffa4422dc21d1c3a30aea0b9405a87ff020a52844398ce7131e0ba40938a11141a04142a98903225201dc03d9158931f4f0c64a490399d6139c5c947ff874602d42ba84e719ce14dc2b088b5237a1ffca5080f123c22dfa3ffc1730ab615d40cb83a305ca154c05a8735131e1ffc5d280790aa6156c39a898f174a04342738ce70a6e158467588b5115e22cc8918903149e2a0c1b0804912321b8c3cd879f053e0a7435e86b5056a235a5d2c4e719ce33ac5c9c735172633923ffc57509ce156c05a83a319ce14dc2b0873505ca263c6758a11141a22cc8918173032e154c5c98ce5174a01d48ac80f10ffe0f225d2c57507461cd427382e50aa6156c05a8ce70a6e15844c78ceb258a2e4c67288b5115e05cc0cb8a83149f54543e586390dc617a45274a8388ea2a0c1e94b938a6e156c89287ff8dc61ffc3cd498f8aa609f438a87ff8f961ffc3cf45f98bf2263a541c5e3149e1b8c91f879a949f1c7439d49039776544c96788b1164e48421d1c3a3020a3d842ba83a303162a0a1d1c2e50aea02d41f9811101e248ec1d14419814a240a1f9d4b305c90e8e2ad88db2a210b9620c82e507e60e8c08292e0883315d41f98cf305cb15d405a83a307e60b940b680f1020a04444038efd04e610644588f3f06364b8c3b68f5e85cb139c078810502222e6c1728d3087e71c5c29c84e7074603c492888b3224648342ba83f30dd704140888b9287e7139c9288575026a03c40888c4287470e8c1f986eb0316293c5c743a387460fcc40386eb0316293c5be8e9916d1293e91083a28dd71c5c1d1c575074633cc2ba83a31ec22f321d1c3f309ce15d405a8ba503160e8c37588b5115e293c67586ed272a2dfa527c57503161bac29c84e716fe0b9493c871d19ca525c39f46eb8aea536a1d1d3c31776139c5d288b51166222c4588b6d237a22bc46d871d1e7e1dbc3d2811713c6279c27387430e7e172437186eb0dda1b9465683a322ba2eda4c7c5f30b350fce0b9855b0aea065c05a83f3131e156ca8a84e7174a22cc44d8c4f1ec233cc5278ce70ede14e498f4c4f89ce2e9445a88af1166226c44588b11e7e2eec5e6844b189e3a447788dd10dc64c5a627c53709ce48f21f9c3f3131f263c7b0871715f1263e2ad871729751d6616b831706811c5e27391d524a10fce2ba80b502e6156c0cb84e7174a22d445788b3113622c479f83f30e6a156c3e384e719e6293c29c876f0e3a1e943c3873b0cc606cc314898e87e715d405a81730ab6065c38b8f6102e6156c2ba8197016a139c5d288b3224604d45dd8bcd189e1db47488e69279a1bb41b383f30eb247fa748d3c31959313e38e84e70366460c18a91e2979b4f0c65a4bbba78632a25dbd3c3194d1c5e2738717174b49442b085371a6d1c5e39a855b0f8e3bc438286e30e2e15346ff84e7116622d444d88af282a33cc50685390ede1e1c33a871d0c521cec0d9898f8bc6096c365496b85c643fa39bc44516490df61f4809682f3195410c4107891e313a05ac10706fa02d42ba873702f123f68d5891a82f31cd42ad87cb0aa204140bc86e328891cde05a810706fa192c2a8810502f21b8c33bd4430f3d05e618d871d09ce05e42b0850729961e9a339d28f1649041e0838737016a0df40c584e70e3a0c6c8f18399063622c479f92e30eda2be4290c161076f09cc7af4399a1f22cd2083c37d031602d408388731de21b8c9d084e70e3a0c6c8f18179162e541c59f417989ce1c74a6188b4820f0df4439837d031602d439b8dd106c20d6c77885c10dc6041c27b812709ce1c7418d91e3073205e42b085650a12141c21c84410f4e25ac596891b07ca19dc3af817b014a4d8438292ec82f3139c38e91e3116222d489d8f3f23ce22bc44192e30f56029439f85130cc60b440bc936102a612dc03483af08822cb21ccc4e70e3a0c6c8f193a1162d0df605a85750e6a156c0b98197076e1f2c1be83990a42139c33988fd21f2541c5df48fd86361c742a888b1116622d479f9123115e4b8c3d5876d0cc623f45c5866b1e6e2e1247ec4e70ab623a487e85e7177d19ce18d871d09ce19cc2b090f90aca14242838bbf174211143d38bb312360f9476c875f11f919ce18d871d09ce22c44598f3f23ce448c3d580a50ce623a45c08b8b22324f92474d4b3236203c437193dc8ce72efc5d0866b22322eca290d22101691066273925121f23a421ccc4e724421c7418d91e31d222f3487c841928f90df62ba87350ab60edc3e58521091a05cc2ad8575032e02d427392210e3a0c6c33985610aca142428384390f4e246c3af817b014a23a4a8384411322263c5db8557233a0f94a03837b06fa10c48938399260d23a605a84e70ce6159491092dd174a11145cf881916bd19ce18d88b11e7e4b8c3b691e48a430edc0b9855b0aea065c05a84e724421c7418d91e3179a10643d5891b232e1594a83844523be480c5dd44198cc619ac79b8bba876f05cc2ad8575032e02d439b84e70ce6494487c88e91d2247a432585270a420f94237841309ce1584283850921f23844910871d0636) (ReplayFast.packedGroup 6 0x1444459943722462ee422b83b6858714e43c185510f1603c4988811709d236ac95b88b1116622d416882d522763cfc89191bd172627fc500813d19be335418d876f1c6e478c3d4884b093605f40ac81570e4a1c8433286f100624d22142c28507c50a3627482d527690a160b9855b0666065c14681730ab60ccc0cb8551262203b408e82fb0eba0b0c5e78bc309ba14d487c88b322460a12161c1730ab60ccc0cb82fb0eba03b429c85510f16043407f93111c2211bc0b0874b24a222c44598f3f22460edc1428c4f1a850a1613085510f16043407f80f11c2211bc0b093dd09364e4437183610a4e14b41f483e70826189c01386470c9e246402b805b22da22541428305061208e416186d0912b0a643b1827b0be2166a1dbc53902c204745e08f4d27222dec29683b68ebb04745dd84e9022e15449888bcd1886225494d42fb8aa205cc2ad8333032e4c443e38d3105f62f0c26e853524ce313c5be42fb82e6156c19981971a621f1c07685510f16043407f93111c2205843a58c4f05f51d2e23784e509ba26245d08919091601d401383e9040a025a17dc2610a7215443c5810d01fe03c49888e1108de058492888b111663cfc8918d4327ba126c9c886e306c2149c29683e90826189c01386470c9e1a8c48c848b00b2016c02b94d722da093417d82990e961d7426c4d43a3a22dd2698c3330ab61f1c5dd8bcc8dd720248de913b116a1baa5e6c4e9022e15449888c43179a313e1758b92988715443c580f105be04fa5e6c809237a3cfc45a90f91b56335c2838f12977713a42a8878b01e20b7c95b491984c224625dbc3e528a5225629c85351b011ffe8cb875f0dd736ac284926e8c5b13a408b831d0e4e499c40e952a87c70f8c08e862d032252cc3ff86eb09ba14d4933923b16d91ffe91d8117296603c4a86877b0aa222543859229221618a45db85090a0e14d43ff8cac976f13a408b8dab24ce22cc45a88b7195a32c489191bd11c2126c920813d06c20b44034919d1956111433586990bc60ea46338ca6912b13a408b8cb3112a499a316c3e30aa205cc2ad81970c5a484ca86811d176e2dec9c48bc0976f13a408b81730ab6065c909950d023a22549338ae4912b1424283853519aa1ffe18e872711290f8e3ff83e2950713d48d247ff8322154408e878b01e21ffc5418b92974b17f41e94b9384e615443c5810d01fe3a6419491d71c2653cc9c0830095070b441758b991aa2279627492b68fff15449888191023a1ffc2a8878b172613a40789311150622d48de924105a2043407f855b13ca1f2454188b711c222cc89188b11e7e223c89d855123e232d46568cb10a721dbc9ee849b0dc60d843b1919d0bc632ac22293250cd650dc21083da93cb11bc708826113c92e4e5cd86eb1e9a2db24f2c4e913ca2a0e87c92511a89279608b88b1116a44ec79f91bd23e204f44f280691233122c07147ff996635447a68d4287c724640b9855b032e0f8c18f816104e60c143bf852d06020b9c16294f30256154474c81bb040a0874a9a8351021a1f0c013935b06b64b4420b43e3823a1ffc25483e3154a2a747a68a9087c704743ff84a909d20f8c1cc471580de03d409e4399a4a20e621f1c1730ab6065c08e87ff123222c479f913b064253cc17981610aa247c45718ae7126e1dbc1f1844d088a2b6456e84fd1126155c1f28a8287c712a4458913b1e7e47c456f893512662b8c45a91bd064253cc274811702c215441f883e315ba1c5409e899581e2468a38ac3e50aae24dc0348071132a2b621f1c76f0a7222d48de88b11e7e22cc2748117264a19aca1b80a701521e941f187250e422e9409e80f501e61c545c94ba58a72448c274807100da2e4c37888ab05fa21f4079836b09352e4e29c889b224613a47398ed70f0e03cc2d482fc9507198c33f867d0f4a476c8b9871b0bf61d9a4cac4fd11260e4c228867f0cfa0f5c2fd91da91571ba437888aa9233265448c4a4f8f7a0bb49b3499582e6156c0cb831f02c209cc182877d06020b9c162812b29e6097c74c81bb040a23a4a9a950d021a009c2c38719246d24660b9855b032e047448c498f822e05f248cc25f064223a43ffcaa316821ffc572490389d24942474c7bd27191ffe29c84e924cd1c5637882fc8c77139ca6e43c98652548c6d643a3821a05c215ac2e32489047e84483a9211d04761e483a305ca154c05a87ff023a062c082812705d228fc08f912900ee01ec49e9158823f21cc57684e70a6e15844599123111622c4578811f088e2baa08fc31b1e7e4b8c3b6850f28fe240a08ec3c9074602d4273863b0a6e15844588f3f063604743b692e2823b0e8c1e4855b0e6a15d405a82e50ffe05cc0cb82b50c7623a418d87150aa6139c29b85611166448c44588b11e7e488438e92e30f56479c3b9877529ea25ec4bf850f0cc6029408f811d29362e1421e890306ce0d94337c0a70cde0bf2481c91920ee0ffa474c4e7016a0e8c1e4855b0e6a15d417287ff056a18ec29b856111623cfc474876d25c60c6c1d148e98c760c6c27385370ac222c479f87151166448c445855324424b8c5c0850f088e0d8c1ff862913291c569108b868c7748845c142b58aa609f408892dd24161c5496d87cb0982130ca3384ad053a0d6c0d38277056a52843cf949d0c7a1a8c35a863a8fff0f241d180b50ffe)))) (q (q (ReplayFast.packedGroup 6 0x2ccc63bc7b10a8a48d2442c2e1110902d663b80b5163531de0c394e915692c9619691168e6f114c69543998e5a3c6a100cb3504022b7c18c8c7684032bc45978b350a720ccc39b820107311cde18d8ab5137e35ac0528b250e6e19ac22282e5884e22c2100cb2f03024c8c55a820105ca2cca63bcb2f0a722b7c99787271236465c8f1856309d2112c54e8af118ee2c6a100c72d06661a0c3e4895912ae2bc40b08399024e0bbc5ae91dd0b6a09cc1658acb0bae440c100917287332cd43b78b2f153a13a41cc88b11e7e1ea43358b251ad6065a998d23b09b545fe433876b22fe3cfc90cc4b1243124163d7923489b72cbc05a8b1b0a6e2b7c39393371662136c54e84e902360b543168561156a22c40ad88531e7e0abc3d3826915e21db499844db95be02d458d85370aa606049a28ab52852111c4039267161e2ccc57884db0f5e17f43bd879d276e241403d9516a66f2b7c59780b51636112c29b933709d22a749a2c1810ac64e1c55a5337816a2c6c22585370aa6157c45a8af1237a05840b880f124ce4b149a440b5816a2b2a991c31b26454cc61968304a47f13ec3d891049d4f0cbc91f473f8f361d8c3b285d324c519ce08d82dd027d0ad60c28ab4816b0ad43398b331d4e2cbc05a8ab503022a740c2871d165e2c049a7863b23c21b8c99846738f5e4cda15acb31268a2ccc3398b2f032a063c0c38b01153a2ad49a7921110ce0ad2339cb31268a2ccc32a8553016a139c3398ab50aca06140c088b50e7e2a72339c439088a19ca9a7c31515e2058488b5345a68a1c2c4865349956a060454e53458ef62bc299bc6551c2d4c8e0c08ab48e7f1cfc5988b01115e1c742f491a88e7f22bc58082e309de1c7439f86e326464cc6580855309de04d4597819715e2393c8858adf0c9643f4a128b1aa6472bc43da913f0c962c6c2ad895912ae061c55a8391166613ec3d053218e1a16cc3b1531f86aa4dba28bc48f0922149c29485168df316b437c531d953a01c458753178b6e0e12989c60f28f546261fb83a706d51be624b919b23121be237ac4972336462437a5311898a0af403153058bae018a980c64f0825018e15381c300c6136297ec3c7257d4bd6107830ea5db1a24a5b52e78d0e52da970d03f00aa060406652df812607cc05687fb1079430e00a81fb22d942f685e856921854b1616a93d2a57f16dc302524b863a50d291fc12f019648de0ad817ea4531c9ca3a40f781ce03da90ec1c903b64062906cf51075242821f5c3eb086d482e86281aaa407139c9e5455d89ce179c2ae85df0e7547a68f490630d1641728f4c68f0d1a43628f3c55107ca115494144b3829e01fa1d8c4b3096e0ec2025c4f30095109e4478f3f084d21de18d876f0f5221dc93751e58dda51c28f0c4ef05c61cfa8efd05d211a076480451dd8a021d92622c637188a234a8eac08d0139473602c8084873f0bfc1cf51ab8e4e0ac289fc55322531dec3ce44af84b619d4365442991be239444791970ac6159428284af0845109e2148427096a4bd287ec8b50e3a046c18c8e62a1eb00ac2cf83fd20ef0ea41b54f618dda47fa7afd1f91cb93cde18d817a9dfb03245db4ed7824e1cb476b490d8aa2243276bc2ef212905ee79f913b02f53ace3358cee9d2314e42b14e8189ba4f72739c4dd1dad38de39793309c27101c90e4d8189be3aca6adc6a91d0121160d188449a8b0b748ee4d4389da4732698c5532609337e29c8e3699ab13ac9a24cd38bea1d82666c6d108121b2a2b8c3710ae2142c2798e5901e2040443693f1027933261c484b5263a10da627c4c125f9310e12f88e885db0bb49b14bcd863619ac44a48fd863619ac47e4bc1a4762b9239bc56321f21cda5ddd2f30e952ee63278416802331dc0084bb3820a1e2a5c9c31b21e905ee0bd817d0a26446a500c64f08ce10524ffc4e509ba356a4f6c64f03f2096c10b498b8bea0e541e74129916204a4447929e931347042b248fda1f222c444ad13b1e7e1ea43d5851309711dae18d886710de46b479f919727c6446a3aec5eb1c651d2e45885628c8f44fc2b14627a37e04f21f1c1f904b2085a1dbc76f0f190b0e3bd9402850b18b4671401182e6156c1f18333032e0a1408e82c300210bee2dc91d8802315443c5810d2622191c008862706360bec26e853521f2499c458888f1e7e0eda313d23b189e2f3a1dbcb7916e619ac22287ab096a38ea17dc55117862f04385910b0caa2d8a008c4e9022e1544988878b021a191c078831b0c5a022440e86eb05a204f431382fb0a6a43e4425911f116222cc0ac815722763cfc891817d0f4e1ea424d804f0e4a1c841aa85ad00620edc37989ed0ed60042313d23b17250bee66982fb19921ea422288fc858705cc2ad83e30666065c14282c30f0615443c5810d01fe4c443138c4f0c8e14e43b78e370a221d2c7a6875c8c8f0f9405e86468ebb2de4a1b8b728e9726245df898b286e122c5d983e50c8f3b6499c46278a721e0c2a8878b01e24c4408b84e91b564adc45888b3116a0b4416a913b1e7e448c8de8b93027a14e418d876f1c6e478c3d4817d02b2055c39287210cc6013c79b82fb1096126c378835500620edc66689ed272d0ede335866d13f60bf217dccd30cd63322161c53902e6156c1f18333032e1544988878b050a04741618bcb17821dbc71b84dd21f2) (q (ReplayFast.packedGroup 6 0x1eec8e74a3d88ea36fa50dc2df028527be0c3818312bd272e0c9896e9363470492841078aaa151c0b0810692a71dec53942ad855a064c4a9498786c63d62189c2e30e3a4e8a156d391147a0ab453b8313130e29c4274925111623cfc72e89ef14363a644e542ad94364e4451e82ad1bc50c4e189818f14e10c4e1898a75030204744d84a57862a2202189c31314ee4e4451e8a5713de29be1568da694af0d6c6e88a6f09ba4e4451e831928010c4e189818113610c4e1ad8dd114de295c9b288b122763cfc9c88a3d23e20c6c4f78a1b05de369c6e7832924fa0c4c92e8ed29b9f0bbc3d78b5d291a1b14773410b8e1e042a539c55902ce041a531c5551bc513de376853909ce3f8a081c4e70205042e27b810a94af374c539844b089a298c52b8dcf12a54e460c88952a4db13949364de78a3e379a9c6c64928554dbe306936e8b4316841d4919aa70f082c3a053858c1e51220a0c4df028236023b0c2910ec14e068cb941e8963494425892aea6e30c54a0048c78336173c46352ef83b24062943c66b12ad323e222866b05c9043e3d7810e96d3061c0ca8b69191e2b4c0c78193250d4ba638f8317295d4a1e9438abf25d206ca731ce6310d54ba638f8317024252d454752878a8a2b443d89235158149ee9438142a2830b7408d871f0632534a647cc8f15a53c461c584430cd650449744c93832a06ca647c19324762b025f1c18716d3064c55347038e064502569c76b24f6323a4ecc0f126a91dae4ec876b17c6324a3b5d37103662b4c5b482df0ed52f8e08e8be28217042c2554c89a6623c42569c18b15a5276e090938523551dae3b58be313b3060c569476ba4f6323c27489db13b2045c18d876b103a02243758143067a12a40168c8921f214d407988b1223e05ec0ac8311009e4c5293dc19315a548ae18c92f305aa48aa92cc43f0c5e1dbc1db866b12ae241a92ac4d30e524bba3a2c4df06c610ec1c58744a45b2b1c2238ac4905714f4415517d8e5617c43b4430b840e0c2a81cc031207104ce00f8025026645f2415c4df09391e5e0828a3e873f11a420a42bf80e24962087c55309ea510438491c9245a1d842db927b021e1e5a15ec2bd057e0e7a0a0c82b028131c6638844124a931c6638843d18d946fe8df92c490631fec41853738c2e1a9c32d536f8d0e173c20f80ad0ce221943fe519b8076466a9b1c5550f954d7e0219352a69f134c3b0534980560fe481c534587f22c2a731c71f1cc50e7e0dd839ea66f4ccc0b24d4582363512998c31b112945ee8bd8380a65f0c6c44a922aa5af12c40a1411382264722968c7b727ed0b961729364a56f1384949c6ed0e3a4a4a711ce6b1cce0a9471151dd9cde1e1474351418eee4bda894d373283d3df62a786552251046602781190279040e37681029b370b8c8f58d9a99c31c3c5414cd98a86114c2084cb1a202385a650c50105ea054a5f8c71b23b9048e091832d254d2de69ef860295c71b8c73949fb93f62fc40c18ae293f727ec6708cb116f20fcc6504cb1a28232c418d8f7d19420b7c66c86eb09d227ec67095332481244608b82e312213df60c98ae2989b04448ad49fd915e4e8a4fdcae313f6062c5bc49fb95c627ec0c18bf093f74504658831b15c6064c08b914119620b7c650878313fa27ec66c87c90a72471c2748dab0dd6055c0ac92b71162050c0bd806d00d61f7c3e78c4d03f220f43f593c510f23df2943d1bd2999486e27e9286a283064457143e18a9e19541f050fb89fa0f5a83bc1a703460b1281cc5a320ed3d6e81c8fe703ae3d6a81cc1a903c63d6a797d03907523cba2f6c2e10bda1c7490150ad823a0e42853c5b30cad04ee09d8560a14700d4793c60f01223b560508da1a2ce07da1d6c3ff0d0a0eb2635c14503652cd6556839115f92cce6d08a389663049447a45918b224b42597c1a3034a0922592c6ed17fd2c6e27692c496030cac79345d38ba64f7c895838509ea181a578caf121f6428c34290a495e3429c856869121612b7e83a9001038e408a55ac645275d2a762cd860107b21bfc13d934292b3053401f80d1207d255e4478f3f18d612d43d247bf8e3a157239fc4e923c50ad609382c8816b02d458082b504022ccc05a8b01023a1cfa0ffc1ff004d080657880b5160225644ab82f304020c7c1398c6906023a640de820722e64d6a100cadf04021efc54e49558896158a408c72d063e0bdc09388108f7f1efc59780b5160206143168ab48f7f02d40ca8b008e7f065459744db89f61efc17985451c321c2c990873e840302d40c68b00816b255410080b515be0c6426d4b0f82ce2c924aac20112aa0c5490d8af0959719343d78e1692ab080405a933115e1220627392d6881b0bac08281270a020a5c0a982cb035e2202100c0b504022cc459a876f165e14e42068ab515e24cbc5658adf13da4bcc74d9267163622c405284e50ac62c3c21c8ed5285110365788181153a2cd405a8b2f0a7213a42b088b11e7e39749978ade816b061c55a895515e202d459a831b266e2ccc38e93cf031e245c48d8a9d237a1d7c2778117081a45046cd52cd88be4b3299bcaf1016a2cd40c38ab5266e2b7c8e8891d10e2245c42a91bd0242151c18d818f153a0b541a091ab248e073c59881430f7647bc2768b0ea66f2bc4997ce9915954c8e0908c811e3709a491440b5816a) (ReplayFast.packedGroup 6 0x976066819307b609744a243db832a033212ec3db04ba24f474c893087b703341ed8193126d0f6e19980cd0216264c18b83db066210a451a8e450872191c23b893c8c8f0ab42c9858f14521a0453a4429862e155424787831cba246c3af85470f02055487b43db819a0f6c53189ca87b703340c78e5d123a21c448b91bd062e04844c9825d124e12a405a82d509c6276c1a082e5839e050a12ec193019b033412e8dd314910976066810b1446264c12e8e9913a509764da89f925e62024254895f04ba14743c5818b01e2263470a92c484bb04840b089d3031607e44c6830905aa3c6a085c9ef019b03340c1810a82f7109c3a5410b819a042c4c982ad02f60b9412e8a690f5a19ac222835b179a32244588a651d225104536425d9326042c066817b055a0b942c9858f0d02097451483db0322292a1edc43d0a6e0c6c2b1917f11623cdc97980a513f629bc4c882df06820944a8089d484bb164c2c78681055a0b9412e83db087a14dc2b188b1179a10f429b85631162223c9fc80a514224bcc4f4951d03650f6e33582ac84bb164c2c7868105ca0ab421e85370d3a19ac1ed85631162097421392f3014a282451a950113b90f6e2ad82ad087a0d6c1ae87b30852434486f80dd08f23ecc27e83fd2a320f52172c2ad0b26163c4d789a9136e0b94340869d0cd626f43d9820085cb009400c801f00460b944d089af055a26dc21e869d13ad0d4e2c9858f0d010b962c9858f136e0ab44d789a90d0210f434e866b1b9e0b94052951d1331080677d8de282f703340858993055a00640128023003e28f46ed83db0c8e05ec4d789a9135a0f741c584e504c24ddc45888b3116a223c79f888b110638740528201134254044cc4201947a26b4272853712420d4c10089ab1e2639743b987991b9d08061308321040105ee15689930216033451e8ddb07b606444c0817b12f228e451d89e907161394090831d0e4e4ddc458913b1146143487b49798216264c0668a3d1bb627844bc8a5513d6285e29b8bba92f328f46ed943911624bcc0c589788f330d8c3cc49e1863613a408b862d0dd6286c4f5417b947a05ec4f0811709d20c6c2b291ad0dd622c479b80a505be050c1a0807104a254044e249e1822e13a409a80190b0e007c51c8a3b071614dc9bb88b1116a44ec447888304c24a7c0529501010a45b403892492522260e0f381e11e2d05ee0bd91c5130505ee51e8a6f130a50e418d88b102f60984052950112e9260651e8a19142e284429b84e526ee22d48de926713c2287c5378980943f139408b8a1b80e2286a323ca3d143e06445278a55147214dc3238562949f54143b58a3a943f28f450f43db947a376c156866307b6287e4d7950513590f6e51e83db14aa198c6ed876b0f5b064451d476ba872191e99888b087b728f46ed82ad032212a43318a3d0d060f6c323888f11624ddc9b284e52179191e3318683267a322485e43db9472290499e932b26c90bde272933d111e3b4a066c10b019a264a126c25b2a01062619691830ed503364a783db12c606240c2894f055a10f429b8647129e0f6c4b18189055a10f449e892d0f7a14dc0668663049a24dc393831d21ee144c9b387ad05ee246c493919721e5093621e938f2a0a252a066c25f127a0c8400f8023019a0806126858f003e293c0e14189855a10f449e8023003e25140c4892d019a08044b78e91116224c412d92f32662540c49b4201887a0d6ca2087af040246c43719538831324f415689450ab210f429b856311623cfc0c48de312dd0f6e156894f07b625bc34ec5371c510f6e156894f087a24f42ad835b288208048b383db0f6625121edc66b191224c4587892c8217042c4c94323979a22c2085c3db021624b4008869c82171a741ed82ad06be123c712896f0216249c2748a1f128a49444588f3f0ede0c8c58089370a0a310c4b14a1f86be123c712810b124e13a44b7925111623cfc0c4cb011cba24da085c96f0ab20d6c0c48da7128a24dc393831923c6137408580b49407378c4de469d87b624f2282c66b0e4e1e921edce1114060f6c7f18a1687b70ab45018a29088a062c4c0835b07b6223c458943b26ca28d4a208a1e87b7383431485510cd61114274835b1c6214142af88b5116e220c47083db0d39280e0c18a02a74b17ac9244a03855a0d6c1af85930b1e38447f185510d02104400880d701c210e44db89ad071650e4458888f1e7e38ec4cc83152749275e39389ab136e373c18c866b28fa4d924dccf3f1cb9264e4b4818b145e25a40c98a81030626e44c98a0313ad4ec624b8fde94073a6450153af81da378a501c62d14054e8653d86ed15114e663768a60a4fb10f44968e11135d2346078811111a226ca238c19306b600641ae801f09f211c493e5397936a0e4453343ad888a4d9445a88831166222c29a84e507160f741b183ad2a0948de0979236a72304449d8530188de4c026ffc5491bfd49f603f83d0a4db1bb45204d8d9b1a0a54705525d89e238825dcc55106b60d7c5dc51c18caa3862892c4dd2249459e15685930b1e1a0c335868108fe437a85eca7b147a29621edc3db0d1a01c493643db88820e2c2f583da9fc70d6c1af8df38aa237ca769c8b126ed374e0c8895e9b9f0d6c00c80250046007c4d99441137536fe0c9894494ef02748b394c494eb19ac85e4a7189f6))) (q (ReplayFast.packedGroup 6 0x15a473245918b22078c72b45918a3212f436186c50ad50a1e7328569050d0a4e2e88a08850f365c1a78e49098e12f40f181c91cae387c3ad86070bae164201cc34f1c92131c25e8a19050e399401c82931b2e078c0e48e571c3e1d6c36186070bae099c2398591a9de0f42149ce65050e28641a78e4901b6099c35e86c30d8e395c0e5814f0526387c021834a807300e42d78a190b22395c0e58e1f044e37a49558dc08b2339941438a19069e39243ad86c30f950d2e247849303460164013852b0a4e01fc06880968527394c72d8e570a4e131c28c84bd1caa0f3c20783a507ee31b2143ca19069e0d247244039807228645018e61069e392401c848d1cca1d4c3c985908073396c7308a1904a20d3c724852b0a5239943a9834b03660a4c1438dfd1c8e0c2401c8199103e208c424880310be287c62e87d501ee13bca608901030e21c43ac8bd2943f14a42958e491cc20a1c1848e47052637f47328753091a287c62e8c590faa315c9c580f6943f0c447264a1b8a5614640b84a199c8628640ee8e56943328640e28e1e943339341a78e4903b6365ca6482bb1ca20cdc17381b2869f0d3c0ec8e429413124424785b326e90d3e1a78e4d038e387c1128e51066a14ac2948307044e131c2938229086e397c6748eb304c22ba2501c6bd1cc9113e3c28ad2869f0d3c732430386d60c0c22749f98aa210524f8c3fd1db527be1fd8ede93d7137c8fe49e99e6e22c24f0c55111d527564ea8fa921920fec86749dd874e4d124ebc527085d27564ea90dd07f23ec24eac3f707fa3eaa2cec3410b3a1ea24e7cf951f2e0fdc7c949cb80a602349b7474f8f961f243a7879e937b14e42738f4525d5256e376895a93570ea41b649a18d664fea4ccc31b22fd1be601d86f89303135c98847998a7a1e62339c4ef0ce51d1629d874492f316a48c444b381b612ca4a9d2dd25b524c629b91248043008c0104921841e451a238c18f08e123462d6919a915b01048e643ef9c06033204ac09507dd19be336866e87932cbc1e448a5965e4dea448c11b28b1070683b81c08f5b153c45644a38a96128a3ccc4e124491c562718714811313a40444781824248a23a5c48f0f01008601092b88e6704449f746f589ca541a323c4e9248115d618d8b26898704449ab43db837a0b321a9c77d1c6d0b3e2a8854d10f50b0e2d686f4855b0ab4161910703ce079479442c3855a3c9480981e920390ab615682c3039e07447a342c3855a3ccc0eb9046855b07340ea81d31e710a7621e8b288403508454f410b8fee1faa083d0d921ba1a1486f40cd820e042c066819507b504ce37680b4820f0a740838dbf1491041e14e8107059e042c0b980cd02662a141c88a670aa21c749e78917115e2ecc39a8197131a38447f18dcb235104ce14e810b019a0e440c78193021605cc16780cd0e6a49742a385550b2e163c1008e990e6604cc4a7856706b60d7c2084201820e042c06689dd12ea47944e74107859e042c0668107055a0804161811d14910b0e1618353215a272223bc64d227d0d4e3db877b0c9a379c9e042ad86664ebc167420194c60b3a083c29d059e1dec100810714fd08062c9858f0d020d4c16780cd055a19ac100873526c6378a1a9c10b019a15d423b85930b1e1a041a9819514fd0d4e1678353055911de08580cd0f720f6e2ba8dd2859f0a74511819312790a76085811d0199062638e88a48217042c0c4829d030e288a14ec10b030a11dc0c4810b0ab2378c54280cd07b626342778a4905c60a744fc871f059e130c53c8f5f2745130e2ac8de3150a0d6c2a684ad0dc63d7ca6042cf931a27e438f8a4905c62a1407893bb059d0a76066818907b611dc4c68a4905c6042c2ac8de3150a04bc19589bf053a03c48fd82cf822229e214ec29d1c42130c139830104660b3a14ec7350032165c2c3871904e63a648b6829c89ef1bb47554477830e042a214c891122e3c420c4c10b030a042c0c4818312790f6e0c0810a831310a40c48559019a0ab46f18e2109e6060c4b7894b0a7211042f641898312254c21483db030625ba1edc0cd07b6220418c89f11d32273a1edca730eda0f6a214c18312890f6e06686ed0a721c742738561110247fc45a833513f906262ac8de30a3a062415680cd09ce0f6c9bb88b11e7e147495883150302460c4e784f703660b8c4ba43db8aa214741969183139109769cc8a58821726a4066810b04ba009400c801f00460f6c4d0818d135610a49d789bc88530c644da84e728010f6e12e89a9019a22741ed8de3242603b21edc73506b6165c2c38dd10e31097612e80cd021626a415680250032007c01189b512e20f6c4de8429134249f423b88d10f1511de29c84e70abe22c479f82732566483a214c53909ce49f42af88b5115e0d6c89c8bd513661b8c9c843db87b61edc9d743db9bc652a44cc43538cd6080212ec25d055a042c4da89b7088a164c06684e71352163c340866b1df6378c4de85391e8a4bfa12ec10b019a097439a818d0f9509764d482ad021626dc066873506a61f2c3e1866b2426378c4b88019004a008c00f89a105ba30cc757410b93521554501925d032a26ac06689a9136613843c185970e6a161c38c8019004a008c00f810b25260c644d08e991331042e00c80250046007c16b82e3134222744b840cd819a064c12e810b1259) (q (ReplayFast.packedGroup 6 0x394639592549ba70b5c1718b4490db21b41eb488784b6193c443416384f2058a002cf5b00092a0e2ab87312a3510ee1ee843a8957161c2cb8f3286a70d741af8e5086172a0c2554169865241dc1a9832923ae374c0de816904e6475c19481a3061510ee21d92d49da70b7c76950478662524484c4a5987262962723c3191c8d20c641881b8a03f1b8c8d2501d8e5a0bac3b35013891a46648bb4e91886203324c5c4691315150e2a18e90891703342454ffd86c64282792cf2505313fee18d8c049fc704240d782969f2f111c9214f95a37251527c9c72b0e524e327afc64f07c53d1618c831b17dd3cce33a835f2736033215ac72d05690b2619782c9059a09d40dd9336918316b405686f311821fe2794c1af053d0dce76d8413082a0dcc97c4f25a4720a5a78dd2a90d3d3c462a18219082e105423287e09deb059c19691148247032c0914eef8cd6332a772c221206d3b7e4dc89069db7194ca314339a1320ce483a4ed58a86114c9474ed385a62dda757d4e51a2e539467d94e508863422721c4431c853a4623592829ce3193c36648878d9a15a436547e78fce221a736c6e32551399639782c886170f64185859a9087210c12a4559a77211fa122c1f90ab24a9c1258245098a135c33c80629cc314b429783049cbf146c296879a9cb714b429793c08f731ee46f24e578a3a14b42084e5584ae1ecc17645df8bbe5302729c5b90b861d9a728c4370199109e22284269adf190c0fe821698f70b9c3d9870b245e31ea613c0cb04952eae5d58c271987060c05a4c7b85ce1ecc39691051cda1c2c70c8763059a13f499091d885673a6c15980a5036a09125d5cbab18f6330a5d5cd031ade18b45d58e4d831602d2681c193016931ee63d8d029c930ca4175812b1ba624bc8d9915e98f73a6463d4e479e260b549344e4389da01c49d24e378a36501a718c447287138a67a890011c4b078c857456d865a15b270fc3fb139d15b633d856c827713a409d4e1d8a3e0c226f3c35f1bcd385628d851f012d38462eb94e69c07384470194c91c2a41240e2901e9c2b071c9774e119ffa3fe40f281cd1e4253247f54e059c063ff47fc81e51e41380e7018f4b03b23cf2701c1df26b910be1ae835f085e03326fec35d06be0334231931899074fb46004c798cf217cc3684c7189824d3a4f5c2f326151c063ab86048a7714ec4f5454b8a961ddc380879a98df31c46418c79088e31ba6f3c35d1bce033231dc63b241137de08b92768ceb19ec06686749bd31c2c9d34de788c610c23f6c72d059917c62f887ec9bc7132c26482c8860f05841834ddb8a62147c9fe40b9824a02e26e9c27303760b126e7c27b0dc1372e6e581df03ca3fca6e5d04703b63fea255c3830955370622591649b7f0c649d44d97892e1e1a636c53d0ede0b8c38e86ed24e64e8a258cf3f232e12c2621d1bd112203c43394c3385c20b7c1698b7a97ab154c8854b2f825e0cbc99a4a758a020bd49354a7389da220c8de930f075d29be34294b694cb16a401b836a94c708448a246018b72180252cc4fd07a1295673893e109ba138c5e34a4f80e249da40dc81b0f0d29262628a49245d005e00b8082949316d43b44a3d84a62cfa51acdf7019912e625c92ae93e30cb499a4901920227c47724a1f9dd23bd439c8ea894331a2430683fd0c6d02761fe809c94131e147774a038a4e123428c932d0fc20efc20a49ef8fe62142480c3f913dd208ea39948f10791f5602980aa8d7b1e540f7440f8bae103a247c7851b450d3e47794728697184476a42a390fe1fd40514287854645c43ea403980723814295851928be14ac28c8171007238140d082870696392435e8217091e0a4c01c8e050696010414381a1020a113c1a78248891f3924143848f1c851af61438e4300723814187848f83ce395a1a5cd97050e390c1a581e51c910d3e2958527091e124c1a7444f819e40fa1a7c059004e01fc0678096850f0d2c01c8e05069e084472482871b2e06840e981eb1c3e395c2eb85b9081f08a428b434f850e286c01c8e05008a365c147916d1c9216e40f58e56850f286c143805501a239f2143c0391c0a14a428c8a1b052a398414387410b7e39343cf844f1cb50a1e01c8e0514360a54730834b0082068429585290a4e123c24684930a32084404b8e4d0f3e396c013878500b20a1c70f8e5b1b82392401c8e050a4e132426585191ca6105c1fe82890596391c1528cc6869700e4702828f14350a1e99687e1078210520d4c6bb0cad00e601c840f1cae208c480828701b60d3c724814f010e0d2420784c7097a0d2c02183cf0a56132c112817f0d7a065a01cc0390352084c2078e57044e24060e58e1e9047103c72b81dd1c8513460219516881f103c2688dfc881f103c143848d287e394c2d8803d069e39240a6808707420f2c4788e55104a21f41b583f91b811d660a7808689a303c450d440f835200e414380db04250a1e29384c70a3212f46cb882309a2395448082870b6616dc72d840f1ca60f441fb83a716150a1e4118d970392387c2eb81a30eb2390c01c8a0304ae0a1a501c6b90d5a145a480c0390eb2096472144d18eb2390c1a78e490692208c3ac8e430d8a0a1e1a78e4910460a1c2688e649047395c0f18d968eb3076c6cb4287850e365c0ed8e428b2316cc35b8602850f365c2c882868d7b) (ReplayFast.packedGroup 6 0xe840968218833306647f0412d8a8e3e8c0b88a49052a4284760932c813b021c7a8809d200216ac01788f0813b20147d190a1012200ac04e4123a362197a07ec805214102c62db8c6502e100a6014818301f202c474c8acc816302c401480f91d9e061409180fd0365048e19690991d9e048c07ec25b01f9048e18c8c4a81fb0cb4a7984ab02c24fd48db827907464ccc12240b181f200a40c1865d0582106c0b981611dea0cb409180cb03f214749538fcb206e04b49e28093074620f43fd80b1009e01fc7a8402981f200a416385dd04c2413407e81b704be0ca4175833884bf06dc163833d04bd0d163ca88c4867b411c0c58ed320ea0cf4433834525e6312a1a2c16103f24efc1478283109d097e1638c2917de2f7423b83e318763b7c63d41b781fa0b1c60881b70e5a0bac12f41b784c2062c699904d0d06411c6578121172a290c52382d926b212a46a58d3f0a7e474448a8917113621542bb83b723561ba4378862b036e230c42140fd868a0ca484c80fd1d322f721a2c345058e17dc83a818b2a1e2f1c16a8cda8bef0d1416885f70fca20c22fbc2c71872062c7318b50868b0d14608425f9ea634a40c58b9500e23d4425492d304bd177607c802903220b1e0b08ed1058e065c55b85dd06524264a7980fd05de14045ae8da722fa17dc6d645dd858e2adc5708b0302421c9c16985dc8fcb048439385dc858f0c8484c8ab7058e0c7457040fd86360d12014c0f902c23b4432e80fd1f4607e41f193bf206e16fc04888c5107a1fcc04c8029006600ac01b8fe11ea2428463287e525f60f1416791b1202503f607c80fd209a3ff459b825316053ff607e865d03f20c841a889b586020584a0694988fdb078c80040fd8cba07e4160816104ae065c7fe909929e6503488280c30192089c07e90470636049c1a282ef0fd903f64da80fd02e1441632e8ffd230614b40fc909904ae40dc160841b1f964ee404993c5045220f481187fb00a602c474c9047863652aa7fec2c1045608b49dc851b176519767678ed11a62197207cc0f9030e03e40c18af285db112458e42c1966e11fc85490171639087e0e4902281f303e410f82c10a8e063c0c991ef010e3d44549807115d50b06160818b222a0bb4130904d164f1cb417590751ea607940e681d922710b060cb9167156e0bb4a498b5d213217f48b2904d05de41d439681cd20462b34160840c906333141c88cda868b34cc1c88d4885db411c5938c1084bf34cc4188d28843f03e47fe910504be06340c882ed209a06549f6821f068945c62548d0e843f087c2fe81e7215d44160ca8c009ffb065488a4c7b8c5219341db8c3a843f021c0f28f5081f303e463d821f220a45c47fe923f164f0cc459390989ffb3ff48b8d23f208d3ff691f8ffca20b441463d821f22e246640c98af70e3a3fac08b82e30bb946660c98b070722339a8b8c19315553ff61988be71d0a42627f5d4191545087e600949321320cc41508ced1a2e087c7f548319ffa34fa10fc22d043e08ac11290b7206e3f2c81186670cd6014c04988310159445688a8c0098f7065488280f922e246641928c7aa33351449f6834517120b6464f51898452408a8b8c19122cf2adc88acd19215a3412882c18f031a03e488a850122ce524c84c91050661459e0c58ab6a22b062c6e7cab7167231f68568b1c81f303e40c7818b15e5197632e8c7d216903e607c8193222a373c07c513f95d243de18d8aaa9fd7094c82643b78a7e0eda6e7cdcf209a2bd41298ae89b9f45c48b28dcf22fe42626e7c54722ca42646e780871ea22aac18d90f716fd373e88e8feb180e2fec6e78bfc9fd744fc18d91670a7e1dbc3c68feb120d45c68c4917122ff45fc6015189a2ca42648c48ab10c5e2af28c4d13f0c5e459a8bfc31b19dd45c68b29098a2cf0c6c67951658662087c116822b044a0a8481b90b71f96408ca6881f2a28f2c841b18b14a27f0c6c67351399ea240044569022a22b065407cd45b01f143ce1148ade98fb31f456940f9832e03e4879865d04b2445432e8259209a3b3c768816d02de45dc2d985bf224b42bc0ee9000a22b3e8c32e8fe100660d3c109861d0cae16ec2de90b92142125c687434fa86216fc81b942d01220d3c85b50f38a9a3e8c0888fe1259200cc32b860b0c3a40dc838c0911b42026207cd0b51a3631f483890b51a3631f40cb825904360444a33870f01f2200e5d68b5107222f1a07ccfe128ce0a2c83780e7032e3e8c0198495052203e483a880302721fc47a8918f019e3f2a838d071032d31f6645862f18f941c612c8fa3216a086c99690a107fa34127f5ccef19d23acc21f895687b7073c7f543478e620f6a1a2c347068a43ca1a3d075068e41c2883c31d236910a621485e7279143de0388afa9d673acc67450f3869a426285ecd45122d3d6e13187bd06a1398e5f78f4502360b8c731833c93e3059c4f84c638c9e318a2b6c4630ad9109e3358426918f2dbc1b18b709067231c4194de99d3227ea541c3e515064c1a6e7c53f24b1276e18e89da858700ec1614661885e19822b6c0cb0ad929be3d78de894cb167c53749ab8b4626aa4d0c0d9134126062658980938f39044e344ab86ba12aa524c3fd14c91df63be8dce92f3135c5244021806225e200dc01b004119be054866e881b062c2064f3381a24b822e9c5810ba5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x197c2f989c90e25091601b83fd03bf0a8c52440f99ea23e8c01080290ab603e40ef82110b7e4dcc12286bf27a2196c2a986190c3603843cd847f05224ee4113907503a6408a122c211035a0d841d090a907a6091435c85ad27a218d438590b883bf3e8c01b8021074242d41fe8a4910fe1fd48c780a11f96024477240f99ea23e8c01083a1200216c407c90b5035a09148548e251d9e3b440e481df204641d48b485d713021d341dc424587f2513207cd0011ea200dc524887f03921fd4811918f01b3089c7e540218042413406c80f921422014a19912481f303647d1825f01f20e9c020824521521a9485b84790fd61e5423b85bf03e640dc23dc20f22d911e60208037231e11de7e5828d80aa034c0414245806e091414687ef0fd6453c3ca8477215e168c1d2836a88ef1a8497a90b7085b40dc0489472874f03e412f8fa3006e0364010904d20020cf441287f3051a42a435b836983ba42ba19ed0010b6200dc47840f984be3e8c06c80210052156c07c9431206e0cf485480dd09050cf60488037051a0b1c3f590af0f2a0b04a3990b681f3413407c9000851b091405140f983ba071407c90ae84bf3e8c06c802104be42a4146833d01ba42d42d4904d006e00a42ad847b06d23f2c8c787f511aa286433d90b686d3010402a8082867b097c8548fa30042036410d80dd216a0ff4563428d84be42a47d190b507fa16a4010904d006e0364014855b0906034c0518fcb0fde1fac3fa91430f2a23549898a19206e42dc14682c1215e074411a90228583174493f428d91e2400212fcfa3216a0ff42d48021209a00dc06c80290ab63b3c768869501f6028c85b87ef0fd6453c3fb8a4908820e9485785d1051a0b0419e804103160214026805504be3f2a19ec21b0cf631ba160c439138e48b44a78b19043601042dc80870c0a020c2808e5116610a3663f927f04350366010904d1ea20b0406c90a91ea200848268fa3051a42d419e8fa3004241347a880d9051a42d4854802b0052156c23c841b068a50c481b809101321fac3ca87f728e642dc2168fcb009e02b21a2cf510297052c826428da15200ac014855b0b520ff405187ef0fd61fd48a787f711aa40e450c90af216e1aac23c841b085a3f2c027825f811a02b206cc0d91f463d44010904d005210e407181910306062c12f82c1209a0e9c1fc8d2318322e7408e828d1ab22c9c65b425f817a357a06cc021209a3d44014855b01b2097c8548483067b1adc19cc1e9215d097e8268fa313ba0b0207ec25f08962c4a06ccfa31ea200848268029216a036485480fd05834284402814b83b6400207ec0291ea20b04015836107fa16a458580a3241a1fd485788d50d56286485b40d99f4642d41fd922d1616086c1d380fc804300840a5935f214200847d180d902961afc85482450d7242bc0d68037074a168ca25414b81b200847d180290ab60ce485480df0d8a1acc23d90af02960cf4800414b8082021c041805b00aa10dc28d852f029605c219ec1e10eb241d219cd0b50872091419e80d11f96023419c90af0d9208a481182c7214220140e59000858f0e94163433d848a42d419e90af16160e94850804322f6021a19ec24506731ab4a1990b7214200dc2d480fb8146458497340d980423e8c014855b01f642a412280d881f7037c24140d981b6097a010cfa30042036485a826101f50b1e1fc81ef8b46513207dcf510d7e42a435c90af07562c2c1fc81ee81b31a0c7a880d921521b1435990b7215e3d4401480fb03df42844028e2881f718342e4859f00560ff41d490f514a621f498f88d3119618cc2f7871d0a7207ac372920681b30fec06c8261161503661fd868300560eac1d390af21421ab440290b7200218342d58c44804300a42ad80212152038424140219f4600840d680d9215e3d4407d802b01361fbc8a79349214220143f641ad812202340f740d99ea200ac014855b0b6636948ec90372046024402882c72152120c23c80d908363f2c05681ad0ff10b1e16380fb87f203ea163cf510b66476481180511b4a40dc048819d0056026c3f787eb229e1fa416380fba142201407d42c79ea20d541d383690f9e0dac03980f30b5a03ec7f08295217100867a88fa3005242d4160802101c242a2010d0b507f6008485786910756355a010d0b507f600ac05187ef229e008485088050b6e40048ec821e8583156c24190a907f6097e58f844d161509161fd83f9216a4d7c8504225868a1faa0f7cee51f9506de1fd83fd215204b61e090a08247089c81140fb9ea2400471481c901f316cc8ec9022816308ec7e5409d827203ea014c029032600a40c7854701f2058404e91ef010e3d440db81ef031e151c8f7808702c23b3c76880b10d7245d471485bf28ae048a058c1ef031e151c8f780871ea2058485a812d2046089c1128229043a3f2c18090b7206e024c30681f7107e235405891451b1e42846c690b9263a125c1448fe081631a0c8008e290b561b14058863721520fdc850412d8392074c09641ef831e151c8f780871ea2058412d81b7a09a076c0f2812da002517c83a409d813a06541338c6b209902762a381f9013a4ffc09681612362515c109412d82c23b3c76891770b7e084a04ec1f9206e058404e82111f464004048803511de07ba04ed037031e42d445d8839107a450c8a787f3013a) (ReplayFast.packedGroup 6 0x42dc0578147206e087c01785ab044e07d20a3c21f01630874057c0af016206ac01083f11f4611fc81b8091044a027a057d001209a0da4800904d004202c405783b9028d02be85b802107e2095405780b10b7e11ec0d54255a06e18447d1944901220786146883c815f41348008369200241340a3904d20020ce40d594c9015e092c0ec82bb20e902be85b904d1f960784854841f0d1e00841f8823121323e8c046809f0fd61fcc3fb8847015e0c6c12a4339a09a051c85b802107e208cc81b8fa3006a0a720f0c0b100423e8c20490a1006e0fc40f090370122089405041e18356078423f80b0853b02441a541e1816200848008fa30812428401b904d07e20cf441287f3231e02847e58091206e08cc0a3c1c5204502c6826802107e242d40a390af0d26167c05890a91f460a7485b81e106710a762cf8a6501f6234c001828d8fe6027a0f0c1e1216902c685a8147215e413405881ab00423e8c14e828d216e0ce40208059108222b40418b5d08de31cc11a8216851b42d401081ab0162051c7d1829d215e0fc453288d30fe60a3219cc1d120450a36020802107e20a347e5808d013d0a760d584770259051e05881a1035600842dc830f042e051c2e8816b0c46104c1ad943f25fa166c37e8ce109ea46e41478764828f02c40d585b9008200847678ed1216e0a743678413287e0f1c30186070ba6051c670429da16a41347d181ab016216e4020802107e20f2c14e9023051a3f2c046809f039a1fd483a88d505224bb42d390b8853b0f2c02c85d7010611bc301416b879605aa0f0c241046a3f2c81b860f227a4c4a058d0b51f46400401a904d0b5600841f888f1103e209441387950fe623541c3918f25da02c20d5cf51209a0ce4010834503c241347a881ab1f4600ac1f880a30fd61e541a7829d07731a842e886170482460488c8680869f3e8c7a8904d216e073c811842d216e42a410782331f96038c695841f159106ae01083f1081242847d1803101461fbc3f5914f0f2a40e4857829d0d6e3e8c20490a103420fc42eb859103560e84228836b019a15bc2d69449217240dc30e917283c30d147a8904d00420fc485a8fa30056028c3f587f50f2a23549c2903703c20ee47d1802b00420fc405187eb0f2a4e141a79036877342a485a904d216e4b9c2d390b90522079483a41e187e2078485b834f846a0a760e7902283c34bb40e78a650b52169c81190af214242e42eb8049077e4afc387933e836f1e0c93f860122da45141d087350e16011485090b90df23f820a5c0870106016481181d5029505ae35582c08297053c83a40f98fd201ca04ec29d163d00a60958026804300a485080210b7a02742689433215e03e41dc904d03ce052a07cd0010052428404e9433215e010c07c81dd209903e60f081cb20ea408c02c84b2813b00a4850809d265a3d4407c904d03ca052e261907481f300a4850809d009200842de821122d902767a8802921420084800814b1ea216f47d181ad200200ac04c87eb0f2a078c857809d1f96089c10f409d8d72369481b900103e6072407c4021805242841ad80211f4642d404e83c1008650cc0db90a9215e1a442cf816b0342171499682cf08f21b4c58f8075069d11e62e29387206e04441d3c0910c1e3f8431b803322c505ae85790b521521a447d1900102d6086c3698c7e82d700d42cf80fb039603e68c490b6813b42d401490a11f46008407c85c500920b3c99681a11ea20d6c0b590a9077e42bc04e8fcb03ae408c02f834f8222456204ec02921424cb47d1802b013a463a0b5c02921423e8c01080f9265a3d4401583fb014602763f78801092a130c0889075013a3f8207ccf51200203e40a5c1db209903e607c90a9077e38a207cd0010b563d440158ecf1da20fec07d90b71c52072487985b70d5a462c2e8902313021d348954029804203e41d0814b074e3e8c8268477216a11e41e590af0b4610e401b83550052156c23f9037033a0244a2685370a2a3f2c069834f216e1a3430885c928e620e40b5914f118617bc1b6872103ce1b9c9034515806e463c3f58795278911fe2df847b808211ea23ccfa321520fe401b82a3014615bc2d187eb215e1e5497a9449206d11de1d08244874f052c07c83a7216a0eee2df83b984221d021d3c0f900420e847d181b7074e42a41e590af149221f446985a90052156ca268a65011a42dc4d08fca858f023416343a7949221f446985a9289a4b9c048808d016342dc0589036829703e47d18021074240042d8814b209a0a8c85483cb06d10d3e35293fa854700dc0efc3f926da028a0a5cfa3004203e40a590b5035a40042d883a10052156c7678ed1289a0fe485480df0d7e0eec1e5847f215e077c81b82a3069e048e0e58122869f42dc2d88fa3006e07d60fa8fca854708a412fc1cb2045077e10694831a62088c7798208829700dc1d081b703bd03e607c904d1ea20ce47d1802101f20e847a8814b04be10e412290b50b7e068401b80291d9e3b3476885e30d6e50c41a790370aa6024404c87ef0fd6453c3ca944928e615bc3098615216e0dac1b685d10a6e13749b288b1116622dc28a912311c2055434c817101e21274371879b24c6187c22e896284bf0e8412290b50b7e068401b836121520f4c1fc80a30fde1fac8a7879506d615bc2d690b9289240dc30e9431041e)) (q (ReplayFast.packedGroup 6 0x1dbc29c8f610dda20143cc830d1d5648c430683f70b524eb443148058e3a1dbc376890927451fd6090831d238647423f6caa907222b6a187c161061d0a161428bce8fcf27b45d647e589d2045c9448daa8c4f13a408b86271b5509be8ea89ef04dd1f462f38cd511691f3e5a38c0524a6300a3bfc6170d010c3e3bd93c0850315844588c0525e6328a0f8c21b042e06c40f84017803a005a075cdbb0e1629d439480eb0e5648bc3a2829b19420a04187802519611d8637187852a321d9a3acc32126d51d563e18de4840f0c841798c691d32457c0de823526b608cc103835322e51d360d381a11e491bbe1b286ef1ce5042e08580ac8e931c3414f47478eb6235a3a2c1a703420a62380c74925091bf634290588dcf2bd46478aee8dcb03741e7469b8bfa1a6a370c45d14b11b2622685e724051b1617c829a8d7f09dc73246b98dc6528a359c43f250d11fe16f847e8d5b00ac8c746ab89fa262a353c7b313d50ad617782b48957166425542c9a12a0b221e4c353079119761a988a4850f0cd414345b58b6a1c0232dc0cb019a4cca31ac77f18a101ee27f807a867f0c6c19f461f8636187a319c2a7049112c648384b1121d0cfe19f861f90ce266489d8f3f0a12141c414461981962cb230ac4a91719184e87c8bbe8c1f02f4a4d460589ba52522fbc071089a17ac6a145ef8dfe4bda2eec4850a7a229a2b7cf8d0ade419a084d05307f23e3203dc2e9024e042403d81528b670b6456b45ab85be01c42bb459f9dc63bdc1fe8de08b1b178c37187448aef13b43f394ea8aeb3d6478683fd1ed115be1fe90528a9f1cb409382ef059511e6a48847881474254a3680a288b7116c5e744d783f6435a267c58d0495016e02b805b2261130e5cb87bb173112ce2f1901c86870b842f483428903339c759895719d111fe09a88db05b232ca0a0c071028111ee59a8b0688f315d47428be688ef1bb45d543b78c5e0eda22dcbb107222d5a216c3e90a850efe39393091cb90ee68fc91e0874f3b145ff4387962a01c455143839fd62a321b7c44b15f90da61079144869f0e8c4f0409d813a2cda1a5c58b03850d1601889aa867b28fc8b94339a4c61b8488042bb8aa2400a146c15b23d9097e1ae835f1d2109562a88898844b05c40ad8196843f0f2c94b420989ae549a0fac05711e900be3a38755250a00ba0f7c4f509fa1f820f0c51d0fa106de28e930c835b147c9a041ab89022edc2414199852a1d8a0a8c0912899053639685230a5201fc04384fd11f5052e0a8814909b1051e14186e0825b1d843b441238b72462a057c5c5015d03e6254932c81bf4ad40bf40d9a29e2342058c041099d028e47382ca813f04945988ca08007027c00180a2815f012425483848143130c996408b831a021a01eca9b00e22c32017c083010e1404598402988b603342fc4021837600a200ac3a10705004e0578013002a1a9c30b8021077608442df8f510cb200bc85781d7231100be2e881b68043004c057801500420fc4800802f1ea208a481181cb215e46041d083c72142022c01e85b106d640dc43f87f5016100be80081c92311005600980af00420fc485a802f215e167c7d180a1002a3d44114902303aa41d406c90a908261a442e29387051e0e9c81b40d9802602bc00a8f510142010401090b5005e42bc7d183f101be08bc1118fcb206e0234a62883d0fe6452c01b812d0295005601790af002a0662017d0b5002602bc01086ad0ba23e8c050927f005e02bc0098223206e024401083f1005629da050c0211f4642d41f890010116428c81b408b815e088c009402f9ea205ac1e38412802b004c11480ae8027004c85780af005e022c1dd821100420fc48a28fa3214248340d681ee802702bc017808b07763d442df8211216e00841f8916d228a01148508fe106aa005481b819d0c22004c81185cf03a641d41488283217241bc2d6814c8027022c01780af042216fc8b680451fc2004c1dd8f511f4600ac0d686b900420fc4113916923b2537c7e582eb0742013c83a809b027203e43f74015811600bc05782110b7e45b400a86b907763d44010821d12420824811854f0ef61e6c14881d320e9022e80090b7015e00841f880a1011502c60a38fa2814302bc0179001216e00841f882211f96087481180531f4606b401a80a10fde1fac3fb80b121421024854841f015902c68a1837881173e8c81b81ad0c2236840a3402fa16e42d430680af00420fc401790af0b921a1453288cd119e1e5445f914f0162048c7a8804101b2408c0d5903703e651cc3388fcb0116106c79941aba70e170c2e290b9214207541b79075051e3f8206cc21d206e07cc06c4123a16e00841f88a6511a61fcc091819983ae408a091c0af00420fc410e90371f46024401580a0816342dc01083f114ca23343ca80af200202c481b81f302463f2a0a3c035229502c680080b104bd00be85a90b7015e00841f8802f0b723e8c0a38f51270e40dc04881e128e5051e0578fa3216e00841f8802b028e16e4306821d0416408c8b691450336173c02281d321423f8483a83550b520a4414190b920de05361b786d926f100be85a802107e240047d18035005e051e7939036805f400401080af216e42d40178f511f4600d41f8821d204608847e5808d1396028485487ef01be0f2c8a1808715be05340cc402fa002) (q (ReplayFast.packedGroup 6 0xc7e29c876f09621e1a187c43f0d6619ac46f869885db02f424542cd8a725212014c1910051095e1ad919d019907fe22e8e00826318bc940853a81fb03f458882ed166d01966ed91a2805304c401481ff0f66095c72a8351064e470418f84a900ca022e4af8937125a0c3c05a4065826207fc38587b3063e18e43bb8e190052154c3288e5f0e8a1a9c56591c104ae0d4416692a50baa120c04593d7226e417484681e500c90c7e70c865100521c2c3a286a715961ecc2a284db0b1e033488e8602861f0bcc25f42638a52148c9ef926283ff04c401481ff0f72061413142cda4c6503a131c2cd04c62bda16dc4390ae10b361318af3023a098c55541ff84c607fc0c28aaa850f141ca0f41ff83fe0f6c131c30f026107fe08e8ae5031a04743168aa28383141c8834131832a04c209bd077026d04c6098826315e504c6098826315f1053625480b4826f00849de4131826e0704396853900520ccc254812b016a13740988dab116622d445b91231136220c8de88e10e9a098c12b832511d205343b7893d15ea2bb4317869d08960edc3c38aef0dc644cc485865d0cc61d8427e85f715d5053629c84a9016a13746d588b322461d3445a91bd1106226c095872d05420fc43b78af503fe18a43c68787061a1b8c374885d10c244cc42687f304da000c371893d026a1cb42fb8aeb09fa1d9c2fa8edb0bde09dc0a68f7f1f1e079478341ff927a50f40ff80a512161b9a0ffd43d042e19740fd8235277904c61438137059a04ac18f881102c20e649d5915f124e04c41d181fe859b3b5c4914287831a2a4a0e0c1c1026e3a6457b42639d3204da0e0c1c1167607040c2811d157907060c281c1114a0b340c681c1023a098c2739251116a22bc29c8735026e06141998bfb0f9e1a0c14391090dc64e52143c4e724a222c479f92eb11021c743b789a7134622d445788b31136448c8cb85390e6a2ffc40f86ed0dde040c7b087870e760a1c186862b0b921b6c9a642cd831a04740c28a8c84c704dc18f892f040303c408881030169070609b80290402098c3278bb91c82086c10b83251ade07ec095943d036200840e088e70e5e0b32100c735026e00a43aa4137832a04dc12b820115a90ace07a80f30fad04de0c2813705b630ec68d816127821db415942db830a0b6c09b83208567095c1594321956e2bcc19093f504d20b643fa42b3864207e49fa826905650b6e09b8257031a2e24100c32103f24fd48db8284826f061409b8201157904de1008137030a12a426a84e905b602d42428aab157224b4494811b09d21dbc39381610b6a2ac443e869d0642396c9fa88b1156646dc13c8f3f11460e8c4858cc88b6b046c16c883089ab063454642db80524dc47ad42018c5a0802142d4d90f1508061008285031a2e3a142c13709520804a3480b509ba5002100c137002216d40c687bd04020a1450b8bb0850b14e45dd42818a761ae499d4137830a0b6c09b828119b630e468c8d87022200a42a695351ae2468429f86e30ede4bcc48384d48503063416d8137050a14e42e68b8d09d20a022e6c1110a9a00a4a9a8aa3234213a492888b311361b8c29c876f09ab1e1c31482571b2112263db91a285b7061416d81370912485c64f448985b604dc014848909aa30ec2e692171905173695889170222224226ac2db1676122416d85cc89130b6c0c68b5107222e243f3870085b70b6c08e8aa885b704dc16d811d157a00a455581110a72046c16e854d10624684371912885b7063408e8a8c826f04dc59c8185026e0b6c5f78391193e33142da89ed0f850b6e09b818d00520b6c2448c3b063a1352244c137031a0b6c16e84888b9b0b7401485cd190613522e6c32127ea09a43fa4489956e0c7495b80b485b72d4418e82db108504de0c28137031a2b9414280b51e9a2aea09bc185031a2954199881b023a20945fa8bed133e266c38e91e30ede14e49288829090a040c73486ed1ec222c44598137050e3cfc451889b09124bac3c3830d0b9a16a4306934c904b209c55e481b831a206c08e8b449037063438e8a55103614e42b088b5115e0b6c412481b907e2d5a3dbc64f03590a161428c408eb318bc40d941a89ab310c9c141658eb213541cd81648eb3270421b852f01bd1c063e185b48c834b8c62189168b6b00a43ac44f784e6457c634921f046608d421a434d8dc60a6a178c70116f100a60c8818500510b9e29b920680530bc4173887f0aa64b443db864d0ae61ddc3bc8263156a0a449f481a50cea1b3c3658029043e16d42eb81c485e714dc29a8baa85cf0bcc17343498c8244048dc8cd285cf0654173834905a22adc55d8ab915621c74a1142e7832a211c1a48dcf05ce4f1c57b434990fe19541a6834909ed229663e8ab690ff06140c8887e903f30045a38c05103e2ffa43fc2f310fd226608e8b3a90ff21fc4238af890ff0b9c178884707b621fc274925111623cfc57b871d155651a496c487f971a2d1c9e18b6a90fb506c5584863a3f602d21edc19515e507160e28863243a0f6a27bc5730522086a270c4e109ed07164318f21038a3caa431cf3d243a3fe2427c4090435211e19081f913691276271849c90872f1c5e492b71779210694d8646907f4f0c5e7483189d205848d180f1136120a6a09811d116a27f45f64827a71602d2412c11d27462d3a40fc71d09d2) (ReplayFast.packedGroup 6 0x1f3405d874106b61c0412b84e70e46097485790cd1f5a00dc2af8e33116e23848c68663053a0d4c81e823721820cdc9368a508e831bf429a853914f9095e045896881771bf453c8a8512be022c54080cd06be095c1f78a670176469c6f38a5d094a29fa391c6fd0bce0972380c6fd01164e8454346599512164c2c38659019a0d6c12b8e0f14da433c225836321ba117453045b5819a117c2da46fd8e02095c51a86fd0116064c1f78a2f023a26a237ec1830e01166640c813e87df022c9cb8a8084bf096409f408b8116095c37e80cd00320d7c2c980250b320d742c387230cae28d40c187411dda0bb421b825f0cc610e40c583ee8e83022c37e82570b26161c32b8a350d4e2842391c6a70116033400c835f004a16641ae818303161d0477682ed086e097c331843914220fbe1f78723131a25c43b589848e470fbc511872313511d0604583e387c604fa1f7c3ef01151bf66fe808b81161bf4066870d12bd022e37e808b0d4e251439184ab12591cbe565813e8e4713a418d87ff103a246c3d48663085e0d4c21c80a513d21592045c08b124d1c362a392cc8dfb022c49386a7128a1bf4380ca3512791bf64b1896f0ede24f4373893704a6391a373ce99027d1b96066835b06be15449ea46df8ede391a36ec23b042d1ae675381968d4f00a409f408b8302063c09f808b020a0bd41ad80cd0aae369c00c835f004a163c2c3801f0aa254d48f38df908221b7422882110386020c30182ac842f085c09f464b819a0d6c1af8cd88bdb0bd4082870b0535022e066855706b637446d3808a8bbf0bcc2b14455819a11542dac67b085d086610c813e8ae3139c2ef9412869b1c34729829e856316d426d42ab8652457a14cd1bf21f109c60cd819f0555064602780f3005a046c3ef88530322073c158419190a21c8c13881cf0555051623a8ba4827f0a640a28191027e485c5e94145828a0d340c8813f023a12a462e434d8322485c09f4299832215c409f416985d609cc14c832902d2424c72941b386520d1c6d64191832206cc0c0818b028a2a9c08e8ad1238a2b020c8c1b30302062c0a284dd0a6a064455f41b3828a137429a834d03662d649338b4303062a3a27bc447251506ce1a6814509ba14d42b088bd10e222c427b81b305be0e6455f818317a20c6c79b81170fca0d04052859d00d209441298c47079352b44fd439985be137429a8561117a21c445888530632046c8d58341039e49da1a6c1450ab613dc1cc8197069a137429a8561117a21c445881b317a62d6c18d8f37022e029416f859d0fca0d0462a806904a2094ca568c5a87330d340c18ac0869b05142ad84f70d72065c1a683c904e604ac0b083291be253cc8af83051cc2081477680cd0d4e009a1a6c1450ab613dc35c819704e60d3432585ed17b20ca41cc8e61089a49945ef45ed828a11041ccc4f70d7206cc0a28535065217b42ce8be1022a0e6235cc32b1ad653cc06686b88c972d0c4ba89730d710d361398145023a00443258b6716c20bac99d893101e20d32325c14509ee06cc08b859d85be293a1e4c273028a137429a8561117a21c44599123116213dc0d989c513862d7c35c8bd7023a322479b8c750cc60294175923b1e4a2b4c18d827302c2051416f834113ca094407883c889ef125419986de89b7137429a875884cf22d445788b3113622c479f923c8323499c55341458322324c26d81450322064c56841458322064c0a2864b032105160a284390dca06443738b690ede0ccc635826705be391c90082eb157d051637281910dce05140c88b690ede1b947238abf15821b9c567831b05be16743358ac906520bac27b46f7a232224c05286630dee263a373c547031e1eec0c991ef0dce021c54792570ddf0b7c1758f4a8dcf2a3c55f8b690ede151c88392f302aa20240b880f116362b12372cbe30321136e372819116d2136c8f28be28dcb06440c9864b831e2a3a0c8c64b03222b320e2c7470389192e0c58acc83231b945ee864b032206ca372c1831599192e0b983330c962b4c62c8b65244e32345b28553246a1ebc645831b04a60b7c1a0886725e648ec625464b97ba06cc5b28c590dca192c62546e5a44e323416f876f022e276c9798e471012073c254814309c604fa36dd21110124d5235cc27302560584097832b13e20c14353c10d2941192e1398329241e192c5d98b648c9709cc1948301040a483c5ee81b313a6489c646872d05d64b2c09b462ba2be09cc17592228bab0b7c1a045cd8f5e192c70b45b58dc61e1478d457182b651ba26dc18709b604fa2a2d3cf28e2245c37191bd13b2461a26dc18f032606545538a8f0366135676086e328e112fe85e8e5c827f04fc6818c84827f04fc6618bda827f04fc624862d1c9a2d8a09fc13f15a648ec62b413f98ae047464389cd027e081c0d9413f897e2d8c27492511162045c62b811d190e0c6c66f8f3726620554052866305d609cc45e8871116a46f416f813f068203c4128829707930a6c2e183c8897f315c08e8c870a020bbc1398105113a223414b870d0e8104a61c5844109ca045c094943886a309441a883b6891747a483490e90d2e437a0dec1bd05950f6e1ed905520be1a1c83043db87b61a44345906487b71bf482b43b79bea1a3c34a90e286a31a3434b90da864f1b941ea43258ede2082190c46f1ce1)))) (q (q (ReplayFast.packedGroup 6 0x4fa3dbcf7d027d1036206813e894b129409f4247848e04fa3d9d4f1027d1e864f6813e8e671ccc09f478fa77e04fa3c6d501027d1dde92f813e8ec346dc09f4759a7ea04fa32ec65d027d1d56640813e8e9b1e3c09f474b908a04fa3a0d3eb027d1c46899813e8cab445c09f425d84ba04fa321c643027d0846108813e835f06bc09f420f841e04fa105c20b027d0836106813e83fb07f409f41fb83f604fa101c203027d18fe31f813e84cb099409f425b84b604fa327c64f027d086e10d813e8ca7194c09f46518ca204fa324c649027d06c60d8813e8427084c09f454b921a04fa1bbc655027d0d26476854109e2472438494410a961c448c28573008e1de4204935306920dda388cf150e22382a00cc6a70dca1d040c980188e8f069c0d0810505ea0a5a00cc18f15422bd458284a918ee02d459f818715720b944fd8f0b01e2043416f872d022e14f441786e300310b9608b876f09c60b5497989db1c8e202417247418d4e1d045828b3d0dca061c0c78ab9244e2a823a0c1930dc907c60f8813e8e4748ec4fd4701a3ca151405a4639a6421c2c1f786388dcb1a9c68b86e5178a1c0461b813f1a8e1c8c6f482d526451c8e3728bc50e0230dc08b8d471b0a1dbc37389fb05aa276c7239383237a4ba46c184a91af21c4e27182e48e03060c59b46fd961e04fa372c18b166d1b7618c917882f305e409f465f8d4e304a32cc18b157119362cb87668c97175c300463b8aa61e7a0b4c62304b1006600c8168836700640d942638032098a1b9c01906e504de00c8136869300641a441f1803207c2301c0191215059600c8164818f006406340a38032028a19cc01906710cf600c833c8bff006492d425580320952010c0190041037e00c80de8bf300647ca45f180322a0a2f3c0191f25177e00c8eda8593006416445b5803217c22cdc0191c91165e00c91b88b270064597458f80324cd22c3c0192719043e00c810e8a93006438944af80324ad2089c019022512ae00c8a9c894b00642574477803217e2238c01911e5116600c891888ab00648ed442f8032239a060c01901810fbe00c926287b300643d0435f803245ca1aec01922b10d6e00c912686a700641ec43138032440a12ec0192201096600c859a804f006401342579e02071c78141f983f204fa10ac3a10c0507fe17f82ca832334bc581417f8a021d9a04ec09d202e05fc2228b1c82ff405c58c41338c9a04fa066c4e7063618ea065ce41027d02ee10a813e81170b543c04081a30604fa014c86b237a219c79f913b24de48649204025a5ca22c40ac913b00470644a7f401f89d2045c18b82d50dd6050a00cc6fd003212ac353802306b6374400f925d032d007e6fe801980521a9c012808b019a164c2c785870cae006400f85ff017628e45288a3b149611242f3862f21aa020487340bb8032007c014802500460d6c6e8854d24ba060c1f7811d12e226b44b589b6810311843e6401f8046022c0ff80cc8033008c1ad8dd10046497401486a70046022c3e68e210046022c1ad80190b1e161c00f84f3010203f42ff848321b243240998f6280531a9c01180cd06b637fc92e919d032e032c011854906b603348ce86a71bfe49740cb815b1c4213142ab817f065a1d2a012c08b1325008e012802303261bf405d896e804b033401180250326063c00c801f0a8e447404085870b1e00a404585ff0b2e1bf438c835b21d63db486981338752252a012c02506661bf404580290f8902ee045813312d1009637e80250d4e2942012c6a7004a022c9368a4c805316d40114025804a00a43538a3a8053192c011402587e2009405d86a7005102ee2c386fd0b26195c01180cd06be1164887842f045e1b72014c08b149a290451c84a514950096011808b019a117c2178663004a00a43e08a4d148228e4975883512b500a601280cd0046117c1f885970116161c37e871906b6164c86990e107ee43bc32f80291665009623880238dfa022c066835f0d4e02ec12e802314a229345208a3b0dda24c451c8fe90dfa1a9c0118a510116293452086ed04ba28ec2cb85870e32164c32b87cd2376292a011c0bb00460094255825904ae1c5c1a94257819a0d7446e825684b302ec12e8023004a12ac18980cd0cf610bc21c85df1166226c3a0825925810c4e0458a6b0e2e26ba12cc08b0dfa1a9c2cb85870e321f1c1ad90d307fa3ed2012c02304ba02ec3a0808b0dfa1a9c2cb85870e320d6c2c986570f9a00945438a7b0e0229a4273871721a643bc1fb855f136e22d40c088af06262642012c08b0d4e1bf43e6858704ba164c32b80230b2e1c64066835f004a096483590ef0d2618bc875894f1dda521a12cc02501161a9c37e87cd0b0e09742c9865700461154317825888ab022c23b8a6a84b3094c8334025827e008c12e85870dfa164c32b859701161c6412c948912d2253c05a85e90c5e1bb4872402381761bf404586a714fa097453680230b0e164c32b87cd1512094c4b7835b0cb209642b740238dfa0974536808b151600640128023003e12ac85689ba86a71bb44d9425d88aa383431483f1019a0d6c00c835f233a154437288eb0872097412b85970116161c37e87190b1e17fc35387cd21d602ec3a084e70abe22cc8918353151229ec52f882b24ea28a21a9c5e71295097621c85870b1e022c2ff86a70dfa) (q (ReplayFast.packedGroup 6 0x2c5a1c3c1b5031e151c8f78193007a03ec22f870d11da0ee404380b5244e2d048a391af070e3d621dcc1b508be23b40c7854723de064c043803d030e03ec55e8ab1155e02d48d7937c874f064c0c383a71656489c55943a78a8e064c01e8b2d120a2bba01ec3b90a8e0e9c0da819323de1cd423b84fb0e1a061c0c7803d151a2acc276838b08b6130c554445b877e12140a6403d8772151c1d381b5032647bc39a847709f61c340c7803d15360e2c2618a9123961434254935109be02d201ec3b90a8e0e9c0da819323de1cd423b84fb0e1a063c22d803d09871cb425482eb016a1d942c68768807b021c01e86ee88b7116c56e82e50299116e08b84a9016a0d8c2d543b98a8e0e9c0da819323de1cd423b870d030e063c07d8ab115322c6418d84ed07160ee456d91cb0a1a0efa1dcca99010e01c47aa832915d90e9e1dc8727074e064c57284338dce2bda1dcc3b9063606d40c9854723de0e9c23b92af1236064c0c3818f01f6156c1c1875f063606d40c984ed022e263c93780a50a1a10cc3f1838b16550ee60c984d5074f1e0c0da854723de064c0c3818f01f6156c38e838305c61c045588aaf1d9602d477f90f7074d06d60da81f9098506d60c7855b08b606d41c881930f6a061c55e855b03261eec0c380fb070615040da855b08b60e4419987bb0986061c2a292b1122e0ee42a1887f18850ee60da85451d8a0ee22a2c1b50a82116c2ad83910986061c18c8eff0a870aac5f6454188b614fc0da871d0ab60e4426181870dda15a42a082e318da0ee43cc8805066e18a41fb825b240202ec148905a8a830aac6e98861168906d60c784c305561eec3da81870326150407d855b12ca2d041c18ae50ede48ac17282d513b63a6c12880b5036a029427894a71d82092438286748a83064c3dd84d5830e2aea261c1870326063c22d87b50f7643dc57b855b07222d1c1d3c2e30ab60e4460383b9256e0e9a25fc58704b607c223fc51d1c390ee638e83b92561116e0c7818701f6116c5d587b50f7611fc6168c2f169a0b8c95b83190bb61b9c5f5447f81f6116c5d587b508fe064c18d8b2305c24ada23fc0fb0f76064c590445b8f7603ec0c98b21031e061c3da87bb01f6156c23f8c2f09aa116a23fc18f030e13c42a080fb08fe2d3425f8beb0dce2fea23fc18f0326061c3dd80fb0ab615141c1443388be19ec2194477830e063c58a8aaf152e251c25480b505ca2b642cd8aea88d7236c619847f173103ee0c780fa885b019c01342c58f721f843d940fb88d603ec27c84f1110e1f840cac64f082503ee23b81b508d612243278413110e04441478289030e473c0ca8a710d061e8412d821701f650fc3fa8239058a130c23c882b20f103ee235864f0826221c24481110fc203fc14782950342011c2a183e70a5a10b40c391cf032a29c41f8868301f511de235864f0826221c24481110fc20684216885101fe0a3c14a8289008e150c1f3852d030e473c0ca8a7107e21a0c3d0825b042e224407dc86d0d5211dc97b84c3066211e47c88f4120fa236483d907f0056169c07d4891a39e29c4341943f00b21fd411c82c5098611e480d48878c9e096c10d487f85560be2261cc3311b6130a43ece391c7a1e14717484f8a52149c4278a091d85130e23f84c2802f444400b866090c30c6495b4851821a03fc013484984e60be2414c27b04b115ee2df8828886710d421984c113a109ae1bb8412801b1e54424826b04da00342bd81f6909f3bac774853282d317440b4429784e60ba414b484799e233b408e8bf682ff1cb40bf4845908a1a3c34a90ec908b437434490de90870e840424303874a00dc2d18302907f513c489430387f20c0a41bc0b515f60d8c57e41d983b23ce241ac3a50b460a8a418c447087a306a34dcdcb0d36078c7f6440b88163182417c0d7032d1a6e0f48dca8c8b19ec613463d9606111457f45ff93f62fbc2268be884c3098427e85fd08ea1a6c63c86450c7a17fa192c4e706490f6e3bd830682cf059c19693f2876f1a7c7f2856486a30f6c1a88693076d20ae0e89040905316e436647cf8bc20962395c1fb012d1ca641b8e728dbb1e0432cc2690ea9184e93a884a85e32e2c37389fb0c262d4c97988b10d4e2e5c00c880705e1184e0c18aa08bdb245c42a86dc85e32f2c2548612834f154c385910a831b362408e8c3e819b09f425487ca80cb0634032809f8ab60062032c0650f96027c0d385ec813f0fcc03287cb0a02154c07685ed020a1c2c17a829f0f9e06c40668c9b01d6027c1ae40eb8e521cac1f7825d0f3d033638581050a02154c093888d203a0bc4295817080cb063c07586e500ca20a432c91b1105648ec4fd82d709ce060437180cd241230ac47f8537270120ae32c8181187a09f491d8d7f271227ea32ccd1d0302047432c48299a6a4af46a64065820a0192075d359020a493c17a80ea89af43f487c43498f620d2209fc4d7027d0196032813e86e70dcc09f4321864204fa413ca01027d0a16142813e8913122409f4825a87a04fa410c84f027d207e4cb813e885b10b409f4339867204fa40dcc63027d2066a67813e90233f8c09f424d849a04fa3fac887027d1f9e788813e8bcf179c09f45df8bbe04fa3e7cf29027d1f0e77a813e8f833d7c09f45438a8604fa3ded4fb027d161e2c3813e8f734c0409f43e187c2) (ReplayFast.packedGroup 6 0x132428c84bd0c521e7c0a88e6b0d4e082c50188270fce1d9c0d4c7cd1d69054628c852b02e21a9c28c862901a60124246932d0a4e132425e81510416280c1cf87e70ece04142d5827d032d054635385290a321e7c24680d3265a149c26484bd1d16280c20a88270ece11943e640d38742119c50d828f052a1a9c0a881a901a607b411f8e7523ba09b41fe8dc284db34dc16f8105176108fe1d08a1b051e0a5414481a901a607b431481b1034214ac248851904da079c0f281cd109e21f42eb8259052608fc0fe85168527123c6da423fa99208fc6f1426d8742119c50d828f0352034c0f686a7074209b419d8ebb048a3732136c6291a6e079c0f2826d1baa3b746d483cb120109b61fb83fd1bae37641e58d8a83db3a741228dc88353286c14a828f0a5214643c1879f041e00e40d48e971b92024418886bd10b506a62948a1b05120a5428c879f0342124412e828f0352132426582cb0d4e07b42fa85aa83db1a9c26484bd0ece16aa0d4c52914360a5428c879f041e0684248825d008a131c25e85d70c71034e50d8289051e132426582d91bc60b2c06982310071034e26484cb14360a3c14482d905960a840a881b1052a011423383a1034207b40d4840f1d623aa474786d901a609b414991531d5a20ec8ca41a99d0e39d47338e7f0db216b4006826d1b8621d48a98091006e0dac41d83f903ee3a2c73c860b0351103e50d8289051e0b64022840f03da132426582cb1bc614ac2938493047a025c0518650881f0a84022840f03da132426582cb1bc614ac2938493047a025c051864c881f0cec006916e85b3103c16c8038881f05440d88a1b051e01141078e7f1d52103c0e68e38881f1244249874a85b3054450d8289052a0a3c02281a1098e132426584bd03da085c20782d91b923a74048803701a60a4c7088ead104637ba069c4c7097a0f541e780d300b239f216cc1a11436011414782950512054420781ed042e06c426384bd05b218e4294852b03da0c240d084910526175c70894c90b0e0964305843703ca36d2326c1e51b3910de29384c7086e067487888391076217c326865183ca368a326c6a7091a0cec1888ce919d633bc50786f10dd2079446186691b650b660d08a1b008a0a3c14a828902a2103c0f6821707423a1c73a8e671b861b6401b864d05263844a6f94c91d0637ac0268d9903e620e442687e904da0b64039464d82a2286c144829503420114147840f03da131c25e863987aa0f3c06981050161103e35384c9097a103c3b385ab089f39ac75281d11c55103e0f68217052607540f68249054b041422741d5854a07547378e2f039e368a152ce6b1c56073c6cf41d58d4e103c294852b03da0c24152833b1c460752152cc951c460a940f28d92881f399c6ce81cf1c4d075664a82df020a2daa0a8c1b114360a2414a828f08ce0e840d0852b0a52132426585190416084401c83090f3e075420782cb02a23aa474a8ddd1c720a9464c890103a60f2c6d841518c723aec0a88dcc8c73132426582cb0c7219343c286ef02a2371c3288dbc8ddf3a4c71a8651854a3292326cee102a2377a31ccdc902a23a722d5c10508d5075650d82950a521464108879f0a560a24105830900720a3c1d0863903aa16aa31cc4c7097a0f5450d852b041601140d08527092601640138227012d075626484bd0ece075432681511bbe37246ec86390e723482326c4c909960b2c25e87671dc23a747498e351dba1e14152873919c5075674b8ec303aa38ba2d5ca1b051e16ac77445e18bc2145a31ccdcd0f0a377a0a8c5a907fa0542069c52b0a4e124c03a80d3012e009a233c63908ca119c23481a10a56149c24884c70992132c28c84bd0d4e105c1bb85df234604141478295051219441ea876701621932328c4c90996175c2fa864d85961f342358eb48c73149c28c84108c570164428460981fe0bb22f8c1110449176e0df85e08b6b07ac4c1409d8872027488880fc87370e6c06484308b573aa40ea8e388b4f41cc0ea9020885b132c26384930859131626084c500cd163621e929c8acf0c641a0886710de3cfc8cb93e31e25151637188188a8713a48df8902894b154c3d781330ae61e7438386fb0ef216d42524167a3ea059a2a0c2df057d13d6317860d0c6222a433844e584be1e3226fc53712a911de49d892b126a35ac4a8445f906606e2206c11706360d042e3886710d6144c79f91bd25ae1e9a1dcc4e51f2d033697880cc874f1d1432642618f5e0982185c4f506150c86194862a860b09941904169834a05a209fc0c3027d09fe19494f306a60c1431a827f04b10e1e1ad853287071c2c3d7857314de1d1431c43398aae17c2164c65106710af6396840c8043068c010427d825e0b220dac27d016900f601e8193030e063c07d855b036a2a941c18923077106d60da803d057a063c2a391ef0326021c0c380fb157a2ac45578071156a09f41bf898701690af61c383a7036a063c2a391ef0326021c15e43b989f60f6215ec31b007a06d42a391ef03260b7c91383b924de055415e834108b74a8c01442bd836a064c2a391ef007a0c6c91383b9131e0b7c08b855504a2116c2768071057e36dc7a58809101e4cc497986090cc6107c7b192490ace178c0e886cb1e5604cc15e8ae688b72c5458b890515d50ee616f8117102e46f415f8b150e5e))) (q (ReplayFast.packedGroup 6 0x180c33041b3830e03ec2ad803d08f506a614681708313068c7448454830b088410c4175844608620b3c2df013905462d9809c8227027408d81171551027604e86a71529027604e8a910dce2a4a04ec09d154a397448e88710632003c54f803d248e0bc2061c1112345028e3d79358813b0274548923b152502763538a9501462a8c16b80c3013a2a343c086591525030e0518aa32786044a051c923094a0bc40518a9f0186044e54686fd1525030e9798a931162004426f8a98814731dc549409d830e2a7a01cc0cd0169003e00780c30072044c38b809d15ee028c56a411395520c64a00888109ba053455d409d820a54d4199831b0e2e337c0ab815902262b9425480b521f232244588f3715b62b9425480b521f222d444188b3224613748f187250e4212d438d82f50a0212c429c809d02a22b644988e6d07710546052866312661dbc0058815242a1b8c56e8787093219b4054863129f9044e7a6810fa42e02d204ec7830ab61f2404e89fb167a028e7a6814c813b12c429c876f0c5e137c225878711622eec3718f3f15ca4abc17a8bf0807300e408286e7095202d487c88b322460bbc04e807b035e2aac5758cdf050205548d18aec813b00e408286e7021e12a405a90f91162049c65080690a020bbc396834d02560ccc0768ed7014609dc089809d234614ac0fa835a813b1dbc87c88b11e7e1ea433188b711c222d444184dd23c612d4280815115562bb404e824903f6009c05c84f715d50276576876f0ab6094412d833f15ea02741584151911e02943018f371566202c558411380b20d6c01381710a320bfc12c82031c2a029479b8aaa814704140938ca102560bbc39682b50a9e028c118823d02be38540b84039821e22040938abb12ca337c08282e915ee055414b80391139043e37390f68187003c2ad8333032d003e007818115220c64a00888109ba0534551400f8dce0604549400b82a2059c0058355001e259c25480b50a6a137487c9267116624d449d912315c62272007c167023a0542005c151124a06a44a880c3014a002c967894d258644644b086f51291002e49281a9001e002c06180ad0ffa2194052816702a218b449a855b0afa15e41aa848706b222c4459888b127648ec4b685390ede229c0ba88950cc619c43418011129a027447140c3835225442ab816702a218b449a891f090e0d5c06181130e361c744b3810f11623cdc4a182071275043e0a884e9123e4b3c87c92510aca253405a896d087211c40878949089a2582089c11709d21f8c451891b11621e942838daa818706a44a88167022e0544274891f090e0d5c331818511624b3c6d590f924a215944a68509016a25b421c8d2b1dfa05dc0618113102e06244b341a982ce05440d4893b036602943168935037a198c335824d12c106a60a884e9116206a42b28441129106f60b381510c5a24d408b84e9090e0d5c1ac888f2662228c21189430e3a11144b3937f12c106ce0a8816709d2121c1ab8359025225240d4888f030a10aa0d4c167022e0544274891f101222c496790f90aca253416d80b4830b045c89d88a30f46263a0b3c151090e0d5c1ac892b02ce25443538943035225b429c876f286e258449d8185124a13a448183bf116224d444789bf014a202c3d0894c835324ec37e892a830b060449541679256059c0c2894282cf106c49581a912da06cc0b381811249059e0a884e9090e0d5c75389350e4e0b5408d84bb127621640b341b3863211da0d4c41b1256054424383570302249427483bf08ed05464ae8151127625740d48967036631dc4b641b3923e257435389430352259c0c78925127612a405a82e50b3624d20d4c95d0352063c49241a992ba1a9c4a1922702a3061c49540d38a56149c04b842c8073170c0d9400d8352034c024848d265a068426484cb097a1a9c0de800d06d200e41e38151052a0a243b381d5089e0b2c2d541d58a56124c02c8027054a0df201cc0d3001a0da401c848d265a068424885df081206f429584c7097a0f5c2eb91a30992132c14482cb03a9003606986a7001a1e0c246932d0b8a149c2648519097a280c20a882708ca054414a87670f9a09b411f801282a3034c2468150837b034c024848d265a17140d0852b0926298c0de820b14060f0413e8229044e145c1be8e8884fb14ac13e822f06fa10b213ec4c709921782136c491091a1c64312423f8f0a3bda006c00d01a6123414a815083db0bb4071400d835200320dec48d265a149c28c8a63082906a6069848d265a14ac14791a2801b034c006848d05120546996852b2345003624680d3265a14ac294800d04a2152c0a88409041e193c18481a9037a07b47528ea10d2e347a0f6c151001a09440d481bd0d4e132425e876708d6041414d41bd841e00e424680d3265a068424885df287e175c0ea829a83531234069932d02a2068424885df0992132c0de415182a21234069932d0a52152c353848d01a64cb429384c90a3212f45018415104e1d9c23281a882a31234069932d0a52152c353800d0a4e132428c84bd14060e7c20a88270ece11943e6801306762c22006c0d302a21234996852b0a521a9c2a581ed1cd639bc7338e7f041e00e41848cf30622216c169800c83db123499685290a9614ac26484bd14c6082c50183090ece287c6904151891a034c99685290a4e) (q (ReplayFast.packedGroup 6 0xec00b825b1651026e0748f4f1f923e7c852841f006a023410e902100a6071c05690730ff2455c0cd909d07f2026a0cdc3c702cb059485a40e98392039610e902081ab082c81a403b84be00ea03ec28320d900ee10d80d51f92412c072807d2042066c02981cf039a07447a7907321560104148828f0b723e7c046803b213a0f1ca1f830b0c0d01f603e90b120960394074868f04da429485a864b05f61d6c1e5907303ca3d3a074d04b01ca03a417d90ab03d2079c7a79073029e22b2074c07d20960354072949b01d242d406e8f4f03d207948558169a0e61d6c32540e9842e01f485880d51f920394852841f03f2342a03ec07d063a408203ed04b00fa03740e78f4e80fb0c842e880bb01aa03947638ec901c6086c10b8041058216e431183a100fa01d41de83cd078e048c0b487350b2e0d7c36a84d9056a07ec257842f01d1093e127821681ab035410b80cf1e9e093e17f904a81cb0b2c128826f01ca093c132426f81ca3d3c18790b521561b1c0f4904a849f093c10b40e584b603741a4826503460bb485286cd0bae50cca64909d05423e7c10d821707f200dc020857b046208cc0fe82590cba09d47e486d501ca09bc836434984ca0c7611a821684cb0bb4810831d1e9e099484e943304b60c82132d021063a3d3c13280db064342ac0e8904a84cb0c84187902105da0994825833f1f3d00ee1aa8283051e0ccc8368fdf01ce00ec3ed433fa14a0d841fc81cd20e60a44199939117550cce148828f276242ca18ec1cf03ae412c18e90aa864342d4361821a863b1b0c85a430f8d8242d2176c7b9103e0c3c17690ab018650fa176c2652096085c23785e30d9a0744176430f84ca412c10b8f4f273e0bfe0e782f584664082176c23520410b6e43980b485b3187412c42078992081a16bcbf919fe48845c0415399da538c6734125824a07d40a942cb84b6412a15acfdf21660b0c84e41c18d360702158cf491e860ff478442ab812238fa152c0b70376092214bc5890b2a195c05d42938efa0962140d0cf0d26433213ecb9b182e32d43168d4a84db412c855868d2161099e7e28fbf092e3eda0eac1d51a95093e11980e28497273c1fc8e1f210908fe2748988840f131c24887ce840b146c2a885588403329c4988ca883833d1c73b8f1882ff0bbc0bf41b5836a1a44345900a836b4014342900683672eec28481c08323096c127417b8b520ff431b9161000500c64018baf023a2d32016c02d00623dca0b2c6c30eb6181a0b1c551082d05463b7862f061d04f6257858e821f211483390690d0e417206fc5af0b62432a062c253009502ee0d081a50175012e06280b509522c1c0c8804a818b00e458184dd0a6a080456b9267155a060401c8b0309ba14d41008ad724ce2ab40ad8ae90e4e43e44588f3f0096043c584940126060c5433180c50ec20e8a062c94101be02fc062865b10a2058a06fc15b1282059406f8aff040a054412d824a807325040d980390e1a04f41368b08827b06cc01c870d160a13ec0bd8ad7030e04f20bdc1b31282166c574403995fe053427d803915fa151c242817b161205440c387bb031e2ab48f7809d15f6138c1c5935109862b5a0bdc18f021d00e64a080fb02f62bfc0a8826d007105ee229818f00963914584878301f6054457f81b309f6061c5748b05027a2b5c0bd82eb055608cc8eb417b95d21e0c07d815115fe0c8439b413d831e0274556876f23960c7474d850d014a04f437b912d15f60e242769350827b2ab48e5850925e6241c44b880915d2063c04e81170a8e1dbc57e862f0f0e1b8c62680b509c604f493a849a827b02d42718361092e20dc807813c82a30544582866b08362c243b78b030c7a14e42b1817b286e1a7445880a508422bf44478f3f0a0a38ec56b8315036a48dc5564151960a06cc10084a9016a106c0c3815084031b9c57441b596060044574415195ae2ab458491cb02b2055c288850d0a121dbc74d8ae925e624fc0058aff0cd602a40c7809d09c64c6c20e81b515fa54d4078815123e506d6444862f08060ffc01b8c53231d06ce0c7804a81df180ca2980268097012c133804b007206cc11f404b80960274583871d155a081c08b81b50f8a156c23d88b924e22bea025cb07013a061c0ad8b03009603bc3e3820128ba02d2100cb09160e13bc92888b5115e22c479f92eb0cc622cc44d85390ede1c7437687870e7618a42f1825b0d9500e65838191040200e2136c349031e099e10080b4849b13ec8e9423f8aa617c20dac73500961f2c10081b4840f1cd40d981968403043c583809d04022ab40cb81b315d22c1475184e325e623dc8cf4201821e2c1c04e8187160643e445a91bd04022b5c339953315d108067278ae8832306040c78aad023a2c0a087cae918ee1dec3e181968097012c57440ef96120804581404b96062c24582804b016a14e4273826721f1012e581804b03020474556404b8a9a043c3718161160a2c0c584853909ce250404e811103222b5c3df819715f6158409789bf0a16012c45880ef014a031c1b7932515fd064629c871f05ba15749188afb0a160dba087c191016a3bc40874191960a2c0c584853909ce481407882670abe2c14581953506dd043e087809d09de04442a68b0516122c0c8ae84ad03222bec1b087d1282d043e58486ed021d075608e8c16837b) (ReplayFast.packedGroup 6 0x39e27e85fd102a0c9c14a83950679039616f811724f6171c1a08f8100d601b40ab81590052314c43c409b8326060c25481110a9a1e2c04d8c9e818b01d442840a38316028c0748183168a03140c9818317de2f945f98553242e2fb429a90f9116a22bc2749253241215144fd40c58d4e028c0c18b4503262fbc274899d01d2039406280f701e205b43858383095227ec5f6825321f2052429a88b3117a04ec891887100d2126c1a08361062a11e4633863501cd03de35380a3030647245f680c503262fbc07480e50aa60e0c4fd825321f222f443883410f1611e2062c1930146060c5f78b45133a03a4072855309522fb487c88b3117a448c43880c501ee05265f790f9116a220c5f4859d00e2052453983b106c617ac5f585cd13f505265f48bef0bfe111c2e68bea81ef1a9c13089fb04a60d04a598478818b14d4274899d01e20a3c09d849b00d201c41b08be909fa031419383d3054e03840e240c58eb60312074c0e501460b7c0c18b4481cb1a9c051818317cd028e35380e50146064c65740a381ca028c0c98c9e8147064c07280a319b6062c9138b76814703942a98149014627ec074818b16ed03a616f840d265e01c43318eef0c1e32f2073c5fb0bea12aa072c55301d203dc0c580e502920c6c30f834105a20b7c25481a70706039c5ba862913f632243ae866b0cc62dbc30780868293094c48289fa81cb1a9c0b989df16d611e416f84e9022e46b4072834081b30c6c06c40f783161a9c07480f7095232b207bc6a7192a03a407b80a313f503de353801119522db429b8553089649d427488410c4e212c0f281eb0dc60edc3148bd481d31a9c074811d196503a62a9831b023a328c0c5811d16f630cc93a808881cf14d425482f316ea173416f924513f5039612984a513f5036630f834081ab06840d28178818b4e743ab85f507de1e6a058d08321160ff44e740ab962e2c44a008ad88137328c08e8be4810f0b7c1698b7280ff057c1be4053aa52468a01dc3c7287e50cc670860680731a9c01c402f8d4e1f12000c001216200bc2ad807f010e006401d86a7018a412c1178fc9045240840298223206a024c1169097031e027404d82df20e64f1441c883d216a20b43fd875b015642ac18b85cb0371021e01d802f0d4e063c04e809b05be41cc03f80012162021c59e82532096088c43f8af6810f00bc04d807f0ab6021c00c409b8076012e353804a810f094c000834280ff1a9c017803b007300f401c402f8d4e00ba03ec09d001e01de0c08abc80ab1dbc946402f800242c402a8173005e412c117822904463f24810903500a6024c05587f922924f12017c055030242d403b802f000242c403e90ab1ab601fc7a781cf03b6079481081691ffd01fe859803b043e021ca1990a5074242742d682a31f3d01f601d81dd03d2074403e4077800242c401d86b10d52412c85581e903a2077403b807d9e9e40840588ffe80ab42d400090b10076065c02a86b10d52412c03b90aa80ab00ec0cb90b5000242c402587c900ca094c825822d0446425c1ed913e805f0fc47cf80030fd61fdc3ca802f000242c401d8055032e01dc8258223118a40d203bc1e903ce03947a740559f3e00ec0b9818100aa412c10d81e903a23d3c058902080ab00048588223045e08a481a8fc9204202443ea402f800242c485a90ab0d5217440178d5b0aa201543ad85fb0e8a1f241f7874e80ab356c35487cd231616dc1f0402fa16a0004858803b0aa200bc6fd804d02ea086a026c7e1015e1ccc3e6402f8d621abc10d8195035a030c3f04017831e0bc2000c02f1f92013400b8f9f041640d400090a504b60152000c1f3107a1fcc046841f0132000496f40558076013402a802f1f92005c105903503e620e48a78f9f00820684331807d00b201dc043821f07420f04855909d0b4e00dc2d1833306d901de0c78077035501f603f835b031e39f4102817080ab013400b80d5005e3f247a78f9f00a307cc41e87f30d5901368258017034200ec10b80511e9e013483981e7039a42ac81080b12992175c11881270d7e07c2026c01700a23d3c020802f1f923e7c01d828f05063f7c83680e7033e00cc005808d231e1fbc40087d701ee013409a807e80a300bc7e4904b1f3e085c00b804f03ca073c0159073204208c41478fdf005e3f247cf808d002e1a9c0fc8283212e00ec005906d033e039c3e987f9015605cc89f402f805e3d3c127802f1e9e089c81081d320e6005c7a782272042014404d8f9f044208ac81a90970c2202440fb8839105a06e4154807c805f005c06c80e9044e3e7c00b80d901d200ec105903501224294020903f00aa020c27f83a11d8e3b24a398839229e053c2d390ab078e427401b83f906d616b4859814927be00bc0c840e99f3e00ec02080550106412c10b82332042074485583c7213a104c19f40d99f3e00ec00b804100aa020c1e590ab01b2412c10b81d105e9036600b820b206a024411380170076082c81a80550082020c1e0909d079642ac1d085a728e60a444ac8839216603647ef40e5829e41ca04dc5cf0135005e00b81850435026e1139020802f3ffc10d8219002e026c0748f4e8137086c04d82191ffe0f2c10e902102ca071c839409b8432086c7ff90ab0396039200bc1a51f923e7c33190a5083e03a47a7809b21562bc4181909d0086))))) (q (q (q (ReplayFast.packedGroup 6 0x30920a0c1410aa624140c8414182821cd437e81c48283069c0bc81410e6a0714196825b03f219120bcc73502f22c5a0d3c735034d07163538179032205a40d38197030a30942a98819030a309427386e3038a23fc8cb90f910e630720e2d4c10389069e0c8811d02d105e60b4819102f215b408e8185184a069c60c853703162d2ca0f90fd038b48ec5f441798322060c0b4871d023a05e4612855303162d2c17181a7183220c42a282e6834f1dec3d694b28323069c0c881b983162c520c8cc23174e0c6c0b4881d0ffe246c3d486630c5a32fc58a81911ab24b3c4588f37014a13920d3c183162905a63538d2902d2307c8c881a71ace33ec1c88d550322065a0b4c6a702e6069c6b38d2902d232f40dc8d691d4e05020b4c6a71a520c640b48d6903731bf467d41698d4e46440d38d6702d234a20d3c6a71a5233ec0d38c1f03721bf46b441b98d4e34a467d81a7183e0cb40c08ba3037232f40d582690eb106e63538cfb1a52069c5808c1e8357397416a811b0bd9069e0b091911746069c6b38391033626546aa41a7a3222e8c52d84a91aca069c2cd8cbc834f04d49ed82e505aa47cca998d68833f42a47d183f92141064600881910f821b920cdc31b0db50646008818b17460b7c18d801102c2062c5d1855102e200a60788029248905e60bc8aaf0316064c5a58c1f02eb240c4dc88b0828305040ba8c1f030b220418c817997f21b9c5f44175828206040ba8169063233ec3738cbc82d31a9c5d182e3256e05a46b24175828206040b2814982921a9c0b4c54d0222060c11241658dda057e44084e70a720c9419a862082932e8438e89030e7e43f467c8315197607e48af41458256056c1d1859282830504090814505c6061c60e803d09c219ac6104141828205160c781871695050635382e309de13c439a8783024200f43e288ed030e064c23e8c210cd63aac088901e82432c3409081931ab904860908c1b03062c32090ccf702422e7c31686e7197104860b081211ac6004446482f313fe499c91d8cb882431a9c69287171ac214e40b088c913fe499c65c8273057903a616a856681cf048427482d5099903960b0941c817f0d7c3b140a3873a176a04dc1fb0425021e0fc847e810b02fc0fd912080ab058418940058d4e028c0c5805505a20be425480870136045c0428cb519ae138c00289fb04a6064c3538cb519ba0c6c26640058d4e028c0c5805505f2021c04d8085196a12a466b811705a200f466e92770b3a01a466084fd0bfa11d40a293b721f6329466782a70022331c996843d00090216353818b00aa021c04d8193010a14e46d588b122760b443f2807100d205cc07280e701ed03960c58055010e026c0c9808505a22794078878b0f1e07e4141847e810b021464f409b810a2daa043c05503062f94042c78f03f20a3c141847f0f1501560c580a30306064c04d808517ea2fbc5f68b45010e2fcc02a8be4810f1a9c5f38903116a46f445784e905be14e437692791cd247ac74f873d17d20d840a193d913f5015635380850306028c5fa809b17da062c5a2819317de2f9c48188b3224613a416f8539133a0154a9a80f1109604ec24d86e300d201c41b08be90f721aac6338df30bf60f9c25540558d4e2fac5f38bf517de240c459889b11623cfc27482df0a722fb43b7825f07c61e3c314932d0f0e015437180872092410c3e486bb2269021e3538be7133a094c19b89fb2236179c40a859d17d10216353809b0326062c051808512ee2db45bb8b7d16ea137408e853924a22dec45888b311162dac00880e5010e094412989fb07c607e431485e7063e322479b86e30cc6029431980e8810f1a9c0c5808516da064c5bb80a316fa026c5ba84dd24a222cc5b5811d16f600440728b71116e238445e8871111622c429c834119123cdc8f18663014a1c6c12f83e303f21d341248629054e0c7c37180e913f6195c75c83eb010d03a65b8881511ba231c2c68b7281cb1a9c18d8b6c810b060c051808501ca03a407bc6a7192903a635382df194a14e448187e5116201a4038913b01cf325c23c82df09d2045c07b40e5810a047404d80a300220bcc07280e7140e281466b82df09d2158442087e5116203c407a80f300d644ec3c580e91eba49bc18881592629039e16f801105e613a408b890310821f9445880f100d201c489d878b01ce32fc07480f7899a263c1288253014a0f22073c0690f16004407389fb04a61334074c3150ec1039ea508a3f02c20f8c3c781f9035e4cb4184814504f20a2c65d84590d763f72072c6a70136021400882f3014632d465680e50c520f8a072c6a709d2158445a91bd110622cc891888b002232a44f189e7022e0394653820100e21c546c08363088e1ba437883b301e60ebc1ff85e5071a0f7a072c6a709d2158445b88e11166226c891888b11620044654811d1966278c4f380e501e21e2c28d80e7195610f42c684970f121e1c053c30d2652217405380a90565039e27e845d1db24d1c06786632812178c2fe8dc113f5039635384e913ca189c24d806903ca07ac1b081450dc227ec69e869e810b1a9c0c98caf0146337416f8c9f0136334427189f313ea27dc08b818303163d148f28cdb04be0f8c3c781af01ca094c4fd87a10bce18fc662951701ce32f40a0807106c603c47a185770f164a5c0428e371995) (ReplayFast.packedGroup 6 0x488455e8735026a053457c83b706561d62112c111044901de0a6833f013a063c03b82db03020f8c1748ae680ef02740c78b3b029a0bbc03b8ae6829b053404e818f084105360a6832d167e10740ad82db067e0b8c0c38b3b066e0c64573880d014a0f2c30c4337883a0cb420a8af8865b10740a682db067e00e412d82b508420b8c8249075066e42041968af888432cec20e817300fa0cfa20ecabd029a0b6c20e80391131107655e814d05b60cfc4428b3e829b2be40a6841d01d22b9a20ecb3f067e0c64169924710ce4bcc55e8415865a061c1599080829b0534573840f81d22be20a6c03916760cfc03b8399029901de04e8415081e02d426e926700ed105604e870f1de1103e2848507220e01da206c11709d20b7c2664393872600121f7c55305220a3c33b43e3957a201c59d43dfa43600121ecc3d907b7061c55543d9831e027438082da868713e400242db85b6135457b82db031e02741a1843315ca0b543c082690eaa2d041728eff01690f4e21c844902f10f360c0809c80f7041403d817085b72ce41a183cd013a003c5a082db16720d0c1e6800f168202740c08abb0a6a13749338bc115ed0f3609a83cc8797111421383ca879b2bdc0428196879722c4956422f847608bc1094305858a392c192424b81f6032c10d824b0bfa02bc02994810609092e10b821b019603ec125823b103602bc0298305808a041407f865b032d092e11d83048163092c058404d8d4e01320a9c6a702a5075635381d484fb1a9c13e41a98d4e06a21e4c6a7227d0f0635386b8877f1a9c42343bd8d4e11aa1dbc6a71091033635380cc87671a9c41742258d4e08921d7c6a70d890e7e3538478873b1a9c240428d8d4e0a321c6c6a722fd0dbe353904686db1a9c759436b8d4e524a1acc6a71489065e353819686af1a9c60543498d4e32a21a3c6a71a650d0e3538b06867f1a9c58443358d4e34e2199c6a719d10cc63538c0c865f1a9c65543278d4e34ea192c6a719d50c863538cac863b1a9c69f43138d4e1f32188c6a71a9d0c3e3538d4a861b1a9c6a8430b8d4e34da181c6a717210bfe3538b9485f31a9c5b642f58d4e33c2176c6a7141d0b9e3538a0a85af1a9c67342cb8d4e2dfa162c6a719d90af63538a0c856b1a9c3e342b38d4e1f22154c6a70f9509d63538c1484e71a9c608426f8d4e303a136c6a717ed09963538c1684c31a9c5a4424f8d4e0be2116c6a7066108ae3538cb284531a9c6a642278d4e3522110c6a71a81087e3538cf2843b1a9c67742058d4e32ba064c0c910a10806a9d90e083d7123400687e081db1a9c07641d386be4072072c3d3000901ee082879701720d6c03d80e51021069e297851f104e14bc28f8417082a1f84363882082f34d1c002408b84d2022a0b4d05d01b63d8a0a4c217042604f62df8656824318a42f183b68157094c2ea40058292069c39781d3040207ac0c18179034e00f40a4813d17f207ac0028179034e052425482c501560b7c3b7803d02d243e445a91bd11623cfc29a813d04a20c6c644911f1e6e4b6432387e51426285467a8157014a1c8407a8069030a038c3378463024108060bc81a7007a052409e8d0083d705e40d3803d029204f457541d382f2069c01e8149027a12a467c41c78e5a0bac0dcc12f212a07aa0d3c1a7032605e40a481c718ee2c5c25481b90156251c05a82e50b362b620d3c1c703a602140d341d3829205a40e380ab0306074c610862d03e703a44fd41d382f2094c00241c7800a05e41298cfc815705e40e9818f0156071a0e9c00503a605e412982f083a705240bc803d027a2e040bc803d029204f40b4818b0a021d1c1ec81d28373064c0c38aae8283064c0c7809c800b0524002814101d30ca4a79859a800b1a9c0a081b902f207cc100816909d203a41028005032d08160428140840307cc0bc81410292061c63b8201184a1b7c5f44201832607cc0bc922b15b107ce0a081b916de07cc0c9809c83e705e40a484a9028206e45d0816927b60b4c2b341b982f2063c0554141828206e20f5c32f068e1afc25f41b9838e06e20e9c00f1a01071e0c58aea83732fe40bc8b8103d605a416f80d8829305e40dc81870306052458a4017807a005a0dcc1c70372064c0c78a96837305e40a481b9174d071e0e381d303d7064c57541d382f204d416b8168838f05e404281c70326062c0b48149174e308c31686e7197d072637389fa838f02140d3818f152e02140d3855b02f22abc58a839103362c2c0e2c0f12a69069e35381790156065a0c8c25301b1061631886f1063d05e6353817903062bea0bcc6a71812061425486a702f205a469385350c0a28dc9338ce50b36329a0c2c6a702f205a408e8d2c82f31a9c0c98afa815705a41f9818509ba43e4458913b1e7e06040bc86e717d20c6c0c580aa830b485c72641498292062c0b48185023a2aba0c2c18102931a9c0a4819702920214575414982d204740a48183169505260b492210322069c0b281490309069e0b49221030630920c8c1692442060c5fc923b242e2fa426b8c1c8283060c575413d8dce05a40a081910952021409e800515b104f63938319034e04f4a0041a7984a18b45d4413d8e7e13745d04085865a53cc19681610f861d643b0852d04f20e8c042813c8323062c0c084a9016a43e4458913b1e7e2b640bcce5d23e2)) (q (ReplayFast.packedGroup 6 0x7ac0d081230ba201862cb835f00c21d94147835c80270da410883f10076038c055801280bf004c02f80ab9e1a3cc400180910fd61fc43ca885f28e6204c7b582431ea9017e02481a1039e02ac02f835d051e07940f4908e815707a4814409d8076038c02481a10aa223ac08880b706b900ee0d081930aa2010404e852f02c20d6c03a805901560eec32780dd02da50bca03803b009a02d4757905c816b3abc86c81d1204d02ae04e80dd0359027604e855101ba05c402081a101fe02ac03a80271cb20fa41b489f8815715440b88111013a03743f0820f082502762a88171019e037406d8041031601a40c98183042e0df42df80ab115a0444144828f069e0e1499c864f0a5a09ac18480b5013a0acc83a81cd204502d61478295016a02e61608248816b3abc1598763211a05a419d83be81570684062409d84220ddc159904c810f15340d684a302e102161ea80048107154c1c3407d84860c0203dc193001501de02987e1043501ae10d85bb00d501b61de9080809702dc00540398d760aca017c597005d00a623a8004801f427c1fc8fa08017012c005800f0072156c014806c807300e416d800b001e31dc005800f0dfa2adc005800f24761d54570826905a61e02036c6fd032d00e6005800f0ef60584036818f013a012c27780390f6e0ddc8d1854b0ad2104c07884a30dc60d8405a849f1142448c3ee88f91b3500e6036818f013a002c007804b05c613bc2ad80390032061c3bd871d00ee020491d8755062a044c3f68269055e214c42a88f7122e53da03bc00b001e1dec48891410a422aa2036c06d001e1bf4005406d832e00a600583f3001f01b401480b50302003c112402980520b6c025800b00da060404e800f0aa624e457984d7028a2b52036c02905b6003c555811d15e500a6007802900da12a405a8ad515564e24579406d801e2bcc014804b001606040b3809d095202d475e90f9117a21c41a0872f0732094c4fd402980521cb4007804b0016154c07682eb0e060e0c3a281b900ee049c280817f020a0d34131888d053e1ddc03d87110f3e020c1dd806c80ef003c0cb40298e16002a008c3770435003e1ed818f013a156c025800b001e004416d8391033651c457680f10dc61dda008d23f0015003e025855b007200640c7809d07b62b54129922a8017003c03e804b010a01dc0438aa90172002c16d87170299002e05c807d010e24cc0428aa9001e04d4089804b00ee002c07e8ae1120622c4459913b224602ac8e3817d02ae1cfc99887250e4212a401480b50dc63a0418f872901ea00442d4866f09ea2b6a055c07d010e02140558aa881fb01f404380851552003c09a8113009601dc2ad8039003202ac3b784a9005202d4371853d01fa44ec9988bcd02fa198c56e80a522261cdc002813115b503f603b853d0172021c007807d112e241c24e878701e218bca9a8ada817301f456a8087801e012c04280770ede0c643938e470e7e021c55b803904a60062043c00f009601dc72e8917115e06ac13482e505dd00a60078135010a00a47608196801f012c03b800f00fa02740c78ae10096021455b80b917660b4c3c08269010d02e604e818f15e6012c007807680db049405c848301fa39e475f833b1d4101ae10d916b042500a609a80b500fa012c055824d04e22b540b3804b00ee01f4499800b00522b6c317876f09c6045c29e825324f60d042e3932f00d601b4434815702b2199433387df113622ac3c34029809600a4a9a4271816a012c1728076849b012c03b82e5026a01f4042824c80470b5418b92e521f2039c3ff8543003e05644588857227609c4011414d8fda0b8c0a69534849b27ec01c819681570c6c025407d80fa021405580e9155502ae03e8085015603a41e440ab80fa0cb40a08039013e012c19582eb0e221d141268569066e219c055427785d61d14388901d067e0d8498b849b0bea03c41b9827705350cfe72b84131cb210442f785df085e149c9ef4337825644ec9988bcd131e198c052866101d22bba195c07d065a021419583c9028212a405a84e300ee14f4371804b0072027c2a38aab066e2bb419f86291daa2bbc5e6866b112e21dc963849c867f1dbc29e8d950f0e03c448391a322763cfc0aa84b8866f0cac0428aab00fa0cb41e480770ede12a405a853d0dc6012c0a08039013e18bc3c38907121e44ec3599331113e263c57786630a7602948898004865b02140cb8135009601dc007807d010a065c8e28af2865703a403ec2db010a0cac04e818f00fa2294082953515e501f616d832b0096047403e432b810a04d40cb86e700960f6403b408f86ce0fd404c808f0bb90ba63b886e909b5021602583cd00ee02143b78e5d0356391c48b8269115e0ba4177c0b5026a0a84254811105b645541d742e985aa046c18c8e5d122e21548d591bd0e250216174808515a90ba603b8187009606e416d86e715e624e40a281650a9a02d20dcc18703020f0425480b505d62c04396815b101a02945798aef0372323c57a41c58566004a0a6c0f10222218a03bc1c515ce01dc19f814d016a0ba459d8039030e2af451e922a85d301dc0e28ae707320cfa0a6c14d09520b6a0e2c14d081e0b6a0a6c077067e053459d8187157a42b40cd8b23038a2be20a6c077026a0cfc2ad814d15ce135c05a82258a9a08920a6c33f00ee) (q (ReplayFast.packedGroup 6 0x86c35a84d10075001e0ff82c501fa2e2417582df000e02c406e802900e20ac2003c2c50306300407e8b8903fe0bac10e84a91a1e14f4095876f0e5a045c51086290d761a8c31f86b50442074c3b386e30f0e243c0038541044b03540c742218952343c16280fd17120b7c0c18c01022e288405d875100e20d8c2bb87111e8634240678660843b096c2548d0f058a03f45c482df144208746828221229a4224324863f06c602ec2fc4221a65a3814268821a843b096c32781cd03720654369943f018907fe0c182c501fa2e246008c9f05ca45c20f9c393086907c60ba81f10c5a060c1cc8bfe83e3000c0c182d50236153431681d903e22fec0438439001608fc87f80f1239230120f8c4e90236506c22588b5047e03c48e48c050e3e44bc0928d44804730140118d1283db07040f2c0bd018907660c18c068007060c00141d5a04a1b8c13b417d872610c2005c17d001505ee0bd800a80f301e400540298052002a03ac07500150736237800a839311b400541c188ae002a0dfc463001506ee230800a81af035c00540e181c2002a06dc0db0015037606e800a817b02f400540b38166002a067c0cf00150346068800a8307060c00541b98c9e092a006c5270019039e18b80e6834f193c0d3408786ee021a009c4dd002500b629b858c805700ac01640df8b4a037a0dbc25b042506b61d0837e83570e841c2419787420e020c9c3a10c0d00161eb8004831f0f3c002418d87a200120c5c451000906061b8800482ff0dd4002417d88d200120bdc45d000901e603c800482d317f400241678be600120a6c5f5000904c62fd8004825b0f1c0024127878a001203ac07500090496279800481d30e5c00240d5872a001205dc4fd0009027e06a833880cb02ec0f84019862e150c96391c68007027c3728019024a13a492888b11e7e03a40018e5d0392300a001c0e900ca006437280030e2e35fc90b8d1c81d31b9400180e880cb1b9400180e900321b9409284e90006019438b831b1a3a50040e440658032000c03286e4824b03f417840e98cbe0474114406582ca30f200cc0030032063437240038dca01940018c03003230fc2548c3521f222c479f8e5d03e5000e37280fd05e2000c31689fa800712a40748d110dca03f417882eb00ca43e400c82b3095203a41c688b12276347c00187ff12364b643908725191249bc0ac8157131e243c40e872d022e0494371876509fa16740024125801614d45138a2510961ca43c380f50c5216a430682fd043608640bd804f01b63e9411882571f35000e29a87ff121e1bac40e84e9022e002c001932d05be0afc92090891f3609146cb40b99d6a3a2c19d8ece80cb1b9400c83110952088432f8f4d13f603a410e4019824a02e4032801905e218b44fd923b043902e60968065024e049409886e50f6205344fd80b90db90536373812c8263019417881250c5a1c8a096c12500ca0bc42a9838d003220740668d110a6a447c0aa812d02e1049e00c8125024e019417891b1071a511c096c0f105be0222093c019019a049408e85530dc61c2c68e86131afd049632f806505e2033461a8019073227ec91d8c028247097c005411f83f20c22089c27908fd0416263948a81ff0014239800a81fb062c00540e384660316071800a81430284062800b01b6086a069c2b9056d031626892dd26bd02e64fd82f105aa0b7411440b79e5e0e941d58f2c81434cb40508952816b13141048766815f07f4109409d83aa0c3203bc21305060c22026c35f0b2e0a4a01dc1c10b6a372c0ec8f1c801b131c0068e1a802714d495d40038026064c001846f007611a402681b700a60a5431d82b2807703b401d405f835e008201dc03b02da000c02f8013032611bc23480768077064c01d800308d211bc00980d7013a102c3c882b2813b16fc0d08551097a14ac0b88045051e0a541bb8643041e0c4c06982fb074d01de15982a906ee472403b40678a460acc384854a8027004c02fc0e10005004e01d8193000611bc2348005034215440c180ed031606bc0d880d70026017c033934b082e014c0db80ab0a4e0f9c14a8289051e02bc2818607013a10bc97b82590e6207fa057c59726861d943b182590bae1312033c03b000611bc06b8469036206bc0d085510c86083c03f80670b2e02ac05794a1016a04b426281bf0bbe02fc1af8146816b16442eb80b8815f0a5414787650ec613142eb8590815721441ae40678006035c107807f0c86060c01d846f031611a400981af000a115c0d08607013a04ac0338026813b0ef4127806d823e3d2a033c2a5004210bc030c6810bb2019a02fc1af0342154408880c3272236bc00d835d00a6057438284c51d12177a009c551081202bc3f086070222030c00d815d034206bc088835d242e085c009915b05221c140f88e890559004e26281bb04620e7c127806c8007000c20982bb008a00ec0d082110c12038a001c551000606b40b880490076068407f825f03d9000e0c9864f06ee0acc203864f06d2084404e803b01c6190c2a883f100263e3479e9031000602443f5879500be41a4120901903ae418c1e180aa80bf51cc8184013880e193c1b48211013a00ec07186430aa20fc402f83c3002602ac03085d7016a073c7bc40b58056073c808829d2059018607680490b8a07ac0d080610c0102ae07680490b8a) (ReplayFast.packedGroup 6 0x3bc171871d030601ec00385390e2e059404786c917fe1b8c0928c4c81df005c0c1807b180a001c29c8dab11624cc45e68f370cc6343405280a90181031e00b82e301e247ec0888bfe803f05740bf8027085e007a054c0710dea11342f588b5110646f41d88540813f010c0cb401781fa005a047c15f1809021e996874910f5005e0478b83002e001c0438b8f0e66031c9c94087810e2e3400b80070596023c5c18717013e2d1c0ad91a2810f005c00384a9170e0b2c07790f91166448c4588f3f168e137404380030e5e2e3c29c808f1706154400c8b6b12fe25ec18d8cdf19123cdc957815502ae198c05287210e4a4d845c2866d083e02a40e68171204a03c408686f1002619bc22f8361006e3ddc72c802081df005c0438003059600640e38b6a811f005c00380870006023c5c7872f171a139ca1280c7810e000c00b872f171a04cc2a982cb00322dac4be88b1116a3cfc45780c70dc618ec3b692e3063605145a340c78596005c04380030e5e2e3400384e705c2482204fc017000e03c40888103170d023e0948017000e14dc4bf897b05961c5c5c6831b19be14440ab84a9170e137487c8c89030a478c45888b30e423cdc4459123011e107c3378367093600cc200408f8596005c0038717171a0c6c043800309522e1c26e91e30e4a1c84644801916d60bac095897d12fe25ec5c2867b09ea0c7c3718711037e06f200bc087002e0b2a043c07b010e2e0c1658007011e2e140c18b470646137a047c2cb00322dac0478ea7168d023e003809f171e0b2c38b8b8d09522e1c0438b8312fe25ec04740c1872605ec21a408f85d2137c459888b116218bc22585370636337c998876f030a1444332866711860ffc20187ef011d027e16580871706001c22580c10726031c5c393651162027c5a3817b1e6e106499840c18182031e04f8b470222021c5c191c9215a2e32060c2cb013e2d1c0038087170638c4459888b1162112c29b8b8728f24cec39480f10dc652c40aa92610c520ffc2878b92813f0b2c00c8ea716d5021e165855102360f94060807b000e00642268b6b018e2e3c1bb808702c62d1c1b0815b025e04840b88b87094212341bd809e818f0b2c03d801916d60304003844d02360f942a8897d02563a9c5a3831b0ed60b343318155027e0e8c07740c182361a0c03d818b07ca1544165800700322dac09b80bb0e5a10440c58393252a198c1f284310aae25f4165818102fe2e1c6448b47018249340634137800e062c1c992950cc60b2c5c682a90b322e3c0b289bd170e0604a02411b8aa22e1408d8153028204dc5c38125094d054e5c2866b0596110c03d80070ed604a208dcb8502362e1c0a081378cd60b2c0038c890253060c5a341218aa201ec0438007168e392c0ad92a282370d845c281810c2a0e2c22184eb0851021e03d800702360ddc03d80070aa60b2c043928f170e23f45c2411b859610e40e0800b170a19ac3b540e985d604dc0fd80b300fd039e34181c4814f00ec090821a805303f4165818304da045c254832509c6121417382ed014e096c397821f0a7a01ec0038dab116222cc45a888f1116448c44191bd01ce03140e681bf00520b5c199838b05ee47dc29d871526760d8c21d83b90b921b5c37880f3297e00b2073c2bd014e12a4192872f043e14f407e82cb030609b403d80071b5622c4447913b022e02941d980bd01d205dc19985510a2204a40a98425017605a41c48004814f12a4192800301ce0ccc03d8007014e03f4165818304da14d46d588b1111e44ec2228123018a029499340e9814a02cc025817710a24da2053c4a9064a039c03d80fd0596001c29a8dab116a220c1998003014e390c05d40a789520c94073833300f603f416580070a6a36ac45a88830006029c16b8e430015029e254832500f603f4165818304da001c29a8dab1166226c44588b10666000c22282e705da1cd41d680e901e2528408d821f0c5e0ba401682c309b6029c3c4411b89520c9429a8dab116e23841998003088a1c2c31d836d0c5218b434c84b301ed03a61f8800709520c9429a8dab1162223c1998003088a0b9c1768735060a212c1b2869d06da0e743b9877515861bcc1c7857e81cf000c05e84a9064a03f41658123018a07b40dd817b05ae001c49886f5116a220c8de85f6811300a407240258052000a011c683089a17ac10a9054803f03a426c401981fa0064003811b062e008c25481d3171e28cc5188d1505aa007c0738089004a43e20e9c11b004612a4003872f03e24e245c3411b800e060c00c82a1168e301c0f8825b0e5e04cc3a08c05073e0fbc87e82870c81008e00388070c5a2e3200cc183000e03f4110811b0e2e2e3451680190a9a008a08dc221000e060c07e8783168e08740e98c0505aa046a110c0fd0952001c0c181751c5908763c18c05164a074a0ffc4dd0531046ea0986e3116a46f45a3811b0222456c15f812483a730142b88c068373096c00140078306300416280fd1712001c9138d18800f0b1407e8b8905be060c6008117000e346c2a9872f0006094c1b585c70682055422d40078f06346c0ff82c501fa2e2417582df000e000c159825302464122003c1ff05d612a4076872d04b6001c32781cd0372065410d8825091203140f581ef052a50fc0fa883e800f07fc175821d04b612a46828007265a)))) (q (q (ReplayFast.packedGroup 6 0x42fc16390ba8187015c03d806706ee0aca047c01500ae01ec03383770ca6016c15d855108220f94043823904260a3c01482b30331021e078800300f603f41898087011e17ac86c40af8102001a02dc05b2a6a001a00dce5900b6006a033c04908250056033801501ea02bc02d8e58815f019c001810f0206083c05794d7018502be0658851002b005415d409ba9ae2142033c07b008609ac0ca82b280bb02ec08d405b8086012401e85bd01961544117809b018a011c088805c80af073412d81950c9e012601e821a8087048c00a402f8da203ea00ac0e3002a091c003401780f60ad200ac0e3002a00f410981fb015e048401e8213034a043408b8043287e0b3c0d5887b002e081c09380110c9e01242aa856b005e07d405540498566040200ac1210086153401e809b021a045c05780cb0092009c02b801500e9015e065803d0436043408b80110c9e015c476802f00b5015e01e821b0c9e015c021810d00ce040425482a880cf000c0c0848d021a045c10a81930ba6019c07c4121821a00f410982370189038e01e810d0242010c07182128243068c0868117007a0b3c109823302420d7402c80c4824300f41098233021a026c0d1862b0189045e2de85b7002d045630b83ea821b00f4070810380d2084a080cccd01f7122c00140f99dce3a343478efa80930074080835c807b00f499681110b8a012416780f78f16001a061c04b018900f601e800680fb0a440a3403d807a54d40b08289023d01760d58075015500f603d80c300160784108803d0b8a06841a9851d01da01240f5807d0ba604b4062805d016602aa03ec77b007a0acc061800b03c2084410780030a621474024848b01ee0314142807c81ef068403a80cf06fa02aa061c5310092171406181aa807b073401e40ef8c1607da06cc307000d025e0d1835b0b7e070c01080971c2a14b430d817104b20a5497b405580aa001a053c2890425023e2268443030630c41938d7503362ed2044c23b0189021e2e88f2280f3032c3a68829023d01c62c08585097d01a60fc80068077124c293852b0e56009a016cf670d223d92014c5d10429007e0fa884280331b9c003401786a21b340014007802e00b40c180ef00f6001c274802900d2007c29a90f9116a220c01d801900e202a42ce80fb0fca04ec00184b701e20bac27b8f4b17f6069c8d1403b80d2023a00cc07b000e007c87c88b3224614d4034801709d200b400c812305d6021c03c800302d2022407c803a80f3006401682eb00f102961c9817b031901e603d800700f2060c5fd844b04a6007c87c8017024622dc4708069005213a40168f81014e411407c817b20862ff41fe8eb880f301ec00f8007005201a487c80791161006603d8007003e43e445880690052060c00c807917c9021e05d800b0219007e0348029002e01ec00384e901de060c1928bff003e0bcc2b087e5116201c403cc0d91e6e094412980a5004a031200fc02d01de006464e872d03062ffc50e802900f6001c00b855100f201c405d800b010e34544f280f1143605c400d82bb0a4a007a043c18301de2ffc192802900f6001c016872f0322000a03cc017030603bc5ff8117064a00a403d800709d2021a034c029002e01ec00384e901de060c03480f700f22ffc08b80878fca050c28485071726202203cc02d005203bc0c1807b000e01a407d872d01b6032c06780dd002e13a429a90f924ee04ec3f288b3116a045425b80f12246220ca508a1b01da04ac17585ef02062fec27b80bb00f201d41a684d9010e0d7401380d501620b6470a410381da286c08140f7805201ec00380ef0306005c1368df7064900a600b807b000e13a40778183003200b416882df057a03dc136832501da00a4396853521f201a406e8627116603c48918a1b0242040e12a810303e904860168019002e0b7c07b802900d2060c136807b000e03bc19285350c4e03c4a5085ef21f222d48de888301b6033c06e872d02560af416882d7024a02ec03c8075069a021c090412580d2027c498844706c6350c0f3904e82430d740138e150406096408dc14d044904362a884a901da0752081d02505761b8c0f7829e81f7006400b8c9d1bee2f92077c4a90059031e28d94a48033060c00c80c704d9006603d8018818f005c03d862d000d023e014802c807b193c0f0402d80f603bc016807b000d00160c780a1000900b60168017030600f491081d9134a156c00c8be50e3a0b8c3818123011e06c406385370a6a2fec3998bfe818f49e49298003097e19d439880d502ce4a62047c0110e822feca118002807b348401e85370a6a341c3998d12807b301400b8ffb0dd62074274911f02aa52c407882df248100b60c1801701f600f4003890311621e0c15a808f000600b460293310cc6031c12d81cd01eb193c36740c7807a03ec00380171206023c0018783056a00b46838ffb0e7e1c846028cdf02aa22c489d8c5f1e6e4cc4a378d13030a0b7c12d80a5145628b429c801713ca1f9407a80690cde03140df8d0c805b005c0038903116a22bc459888b11623cfc27482e30e2e059438e92eb0e8648240638bff0cc6178c371825b0a9a1b4425686cb039a06fc1b0862917f600b45fe403d81f6023c01e800281f7023c00182f501de156c0c380fb04da0e4416b40ef83060efa047c08f030601ec1df408f802e) (q (ReplayFast.packedGroup 6 0x83401a8235192100d60a581e91e3d00b6107820d000600d47f8810d1fde012478b83a902f6025406b810d1fde3c5c1d480ff1ff200b47fb8f751c0e38247dc86ad0fde453c2d08fd7007205bca1340399ff21e4401c4049841a00d4107800301ba3fc201ac035041a000c7c281e301ba3c1201ac03500920234107820d0bc6078c46b82331e1d01261068003006a02340e580dd1f8208cc80a40358b4a354a016c79300d5000e0328003005a083430e820f006a02847c18fef0b4a4aac0678fbe806b00b4107820d00ca017421c80351fea078c79d4035841a0222016c06500060184016804920a100b6105822300ba018421c85e31f5e05fc2d292ab1faa03440f1802c8007178c1b08439074a039406d800300c201942d183a505463e22001c3a50b46019402e820d05463e2c032820f041a168c1d2803506c210e42f180d5000500d67c68ff9006a077a001c20d074a0d8421c85e30476052407a80fb000505260328f8d058e3f1a07ac393029a009a06ac0d5000a053405d802081ab03541c98002814302842de811c815f16f407a815302f101e618a8087015d000e03c8002805300a40014107820e000a087c10f0005044e0a480028017000c00581128047008c00140a98152000a0c3c00b032d027e005809e830b002c0d6402d805a000a002c00b0009028600580a080d7000c005806a83030f4c00141458016051400140e781ce000a006c00b001a000a09ec003001604f20bfc1b5000505de14080028287050c0014031801600c20a0c003001605020a8c151000505c626f8002819b0334001416980160bca0b3c00b10050596359800282c7492c0014125824a000a0b0c69d00050486001800b0241046e005811b00050256005809482bf491c00141118006002c088415d979a000a0adc00b2a2d03ee001800b01f503d607a800281d3002c074800282af002ca194155a542000a0a9c003001651920a7c6650005052e3468002828f17a4001413f84a6000a09bc66b000504ce3498002825b1a2400141278c5e000a08ec00b0fb2000a07bc00b175903b60058d6c81bf002c6b940bf80162faa059c00b175502ae00583568147002c614409780162dc2040c00b069101fe0058cc480fb002c1a340758d2a000a038c68f000501b621f800280cf112400140658d2e000a030c69100050176345800280b7112c001405980160c2a02bc00b0605012e0058bb0807f002c5a64027807e000a010c0210005009634f80028037002c6174017803609ca003c0df2555000e00580530372000c00c80690196040402c821704264cb40d7802700b60314012807500ae001c07b828f052a01b43b18096800f01a410981af019614740388e15002e001a013c0b3009602ac038802680b701fc062405983fa020410b401b8016006c1a3404381fa0bfa01dc07b061d007e5ab811d179d006e1c88226802f009c74482090145000e00b81b90196051c0dc80cb01ba005c067801b000601a409f82170266020400f805b024e018405f828f294201f200dc1b90036037400b80cf00ce01a400fc0430372032c099813f0492535c02094c7054e00eca2780ed00ba052c00f4017819e0374032812d0032025c09b8059002e42347cd814f2111016601e8058829f06e441a908f00c2532470192f5049104de0a7824e812f03f41de40658372006a02cc1b90205004601e80110b02170c4898154802300f400883a712261d9c2c584d302a50046385803d00b2039404284d301aa313c3b3833d03fa004410b4059807a016406e805c80b3010402c81570dfe0a2c01e81a1298e0d7c09b872d00ca07f43b4803f01fe053490f823d012d055e1d38913069505561538153a98e02120a6c343031d01e6341877e80531a0c014400780f2001a0a4c6830429044e341949e80e3044c003400380e2000a08fc11f000d01360268006828f166c003407780ee001a035c68300d505163418148801b1a0c006413d8d0604f20a1c6830c9505063418296827f06dc001413b84fe001a09bc4bf0005033634180cc8267179c001412f8a42001a096c133000504ae31a80068253398400341278cea000a092c6830d010486341917682371a0c8534117a216001a088c6832415040690b800681f71a0c86240f9a966001a07ac6831c2503a6341900c81c71d5400340d9a476001a061c74d000d02d61a98006811f195400340878ef6001a040c63f000501fe35d800280eb1a9400140678d46000a030c6a10005016e33c800280af1adc001405382c2001a022c27b000d00fe34182b280431a0c154401d8652001a00ac1310b2d00462b4803880170054070800b007e0042005c01501c2040c00a800b01c2006e03482168017005408680fd0306154407080cb01ae037400d81c90382073400584050b7e190c107807f0566133c3de80ab003a008421780610491007600e80ed045a06a41468189052a0a3c05a83bd00d900fe00a810d07c20ddc14a80528037006c2dc8123002a073400582150052035c2eb80690491006e0918102802b048c02d82bb002a006c022803f045e031200dc55100b610441f282bb0036005402b80670c2e020491980cb01ca01d442840818aa2016c20883e50576395c00a805700ce194c1bb86170196060c0438597011e020406c823b2466030c07180e9073d038e7e690c11f4a) (ReplayFast.packedGroup 6 0x5bc03d80010042003a017c01300f6006c014806702de032c0188f8307f600bc8284031802601ec00d802900ce05bc06583f707f23e24017c021030207cc1f680c88053000c009819f051e00a419d810880534434009401b8026000c00d905d033e0cec147908c8037006c107807b02de05b406585570052009c3c8802f0a660fb405e809b018900be26389d6805305bc03d801b019600862df81530f26008407582890cfe0b2200dc0290006004c00d833b051e02c200dc01b000100a60028f84801301ec004878301cd00260098783004e018403481230426051401e860b001242247cd9033006e41c2004c01300061e0c0308009004e01a40918217291a084c0a085bf01f6015414587630172017401e833b20d6044c024401b80263e741fe909a802f05c400940058026464c82b400380f603f40c18003000a006402982ff04c2048c0d9807705f10016009805b0085000e00980530006019c02d807b00da0c9c1c98183002e02ec1ac8439017a07cc0be867d0a36006c02280048037004c03d800300ce016c0c1801704e601b41938053087202f40be81f30cfe00a400d891b0ebe49bc28985090cc62254483867d06b2009c18781270f0e1b8c026813100be1d8a014c5270726155c05d831506de023c094872d0276034c013897907bd006e009800300b601ec03683270872019c05e81f30cc61eac1da872700b200ea001c003003303e40918069014e038a001c003020200a2001c01b00f6009c01781830066000c132801900ad006e009800300f6060c01980bb004e00bc187812700360c9c0bd80a5015e4372014c05300f6009c01781830066000c09a8123011200d413e817b00360c9c19a8f4d065d000e03d8183000600a4023826f063a18b40188320808f01ec0c18029095200ce0098009013900a600180cd030601ec137831d0c5a03641904003802601ec24a836300060374067802f013e3f3c013909b1f4e02343c18065006652f2001c07b0006011c073400380260d8c0c1807b026a000c1d9810d0016106c02380271fa23d640148fa8808f012c032400380260d8c24a807b008e3d5c8648fa700de009c010878300ca03c409c94a1210652f43ad87530122431c31d8003016d01960098363030601ec6c08e4b112e09cc979805981b20812023c03d030a011c2db85bd0b82528410c821b0c76088c013810680af006c1984045810e17442a48117023e011412e403f817a05f2018c0530111006e009876f0a7e049c05d83dd02a205942f18889120e0ffc3c383610dc631c40424019802602ec0bd80a5015e0552009c019002601640c180ab00f601f407e80570c5a036404040138306006c009807b0145006e009801b00f603f407b401b8026006403d80df01b2038c045807e802700c400c801b00260c6c40e87ff12361ea4331813701da02f405480c08027006c01884e900320c6c910881d0dd61ffc48d92d90f521c8409b80cd016605a487c911f01f222c40ac80f11e6e004c42581191181006e0188019003600fc059806501b202fa032c1ff009703c407c403f8032033400d4031807e00c407e80d9012d00fe018807901fa00fc30f815e8063006407e804a803300c40c1806b006200640c180bf00f6028c0ba80648113048c03b40318032019403d8031020202cc172831b00fe04fc206403181fa05cc03d803101ee12a429c80b309ba0064933809680ef01a400e812b028901ae07e803e80cb00640408183015601ec07e80570c5a01f2004c783024e0ad4035800900ca3adc75a909100ee3e6c0808d7b01d21c440ad90891fba0fe402e908d01c2030a03bc78300d6019415a812721220ad40888147211d01960328009030603f416f816680cb0194004c077215a002404480190455022603b805b0365002603b831b02e222cc44588b11e7e016c29f812702c2337c79b92af26620c7c28881590e4a1b5c0a783ff08060d5401b85ad01321fbc3f588c30fee0024056407780a601dc3c180690246051452b812a80ef016c3c182b50a7e060c07e827516aa01a409184e900a600540a2876f1b7e03ec2c1813b17e501ae3c1806080cb060c00b4061804e017e029812300d2050400a80c300ee03ec05a4047808e061a02ec16d02de0482024cf8d20623f6c829809111a2454443c40398b76047200ac217043600f42b789d5002a05dc7d490cf025a434411d816b00923f442ba841b0053023401c86ac802b086c01e89d50ade085c00a8fb1026604b47d68fb30b720124014817a809317443118124802b086c01e859f13aa15bc10b80cb07fa03742ba801503d2439a00acef90b72073c81585d70286430c08981fd0176005402f9304806b00bc0628fab1ec6417401a804903b64022024cf63041e40ec04882ab0fd61e540e79473204e090486f4035805e031410b823b021d00be06e802f01b600d410d8291007a08042b989d500b100be06d80dd1f5600d40678fd3005e43640ab90c9006e53b43f787eb22861e54024820f06f24022024cfab118a40ea017c5e3000600bc1098617051e0a44a23813c806b41747d580350436043c86e803d0266432486c82450b7200a201ac035019e3f4a01ad1df1f5600f410790c90a2a40ea001c00303ba00b2001c02d0296083c0018035200e08d40e88fe6806b037401a4039809e042a01ac02d041e))) (q (ReplayFast.packedGroup 4 0x84c0a28617001a16fc01680111b8a3dbc7c18f051ef6017404983550056013c0ce80ef1ee220e48a787e90fae0d1407980728023007c06b80dd0026043400381450c2e00b4109800d0b7e00cc7e38ded1f7e3c3c7de82b500ba00dc0eb8091017602647dd87ef0022453c3a98267068900ce009801f021a035c06e8007028a023401987eb0f2a03bc0139030806702343568099006e3cd2016d02f1f863e1c79c805120c1001e30e820f005a046c01c8fc31f0e001c7f9401f8026001400a905d056a007c30e802d0236415200fc7351cf639e407d8141042600f42df904f00ba01547ec828b008e416a009c02700250056019803b0061004e00a80128013002400f40038152000a024c1630025011e00486f8808b05740014043a676004a020c13f000500fe0048cdc807701b4009403580ce004a019c05b002500c60048d76805f00245e1402980122d5a011c00916f900860048bc880370c6c001400f801230ea002c17b0003048c081803d0002031c01f807b0002031c1cd94a11436032c2ab8005010601040f240058026000c033800f06c604fc009800900ce41747c282b5000a36e42df80fb004635f2007c02721910006001801300f6006c014816f01960a3c017807500e2000419d80b1001e0fe40109086801f00847cc40018026) (q (ReplayFast.packedGroup 2 0x3c0008031000a00d40138049003600fc00e90be8007001c0018004800f001c07e8020800f03f40028007005e010c0788183005252840028035025e06cc0114007830612a4004400580f6048c0208183002618a40028015000e178c01288df11ca465c00b800f008a00c2003c013003e043406b80dd000e) (ReplayFast.packedGroup 1 0x6403d812300a60004002800b0aae02f403b8069042e051407d867d022a041412484c109a6018a000c1830006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37345 : (runProg 6 (evenMask 217) (s37345,get4 s37345 0) p37345).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h22 h29 h63 h64 h70 h78 h80 h87 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u84 := (R u20 Z989 20)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37345 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3415,(R (R Z7460 u64 64) u94 94),(R u1 Z3 1)⟩,⟨Z1077,Z4503,Z1077,Z1077⟩,⟨Z1965,(R Z5263 u29 29),Z1965,Z1965⟩,⟨(R Z2676 u84 84),Z6216,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z189,Z3653,(R Z7747 u64 64),Z189⟩,⟨Z1306,Z4700,Z1306,Z1306⟩,⟨Z2100,(R Z5486 u22 22),Z2100,Z2100⟩,⟨(R Z2834 u127 127),Z6480,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u78 Z492 78),Z3864,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1513 u94 94),(R Z4862 u8 8),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2278 107),(R Z5723 u29 29),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2978,(R Z6716 u70 70),Z2978,Z2978⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R Z4080 u29 29),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1779,(R Z5003 u29 29),Z1779,Z1779⟩,⟨(R u113 Z2506 113),Z5860,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3153 u127 127),(R Z6972 u70 70),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3491,(R Z7535 u94 94),(R u65 Z29 65)⟩,⟨(R u87 Z1177 87),(R Z4534 u29 29),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2009,Z5281,Z2009,Z2009⟩,⟨(R u113 Z2719 113),Z6352,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3715,(R (R Z7781 u64 64) u94 94),(R (R Z272 u14 14) u22 22)⟩,⟨Z1360,(R Z4747 u8 8),Z1360,Z1360⟩,⟨Z2196,(R Z5659 u29 29),Z2196,Z2196⟩,⟨Z2867,Z6546,Z2867,Z2867⟩⟩,⟨⟨(R u43 Z531 43),Z3906,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u87 Z1600 87),(R Z4880 u8 8),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2319 109),(R Z5750 u29 29),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R Z6792 u64 64),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4208,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1837,Z5023,Z1837,Z1837⟩,⟨(R u49 Z2524 49),Z5992,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3210 u94 94),(R (R Z7006 u70 70) u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3546,Z7644,(R u65 Z64 65)⟩,⟨(R u87 Z1193 87),Z4568,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2054,Z5310,Z2054,Z2054⟩,⟨Z2769,(R Z6400 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z341,Z3767,(R Z7811 u64 64),Z341⟩,⟨Z1397,(R (R (R Z4802 u8 8) u22 22) u29 29),Z1397,Z1397⟩,⟨(R u107 Z2228 107),Z5678,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2883,(R Z6580 u94 94),Z2883,Z2883⟩⟩,⟨⟨Z589,(R Z4010 u8 8),Z589,Z589⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z4901 u8 8),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2356 109),Z5775,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3076,Z6840,Z3076,Z3076⟩⟩,⟨⟨Z982,(R Z4332 u22 22),Z982,Z982⟩,⟨Z1876,Z5044,Z1876,Z1876⟩,⟨(R u113 Z2556 113),(R Z6050 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3310,Z7112,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3603,Z7679,(R u65 Z127 65)⟩,⟨(R u87 Z1237 87),Z4616,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2084,(R Z5465 u22 22),Z2084,Z2084⟩,⟨Z2786,Z6442,Z2786,Z2786⟩⟩,⟨⟨(R u80 Z399 80),Z3829,(R Z7842 u64 64),(R u80 Z399 80)⟩,⟨(R u20 Z1431 20),(R Z4844 u8 8),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u43 Z2245 43),Z5703,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2942,Z6646,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4035 u8 8),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1731,(R Z4958 u22 22),Z1731,Z1731⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z5799,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3099,Z6872,Z3099,Z3099⟩⟩,⟨⟨(R u20 Z1004 20),(R Z4472 u29 29),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u45 Z1899 45),(R Z5219 u22 22),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2626,(R (R Z6098 u64 64) u70 70),Z2626,Z2626⟩,⟨Z3326,(R (R Z7264 u64 64) u94 94),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3432,(R Z7478 u64 64),(R u1 Z10 1)⟩,⟨Z1093,Z4508,Z1093,Z1093⟩,⟨Z1981,Z5268,Z1981,Z1981⟩,⟨(R Z2680 u84 84),Z6304,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R Z193 u84 84),Z3671,(R Z7753 u64 64),(R Z193 u84 84)⟩,⟨(R u90 Z1341 90),Z4716,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5497 u22 22),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2844,Z6488,Z2844,Z2844⟩⟩,⟨⟨(R u90 Z499 90),Z3874,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1517 u94 94),(R Z4866 u8 8),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2301 45),(R Z5733 u29 29),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2984,(R Z6721 u70 70),Z2984,Z2984⟩⟩,⟨⟨(R u80 Z809 80),Z4098,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1784,(R Z5007 u29 29),Z1784,Z1784⟩,⟨(R u113 Z2510 113),Z5869,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3180 u64 64),(R Z6978 u70 70),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3498,(R Z7560 u64 64),Z35⟩,⟨(R u87 Z1181 87),(R Z4540 u29 29),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z2021 u47 47),Z5287,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2734,Z6360,Z2734,Z2734⟩⟩,⟨⟨Z318,Z3724,(R (R Z7786 u64 64) u94 94),Z318⟩,⟨Z1371,(R Z4772 u8 8),Z1371,Z1371⟩,⟨Z2204,Z5664,Z2204,Z2204⟩,⟨Z2871,Z6554,Z2871,Z2871⟩⟩,⟨⟨(R u107 Z551 107),(R Z3982 u8 8),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u87 Z1609 87),(R Z4885 u8 8),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2323 109),Z5756,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3028 107),Z6801,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z883,(R Z4212 u29 29),Z883,Z883⟩,⟨Z1853,Z5027,Z1853,Z1853⟩,⟨(R u49 Z2528 49),Z6002,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R Z7021 u64 64) u70 70),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3553,(R Z7651 u64 64),(R u65 Z71 65)⟩,⟨(R u87 Z1197 87),Z4572,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2061,(R Z5448 u22 22),Z2061,Z2061⟩,⟨Z2773,Z6410,Z2773,Z2773⟩⟩,⟨⟨(R u87 Z345 87),Z3795,(R Z7822 u64 64),(R u87 Z345 87)⟩,⟨Z1409,(R (R Z4806 u8 8) u22 22),Z1409,Z1409⟩,⟨(R u107 Z2233 107),Z5687,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2887,(R Z6588 u94 94),Z2887,Z2887⟩⟩,⟨⟨(R u80 Z596 80),(R Z4015 u8 8),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u80 Z1668 80),Z4927,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u109 Z2360 109),Z5780,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3083,Z6844,Z3083,Z3083⟩⟩,⟨⟨(R u20 Z992 20),(R Z4340 u22 22),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1880,Z5049,Z1880,Z1880⟩,⟨(R u49 Z2576 49),(R Z6062 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3314 u127 127),(R Z7141 u94 94),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨Z141,Z3615,(R Z7686 u64 64),Z141⟩,⟨Z1254,Z4636,Z1254,Z1254⟩,⟨Z2088,(R Z5470 u22 22),Z2088,Z2088⟩,⟨Z2793,Z6452,Z2793,Z2793⟩⟩,⟨⟨(R u65 Z434 65),Z3840,(R Z7847 u64 64),(R u65 Z434 65)⟩,⟨(R u90 Z1442 90),(R (R Z4849 u8 8) u29 29),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2249 43),(R Z5710 u29 29),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2952,Z6674,Z2952,Z2952⟩⟩,⟨⟨(R u109 Z663 109),(R Z4040 u8 8),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1753,(R Z4964 u22 22),Z1753,Z1753⟩,⟨(R u80 Z2481 80),Z5809,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3103,(R Z6880 u64 64),Z3103,Z3103⟩⟩,⟨⟨(R u20 Z1008 20),Z4476,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u109 Z1925 109),Z5249,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u20 Z2646 20),Z6118,(R u20 Z2646 20),(R u20 Z2646 20)⟩,⟨Z3353,Z7406,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3437,(R Z7500 u64 64),(R u1 Z18 1)⟩,⟨Z1134,(R Z4516 u29 29),Z1134,Z1134⟩,⟨(R Z1991 u70 70),Z5272,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u49 Z2694 49),Z6320,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3683,(R Z7765 u64 64),(R u1 Z200 1)⟩,⟨(R u90 Z1348 90),(R Z4739 u8 8),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5503 u22 22),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2852,Z6496,Z2852,Z2852⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3880,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R Z4871 u8 8),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u45 Z2310 45),(R Z5739 u29 29),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2989,Z6742,Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z4108,(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨(R u43 Z1802 43),Z5013,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2515 113),Z5972,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3186,(R Z6993 u70 70),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,(R Z7577 u64 64),(R u1 Z39 1)⟩,⟨(R u87 Z1185 87),(R Z4545 u29 29),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2044,Z5293,Z2044,Z2044⟩,⟨Z2751,(R Z6368 u94 94),Z2751,Z2751⟩⟩,⟨⟨(R Z326 u23 23),Z3758,(R Z7791 u94 94),(R Z326 u23 23)⟩,⟨Z1385,(R Z4776 u8 8),Z1385,Z1385⟩,⟨(R u43 Z2213 43),Z5668,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2875,Z6562,Z2875,Z2875⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z3992 u8 8) u22 22),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1621 u127 127),(R Z4890 u8 8),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u109 Z2327 109),Z5762,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3045 107),(R Z6817 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u90 Z927 90),Z4228,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1862,Z5034,Z1862,Z1862⟩,⟨(R u49 Z2532 49),Z6014,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3302,(R (R Z7033 u64 64) u70 70),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3560,Z7669,(R u1 Z91 1)⟩,⟨Z1201,Z4584,Z1201,Z1201⟩,⟨Z2076,(R Z5452 u22 22),Z2076,Z2076⟩,⟨Z2778,Z6418,Z2778,Z2778⟩⟩,⟨⟨Z385,Z3814,(R Z7831 u64 64),Z385⟩,⟨Z1413,(R (R Z4810 u8 8) u22 22),Z1413,Z1413⟩,⟨(R u107 Z2237 107),Z5693,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2891,(R (R Z6600 u64 64) u94 94),Z2891,Z2891⟩⟩,⟨⟨(R u80 Z609 80),(R Z4023 u8 8),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R Z1673 u94 94),Z4932,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5786,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3090,(R (R Z6855 u64 64) u94 94),Z3090,Z3090⟩⟩,⟨⟨(R u20 Z996 20),(R Z4350 u22 22),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1885,(R Z5210 u22 22),Z1885,Z1885⟩,⟨(R u113 Z2602 113),(R Z6070 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3318,(R Z7157 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3619,(R Z7733 u94 94),(R u20 Z161 20)⟩,⟨(R (R Z1279 u26 26) u29 29),Z4656,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨Z2092,(R Z5476 u22 22),Z2092,Z2092⟩,⟨(R Z2810 u23 23),(R Z6460 u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z459,Z3847,Z459,Z459⟩,⟨(R u90 Z1451 90),(R (R Z4853 u8 8) u29 29),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2269 107),(R Z5714 u29 29),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2963,Z6684,Z2963,Z2963⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z4056,(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1768,Z4994,Z1768,Z1768⟩,⟨(R u49 Z2492 49),Z5829,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u45 Z3111 45),(R Z6905 u70 70),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R (R (R Z1064 u22 22) u23 23) u29 29),Z4492,(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z1943,Z5254,Z1943,Z1943⟩,⟨Z2659,Z6132,Z2659,Z2659⟩,⟨Z3376,Z7428,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,(R Z7511 u64 64),(R u65 Z23 65)⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z4524 u29 29),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨(R Z1995 u70 70),Z5277,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u113 Z2712 113),Z6340,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z3708,(R (R Z7775 u64 64) u94 94),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z4743 u8 8),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2176,(R Z5655 u29 29),Z2176,Z2176⟩,⟨(R Z2861 u64 64),(R Z6536 u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u43 Z521 43),Z3884,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u63 Z1579 63),(R Z4876 u8 8),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u109 Z2314 109),(R Z5744 u29 29),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2993,Z6783,Z2993,Z2993⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4196 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1827 107),Z5018,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2520 113),Z5982,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3206 u94 94),(R Z6998 u70 70),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3521,Z7612,(R u1 Z43 1)⟩,⟨(R u87 Z1189 87),Z4556,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2049,Z5304,Z2049,Z2049⟩,⟨(R Z2759 u22 22),Z6386,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z333,Z3762,(R (R Z7796 u64 64) u94 94),Z333⟩,⟨Z1390,(R Z4780 u8 8),Z1390,Z1390⟩,⟨(R u43 Z2224 43),Z5673,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2879,(R Z6572 u94 94),Z2879,Z2879⟩⟩,⟨⟨Z579,(R (R Z4006 u8 8) u29 29),Z579,Z579⟩,⟨Z1630,(R Z4895 u8 8),Z1630,Z1630⟩,⟨(R u45 Z2332 45),Z5768,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3067,Z6824,Z3067,Z3067⟩⟩,⟨⟨(R Z962 u23 23),Z4244,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1869,Z5039,Z1869,Z1869⟩,⟨(R u113 Z2552 113),(R Z6028 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3306,Z7070,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3579,Z7675,(R u65 Z117 65)⟩,⟨(R u87 Z1230 87),Z4600,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2080,(R (R Z5459 u22 22) u29 29),Z2080,Z2080⟩,⟨Z2782,Z6432,Z2782,Z2782⟩⟩,⟨⟨Z389,Z3820,(R Z7836 u64 64),Z389⟩,⟨(R u20 Z1421 20),(R Z4840 u8 8),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u107 Z2241 107),Z5698,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u49 Z2902 49),(R Z6628 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4028 u8 8),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z4954 u22 22),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5793,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3095,(R Z6868 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u20 Z1000 20),(R Z4361 u22 22),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1889,(R Z5215 u22 22),Z1889,Z1889⟩,⟨(R u113 Z2613 113),(R Z6082 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3322,Z7232,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z180,Z3635,Z7743,Z180⟩,⟨(R u90 Z1286 90),Z4676,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2096,(R Z5481 u22 22),Z2096,Z2096⟩,⟨(R u87 Z2820 87),Z6470,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3859,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1464 u84 84),(R (R Z4857 u8 8) u29 29),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u107 Z2273 107),(R Z5719 u29 29),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z2972 u26 26),(R Z6700 u64 64),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4076,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1772,Z4998,Z1772,Z1772⟩,⟨(R u49 Z2497 49),Z5853,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u109 Z3139 109),(R (R Z6958 u64 64) u70 70),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u87 Z1070 87),Z4496,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1956,(R Z5259 u29 29),Z1956,Z1956⟩,⟨Z2666,Z6176,Z2666,Z2666⟩,⟨Z3384,(R Z7433 u64 64),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3417,Z7474,(R u1 Z4 1)⟩,⟨Z1078,Z4504,Z1078,Z1078⟩,⟨Z1967,(R Z5264 u29 29),Z1967,Z1967⟩,⟨(R Z2677 u84 84),Z6296,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z190 u84 84),Z3654,Z7748,(R Z190 u84 84)⟩,⟨(R u90 Z1335 90),Z4702,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2101,(R Z5489 u22 22),Z2101,Z2101⟩,⟨Z2840,Z6482,Z2840,Z2840⟩⟩,⟨⟨(R u78 Z496 78),Z3866,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1514 u94 94),(R Z4863 u8 8),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2294,(R Z5726 u29 29),Z2294,Z2294⟩,⟨(R u90 Z2979 90),(R Z6717 u70 70),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z4084,(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨Z1780,(R Z5004 u29 29),Z1780,Z1780⟩,⟨(R u113 Z2507 113),Z5863,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3158,(R Z6975 u70 70),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3493,(R (R Z7538 u64 64) u94 94),(R u65 Z30 65)⟩,⟨(R u87 Z1178 87),(R Z4536 u29 29),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z2017 u47 47),Z5282,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u113 Z2720 113),Z6354,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z3716,(R Z7782 u94 94),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨Z1361,(R Z4748 u8 8),Z1361,Z1361⟩,⟨Z2201,(R Z5660 u29 29),Z2201,Z2201⟩,⟨Z2868,Z6548,Z2868,Z2868⟩⟩,⟨⟨(R u107 Z545 107),(R Z3974 u8 8),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1601,(R Z4881 u8 8),Z1601,Z1601⟩,⟨(R u109 Z2320 109),Z5753,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u43 Z3015 43),Z6794,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4209 u29 29),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1847,Z5024,Z1847,Z1847⟩,⟨(R u49 Z2525 49),(R Z5994 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u63 Z3229 63),(R (R (R Z7008 u64 64) u70 70) u94 94),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3547,Z7645,(R u65 Z65 65)⟩,⟨(R u87 Z1194 87),Z4569,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2055,(R (R Z5443 u22 22) u29 29),Z2055,Z2055⟩,⟨Z2770,Z6402,Z2770,Z2770⟩⟩,⟨⟨(R u87 Z342 87),Z3769,(R Z7816 u64 64),(R u87 Z342 87)⟩,⟨Z1400,(R (R Z4803 u8 8) u22 22),Z1400,Z1400⟩,⟨(R u107 Z2229 107),Z5681,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2884,(R Z6582 u94 94),Z2884,Z2884⟩⟩,⟨⟨(R Z590 u16 16),(R Z4011 u8 8),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z4922 u22 22),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 Z2357 109),Z5776,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3077 u64 64),Z6841,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z986 u84 84),(R Z4334 u22 22),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1877,Z5045,Z1877,Z1877⟩,⟨(R u113 Z2557 113),(R Z6054 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3311 u127 127),Z7113,(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3604,(R Z7681 u64 64),(R u65 Z128 65)⟩,⟨Z1242,Z4624,Z1242,Z1242⟩,⟨Z2085,(R Z5467 u22 22),Z2085,Z2085⟩,⟨Z2787,Z6444,Z2787,Z2787⟩⟩,⟨⟨(R Z402 u70 70),Z3830,Z7843,(R Z402 u70 70)⟩,⟨Z1432,(R Z4845 u8 8),Z1432,Z1432⟩,⟨(R u43 Z2246 43),Z5705,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2946,(R Z6650 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u109 Z657 109),(R Z4036 u8 8),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1742,(R Z4960 u22 22),Z1742,Z1742⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z5800,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3100,(R Z6873 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u20 Z1005 20),Z4473,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u45 Z1904 45),(R Z5220 u22 22),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2628,(R (R Z6100 u64 64) u70 70),Z2628,Z2628⟩,⟨Z3327,(R Z7289 u64 64),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3433,Z7483,(R u1 Z11 1)⟩,⟨Z1122,(R Z4513 u29 29),Z1122,Z1122⟩,⟨Z1983,Z5269,Z1983,Z1983⟩,⟨Z2681,Z6308,Z2681,Z2681⟩⟩,⟨⟨Z194,Z3672,Z7755,Z194⟩,⟨(R u90 Z1342 90),Z4724,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5499 u22 22),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2846,(R Z6490 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u90 Z501 90),Z3875,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1518,(R Z4868 u8 8),Z1518,Z1518⟩,⟨(R u45 Z2306 45),(R Z5734 u29 29),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u90 Z2985 90),(R Z6725 u70 70),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),Z4100,(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨(R u43 Z1789 43),(R Z5008 u29 29),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2511 113),(R Z5954 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3181 u64 64),(R Z6979 u70 70),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,(R Z7563 u64 64),(R u1 Z36 1)⟩,⟨(R u87 Z1182 87),(R Z4541 u29 29),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R Z2022 u47 47),Z5288,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2742,Z6362,Z2742,Z2742⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3733,(R Z7787 u94 94),(R (R Z321 u8 8) u23 23)⟩,⟨Z1381,(R (R Z4773 u8 8) u29 29),Z1381,Z1381⟩,⟨Z2205,Z5665,Z2205,Z2205⟩,⟨Z2872,Z6556,Z2872,Z2872⟩⟩,⟨⟨(R u107 Z554 107),(R Z3983 u8 8),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1610,(R Z4886 u8 8),Z1610,Z1610⟩,⟨(R u109 Z2324 109),Z5757,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3033 107),(R Z6805 u64 64),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u20 Z899 20),Z4216,(R u20 Z899 20),(R u20 Z899 20)⟩,⟨Z1856,Z5030,Z1856,Z1856⟩,⟨(R u49 Z2529 49),Z6006,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R Z7026 u64 64) u70 70),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3555,(R Z7656 u94 94),(R Z87 u70 70)⟩,⟨(R u87 Z1198 87),Z4576,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2063,(R Z5449 u22 22),Z2063,Z2063⟩,⟨Z2774,Z6412,Z2774,Z2774⟩⟩,⟨⟨(R u87 Z346 87),Z3799,Z7825,(R u87 Z346 87)⟩,⟨Z1410,(R (R Z4807 u8 8) u22 22),Z1410,Z1410⟩,⟨(R u107 Z2234 107),Z5688,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2888,(R Z6592 u94 94),Z2888,Z2888⟩⟩,⟨⟨(R u80 Z602 80),(R Z4016 u8 8),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1669,Z4928,Z1669,Z1669⟩,⟨(R u109 Z2361 109),Z5781,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3085,(R Z6847 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u20 Z993 20),(R Z4344 u22 22),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1882,Z5051,Z1882,Z1882⟩,⟨(R u49 Z2579 49),(R Z6064 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R Z3315 u127 127),(R (R Z7144 u64 64) u94 94),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3616,(R Z7687 u64 64),(R u20 Z149 20)⟩,⟨(R (R Z1275 u26 26) u29 29),Z4640,(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨Z2089,(R Z5471 u22 22),Z2089,Z2089⟩,⟨(R u63 Z2795 63),Z6454,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3842,(R Z7848 u64 64),(R u65 Z440 65)⟩,⟨(R u90 Z1443 90),(R (R Z4850 u8 8) u29 29),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2250 43),(R Z5711 u29 29),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2957,Z6676,Z2957,Z2957⟩⟩,⟨⟨(R u109 Z664 109),(R Z4042 u8 8),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1754,(R Z4991 u29 29),Z1754,Z1754⟩,⟨Z2482,Z5819,Z2482,Z2482⟩,⟨Z3104,(R Z6882 u64 64),Z3104,Z3104⟩⟩,⟨⟨(R u20 Z1009 20),Z4480,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u109 Z1930 109),Z5250,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u20 Z2647 20),Z6122,(R u20 Z2647 20),(R u20 Z2647 20)⟩,⟨Z3372,(R Z7410 u64 64),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3439,Z7502,(R u65 Z19 65)⟩,⟨(R (R Z1142 u70 70) u94 94),(R Z4517 u29 29),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R Z1992 u70 70),Z5273,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u49 Z2699 49),Z6324,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3684,(R Z7767 u64 64),(R u1 Z206 1)⟩,⟨(R u90 Z1349 90),(R (R Z4740 u8 8) u29 29),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5506 u22 22),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2853,Z6506,Z2853,Z2853⟩⟩,⟨⟨(R u90 Z505 90),Z3881,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z4872 u8 8),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2311 45),(R Z5740 u29 29),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u90 Z2990 90),Z6758,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z4112,(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨(R u107 Z1815 107),Z5015,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2516 113),Z5974,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3195,(R Z6994 u70 70),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,(R Z7596 u64 64),(R u1 Z40 1)⟩,⟨(R u87 Z1186 87),(R Z4547 u29 29),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2046,Z5298,Z2046,Z2046⟩,⟨Z2755,Z6372,Z2755,Z2755⟩⟩,⟨⟨(R u87 Z329 87),Z3759,(R Z7792 u94 94),(R u87 Z329 87)⟩,⟨Z1386,(R Z4777 u8 8),Z1386,Z1386⟩,⟨(R u43 Z2214 43),Z5669,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2876,Z6564,Z2876,Z2876⟩⟩,⟨⟨Z559,(R Z4001 u8 8),Z559,Z559⟩,⟨Z1625,(R Z4891 u8 8),Z1625,Z1625⟩,⟨(R u109 Z2328 109),Z5763,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3047 u127 127),Z6819,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R Z932 u84 84),Z4232,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1863,Z5036,Z1863,Z1863⟩,⟨(R u113 Z2549 113),Z6018,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3303,(R (R Z7035 u64 64) u70 70),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3572,(R Z7672 u64 64),(R u1 Z100 1)⟩,⟨(R u20 Z1219 20),Z4589,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2077,(R (R Z5454 u22 22) u29 29),Z2077,Z2077⟩,⟨Z2779,Z6422,Z2779,Z2779⟩⟩,⟨⟨Z386,Z3816,(R Z7832 u64 64),Z386⟩,⟨(R u20 Z1418 20),(R (R Z4811 u8 8) u22 22),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u107 Z2238 107),Z5694,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2892,Z6608,Z2892,Z2892⟩⟩,⟨⟨Z615,(R Z4024 u8 8),Z615,Z615⟩,⟨Z1678,Z4933,Z1678,Z1678⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5789,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3091,Z6857,Z3091,Z3091⟩⟩,⟨⟨(R u20 Z997 20),(R Z4352 u22 22),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1886,(R (R Z5211 u22 22) u29 29),Z1886,Z1886⟩,⟨(R u113 Z2603 113),(R Z6072 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3319,(R Z7162 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3620,(R Z7737 u94 94),(R Z163 u8 8)⟩,⟨(R u90 Z1281 90),Z4660,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2093,(R Z5477 u22 22),Z2093,Z2093⟩,⟨Z2816,Z6464,Z2816,Z2816⟩⟩,⟨⟨Z463,Z3849,Z463,Z463⟩,⟨(R u90 Z1452 90),(R (R Z4854 u8 8) u29 29),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2270 107),(R Z5715 u29 29),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z2968 u26 26),(R Z6688 u64 64),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z724,(R Z4062 u22 22),Z724,Z724⟩,⟨Z1769,Z4995,Z1769,Z1769⟩,⟨(R u49 Z2494 49),Z5830,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u63 (R u45 Z3117 45) 63),(R Z6910 u70 70),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨(R (R Z1065 u22 22) u23 23),Z4493,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1949,Z5255,Z1949,Z1949⟩,⟨Z2660,(R Z6136 u94 94),Z2660,Z2660⟩,⟨Z3378,Z7429,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,Z7523,(R u65 Z24 65)⟩,⟨(R (R Z1147 u70 70) u94 94),(R Z4528 u29 29),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1996,Z5278,Z1996,Z1996⟩,⟨(R u113 Z2713 113),Z6344,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3710,(R Z7776 u94 94),(R (R Z269 u8 8) u14 14)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z4744 u8 8),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2177,(R Z5656 u29 29),Z2177,Z2177⟩,⟨(R Z2862 u64 64),Z6540,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u43 Z522 43),Z3885,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u63 Z1582 63),(R Z4877 u8 8),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u109 Z2315 109),(R Z5745 u29 29),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2999,Z6787,Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4205,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1828 107),Z5019,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2521 113),Z5984,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3207 u94 94),(R (R Z7000 u64 64) u70 70),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3522,(R Z7622 u64 64),(R u1 Z44 1)⟩,⟨(R u87 Z1190 87),Z4560,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2050,Z5305,Z2050,Z2050⟩,⟨(R Z2760 u22 22),Z6388,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨Z335,Z3763,(R Z7802 u64 64),Z335⟩,⟨Z1391,(R Z4781 u8 8),Z1391,Z1391⟩,⟨(R (R u43 Z2225 43) u47 47),Z5674,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z2880,(R Z6574 u94 94),Z2880,Z2880⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4007 u8 8) u29 29),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1636,(R Z4896 u8 8),Z1636,Z1636⟩,⟨(R u45 Z2334 45),Z5769,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3073 u64 64),Z6826,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u87 Z979 87),Z4246,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1870,Z5040,Z1870,Z1870⟩,⟨(R u113 Z2553 113),(R Z6044 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3307,Z7083,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3598,Z7676,(R u65 Z118 65)⟩,⟨(R u87 Z1231 87),Z4602,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2081,(R (R Z5460 u22 22) u29 29),Z2081,Z2081⟩,⟨Z2783,Z6434,Z2783,Z2783⟩⟩,⟨⟨(R u80 Z396 80),Z3823,Z7837,(R u80 Z396 80)⟩,⟨(R u20 Z1422 20),(R Z4841 u8 8),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨Z2242,Z5699,Z2242,Z2242⟩,⟨Z2916,Z6630,Z2916,Z2916⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4029 u8 8),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z4955 u22 22) u29 29),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2435,Z5796,Z2435,Z2435⟩,⟨Z3096,Z6869,Z3096,Z3096⟩⟩,⟨⟨(R u20 Z1001 20),(R Z4363 u22 22),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1890,(R Z5216 u22 22),Z1890,Z1890⟩,⟨(R u113 Z2614 113),(R Z6084 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3323,(R Z7237 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z182,Z3637,Z7744,Z182⟩,⟨(R u90 Z1287 90),Z4680,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2097,(R Z5482 u22 22),Z2097,Z2097⟩,⟨(R u87 Z2823 87),Z6472,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3860,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1503,(R Z4859 u8 8),Z1503,Z1503⟩,⟨(R u107 Z2274 107),(R Z5720 u29 29),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2973,(R Z6708 u64 64),Z2973,Z2973⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z4077 u29 29),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1774,Z4999,Z1774,Z1774⟩,⟨(R u49 Z2499 49),Z5854,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u109 Z3141 109),(R Z6959 u70 70),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u87 Z1071 87),Z4497,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1959,(R Z5260 u29 29),Z1959,Z1959⟩,⟨Z2668,Z6180,Z2668,Z2668⟩,⟨Z3388,Z7448,Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3418,Z7475,(R u1 Z5 1)⟩,⟨(R u87 Z1082 87),Z4505,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1972,(R Z5265 u29 29),Z1972,Z1972⟩,⟨(R Z2678 u84 84),Z6298,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R Z191 u84 84),Z3656,Z7750,(R Z191 u84 84)⟩,⟨(R u90 Z1336 90),Z4704,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5494 u22 22),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2841,Z6484,Z2841,Z2841⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3868,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R Z1515 u94 94),(R Z4864 u8 8),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2299 45),(R Z5727 u29 29),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u90 Z2982 90),(R Z6719 u70 70),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4088,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1781,(R Z5005 u29 29),Z1781,Z1781⟩,⟨(R u113 Z2508 113),Z5864,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3176,(R Z6976 u70 70),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,Z7552,(R u65 Z32 65)⟩,⟨(R u87 Z1179 87),(R Z4537 u29 29),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z2018 u47 47),Z5283,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u113 Z2726 113),Z6356,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z300,Z3719,(R Z7783 u94 94),Z300⟩,⟨Z1362,(R Z4749 u8 8),Z1362,Z1362⟩,⟨Z2202,(R Z5661 u29 29),Z2202,Z2202⟩,⟨Z2869,Z6550,Z2869,Z2869⟩⟩,⟨⟨(R u107 Z547 107),(R Z3975 u8 8),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u87 Z1603 87),(R Z4883 u8 8),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2321 109),Z5754,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u63 (R u43 Z3016 43) 63),Z6796,(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4210 u29 29),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1849,Z5025,Z1849,Z1849⟩,⟨(R u49 Z2526 49),(R Z5996 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R Z7015 u64 64) u70 70),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3548,Z7646,(R u65 Z69 65)⟩,⟨(R u87 Z1195 87),Z4570,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2057,(R Z5444 u22 22),Z2057,Z2057⟩,⟨Z2771,Z6404,Z2771,Z2771⟩⟩,⟨⟨(R u87 Z343 87),Z3773,(R Z7817 u64 64),(R u87 Z343 87)⟩,⟨Z1407,(R (R Z4804 u8 8) u22 22),Z1407,Z1407⟩,⟨(R u107 Z2230 107),Z5682,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2885,(R Z6584 u94 94),Z2885,Z2885⟩⟩,⟨⟨(R Z591 u16 16),(R Z4012 u8 8),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u80 Z1657 80),Z4925,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u109 Z2358 109),Z5777,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3078 u64 64),Z6842,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u20 Z990 20),(R Z4336 u22 22),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1878,Z5047,Z1878,Z1878⟩,⟨(R u113 Z2558 113),(R Z6056 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3312 u127 127),Z7116,(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,Z7682,(R u65 Z130 65)⟩,⟨Z1243,Z4628,Z1243,Z1243⟩,⟨Z2086,(R Z5468 u22 22),Z2086,Z2086⟩,⟨(R u63 Z2789 63),(R Z6446 u64 64),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z406,Z3831,Z7844,Z406⟩,⟨(R u20 Z1433 20),(R Z4846 u8 8),(R u20 Z1433 20),(R u20 Z1433 20)⟩,⟨(R u43 Z2247 43),(R Z5708 u29 29),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2947,Z6658,Z2947,Z2947⟩⟩,⟨⟨(R u109 Z659 109),(R Z4038 u8 8),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1748,(R Z4961 u22 22),Z1748,Z1748⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z5802,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3101,Z6875,Z3101,Z3101⟩⟩,⟨⟨(R u20 Z1006 20),Z4474,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u109 Z1918 109),(R Z5247 u29 29),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u20 Z2638 20),Z6112,(R u20 Z2638 20),(R u20 Z2638 20)⟩,⟨Z3328,Z7399,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3434,(R Z7485 u64 64),(R u1 Z12 1)⟩,⟨Z1125,(R Z4514 u29 29),Z1125,Z1125⟩,⟨Z1986,Z5270,Z1986,Z1986⟩,⟨(R u49 Z2682 49),Z6312,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3675,(R Z7758 u64 64),(R u1 Z195 1)⟩,⟨(R u90 Z1343 90),(R Z4734 u8 8),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5500 u22 22),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2847,(R Z6492 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3876,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R Z4869 u8 8),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u45 Z2308 45),(R Z5735 u29 29),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u90 Z2987 90),(R (R Z6730 u64 64) u70 70),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4104,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R u43 Z1793 43),(R Z5009 u29 29),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2512 113),(R Z5956 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3182 u64 64),(R (R Z6981 u64 64) u70 70),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3501,(R Z7565 u64 64),(R u1 Z37 1)⟩,⟨(R u87 Z1183 87),(R Z4543 u29 29),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2032,Z5289,Z2032,Z2032⟩,⟨Z2745,Z6364,Z2745,Z2745⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3735,(R Z7788 u94 94),(R (R Z323 u8 8) u23 23)⟩,⟨Z1382,(R Z4774 u8 8),Z1382,Z1382⟩,⟨Z2206,Z5666,Z2206,Z2206⟩,⟨Z2873,Z6558,Z2873,Z2873⟩⟩,⟨⟨(R u107 Z556 107),(R Z3984 u8 8),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1612 87),(R Z4887 u8 8),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2325 109),Z5758,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3035 107),Z6811,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4220,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1858,Z5031,Z1858,Z1858⟩,⟨(R u49 Z2530 49),Z6008,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u63 (R Z3237 u47 47) 63),(R (R Z7030 u64 64) u70 70),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩⟩,⟨⟨⟨Z88,Z3557,(R (R Z7659 u64 64) u94 94),Z88⟩,⟨(R u87 Z1199 87),Z4580,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2066,(R Z5450 u22 22),Z2066,Z2066⟩,⟨Z2775,(R Z6414 u94 94),Z2775,Z2775⟩⟩,⟨⟨Z348,Z3810,(R Z7826 u64 64),Z348⟩,⟨Z1411,(R (R Z4808 u8 8) u22 22),Z1411,Z1411⟩,⟨(R u107 Z2235 107),Z5689,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2889,(R (R Z6597 u64 64) u94 94),Z2889,Z2889⟩⟩,⟨⟨Z605,(R Z4019 u8 8),Z605,Z605⟩,⟨(R u80 Z1670 80),Z4929,(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5783,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3087,(R Z6850 u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u20 Z994 20),(R Z4346 u22 22),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1883,Z5052,Z1883,Z1883⟩,⟨(R u49 Z2587 49),(R (R Z6066 u70 70) u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3316,(R Z7151 u64 64),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3617,(R Z7701 u94 94),(R u20 Z155 20)⟩,⟨(R (R Z1276 u26 26) u29 29),Z4644,(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨Z2090,(R Z5473 u22 22),Z2090,Z2090⟩,⟨(R u63 Z2801 63),Z6456,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3843,(R Z7850 u64 64),(R u65 Z446 65)⟩,⟨Z1446,(R (R Z4851 u8 8) u29 29),Z1446,Z1446⟩,⟨(R u43 Z2251 43),(R Z5712 u29 29),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2958,Z6680,Z2958,Z2958⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z4043 u8 8),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1755,Z4992,Z1755,Z1755⟩,⟨(R u49 Z2490 49),Z5821,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3105,(R Z6883 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z1042,Z4485,Z1042,Z1042⟩,⟨(R u109 Z1931 109),Z5252,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u20 Z2648 20),Z6124,(R u20 Z2648 20),(R u20 Z2648 20)⟩,⟨Z3373,Z7424,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,Z7506,(R u65 Z20 65)⟩,⟨(R Z1143 u94 94),(R Z4519 u29 29),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1993 u70 70),Z5274,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u49 Z2700 49),Z6328,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3690,(R Z7768 u64 64),(R u65 Z239 65)⟩,⟨(R u90 Z1353 90),(R Z4741 u8 8),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2155,(R Z5653 u29 29),Z2155,Z2155⟩,⟨Z2856,Z6518,Z2856,Z2856⟩⟩,⟨⟨Z512,Z3882,Z512,Z512⟩,⟨Z1572,(R Z4873 u8 8),Z1572,Z1572⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z5741 u29 29),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R u90 Z2991 90),Z6779,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4114,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u107 Z1818 107),Z5016,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2517 113),Z5976,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3198,(R Z6995 u70 70),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3517,(R Z7601 u94 94),(R u1 Z41 1)⟩,⟨(R u87 Z1187 87),(R Z4548 u29 29),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2047,Z5299,Z2047,Z2047⟩,⟨(R Z2756 u22 22),Z6374,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z330,Z3760,(R (R Z7793 u64 64) u94 94),Z330⟩,⟨Z1388,(R Z4778 u8 8),Z1388,Z1388⟩,⟨(R u43 Z2222 43),Z5670,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2877,(R Z6566 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z565,(R Z4003 u8 8),Z565,Z565⟩,⟨Z1626,(R Z4892 u8 8),Z1626,Z1626⟩,⟨(R u45 Z2330 45),Z5764,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3052,Z6822,Z3052,Z3052⟩⟩,⟨⟨Z936,Z4236,Z936,Z936⟩,⟨Z1866,Z5037,Z1866,Z1866⟩,⟨(R u113 Z2550 113),Z6022,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3304,(R (R Z7036 u64 64) u70 70),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3575,Z7673,(R u65 Z115 65)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u23 23),Z4592,(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,⟨Z2078,(R (R Z5455 u22 22) u29 29),Z2078,Z2078⟩,⟨Z2780,Z6426,Z2780,Z2780⟩⟩,⟨⟨(R u80 Z387 80),Z3817,Z7833,(R u80 Z387 80)⟩,⟨Z1419,(R (R Z4838 u8 8) u29 29),Z1419,Z1419⟩,⟨(R u107 Z2239 107),Z5695,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2893,Z6612,Z2893,Z2893⟩⟩,⟨⟨Z618,(R Z4025 u8 8),Z618,Z618⟩,⟨(R u49 (R u1 Z1688 1) 49),Z4934,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5791,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3092,(R Z6862 u64 64),Z3092,Z3092⟩⟩,⟨⟨(R u20 Z998 20),(R Z4356 u22 22),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1887,(R Z5212 u22 22),Z1887,Z1887⟩,⟨(R u113 Z2604 113),(R Z6074 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3320,Z7167,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z174,Z3632,(R (R Z7740 u64 64) u94 94),Z174⟩,⟨(R u90 Z1283 90),Z4664,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2094,(R Z5478 u22 22),Z2094,Z2094⟩,⟨(R u87 Z2817 87),Z6466,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z474,Z3854,Z474,Z474⟩,⟨(R u90 Z1455 90),(R (R Z4855 u8 8) u29 29),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2271 107),(R Z5717 u29 29),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z2970 u26 26),Z6694,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z738,(R Z4064 u22 22),Z738,Z738⟩,⟨Z1770,Z4996,Z1770,Z1770⟩,⟨(R u49 Z2495 49),Z5844,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u63 (R u45 Z3119 45) 63),(R Z6934 u70 70),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨(R (R Z1067 u22 22) u29 29),Z4494,(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1950,Z5256,Z1950,Z1950⟩,⟨Z2662,Z6140,Z2662,Z2662⟩,⟨Z3380,Z7431,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,Z7526,(R u65 Z25 65)⟩,⟨(R u87 Z1175 87),(R Z4530 u29 29),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2003,Z5279,Z2003,Z2003⟩,⟨(R u113 Z2714 113),(R Z6348 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3712,(R Z7778 u94 94),(R (R Z270 u8 8) u22 22)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z4745 u8 8),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2178,(R Z5657 u29 29),Z2178,Z2178⟩,⟨(R Z2864 u64 64),Z6542,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u43 Z525 43),Z3886,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u63 Z1591 63),(R Z4878 u8 8),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u109 Z2316 109),(R Z5747 u29 29),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u63 (R u43 Z3005 43) 63),Z6788,(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4206,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1830 107),Z5021,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2522,Z5986,Z2522,Z2522⟩,⟨(R Z3208 u94 94),(R (R Z7003 u70 70) u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3524,(R Z7626 u64 64),(R u1 Z45 1)⟩,⟨(R u87 Z1191 87),Z4564,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2051,Z5307,Z2051,Z2051⟩,⟨Z2762,Z6394,Z2762,Z2762⟩⟩,⟨⟨(R u87 Z336 87),Z3764,Z7805,(R u87 Z336 87)⟩,⟨Z1394,(R Z4782 u8 8),Z1394,Z1394⟩,⟨(R u107 Z2226 107),Z5675,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2881,(R Z6576 u94 94),Z2881,Z2881⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4008 u8 8) u29 29),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z4898 u8 8),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 Z2335 45),Z5770,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3074 u64 64),(R Z6828 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u87 Z980 87),Z4248,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1873,Z5042,Z1873,Z1873⟩,⟨(R u113 Z2554 113),(R Z6046 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3308,Z7095,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3601,(R Z7677 u64 64),(R u65 Z125 65)⟩,⟨(R u87 Z1235 87),Z4604,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2082,(R (R Z5461 u22 22) u29 29),Z2082,Z2082⟩,⟨Z2784,Z6436,Z2784,Z2784⟩⟩,⟨⟨(R u80 Z397 80),Z3825,(R Z7839 u64 64),(R u80 Z397 80)⟩,⟨Z1423,(R Z4842 u8 8),Z1423,Z1423⟩,⟨(R u43 Z2243 43),Z5700,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2928 113),Z6634,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4031 u8 8),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z4956 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2456 u47 47) u64 64),Z5797,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3097,Z6870,Z3097,Z3097⟩⟩,⟨⟨(R u20 Z1002 20),(R Z4364 u22 22),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u45 Z1892 45),(R Z5217 u22 22),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2616 113),(R Z6086 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3324,(R Z7256 u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z185,Z3639,Z7745,Z185⟩,⟨Z1292,Z4688,Z1292,Z1292⟩,⟨Z2098,(R Z5483 u22 22),Z2098,Z2098⟩,⟨(R u87 Z2829 87),Z6476,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u78 Z486 78),Z3861,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1509,(R Z4860 u8 8),Z1509,Z1509⟩,⟨(R u107 Z2276 107),(R Z5721 u29 29),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2975,(R Z6710 u64 64),Z2975,Z2975⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z4078 u29 29),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1775,Z5000,Z1775,Z1775⟩,⟨(R u49 Z2500 49),Z5855,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u109 Z3150 109),(R (R Z6970 u64 64) u70 70),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u87 Z1072 87),Z4499,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1962,(R Z5261 u29 29),Z1962,Z1962⟩,⟨Z2671,Z6182,Z2671,Z2671⟩,⟨Z3390,(R Z7452 u64 64),Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3420,Z7476,(R u1 Z8 1)⟩,⟨(R u87 Z1083 87),Z4507,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1975,(R Z5266 u29 29),Z1975,Z1975⟩,⟨(R Z2679 u84 84),Z6302,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R Z192 u84 84),Z3660,Z7751,(R Z192 u84 84)⟩,⟨(R u90 Z1337 90),Z4712,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5496 u22 22),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2843,Z6486,Z2843,Z2843⟩⟩,⟨⟨(R u78 Z498 78),Z3873,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1516 u94 94),(R Z4865 u8 8),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2300 45),(R Z5729 u29 29),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2983,(R Z6720 u70 70),Z2983,Z2983⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4096,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1782,(R Z5006 u29 29),Z1782,Z1782⟩,⟨(R u113 Z2509 113),Z5866,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3179 u64 64),(R Z6977 u70 70),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,(R Z7556 u64 64),(R u65 Z34 65)⟩,⟨(R u87 Z1180 87),(R Z4539 u29 29),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z2020 u47 47),Z5286,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2731,Z6358,Z2731,Z2731⟩⟩,⟨⟨Z315,Z3722,(R Z7784 u94 94),Z315⟩,⟨Z1365,(R (R Z4769 u8 8) u22 22),Z1365,Z1365⟩,⟨Z2203,Z5663,Z2203,Z2203⟩,⟨Z2870,Z6552,Z2870,Z2870⟩⟩,⟨⟨(R u107 Z548 107),(R Z3976 u8 8),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u87 Z1606 87),(R Z4884 u8 8),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2322 109),Z5755,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u63 (R u43 Z3018 43) 63),Z6800,(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4211 u29 29),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1850,Z5026,Z1850,Z1850⟩,⟨(R u49 Z2527 49),Z6000,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),(R Z7016 u70 70),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3550,Z7647,(R u65 Z70 65)⟩,⟨(R u87 Z1196 87),Z4571,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2060,(R Z5445 u22 22),Z2060,Z2060⟩,⟨Z2772,Z6406,Z2772,Z2772⟩⟩,⟨⟨Z344,Z3774,Z7818,Z344⟩,⟨Z1408,(R (R Z4805 u8 8) u22 22),Z1408,Z1408⟩,⟨(R u107 Z2232 107),Z5685,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2886,(R Z6586 u94 94),Z2886,Z2886⟩⟩,⟨⟨Z593,(R Z4014 u8 8),Z593,Z593⟩,⟨(R u80 Z1661 80),(R Z4926 u29 29),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5779,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3080,Z6843,Z3080,Z3080⟩⟩,⟨⟨(R u20 Z991 20),(R Z4338 u22 22),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1879,Z5048,Z1879,Z1879⟩,⟨Z2575,(R Z6058 u70 70),Z2575,Z2575⟩,⟨(R Z3313 u127 127),(R Z7117 u64 64),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨Z139,Z3614,(R Z7684 u64 64),Z139⟩,⟨(R Z1253 u84 84),Z4632,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2087,(R Z5469 u22 22),Z2087,Z2087⟩,⟨(R u63 Z2792 63),Z6450,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3833,(R Z7845 u64 64),(R u1 Z414 1)⟩,⟨(R u90 Z1440 90),(R Z4847 u8 8),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2248 43),(R Z5709 u29 29),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2949,(R Z6672 u64 64),Z2949,Z2949⟩⟩,⟨⟨(R u109 Z660 109),(R Z4039 u8 8),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1749,(R Z4963 u22 22),Z1749,Z1749⟩,⟨(R u80 Z2479 80),Z5808,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3102,Z6878,Z3102,Z3102⟩⟩,⟨⟨(R u20 Z1007 20),Z4475,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u109 Z1924 109),Z5248,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2645,Z6116,Z2645,Z2645⟩,⟨Z3339,Z7405,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3436,(R Z7488 u64 64),(R u1 Z14 1)⟩,⟨Z1128,(R Z4515 u29 29),Z1128,Z1128⟩,⟨Z1990,Z5271,Z1990,Z1990⟩,⟨(R u49 Z2688 49),(R Z6316 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3680,(R Z7762 u64 64),(R u1 Z199 1)⟩,⟨(R u90 Z1347 90),(R (R Z4736 u8 8) u22 22),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5501 u22 22),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2850,Z6494,Z2850,Z2850⟩⟩,⟨⟨(R u78 Z503 78),Z3878,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),(R Z4870 u8 8),(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,⟨(R u45 Z2309 45),(R Z5738 u29 29),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u90 Z2988 90),Z6736,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4106,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u43 Z1801 43),(R Z5010 u29 29),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2513 113),Z5960,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3184 u64 64),(R Z6982 u70 70),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3503,Z7573,(R u1 Z38 1)⟩,⟨(R u87 Z1184 87),(R Z4544 u29 29),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2043,Z5290,Z2043,Z2043⟩,⟨Z2748,(R Z6366 u94 94),Z2748,Z2748⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z3756,(R (R Z7790 u64 64) u94 94),(R (R Z324 u8 8) u23 23)⟩,⟨Z1383,(R Z4775 u8 8),Z1383,Z1383⟩,⟨(R u43 Z2212 43),Z5667,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2874,Z6560,Z2874,Z2874⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z3990 u8 8) u22 22),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u87 Z1615 87),(R Z4889 u8 8),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2326 109),Z5759,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3041 107),Z6812,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u90 Z926 90),Z4224,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1859,Z5033,Z1859,Z1859⟩,⟨(R u49 Z2531 49),Z6012,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3301,(R Z7031 u70 70),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3559,Z7667,(R u1 Z89 1)⟩,⟨(R u87 Z1200 87),Z4582,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R Z2072 u8 8),(R Z5451 u22 22),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2776,(R Z6416 u94 94),Z2776,Z2776⟩⟩,⟨⟨(R u80 Z384 80),Z3813,(R Z7829 u64 64),(R u80 Z384 80)⟩,⟨Z1412,(R (R Z4809 u8 8) u22 22),Z1412,Z1412⟩,⟨(R u107 Z2236 107),Z5691,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2890,(R (R Z6598 u64 64) u94 94),Z2890,Z2890⟩⟩,⟨⟨(R u80 Z608 80),(R Z4020 u8 8),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u80 Z1671 80),Z4931,(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u109 Z2363 109),Z5784,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3089,(R Z6852 u94 94),Z3089,Z3089⟩⟩,⟨⟨(R u20 Z995 20),(R Z4348 u22 22),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1884,Z5054,Z1884,Z1884⟩,⟨(R u49 Z2588 49),(R (R Z6068 u70 70) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3317,Z7152,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z156,Z3618,(R (R Z7704 u64 64) u94 94),Z156⟩,⟨(R Z1278 u26 26),Z4652,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2091,(R Z5474 u22 22),Z2091,Z2091⟩,⟨(R u63 Z2804 63),(R Z6458 u94 94),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z455,Z3845,(R Z7851 u64 64),Z455⟩,⟨Z1449,(R (R Z4852 u8 8) u29 29),Z1449,Z1449⟩,⟨(R u43 Z2252 43),(R Z5713 u29 29),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2960,Z6682,Z2960,Z2960⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4044 u8 8),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1756,Z4993,Z1756,Z1756⟩,⟨(R u49 Z2491 49),Z5823,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u63 (R u45 Z3108 45) 63),(R Z6889 u70 70),(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨(R (R (R Z1063 u22 22) u23 23) u29 29),Z4488,(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z1939,Z5253,Z1939,Z1939⟩,⟨Z2649,Z6130,Z2649,Z2649⟩,⟨Z3375,Z7427,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3463,Z7507,(R u65 Z21 65)⟩,⟨(R (R Z1145 u70 70) u94 94),(R Z4520 u29 29),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨(R Z1994 u70 70),Z5275,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u113 Z2708 113),Z6332,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3707,(R Z7772 u94 94),(R Z244 u70 70)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z4742 u8 8),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2175,(R Z5654 u29 29),Z2175,Z2175⟩,⟨Z2859,(R Z6534 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u43 Z519 43),Z3883,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1578,(R Z4874 u8 8),Z1578,Z1578⟩,⟨(R u109 Z2313 109),(R Z5743 u29 29),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u90 Z2992 90),Z6781,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u80 Z828 80),Z4116,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨(R u107 Z1819 107),Z5017,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2518 113),Z5978,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3205,(R Z6997 u70 70),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3519,(R (R Z7604 u64 64) u94 94),(R u1 Z42 1)⟩,⟨(R u87 Z1188 87),Z4554,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2048,Z5303,Z2048,Z2048⟩,⟨(R Z2757 u22 22),Z6384,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u87 Z332 87),Z3761,(R (R Z7795 u64 64) u94 94),(R u87 Z332 87)⟩,⟨Z1389,(R Z4779 u8 8),Z1389,Z1389⟩,⟨(R u43 Z2223 43),Z5672,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2878,(R Z6568 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z568,(R Z4004 u8 8),Z568,Z568⟩,⟨Z1627,(R Z4894 u8 8),Z1627,Z1627⟩,⟨(R u45 Z2331 45),Z5766,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3056,Z6823,Z3056,Z3056⟩⟩,⟨⟨(R u20 Z945 20),Z4240,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1867,Z5038,Z1867,Z1867⟩,⟨(R u113 Z2551 113),(R Z6026 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3305,Z7041,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3578,Z7674,(R u65 Z116 65)⟩,⟨(R u87 Z1229 87),Z4596,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2079,(R (R Z5458 u22 22) u29 29),Z2079,Z2079⟩,⟨Z2781,Z6430,Z2781,Z2781⟩⟩,⟨⟨(R u80 Z388 80),Z3818,Z7834,(R u80 Z388 80)⟩,⟨Z1420,(R Z4839 u8 8),Z1420,Z1420⟩,⟨(R u107 Z2240 107),Z5696,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u49 Z2895 49),Z6624,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4026 u8 8),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z4935,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5792,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3093,Z6863,Z3093,Z3093⟩⟩,⟨⟨(R u20 Z999 20),(R Z4360 u22 22),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1888,(R Z5213 u22 22),Z1888,Z1888⟩,⟨(R u113 Z2605 113),(R Z6078 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3321,Z7190,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z176,Z3633,Z7742,Z176⟩,⟨(R u90 Z1284 90),Z4668,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2095,(R Z5479 u22 22),Z2095,Z2095⟩,⟨Z2819,Z6468,Z2819,Z2819⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3858,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1458,(R (R Z4856 u8 8) u29 29),Z1458,Z1458⟩,⟨(R u107 Z2272 107),(R Z5718 u29 29),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z2971 u26 26),(R Z6698 u64 64),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4074,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1771,Z4997,Z1771,Z1771⟩,⟨(R u49 Z2496 49),Z5845,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u109 Z3137 109),(R Z6953 u70 70),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R Z1068 u23 23) u29 29),Z4495,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z1955,(R Z5258 u29 29),Z1955,Z1955⟩,⟨Z2665,Z6152,Z2665,Z2665⟩,⟨Z3382,Z7432,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,(R Z7530 u64 64),(R u65 Z27 65)⟩,⟨(R u87 Z1176 87),(R Z4532 u29 29),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2006,Z5280,Z2006,Z2006⟩,⟨(R u113 Z2718 113),Z6350,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z3713,(R Z7779 u94 94),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z4746 u8 8),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2179,(R Z5658 u29 29),Z2179,Z2179⟩,⟨(R Z2866 u64 64),Z6544,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u43 Z530 43),(R Z3895 u8 8),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1599,(R Z4879 u8 8),Z1599,Z1599⟩,⟨(R u109 Z2317 109),(R Z5748 u29 29),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u43 Z3009 43),Z6790,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4207,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1833,Z5022,Z1833,Z1833⟩,⟨(R u49 Z2523 49),Z5990,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3209 u94 94),(R (R Z7005 u70 70) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3525,(R Z7632 u64 64),(R u65 Z63 65)⟩,⟨(R u87 Z1192 87),Z4566,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2052,Z5308,Z2052,Z2052⟩,⟨Z2764,Z6396,Z2764,Z2764⟩⟩,⟨⟨(R u87 Z340 87),Z3765,(R Z7807 u64 64),(R u87 Z340 87)⟩,⟨Z1395,(R (R Z4801 u8 8) u22 22),Z1395,Z1395⟩,⟨(R u107 Z2227 107),Z5677,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2882,(R Z6578 u94 94),Z2882,Z2882⟩⟩,⟨⟨(R Z588 u16 16),(R Z4009 u8 8),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z4899 u8 8),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u45 Z2337 45),Z5774,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3075 u64 64),Z6833,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u87 Z981 87),(R Z4330 u22 22),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1875,Z5043,Z1875,Z1875⟩,⟨(R u113 Z2555 113),(R Z6048 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3309,Z7111,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3602,Z7678,(R u65 Z126 65)⟩,⟨(R u87 Z1236 87),Z4608,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2083,(R Z5464 u22 22),Z2083,Z2083⟩,⟨Z2785,Z6438,Z2785,Z2785⟩⟩,⟨⟨Z398,Z3826,(R Z7841 u64 64),Z398⟩,⟨(R u20 Z1430 20),(R Z4843 u8 8),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u43 Z2244 43),Z5702,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2934 113),Z6638,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4032 u8 8),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z4957 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2457 u16 16) u47 47),Z5798,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3098,Z6871,Z3098,Z3098⟩⟩,⟨⟨(R u20 Z1003 20),(R Z4470 u29 29),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u45 Z1898 45),(R Z5218 u22 22),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2617 113),(R Z6094 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3325,(R Z7261 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3641,Z7746,(R Z188 u84 84)⟩,⟨Z1293,Z4696,Z1293,Z1293⟩,⟨Z2099,(R Z5484 u22 22),Z2099,Z2099⟩,⟨(R u87 Z2832 87),Z6478,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3863,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1510,(R Z4861 u8 8),Z1510,Z1510⟩,⟨(R u107 Z2277 107),(R Z5722 u29 29),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u90 Z2976 90),(R Z6712 u64 64),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z776,(R Z4079 u29 29),Z776,Z776⟩,⟨Z1778,(R Z5002 u29 29),Z1778,Z1778⟩,⟨(R u49 Z2505 49),Z5857,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 Z3151 109),(R Z6971 u70 70),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1076,Z4501,Z1076,Z1076⟩,⟨Z1964,(R Z5262 u29 29),Z1964,Z1964⟩,⟨Z2675,Z6188,Z2675,Z2675⟩,⟨Z3412,(R Z7457 u94 94),Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37345 ok37345)
