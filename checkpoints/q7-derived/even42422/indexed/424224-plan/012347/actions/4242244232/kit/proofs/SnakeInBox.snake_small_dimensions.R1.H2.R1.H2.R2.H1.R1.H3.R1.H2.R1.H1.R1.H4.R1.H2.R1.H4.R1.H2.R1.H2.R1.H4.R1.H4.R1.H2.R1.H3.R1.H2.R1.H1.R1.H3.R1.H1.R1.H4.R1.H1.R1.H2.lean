import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s26204 : Store4 := (node (node (node (node (node (node (lf 5639) (lf 32263430172) (lf 5639) (lf 5639)) (node (lf 18979) (lf 14522669618212) (lf 18979) (lf 18979)) (node (lf 15696546595972) (lf 7330603494040612) (lf 15696546595972) (lf 15696546595972)) (lf 6489413298765219880)) (node (node (lf 27022144137) (lf 7259544870211600) (lf 27022144137) (lf 27022144137)) (node (lf 7931188747) (lf 7331286930716680) (lf 7931188747) (lf 7931188747)) (node (lf 14321487285390) (lf 7331842055243824) (lf 14321487285390) (lf 14321487285390)) (lf 32409232049)) (node (node (lf 10884489737) (lf 26885001246) (lf 10884489737) (lf 10884489737)) (node (lf 10699422554935312) (lf 6909074999375884) (lf 10699422554935312) (lf 10699422554935312)) (lf 36375) (lf 206089)) (node (node (lf 78361) (lf 52467784) (lf 78361) (lf 78361)) (node (lf 31748649) (lf 15962810118164) (lf 31748649) (lf 31748649)) (lf 48719) (lf 221517))) (node (node (node (lf 6836920372497540) (lf 26217584684) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 15691169481860) (lf 32804497464) (lf 15691169481860) (lf 15691169481860)) (node (lf 14114132489) (lf 6274935152992294) (lf 14114132489) (lf 14114132489)) (lf 33481396905)) (node (node (lf 53302923) (lf 33323806736) (lf 53302923) (lf 53302923)) (node (lf 6051088909) (lf 6624851241478156) (lf 6051088909) (lf 6051088909)) (node (lf 15187876425) (lf 16792815695928) (lf 15187876425) (lf 15187876425)) (lf 65399525)) (node (node (lf 23794621065) (lf 44079144) (lf 23794621065) (lf 23794621065)) (node (lf 32664020627) (lf 6625951021549582) (lf 32664020627) (lf 32664020627)) (lf 23374409) (lf 212253)) (node (node (lf 14864921996424) (lf 32267886676) (lf 14864921996424) (lf 14864921996424)) (node (lf 25685227163) (lf 12941583743014) (lf 25685227163) (lf 25685227163)) (lf 124645) (lf 221527))) (node (node (node (lf 6907426824589445) (lf 54085198) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 6587436553) (lf 6906325683415048) (lf 6587436553) (lf 6587436553)) (node (lf 7614145052117128) (lf 6626779413372970) (lf 7614145052117128) (lf 7614145052117128)) (lf 120493)) (node (node (lf 23122482308) (lf 24467500056) (lf 23122482308) (lf 23122482308)) (node (lf 46488205) (lf 7329638200133644) (lf 46488205) (lf 46488205)) (node (lf 30253879953) (lf 8600956045414468) (lf 30253879953) (lf 30253879953)) (lf 127609)) (node (node (lf 39660179) (lf 28499290156) (lf 39660179) (lf 39660179)) (node (lf 16020005) (lf 21513662484) (lf 16020005) (lf 16020005)) (lf 65385161) (lf 207143)) (node (node (lf 9996488740972556) (lf 7895895551027278) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 16013853) (lf 14318926078012) (lf 16013853) (lf 16013853)) (lf 27576869) (lf 205711))) (node (node (node (lf 9804452357) (lf 27700010060) (lf 9804452357) (lf 9804452357)) (node (lf 22726658697) (lf 8174200038640648) (lf 22726658697) (lf 22726658697)) (node (lf 11687544482993164) (lf 8597928898754602) (lf 11687544482993164) (lf 11687544482993164)) (lf 62770895)) (node (node (lf 10877042234502) (lf 52465692) (lf 10877042234502) (lf 10877042234502)) (node (lf 14910510631) (lf 6626775386841100) (lf 14910510631) (lf 14910510631)) (lf 6128983214411523140) (lf 64338621)) (node (node (lf 14588969297028) (lf 16522768597038) (lf 14588969297028) (lf 14588969297028)) (node (lf 5588619561984091158) (lf 6274520420209684) (lf 5588619561984091158) (lf 5588619561984091158)) (lf 113307) (lf 219447)) (node (node (lf 25677872783) (lf 16795909023756) (lf 25677872783) (lf 25677872783)) (node (lf 102083) (lf 11704337454116) (lf 102083) (lf 102083)) (lf 62771943) (lf 11566787350544)))) (node (node (node (node (lf 75397) (lf 13770109259806) (lf 75397) (lf 75397)) (node (lf 84643) (lf 14525085546532) (lf 84643) (lf 84643)) (node (lf 19172871) (lf 14315683868708) (lf 19172871) (lf 19172871)) (lf 33483510503)) (node (node (lf 7048439728771718) (lf 37772304) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 25144153739) (lf 7331836686534664) (lf 25144153739) (lf 25144153739)) (node (lf 107089) (lf 12943168139314) (lf 107089) (lf 107089)) (lf 32407659185)) (node (node (lf 9575653213214728) (lf 30106239006) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 10703752284622864) (lf 8597924872222732) (lf 10703752284622864) (lf 10703752284622864)) (lf 111303) (lf 211217)) (node (node (lf 9857674860046344) (lf 32264740936) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 95803) (lf 8597925945964564) (lf 95803) (lf 95803)) (lf 12391577405141072) (lf 216399))) (node (node (node (lf 9705989) (lf 51157038) (lf 9705989) (lf 9705989)) (node (lf 31052353159) (lf 15970863195728) (lf 31052353159) (lf 31052353159)) (node (lf 5912387943877871624) (lf 8597103728156710) (lf 5912387943877871624) (lf 5912387943877871624)) (lf 8741766846058664)) (node (node (lf 3896777221) (lf 8458012553416720) (lf 3896777221) (lf 3896777221)) (node (lf 8200149517) (lf 11703822603276) (lf 8200149517) (lf 8200149517)) (node (lf 15187876369) (lf 16795500060728) (lf 15187876369) (lf 15187876369)) (lf 126583)) (node (node (lf 28097979021) (lf 32256352296) (lf 28097979021) (lf 28097979021)) (node (lf 16655124874386) (lf 6626363338413070) (lf 16655124874386) (lf 16655124874386)) (lf 31769177) (lf 210207)) (node (node (lf 7616019) (lf 33348972656) (lf 7616019) (lf 7616019)) (node (lf 25684698795) (lf 14316510158890) (lf 25684698795) (lf 25684698795)) (lf 124647) (lf 211297))) (node (node (node (lf 10231303) (lf 58769443) (lf 10231303) (lf 10231303)) (node (lf 14103629321) (lf 14315161690120) (lf 14103629321) (lf 14103629321)) (node (lf 8177645701662856) (lf 8597104265027626) (lf 8177645701662856) (lf 8177645701662856)) (lf 117421)) (node (node (lf 10607664647) (lf 27688737816) (lf 10607664647) (lf 10607664647)) (node (lf 6626779844921484) (lf 6626088192068620) (lf 6626779844921484) (lf 6626779844921484)) (lf 15421268398224) (lf 31779385)) (node (node (lf 47003283) (lf 47737902) (lf 47003283) (lf 47003283)) (node (lf 30700069) (lf 5992633124538388) (lf 30700069) (lf 30700069)) (lf 48733) (lf 210223)) (node (node (lf 5119330265992800268) (lf 14525078206472) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 97855) (lf 14319999819844) (lf 97855) (lf 97855)) (lf 61196997) (lf 218023))) (node (node (node (lf 9808654857) (lf 15421668114516) (lf 9808654857) (lf 9808654857)) (node (lf 31317118601) (lf 7330049980126216) (lf 31317118601) (lf 31317118601)) (node (lf 6020685853485732934) (lf 8389846321647658) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 15195755057)) (node (node (lf 14177456430726) (lf 58769436) (lf 14177456430726) (lf 14177456430726)) (node (lf 8468057615) (lf 8597100238495756) (lf 8468057615) (lf 8468057615)) (lf 32941386389) (lf 126190)) (node (node (lf 8139287) (lf 27696602166) (lf 8139287) (lf 8139287)) (node (lf 25683650199) (lf 6274932737073172) (lf 25683650199) (lf 25683650199)) (lf 29583053978) (lf 198973)) (node (node (lf 13078217176214) (lf 28361959444) (lf 13078217176214) (lf 13078217176214)) (node (lf 10353936901) (lf 8385584908751908) (lf 10353936901) (lf 10353936901)) (lf 64872167) (lf 26210244624)))) (node (node (node (node (lf 75399) (lf 22591331368) (lf 75399) (lf 75399)) (node (lf 84517) (lf 28364533802) (lf 84517) (lf 84517)) (node (lf 8106588688450694) (lf 7331290688813092) (lf 8106588688450694) (lf 8106588688450694)) (lf 31333388969)) (node (node (lf 37558923) (lf 24465402896) (lf 37558923) (lf 37558923)) (node (lf 16103487915146) (lf 11014211902476) (lf 16103487915146) (lf 16103487915146)) (node (lf 10892384785) (lf 16791473516594) (lf 10892384785) (lf 10892384785)) (lf 64349875)) (node (node (lf 28089589389) (lf 44063784) (lf 28089589389) (lf 28089589389)) (node (lf 23801712784) (lf 8600948529221644) (lf 23801712784) (lf 23801712784)) (lf 126675) (lf 220435)) (node (node (lf 9857679021582344) (lf 58769484) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 16524801579) (lf 11704364717092) (lf 16524801579) (lf 16524801579)) (lf 15491466895520) (lf 212309))) (node (node (node (lf 43324037) (lf 51213370) (lf 43324037) (lf 43324037)) (node (lf 8104935117636742) (lf 6202088480577544) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 31325523593) (lf 6697972254930982) (lf 31325523593) (lf 31325523593)) (lf 29152811)) (node (node (lf 10342373893) (lf 17061789079568) (lf 10342373893) (lf 10342373893)) (node (lf 25412589221) (lf 14315162738700) (lf 25412589221) (lf 25412589221)) (node (lf 15192072721) (lf 7331843665856572) (lf 15192072721) (lf 15192072721)) (lf 127735)) (node (node (lf 28097987217) (lf 8458840408369192) (lf 28097987217) (lf 28097987217)) (node (lf 14968341) (lf 6697969033705486) (lf 14968341) (lf 14968341)) (lf 31765017) (lf 218399)) (node (node (lf 41760403) (lf 7895482428857416) (lf 41760403) (lf 41760403)) (node (lf 13081982624922) (lf 12943194355762) (lf 13081982624922) (lf 13081982624922)) (lf 120483) (lf 220075))) (node (node (node (lf 39657095) (lf 62998128) (lf 39657095) (lf 39657095)) (node (lf 7661177353) (lf 6274106492733448) (lf 7661177353) (lf 7661177353)) (node (lf 61710027) (lf 13491852308522) (lf 61710027) (lf 61710027)) (lf 15195754063)) (node (node (lf 10615537167) (lf 33325903896) (lf 10615537167) (lf 10615537167)) (node (lf 14911036971) (lf 6626363069977612) (lf 14911036971) (lf 14911036971)) (lf 43603) (lf 17144231350488)) (node (node (lf 11416121877) (lf 54041646) (lf 11416121877) (lf 11416121877)) (node (lf 30702101) (lf 6625951826855956) (lf 30702101) (lf 30702101)) (lf 42571) (lf 203057)) (node (node (lf 10069198377858070) (lf 14521858017292) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 8470158879) (lf 16798732839016) (lf 8470158879) (lf 8470158879)) (lf 117413) (lf 213369))) (node (node (node (lf 27015844487) (lf 37763088) (lf 27015844487) (lf 27015844487)) (node (lf 31319216777) (lf 7330462296989704) (lf 31319216777) (lf 31319216777)) (node (lf 6020685853350202382) (lf 12942899703856) (lf 6020685853350202382) (lf 6020685853350202382)) (lf 29676113)) (node (node (lf 6581132813) (lf 28476217372) (lf 6581132813) (lf 6581132813)) (node (lf 5444222897855679502) (lf 8597237677450252) (lf 5444222897855679502) (lf 5444222897855679502)) (lf 8600134121530516) (lf 64609470)) (node (node (lf 41759383) (lf 33333768246) (lf 41759383) (lf 41759383)) (node (lf 16930540702870) (lf 12251945788436) (lf 16930540702870) (lf 16930540702870)) (lf 25475613) (lf 209221)) (node (node (lf 21650813585) (lf 28358766612) (lf 21650813585) (lf 21650813585)) (node (lf 5840188786643076100) (lf 6626778608066596) (lf 5840188786643076100) (lf 5840188786643076100)) (lf 60657319) (lf 26213891100)))) (node (node (node (node (lf 83595) (lf 45111331) (lf 83595) (lf 83595)) (node (lf 11842341913732) (lf 14525088692272) (lf 11842341913732) (lf 11842341913732)) (node (lf 14112034313) (lf 8599302482993188) (lf 14112034313) (lf 14112034313)) (lf 31332864681)) (node (node (lf 40705675) (lf 27686640656) (lf 40705675) (lf 40705675)) (node (lf 6588487205) (lf 6624438924614668) (lf 6588487205) (lf 6588487205)) (node (lf 15192072783) (lf 8600953629495346) (lf 15192072783) (lf 15192072783)) (lf 16271067733)) (node (node (lf 23798817423) (lf 15415736556584) (lf 23798817423) (lf 23798817423)) (node (lf 16516476129424) (lf 12116139991054) (lf 16516476129424) (lf 16516476129424)) (lf 126615) (lf 217369)) (node (node (lf 11015690987656) (lf 30118821966) (lf 11015690987656) (lf 11015690987656)) (node (lf 5660817894048293930) (lf 14315704852516) (lf 5660817894048293930) (lf 5660817894048293930)) (lf 52837) (lf 221525))) (node (node (node (lf 51714693) (lf 52512328) (lf 51714693) (lf 51714693)) (node (lf 7661178405) (lf 7327988395808776) (lf 7661178405) (lf 7661178405)) (node (lf 31329723081) (lf 8386822127777830) (lf 31329723081) (lf 31329723081)) (lf 62772939)) (node (node (lf 11839114384516) (lf 21246262296) (lf 11839114384516) (lf 11839114384516)) (node (lf 25413638821) (lf 6274107029604364) (lf 25413638821) (lf 25413638821)) (node (lf 32405562063) (lf 8388199470112828) (lf 32405562063) (lf 32405562063)) (lf 64874167)) (node (node (lf 7330465535302796) (lf 25009615916) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 30702131) (lf 8386818906552334) (lf 30702131) (lf 30702131)) (lf 56994457) (lf 207141)) (node (node (lf 49100427) (lf 15420836846668) (lf 49100427) (lf 49100427)) (node (lf 96829) (lf 27959271480) (lf 96829) (lf 96829)) (lf 8530729332999330) (lf 199017))) (node (node (node (lf 52252295) (lf 26894702664) (lf 52252295) (lf 52252295)) (node (lf 14107828777) (lf 8174062599686152) (lf 14107828777) (lf 14107828777)) (node (lf 10891856397) (lf 6909079025907754) (lf 10891856397) (lf 10891856397)) (lf 63299307)) (node (node (lf 21378702983) (lf 45111324) (lf 21378702983) (lf 21378702983)) (node (lf 14914708015) (lf 8385581687526412) (lf 14914708015) (lf 14914708015)) (lf 124627) (lf 33484820696)) (node (node (lf 28628560517) (lf 65073198) (lf 28628560517) (lf 28628560517)) (node (lf 93751) (lf 6274245542300692) (lf 93751) (lf 93751)) (lf 63003) (lf 220469)) (node (node (lf 21650814607) (lf 28356669452) (lf 21650814607) (lf 21650814607)) (node (lf 50163359) (lf 6626091413294116) (lf 50163359) (lf 50163359)) (lf 118375) (lf 199555))) (node (node (node (lf 27015844485) (lf 11564211523600) (lf 27015844485) (lf 27015844485)) (node (lf 15965644998792) (lf 14311925772296) (lf 15965644998792) (lf 15965644998792)) (node (lf 32132931215) (lf 7331292299425840) (lf 32132931215) (lf 32132931215)) (lf 63299305)) (node (node (lf 10884489743) (lf 41442334) (lf 10884489743) (lf 10884489743)) (node (lf 15179472425) (lf 14312462643212) (lf 15179472425) (lf 15179472425)) (lf 61017) (lf 206083)) (node (node (lf 41758343) (lf 28502960186) (lf 41758343) (lf 41758343)) (node (lf 7664849433) (lf 12939141607444) (lf 7664849433) (lf 7664849433)) (lf 59095765) (lf 216393)) (node (node (lf 21650550928) (lf 41985592) (lf 21650550928) (lf 21650550928)) (node (lf 15696547384002) (lf 8597103459721252) (lf 15696547384002) (lf 15696547384002)) (lf 16270021193) (lf 51157020))))) (node (node (node (node (node (lf 4650039322884967428) (lf 26213899294) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 20003) (lf 14523474927652) (lf 20003) (lf 20003)) (node (lf 101959) (lf 8597240898675748) (lf 101959) (lf 101959)) (lf 6489131342348980264)) (node (node (lf 5921439234722948) (lf 7892863572529168) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 14376787499) (lf 8175711867140104) (lf 14376787499) (lf 14376787499)) (node (lf 16383207117966) (lf 8176266991667248) (lf 16383207117966) (lf 16383207117966)) (lf 63296209)) (node (node (lf 9575649051678728) (lf 41457694) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 10703752285149224) (lf 7331287467587596) (lf 10703752285149224) (lf 10703752285149224)) (lf 60951) (lf 208137)) (node (node (lf 7656975881) (lf 27701320776) (lf 7656975881) (lf 7656975881)) (node (lf 31748633) (lf 16787446984724) (lf 31748633) (lf 31748633)) (lf 48671) (lf 210255))) (node (node (node (lf 3412485) (lf 83502) (lf 3412485) (lf 3412485)) (node (lf 7394316839) (lf 14526165583932) (lf 7394316839) (lf 7394316839)) (node (lf 5912387943877872708) (lf 12116922753062) (lf 5912387943877872708) (lf 5912387943877872708)) (lf 8742248285587656)) (node (node (lf 7118946179815563) (lf 13763242659856) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 8199099917) (lf 7328538688497676) (lf 8199099917) (lf 8199099917)) (node (lf 10891858449) (lf 14319978842168) (lf 10891858449) (lf 10891858449)) (lf 65399509)) (node (node (lf 28089588361) (lf 27692932136) (lf 28089588361) (lf 28089588361)) (node (lf 12806297306258) (lf 11426506755086) (lf 12806297306258) (lf 12806297306258)) (lf 31765077) (lf 215325)) (node (node (lf 14864921995400) (lf 33341632596) (lf 14864921995400) (lf 14864921995400)) (node (lf 25416263339) (lf 14315973287974) (lf 25416263339) (lf 25416263339)) (lf 117443) (lf 210267))) (node (node (node (lf 69127) (lf 54101582) (lf 69127) (lf 69127)) (node (lf 14105727527) (lf 7328538151626760) (lf 14105727527) (lf 14105727527)) (node (lf 8177095005538440) (lf 6908254392180778) (lf 8177095005538440) (lf 8177095005538440)) (lf 123621)) (node (node (lf 23123270276) (lf 25004373016) (lf 23123270276) (lf 23123270276)) (node (lf 49633957) (lf 8174063136557068) (lf 49633957) (lf 49633957)) (node (lf 32401363601) (lf 8389851421921360) (lf 32401363601) (lf 32401363601)) (lf 16271600185)) (node (node (lf 40708755) (lf 30109909036) (lf 40708755) (lf 40708755)) (node (lf 16019989) (lf 12940775290900) (lf 16019989) (lf 16019989)) (lf 56988313) (lf 208167)) (node (node (lf 9998687764228108) (lf 8459670142369870) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 21723557156892) (lf 15968193531964) (lf 21723557156892) (lf 21723557156892)) (lf 26511909) (lf 209263))) (node (node (node (lf 5509489161) (lf 28505319500) (lf 5509489161) (lf 5509489161)) (node (lf 31317118629) (lf 6204150064894984) (lf 31317118629) (lf 31317118629)) (node (lf 11687544482990092) (lf 7331841249937450) (lf 11687544482990092) (lf 11687544482990092)) (lf 16524813913294)) (node (node (lf 7258857692533894) (lf 38940) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 8468059663) (lf 6908250365648908) (lf 8468059663) (lf 8468059663)) (lf 6128138514200037396) (lf 113341)) (node (node (lf 28493292676) (lf 25012237366) (lf 28493292676) (lf 28493292676)) (node (lf 5588619561984085014) (lf 11702189970452) (lf 5588619561984085014) (lf 5588619561984085014)) (lf 108235) (lf 198969)) (node (node (lf 25677346447) (lf 14525079779342) (lf 25677346447) (lf 25677346447)) (node (lf 104131) (lf 6626366291203108) (lf 104131) (lf 104131)) (lf 64869095) (lf 42803216)))) (node (node (node (node (lf 83589) (lf 26213914654) (lf 83589) (lf 83589)) (node (lf 85667) (lf 14527769911332) (lf 85667) (lf 85667)) (node (lf 54366919) (lf 15964957601828) (lf 54366919) (lf 54366919)) (lf 32407670441)) (node (node (lf 7048439728771716) (lf 15412515331088) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 31590275755) (lf 8177086256685064) (lf 31590275755) (lf 31590275755)) (node (lf 10892384841) (lf 13492926050354) (lf 10892384841) (lf 10892384841)) (lf 16593398636720)) (node (node (lf 19499129481) (lf 32253730846) (lf 19499129481) (lf 19499129481)) (node (lf 23801975441) (lf 7331424906542092) (lf 23801975441) (lf 23801975441)) (lf 126681) (lf 213265)) (node (node (lf 9857679021583380) (lf 33338486856) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 8471737907) (lf 8176263233570836) (lf 8471737907) (lf 8471737907)) (lf 30257029793) (lf 218447))) (node (node (node (lf 18106885) (lf 47793718) (lf 18106885) (lf 18106885)) (node (lf 12529537205382) (lf 5005819820644360) (lf 12529537205382) (lf 12529537205382)) (node (lf 28104298181) (lf 12941557526566) (lf 28104298181) (lf 28104298181)) (lf 8742248285573288)) (node (node (lf 6047408653) (lf 14175560046608) (lf 6047408653) (lf 6047408653)) (node (lf 8199096845) (lf 12116139466764) (lf 8199096845) (lf 8199096845)) (node (lf 15192072777) (lf 7331431348993084) (lf 15192072777) (lf 15192072777)) (lf 31780407)) (node (node (lf 23798817417) (lf 33330098216) (lf 23798817417) (lf 23798817417)) (node (lf 8527424342803602) (lf 6626775655276558) (lf 8527424342803602) (lf 8527424342803602)) (lf 25473561) (lf 213279)) (node (node (lf 15481371) (lf 14183076239432) (lf 15481371) (lf 15481371)) (node (lf 25684694683) (lf 15965777612842) (lf 25684694683) (lf 25684694683)) (lf 118467) (lf 213345))) (node (node (node (lf 37556871) (lf 58803808) (lf 37556871) (lf 37556871)) (node (lf 7663276581) (lf 5851894024521736) (lf 7663276581) (lf 7663276581)) (node (lf 104011) (lf 12254898578474) (lf 104011) (lf 104011)) (lf 32273713324)) (node (node (lf 6316368399) (lf 28494047256) (lf 6316368399) (lf 6316368399)) (node (lf 6589011495) (lf 6204150601765900) (lf 6589011495) (lf 6589011495)) (lf 16520780026000) (lf 16271069753)) (node (node (lf 7400970914441363) (lf 48788526) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 30700053) (lf 6203739358644244) (lf 30700053) (lf 30700053)) (lf 47691) (lf 216367)) (node (node (lf 9998691925764108) (lf 14527762571272) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 8471211567) (lf 15970877886544) (lf 8471211567) (lf 8471211567)) (lf 61196965) (lf 203659))) (node (node (node (lf 4758337232222555140) (lf 16521179750484) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 23800924809) (lf 8174474916549640) (lf 23800924809) (lf 23800924809)) (node (lf 6020121941324106766) (lf 12255703884848) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 29679185)) (node (node (lf 14177456166022) (lf 62971932) (lf 14177456166022) (lf 14177456166022)) (node (lf 14914706983) (lf 12250872046604) (lf 14914706983) (lf 14914706983)) (lf 32939281045) (lf 126142)) (node (node (lf 14430743) (lf 28501911606) (lf 14430743) (lf 14430743)) (node (lf 25683644055) (lf 12114506833940) (lf 25683644055) (lf 25683644055)) (lf 113245) (lf 209815)) (node (node (lf 13078217176206) (lf 14521860114452) (lf 13078217176206) (lf 13078217176206)) (node (lf 13578310213) (lf 8596691142857764) (lf 13578310213) (lf 13578310213)) (lf 62770887) (lf 16518884679696)))) (node (node (node (node (lf 83591) (lf 44123688) (lf 83591) (lf 83591)) (node (lf 5263725831013024772) (lf 14525087119402) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 102985) (lf 8175715625236516) (lf 102985) (lf 102985)) (lf 33483510501)) (node (node (lf 40704651) (lf 25002275856) (lf 40704651) (lf 40704651)) (node (lf 8245948021818506) (lf 5780013988191244) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 13040393801) (lf 8597929972496434) (lf 13040393801) (lf 13040393801)) (lf 64874163)) (node (node (lf 21647138441) (lf 22568524840) (lf 21647138441) (lf 21647138441)) (node (lf 32258742440) (lf 6202639041701902) (lf 32258742440) (lf 32258742440)) (lf 108183) (lf 211225)) (node (node (lf 21649239701) (lf 62971980) (lf 21649239701) (lf 21649239701)) (node (lf 8471209515) (lf 12254120535076) (lf 8471209515) (lf 8471209515)) (lf 30256771232) (lf 214357))) (node (node (node (lf 51712645) (lf 13770116599866) (lf 51712645) (lf 51712645)) (node (lf 15829951136902) (lf 9638995040264) (lf 15829951136902) (lf 15829951136902)) (node (lf 31327621829) (lf 6909078489036838) (lf 31327621829) (lf 31327621829)) (lf 122603)) (node (node (lf 10346576397) (lf 8458424870280208) (lf 10346576397) (lf 10346576397)) (node (lf 45438629) (lf 15964430192652) (lf 45438629) (lf 45438629)) (node (lf 30253883081) (lf 8176268602279996) (lf 30253883081) (lf 30253883081)) (lf 65400551)) (node (node (lf 6203464102779016) (lf 8459665042096168) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 30700083) (lf 6909075267811342) (lf 30700083) (lf 30700083)) (lf 59093717) (lf 220447)) (node (node (lf 41760395) (lf 8458432386473032) (lf 41760395) (lf 41760395)) (node (lf 13081982620826) (lf 14317583900722) (lf 13081982620826) (lf 13081982620826)) (lf 124611) (lf 221537))) (node (node (node (lf 43851399) (lf 63014512) (lf 43851399) (lf 43851399)) (node (lf 14107824677) (lf 6625950216243208) (lf 14107824677) (lf 14107824677)) (node (lf 54367883) (lf 15965762908202) (lf 54367883) (lf 54367883)) (lf 15195741743)) (node (node (lf 4866635141830415366) (lf 7472851201331224) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 8468586023) (lf 6907838048785420) (lf 8468586023) (lf 8468586023)) (lf 42515) (lf 33484826856)) (node (node (lf 22295061) (lf 55617582) (lf 22295061) (lf 22295061)) (node (lf 30689813) (lf 7329639273875476) (lf 30689813) (lf 30689813)) (lf 42523) (lf 207153)) (node (node (lf 10069198377858062) (lf 14523468636172) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 25684700831) (lf 5992772710976548) (lf 25684700831) (lf 25684700831)) (lf 64342725) (lf 214393))) (node (node (node (lf 22722974343) (lf 17061789054992) (lf 22722974343) (lf 22722974343)) (node (lf 12117354301576) (lf 8174887233413128) (lf 12117354301576) (lf 12117354301576)) (node (lf 32132931275) (lf 15966568214576) (lf 32132931275) (lf 32132931275)) (lf 29676081)) (node (node (lf 10876100109) (lf 33317492764) (lf 10876100109) (lf 10876100109)) (node (lf 6589012497) (lf 12938067865612) (lf 6589012497) (lf 6589012497)) (lf 8600133718083732) (lf 31777377)) (node (node (lf 40185479) (lf 26892341306) (lf 40185479) (lf 40185479)) (node (lf 14970409) (lf 6626913899537428) (lf 14970409) (lf 14970409)) (lf 24422989) (lf 211273)) (node (node (lf 30241275545) (lf 14525081352212) (lf 30241275545) (lf 30241275545)) (node (lf 30791799493) (lf 6908253586874404) (lf 30791799493) (lf 30791799493)) (lf 8671741968485542) (lf 26217568284)))) (node (node (node (node (lf 99979) (lf 45172268) (lf 99979) (lf 99979)) (node (lf 15691170269858) (lf 28366630962) (lf 15691170269858) (lf 15691170269858)) (node (lf 14114132549) (lf 8600951750447140) (lf 14114132549) (lf 14114132549)) (lf 33483510473)) (node (node (lf 44899979) (lf 28491950096) (lf 44899979) (lf 44899979)) (node (lf 8200149547) (lf 5780426305054732) (lf 8200149547) (lf 8200149547)) (node (lf 13040393745) (lf 14318905096248) (lf 13040393745) (lf 13040393745)) (lf 31779413)) (node (node (lf 28093784719) (lf 24471694376) (lf 28093784719) (lf 28093784719)) (node (lf 91699) (lf 12940773718030) (lf 91699) (lf 91699)) (lf 16934037458070) (lf 218393)) (node (node (lf 7610840062175368) (lf 32266313806) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 5660817894048293914) (lf 15964972306468) (lf 5660817894048293914) (lf 5660817894048293914)) (lf 6381115388755739682) (lf 210263))) (node (node (node (lf 43330181) (lf 52528712) (lf 43330181) (lf 43330181)) (node (lf 5513169417) (lf 8172413332232200) (lf 5513169417) (lf 5513169417)) (node (lf 31327621769) (lf 8597928361883686) (lf 31327621769) (lf 31327621769)) (lf 62772907)) (node (node (lf 19364385924) (lf 22588444696) (lf 19364385924) (lf 19364385924)) (node (lf 23801973389) (lf 11288799365132) (lf 23801973389) (lf 23801973389)) (node (lf 30253883025) (lf 8389848737566780) (lf 30253883025) (lf 30253883025)) (lf 126695)) (node (node (lf 7330465535302792) (lf 26888671276) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 13388309) (lf 8389842563551246) (lf 13388309) (lf 13388309)) (lf 59093705) (lf 208165)) (node (node (lf 12803069781130) (lf 16520352668748) (lf 12803069781130) (lf 12803069781130)) (node (lf 16021037) (lf 31180509240) (lf 16021037) (lf 16021037)) (lf 117349) (lf 202089))) (node (node (node (lf 6977933276680327) (lf 14183106911304) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 14105727497) (lf 6203875186985992) (lf 14105727497) (lf 14105727497)) (node (lf 11687544482993220) (lf 7331291494119466) (lf 11687544482993220) (lf 11687544482993220)) (lf 63299303)) (node (node (lf 27821153927) (lf 23580) (lf 27821153927) (lf 27821153927)) (node (lf 14911036943) (lf 8596687921632268) (lf 14911036943) (lf 14911036943)) (lf 108179) (lf 33484296408)) (node (node (lf 20440228996) (lf 16519547359278) (lf 20440228996) (lf 20440228996)) (node (lf 15988453943) (lf 11427312061460) (lf 15988453943) (lf 15988453943)) (lf 6237280849675981850) (lf 210231)) (node (node (lf 25677872795) (lf 14525079255052) (lf 25677872795) (lf 25677872795)) (node (lf 25684438174) (lf 8174203796737060) (lf 25684438174) (lf 25684438174)) (lf 29151847) (lf 201607))) (node (node (node (lf 22722978441) (lf 22586347536) (lf 22722978441) (lf 22722978441)) (node (lf 15966585310344) (lf 15961199505416) (lf 15966585310344) (lf 15966585310344)) (node (lf 32132404879) (lf 8175717235849264) (lf 32132404879) (lf 32132404879)) (lf 63299281)) (node (node (lf 6581131785) (lf 24469072926) (lf 6581131785) (lf 6581131785)) (node (lf 15179472401) (lf 15961736376332) (lf 15179472401) (lf 15179472401)) (lf 45591) (lf 220075)) (node (node (lf 48053911) (lf 30113579066) (lf 48053911) (lf 48053911)) (node (lf 16255315497) (lf 13076581085204) (lf 16255315497) (lf 16255315497)) (lf 115421) (lf 211277)) (node (node (lf 30107057304) (lf 55394360) (lf 30107057304) (lf 30107057304)) (node (lf 14595424355460) (lf 12254093272100) (lf 14595424355460) (lf 14595424355460)) (lf 16270021161) (lf 28496930844))))) (node (node (node (node (node (lf 69253) (lf 42810398) (lf 69253) (lf 69253)) (node (lf 22051) (lf 14523743364132) (lf 22051) (lf 22051)) (node (lf 20746823) (lf 12941289091108) (lf 20746823) (lf 20746823)) (lf 6489413298765205544)) (node (node (lf 7047339141565572) (lf 8455813530144784) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 5370334616419582986) (lf 8386818101245960) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 16383207115918) (lf 8177091625394224) (lf 16383207115918) (lf 16383207115918)) (lf 63296177)) (node (node (lf 9575653213215756) (lf 27690310686) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 5480321169996402704) (lf 8175712404011020) (lf 5480321169996402704) (lf 5480321169996402704)) (lf 6165082517612825622) (lf 203021)) (node (node (lf 7656974857) (lf 28506630216) (lf 7656974857) (lf 7656974857)) (node (lf 16255308313) (lf 6909076073117716) (lf 16255308313) (lf 16255308313)) (lf 115297) (lf 213327))) (node (node (node (lf 9703941) (lf 99886) (lf 9703941) (lf 9703941)) (node (lf 5299825134215644166) (lf 15971287879740) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 5911824443228325896) (lf 6626778876502054) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 8742248285587624)) (node (node (lf 72205) (lf 7261743893483536) (lf 72205) (lf 72205)) (node (lf 8200149541) (lf 8595176093132812) (lf 8200149541) (lf 8200149541)) (node (lf 15192072781) (lf 16793889441848) (lf 15192072781) (lf 15192072781)) (lf 64342741)) (node (node (lf 23798817421) (lf 28498241576) (lf 23798817421) (lf 23798817421)) (node (lf 16655125669538) (lf 6626088460504078) (lf 16655125669538) (lf 16655125669538)) (lf 23374361) (lf 217373)) (node (node (lf 79387) (lf 32271032416) (lf 79387) (lf 79387)) (node (lf 25416263323) (lf 12117486886954) (lf 25416263323) (lf 25416263323)) (lf 117411) (lf 212315))) (node (node (node (lf 3936775) (lf 55658068) (lf 3936775) (lf 3936775)) (node (lf 7661178377) (lf 12116138418184) (lf 7661178377) (lf 7661178377)) (node (lf 8177644761352328) (lf 7330466860392490) (lf 8177644761352328) (lf 8177644761352328)) (lf 63294125)) (node (node (lf 73231) (lf 26883428376) (lf 73231) (lf 73231)) (node (lf 45435533) (lf 8385169370662924) (lf 45435533) (lf 45435533)) (lf 32405562001) (lf 31780409)) (node (node (lf 47000211) (lf 32257400876) (lf 47000211) (lf 47000211)) (node (lf 30702137) (lf 14315164835860) (lf 30702137) (lf 30702137)) (lf 65385113) (lf 197931)) (node (node (lf 9998691925767188) (lf 8742247048732768) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 49641133) (lf 16380510395452) (lf 49641133) (lf 49641133)) (lf 119525) (lf 211313))) (node (node (node (lf 9804456457) (lf 32255041612) (lf 9804456457) (lf 9804456457)) (node (lf 23800925833) (lf 6626362533106696) (lf 23800925833) (lf 23800925833)) (node (lf 106063) (lf 8176266186360874) (lf 106063) (lf 106063)) (lf 123505)) (node (node (lf 14175577117830) (lf 54041628) (lf 14175577117830) (lf 14175577117830)) (node (lf 14914706987) (lf 8174887770284044) (lf 14914706987) (lf 14914706987)) (lf 6128983214411523092) (lf 64075964)) (node (node (lf 28494080644) (lf 26891292726) (lf 28494080644) (lf 28494080644)) (node (lf 5588619561848556566) (lf 6626364143719444) (lf 5588619561848556566) (lf 5588619561848556566)) (lf 108187) (lf 210235)) (node (node (lf 25677344399) (lf 15962004825614) (lf 25677344399) (lf 25677344399)) (node (lf 100933) (lf 7330053738222628) (lf 100933) (lf 100933)) (lf 61198023) (lf 51191824)))) (node (node (node (node (lf 99973) (lf 14594742986782) (lf 99973) (lf 99973)) (node (lf 87715) (lf 16795915315236) (lf 87715) (lf 87715)) (node (lf 60658375) (lf 16789594468388) (lf 60658375) (lf 60658375)) (lf 33481412297)) (node (node (lf 3938827) (lf 16512031153168) (lf 3938827) (lf 3938827)) (node (lf 12804953031818) (lf 8388192490790920) (lf 12804953031818) (lf 12804953031818)) (node (lf 13040393805) (lf 14317562916914) (lf 13040393805) (lf 13040393805)) (lf 124531)) (node (node (lf 21647138445) (lf 33327476766) (lf 21647138445) (lf 21647138445)) (node (lf 32392960657) (lf 7331837223405580) (lf 32392960657) (lf 32392960657)) (lf 111255) (lf 216337)) (node (node (lf 5047131659050690568) (lf 54041676) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8202774059) (lf 8177087867297812) (lf 8202774059) (lf 8202774059)) (lf 30255981217) (lf 221519))) (node (node (node (lf 37032581) (lf 51211318) (lf 37032581) (lf 37032581)) (node (lf 15829951401634) (lf 11013942417416) (lf 15829951401634) (lf 15829951401634)) (node (lf 31325523653) (lf 14315952304166) (lf 31325523653) (lf 31325523653)) (lf 8742248285049000)) (node (node (lf 10342375949) (lf 15412515346448) (lf 10342375949) (lf 10342375949)) (node (lf 23801976461) (lf 21511565324) (lf 23801976461) (lf 23801976461)) (node (lf 13040390673) (lf 8175856285416508) (lf 13040390673) (lf 13040390673)) (lf 13167217500277814)) (node (node (lf 28093784713) (lf 8458015774642216) (lf 28093784713) (lf 28093784713)) (node (lf 16020019) (lf 12938336301070) (lf 16020019) (lf 16020019)) (lf 31765065) (lf 215327)) (node (node (lf 8140307) (lf 15420031539272) (lf 8140307) (lf 8140307)) (node (lf 25145726619) (lf 12942925920304) (lf 25145726619) (lf 25145726619)) (lf 124651) (lf 215393))) (node (node (node (lf 39654023) (lf 58769475) (lf 39654023) (lf 39654023)) (node (lf 6587435529) (lf 5992631513925640) (lf 6587435529) (lf 6587435529)) (node (lf 20748875) (lf 8597241703982122) (lf 20748875) (lf 20748875)) (lf 122479)) (node (node (lf 10611335695) (lf 30104666136) (lf 10611335695) (lf 10611335695)) (node (lf 8468586027) (lf 6274519346467852) (lf 8468586027) (lf 8468586027)) (lf 16522794081424) (lf 31773241)) (node (node (lf 76309) (lf 52465710) (lf 76309) (lf 76309)) (node (lf 16009749) (lf 6274108103346196) (lf 16009749) (lf 16009749)) (lf 63069) (lf 198961)) (node (node (lf 81439) (lf 14519710525452) (lf 81439) (lf 81439)) (node (lf 8471211551) (lf 16795511613520) (lf 8471211551) (lf 8471211551)) (lf 125669) (lf 205175))) (node (node (node (lf 20573393543) (lf 16522790363232) (lf 20573393543) (lf 20573393543)) (node (lf 31319216805) (lf 6626774849970184) (lf 31319216805) (lf 31319216805)) (node (lf 6020685853485732878) (lf 6626917657633840) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 29679153)) (node (node (lf 74257) (lf 65073180) (lf 74257) (lf 74257)) (node (lf 14910508559) (lf 6626912825795596) (lf 14910508559) (lf 14910508559)) (lf 8600134121530564) (lf 122046)) (node (node (lf 14433815) (lf 30112530486) (lf 14433815) (lf 14433815)) (node (lf 33201942183) (lf 6626776460582932) (lf 33201942183) (lf 33201942183)) (lf 25475669) (lf 222127)) (node (node (lf 13078217174158) (lf 14522665423892) (lf 13078217174158) (lf 13078217174158)) (node (lf 11427678725) (lf 6274934884556836) (lf 11427678725) (lf 11427678725)) (lf 62770855) (lf 42807320)))) (node (node (node (node (lf 99975) (lf 51204136) (lf 99975) (lf 99975)) (node (lf 23264053893) (lf 15965762922026) (lf 23264053893) (lf 23264053893)) (node (lf 14112034373) (lf 8386821859342372) (lf 14112034373) (lf 14112034373)) (lf 32407669449)) (node (node (lf 44898955) (lf 26881331216) (lf 44898955) (lf 44898955)) (node (lf 16105366963338) (lf 5991120222297100) (lf 16105366963338) (lf 16105366963338)) (node (lf 15187877449) (lf 8176267260102706) (lf 15187877449) (lf 15187877449)) (lf 16937804211378)) (node (node (lf 23794622089) (lf 14178781256744) (lf 23794622089) (lf 23794622089)) (node (lf 32258742416) (lf 6273007786403854) (lf 32258742416) (lf 32258742416)) (lf 126663) (lf 213273)) (node (node (lf 20574972553) (lf 65073228) (lf 20574972553) (lf 20574972553)) (node (lf 16525325875) (lf 22053679140) (lf 16525325875) (lf 16525325875)) (lf 30256767136) (lf 217429))) (node (node (node (lf 39131781) (lf 26221254714) (lf 39131781) (lf 39131781)) (node (lf 86569) (lf 6624300948789256) (lf 86569) (lf 86569)) (node (lf 28104297097) (lf 7331290957248550) (lf 28104297097) (lf 28104297097)) (lf 120523)) (node (node (lf 4830535838627795972) (lf 8459661820870672) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 49633963) (lf 5992632050796556) (lf 49633963) (lf 49633963)) (node (lf 32401366729) (lf 8387374836385852) (lf 32401366729) (lf 32401366729)) (lf 65400503)) (node (node (lf 7329364009621640) (lf 45112364) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 16016933) (lf 7331287736023054) (lf 16016933) (lf 16016933)) (lf 56994505) (lf 199973)) (node (node (lf 49102491) (lf 8458844703336520) (lf 49102491) (lf 49102491)) (node (lf 12944407090330) (lf 16791485081650) (lf 12944407090330) (lf 12944407090330)) (lf 124579) (lf 204131))) (node (node (node (lf 52240007) (lf 65095288) (lf 52240007) (lf 52240007)) (node (lf 14103628297) (lf 6907425195051016) (lf 14103628297) (lf 14103628297)) (node (lf 16108059722890) (lf 16790399774762) (lf 16108059722890) (lf 16108059722890)) (lf 12885191691914286)) (node (node (lf 21378702987) (lf 41434140) (lf 21378702987) (lf 21378702987)) (node (lf 6589009423) (lf 7330050516997132) (lf 6589009423) (lf 6589009423)) (lf 109267) (lf 33484826840)) (node (node (lf 22297109) (lf 58769454) (lf 22297109) (lf 22297109)) (node (lf 10844766130430996) (lf 8596276678510612) (lf 10844766130430996) (lf 10844766130430996)) (lf 63051) (lf 212277)) (node (node (lf 10069198377856014) (lf 14523737072652) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 50165431) (lf 6203878945082404) (lf 50165431) (lf 50165431)) (lf 64342693) (lf 215971))) (node (node (node (lf 20573393541) (lf 5921851526102032) (lf 20573393541) (lf 20573393541)) (node (lf 15966585310372) (lf 7330599735944200) (lf 15966585310372) (lf 15966585310372)) (node (lf 28105873039) (lf 16791205081136) (lf 28105873039) (lf 28105873039)) (lf 29663793)) (node (node (lf 6581132809) (lf 22590017566) (lf 6581132809) (lf 6581132809)) (node (lf 15179472429) (lf 13075507343372) (lf 15179472429) (lf 15179472429)) (lf 48729) (lf 199555)) (node (node (lf 48050839) (lf 48797754) (lf 48050839) (lf 48050839)) (node (lf 14970393) (lf 7330601346556948) (lf 14970393) (lf 14970393)) (lf 24422941) (lf 213321)) (node (node (lf 30241275537) (lf 14526155098132) (lf 30241275537) (lf 30241275537)) (node (lf 28641168005) (lf 7330466055086116) (lf 28641168005) (lf 28641168005)) (lf 119401) (lf 83484)))) (node (node (node (node (lf 83603) (lf 45123116) (lf 83603) (lf 83603)) (node (lf 8033879178167428) (lf 16795918985266) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 10890807817) (lf 6204154091426854) (lf 10890807817) (lf 10890807817)) (lf 33483510441)) (node (node (lf 53288587) (lf 30102568976) (lf 53288587) (lf 53288587)) (node (lf 6588487181) (lf 6273007517968396) (lf 6588487181) (lf 6588487181)) (node (lf 15187877393) (lf 15968178829368) (lf 15187877393) (lf 15187877393)) (lf 65399539)) (node (node (lf 28097979023) (lf 25008567336) (lf 28097979023) (lf 28097979023)) (node (lf 15494707) (lf 14315163262990) (lf 15494707) (lf 15494707)) (lf 111193) (lf 220441)) (node (node (lf 14864921996436) (lf 33340059726) (lf 14864921996436) (lf 14864921996436)) (node (lf 25685227187) (lf 16789606033444) (lf 25685227187) (lf 25685227187)) (lf 118501) (lf 214359))) (node (node (node (lf 51718789) (lf 83532) (lf 51718789) (lf 51718789)) (node (lf 14103629349) (lf 11014210853896) (lf 14103629349) (lf 14103629349)) (node (lf 31329718921) (lf 6274935689863210) (lf 31329718921) (lf 31329718921)) (lf 61707947)) (node (node (lf 11839114384516) (lf 23125317656) (lf 11839114384516) (lf 11839114384516)) (node (lf 46488229) (lf 6625950753114124) (lf 46488229) (lf 46488229)) (node (lf 32401366673) (lf 8600954971672636) (lf 32401366673) (lf 32401366673)) (lf 126647)) (node (node (lf 7330465535301768) (lf 45127724) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 30696997) (lf 11291507836948) (lf 30696997) (lf 30696997)) (lf 65389273) (lf 197927)) (node (node (lf 8194897421) (lf 16522768597068) (lf 8194897421) (lf 8194897421)) (node (lf 16021021) (lf 32791128120) (lf 16021021) (lf 16021021)) (lf 30724709) (lf 207209))) (node (node (node (lf 70153) (lf 14595423774792) (lf 70153) (lf 70153)) (node (lf 14107824649) (lf 6626087655197704) (lf 14107824649) (lf 14107824649)) (node (lf 5984022775292528652) (lf 8175716430542890) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 63299279)) (node (node (lf 27824824975) (lf 47737884) (lf 27824824975) (lf 27824824975)) (node (lf 8468059687) (lf 6274931663331340) (lf 8468059687) (lf 8468059687)) (lf 109141) (lf 125661)) (node (node (lf 14588969297028) (lf 32241653806) (lf 14588969297028) (lf 14588969297028)) (node (lf 5586648824694721558) (lf 6626089265810452) (lf 5586648824694721558) (lf 5586648824694721558)) (lf 113363) (lf 213303)) (node (node (lf 21650812559) (lf 14526153000972) (lf 21650812559) (lf 21650812559)) (node (lf 35395) (lf 6204153822991396) (lf 35395) (lf 35395)) (lf 27577895) (lf 213919))) (node (node (node (lf 27017945737) (lf 7048438636105744) (lf 27017945737) (lf 27017945737)) (node (lf 15966585309320) (lf 6697968228399112) (lf 15966585309320) (lf 15966585309320)) (node (lf 32132402831) (lf 8386823469955120) (lf 32132402831) (lf 32132402831)) (lf 63299249)) (node (node (lf 10876099081) (lf 25005945886) (lf 10876099081) (lf 10876099081)) (node (lf 15179471377) (lf 16786373242892) (lf 15179471377) (lf 15179471377)) (lf 61011) (lf 222127)) (node (node (lf 48049799) (lf 32261070906) (lf 48049799) (lf 48049799)) (node (lf 16255315481) (lf 13488899518484) (lf 16255315481) (lf 16255315481)) (lf 113365) (lf 212301)) (node (node (lf 30107057296) (lf 28369305660) (lf 30107057296) (lf 30107057296)) (node (lf 15694935983236) (lf 6626916047021092) (lf 15694935983236) (lf 15694935983236)) (lf 15194165801) (lf 28505319452))))) (node (node (node (node (node (lf 71301) (lf 51199006) (lf 71301) (lf 71301)) (node (lf 26147) (lf 28362960932) (lf 26147) (lf 26147)) (node (lf 27038279) (lf 13491047002148) (lf 27038279) (lf 27038279)) (lf 6489413298764681256)) (node (node (lf 7048439726935172) (lf 23123220496) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 5372023466279846922) (lf 7331424369671176) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 16383071587470) (lf 8389847126954032) (lf 16383071587470) (lf 16383071587470)) (lf 63283889)) (node (node (lf 9575653213215752) (lf 28495620126) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 10703752285147152) (lf 8386818638116876) (lf 10703752285147152) (lf 10703752285147152)) (lf 111315) (lf 206095)) (node (node (lf 9855475836790792) (lf 30117249096) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 10985778093510680) (lf 7331288541329428) (lf 10985778093510680) (lf 10985778093510680)) (lf 25473617) (lf 215375))) (node (node (node (lf 18092549) (lf 26894700590) (lf 18092549) (lf 18092549)) (node (lf 31052354215) (lf 16795921606716) (lf 31052354215) (lf 31052354215)) (node (lf 5912387943877872648) (lf 8174891259944998) (lf 5912387943877872648) (lf 5912387943877872648)) (lf 8460291869348008)) (node (node (lf 10342373899) (lf 7895062595801104) (lf 10342373899) (lf 10342373899)) (node (lf 6588484109) (lf 11291505739788) (lf 6588484109) (lf 6588484109)) (node (lf 13040392721) (lf 15970863194168) (lf 13040392721) (lf 13040392721)) (lf 17075377129684)) (node (node (lf 28093784717) (lf 30108860456) (lf 28093784717) (lf 28093784717)) (node (lf 16654588003474) (lf 6204150870201358) (lf 16654588003474) (lf 16654588003474)) (lf 25473609) (lf 220445)) (node (node (lf 8141339) (lf 33344778336) (lf 8141339) (lf 8141339)) (node (lf 25416259227) (lf 12942120613930) (lf 25416259227) (lf 25416259227)) (lf 120551) (lf 207763))) (node (node (node (lf 10228231) (lf 55674452) (lf 10228231) (lf 10228231)) (node (lf 14107824679) (lf 12940772145160) (lf 14107824679) (lf 14107824679)) (node (lf 8177645701663880) (lf 8174891796815914) (lf 8177645701663880) (lf 8177645701663880)) (lf 123565)) (node (node (lf 10607664651) (lf 39884824) (lf 10607664651) (lf 10607664651)) (node (lf 49633933) (lf 8596275604768780) (lf 49633933) (lf 49633933)) (lf 16522794081480) (lf 31779433)) (node (node (lf 47001235) (lf 33331146796) (lf 47001235) (lf 47001235)) (node (lf 14961173) (lf 16789066016788) (lf 14961173) (lf 14961173)) (lf 8741146621743256) (lf 199979)) (node (node (lf 9998691925767180) (lf 28361953288) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 49640620) (lf 16792827258940) (lf 49640620) (lf 49640620)) (lf 64344805) (lf 216433))) (node (node (node (lf 9808650761) (lf 32263430220) (lf 9808650761) (lf 9808650761)) (node (lf 31319216807) (lf 6907837511914504) (lf 31319216807) (lf 31319216807)) (node (lf 14919441935) (lf 8177090820087850) (lf 14919441935) (lf 14919441935)) (lf 29679209)) (node (node (lf 14177456430730) (lf 55617564) (lf 14177456430730) (lf 14177456430730)) (node (lf 14910510607) (lf 8385994004389900) (lf 14910510607) (lf 14910510607)) (lf 6128982939130169364) (lf 64872127)) (node (node (lf 77335) (lf 47749174) (lf 77335) (lf 77335)) (node (lf 25683650215) (lf 8596688995374100) (lf 25683650215) (lf 25683650215)) (lf 104091) (lf 212283)) (node (node (lf 11016497343630) (lf 15971275821070) (lf 11016497343630) (lf 11016497343630)) (node (lf 11428729413) (lf 8174478674646052) (lf 11428729413) (lf 11428729413)) (lf 61197991) (lf 13770105589776)))) (node (node (node (node (lf 71303) (lf 16518888349726) (lf 71303) (lf 71303)) (node (lf 91811) (lf 14525086070822) (lf 91811) (lf 91811)) (node (lf 52792967) (lf 6909078220601380) (lf 52792967) (lf 52792967)) (lf 33481412265)) (node (node (lf 11278859) (lf 17061789064208) (lf 11278859) (lf 11278859)) (node (lf 16105367230114) (lf 8599298724896776) (lf 16105367230114) (lf 16105367230114)) (node (lf 15187877453) (lf 15966836650034) (lf 15187877453) (lf 15187877453)) (lf 32304755)) (node (node (lf 23794622093) (lf 23129511976) (lf 23794622093) (lf 23794622093)) (node (lf 32392958609) (lf 8177086793555980) (lf 32392958609) (lf 32392958609)) (lf 108231) (lf 220433)) (node (node (lf 9857679021583368) (lf 55617612) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 8202769947) (lf 8599300335509524) (lf 8202769947) (lf 8202769947)) (lf 30256771280) (lf 211285))) (node (node (node (lf 39129733) (lf 48842298) (lf 39129733) (lf 39129733)) (node (lf 15828072088710) (lf 5990982246471688) (lf 15828072088710) (lf 15828072088710)) (node (lf 31327621831) (lf 15965226037286) (lf 31327621831) (lf 31327621831)) (lf 120427)) (node (node (lf 10346570253) (lf 16512031168528) (lf 10346570253) (lf 10346570253)) (node (lf 46488235) (lf 12940773193740) (lf 46488235) (lf 46488235)) (node (lf 15187874321) (lf 8386962519522364) (lf 15187874321) (lf 15187874321)) (lf 65400563)) (node (node (lf 28097979017) (lf 16515252394024) (lf 28097979017) (lf 28097979017)) (node (lf 14968357) (lf 15962004811790) (lf 14968357) (lf 14968357)) (lf 23368217) (lf 217375)) (node (node (lf 15482395) (lf 16519547361352) (lf 15482395) (lf 15482395)) (node (lf 13081982624938) (lf 23932727346) (lf 13081982624938) (lf 13081982624938)) (lf 120515) (lf 217441))) (node (node (node (lf 43848327) (lf 58820192) (lf 43848327) (lf 43848327)) (node (lf 14105727525) (lf 6203737748031496) (lf 14105727525) (lf 14105727525)) (node (lf 28088907) (lf 12942094397482) (lf 28088907) (lf 28088907)) (lf 15195756111)) (node (node (lf 10615529999) (lf 32252157976) (lf 10615529999) (lf 10615529999)) (node (lf 6589011471) (lf 11701116228620) (lf 6589011471) (lf 6589011471)) (lf 16522794078352) (lf 6777679273082794040)) (node (node (lf 7614997) (lf 38958) (lf 7614997) (lf 7614997)) (node (lf 30702117) (lf 11289873106964) (lf 30702117) (lf 30702117)) (lf 47643) (lf 201009)) (node (node (lf 10069194215795726) (lf 28361955340) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 8471207455) (lf 16386415975528) (lf 8471207455) (lf 8471207455)) (lf 117445) (lf 211321))) (node (node (node (lf 22720877191) (lf 20438855696) (lf 22720877191) (lf 22720877191)) (node (lf 31317117577) (lf 6908249828777992) (lf 31317117577) (lf 31317117577)) (node (lf 6020685853485730830) (lf 8597242509288496) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 15195742769)) (node (node (lf 2285640201) (lf 14183076237340) (lf 2285640201) (lf 2285640201)) (node (lf 5444222897855681550) (lf 8175025209238540) (lf 5444222897855681550) (lf 5444222897855681550)) (lf 7755433910044820) (lf 64609470)) (node (node (lf 40185491) (lf 32260022326) (lf 40185491) (lf 40185491)) (node (lf 16929599868054) (lf 8597101312237588) (lf 16929599868054) (lf 16929599868054)) (lf 25475661) (lf 198981)) (node (node (lf 13078081645710) (lf 14523739169812) (lf 13078081645710) (lf 13078081645710)) (node (lf 5839625836689654788) (lf 12116654317604) (lf 5839625836689654788) (lf 5839625836689654788)) (lf 64868007) (lf 51195928)))) (node (node (node (node (lf 75403) (lf 16518890971176) (lf 75403) (lf 75403)) (node (lf 30781297317) (lf 16795916888106) (lf 30781297317) (lf 30781297317)) (node (lf 9816541705) (lf 8597928093448228) (lf 9816541705) (lf 9816541705)) (lf 33481411241)) (node (node (lf 53287563) (lf 37787664) (lf 53287563) (lf 53287563)) (node (lf 88621) (lf 6202226456402956) (lf 88621) (lf 88621)) (node (lf 10892382737) (lf 8177091893829682) (lf 10892382737) (lf 10892382737)) (lf 125557)) (node (node (lf 28089589385) (lf 14591099690024) (lf 28089589385) (lf 28089589385)) (node (lf 32258740368) (lf 10189556164622) (lf 32258740368) (lf 32258740368)) (lf 102039) (lf 214297)) (node (node (lf 21649238665) (lf 28508203086) (lf 21649238665) (lf 21649238665)) (node (lf 5658706694147429402) (lf 12941315307556) (lf 5658706694147429402) (lf 5658706694147429402)) (lf 30255718560) (lf 218453))) (node (node (node (lf 43326085) (lf 16518895689786) (lf 43326085) (lf 43326085)) (node (lf 6587436581) (lf 6905775927597064) (lf 6587436581) (lf 6587436581)) (node (lf 31329718981) (lf 8175715893671974) (lf 31329718981) (lf 31329718981)) (lf 120491)) (node (node (lf 23257750149) (lf 39860248) (lf 23257750149) (lf 23257750149)) (node (lf 45438605) (lf 6203738284902412) (lf 45438605) (lf 45438605)) (node (lf 28105872017) (lf 8177093236006972) (lf 28105872017) (lf 28105872017)) (lf 126707)) (node (node (lf 7330463521249416) (lf 24472742956) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 16016917) (lf 8175712672446478) (lf 16016917) (lf 16016917)) (lf 65385173) (lf 202021)) (node (node (lf 49100435) (lf 8459669337063496) (lf 49100435) (lf 49100435)) (node (lf 13081846043802) (lf 25274906680) (lf 13081846043802) (lf 13081846043802)) (lf 100003) (lf 207203))) (node (node (node (lf 43855495) (lf 65111672) (lf 43855495) (lf 43855495)) (node (lf 7663276553) (lf 7329637663262728) (lf 7663276553) (lf 7663276553)) (node (lf 10354461197) (lf 6697972791801898) (lf 10354461197) (lf 10354461197)) (lf 12885122300288046)) (node (node (lf 27821153931) (lf 44060700) (lf 27821153931) (lf 27821153931)) (node (lf 14911036967) (lf 8174475453420556) (lf 14911036967) (lf 14911036967)) (lf 108227) (lf 17144231350488)) (node (node (lf 28628560531) (lf 62971950) (lf 28628560531) (lf 28628560531)) (node (lf 10844766130423828) (lf 6203876797598740) (lf 10844766130423828) (lf 10844766130423828)) (lf 38427) (lf 219445)) (node (node (lf 5155429569463331854) (lf 18812268556) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 50165407) (lf 11429459545124) (lf 50165407) (lf 50165407)) (lf 60132005) (lf 221561))) (node (node (node (lf 22720877189) (lf 21244165136) (lf 22720877189) (lf 22720877189)) (node (lf 8174891678910600) (lf 12937530994696) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 32132931271) (lf 6909079831214128) (lf 32132931271) (lf 32132931271)) (lf 12955629020815408)) (node (node (lf 10876100105) (lf 23126890526) (lf 10876100105) (lf 10876100105)) (node (lf 6589010449) (lf 13487825776652) (lf 6589010449) (lf 6589010449)) (lf 45639) (lf 203659)) (node (node (lf 41758355) (lf 27697650746) (lf 41758355) (lf 41758355)) (node (lf 31748663) (lf 8597238751192084) (lf 31748663) (lf 31748663)) (lf 24418845) (lf 214345)) (node (node (lf 30241272465) (lf 16795911120916) (lf 30241272465) (lf 30241272465)) (node (lf 30788651653) (lf 8174890991509540) (lf 30788651653) (lf 30788651653)) (lf 15194180169) (lf 99868)))) (node (node (node (node (lf 99987) (lf 51206188) (lf 99987) (lf 99987)) (node (lf 15690632610948) (lf 28369254456) (lf 15690632610948) (lf 15690632610948)) (node (lf 14112033289) (lf 6626366559638566) (lf 14112033289) (lf 14112033289)) (lf 32407655081)) (node (node (lf 44906123) (lf 32250060816) (lf 44906123) (lf 44906123)) (node (lf 8199099941) (lf 10189287729164) (lf 8199099941) (lf 8199099941)) (node (lf 13040392777) (lf 16380497262648) (lf 13040392777) (lf 13040392777)) (lf 64349909)) (node (node (lf 21647137417) (lf 26887622696) (lf 21647137417) (lf 21647137417)) (node (lf 32662972051) (lf 15964430716942) (lf 32662972051) (lf 32662972051)) (lf 25473621) (lf 211229)) (node (node (lf 14863981684872) (lf 30120394836) (lf 14863981684872) (lf 14863981684872)) (node (lf 25685227179) (lf 12116950016038) (lf 25685227179) (lf 25685227179)) (lf 120549) (lf 217431))) (node (node (node (lf 51726981) (lf 99916) (lf 51726981) (lf 51726981)) (node (lf 7663276583) (lf 6624438387743752) (lf 7663276583) (lf 7663276583)) (node (lf 8177645701663940) (lf 12117459623978) (lf 8177645701663940) (lf 8177645701663940)) (lf 123627)) (node (node (lf 23123270282) (lf 39869464) (lf 23123270282) (lf 23123270282)) (node (lf 49636013) (lf 6907425731921932) (lf 49636013) (lf 49636013)) (node (lf 32405562057) (lf 8177094309748804) (lf 32405562057) (lf 32405562057)) (lf 64868023)) (node (node (lf 4938833749578622995) (lf 27693980716) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 30696981) (lf 12253580518420) (lf 30696981) (lf 30696981)) (lf 59093657) (lf 202023)) (node (node (lf 8194894349) (lf 17074673999948) (lf 8194894349) (lf 8194894349)) (node (lf 8202770973) (lf 13494292351036) (lf 8202770973) (lf 8202770973)) (lf 27576901) (lf 209257))) (node (node (node (lf 9804452359) (lf 16519569137736) (lf 9804452359) (lf 9804452359)) (node (lf 23800925861) (lf 7329775102217224) (lf 23800925861) (lf 23800925861)) (node (lf 11686719445829644) (lf 8386822664648746) (lf 11686719445829644) (lf 11686719445829644)) (lf 62772943)) (node (node (lf 27824823943) (lf 48788508) (lf 27824823943) (lf 27824823943)) (node (lf 6319525391) (lf 12113433092108) (lf 6319525391) (lf 6319525391)) (lf 15725791765) (lf 125629)) (node (node (lf 28494080658) (lf 16520352668718) (lf 28494080658) (lf 28494080658)) (node (lf 5588619561984091174) (lf 6204151675507732) (lf 5588619561984091174) (lf 5588619561984091174)) (lf 113355) (lf 214327)) (node (node (lf 25677872791) (lf 14527763619852) (lf 25677872791) (lf 25677872791)) (node (lf 101059) (lf 6274522567693348) (lf 101059) (lf 101059)) (lf 29150759) (lf 211867))) (node (node (node (lf 27022140041) (lf 11564219387920) (lf 27022140041) (lf 27022140041)) (node (lf 7931189803) (lf 6909074462504968) (lf 7931189803) (lf 7931189803)) (node (lf 16383207118022) (lf 8597929704060976) (lf 16383207118022) (lf 16383207118022)) (lf 32409244369)) (node (node (lf 10884489741) (lf 8738527338591262) (lf 10884489741) (lf 10884489741)) (node (lf 15179469329) (lf 6697968765270028) (lf 15179469329) (lf 15179469329)) (lf 60999) (lf 198921)) (node (node (lf 6414433838244998) (lf 33334816826) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 14963225) (lf 14313536385044) (lf 14963225) (lf 14963225)) (lf 49759) (lf 216397)) (node (node (lf 30107054224) (lf 28369829950) (lf 30107054224) (lf 30107054224)) (node (lf 8036632260609156) (lf 6908391025828900) (lf 8036632260609156) (lf 8036632260609156)) (lf 16267907625) (lf 30115938332))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6a9c8526a8cf226a7cfba3ba5a9b0aa89c96a5c2aa0e24f273ea8f256a4c9ca0c59a8f3c88fba38a5a8b3c88fba3955a8729e9a656a0c9ca3c98faa391838969fcbc23745a7b3588c122dc8cb23745a770ba833969ccd6269bcdd232d8cb236a9a6b34e8d422dc4e633d88e61390cfba3905a672bd8b25698c38a68dce523ef8e3d68cc2e26674fb329b8da9109ca562c44057015842539ec0d639e8fb237f5a232f88bde28d4b6335e8dd5194cb5a2d8829219454f32d88b4e027845d52bc06a0604e373d88e3539acb8a31247872e28c95163c58e1e142fb0be8e6937acbce37a4fb73ed815252b94f21a49a61687c13e2b44ed31078ed1061cb9a372417f05f800e06159f32a08a35662cbda31d9a36119551f31b851d546cd0a2e28bce1338c49114c41e11455172f384ce10b55132858dd1543c28a191c41e19154eb10786ce11654bf1078651521c3c21ed51532bc89e13edd50205494ae1a094f13e5c1361484f772f288811e1c06a1e14f1704b81813b7c41e2d38b5a11980221954ed3007802e1198b521954ec70a282c53a2ca6a28d4e7f33c8c4d37ec07a67c4da73698a1636d4def3a88f963dd4deb0298465275cc6632547df0f281c11e1c182371812d1d6c412662470f37e8e39166c0b228d450b1ef8801110c1da05d442f029845d0becfb63a741530be81521c4841210b94f214294ea145951e1a58441145c412687444352180760a284422d0865110bd4f210b94ea0be81521c4841216195021a1868a521951e114c28a689442f0be842e05494d21c69a6910bc562540842e16694e910bc42e0a2870d10bc2fa05487121048451103cfb239e42fb104840a10394d253a878653c87de10b856254086861a29486547828a6898d2214485161d4875a0be47df53c840e53a840a5348412688948601d828a1108b422ea865254787461a295011e1c40a53484122e8856610d415305484122e8843610f858601d95021c3da6e52146e337b8e7d142c4121988666521850a547415305494ea10494f219686621999502521951e01d8baa1618441166d4f2104865a198866654094865478562142c0762ea8441054c41268c948601d81522e88441054d4f252f9a325218412054957e348951e1a2878a54041531b894d210b852e68c94860a2807611a8f1653886b2166850a3a28dea3a68ec63b48ede161858a54094721a2951e18186020548d821c383020ad41d331a8ad1054ccca3c594e245489ba2758786544815a05487ba3398cda1f795165468826074450b3c5850a538459b534859a53854bf68c94860a28412689951e53c868a69a459b52f859a1b3950d1b8da32521828a104856254086e2114da2611446e3158950210b87521d6851214586e234884514e5c606274ce7a3ec8e991b8d5020be8453547868a53c42fb104957e0a280764e582fa1f18ad227482c50becb7201084522dc804235f82fa1b85a3369994d2688856268c5a6f1a194f1688c4126885a676999a6e53c450b142858a51c5a6f1a19a6b1619501699d4f21a186965409a66547450b047853a1425a673c594e21048baa110801201b9a2651c873a14e950e16692693c5d4f23c594861a186965409a6336f951d3a3cfb63a35a5f15e9a5b1048ba210d5a5731b8521694c4121105a4f1ef807e2eb87f9692c7be01f8bae1ff5a471ef807e2eb8801690c4122e5843568fcfb23a25a3b31b8c953c5c07615e94f210493961108bae2ea951e19994ea0a282c60ad8a722be8f1568dc01e1485a3353c86865405a2f2be89e168ac3be0fe5a27348865139bcf9639b452731e81421495a2353c8686198869654094ea5478746687cbaa34886520048441459caf22998b21457ce12455cfbe39441d32f099a5073c1ce00781d1454cd22353514b452915e45589422459165452da1e45591522479149687da1e4d789224d95a1f254893a4d5515f257894624b9375455d156457892a4515a1b0238bba1125a1713d84e62e58c45684cb8a3115a0f0508ad1682ca0e04c813a2b45a0704d8c6e14a5a033e48ef152fd4be53885965344c5b29d89822c84c573168b3a31559ff17d85e64a254b326a8a6628d486f121846e52c485b21b885a28d59fb31d8cc567dd9aa0f788930d98041221c892284888567cc7be2758ba620059ef31c8ad167aca860cf59e72a18341303cf56302cfba3c84b333038b3230259e32ba89c60e199df3c999db3ea8e45675cae20e18b12674ce423ee8f55673c89a22e4f1710484420b18baa2764df737d8f15672ca7625999c22af8b1d671c81624259c3205896624059bf31d852966ec31e66dce523ef8e2566cca8a0d043470d5877a1cd43330d18a1a0cc59af1d3813e14959ab0bb83620f759a72e38c45668cc823248b71667c36a0f4599b18e86c1665ca2a2858a93040888927ac9a227a8a92272599346886ea4b8598f0b683a104bc12604b8ad1662c076110557f0a2864d52ac402109546f52a8052012946d52ad57e01194a9) (ReplayFast.packedGroup 6 0x2c98b1e0fc8912260897649d927e034880a21345e310d8af60c8834e2c1921e29f9b526a18b1e0fb910e6e5928a17f8d626b59aae374879249b8c9a663926a39784460658f923a585e16e5c9122c19b4e25c927649f927a033819a202889a05682062359b736958e116d4d21e10d928e29f8af60c89a666ab8b1e0fb926e44386f66a09abb487910e4a285fe18c9b9649e5a9b2bb9b716a0c9122c19b4e25c9a7a49d927e49e8ee6066880a2268fbe6ae5a7b6d3897249d9b9249f5a2f29b9a2d614caea6a057472a28da93afcd6236a49fb1f3884510dd2862b8832240d903e10d834e2c1921e3589ad66ab8dd21e4926e49a82da66386e61118e523968fbe3ea8e2638f8f1e3d48ebe1b186ba27c89fa18d97466e38b126a6917a2a29a7a368928a1898bc233a845a614574719f86720e24df33969b121b140070018f4e37c4f132e28b71278c2d20c548e326a8afa6d444370c8839a4a197460fd83fa4a39ba648783224a39bd22948ae20d38b066ab9bd649b8e523968e5e1bd8d560b68fbe3ea8f923e78e3e3c78f523ce8f122c489126fa927603e8a8610d8d9e2fa888e28a88062058dd2282927e3268aa249a81a22384437487928e49b86f640d83220d38d2e3728772321838a10d829a1a99bce50389e24a05bd32b8834e2c18abe2be927a4a09bd249d89866f79bee3d457474a1928e5d19bfd700d27a05f815a25395616ffc3224438a522b8834e2c19aae49b97963948fbe3d48b126fec94e49e57474a1928e5d19ba56fdc2d21c29b8d5d1d28e0c88a520d3921e5d1917a0b4870a6e38e266fbcfbe3949bd76ab926e5e5dbe249a57476fb89864a38a520c890360d38b0648780fa6fe829a6f599d65249bf605284ba122827a09a979654597456fec0fa0cc5bd703e8a86261927a6f5891a49f8816342888d6fdc9865dc5bef4a383222948ae22c192766fb891225e8b1249f927a3d4880a2268fbe3c188d66fcc1a249a5bef4a3921e6fb86f66ab926d6fbd77249d9beb24f92796f9c2ea6795be32c187a26635bcf26882aa6f35bdf2948b12246927e6f6c8166c05bd72a180fa09e8276048818201c806a2208a2e0cd5bd32948b062ff893e1f38b123d48f5a3ef8faa3948eee2118806280880a0e7927e0629a3325e89010c8da320c891ed3d8da0238c4f2f3d88f2d6f3cd362724e1f3b68e1d6aecf062355a573ef8f0538ec41a69543234878e3a4a39a860f9917a1bf8e3a4a39a860f9917a48783ea44380c62bd8a7a40d903e0da9aba6f3430f0c889f60c35bcf36a8da62888d663578b8a6f2cad231a8b716aecd2e35192820a789a22ba8a4a6ae832138ec36a2bd921e6ef917a298870a1eb8dd63768b622858a322888c9a49b8b1e0f78ad20b5891223c818a2259b8e49f8e3a2c088da3b68f196f1c3ea4435bc32bd8bf62ff928a6d392756efcaf66eec3e66d65a3368c91ed69ecd626b48da234a9a7968bc9aa68b5bb71eb9ad56ecc9362b88afe2269baa3848e1a3ef8f923c18f5e23589ee2c45baf2688a460aa8d362ba89c96eac15a24882096e4cbfe29680ce202892e2135a334a187ae2d8921e1eb9ad64a387022948ae22bf926e68c917a0b59b8e38b8de63ea8dda4a28f5a32e84266e8927d68cc7ae0da82e268c83e26e483dd6e9cde64a25b93443926e40d921e49a862211185ee6e498456e8c91a49e4f8f3e48f8d304cd663048da16e7cae22bf8d464a089a228f9a9a3038b116a6cd2e3519a9a4a05b9b0a79a9168bcd4668b5b3f2929b3d6e5c17e05695bd6e4c0a61155b8f0a783156e2cd7a1ec8dd56e1da620c559db2bb815a38b99da0e15b8334b8dc96dfc2f66dec36a0f75b770d5877a0a783896dcc15a0e15b6f0aa8aea34d9a816dacaea0a882d26a45b672998b253b3c8f20734ebb03e99e503acc0a3e840db03a80da01047371b087363ae8fba3b35b6326887ce2705b5f01681793adcfbe3ad5b5b29f8b253cdcfbe3cd8a096d5cd6e35d8b716d4ca722785b4f25f9b4b29d8b1d6d1cf923c45b43032831d6cfc2a20c55b3b35586ee6665b372628b296ccc63a0d1599f1eb999d6cbc97a2425b2b35a8da9309cc266c9cc7e2dc5b2328083116c7c3620105b1b293895a2c4515326a9151399ceda3995b175db978e1a4972d6c4cfaa3af5b0f3ea8e2d6c2cd663578b716c1ca0a3898fbe3cd5b0332e88fd6b0cafe0d78b123d48fbe0b4879e6b05ac76b18e516bfca562bf835e04583a134ac9b234a5afb17398f96bdc7ae3785af306e89016bbc9aa27849db26a89d96bacc6633c87856b9c38a698ce4238a59b70d382d269883a1045d9b60c54113044800a0455ae32bd8dc969ecc2669e4e7f2f08b8a39f5ad33588d3a3509ad16b7c2aa6a05adb0a89a832689a816b5cd623755ad33749acf32c8cb62dc5acb28f89a20b482a60e89a8a2725ac73ef8f516b0ce520e85abf0d981aa0f35a9329289a26a45abb6a389c96adca8230d8db16acc7a60bd999d6abc7aa2d85aab205888d)) (q (ReplayFast.packedGroup 6 0x2349a563bd4fbf2c09bc10abca720ab4fbb2b69ac93eadb2e5cf4fa72ba9add3e6cb0666d4f932ba9ad93e1c9a26784f832bf99d53dfca566b043431a883413dbc96a6f64f6b2bf9b19015cb860154f4f105951d3b6c41a547486f10699891f8c48221b450f1249a190e9cb060e9444b1018449102c40a14347bb1ee87e1273c9a227348d72c088d5272c9a227249c326889c10ebcb060eb439f2c1839d0eacb060ea48df2c088dd234cb0223448db2c088d909fceda09f4eb33b68eb13bfcf923bf4e1b3e48e19388cfaa3884f4b3ea8fa53cfcfba3cf4efb3ee8ef93aacfba3aa4ab73ef8ab53b2cfbe3b24e933ef8e913b5ced63e14f473b58f7d3b8ced63b84e0f3d38e0d380cf4e3804d5b3e08f9a3564b373da8b353d0cf6e2cd4ab73d18ab53cfcf4a2ad4a0b3cf8a093cecf422824e233ce8a0909fce2209f5bef0b683a32c183a16dfca562c4cafe2c4451b1d4851e2d6851a00b94bd3bcca8a3bc44272a1842537ac41637a4f971068f9510bc41610b5a071069a05689c41e68959bf10699bd10fc41210f47f31ef87f11ffc7be1ff59af10699ad0a5c9b60a5443b104843910cc41210c44631058461119c416119451b1068519117c416117445b1058459279c9aa27949df26a89dd22ac7c622a47f71ef87f51fec7be1fe48231f0882114ac41a14a451f106851d148c41a14846571078655193c41e193464b107864955fc41e55f47a71e99b7d6f1cd6e34a55171059515149c41a1494c272fa8da5304cdaa3698c123578c256f0c39e2ab88d56e9c81625b888d6e8c0220b05aff0b49afd6e4ca8230d8da169fcd7669f5b533528d3e6b34e970a98e956c9cc7e6d55af36e9928d36dc81628d43431a586a660242af0ce83420ab80d9200ca8240f8c3625f8db636c8a2a21f888e2e980662005ad33588db16aeceea38a831228082d221391ee2579bc56a7cd2e3695a8320299ce2129a7b6a78ef969cc2ea0cf41b36a8884503ac0ea36741ab06a81b20105a6f0b8999d671cda22fa8ced3c8cb060b483a13bbcfaa3bb4f072dc9a6a3578da1393cc866c94e2f3b68e4d385c77237248af2bd8e51109c2e20f880fa0cd43232bd9b4d06fd21e06f99c645e84264a18af629e8b1e24488ae4a28322260896649e910e49f8aee056889a03185fe0848e1633fcfba3be88c10c8d21e49d99c60c8927233f8aee49e4cff45e80d26dd86fe0a789c73919b0e0c348af06f84264a18a7a2bd8b1e40d903e3589ad23748cfe3684427487832249c81be67188ae4a2917a2c2842649b9b8a0fd926a189878e17c877a5d644272958ae22bf86f20b59b8e38b8faa3d68426252927922bd17a2b88afe49c83563588dd23268cba49f89c629b8a824a09276249880a10988ae3d48aaa3ef8f0623449c7358903e40d9a6d22bc2a22688a562b88afe10999d63d48f563ef8fba3d18f222ad89c622b9279671c1be6718d62374974635089d5671c1be40d903e2a29a713bccd6a36c4457700910d06fc322487928e06f917a1c284564a18af66f08ef26d491ee6ae928a487928e1c283ea2ca8c5a49d8c5603494f6097926a17c98e53bcd21e0c8928e06f84564a18af645e870a2989b4e49d9b5247b9b8a394926e44382d66e38e323e48ef269e9b922c7927e285979732e8dd1394c3ea6cd445745e870a29892720d58de64a2845647b9bf63898fbe5cf8e525e5927d115cae22bf9b8a49b82d66e38e2e3ea8f5a2c4927a253891a4439b2e49f41bf06f91ee4a3832248799c64a18af66f08a7e2c98b1e0fb89124439a824a285fe6bc927e066927a2bb9baa3858fba3be84556bcd21e443928a17f86322598c5649e817e05695c9671d2720d58ae26e98a5247b8b065cf927e5e58e523ef8f526e88b115e5cb065e5926e35e8dd61e49bf20e9573f32e8dd23768d7a1ed41bf06f9bbe4a14367205896e6bc41bf4a38de64a3921e2948ae22bf83224a283664439bee49d81be49f89362c48f563ee8efa49e84570569bd106fd10e6e2926e40d921e32e896a6718dda06f926a18883c211585ee111973d6fbcafe40d903e6c68f5a3ea8eee6e4927e6facc7e32e8c866f7db563745bd322688c10d9c2e20f88eba6cb927e6f483e24a39b8a49b8d5648786f62948afe0b8903640f92762ff9bea202927a2269bde3ef8f0623588d20628c9a0f38dd20d8836628580da0d05bdf3e78d9e34b878e3725bd711198596cbccba06e8dd228a9b2d6f4c3e20b8928e40d921e2b08afa0f483ce49e92821ec818a06c81ba49b845649a927e1bd84462469bd249d89866165bd3226891a2948afe2ff87ce20288462358ee76958ee56f3c9a22715b97056838d3d8c29e2ba8e9734d9a912fecb262c785e326283f110dcaea6e6432310d8af60c8839a48785e245e82d26d4928e6a18a7a0fc8b1e260898a1bf92764a28a5e2fe8e963d89b8d6d4d17a0b4834e2c1839a2989bf63898e323ef8f923948ef20e8879245e8a626f08af63a5998f2858dd53a5d17a) (ReplayFast.packedGroup 6 0xe187720d29c096a7d17a2928f266a789c9708dbf646c917a0a88a4a02f910e49e815a4a28e1624499b62fa8c4249d80ca1f39c077019ab9707c0960425c1b1eb8dd5705cdd6374879232683aa2369c136d18e5d703c2a66a45c0b3728ad22e68c6a32555472fb8889385c0be443917a6fd8e160c89aca4a0927a46c817e0a8815a551527302f83f1385d17a6fd8af6309928e29880be443928a46c83f26b28b1e4a08a1629d8aea0a892766e28dd60328bf249b87ae6ae82d61be92723909a920d58d2e3858389701caee3908efa0e18aae22e55474a0927a02f910e45e927603289461f39472551961a01787f5700c05e0425bff00b82b56a8daa22704fbf3968f0e3ef5bf702f83fd6c8cde64a34d8767b88f622a4ca320589010c7c2d61be831d327c80a2354b3705484f9229cb9a36b40bf02f89122298b366fc427718780fe30f827a09d888601c81220604b3749e88a602f891245e83ea47b91b20b48aee3278af60c88c2649d928e2c78a5e29992820a88d862cd4c9f49e88a646c917a0fa91ee0b480be66d928a250891e49d927e29d80fe6e98c424a38a620a78c9e3284c2729e8b1d229c0be24499b64a18c26187927a24f891a49d927e03f8c3e6e9888629a88a609e9b1f01c9adb2e78509229c0be4a1927a24f927624499b603f8c2630f8886246927e18783f60d981ba229826e01c8181686c2d20d3839d309cc266865a8f3d491560e74c274a180be66d9a8e4a28c3a49e893e2469276309927d6b0da360e75a8f255893249d927e5d9c0fe2a08c426e94c2703f8a826e946131f39bce09ac8b606ccefe3ca40c32b981b102fc0be18480c249e898249d898a4a2897649f917a2978c264a38bf209a880a46c8aee5d981b31f381b26f357674a094932999a653cec84669e88b5309c61202f9a85184c0be45e92866b08f526958c260b38a020b582d249b91ee1ec8d7a0f6818a06e927e1848de1309c30645e92863099ac23d69b0e2958ca31c18315309d17a4a18a5603080be66d903640f83066b08f5a6c38c2602e80de03b822e0c482ce0b491ee6af9b1e0f34c274a183063289282309928d328d28e46c8ae245e8a566b08f5630299b62729bce34b87ca3289ada49d461332688dd0c1d17a09ac29e46c40c30308af602f8b2a030d17a3ce80c21c1928d030c0be3ce80c24a0826a5a28a6e2be8d46276979a01e82b6199828a5d9426b45e8f3a1c1829a030928268b928d030d28645e8a5618480c23ce8ada2c48f563029a8d030d2864a3826a1848ada45e8a5602f99b65248b1203f8f563d692763028eee6c389ca0c48d2e28080c109ac6124a18ada45e8a563ce80be02e83062c48f523d5915639091b209a91ee1ba917a49b9ab26c8426b0d38f820e7814a06282696fccaf62ca5bdb32988dd6f0ca7a2cb46130a991790bed4aa0be86116e3c89a2355adf2ab88d53cec0be5dc42970bb8295225cbda11940bf45e80be4a387063ce91b245e80be4a38a6222583ea260897647b927a49d927e0d382d2226880a0a78316389915669583a223487923268dd96b6c7ce49e4f430018f413ced17a02f928e1c19ada46c8f3a02f928e0fa91ee45e82d22988c9e0c75adb45e80be4a392861c1917a46c8d5a3d69b0e3ce829e0c34f3b46c80be4a39ade0fa91ee6b68d8745e82d20d38b0629889a22ba82a23279b3e1be926e6c692766788f223958e663029bce272882e3618f396c6caf66d24c9f0d38e264558c9d6b7d17a02f928e1c188976b792822be89aa45e91b24a18d5a3d58e423d49a562b883f66c68a020b5926e2259b236dd9271225c36a1e98ad206281ba22588d649f5b1b45e91b24a18d5a3d69b0e02f928e2989b8d6bccb921fe5adf45e91b24a18d5a3d58c0a02f9bae4a35adb4a09acb2bc8a662c75ac36df8ade49e5a8f36489c9686daf24a15a0301f8bae69459e31e48b61675c89a2344d5b2b89b7d347cd4629b8da62769aee30b86b502fc0be309ca6e66d8d463478da630b9a2e2be8c25347cc423694c271ad89d92fbca2a36c46b701e87f90d6cafa27640bf46c917a4a08a4a2ba82a202f835a096927a1ad8b124a183ea26091ee49d82d22cdc7ce0c49a8e6f3435b02f91b245e92820a88aea29299b649e8b3603f92761f39bce3ca8f32680870e6c88849030cc2621340bf46c917a4a082a22ba8a4a2688d8240e903202e927a2cd86b62c492860fa8982262897647b92764a2927e2c1834e0b480be03087ce202889a3e19bce0538f1e3ca8f324559a562ad8f36680870e2348d1e2119b3e2fb83591add27a45e92820a88aea29299b63d58c0a6f389ca1ad87ce34b9276328ca82310888a28a8dad2cdd1b245e82a22ba8a4a66d8b366f38f1e30291563d58b124a183ea47b834e0b48c9f0e8926a1e8879e49b9aae49c4b371f287ce49d8c4222146b74a0917a1f282a66f3435b3288c9e2cd8d5a3d086b6001835a3c859b706f91b1662c05e01989dd5cfcb9a2e78da228a887d547c8b6))) (q (q (ReplayFast.packedGroup 6 0x388528b0a79289702c91a70292750b2dac649d42bf0b280120af5c7b6d988dd71dca8230d887d71cc00e0425c6f290861171ac3a26a289c9719c90267e420f17d820d716cc761485c573438b1d6d3dc122375a930a986ea6a4528f6c383114a2c6ea0c5528304a852149fc7c62b4527b068839d20ac82a36752772b68b1149bc7ce65851ef28c83dd46cc7a206583a9443d1566fb503f0d790371e783a5308cc2230c8b713a9cb9a347cc662dc48530668ea623641bf3108db1064c19a08140bf066839d001c0be0018a7e699800602f8a7e0fb83e644391ee46c834e49e8aee05688524a281be49d89463478af26b2897249f889a202819a2358f0a3908efa0e181926734d1f02f80060fb910e49e81be49d91b205683e647b834e4a088032909c5906fc8524a280be00183ee44391b249e815a0f991ee0d38a7e6d381be25f810230f8af2221888e4a088021f284564a3829a2918f85214c0be00183ee44391b249e815a05f83e647b8a7e40d903e33289522bd8b1e71592762658d1e4a38a5a2fc88524a09c5e34f8d4a7188dd235d8d7a669926e1bb95f5718ccc232f8b71717daee27682b26e0cb9e1fe4eeb35586ee36748532bb834e1f38f860a69b823958eea211885228080ba0e8833e1e48a323755b833908c0a0e389c21dc9b81347dc5649d80be2bd91b206f8d1e4a08a42715927602f80060fb91b2443927a05683e647b834e7169281715c00602f8a7e2bd8b1e0fb91b206f910e49e89520568aee0f991ee0d38966040927e226819a71582ce28099ea235829a49a8f09716c7ce0aa8f85715c952226819a714c39e33f8e554a1cdd23758c9a1e492862375c3f0d383a1208c82228d5c3b0668c9d6d4c9c206c88c54a1cf1a39983a52e9ce3e4559a560cedaa60e742772e987f102fd03640f80be70e9c4e00180be40f903670e9c5246c81be4a1833a0ac8afa29c89da6c99c3e3748cf609d433b2be8a726bb9b520ce8dd1714dc3a02f903640f9c4e0019c520cb80be0ac903e40d9c3a46c81be2be8a722768c866c99c3e1d68dd230f8cfa13e5c5340f903600180be70e8afa29c9aee713db52712db263745c473d48b11710c19a58e5c3f32187f970ec00602f8a724a1928a379928e3518ebd70dc81623f5c332aa88c170bc34e0e25b273219b2570ac0721fd433b28c833902fc0be49d92864a08ada28f927a24f87ce2c48f563029bce0aa91b11ffcba61ff5c2720299d56fec1b60105bf702984652cdc8362fa883e2cd5b9f6b18b11365da7e3134c2f3588dd12ebc15a58644572848a2e0cf433330b8b7102fd2864a08ada28f80be46c81be30f8bae0cc829a6e7928e49e827624489862c4910e05f8f56056956630289ca365955909dd1b209d84550ccc00604083312ebc0be46c81be30f800604092864a08ada28f9b9e4a39bf66fe927a2eb910e2538b12702cf56701cc0a6eb4baf30f8986187888613e807a2eb85096fec00604099e96fdca8628b82e222389860fe5b9f30f80060408a863699ab628a9b9e244888d6f4c94e2c45b676d18f5d6aedaba2725b236f39abb3028f562c45aa728088d545ec91a67540bf4a1928a46c81be6c880062a180bd40ec79a0d79bed3a9caae0e74307205899902fcc426b4400745e80be443800646c83063a9903a2bd832249d8b262ca80ca299891225c928249e927e2ba815a1f39a816a7ca7625f8b2d3a9c0be443928a3a9895249e4ea70c180062bd9b6600183066a1928e40e928a45e80be44391b24a082a26a792760328bf23a992796a7c0060c199ff2bd818d49ace420e143074a1926a0c1917a46c80be44392863568f563be8ae2295927a0568f822ab88c166dc2d61be9b3d49ac0be6fe910d40ec00645e8a5629892866a1928d40cc7ca22e4ea71f38ae66a99bcd385c0721fe484f6c38fbd1f4c12205e435330289c90c3cc3a3694213202819a3ef8eee213418f29d8b25001c0be44399b611a917a40e9032385891249a8cca06392760328a5e46c83fe2c58b1a25c927a49f815a2bb9a821f287ce1f492820a789da351928e1c1830e38a8e323908e1a0e1835200141931f2829a277418f49a8e1602f897e0ff40070818212064818e06786060018ea549ace1624480be443917a4a29bf62c5927a6a7928e298926a4a089aa46c8aee056829e7028e4a3908efe6f4927e25992760328bf26ae526b45e9a9e4a38a6249e8e166fd8b1602f910e2b9926a28891b205682a27028e463c99bce27287ce34b927649e8e166fd896649f889a45e91b20a880be443815a2b98b162448dca1dc839623092733bf8e4949ad17a6a7928e298927a6fd928a385891202f910e46c815a0a8926a49d80ca1f38bf2701526b6fd927246c80be443927a056817e385896649f910e37583c249a862a67f819e54b5a9f3859bf62c68b1666d9a9e4a09a2e35189da01e8da6708cc4230b87f96a7c0be443927a6fd91b20568aee3858b1a2c5917a0a89c2236c8a226a78e46702c396) (ReplayFast.packedGroup 6 0x3fb42cb0b283a10b0c2aa0d39c69045c7be75b908e6b587922bf801a00f8fde0b082a678181164169aae6e294be418900e6bf835e59f86663ee411728f87920b586ea3fb9b8604590621eb900d781c7be75b908e3f782a628f9e0641682d61ba83166c38f5a49d894a41f5e076e283f5780c55e3255dff35a9dfb0ba8a3577dd09e2dc5df32a28ebd307cde64274ab341f87ce42346132bb8a5e0a886111cccaf2277472f1cc8ab21cb433330783313e4ca4a3e45def29f9a6577ac1367165de7002801e05e5de33d59275777c00a00381d5776cbce12f8b9610e800a1174eaf04a8ead274c41e1068769143c0922744407101850d775ce76300443301b8431774c06e10e5dcf08c81cd772cbce1165dc70d78f21770cb96137806210e4e733808e7176fcb4e325460b14e860976ecbda1165db74a8819a4445db3027845d76bcbce1175dab1039d99769ca4e4c25d970239d95768cbda1175d9f0918999766c0921769d972ef8449764c13666f5d8f0d38ae20e15d8b3d4927728f92753d1cf463a15d8724690fd3a3c59e180ce8e180442f2f6842d281ca8a36c46bf1a1868e60b46bb1af8a061ae5c8f2a08a8a043432b0ca9c8d760cc6e1578f95182c11e1825d3b3198bda33d9d3975fc05252a460b31885a21828e8f3a384093b8c0922ee89d316a860a2748449381cee23815d7b75e96e21a697f575ec66e19a969d73bc80a24988d5646ca323748dd62f686d611956eb348864d4ddd6ea5bf981219d99194d9c05a0859ced4d7d3664d789264dd56eb75e96ea1a3980175ec65e19896a575dc28e1b4864d4d5c94a4d55d73247892a4d6535724c89564d55367246893e4d95d6f29b8afa35189d9064c9220645d6b27299de6a65b532909b51229cb8a2295d670299ce5758c9ee2808b126b183a1757cc6e2e885663255d5b1bd84466175d572be8509744c01600c8181577c15a5774173005803205c54b720d935d525d4b6127848612d949552ddd1212a847a52d5d13744949d574d7f215595d1754dd52609960a15398f5754dd52572854a5615d5315585525fb5d4f28a8a1625b887d560d58260885425815583151853e56055ab62d95aa15597c9752c21e0948901751c47a12197e1750ccf239a43b30ec81320705d3f00d801a0605d3b23c8cc56aeca3e6ae5d3736695e574ccd9a62742cb28f82c974bc77a3e95d2b33e8c951abcd361ab554f554853e5535d2718e95d5748db9e0e75d1f14c853a5fd96325755d1b2be9d173528b9e2764eb338a8e420e046af6eb82aa3cc8eb21ab5d1312497a9743c4d610c5d0b31d851d741c2d6740ca566e15cff00b82c56fddbf673f98061a5969973fc6921a396ed6fdd9225b886a65fd59331a495e161ed87a64c8d92647587b3668d8e64855df5758d9a57755bb61e957214c95b96dbca466db587b150853a5f6559b566987a15397bd0e5cbda6fd43830e08a9e0e55cfb2369cf72a58b1125acc3e25a5cf301c9cef048817573ac07601f89dd739c46635d8bda3785c4f7138dc9738ccfe3d55cdf3979b463968b06066880a3888aa32a888d549ad26a3955cdb2769cda6bb4d271928d263755cdb01e82b5735cc6a22a4a0b2d38c45224c06a01c89dd06ac3d206a43d76d18a090bccb8a13b41ab06a83d20f683d60bc8891734c0ee037804158cc06e58c5ccf04881c939dcf4639d47630da8761732c36a0f55b3b2d68d4d55bc0fe55b57635d89b3a19d866e5cb576359f97621a697250f4c3620bb83d10a5c3620a55cc728f8ae239591563908c0a3d483866f388b22c45cc328f8aea253815a2c48f823d58aae33f5cbf2e082f93a7dbae0aa877a18e8e9d72ece023de5b870a78ae26e19b7572dc8f22665cb30168175624c89a2364e636248e6240e5caf6d58dd5184c94218441170a88a4a0d38115725c2da20287a272551a72918a5a4695cab29d89822234eef3bb8d8e21140eb29180ea2725b9b2ba82d66e65ca70d38f21728ca62032831d624c2da6245c9f2d68c95726c8aa2b44e633988ec1725c1a26d3db4e0eb5c9306896556d4cae61f39b516ced68619a9679624c79a6ce41170b681166fb57bb075897607055972728e9f3a786a939bd5d21509891382ce6e382556f30f8986221556b55a97ba55b988215595955eec532153854a568556f14f8542570556b55a97e255b85465ee556b724956a15497c5724c53a14d957956dc53215395b5723c2820bf5ba32d48d4d3e8c00a6e8483301d882b2ea9a510c6c9a220a8f1e3cc8c0a3cd870e3e8831a20c8d9d27ac2d20458f21273c07a142482f2b98613226861120ac9a227a89ce20b831a389870e3cd8fae20a482f20b883e3cd8f9e367485f21c885e28d4bcb2f28bc628d5c8b2b689c9721c2d204541b32b988c206c89c9720cc8e05e56332e8858a69455231f39bcd3cbc00e1484eaf15b8e393a7cf2e3ab4e8f3a38e9d51ed52251e81f658c496b205896a2235c7f0d38e3e4559be24445be70409be5362cd8a)) (q (ReplayFast.packedGroup 6 0x2029cf57fac9367f54a9f0688a9d7f9de9a1645fe30cc84f97f7cc1a36c464f26d89b21935fdb24c81a23299cfa0ea5fd769591560669adf0ea83a62809add7f4c7061bb91817f3c79e4b1527f26b927d7f1dfc644a89624c45fcb2f58cc57f1c95a255913d7f0c9b235349c32b689c17efc19a214c85228088dd7eec19608350370d790357edcd367ca5fb302e9a7173dce5e4559b463d49cf62354a9f3748dd6326879273e83a62a78aae2c49b662365faf24d8ade2c48f524559a560ce5bd32b79bd17eaca9e2c4433b226819a0ce5cfb39791566d18f5273e503706590357e9cdca3218d4d7e8c2d23a5c7063a55f9f1df92f57e6c7a20d39bed7e5c77a4bb5f931de929579ec94a79e5acf6f19acd7e3c77e00149cb0a889c97e2c2d23d8c7063d85f87005803a0ad5f833219e356bbdaee2798a6a6935e3778d8dd57dfc95625293017decc9a7bd5f7724f92997dcc7061c091757dbc0760b15f6b69f9a117d9ca1224042b33b58e85020ca860ac80817d8cc8e1e35b372bd9b35663d98e6995f5f0d3829e27a5f5b1209d957d5c41e106875d7d4c0767a3484b20289162124df30b687a26f8844637c5f4324a880a0689f417b6ca2a2858c3e7b65f4f24681a2624503322690317d2cbf22ff92517d1c2da0eb59af31b99ad7d0c79e3299b4d177cca61775bdb2029bd966ec2d266e839d7cfc15a1f38f850e3caee059838d7bfdefe0e95f3b02981c1207c7ce2079c25662c89205d40831fa998a2249cea0205efb7be8cba25c8abe23f8a2a3745c272459c2549cc89a49c88b9700cfa27005f3723b8a357c1c7ca7c14ba7066889a2e9838d7ccce2e3c65f2f2628b2d6e3c91a6e35ed72fd8bf248f481f7b5881d7cac7ce2075a0f1bb92dd207ca462b989c10b9c2e62074de36838ad125ac10225a47ab35e87aa3785f271ed8dd57c8c81625b8ff97c7c1a24a149fb25089f97bcca767bc5a0f68387667c6cc7a22a59cf24899cd70ec9462269c397c5ca223745f132ce8cc5454ca664545f0f29d881625988817c2dee644c5f070a687317c0cc9a6755eff45782097beccba25c95122c75ef735e8dd17bcc9662c7516725d91657bbd2fa2fc92e57bac0fe6844f3f2268f3d39ec4060238e797b9c91e0689e697b8c91e06883ae7049e697b7cdca34f99a17b6c0fe2235ed76d18f297b4d9421a6981975edd7a602991219d96f17b3cb462d58c4537ac4e637a84f97b2c1227b1c096070486b21a886669184f91fdc7f61fc9a4e0198b9213e5ec333d8dd17afcb9e1fc4e6b69f8e697aecb9a7505eb701d9a517acc1220705c9f0a294bd3a2c14214a481f2078e892a5cb4272748c7104841a16448bf22f8a962315eaf638866e6355eab2858a1a1b75ea713e84e62f399a56bcc8666bc5ea306585f60825e9f23a8ad17a6cba210f5e9725d88a97a4c19a2355a532e89a516fec1ae6fe5e8f2ea843d7a2d15646c5e872058e897a0c79e7715e7f06585e60825e7b24693350c1c88a0c1888579dc19a4a15e732e789cd79bc90624388162675a0f68387656cecb3e6ce5e6b3299891799c00a00381c1798ca762599aa9797c89a066839e70488d570cca9a70c4e972b98e95796c7c226b8a35795c9aa2be812d794ce6a2e29dbd793ca0e2898335787c41e10586dd6a8d8ee63f89be5b655ab03e9e1e56a4ffb22388822e485093cfc9a22b98f3d3fdcff63fe8041211daa22115e4b25b8ca1791cd7a35b864d790ca762598b2178bca122c85e0325d8b222848a1a2408ace0f355232b995213b8c4863b85b972bb9b954a2c2d64a24d872af8d85030ca42030573f2e2973d75cca6278b5d4331b9e014d7d3564d75c2f24c9d716aecada6ae46bf1a586bd46cc2da46c431f298831d269cae270b427f269827d646cbc2750432b02b9919026c09a0ca5d0f0189d0d469ca62469440329e8ebd015c4020154f4f1578f4d78fc55e3b64f230a98a562b689ca3c791563c85b2328f8ada6c84733299873178ecaf63095e3735b9ace3764e8b26a8e89234c92620288d178ccad2361c13a361551f226951d78bcd561be8d9d083c0ca0835cef2269ced78ac9ae1f08a8a3588a35789c0fe2635e23243898d787cb562d18c525258c49786c0f63135e172998af22765e071ef87c22d58b4629d898221f888203f8c493f4c1663f45c776fd970619796a9530c4d610e54972619e051f8d49671d87e25ed849a53055ab1ef87c22a18889560d58256a5e131d58ad1783c9466d4439338b83912a4ca861ef87c230f8a910b0caea0b05e0b26b87c277ecd7a77e50c363b966616798b142dd0c2246893e42d50c3430892642c5ce32b7891a2269ce249d5e071ef87c203e8a862205dff25e9b0177dc91649b5b031f187c26c05c7752594e65fb84766135c6b1ef87c271d411777d8b7230781156e1ca8a26b87c277f4fbb1de83560e24aff35699d26dd41171ef89ae1f090ae3589ad675b87924238a3e2b681162a28a360b382e24038ebe34b82c2) (ReplayFast.packedGroup 6 0x3044e9f34d86ee3a7614f0b682c1852c2aa6ae61471be9b99800cade8005be32b8834e6e79be13bbceee3c361437b8891e280928584fc5f60569efd84eca32381836a1eba0866de8dda1db8cba80e9e450bfc02a00f82fe7965847617849e61160571e8a05584dc39e3d4a13327d8b1184bd84a59585be6205a831f39a816f0c3ee6f05843543984165ecd4665e612b37992dd116c45a76e8d76374437700d803e0dd927d849cd2e6b861232d48c5166ec0c60d799b97b6caea7b65b4f0d39b4d2e9caee2e95df70d389e9178d4921789ac9713cafa713473727c873574acade2c45cbb2858bf952dc8267af9df53dcc08a20f80d672e8b31301c8b252d440f3199d29101cbb63018f7210385c2101611f29c89d9846c52e68057a3094a1111e1cd0a1e157772ee8f45530c06253057230199b81194c74a19451e74799722155974d479c546150972d439cd92439815605791e55d5d7561519785458d1625de8d9a5e851633648d8e5dd50e74588166439611714e974d554d55e14d9551844c52e05f59b303d99b16b7cf0a3959add551ca8255141bf2a08d6a06f61078418edd843c0ca24b8205842c12272061073c79a5670961030da8ad1272caea27241b32ab81b1271c29e271838183fc15a0ce8e1206460fb016810a007817583dcaea0a8838583ccc4283260ef2a08ebd838de16454807a2bc8a668388b1d83acaee05699cd839cafa2b460e36bc8da5837c3ee6a15c2b0fb8b2d5e4c8261f389465589c2a5e456eb1d787660db96e92e9c34e05689222e960db0ce8e3d835c3ee77b4c7369a8ebd22acc7222a60d32a08db1833cb9236860cb2a0888d831c36a1eb8765000cbbe31885c200058c762e986e16f966d3d1c44a3d18c01534d8c620f94d151bc04e51b60c324f9275679c10267960bf34f877a18e86ea192991182ecd4629b8ebd049c12605d60b7009803207260b3107841a1db54bf26c94bd82bd1424d485f64ac548b55581de52260ab4a591f21e692917f2ca3667b9fc9829c2ea0b887b5828d9ee23988a97a7c3c67a75fb30a69fb1827caf62c7609b6ab9d0a37460977098a4e2b7a07167ccc4e3128d6a67c43cf092821e0f35ed329282d20d382aa3e689ea1a282c165ecafa372570736699790d0d7060d09ed119cc6721a2a0931a797f5823c672648608b82286661a497f9822d80a19e9911690c4da690597b36499796d3c80a24b819a6d35a972ba9a95821c3e269b60830f98b2d81fca8a06f5dcf0f09dcd743c572743607b2bb9b7581ddb2633e8dd181cdb662c4606f2298c9581acc9a3745ec37b09e397ffcb063c38f1a3888e667ff60670da87ae3758dda28c8a2278c9b797ccdf326dd5ec33589ec11aeceb61ae60630b586fa0c5605f2898a0e0cf605b2e28da55e3e05a5a1978e1a5976d816e05a5a0868a5a3605b1a186a25de4b2f29f8b2d649c52e32556ef243899539ce05a39c99261a7866a5bb605b816a05e60b867e5fe605f19b86a2601605b5a696a219c96a9649ce725b9867a5c44e731a9869a19d9925102c04e39c80d5000c44a000840973cdcf24d98881815c1a20eac2da0ea5b4b2609b49814c3ee6d65b432979b41813cade2539b7d812c09673360470d883cd0ceda56455834e0ce52732bb9152785829a1f292720e04d8725d8d850c1e03e0c1899d810c81a222417b00d801a05e603f2a08a7a26748a3228890d17fd11217f92ad80ec02200b81c90e4c3923cc51e32b68ade2b891e180dc41210584e539cce720155d8f3318dd16b0c34e6b09d8d748c34e2948ae27484c5b0fa8c5980cc4fa13a809e1194e071eb836a3758dda28c9dea0f747bb38187b980bc0622e5843d80ac9b626a82c5809cdc62b460233488649807c08a01181de035601b07d948d805dbae0aa8f3238b8381804c096042800e0724de31eb836a37851ef78c91ed650c3ea6a75923650980664986826485943804982e1979941804c65a19a9819749c15a749600f32e8c2d802c01e117416b0468169801c09216a8449688d7de60584865eb569f5a7867e606482368888213e6c29e3e65bab226892206788da6dc9ba90a1c2860ad420f257820d798c10279860032539b9e46c4d8706e8d860fa8abe2b0890228b83cd7ffcaa60eb5cfb3d49cf9714c89a248819a2bb815a0d39c517fec75266f5ff71b383957fcc5666945fd7191864a0088b521195fbf0769fc64c3895e4d257075bc97061a7969d7eac2aa1e0954174bc35674b5bc32629bc131ecc7a1485edb0a88f9979ad056780c2ea35a9e1d73ec3aa0e989f67ea4ddf69591567ef48df3979cfa6d189ee237485306691566959fd61e48dde326885175ac91e79a4d870fa9e012b3cace361573f2a0973d722ca3e72249c328f89c1548c9867b64edf29095213a2cc7a3a24ed31b387523b48ede14a431b297831973dcaea75a482f24a882d717cafa7175cdf24b9cdd6a0c9166a04c1b3068da1256ca4e256819a73d5fef31088892fbca122fb5cf7)))) (q (q (q (ReplayFast.packedGroup 6 0xad89dd118cc8e00142f726b87c229c9df9049c50614081260bd8fca40a90ae42180362d5802a6e2905a118904a07286f606784465914507403835e1408fca0bd90ae42185064278a527eb907d141c2f642b812640a85023f2908606685062148fdd141ca621c299b9140c12640a82f642b801a2d58b4600a8502427a0d63f7870a1419076314810e2ff94f5141c32278145030bd90ae2c28126421850642b8502403865641d880a294907e74a8f524559a5640e917a7de9059195c50240a90ae56a89863f7872a1c2907e2469771140d02a42b8b5600a850241d95aa2618fde1c29b8a41f905a118904a2469bd5140cb462d58826314902a42b8bfe00a9b8a41684627569049049c2f642b90861ef81263f285023f7a0d64278a52195956e41d892641f8ade711907e1ef956e41d880a1878712695917a73b8c9a7bd8b5e00d8b5600a904a14a846617685b61739839195c2f642b81263f285023f7a0d6141cc1e42945030498fca1ef8502429956e41d82f642185066e2904a41690a61e590ae1be82d6355880a3fb907e226891622b909e3568f523ad9a561b1917a17688d5141c50242981263f282f6421900e1ef956e41d880a42b8a622c085064168656427892635e8a9e41246570b48a622629aca3fb908e26882a24129e821e78e5a3629df5141d00e0b4835e2028a620c08b021ef8d561be879a40e89ea1418e5a0a6872a388909e268873242345071be8d560b4880a2988b0240e8e5a4fc8e21140c71633281263f2846a0bd87124218b5e00d8b56195882624a9ece412852a3318ca6634998613f85061408006185990e3a3967608d979d2a4c73220c9e15236c35e7d0472b2c283f5195ccca0bd90ae04986563f2471733281263f282f642b8bf2195d0767818c1d049c2f6421812621490ae3f787122bd83766e2905a1be803e2d986563fb87c626b8ad20d281da2c0801a00d907e05d889a05695d64eb871655683b657a47172bb872a1c58ab5214c7122bd9bbe0dd412704990a60bd8c1e42b431f1ef9aca2ac9619049c7120c7909e41f832241d87c626b8af62b481da421801a00d802a3fb8376049815a6ef8fde042904a07280ca06794550c7c2f642b908624d8a52214831e2a490762c48f52695904a0679cee41f431f214908624d87be1f08fde6df831e3d480ba0329a5641d8c3e2228a1641f889a374904a326819e23648532b88fed0c7cfde42189360bd90ae6df8f523d69b0e0c7905a35e90862149b8a403495b032895a2a09075435cb5e2d98b6e2d58b46867495b1ef87c202e80ca7fb90750bdc2f64279b86256908641f893630b8c9a3f7a04e3d49a56624819e41250532a7905142ed0d686390b919dc6766fd866619e969d6e1cfca2568fde0bd909e4218b5e2d98b6e2d58b463fb9b8641da18e8675b871ef892675b9b856e7cf5274a5b8742382a22ac9b213f5c1163f5549764890d2824a089434d9221a2a089256d0860bd94964348fca2569e2a403495b42789362a287be2d78b662db87c22d58b461e6895a04590764298c36222907e3fb80ba83854976e19059434c2f65259085406db9e70f4fff1ef90192b6cada3ff8aea4344adb2b88ada3fd5d8b3588b5e2d59d8d525cb5e2d98b6e2d58b4652587be75b9d8a695907e8699c25762d09e2499d8a423549741d9496867c11642942f70bda1a2867900d0bde1a2403907e1c4a1824238fde3fb82a229e82f6416803e2d9865600682ba00da1aa3f28176056863a54e61ab0fa9a85869cc9a30b61a32bd839a1c4837566cc3e266c619f0f99a85406dd6e4065e2b0b89e29866c7be75b90d5861cd62861a17d865c97e71a61932bd837574ac91a74a618f2619c69434c7be75b90d13fdc7be006803e00d802a75b8ff553dc0d253d618b34b8401861dad60ef9a85860c7be006803e0ad8731278c34e6b989e10bfdaae70682fd71dc3e6699527f0da927d19ddbf671d866219d981985fca7a796617b137a02d0bdcd6a0bd9e5985dc0f209e4f9731b8f952bfcae22bf61731c19c0d85bd5fa36696215d5c24e05f55775d595652adcab638f9b95516c1e25164ee756f957614c959d212c80a1f3889a2128ee623548bb3bf88b93e1c35629787ce05682a23e1616b7a38da5859d4a612097b166cc2e266c616367b9b55857c15a6d460ff3518dc9639c472639431b34d8319838c92283f484f3bd88c1084c0ca29682d20848d9a2134aa7351a0e102fdcde3888aa602f60db0d3a0da6a65f2b3cd8f1e7ca484f066892e20282d22139b41083c2d2065820e0eb5f1325d9c29617cc667c489d520adcea20a565f617965e16f98a5856cc6633148230f081cd166c59a208484729087ce245880a211615718a95bd84fc34e065a13d854c34e3e45feb0d389a668d83a1674d9d26e55f8721d899d73ecd2255f495b066895a7fa9cf93aaceaa38a5bcb2be89aa75b8d4668b8da63ec87be2e4807a7e18d6635782866f25d071ba9d05083d15e0834c1329b8d46) (ReplayFast.packedGroup 6 0x2e4c04639e485b0aa9cc51f7d5aa4aa43cb2bd9e4104ccbc23738b921f783ca0289e6604c9d562b447df2e4885a28d8c4629b9ebd028c0a21f74b972e584da31255ab4ab8de64ac475b2a08881161cba21618759552dcda0af54f72999cd9405d0163da535b4d694b952fc2aa0a79195525c00e6ff4fe71f081263778fe545ec6ea45e546f0a991cd2e3cb922e389d9255ca4e2559be1515c79e2b74f6b2b88f6950bc61a00154272e893f13d1c0922ee85aa3d144031008b8e36c535b4d6986d036c0da0cd47270a796e61c996c9508db4a0fc540316f85ce61c53f316493db55a80050bccba20bc53af536849263d535b12a97b149fc9b652f527b2a29b2945ec63a644456b15a80053c4c41a26c89ae3c4514710689b226b8c6e2e88b713c4cc6e3c4506b1219069158c562001406726a8a1e2839ada7af806622350c71b3889542ec9aa6914ea726c89ae3a950b70f083f541bc5860014b172ea8db235348eb5088b16500906e42193da1a588e942ccaba372506f2c5940226a89b67db942641b9421421c9aa26d9f6d41bc6864f6506b2eea005419c5ae7d650632ae8a0e2c74d1f2f08d1d414caba2839c55413c24a0ff4b172c59421347c9b226b8b8a34750430199ad9383ccfa8564b171a0869250988eb36f942d01ac06a80a48cf2838ad1069c8ce7668e8238381a51afc83a22c90fe30f91450ecda4e7d489d904ec02a00d81c1039d0421af83c277382320fe8b1628883f229f897218b862a04e88ea0ec80a6039857a13c50430f082321af8ece374503b0d0873a19d501f28fa001406ca426d850176b19035404ca860409aa9344cd12254894a4534d1345189624d64adf254a13d1afc3c208c900504ec2320f0813a34490050d0c3422b786be5a886925c44bcb2f2a08a64850072cb83f92f2e08e5254adf0d086be1a0868a5aa48eb2b488ea2c7413b08c862e13883c20fc83fa29f8bca0cf8a2602883b2070813a2b74bcb08c83c27998bca04c813a80a8add2f2c2320f083f20c983fa29f9dce07080aa0089e660b1a02a52c8af22f28d622c789666844adf2b783f93ffdef61ed49a313289a13b9cee63ff97de14e97c13ffc54e150987d3fdc7f209da0cd3fcdc6230b4fe700d802a0708cba2434d033409cb53f8caea7b44fd3298a061211cae62114fcf35ea0993d9c0ba51b4f370859ec9272ca4a2724acf2b18acd3a3c56a66b44331628431050c1427c64c7b0508c79387db020494ddf77f8125179c5e60014d8b2489e5d20bca4220b486b29c9c5d1fdc86a1fd4c532b99c6d30dcd662f38a05307cae24064a9b0b69fe9268c09e768465319499ed12cd8163639819125c4962689a2211f848e5fb449712c984612584a661344b35eb97aa12c97b5268c46e11e98e5249d53e552866654e47376678a326bd431f0fb8925081c77a18e879a0d782da1ba8f9a77d8a9a1cd419329189a22c0880a7ca41273fb82060498192421909e41f8a52226891a74a8f52695831e06890490c7daa6748420708190860c88c8e0019d3e307898a3fb907e41d8166245831d307c12608190863fb8c8e001832230d8fca41f889a2bb8c1e213c33a2134c370558fd12cbcaf62caa09e29f83f11c2c6fa6da42070818b2e0498192421909e3fb8d822c09aae4168d560b6870a3f2a0d6781a1823f7907642391a620289a26c199b51c2dc5241f42074298de606441270499062081909e1c2900d2ffc6fa10d4baf28c9c19081c20640349df35582d63cd43df2be927d081c12642187be1f0803600a90620da927e1eb9c1a376907e2be8a1628c8c9a246999e0f781ca089820608d8881064cbfe40390ae0648a7a4218bae3589ad637489de85f82fe1e48c9a86582ce6f08fee41d9b4e3f24c1f24889163f34baf0648bfe8644adf2bd8ad1277dd8a42b472b0d383a5064c192427470b2bd927d064d0ae064870a1ca9bb604990862c28b5e2d98b6e2d58b462b7906686389dd2b7c91a869a0951cac1266ed90691c2d0ae76290ae0648c2e86390b64218c9a1c2901682590111c2e18e1c290b229390b64218d62414470b86390b642187be75b8cca1c29a563d49d2a49d8a4e42e470b326a18e7099f4e413420741d908e7099b6649d41c72939c266959b9d064d0ae2ff872a00a80360718fca2c290861ef87c22eb89922a08c3622280ba1c2893606490163ff8ade28f8fe22c4815a3d98e1e08141931ef9d6e24d8c1e49d81923d98ff238782060558c8e4104c1f3fda0e24314193838893649d8f6638781920578c8e3f94baf24d9c6a2eb819a58e8b0a0fe4baf1ef801a00d90163ff90121f381762eb8fe11cacb0a266802a00d81c64218fca2d78b662db8b562d181162c2901e43383fa1ca4bff42b9bb62cbc1264184ab72a088891c2c19a1c249df045906d249c98a2cb48d70b4834e49e48532b8834e24d819a2378dde84d472b2489c411c5d8b6622854a5f2470b0679005195c3e20b88eb9141ca8677e45031ef801a00f8afa)) (q (ReplayFast.packedGroup 6 0x749e95200c15a200484b29089162125c4379985092b0cac23725bff0d3835647f496b2a1896956ac15a56a83813e9cd2e3e95bf700784652a8cdd61e48aa16e1d74216f974d6deca427cf5a6f0f99a6d4f2d3ca3765b4f24a9b4d6bedc1a6be96ad6d8cf5674a5afb35d99f969cc09607259c708c9429663c3fe2eb58433748c826d556bf5959afa62056af1eb8dd9589d366139542b70687ae28c9b79508d6265af85be5ab476f1eb836a1db484f248884d3f9c7c63f953cb32e8125432d0ce4329c612d6cb522d6457f15f80054a1c44661096ad365ddf235099b22a28d6236c8656365515f0a69a713eaca823684b5b2d68cc538cc89a06892862809c15389ce3234b8f8e6714aa3068a14127ac6c64d192a62a8920e38991960d38a626ab92d61e886fa51b89e9389d196483834e29892a64bc9e824558f52389933e4c7a04e74a91363ea932d389d20e7be8322457932e4c28d7a068880a4a189164c74aa31b18aa24cf931e38987ae6ab8dda2eb8dd632e83fe28c932e6de891a08d9c45389d2f26e29b624b54aa34a9934646586c67be932e6e2832222b92d64c2913606789df2c08a62728892e2028e266958aa2277515f2bd915d1b1d3421b19bfe77b83e60fb920e44d92a64c794566f092f26ab92d53c3d4220634e2b6e5931d388caf681946c746593466fd92d66ff8af61b1a0664838e223969f9a4a94e2329899dd1b1d31e4d193426ff9bf64b591964bc83561b191363889c424c24e232fc9ca238a870e3908fae6e59d721dca1251b1d2f24c78af64d186fa35582d629893426d2930a7da8bf26e183ea3619a66663981a4cb8a0e28687924a98c9a2c0880a6af9c2666f88aa3c38ad26c48e220f186c64f285be50a5c474d191964b586fa0af946e5bf5c4344d8af67bc932e4a997ef17d97ed6ffd3464d08de64cf5bf74658b626ab9b8a1e492f24839dc63958e4281e931d235dee670488d56f6de7e0658e116f5da360e340fb2a180fa7c8536b252893e4da484f0568aee226884d1b6c1961b69ea16f0c7a22b75bab79b89996e9cabe3725b9f066880a24b928537cc6f637c5b874838e624d15b6b3589f256d9c0fa7865b6374191956d3c1a26f65b2b84e9c196c8c90e0495aef381a0c56addb0a6ad599f05583812ebcbae667421324b82115ebc0fa5eb515f72e9f251b6d15e68646d70509e11166c6d61b68599487c74e0508ad10ecdcea0ec9e8e6bb402700580262a28a82042464f191864e840459355a85924875af73239af552fc2a2613546f52f946e45b5b1762785be5965a8f48d86ea45d58ff60e846e11d8f45574da8e574854a1539611574d5d263f5a8f60b97f2154958d5a5d6961a897f15fadace6f7569326a88923c547171c5969214f9a8d5a4d7ea60855bb54d96925a54b432d0a121566d5ba5665b033b99b0257a5b073219d6e6c2807a6e49b816c0c65e19998e56bdc00a00781813d1d4da14f94c52decb7a3638f453dcd6425f8859e5f145b762f85b6594404f0138f716b1c4662f78dd166ecb5611958871f199b9571d88e572854663d522f63b95c6151988537bcdee183522748b9ce24895aab14e855262e506753298be419983d6a9d46a583906656457eb1c585365fa5a8f62d853263c5a335cb974e14c9759643c7c21f188fe049412b04a990d688db0a36c4f2f3cb8439677db0e4a259db1e8a14d406cae640657df5f7980a627853263857df5f7987e15297c15f7c53e14d97dd5eacafa34f8dc95e9d7a65ea85365ec583b60e983e14c984960ec54a14f983966ec7c268c8125636c2be0d04f3f2c08f3d5b6c93e30756d35b696d25b556db7ab96d35b4868663656d35b6865a5b458db19898d966dc5aa60f59af1a5973935cc9aa839463f2da8d72010863e34a598736f9985081c29e0815997005803a0b1598734a8e4d008c02200282c50e4c2aa2ba83926eb59236c28da9644c9421f388bd643c05a06056df2be882b6808829279cafa27956cf14e96d25b786665b549db27696c662a867e62549db27696ce1989899276c69619996c120ac82a27658e7563853a5f558d30039cfd502c666502405f0cb805e0ad58a700b8012060569314e9691622c6a65b585325b1584f1f3893e6c8428752582867265847358a0d1606d51269958170b48a5630747ef1fb88855fbcca66ea56870679d691a6c69a5db972e1a396851a6d7ee5ca869a5a057ef1a0868659e57db6c597da1a7868a5ca57db5de86825ce57cb5f2910a25290fd5f2c962253925d5edd7460fd57af2a19ba55e7c96e33157130a899da6cf56ab0aa9cc13d7e04e0b49a8d384ce1238691563d7a1320e7451f1488c7a14783722b4569f0d39b6d59dcc32665564782a96461e587a247e56477f391f552bc12e52b563b62a8d8e62951ef28891ed57ad5ea58e98de19797f158ec69219997d957ad8ea5f7867a63546b778586b645455ab6778edd1d8c7ae1d841cb04d81c952acb8212a94a939ecb3a76f4c4b34e8d29) (ReplayFast.packedGroup 6 0x4ebc04e59a40b34eb947d02bcbce76b80b202b600b2f6a00a7165c8f7238db1784cdd235e845930dcef230d8465112def66b141eb07a84495b6ca4e5b659bf2b49e1204f99bd801c2aa1b160033a692ad7fbce9a1f7563707896357ebca860ff5f877e198f116dc5b65d64e7739d8d9a5db55ff57f85ba56881fa62d55ff65581fa57f4cab32a80e65e15777176977566dcc2e1f7550755781de58d53af4eb960607796694ebc1fa07b95314e5d66a16f98b541ac52e18a45ab16a939641a4e9b66da12d0bec2fa608446f11b97e1121d3ae1218482541448b6128e9a52e447f122848211f448b536848a638446f11c846e638408f7c99fae5f84047023804540bc11640b5fe3523955e07e9781775d72e5d084725db5c1f0ef83f56e1ce6a62b9b1711d825611e59f356494ba07e986962bd2524938de649540af02b99f1447cbda76e911e117586330d8db22a08111447c01e6ab99bd37ee03e37e8305445d11e3799115615ca0670784f1602cbee83c54fb53285ba53e54ef60294ed175d706664448f175848e64e8472609547f540946a079947d53fd80a65994ef21094fd171c5c653b580b20d883a54157fb6c598555f1d532592966e2e096415b9ce765d04bbb6e1963511ed72e5d0847a5e145d323a93c616f941d012d78652397422ee8049171c5c659285ba59445c717485c660f56a359897fa19896a1598c65e1a396e553bd66261885be62b44bb5f197b216f9641123c48e17544a7129982652984ba60244a753b84a2129950553bd93a12a94ed75fd97662e85ce59b448f123847a602595f58395a217395314d6d60e56485c25684ab750085cb17280e62ad4e77557972e2e0cbba2e08c0239d9d7d11dd35a11d847a12494a5012cb8212a9dd6012578b532950a173947d11dd826541847661b4ab75e29741172cab6172987216e98bd2add8ae65785c261845d761b97b21299855172c5d6172983d264c90e2ad89917f3d5920799649500d40261c983e1739649500dfce50085c259c5fcf62f85da59443b329983b17eec3f65d6452b6ab85297ebc476536444b11295c17e1c1ee5955a1f47591d237991d9016c05a05d53734dc91d5043c01e003810d050c1421b59a1d054df32054405b01684e5127c49e11b8486609449f5ec849e61b5f7b2f08bd236c5f6f49485fe17b913d7d6c06280ba1697d3d8b616598693f3c93e658486f3f3886d7d0c1ce7069d917cfd786121974166dd9b6594859659259b716799b57ced47e16794c97ccc20207d96057c6df1a54081f251f5f2b13a8bda80c45b716d963560bd7b259098262de982d011c0460354dfb37e8da168fc1367ce58774c993424c4984e4d256bb47191c24728846473544f04d80a1511d87661989be5ae415351a81fe05441eb07a946a078947d07ac1ea07d95314f9c1f654244b712d848261b447f11f94ed3a6c4ae6154607513944626f93e5000d4ca54294ba16586063a88e9a1b89a3e00045b707a948d168c5b6168859e59c449b12694a612d9825126c49e12695057c9e166126846e52e5f1b08081ea59a5283319855e147455b31d855a4a05ee70788ee17b4dd926ab83957b3c2527b2c58205f5eaf3419f857a5ccf627554c32e8857a5305e8f2e78e1579bd2da4aa84464935e674c8933e1f3930d70bd1be46d879646e537346d85f6438536370b93622509371456c94245640cf437918a033917576dde6676d81960689131799d0ee482819e47c4e8b31b8e8a687da1e14a5e5f438819a4725e5b4c5932a1f39345790d0ee0569205786d5e660285426275a3b14b9cfe2998af26b29492262824e098852e68e5e072e9932d77fd3121f3932577cc156059912d60ad82a583854262f5a3b55a9d1668e598b26a9989773cba64ce5dc7806955d034ddc643d80d244a5dc703280c648f55ab0a895a976fc19e71a5da305692415e2d78a170974d656ddb209b4cab62e995a16e986d112d4da07796550accc620238bbe170844a0ac8ca93bbdd3658243db1f087c60499e5a06e890e37383d9207c81e3bb9c251d8c78a1d859c76718bad766c85e3114c132ba8c110d4ce560df83511fbc0f21fb5d8f34b9b51762da5675a503340c8731756df3270954ab248a0d9362c34e362548b2b19489340c23a340433b2488339012c04a52a4c4b3578c496bcc0726bc4cb332d8cb232e81262dc5d3f30b8cb232da00e0499a695e4c9ba5e45d2380d9fe1101c492101548b2afa0a151ec95e7ee458f01a858d516d47a52281ea516598b04b998973fda022a44b8f2e38c456dcdb728435cef0da87ae82c83de7e05c6b2269c69036c2e20f89abe0365ceb81d8d0e3875cdb1e28005730c6160015b231f087c66c85cbb34f8869726cafa8585c6f74192dd596d93e62785ce59651670fb9165543c73a543497b049897a6435c6b2458c9d717e03a66a4c132bb931d072dd6e1ef8c1102ac0aa23e81c9715c07e2215c532408125711c36a0fa8af66998b2a2838a1a2339abe))) (q (q (ReplayFast.packedGroup 6 0x6b584f60379ad23698a0e36e9e3268283c607541c709b80ee03f9ff23a692ba4af92c207192b5190cec60008c6633094ba18fc1ae06e81b65d98cc22e884126b58d6231989d6693842a3f39a6a3fc8bc66fe863e19087b53f3cb6604590ce86690be43687ce3f350b769a974642d54bb10481f209b9a6a1378da53b1c0023198ec652e8cc62f094bf78984ed52ecec60008cc25d988e613980f64fc800213a972275b9ad63c499be36e98d9511dc1e28d4ec70008c663b193e73318bc23ea4ec72e8841235880023198cc25d988f275789d66938e9a10a9d6e4129a6a2f1929a4a792a646d87ce0aa8ec65c2539744f913a37991414e2d19a1be92d94d6d35a00053634e598694d6db5e27553572e889d5498cc662f08e7e33188fa1d6525f13a84e62f09ee9015c056570525b3a68eae09c50672408dba40bca123af50236a8944616598b25b289be6304fab611898d3b5c41a3a690213a8cd623ea4e877ee8ce65e1428f0a386453a0d46e61d4e0b69a9921368c0e67f84d5f7578e99336d5fe53e45bb61a98b616e9955335d25e498925a7af87ce1534caf65b950220f9961318cc662a0973e8328bd61224c5f5e18ce65d64b7b2de8cea33898f52f1cd2a6684bbf049898e6c28fa92ded8f2339996d2ddd3564d8448b1228da234e902e69a4ab71238005079d4ca15094a5078c49e2e8843d04ac12a07881e5172c5ca57049c705689c510fc49e011806210f48830899f3e5d647d333e8cf213a46e314e9605183d8ba14e9609153d602619981e2e099650bcd176490923e49394be49242ef0bba04507cc7c21f19c5104ac1f254c411f6c89841000c002047860e757411f0008c6e106860e047813638e8dd235b8d766108c92867411f15380021b8846a6c88c6e1068dd26109b5600182f22e28b9a04a811e75446e3183854e30b8e6a12798ad047c11e36395d1183c60e00041e759581e663c460f1069c4a323803638e454f000860e2e8854d183dd826c885d731b841a6f7454f000841a31b855e7609b221539f161b8860e78f9aae1898c2e1478dba13c825603d85d65db46e3000855e18a860f000841a73a454f2e29bdd05acc6e147411f754811e2dd8b9a574816a153984a63e96560249775153c54e60b41f357081f258146030079c71172c49e61297e22e098f516bd6365d6416b57095922de9531016d6e65e140575f8805a59598ee01480563828169078c1fe0789669164c94e4d244b7504943215393b505cc17212d98f27cc950112dc1fa07f94d905cd5c27cc9469047c11e05c448b357902e6c2448715e9a4111fc062723400330b8001011c4860119849016d8ee22c98f1000c05a000806216b9a523748d7635b8ba21048c8286798410acd60a5819d36253938905cd8fa33398f5000c002172817201185ae13d98ad05cd84a62098fa53698f61218cce0ac411f3368ce665d40471218489000c05a17285ae000847e01181da104859262b9a7e68587d2088896e0499842001817233698be14e960d011c00207685ae172984a63e9dca536811e5708e6a11a9d963a08e0201188266848bc6374411f00085ae172805a10c846a3358ab663c822216440036c9805a12d846a16b85ca2e884123749a7e35b86e20008cda045987262f960e1838c5e165811e14e8601000d13e4d681f6532853a00047d33748a2a285841264388826109a011b8d84a62098fa77294da3358bbe7658c622ad8e8663c8ed626688ca32b460f4f9960d162c58a1f444b716b8e69122c4b652e417305c860e3a886e26a9853a419447f11f8489751cc8e694415305494da57081fa63c5b27016983f162817d16bc05a10485ae25ec97a712535b583959256882b251a4cd7335984916bc05a172935a16b84123238dd20019b2605c90494d6c5ca6c89f2505cddca4d6853a05c45af01ba10905cd83e16b98bd016c05a17293f205c9d46164a01b08584e5751c05a17293f225e9f266eac21a68ccc8e446da3200151174459119335d88263e82b25364ab73358cea63e405b2ad817217293f216481220164ab760985cb1728ab666d54033388cd665d41876ea94022af8185500cc9631a9ba9172d4021729d45500d402751d04673a5b5f2e6a059609dd464fc543f609960a15098b9123d1e65574473507941211c943d05cc1721238c2e62b448f12381721278c2e39a45933a699b511bc46e61241731239b5e164817225e8c7e3219f874099bdd05ccc7e3238c8605e81726f75f3b17990f56d7c48e1278d066439b5e7c9ce9a37490466c95dcb612988217098f9751cc8e05f449f127984a75198f5023c08e7c998496d7cc8e001956a0489dca0859b5d772c08e63f97b1123c48e77285ca66d58433249841772c48e3428c8e188822a11d85ca4885dc769a8dc9123d40266d848e4089ce9123cd0a12356bf02b9dc9168ddc65d644ab16896bd126c49a5f894da12a98f5013d4da59598e263b98f6366804d7c6df3a53655077c69f86536547f541948d) (ReplayFast.packedGroup 6 0x7fe82fe0f142b33198bc2498827a1ef90b509cdb5e01580020098d626b5826e09c82b22de89d6800856612792510accb8a2f08e7e6ba9b6621e88622318d1e5114057009805639a98ae12780462e8806208b810f10e85667fb40570008c6601588f24f9405700080260158d6204389d62e888a64fc849e2a29d0a6bb92520fd8e85043c00200980563ea8002009805614b82de33088e625b82b210a972275b88c6324852e6b58d820098002319856666f849e3358dba12281166f18a8a0439ff910ac0260bcdf5a4fc42b33248002009805631980460ac42df50793c650c93b65128ce67b942b32318cc202ac96e016c48a2a28a6e0bc91ad015cc662e28bc239f896e21c812627588c631c404b3178059009c0560098582012821e18a404b0158026160804a0908629012c056009858218a805600980020128582156840e6179aea2e78b9a6e99d4a2848a2a22987de63185924d8404b160825218a4027015846a00080aa0ac9d820b7862a14b857a3248d02012802610a97825e197423388e7510ac7de000862a3409d8231980e632a85ba3758ce22f48d6e428850d009cd626b48da66118a060098d3a615a0120068ff1012c62a14b842a6b580e636097825e1972e33880490b7c2de01582b208e823202a84bb5e097865db8ce236693510b7c05618593590acc0aa015846a00082de18a852e157857a324859615385c61f793965fe98c64d884ba3669fce3388b820ac937d171c1f23589ad23699846281802629b8d3a7189c02452970e608868e64d459701582de18a855e02a899e153810261187de0ff8bb9153c0560b7862a15e80aa13c450b2678c923588dfa0c18ea268b87be1428d3a00599a10b7c0aa015800218580060b7854e530825612397825e193fa5db8ce236692824d48dba369454f15380aa75784f1153c54e1f782de02a98c64d88ce24d48d9a5fe4593338888653b9311153c2de01586160008d62103985e2e688a6137dba67d942df015825e18580aa000840e2e884f1054cde6476921a6f892e102ac05600084e22f08e0e02a9d8223c81520b7842b1f7939667c8da233642df01581520008bc238380aa23c84e26b58c420399fe244f97827f1915a344415301580aa76084da18582322ad40ab01580022f08e0e1388b8a02a862a0b7855e05442df0008c6602c81f24e582de3f19dc50b7cabe41941532f0899e31087de4e585d2171947e3739a2a76640ab1859ae9015c00201580aa0548bc23308b7a3ab92ae3a684f6085a049054c05658c80aa3ab81522de84ee4d9a001054c05658c962605441b75d0975a165974d054c0563ab81520008c6658c80aa07c8e9a1f78d6231084e683e97464119a69054c05658c80aa0548b7a13b823e085925a4ab41530008c6633180563ab963202a9aea05b81528068e99054c7de4ab97667089d6e4aa929e4a692a67df926d02ac056000963202a8bc23309d9e13b40ab015800231980aa72d899e3ab8e9a1f7904a358a03e31088a64118f0502ac05658c82461394057000805606d81524fc80aa2f08cc22f48b7a7d0842902ac1524fc841a00081b601582de7649dea04d84de6ed80aa7b184ed137c0023199396143817235b9c1a7b140ab3c4800277a8c927648c6633188f602a841a3589ad6153875204c99be3f383c736e8bc50b7c0023198cc605493f210681b601581f204a83c64e5415306d80560008c660548cc62f08b7a0b7442b04a913d0b7dd5e4ab932644f934a25382dd054c1b60159d5e05487de4e582de05c84de2de85924c94153757800233081b60158bb223e88f6054984606d8b7a0008c661048ba275789d610a9b823f39d6e69a8f062a292ae0af93264d282de4089369054c002319805606d84122e89d5e2ec9ad63588c421378d1e04c8fce054997a69a91365d191120af90212ecc12a3a6911106dc05600081b64fc899a72d899e33088e6153939607a9eae13a454f1069ad63108ea236e8ea666f41b70008ba22758412015800231985662669cb62678cc23a687de4128c4269a8ea1015c00206d805649741b715380561f7800231981b63318bc22f58b7a3578bb277a82de13d80fe1d54bb315982de1d580fe221888e29a9a451d5d35e4db937a24593850b7df4e63c41b700080561f7854e3308d5e23e81ae06e81b62e8841231989d610a850e26c8b6635b97aa01082de13780f603f8b7a3a042df09e83f60b78a362a19a15153c002319854e3318bc252f8002319854e3318bc201587de7578e9a08b84f5153c0561f7800233088f225b8e9a6849d5e13a450f324a19e66841c72d9a19d015c1da11a80023198d826b58ec607193f21d58cc62f084ee2de80de03f805676481361eb81d5015cbb239e972214b805615397c6143986e5648c0661a475707193f21068ec66b580023198cc25d9864206b88f67649dea7fe87563248c4a35c8ff27af8fcd190c1f20f1da6a6e9902e24041c73b180023198c9a1908cc62f08b7a0718c663318bc2)) (q (ReplayFast.packedGroup 5 0x33e84ea000802633e8cf609b80ee751404b63c966a65b8ee261a4027009804a10c805639a98ae1278476160824218c4057009804a10c80020258056028849e0239cb62de9f6e49997ca63c40a3015802601280966b58d6210c80023198bc239f8a82331810e04880a236d8d1e11c9025043ceae10c808e3a685fe11b4057009804a0258432015849e02382222de9251023ceae3a69221015c02601280960008b8a015808e08592626c7807204340971608625023c0026ba8002009804a01581f239f8bc2319856e3a68cc67929046016cabe771405739f843205282466bc896e0239d6e490924e4919ce2492404b009804a18b8026012805a0159b85016c57a18940570128026000862615e805608c823a08a809611d9026318805a4948b765e0405b009902632480023198cc2016409708a823a009862632480023198bc239f92623318a8202580167c8810f755a0fd025c7be000802639f8a822f08c6631c40570128026189857a02580566c59025015c09601580260128626324857a157800231980aa2f58cc204c825606b847a04341af2a08ea221f8d4641041330008c6601280261898c9202a8cc215e855e11d8c62043d2522dd936248840ab07c8cc63c19a6a137409701581f2009804a189857a0008c662f08e7e3318a8279288162af9ba67718d460058ffa0959dd640940570128026189857a000825e0158476409804a009862615e825e000805611d89123248c660258cc22638bbe2a0a04234b8d461f291ae304924a490924e49189c22268269025c04a009862615e825e000805611d8c9231980aa33140573198bc25e78e7d012c0260128e6a07898ad012c04a00980026b5810e2b39cb60158d62360852e23181322de9f6e17281ae025847d06bc172011910904ccd623198bc239f8d1e3318a8223e8db604c875a51382f1043c002358804a0438b3a2e88b9a22993f26e98a1280f9c65043c00201289d6231810e06b812a09ccb7a44f41af0098002319899a80f8cc210f8489043c00200989d62318c662f08e7e04381f269a9ba63288cc5043c00200989d60129eae07a91123a6856602390f5012c0260128e6a62b804622080260128e6a62b849e2e88046018810d012c00209c804a015ddea50989d5012c056000802609c81ae3588d8214b82b2025822611f849e01242b30158002009827206b8b7a011925106bcace6b58d623198b8a2f08e7e6ba8cc62a088c606b8d1e0ac9b6603c9fe676499be) (ReplayFast.packedGroup 3 0x31e84b604f8ad21068cf63878c8636e9e361469acd023c0de01580262e8806202340df01580020098cfa03784323ab9baa00080260378eae0528cfa33c80460158cf63878cba3b58e9a48c922a7139225037c0020098cfa0158cf63878cba09b827a03793f23239de9037c4122e89e360f09dde023cc8e10e4057000802633d8cf233e80563ab808e08580fe08f81ae4468eae3a681da332852e0438049015c0020098cba33c8cfa01581ae13b93f2037822676481362eb81d506bc0a203b9a5204ccc8e009410f4a79f764aa40a30098002023ccf233e84f5015c0260008cf2))))) (ReplayFast.packedGroup 0 0x8f009800233e808e4fc81320018e3a))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,16385349602364),(1,88108),(8,55650951),(9,16522788555836),(17,4185967233096251433),(18,287705891686375561533760493584),(19,287676877466272253760419942416),(21,7894241335910972),(22,4493834204706601122),(23,21648188553),(25,31193931973),(26,55388813),(32,15146926027397),(35,7894240927750204),(37,32258740365),(38,12528190827145),(40,7894241335906364),(42,308828484983520621478752109710),(43,4331669297246851239),(44,3753619328916813841),(47,1018473647945519507741355025),(48,1876493624525753364),(51,7048439728713737),(52,13766481687049),(54,1995748864086720455825),(55,7894240927748156),(57,25682068111),(58,1118157804029904973844),(62,7473338832462468),(67,30117241390),(68,13766483845257),(69,4367733418503521393),(71,31989253262),(73,105667),(74,3753621665648506897),(75,29583022731),(78,26213949583),(80,8248289593491115),(84,2290680452577843257391),(90,29583038635),(92,3753621665379022865),(94,26217619597),(95,45162637),(97,2217904611377399537806),(99,30256763552),(100,1118157802722487996950),(105,524930602805904386298886),(106,3501489495608205956),(108,1071499419523515951116),(109,3392911073903409199),(111,33472999081),(113,4331704621484574370),(114,33483500194),(115,27690344591),(116,31598945434),(121,1737062170266246060552),(122,3392909146262108177),(124,54625934),(129,4061839243801),(131,1043558275920834343441),(132,4262747667444241),(156,2217795960591662217232),(157,32939020485),(159,15238272583739411),(161,4223124271857216132),(163,25012299415),(165,23932512403),(171,1968078748044876128906),(175,55652501),(176,2092772301328890390),(178,1750392832935080982),(185,16933632422535),(187,21516592782),(189,28639587993),(190,132068792208619169397109468176388),(193,2300951271014705209480),(195,33484300969),(198,572496398676731497819156),(199,32405533329),(200,63292105),(202,85655),(204,4494115958587740834),(206,14536584854256145),(208,32798492820),(209,11056284949046301),(212,2649200687825391204877),(214,32805857988),(217,14252096437905),(221,29579113630),(224,19524392069132),(227,9997661137811994),(228,4263158238950412),(229,32125832847),(231,19657937923086),(232,19662099985430),(233,19662099985422),(234,19662106279438),(235,10066995192540174),(236,7931630645760165),(242,30253355680),(243,6238580965450381),(244,25543392915),(245,6038981728046451734),(246,7613246185745553),(247,28639590047),(256,17144227414744),(257,1035020967602979360265),(258,665327331016819347974),(259,32137896620),(265,13833995626641),(267,32122162831),(268,44124813),(269,4087235841634838),(270,15691170269828),(272,18960943121),(274,62475910),(276,32932193941),(277,26749511816),(278,47796391),(279,30914203270),(280,123436),(281,30917873286),(289,61170341),(291,3392699554543466541),(293,15966584522793),(294,4185967232827815977),(295,4185967233103591465),(297,8175715633625129),(298,4294053624691587119),(300,8600951751733284),(301,3807664864129742893),(302,4476031050538106940),(320,29046965912),(321,14458119876249),(322,1178087050971667844374664),(323,4367944799882402466),(325,16861283309733),(327,16109940594859),(328,31452124810),(329,27295045803),(330,31455008394),(344,25412061740),(346,49632812),(351,49635884),(353,49629845),(354,11358078573188),(355,49621645),(356,1135511532105229603742268),(358,3898512979292679847),(360,3392910383212689425),(362,2021310365301755407),(363,3392910383461179917),(365,3392910383481124881),(373,32003687595),(375,2787496765994171126798),(376,16591648799896),(377,23098318353),(384,13764334261897),(385,4402950633113561660),(386,2021521471400058893),(387,2143215010448046842413),(388,2038623142391593497),(399,158120184264117116698316360719932),(400,2300843113155121988750),(401,25012299410),(402,32529542323),(403,7754467668475538),(404,8425243589311155),(405,27019522705),(412,23933807165),(413,32795871380),(422,25276006548),(427,4263158246033437),(429,16798213057224),(430,14535413810881574),(431,1140241964984238180669961),(433,17074698102813),(437,7755020648674987),(438,1043683847845039055372),(440,1921853021903292488235),(450,2183829455355263513),(451,221977),(453,3753621669412905005),(457,889449726661424526932505),(458,19662099986958),(459,11052161512006698),(460,30254925972),(461,31992922271),(469,8459670165446737),(472,25145465503),(475,25145463967),(481,31468118700),(489,25146769038),(490,62486199),(494,9330740770671108),(500,16593516317860),(503,33349025838),(504,8174891275718697),(507,8178539054834309),(508,30657319109),(509,14596632305833),(510,30654171780),(511,16864778488452),(512,2995972832769041),(519,293080321850639226738347076),(520,14181890072719),(522,15147331836069),(523,3981685824983572),(524,32928516757),(529,4088545417140809),(530,2996110820121608),(531,5439181568529),(532,3876957330356753),(534,10104592007445018),(535,8671395412546198),(538,32805064857),(539,32123213479),(545,15970888681608),(548,15147331820165),(549,32125832838),(552,16386830994574),(553,33484819160),(554,32132142730),(555,32405536401),(558,7659361836674353164),(559,22825623914508),(561,12942929381004),(563,29584888986),(564,11759152459977801),(565,2038411894682565145),(566,2038411621419466262),(567,10105486972067342),(568,32805040788),(570,55399466),(585,8597238757468172),(597,2039044939580194333),(598,8774331637441033),(602,16589229740697),(606,32408945809),(612,308823616131027744114645998728),(616,32124522121),(617,9999035523676692),(625,1389223599745016328),(626,23380213643801),(627,30657317525),(628,25282037402),(629,32275024044),(630,16791487719466),(631,2182526808952676878),(632,850137609374258180628),(633,32805062804),(634,17070924277789),(638,3027305320353377849926),(642,8742248554809544),(676,15490522110117),(677,63824044),(678,1749582217047980564),(679,4434960975497289247),(680,4435523306564369946),(681,65389269),(684,28505313861),(688,64059547),(694,33479034461),(695,2038340495146236433),(703,6676542143001),(708,24202299093072),(709,4440178865802946725),(715,30253595792),(716,12674635349135400),(717,3753198971332629061),(720,17075106320552),(726,32677945038),(728,97463),(733,15420864127569),(734,8177093254898236),(739,2291727934576021056200),(740,969752721797568010761),(741,8742248285561509),(745,2784864855931409),(747,49103007),(753,4440142851686881954),(754,32798500004),(763,65392839),(766,8494925140278424),(767,2183829455354737174),(770,213845),(771,181077),(772,55622173),(774,8777846451187913),(775,1750498386051349014),(776,4367733621030212258),(777,33479309520),(779,127726),(781,17142332076678),(786,65398450),(788,2996179539890708),(789,17074703667368),(790,15491462938257),(798,53303467),(807,11757088458445326),(811,2143576216514745897532),(812,16662522611874),(831,14678216110543884),(839,32139224738),(841,25550220467),(842,33081648818),(854,24202295917081),(860,55940250),(865,30253334161),(866,1425851493431651345),(869,17143403721361),(873,65399016),(877,8670227180917398),(887,63276689),(888,7755020647888543),(890,6415673073933960),(891,12709261494210576),(892,2183897761444019738),(893,219983),(896,207625),(897,25143891615),(898,4493834208067814562),(899,32138435761),(900,4921350010118616078),(901,30654171789),(902,217873),(903,63283395),(904,59078303),(905,1329286040473460222238768),(906,5123554044072440849),(907,221981),(908,4434362222285438490),(909,219929),(910,45176458),(912,213789),(915,16662520235170),(916,16591650635409),(920,16255839775),(921,221983),(923,2253679302109797833253),(924,16792832002196),(926,63033004),(927,32139219112),(928,8459670970773616),(930,29583045803),(931,49632923),(932,211759),(933,8326485389846),(934,3392911073898690607),(935,8326480686621),(937,16868410238626),(938,158489),(939,87693),(940,19318233638924),(941,211767),(942,13834129845393),(943,65399000),(946,211771),(947,16452047937679),(948,25682597543),(950,48847019),(951,23376050819604),(953,6204153847115821),(954,13237654558650423),(955,8175712408467468),(956,33481125529),(958,213837),(959,217933),(961,2300843185038520583330),(963,15491462937752),(965,15146515765892),(968,2093088960677688345),(969,215893),(971,8248834239844517),(973,21243959945),(974,491976252532953694112836),(975,14680278366460442),(976,276136600307031751799606276),(977,1737170467761924885000),(978,215929),(979,25010984615),(983,1750107985870594574),(984,8326472806934),(985,13491065852421),(986,24202294082065),(987,32400839881),(988,1737170469698690637348),(989,4205497314038876296),(991,1750639123141246489),(992,1750498381620848652),(993,1533938094405071377),(995,217969),(996,4087236378506265),(997,45176463),(998,3241230900935193),(1000,28494080647),(1001,8626229899967002),(1004,33484826837),(1005,27952979976),(1006,19528694905364),(1007,7568867561991580686),(1011,80957528168129481646374994475828284),(1012,19257708261908),(1013,586255627069774972821512208),(1016,5849485163033),(1017,63276702),(1020,8777569419494562),(1021,8777842688102597),(1023,31993984158),(1025,27959573648),(1028,8177095811617433),(1029,1749969175347739153),(1030,23380213668425),(1031,1750392625841323537),(1036,1569904773301517074340364),(1037,19661701529105),(1038,16793237014676),(1039,19661701529102),(1043,15416961609869),(1044,32405563057),(1048,59090640),(1050,32258727981),(1051,49629740),(1057,55397013),(1068,64071356),(1070,55413413),(1072,1811173830294194124847),(1073,16449637535366),(1074,4367945143206862924),(1076,16792832002105),(1077,63029443),(1081,8735635601119757),(1091,28389479824922),(1093,8742247054990352),(1095,32122949799),(1105,30925477541),(1108,32808217236),(1109,211743),(1110,4040299593911800336),(1111,14868008996885),(1112,32810025081),(1113,15490524983953),(1118,6626902088117785),(1129,14595412521561),(1132,19661164658193),(1144,55624285),(1145,6626366317419021),(1147,8706993438670490),(1159,7755020648150699),(1163,1811173830293925683245),(1178,10104240880494604),(1180,1154336520415557232638476),(1181,47270111824),(1182,33484271257),(1183,55407795),(1185,450581501902331550327656980),(1186,19253279078937),(1187,14818671324571656),(1237,32274995365),(1244,32250028572),(1245,14317584984144),(1250,7893826725527609),(1253,17074701279248),(1259,132068739053773169745851915968521),(1266,63276734),(1270,6626779710703756),(1276,12942928595084),(1280,8389848738341436),(1282,7436156620010020),(1288,1626381777028373306900),(1290,49102478),(1291,32392946220),(1295,2143215012102157662253),(1301,2038340288987806225),(1302,6203463699599377),(1307,55652373),(1310,4903897251463311889),(1311,3392346196308686865),(1313,13150432346767),(1314,16452059739274),(1316,59091616),(1317,39922315),(1322,2784860963088401),(1323,15146515769997),(1324,16935246204054),(1325,1959108487216916369980),(1328,46484105),(1332,1921998196476869644842),(1338,15831162245287),(1340,31585291913),(1341,8600478255755410),(1343,4186249528665739836),(1345,3753621665647458321),(1347,13150835009173),(1348,122073),(1349,31319215759),(1350,33347166887),(1351,1984826306456751172),(1352,17006110003857),(1361,17142341011592),(1362,8600134105508498),(1363,3068228997557279244),(1364,3392699276957342220),(1370,6626779440683053),(1371,16588423123601),(1373,4185966819975155757),(1375,32528492181),(1376,3753621256284446765),(1381,1071571583011993445396),(1382,3212767088534905901),(1386,1533938094539289105),(1389,4401504215877573157),(1390,1626381706659359901716),(1393,2143215223620707049517),(1396,4402140014942677037),(1399,2143033809622492789265),(1402,16791489300528),(1420,84621),(1422,8600952557039658),(1425,25012288575),(1430,4294053208595132463),(1431,4185333223974268975),(1432,6626913899541029),(1437,8706303695344281),(1441,11759356201950737),(1444,15147331836045),(1445,4401716975675662372),(1447,8326480936477),(1448,6626916070094905),(1450,6677217950225),(1451,62486175),(1454,7473269969047580),(1455,8460291596177575),(1459,2253715542553274361869),(1460,12943198595120),(1462,1750110876922034710),(1463,29046954149),(1466,8633253144390826),(1467,2217904083132399296654),(1473,8600954972960825),(1476,785375704139084082193),(1489,33484826777),(1493,28096676493),(1496,12943195455636),(1497,17138985554577),(1506,2198555242810909416968),(1507,32798490772),(1508,3752630241015898636),(1509,64611023),(1512,28097976877),(1513,1737170469839078444068),(1514,63810236),(1515,15970754441873),(1517,8777846449324702),(1518,7930867334583430),(1526,32798492832),(1527,6626779440640045),(1530,4404008780997158050),(1531,3981273231800849),(1538,8776879538786952),(1541,3418389980396057),(1542,62505632),(1545,8492376602003600),(1546,2198555244323287889965),(1550,3392911073873251365),(1551,43327629),(1552,31994763938),(1553,65392841),(1555,6677217972756),(1556,2092772301059929108),(1559,32275012780),(1560,2301059357881287909513),(1566,16798737560114),(1569,32397664910),(1570,3176525667124664869),(1572,11759150178277902),(1577,45164173),(1579,17074701291560),(1588,55650955),(1593,2253571004612508670500),(1599,1737170469835320349221),(1603,62496963),(1604,11688988263092748),(1606,33348768424),(1609,32273713197),(1612,4401785682935695884),(1616,16591645654673),(1622,2125128767383382858892),(1623,2198555242811446287884),(1630,65383100),(1633,4440037298573501602),(1634,15147331821709),(1635,15418303262864),(1636,17066897764409),(1637,55658133),(1638,5588619562387009046),(1639,9996490889242641),(1640,16661034392226),(1641,8742592823282888),(1642,25543124622),(1643,8596278273656853),(1644,17133874262673),(1645,32274759726),(1646,26220252806),(1647,8424211452886699),(1648,15489718391438),(1649,25145196177),(1650,30253355662),(1651,5984022706571452940),(1652,12425382807745553),(1653,11759150178277958),(1654,2092772300393561629),(1655,28942725298713),(1656,93759),(1657,13835339641494),(1658,13833189533832),(1659,16455553885338),(1661,1792762621681473227908),(1662,16524812852395),(1663,59085472),(1664,51730597),(1665,48846479),(1667,16517133819961),(1668,17074703682760),(1670,19657938711054),(1671,33349025820),(1672,4493834345506768034),(1673,32932193938),(1675,65383060),(1676,4348096820225851452),(1677,147229),(1678,15490519999021),(1679,11773486375055),(1680,31319218341),(1681,55675557),(1682,28506688165),(1683,52529829),(1684,45173380),(1685,211791),(1686,45174949),(1687,46485669),(1688,146201),(1689,59093152),(1690,8777776389260450),(1691,30248091289),(1692,14179201261193),(1693,14868010840724),(1694,170825),(1695,119527),(1696,850138490570293909512),(1697,65389216),(1698,174879),(1699,12529533219368),(1700,4087720777101846),(1701,19527755643418),(1702,9997656972077073),(1703,32405557920),(1706,4185966812435077645),(1707,95927),(1708,25146769567),(1709,4494080773546411170),(1710,7984500744212),(1711,11016496292491),(1712,1748489366777371660),(1713,31991615110),(1714,59091664),(1717,127678),(1718,55675524),(1719,14642206966562318),(1720,64078524),(1721,9893138809500692),(1722,62771884),(1723,25282042015),(1725,63249031),(1726,16520372377247),(1727,1749582148462719508),(1728,2253715544081100203565),(1729,2301023645955823060117),(1730,8777913827689634),(1731,215833),(1732,215863),(1734,59089097),(1735,55675533),(1736,62490254),(1738,16586537778841),(1739,32400817809),(1740,11056284949048861),(1741,32405536913),(1742,33350342356),(1743,9857472864203286),(1744,9856648229432337),(1745,217935),(1746,30256763537),(1747,11759356200902175),(1748,4087239075467788),(1749,17005177570466),(1750,30256742553),(1751,127717),(1752,28600344550989),(1754,33469066398),(1755,8326480935450),(1756,6037608085953190924),(1757,19528694905369),(1758,1533938090377750545),(1759,24202299088921),(1760,52529796),(1762,93855),(1763,11758256690334734),(1764,17144231355081),(1765,9997661133616145),(1766,4087235848452633),(1767,8660794178548753),(1768,17075374246100),(1769,64067260),(1770,1139827492841283611597372),(1771,45665790493),(1772,1750181518664540686),(1773,65369759),(1774,30256742041),(1775,59063961),(1776,2038340014109899281),(1777,64087730),(1778,65383064),(1779,11969020535539732),(1780,24202298038801),(1781,10103214254078490),(1782,458919541874389015863820),(1784,1750498385116020253),(1785,13837221052569),(1786,32400835746),(1787,19662106279450),(1788,59089056),(1789,30917873291),(1791,8738527338576411),(1793,56000555549),(1794,2183161162483145245),(1795,4087720777363990),(1796,171807),(1797,4434362221878586382),(1798,64583327),(1801,22967089928777),(1802,30253593233),(1803,25012239900),(1804,22831396067852),(1805,16383207118025),(1806,11757019470249489),(1807,19662099986966),(1808,8036631847706767),(1809,30248091281),(1810,32408962210),(1811,16590033221794),(1813,8177094996856965),(1814,32123213450),(1815,14181755332240),(1816,8531072656442530),(1818,22962928652814),(1819,4329866907611839001),(1821,30255693465),(1822,12427653247962126),(1823,10037449040083472),(1824,16580758279300),(1825,10103969627779604),(1826,23380216818196),(1828,1737169478684107628063),(1829,1016014860524095028762),(1830,2282486371049217279130),(1831,32529540757),(1832,9859949053882897),(1833,19662099986969),(1834,8178263236616840),(1835,16111010151586),(1836,19364385929),(1838,32670847129),(1839,1034910907034498244612),(1840,23800914476),(1841,5173551107811849236),(1842,13081841319566),(1843,14175577119366),(1844,3500750621911618697),(1845,54105738),(1846,49641004),(1847,2649236575264828042257),(1849,25549164166),(1850,63267490),(1851,32402405023),(1852,3898442266670341773),(1853,1071499419310914807825),(1854,32931145365),(1855,30254913701),(1856,3416946065551894),(1857,6673722522137),(1858,32126884011),(1859,25413634697),(1860,45172365),(1861,30793642197),(1862,60141781),(1863,6266673246263851),(1864,2300987368114447796360),(1865,1644284951610108164625),(1866,24202298039885),(1867,7983292773917),(1868,6626360531646506),(1870,32132910735),(1871,33484563106),(1872,32272114347),(1873,63261316),(1875,8706510660405393),(1878,1016231033583505783321),(1879,63002277),(1880,1750639124755791386),(1881,25549164175),(1882,11759356201950734),(1883,65383108),(1884,13237654558633497),(1885,32530851479),(1886,12943195449400),(1887,2199348511588986419247),(1888,46487183),(1889,3031492175855374352),(1890,14538921596968462),(1891,8626023074927116),(1896,11550248411661),(1897,14595398087252),(1898,26746785123855),(1899,31316856454),(1900,30914203273),(1901,27690344463),(1902,32125833383),(1903,11757019470257681),(1904,31317904009),(1907,2291111458657049262609),(1908,15691170269837),(1910,16035439791781),(1911,27690344069),(1912,55860046416),(1913,23123270279),(1914,32123213455),(1915,59064473),(1916,19339164173),(1917,1587452352362983956),(1918,14871644696217),(1919,16519547365957),(1920,33468270233),(1921,1959068798692882135569),(1922,29042241177),(1923,4087238671737356),(1924,62476455),(1925,32808217284),(1926,3392699551838138413),(1927,33065617046),(1928,2217904611379285953678),(1930,33471413913),(1931,15491464793760),(1932,16453537969295),(1933,16592046488738),(1934,65389264),(1935,48849579),(1936,10877012556301),(1937,64841362),(1938,14252096430734),(1939,14521324611720),(1940,17074703653032),(1941,55909003),(1942,17070936879173),(1943,14175547701263),(1944,8178264042721945),(1945,15421669425221),(1946,33463022134),(1947,15417634504743),(1948,55675541),(1949,4434362221341717521),(1950,16520348738125),(1951,4902734380209545740),(1952,19661701529113),(1953,16933634019990),(1954,28388538203665),(1955,52529805),(1956,6019629290723229201),(1957,32137913004),(1958,44124804),(1959,3970570780428549775),(1960,4903897732499644940),(1961,2291818250791670859912),(1962,29173310630),(1964,10877042236038),(1965,45173397),(1966,32946348715),(1967,55677125),(1968,65397473),(1970,46473357),(1971,54878861),(1972,32122949263),(1973,13766475702889),(1974,2994940296313369),(1975,4151066882376555170),(1976,1043666891110413513750),(1979,8458018192937530),(1980,30256766665),(1981,122039),(1982,63292111),(1983,738988346639628114956),(1984,11768014990776902),(1985,30254860821),(1986,3084322300727677173264),(1987,15489718126728),(1988,30253331089),(1989,122067),(1990,1737170468186056842760),(1991,4434362221345914394),(1994,8425032321684132),(1995,16591649587345),(1997,4439965969909390998),(1998,6063276211592744),(2000,8671807182545039),(2001,10066998415078414),(2002,16515254768201),(2004,32927468181),(2005,25550747299),(2007,3100492875708953),(2008,63273658),(2010,33349030600),(2012,22588486201),(2014,33482985176),(2015,26873217617),(2016,32397425826),(2017,8389991567282216),(2018,8326473333273),(2019,23101470237),(2020,24980511773),(2021,14181197183517),(2022,19661164658205),(2023,7894094071487005),(2024,8326485392921),(2025,8742386795653308),(2026,3391923838998821388),(2027,15422340809360),(2028,14868008937993),(2029,23380884757065),(2031,16522791658001),(2032,17075373451475),(2033,16519555760721),(2034,1163920077271455141278870),(2036,24467534393),(2037,25012299431),(2038,1043991538481925733910),(2039,17144227934409),(2040,3753620565867395089),(2041,3392911280600848516),(2042,1749582213826227220),(2044,44911236),(2045,16449637535375),(2047,3091958432413905595406),(2049,17074698074645),(2050,16447085301927),(2051,65397455),(2053,8326480935436),(2055,9293627406424585),(2056,32932195507),(2057,28238772890),(2058,55388804),(2063,17143418954384),(2068,30256738961),(2069,19664387989023),(2071,28360124552),(2073,57767583),(2074,126063),(2075,8777845915103404),(2076,23034067988560),(2079,17144220045977),(2080,30253596313),(2081,25140474513),(2087,59093200),(2089,25684423319),(2091,17074680295473),(2093,27691655311),(2094,127701),(2095,1158947759810641013783065),(2096,24202297252425),(2097,25282040991),(2101,59060881),(2103,33479275153),(2104,2784860963086856),(2106,11686650724760081),(2107,65398985),(2109,9998206727893516),(2111,33477995196),(2113,3876132708717076),(2116,37820973),(2117,3392699266219923981),(2118,51726893),(2119,16797136160921),(2122,16517133812278),(2129,4265291904989721),(2130,7984500744221),(2132,4087236379032089),(2133,4329517268684791820),(2134,32275025102),(2135,2092666406639516177),(2139,8600948530538508),(2140,4265292852376086),(2141,3754079064902932613),(2142,61164169),(2144,30254925464),(2145,33479296671),(2146,65389173),(2150,17143413137492),(2151,2236387737540340319906),(2154,33479278225)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s26204,get4 s26204 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s26204 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10580863198bda33193960ca85b6541899e23b804e5d540873ab800a01280021059b2212a80864454047002804a0008416011862a4e5832a02c947e047805b266899e2058c821058bda013c50e26c8d6e7eb8a35011c00a01281ea4e5401f04c98f5002c04a0118c8e05f804e0118c8e000841665e8c7e012800a3428cfa3439a5a02c91366c884a62fb815243f90fa24294b6440400b0138046000800a1178bda02b400b323800a0079d4638e93f1013c046323804a05f8002011841673a804630e8002105804e07c8d162f680dd013c04630e8c8e000841665e8cca0128cf60258be207a846a00187f62648c7a013404700080461059ad6784845a3198bda33186ce1179b5e312802a3fc40470128046016858218a405b01681d6012950609c405b01181d601281ae0c14047000841607581c607c8c2e3198bda33180aa0168045071c1d6012800210581e20718629078c04a000841607a8c2e3198bda331850a2a5886e4fc8ba23f58ff1075c04a00084162f38c4230b8c66331899e19041cb1058bda7188e0d071cc92320830680f87be68841876c89c49054db5e6ad414b16b955d009c4166d780266c2986102bdb2205440973459b223218c7e072805a3c18a122a09ebe26440875419842061404b021804a33e800202b825207c8149012c04a02b809602141af65e9b1d021c00210580866219c4a021804a02b80022f69af611740870128002784804a02b84320008c662f68cc676c845e00a808612698ae3198bda1058025021cc6602140470118901021cbda105991a0218e7d037cc7e00940af02b804a784800102bc04a0008bda02b8cfa33d995902bc04a0378002189857a2f6845e00a8c6676e8d7a268841632499a237589b253a80ae01584a662b40df000804a44793f22e889d62f6845e0029fe5021c96e79281f2016404b0008086133804a09481ae3ab861e66d9d7e071965a366861613281da1058e7a4d49d7e5e281f211a9b5e2fb980a0098e1622880de1d593ad071d4023339971037c0de65a41af021804a09481f2187800213380022f68c660928252105802612e40df59985ce62c404b021861e03799b6185800600084ca13384be11a81ae5e29e1a60a943e6578d9a333804a2098b323de8e0280781b75948542590404b0008086187861603781ae39e804a2e787fa0029ef611941af39e8c6e3d385226ab9bf5012c086185861e39e80de001800213284ce12f8416786982a50f8d9a33393526c880262fb8c6a228804a1d5958105cc1e651a40df000808612f861600184ce1878bda319886e50f9e1a3668cc61038b9e2e69b5e3729ba62be9e4a4ca93464c591da1f38166580408703780866218153000814b1059c49013c04e12a860e05281523668dee2df8b32300883e2ed9509052c14a5804053580981e659805263b415364f95e6182989d052d96a18298b104dd9aa0fd40df02180de000413359b859e62e40df32e8cf633c8bda31998861058c863239c4e393802678d800621b89b203796326c79f2a13e956e16680f62a340530149cbd037d56a130826d021c0866c880021058c2e028cdd26109ef62f787de11984aa0078e39021cc660008bda3318416028808e0218eae21b8c92159850e6d589b2375813236e99be3a288e66ab826e0278895023cb4607140873198002105808e324808672b408f02880064d593f25f789d66ba8b9a13e97060918b7a4d4408737380a21f78c660008bda331832a076841614b850e5ea80de58c9b1e05b90c204c8d220219b8a02380fa03d9be67a940fb0af9761023c23e0fd80fa7a940873dc8bda11a88967ca80860279a12209808d04ccc662f68cc66e99bc679286ce6849f29037c9b24fc84c2691826609b90c2244896e23b8a3628e8a8e0f881220379e666ab86ce3798d2a4d191da6ff8fa5048ddfe4d040df0549e65028c0022f68c661059ad66d780a221b8ed2015802a00d852a11940a36d78c660008bda331976610580a22d987be412811643090ca86687ce42f40a36d78c660008bda3319ad635884160099a6a718997a1319bc65d190c63e88341023c40a7c640576c29a6a2f1404b5518bee78840472848a2a229402769a8da5000c0020098cba011804a0159cce048800a720404b000802633c8cfa012849e0118eae0158cba33d8cca3a6808e43c923248a893663c966a65b871616a9869023c04a00087d2009404b011805660f404701580020098cba33e804602393f269c80020098cfa02393f233c849e33d812a13a8049023c0260118062751404701580260008cf63878cba33c8cfa3198172011808e13b93f23f0804a7d09dea3229b55012c002009805643c8cba440910633d8cf233e804a7429aee7ce9c9243a404b332852e7618049023c0020098cfa33d81720158e1e32e8c661048ba26d59e360239f4220881b6444408f2e880020098cfa33c804633d81720158c6602890f23a685663cb4057000802633e8056037808e10c8eae08f9a31) (ReplayFast.packedGroup 6 0x9ad196091caf281985e108bcd3685c41af67892cd052cb3a6e8404f0138af68149b4a0528c2e78e8c9a25d91c607191c2472a10682e91cd052c1ae0138af66d2a0527da822e1e391c647691d645b91c246f87062508bf205291ba653863a25d991e349950e8089702047946d052caf66d291c2814916e6e291aa46d82d223691ca25d9aca052422f06b804e2bd9b4a7daa0526ab91da7f491d647081ca2fc82be51b9701072c78a7368af626a9aca5248a665b7969225d82624878ee506bdf627be804e2bda0523948bfa2858dd63748cb637787421ce88ce22a8032661404f01381ae73681ca08b86b26da91d908bc04e06b9cda0728b2e2448af60dd91c64768fea46e91aa46f8a7a3589a860d784020fc91b649e8e3234e8ff247241cb4389bbe0018c8e07291c647691d645b8a7a3588c2e82e81c625482d61ba8c9a47393722b98a4a7038e260c541cb6e291b9013d0e20728af61e38d8232391c647591be254804e2cb91aa0d78e6246e8d7a7bd91b63b390360658e3239791ca3869ef223b9f6a4708bf251e93ce58f916e2c69df9013dbbe6e29fd26e291ba6ef916e0b591be2bd9c2e46d804e3b08e3637d9b424709ef25a191c9087cd7a6e741cb73681af438852e1e38af608781ae471817e18a91d64768a7a3589ad61d081c9087d0e214b878e6ab81ae471817e05791d646e85fa1bba15506bc1ae7b091d906bc52e1e39aae7be91c643891ca46e91b62bd832206b889a355819e81991c232791aa296880a0b687a27ff42171f38a42202881d054c7ce2b9815107cda8a40641930b58d5606441bf3ca8aae22e406b35a8ef249e82ea06f887621799ea49f806a7d493b24ea865e4e841e72929289078de0644d41d74b5919644d930a1ba80ca27141cb17e8cca05793a6074a06d012ca4201241c70a69a2e51b41af2518922477418726e946d05ed18a7e29201054c80a547414b47191ce46a9fa245b413b29881330a7870677d412f0568e3e3bd83827c1a0e904ae016483411f26a8af653d91520048c820a140fb0d791bd02fc80a2968b060b68d5602f8fbd03bcaea7f4805a47d8d360b59c0d037db4e704903d02cceaa1aa40af06792b102ac7064ca409f02790dd029c9522579301028dfd2664409f1c19141025c34e47e408f2cf8a09021ddea732405b0b4834e2ba82a26b99b3d015c2d60a88eb26cf40532fc863a647404f35582d6666404b2b99a81009c9ea473401f45093162519329002cb8a1034003000800a007802608a84ca1888c8e18b4027009801e000841673a4027000800a009804a002801e760800201380527bd8d7a3759d3a0398056001862a087848d015c6161609fe24e54053000804e113801e00295163699b5e34e8c2e1058c6686781c9013c00200280a6015404b000801e12f9a5d007c002002801e009c42e784401f000800a00984c2029801e01293f20168f35012da060149a3d007c416007822e3e59ed26439841009c00a0128026021804e6094087002804a009804e6ea93f1013cc8e3e54027000800a029804e0099eb2016db8a015c3966b1402700080260ca800a013821a01284fa37a8bce2e28c467bd8d7a3ae8c663318dd67a19ff603e40537b496ad013c00a01293f268180023e580a63249aae7b499ba175404b012800200280a6105804e0149c4a7bd99b9014c39632e9b8a073404f000804a105897a0128c8e00280020e58cba6e29dde694404b000800a029844a00084c62e8800a1058c662f69d3a0238b722de97aa691888604899661649961011d4fe32b4027009830e000841674f4027000802601180020099b5e1348da6130846a0028416076801e08b821603f80ee0898c6e3e58b7a14b90a64c49b0a5e18db229b87fe4d080521f687d620d82fa63c40276b5800a0128dea00980021b38c2e1ec8c66312813a748404b000800a02984c630d802658c83fe0028002168913e30b9d3a2de40276d7800a00084160098dea13e844e06f9aae68193f20889e8e6b58c2e1b38c666ba8fce0154027000800a30b8c662f69d3a18f8cc5007c21613093f1002c002002801e13289a2784401f000800a0079db22f69e11007c002105801e061801e323800a00084c2012886e609401f0098002105801e6c880a1007c00a00084c21348026027804a1058bda7ca8d7a0ca8dd66ab9b8a4e587de431804e3ab801e016800617997de5959882366819613f91fd016cc66023850e2f189b236e812e72c404f13093964fc812a3b6805a0524027000800a027804a0139db253c9dae2d58025013c00a000804a011cc2e02784d230d8da613084163198bda7ca9a6a06f801a042400b00280021059cea011800a31f8c8e321804a000804e10c817a7799dae117849a2f69f85013c0460028c8e0018002784a00a6969569011c00a323804a05f800a000841673a800a000841606181ea012800a32380060008cf233d886e55a9112680801e22190c22cd9129002c04a0119eca011800a0128002)) (q (ReplayFast.packedGroup 6 0xc6dc6e4be43173f68fde0c59bb61eb9f8204b43176e291822b891861de863a0d2946e465831a28f8e9e46491a26cb9ad60c5919e4639f7e1e4918a3b78f1e3b283462aa8c510d2cb0a0c1a0ba323812d0c6d182461863a1de8ae251b919628f8e9e4688c2e3268316462a1064634317460a0ee34b95961b9984631091750c3ca563568afe3d699de4b14307001878e0bec78200042f384a92e104ac12a4be40871cd8086831417f17d817d085c91608542df29089f9054c91605442b32dd87550a1caf20ec4223088858909ec68259842730139a3909ac04e6b842476c19a2d081c1fa1af41e71a49889078d83a5e941d71248b91072d5b663940df06880dd06bcdbe3218c7e5fa418f28ca0a6375417f06785dd05ec91a471416f0ba9e1d04bd19e37991a104acde64bf411f4288de642a40ef4ca8de64c940b325292e901ac61a05b898685d405b28f9da5015c34e0b24053107841a1db905d013c0ee01387722bd805278e805686aa0de6d2897682e9ad61e48c1201680b201a8f9a0be919501ac06a45c40b30168c126b587923589aae04b8f9a01ad216483920a1849201016d18e48182b24c74057014a0ba013877203b80520159bbe01a9ad601687b501ac05229e8d621009e3a30b878a7a5405b1dc804e03b80520159bbe6b5879229e8d621009e3a6ab9e0a780927a34e8ff22659db601a9e4209e81e20bc40576a18a7a358840278e8c2e6b58af60fc9bb66e2a1860eda0ba0af80ae01589662398ff60758ad206189b24fa8ff21f39071015e0ba02b8c1201580b205691224379126016913502cc1c682e89126b587920e08e3e3918e4a3b29a566c38efe02c811e70c9b31047d18607992f102cd2924b4831675a405744f919e4b7934205686ea01540af304918e4b3931e4ba805b292928a6989b75014caf601380ee1dc80526efa05201682461dc804e03b8af6014a05204782de02c9bbe01680ae7bc812a05e8ba64488e62449417b4bb8e624b4412b2bd9ef21dc804e03b811e01480b2814834e2bb9bbe29fa09e01680ae2449cda77c838e3928efe230889a09c9131047c05229f804e2bda0521dc80ee6efa09e016811e4828966091411f01380526ef877203b8af68148a7e827805a79080b22448dbe49c40b31dc804e03b80526ef8af68148a7e827805a02b89124c9932a44b92ce4818e620d392ea7369df217e929e06587a27bf40af26a8a7e82789122bda05235e8b627bd9dfa1e48c9a20188ee2f5899676d8cc621599ee1cc834a0a680ae2bb838a38f9156695872a675920902bd12e4819e764c6405b1b1805a0d39b6e0b7405b4869e4204a40532bd804e03b877202b9b4a7da805a6b294922999d1a25d83ea1ad8d2e04780a2072a02202c8aee01492e248691a208192fd014c17a298829e27891fa485920201491f505ed1864608e6245c411f35e9aae2d89ef61e48c9a0478aee04b8f9a47e9202756920904bd19e4619172464917e0d58aa1047d18e4ca920629880aa7d7405b2bd9b4a1b182be061811e09a91a605e805a1f3812e0289ebe5be412f0619aae34d985274b8095016c05a481411f2bd9b4a7da83ea7119b8a3619a6660680a22838a1a5c09abe06388aa2b4836219396e218e9eee4bf40af03b804e1dc80ae0fc94921b182865a7826902bc04e05f878e03b877202b8a66746811e36f86b5047ca662bd998a6e280a27bc811e34ba02202c812e06b914274992fd06bcaee06b830605691264379b766988fd10c1c3825758e4618e9b0e3f4918506bdaca0a6829e1cc9186437886618e95dd04bd2de44892d204b92920c59d8902cd18e4ca92ce4ba8a620a7928a18e80b102bc04e6e280a205f80ee1dc86c60af81860c180ae7da9702063831a06b9141063d2de4b28bf24b840af01380ee1b181860af8c126e280a205f8af61dc9ef2063830e521962e0c5831a45080ae4ce431b34d8e9e6e691850c5d2d2448819e4a4430f0619b8a0288af63758dda34991ee5b8834a0e28e463c99bae4b8863a4bf4307028918e4ca92ce0bfcd366e6417f2bd804e6ab9cda1e2a0660289df205f83f255642fb0d381860ac838a460910e38f42f344b929e4c7819609e42df0d393524ca914205689526e58e4a3869ea24ac42b3862a15106bd1a256a9315016d18e0169eda1be81ad0a1d0ee48183f245c95aa67f920109ec34e6a59a361ca42730d38ba66e592d24a89e8a38f426b48691a23f8805a1e48b6266440ef1189ec2013852e1e39aae2bda06609e81662bb9efa1dc828603b92e24ac82721e8831e3e691a103bc04e1dc852e1e39aae2bda06609e81660a1834e0c89efa03b839209a831e078824736f886903bdaae0c0824603b89e90a1daae2bda06609e83227be920a486920247d8b020a191720c79db643b9c6a04a9a5604b428735586ee0c0829e0b582460c689e909ec3227be931a4b3929e4c092067b082da06887a20d3932a0eb8d562968e567378c0a44b9bae2629aca4c742737739141) (ReplayFast.packedGroup 6 0xc900a2bd8b2e049905e05d816e41541771de834e1e69bee3988e5642a8e4283f9a9642241270d3804e6ab9f5641587926fb90463979b4605d90a26f09079041c04e104803a005841e0ad976200c83f100dd0960499096013841a1078036041819a1e4875e41740370fb8035066cfea1de841a00e80161078fda0ad8726041cfda3fa810604e90a905dc32225c907a41c9c3a4204127402803300e801600d83e60ad8fea01383ea0f98fc63f6829e104801600c841e41e8176056953654e866a55041073fa803a00582b63f68fe268b908900dd492013841200e801610782c600d8e71031c27a5a8403f106841223193d900dcb6a2d29a86353402b15597cd006c1c21ef801a7858b560318a662bc81060499aca2598b8e524873201387c62d7803e1f080362d1802a140805e6ee832652c82f6791837632597ba119890e373875e0669d4213a87e240a41c3435801a2d989ae2db8b462be8cb24f282ae3f941171e48b62591410b2bd9ef1006c1261f18b662db8b46006810a3db8cb23769ef61e4909e3fb8052416907e41d900e0b696d9042c01a041defa049401b41f8b462d580c62db8b662d790a604581262bd9ef23118fee42b90762fc894200686c609a9f1234ba15e3f2401b03187be006803e0ae8fde27a82a21f39715031c44a031812625d9e39031c0c68038125031c1c23f78fca031829e4008b5e2d98b6e2d58b4604581c26a1a1860fc40c700a801a070810a0418b5e2d98b6e2d58b46429902a031844d042c1c2049801a26b87c200a845e02e810a2a08c420d88912259909e2b68a562c48f5a6c383120b382d628d8d6a416445f2d78b662db8b562d190a6256844f04581c204987be006803e8609f0e0ae90762ac9481070c1c26a1844b0498d625e590d5070de2a0fe81261f1803600a81c267087be75b8fee112834e403444b3f2907e423880241d416f35e816d102c40a46b443f35e8dd20bd842a35e82ea78789aa29c9dfa10f881632f8a727469cba2dc443f0bd842a35e82ea787a15a6ab9f62713443324e892e4c4442f1de92f510aca7226a8d7e77e8bd637444171e0877646f440b1de923902bc0ae5a0440319e97290f7cc7a2b443db479954e12343c71f396f90dcc37214487690ecc2a60d79afe1a28f210ebc34e49a9ca50e5c34e7d143937ef9fc6453915a45a427b75e827a1a1865a5a6438f6388d9a63d43530d38aea06590360d49efd0e2cafa7b743832918d360aa9cf50d8c7c21ef887d0d2cd662a09fdd0d1cd5637c430732099a26c28c19066c5665ba40bf06680bd0bcdd627c0412f7018e5504acd3667640ef8308c0e40640af1a49679014c05203b80ae32e96ad02bc0ee01480ae1eba0867069c5e79187626ca40ef0148b0a0c5405303b80ae014812a0da87ae04b89aa29c8dda7069d1a0f79c9904bc12e1b1834a02b812a2c2a08604b939504ac12e03b812904bdbb603b812e82e92f104bc0ee04b96aa4ba412f6ed80ae03b905e449831a36540ef2c2812e03b82f2323811d0bcc0ee106841610780ae0b88a8a79a863a82e8d6230b908a66590460aa93de5ac96c228d844616f902658a99b223ea0b503bcb0a04b8c8e03b42af0498e1e7a79b2103bc2ae0768b0a0c19b8a82e83560bc877a18e80ee056894e6e58e3e3928e423ad8eca3868f566f489f627c8a521f7a0ae1e5820a1cb85be1b242af2c2812e3238b0a0c1a0ba02b8a720b893960f89abe0f682ad0c1c35602b83060d1831a1de83624d1931e29499d26f443631de83565aa9b6e4ca43470d186c60d2d6aa03b43476e2835602b9ad635887920d2a07e1de83464b5931e4a9924a18e9b961b984461ae8e3d0d1c77a0d596aa6a58e423d583464c9434b0d58ae22c2805a7ef8b123d58e421de9a9638a434725892750c1c3062c28c8e04b431b2a2830f74f8ebd0c1cb0a02b83060c386564e5430f6e2830602b8d6281f845a195871244d913e448911243d862e17c82aa18e92850c1db8a0c18d821b18e9e0bc43070c19b8a02b914244d912a4489ad635887925d18c2e32682aa3f28d2e3508d3a7228ff23c791323b29a562348aaa6cc43076e280ae2b88d964d193524c592e24ac82aa7df87964ca8ede1f38f1e3ca8eca3bf9b322aa88b504bc7121e39f8e00040b37b59f4a4c440af2c280b20ff9b8a02b8bae0c683060c389620d240af02b8b0a02c83fe04b8bae0c5cc8e0c140af2c280b20ff9b8a0c58bae02b43173588b0a02c83fe2b890de2eb9186071a0ba0c58fba465919e390896277840af0c3831a2539bca02b431b4499d0644843170718ae243791863ee8e463908f263d58f6a4629b9234b8d4672291950bfc78266740b36e2831602c9bb61eb942a67181ba75982fe73b87ae3758d7628896ae67e8cc62bea0c6194876d0bfc0a20a782be27a96d65bd96b616992920bf92b102cc3166e28b0a0c1834682e8c8e0c3831a0bc9d0602c43472c283060c59b8a0d1834b32383190d1db8a0c5830e25280ad))) (q (q (ReplayFast.packedGroup 6 0xaf811e04d9ab26f280a104dd0d201383fe19d82be126805e199811e0da8d722be94960b1836a73582ba06e87a6028411f0fd9739017c49a139811e017a11208f9725017c20606b811e139849a434804e19d82c600d82461cf972616d813601742473a382450aec3323694207126811e0818675091c52680942070cb972506bc49a04781ae095972506bc11e12690d219d97260138341047c11e434801606b84b9047c3621398676434811e163803616d826d047c4ea126836204794a257a820212b84e66018676005a1120ae803631b82065ff9e7209190e5081c8b208184fa43f44eb126836204794a257a820257a8cea44f436313990d20b1867616383625668d0e12e44e700190d1126d0d200183930e4867616390d10e4c65e1a482c6434838a626836331b8dc614742bb0ae83910cccb8a0058c4a074849a0cc832636a97462f39eaa0d844bb2f282f613984ea2e280166f19a7e0c984ba3198c2d13acdc6001801636085127da9bc611c81d23198dda1d08501139c4e661e8d9a364865e60d44e736984bb2f2804e37180061dc86760a682f605a87de14091da6ab876e4d392e248687a22a644975e095621559731100d1563d48e5e6d19d2a27b9b8d0e4d572199958d0d0c32e0ff42af1138dd10a4d31e44d894e2489381001c462001410f013839102bc9424c3402f5de84025d740071539cda3718dbe143856a41b857e005849e11380ae00182ae3afa0ba5d186762838a8219182927f5802e8099e32522863e1908cea013810e0719421001cdbe41b80ae0018016013850e153844e1279cda15f83427ca8d1e69f8c4612e8cc636d9fd621e84e50d0c45a0d040af005804e143854e1138dd61278dbe41b857e6e280ae13a98ae64684961b38bda12e44eb153844e375849e193832a69f8bda13a464f2d489b234a8b5a1b386d213a84e6311887a36d40af01397b602b46430138e810c1ca820c1463f4dda02218f42931d28292191463f18f96a660c8696604463f18f971e1a496fd18fc68e1a9995102bc2ae02b463b5e697321a4977118cc63244e89524d24633253894a44f462f3329e7a24c931918ac04e0ac462715f840e37446230139139117cc2e32f8cc21178ebd186ca3e3cf9b61185c89a314461331d84c1165d16e1ba91b914bdf9e47440db2a280d9063c596831400706380050dcc37200143df14b83dd006c01a001460f14b88290c1c306001406b01a8005021c52e021400b14b800912ec4ba001416b14b8169182c52e6ba45ff14b9e9517ec52e73f449f1278005179c52e38e45df14b8f15175c52e74445d314b8e79173c52e52b45cb14b8a91147c52e14745c714b98a516ec52e5d545b714b8f9516bc52e69645ab14b9b29169c52e61745a314b8785167c52e275440f14b840d166c52e690459714b8e05164c52e31e458b14b9a51160c52e7ad457b14b8a9515dc52e794457314b9dd915bc52e770456714b9de9157c52e716455b14b8831149c52e149451714b8515153cc82001452b15e8005148c572001443b14b8439146c52e188451314b8625060c52e060450f3248005142cc8a001450314b878d0cac32a00144ef2e78d4a78544df3519d6e2e786b5134dd8e2b043073248305133c8ea133853614c9411133d43214f9405131c4c6154853651744cb572854662344c7518854653141e707997be5f586665f0438b15082b9006c01a0e243070068305130c01a72b41af00681ad12ec01a2f144ab0068e09129c01a71240db00680d9127c01a61042470068245126c01a6c244930069e35123c01a3fc448b0068e4d11fc01a734447b0069c4d11dc01a6fa4333006833106ac01a06a44730068c2111bc01a718445f0069a69113c01a6d5444b00699f50cac01a66843270068b71010c01a010428f14d94990a0d6965f8418f323809b0c98a1a371809a0a386760a0818e552409b0c98a320ca8dd6374878a706903a1ce873e001809a1639aea00d84f21894343646849662b43270d08bca55f97aa0c943771b987024b843270c982bd0d8da8e1b986fe46043270c997d902bc0ae0d8868e66b43635de86a65ca40af02b968d0c5c1fe18242f70b1940e510867a50d42c70b1940a50642c7197869250e403b276803a0ad42bb0ae95fa19e95d50aec65e64c403b1a5867e00e42b75b389250abcfb25d182bd079c1e662a865e62641e71a4867a62541cb15d84be77440333b98dbe00c81e61a595b9070d7d215595b1066c67e5de417720f81d505bc4ce5af41275058ad1047d80260c8666604403b74798d500ddb0256640330728e6e5fc4017005905600d90aa00c84121078fea014900a0b6803a4228a3e0aa9ad61e49fea19c82c100ec03682e90a9005c03642a80322c2841200e80161079e023f68a563fa82b607180522b8900a0fd976259f967a1dc865e278403700c8036041c0523fa403736080322c2900a0478fea41e83160d39aae323905641180067e687826f54033425804e00d8fc63fa8106) (ReplayFast.packedGroup 6 0x36f836a3768dd63198cc6182840e2858d7a2e79d167538696189963a150838e0929161189c36a013934e4d4932a4d193167df87ce652994618998a21a9825255f854254f469712c9e5a603468b144801673a4683013934e1999199158c1a246d436b0da80050f7c94a4ca436b140836a1408dc21cf83de375455f8019a1d0dac55e0da856119fd1c64769fb6473455f19f874619d873e3769cda3758a1674698d2157467f1cf80161848dd919ecd0e6b2460f2998af60138272005860e844847a41a93f119cd2fa13f92ad19acdc607446673588a8a36f8da9198c8de40f465334f8d4a0c9464f0a4964e1519655107c41e6aa95c5192c64a19385521519749193e1165d6464b5549555066c19a192968e1989769192c6661a5967d02bc94a02b419b5d7819a5a0464345b8052466444726a9fc103ec24679b8052111409703e835602540fb03e91a918fd1d637991d118eca2e28a8a1e2059fca374428b0a2873a126de4637543df28883dd00bc04e00b410f01383fa043899e18e405f47686ee46e402f0fd802e017849a5ce4627652867a645444746e844646d462340e864a19d460776890f512dc92212d405f1a4866601743df1d383dd15ae0f646641bf0568aee6de8ede1f381bd0b7d91269e82dd14ae1127b3824a2ca44fb6ce992510cc4324cd895e4c143a3438813643b91220e8852a44d84fa1dc862271f89a60a6829e4378dbe23844fb2be813643b91420b690e23f1847a44f84fa70f8e5a3978f4a6d18dca34b911215a8a5a294912a44e9ef27c2912d15ac13643b9142438913e2be82da0d38eea2fc939644a9ef244c9ee244b453f3768dd6319844d13ec13613e90ed14ac13643b83a245091220b690e234d8a460b084fb1e891110e8d1220729ad644e879282e913643881360aa90ee0d382da0e89cc644b413714a813643881ca4509bbe13e452b04d8a6614a9c76437452b14a9b8a448452b0c081362bca0661ac90de01390e2449a0be09a45170b59a9113ed0de44d9f8a43b8136437826a34b89ca3c7915685191226ab9b8a44491267a090ed027d0de3609126438913a04d90ee0b490de0279d0112dcaee05694aa0ce829a3bd903112ac63e15a40630189c550f3ddf20f3441310a8d4d0f3d0e2057c15e47143770dd92561bb9235091c246493430b1ce85010add7a2844824a6fc429354b953214d9529031c0c675e41cb0058a7a3588db22298c2e69f8c6612a41470ad84b6154855650140b722681a22479c1501dc0b626a8ac62878a22283852a530830a33e8d0a4148d0e23f8db205181ca18780768178025072c9aa4c791360a4815e4ef41470c28d0a2888a1e33e8ba210489b207281450c2c0b626a84122888a0e7c58d1e36c82231b191cd051cbe612240b702d8ba2288862502dc30a02d852a2e8853e2b18a1e0948222343840e5bb40b702d830a2e881ca14a8aca2888a2642c85161b79062051a1120f387b659193fd051d4c205186410c2c0b614a830a2ae8a0e2c78416000430b0c2852a343843b09890690c2caba02d852a2838b260009e3e13e40b7530814681780b658c939e4f4938e4fe93f60df830a45b40b714a8ba2103852a02d800e01b85e6051852a2e889aa14f9a4a26c8a2228388ea10e8d4e1668db110ec60615193ba193939902dd4c214a8ba21048aca2878a2210e84da12f8be6451876603980b6092a111161ccfa41a40b72b28ac602d414714a855a16190b102dc14602d464f26f93c1190e05e41345eb846852114fd0ba14f8062162800614fa17a26c89aa2888a0e2c5908614fa17a01889aa2888a0e7a6810236b802618185ea4fb868651045eb1a286a24f8453f2838a1e22284122888d1e37442b714f84b500ec03a27682b617a853a637866263a45eb00e85ea57e463f48b853a15498b117ac03a2498662578457f018858915ad22e14d95a5107d5ae1079609152c54a15a85365828cd2583456b56c8cd256b454b5728cce573453f4e9854a4e844b312c8d923669835017c05e5fd452762d86e263c41c360a81c2151853e56244fb23a85464e7428f034854a0a3949d09eda2609e44eb17a913d132d7525e0853e5cc44bb5cd9566155978502dca2628789b602d41b706d84c901dcba201d843900ad43e00a854612e44e72e6859d132d52a549853e54c44bb14f958512bcc6a6e98b9a649447f2e682690e3c38e5888d9257d438f363a16d0dcc38e0dc855215184ca366987d0e3c38e3bb853a74c98b90dcc37256f853656743730dc8d9a107c536572437336695ad00ac02a56b436b179800e7fc436336e81690bbdabe0bb847d02fc92e02f4317337831509ec77209e43437368371088c06e08843331078d220c9432f3ca8efe3c79a561f38ae667381de71a42c74c180ca46442bb4a5819e4bb40d33d1949d033c1da03340b702d8041033c0d2033424701491ad081d1da014934d021c7ae02141af4b6805246e413744e8052438411f4348502017866612690d20138676)) (q (ReplayFast.packedGroup 6 0xd386da4558f52216934282e86ba4d4832a294849e3309d2a4cd46db4b79f9a4ab40ef03b86a261346d34e685564f54047289851d001c006011464b001864906dc00606d41c300181c1107c00610740d300180d10a3c0060a341470018145149c00614944ab00184a900ac00600a44bb00184b9125c0061254373001837105cc00605c46cf001957512bc00612b4283001828100fc00600f401b00180190bec0060be408700180851b2c0066e941eb00181e91afc0062b046bb00197a91adc00657441e300181e11acc00663f46af00196d11a6c0061a646ab00191791a9c0061c5469700191e511ec00611e468b001a0c51a0c0065e346770018de119cc0067e9466b0019f55199c00627440c700180c5198c006560464f00193f118ec0061da462b0019591189c0065ec462300193b5186c006582460f001961117ac00637245cf0019601171c00659945a300198b1163c00663b456b001977d157c006542455b001960d152c00659c45230019579140c00660744ff00194a513cc00655044eb00195d9139c0065bc44d30019391133c0064f144cb001996d12cc00663d449b001993911cc00663c44670019605109c00651a4423001955d104c00654043fb00196490f7c0065d043db001948d0e4c006570438f00194d90e2c00659b438700196410dac00654c436300198bd0d6c00662d433f00196510cdc0065684313001989d0c2c00653242ff00195e50bdc3f60a542cb01493310b0c006132429700183d9079c1e6606429329f83350a2cb3a2d4841108bc13608b8cf62cb422f3f184a5069c83a22c87ba807409302485da0694003001898a000422326a816a18341ef001826a05f83ce8449fa9079c26a6cd84e5073cb1e0938b25063c006063411f8448006063800604783fa0f38782557411f00181e629f9a6e827a1120478cf6343803e129411f09a8b9a047800641aa09e2448af609a8b9a07281ce05a810a1839f6a0f384ae17f86c61528ad24c484d24c941cf001906a76d81ce05a8292193815613a9111079c1e607b839a0fc826a2cb981a2e685fd07bc00607981ca6ab826a0638d2e0fc917248691f652486fa0b5843648341e700183fe066808607b9212079894e48141e72b891726df8f5639081e507bc19a07b919a088894e463422307b919a2b8834e06681566f6917d07bc22208b829e07b422f0018a4a298933e65e934d07bc222066815607b822e3928e1a79f92a908bc00608890960d3819a055856a4cf847a4d286da4aa41ef0d381ee6a6932107bc2d238f8e464559b0e68681ee0c442230b4834e06681562b88a560a783866b08f8239181ee4a341e70a782fd066daae0e8417f001855a05f93f2051836105fcdba15685ce0018eae133411f0728445036c0065e1409b34b93524d3809a352932a4d1894a85291d9026c00642a8002081921a0268b4e47680da4d1878200640db081921a026817e04780d905fd21a476834e3198d7a4b882da4d4934e37687920f782c9026c00642a844e374934e04780da4d197aa026846e27b8b0e47692b24ce834e7c7411f00180020b692e2043daae476877a4bf40db4d38a3e375879234b82c2476409b42a935211386523758dd233087924ac9fda4ce403b00180023589ad630b997a3508d3a1e4801611b91e200b91c646d91ca00e809a38c91a900ec0060058c2e34e8d4211b80023589ad61e4997a478802e47591ca46d91be47391c634b80961c792766ae80ee3d4829a51b91c23a4842600e409b00180023589ad61e4801630b8d3a350846e65e91e200b91d646f87b280891ca46d91c634b91ce49d9aba1868f520a6946e1c88e920a580da00ec17e438402f0149f920259f9600b877a47e402f7589f1d008c002001c022001858236f858a004963200b836a00e9e460c28dd5013c2d208b40334bf934e486933a4ac81a2198402f00885221408022148809a16685ea01d9d0e108801601387726ab99c61608ba273a8dbe14f8da6279873a1d087de00c82226f181e6066866a09883f60c982ae2218302330802e18a86ae3669719026c022148801673a9069017ce9e4cf40374cf932e246931d00cc04e157402f4d4921a1a092e22559315008c00614080220da802e00c8dbe0a2803500bcdbe171858e40e849a19d40230059cea140804e047802e3718dbe1a280166ab805e028809a008873a1d087ae1f7906a0bd83926f1866a03d810e6798a8618e8472098888d043c04e7da84b24d393524c5921a25592e1008cdbe0268dc60058dd614f8a162e28b9e0d69676819810e03d84f20cf8022739411f00b8dbe199811e140873a6b5402f36f802e369860a30b402f00b9069079c04e687402f1a28dc636f836a174838e079940e5f0838a6ab99c61d0873a40e802e19a80f6168992613c8b9e119a11e008438b01384fe1f741e715e804e1f7838a6ab81e613fc4fe19c92fe37992f5079c36a62a81e61a99c9e5b1438b0da8622543858e0e281e50e3c5d215e8dc6) (ReplayFast.packedGroup 6 0x71d07211e418b6ab92c9053c12e053930a2998af20e681da41c847a699826a08890062e68d3e059c49e11b8995053c12e05381630729315053d1c20d383824c0412f00b91c20be846104ac0221df8113118802d03ac31a00b40b302c802e490902611e924a493824647a91ae0d39222008840a2169aae7e69235033c2a206f40b303a812a49481ca49580b231580ce04482862998af226a9026746a09e699a0520739f7209c8976098849a153864e10286d6130411348f9242250924a1f3826a7af8d2e65f884625d9245033d1ae03a923e490860643d80ce492826a34b9e0d033d1ae18181ca03a812a315925602c8af229980ce10f998a0dd95f5033ca662bc91ae43d860607280ea04a8c5649580b20338112662947504ad1ae03a923e4909efa4918916072925604a831e26291767dc9aca0a782be5bf412b46b902611e846273a81ee49240eb04880ea0c89251048ca76260a09d03ad1ae4908aee072860643d89522bd826a0428b9a4918446226884e23091ea3c09bbe19d8e2e45d9b7648e40cb11c838e20e858d030c6b61a786a20a0855254d409b005830e0269bb62a28a6e072801674f83c5026c1ca1188416008405b03282c6054918d015d1c6014932100ec2620a540337c58dd2074844d00bc02e016801600c934e2a0845e01680324d391d24c8934a008933200e9bb610b403b2478d6247492120d38e324aa4033005802e00c9a1e2a086e200c9a1e47591c625291b6015802e2d691ca0269bb600e85a60c1409b82e91ce28f8d622528a9e46a403300c809a00b8a821b8409b0158b5a00c802e00887820d2832900cc0522b88056326805a00b93524ca809a1f7921a25286de17a86c62ae8a3e6f892e26ab92fe00c8f7e205850646840570168dda30b9ef61e49a1e4d4932a08192e225286de48682da01586c5016c022030863e01692120d393224d2909600b80224aa80ea44e81224b682da7e687a27b88e564cc8c0a1e09bae04e933e466801a69f97ad048c0226ab842d03ad4566f092f66ab92d902bd6ae1eb86121a2405b18f805a008877a4bd8dba819405b18f8d8217a8afa1b18ad600880ae4259322048919a0a8805a4e580ea0ff815a143854e1138dd61e483ae4849b8a06b8bae4e282d64bd83565c4405b18f8d8217a8afa1b180ae048919a0a8802200b86ca2ae8ad64d2805a4c88a4604a92120fd834e0b492aa235933225b9e4a5e6818a3649c860e7412b18f8d8217a8afa1b180ae048919a4c89b8a06b82d63a54123008802e18f86ca17a8aba2b58afa02b934a01693224258a8604892120b8812a4cc8656226909617a8ad618f8d82008939605688c23bd9a5603a849e326989206792a904ac36636d8d6e35d80ea0ca412302b93224d285ea2ae86ca18f8d8200b812204a881679285064e592da6f092a904ac02200b863e1b285ea2ae8ad62be80ae4d2805a4c890964cc812e053812904bc02e02b932218f933200886ca17a8aba2b58afa4d2805a4258c9a04b814f06892a904bc89a0d3812d048c63e0d3802200b86ca17a8aba2b58afa02b934a0169322425818a0489332226812a326812f6248f0a3c68efa39988c20e981661e4850e14f412b22685ea2b58dda12787920598cfe6b74123062863e0d380ae36085ea2be86c62ae802e20585064b682da04b839d03ac11e14b405b4c88d821b18a4618c891e4cc881679283664aa818a484805a466850604a92d9016c34e6868e563908c0a016a0f502bc0c2008405b22c837e6f3402f008802e02b80ea68786c60168de604893124c9a0c2613893e3d5837e3be88bd016c0ea00b9a1e1b180ae478805a00893524ca93167df8b126138f560df8efa64440eb2be85ea02b802e008809a030cde61b640af00b80224259a1e07180ae1ae87821278cc20ca40af799933e7af81c64c8802e6878aee4d2934e4c38bf202b909600880c228089fe204880e0a9837e0de8162059814e314889e127934e4c38a5a6f38f324d28bf24269092425802232f8cc209f8d2e66980ea196850e0cc992909fda120ca99823469bc634c8f4218d827d0a9d30e4c880ae34d9b51030c0c20df82dd071d32200b9a1e2bb934a4d3930e2fc8a5a02b9332226880a0719e663ce41c74c393322028b02263802e687934a4d38bf2296932202b909600889aa2be9f6a1de878251492f61279aae19d8c9a4b692127098d560b683d500bc02e4c3a0ba4cf93224d29ad61e48022474877a0aa92f620b9bb64cc92121b88fe22a2919900bc02e1ba9f7e82e9ebe6b586ee071803a0f19b8a0a943c70af83f61a042a70af87b6014864216591c247382a60f141c782e86ee0af80161ba9f7e6ed83f6071869a1a0968a2ea8d3a123898d1bbcc2e2a286e27dea15a30b402f1ba9f7e82e91e20169ad61e48d6200891c601492066058c1e46382da2a292ce1b89aae00b46eb1b680211b9c98e08d890d1b8c01611746df82e8afa02685e91b6c01647593261de878201492fa4859aae)))) (q (q (q (ReplayFast.packedGroup 6 0x39a052041879203b410709a8b9a14f40ef467921604e91d5039cc5a00c40d344f89464c940cf034828e13f85320c240bf131883e12a40af13184260e3830a0c5855d028c10642540570fa99fe00c401f007914202b805648682062608031015c0564ce92b206880ae244801e45091da0288ca64d4898a261934e04b932a2b88a4e81c9c69028c0564ce92b206891da0d380ae244801e45080ba4d38982262812e4d480de72580a102ec34e2b888de0e789f62809c7a2c440af015933a00791424ac91da02b8af68278b2a6d28a160fa812e013921a20293520d3892a7c740af015933a4ac91da4d3820648681a202b92e27e684024ca40af0438021015c01e45080ae25d805647680ba4869c2a46880be3958c0a07489c902fd1da4ac9f9a7a080a102bc0ae00b405702b802e0079142015812e25b9aca4d140574d180be02e921a00791424ac91da01591a2459934e2939be210f92e1015ca5e02f80ba48692b247680ce4d38ae23df8055033c01e45089766b240bf03380be04b9efa4d489424ca40cf02f812e4d3893e4ca40bf02b802e007812245040bb0079142361820502bd0aa11d401f007934e02b894e4ca40af4ac801e081921a476934e02b812e293901601540af4ca91da0078206486834e4d38ae24ac819638480ae3d7815a4689ea2082935217b896a02c40af4ac801e081921a065934e476933a214932a6ec840216c8729015dbe2028401f47692b20079352015933a5fb9329015c01e4d492b24768056486932a5159bc2028d2fe6ab92e1015c05607680a247680324ca815a6728032205896629d92b273c83c20ee93be5858db635e92e21e58e224bf405700793522549329007c0a207691da007921a0159005007c0a20f991a20c891da4ca815a07692b204b801e03393466b289724ce819e6dc9dbd028c1da4ac91da5249346028933a0f2932a04b801e056979206f89720a682a24d491a200c8a7e69d921a6f092e1028d32a47692b25fb93526a7804d015d32a2bb897225f933a04b84b60159345016c32204b404f0179efa013803204b805a02e83f202b80a229f822e30481ca03993464c780be83894aa7ec92d5039c22e015907a07340bb7be804e072803204b831e27a80ba48180e648240bb0c781ca02e80e64ca9f8a46340e70c78186245861502edefa072933a7e29191016db36013803201680af40281ce483405b7be804e01680a342081ce4cb405b08b804e30481ca04b805a4d180564ca405b04b880a013822e0d38c1202f8212016a0e236294aa01580ba0b3829a0a49195016c22e04b821e4b34057056833a1f38ef6673404f072803204b91da46a80564759efa47191ca01691ce01380a2438821277b916d028df2e0858a1681a404f471805a4738ae67be91aa07291da028831e013916d028d1ca46a90e279783f202f884a29f91ba02e832e4578edd016d1c67be91ca226891620291aa07291da178831e4389e9202f8f1a46e8e666ab91be40d91b5015c03246a81ca4768fea04b8cca2fc8af609a8d2e2e691c6250805647296ba2269aca265a05209c916e15382d21138562705405704b81ca4768cca7da826a2e68bf23fa805660695121278dd2376a09e16e84ae6498a2a2438c6e039841d015c12e07291da3329f6a471894209a8d2e2fc8fea3268cbe33086524739ebe40687ce3ca997e3e389764dc8ced00cc05600b80ee09a8b9a01581ca00c83ea361981a2d68d4d00cc1ca6ef80ee009805602b812e04d80a200c84322bd9bbe04b89968278b2a2838a163758dd20ed8c9a2b4805a22a86023ed40a33f68fea3e1907900cc26a2e69bbe2bd9b8a028857a11b981a37683b600c40a3072802609a8b9a2bd8712127846e26c8d223a282be02881865b184e61c696e103bc26a2e68af601594926b286ba00583ea0888165015c12e01588ae6ef826a34b846208b81ca01783ce0099e0e41e81ce4714057015809a08140570178056008405f0058479015c05e014812e01580ee473405f6e280ae42592da11e805e474414f062998d02bc12e053813602b91be01492f607283ea3619b8a09a92fe77b94924bb92c634b918600981924ba414f04b814e0589a6e062802d063c2ca472418b16a8461058c1da388998d053d1be01492f60728af66e2826a4bf92c634b9bba461814e72892fa1c38bf23eb9d71053d18607292fe7be92ee6e292c60ae89dd02bc14e1eb866a063850a02b414f1a2942a06e9af904bc162462814e44aa0d604b4163053912a4a6812e47081624c294926b293020fa898a25d92024c488d64c1416304b8162470812e071826a34b81ee480870a06241ef053912a711812d071d2e6470835604b877a071930a3e481d334b8269071d1c20a7814e44a812e13794924c093160fa8aee29887062789201053c14e48081da04b91c241c81ca4c581c62bd9b8a09a9bbe4b28d2e46286fa0b584364c282226b2801a1278cc226541c7076812e4709072071930a073c46273a81ed) (ReplayFast.packedGroup 6 0x4a940af00b9aae332809200491d24c892124b692aa1e880ae3268cba4cc81a20e58e563978c0a6d1803662440af00b9096129409300b814e0219aae01780920478461024d1ce47491c646e91b640791a9008c0221058111023c0fa1a9408b4ef8556049407b50b802b02880221e08fea73a400b640883e64240077ae85e9000c00600082b6008400700a807a02380da002808a0438386077811a02b80d600186622e28136189859e070809211a815504dc08e00a810e140807a02b80d6198883a04b8006000817654640d7043808e02b800a01e808a0e181de02180d6000410f04380af03680ad043c00a150807a04384a20c4410f002807a022808e06d81de021854200a85a22e18f6600081a619880d70988695022c002760800a036808e41a82321a5400b036802a000800a0da808a545800608e9069022c002002836a760833600a85ce02385222e1807a18a808a001861a08e883e161855a3338405022c08e14880da02282fe1a4868e197860e13c84ea11487aa73e408b2e2859d002c0da000800a0769069002c002021810e01e808e00a85ce0368f660008006119883a2e2808a188851205b846a18a80d60028dfe76a8559043c26210840db00a80da000408f00a800202380db3438d0a001408f00a800204d808e0578005023c08e01e802a173817a186883e059812d023c08e01e80020368146136851a05e800200a807a02380da0518172136851a04381772a0a09e008410f043802105cc4da2e8818d051c02a00080062e8906a076823a171838a0fe9d4217f81760cf85c215240db01e8ba2023802a00081de021814605c800609880da17f83de06085da16f8361060c1de07586cd036c002021802a036800505cc07a077808605c817b0008ba213681660634173000815f13681570089e3a15d41472e89d4200040db09880d9043c4da3158b962608a763dd408f00084be00a851215c8d0e001407b023810e05c802a000807a1218005023c10e05c802a000851a136808d043c4d205e816902bc0020089eba09a408f0018d0e41a407b09883d900ae11a2e780ae6498182055814604380e6057807a1fa9a2e04b808e0078bf200a415f060817a0579b8100ec03a198418302b8135055cb9e00080ae75041472e787f202b817a057813741a800102bc00202b81567af410f6c789aa01c817a17740af19e8021000c00202b80726c79e5606040af02b802103ec62e4c8891e4cc40cb6d2812d02bc0ae17480ca03e800209381e5032c00602ba09e29d8a7a68440af00080ae01b9d4502bc00200880fa262815604b8eae03280ce1a980ae20e853214040fb844800102bc5a220e8359000c002193818a693818a04b800202b841e03e819a20f814502bc0ae04d810e059c982008410f02b800204d810e08d8649043c00202b8d061938ba2043808e649410f00c810e02b8d06000864e2e88136167992631a81ca1b983f619385821154147109853a0c240af051860a0008526059818a04b80ca064846a02b883a066c5ce14e85a1064c00216b864d063c5d2313418b04d815e05ecaf60084167000a11a1934147000864e8468005000c00231b802211f9925000c14604d8002058c26e1598d15057db4a00841570c88021051cb8a31b813616d826e341992504dc08607a813616d864d04dcba2021815604d8022846826a17281ca13e41370518136341841e008897e04b9a4e03e883e07d85cd055c08616d81e9051c426055815d036c3da036883e15a40fb0e380fa12c413704d814611c81fa0e4414708081f611941370e3841207f842504ac1ca007410f099945a02140fb20f858d001c886001812d03cc0e604b824208a825e0959cc213884ba0bd84962fc85920ac801e2408a1211740ef20f812d03ac64e0518169021c08604d8b2e0e89ef609a8b9a3f181061e48d7a072801e43890ee08b844604e90de29f82ea0a29f36856409f2fa8bf2798812d021c19a44e8086437813643b9126027801e6b5a0ba1e480220ec9135021cfc603a801e00b913a04d90ee0e88a52438834e2b88d7a5e5912e0219131038ca7604b40c3039913d028c32201340870e68d7a74a891a3d49a566ab8dd204582f1004c01200c40533c78f9e0078a522b88b0a0398b12014803732e805e6eb8035014c01e2618dd234595222fa80b2014806b41584a5014cdd235486f63678d2e12986be1994013039994201a87ae00491be01492f5004c0e6650801204a91d1004c0e6004994202c81ae261865619086f203e80526cb818e116817a6164013039806a1eb956e18799420178b9e2739ada69184626c78012008827a030406b01a80e66509096124806a03999424749096026801e4b6898630a80861fb933e06a83e246682d63d8408729a87e6221887e03880f228b81aa089844901ac0e62c2805246e806a02683e219082d6007805e4718e96009406b0f48b0a03980a206a806a021865601491ba2c291be190864610586a9039c02e42881ca2bd9352)) (q (ReplayFast.packedGroup 6 0x12a15e021404f010803a464813a482404b33089760cc992e132871a633400b010801a2bd80260729aae00791fa4be92ea0458ade021a052002404702a918d010db8a006403b00e801100fc12e260808500ec1ca007803a232801a2bd803e02c9b8a0108ca624785f22fd8cee3e29a5675a9c260329db500fc03a006803e010c0021189b8a030884e485403f00081ca232801a3329aae09a8b626e28b9a1538ffe2d68cc669f8bda353842a6b294920fc825a09884f500ec0a2232801a4c9907a2bd9aae0419b8a4ba920606880324638f0e0b488da04b40330068d7a374a15a2f5826a34b9b8a6ab8116072801e2bd82ea29f9dee10fa05228da09e20886c602189121338a4617d8351006c01a009c0a2004401b004801a00c80264c9884e030402700680266ef921500cc026006803204b803a4cd8012259a082004801a00e802600c812e4cd8966072801e4b780e6485834e0d180b204090127c38c326729aca710403b004805a00cc012209801a072804e00c801e03092de4858d56065834e0b687a20ea8e563968e426c49a0e1b093266a6866e6e54027004801a00980a2467402700480a2004801a03992de00994920fc803e00c402b02780b1006c03a004802a072801e0008af609a8b9a153804626a8a665249aca1ae8016041801a127844e11b87b669f8bda2f5814228d9d760d0863a0db804a3c382e60208041012ccca04b89962fca05208d9fd259740470728cca1b1804a04b801e291826a34b8af60098046021a05245c918e07c9f99011c12e34b80a68578045012c1ca007826a34b8af60429b4a021804a6f097ee482404b2918047676920500ec01200a803a02180326ef810a00f802646397ee464403f29d9a6600089aa005810600683be2068005009c2d60c0826a0728d2e0078bfe009403b015801100ac02a0048af64b39b4a04280865fb92d100ac01200a808600c91f641581064b387922b7402b00c91f641580122bd8106072a0521e4801e04e9181003c002006400b46f813a461400735d8a35000c00215f800d000c00a0018052004858a01f85ca2e88002017992617a81ca6ce4003000800f001805e03a800b002a111000c002004878200283227be81ca17e812e02191ca471867e0f391ce0cb8049002c006017800a2e2802a00f803a31f8d060038c3e305812e0c985ea1ae8d2205f827601880021ab8552011865a1a19539018c56e031400f00e80120c8800e0fb800a0fa85e2341805e3098b4219c404757c95ee20e946500ec00a01780126d281ca7da402b58c8006002800e093802a7a3812e08f803a2f385d230580b23ab86a603381e21ac883a12097e500ec00a003824e086803a1828b8a2418c6a6499efa004403b175802a003823e000800a2fa805e00e80e617a848a1ae8d2e1e096b900ec00a00a800e0938b8a0018cca6499a1231b9e3a023400b0038046093800a01c806601785dd002c00e011823e000824e001888604b800a14d803a3ab94d220d8842533403b00080060028536221812e3ab98ce632883a535400b221812e00e806200294e1018c83621094dd00ec88600e812d011c006011805301780e9011c012048800604b80120188002014898a0589a4e011841d014c0620019d5e014841d018c012001800e017825a78e8b1e0078a0e05a8371014c00204b9a4e75780bd011c05220d84a900ed90a539883a641402b01780ad003c1e6004400700a803a162859a001806210e800667f8011001c03a2e8a11a530859a58c859e003800601a812e014898e2658262606403b003806a017801214a866241a8262079400f3ab9d5e017803a0008592179813e0038c6e41a806a01182621478d72000a02a793946e1b44047179813e164805e022816900ec592179813e2338c6e760851241a841a097825613580fe03d8b2203c80460bb4007017800600e805e01e807601b85dd01ec03a41a8252092806a0b0403b41a851201a807a136803901ed06a01e8976004407b41a80e6144806a19884d601e881672a801101ec07a04b8bf20079e3a0044053000807a0148546534407b132961e15198cd01ac012026812e01a808624b894625780d27be931901ac07a026812e01780e6024847e01a409301e992631a840e24480e6024894224a931a24188fe08c9e2d02bdb4a004409b00489126c64093244807a10380e603e9c3601ac12e7df89424c8405f2bd8011014d61a51c961e22180ed00dc96604b402f0fb8085008cb0a004c02e026802e0088cca6ab801e024801202b8036014900a12940536ab8cca01e805e01a8dda1e480523fa84a5014c34e0b69bee5b6915604b8f52014405f41e84a500dc02e332809202b8a526ab801201792ce48191c600d929d017c02e32e8cca02480ae2949aae004805e02e91aa4829c0a48340bb00b8cba32680ae6ab80d64a491ba4b481a224680b9035c02e32e80ae29480d647292a200ddbe27e69a8a00d40d7294805e74a8f523d59156302a05646d9bae) (ReplayFast.packedGroup 5 0x18002003806677b9b8a6999bf2018803e03880720548045003c006524400b60680070008d7a3748006000800a6e28032013400b0028002330800e6e28049003c05a008806e072801e0028062005804200f800e7e88065002c0120f98a7e0008006005804e827805200c4007016800235e80120139b8a038807600fa09e015808600d4003016801601a80020049bbe09a80060188d2e0198ae6145400729989aa0419a66003801a0ef8005000c0120168026018801600e800211381ca007806a00f82da015808a002805e3a58065009c03e01a805a2bd802e01f800200e80160ab8c9a11381ca00782da015802646c808a397800a3e3802a01e403700d8009011c04600240730d7879e020403301c8031022c0b600c402b00a8031009c02600c40872a88031020c20e00c407f254803101eccee00cc03200440072f58005014c71201440771c4809500cc0a200c4073015803e037800b00291c901bc00a474406b00291b9019c00a4734063002916d015c00a46d403f00291a9009c00a17d91b5002c05a00480260058aa60078a66002805601980620108106827879200f917e47c8a5a04c406700480262bc8a6601988927958441019c15a015800a018804a45f80120098aa600280663889f91019c01e1c182fd018c0125248025015c0560098016017c01213b86ba11b8019015c0120098af200b9bbe004800a01784b647c4027016801200981ca09a814a34b86c6015815a018405700481ca00780160068af6002802e0158065018c02600c8012002929e254806204a406745f9f8a47c402f00b9b59018c2aa29181b20e0404f6ab804d017c00a4a8405b4a7800a47140572bd80422ca8046856404f01391bd014ca7e041826a0068cc223b87b63a99df9013c00a4a5404b07683f1011c97602140430fa8085000c002153403b000850d00cd1d600292ad006c002127400b004803a00c80460068032072801e00280427be9216467879e04e401b0068d7a07282ea29f804a000826a8278dd214384467cd404b00c803a011c0a24cd402b2fd802900cccca0068d7a072800a000826a143854e37480460ba8a7e10fa09e1b180320429f3604b9f6a26c804900ccaf6011a0520068b62332800a010803a4829db600c404b11b841a0129079011c1ca00780422bd8f0e04b8a5a3329f6a0068d7a3748002153850e2d8879209a800a1c480161118e8a0138cc219486c60128186481804677d918d012c1ca0078bf234b8942))) (ReplayFast.packedGroup 0 0x12000804e01680560028c9a)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z679:=zu 13 0 [12,5,29] (by decide)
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
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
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
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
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
  have Z1360:=m.sepC 26 (by decide)
  have Z1367:=zu 26 0 [27,30,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1479:=zu 28 0 [30,24,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1753:=zl 33 0 [32,35,37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  intro h16 h26 h32 h64 h78 h87 h90 h92 h96 h102 h118 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u54 := (R u118 (m.sepC 53 (by decide)) 118)
  have u125 := (R u127 (R u126 (R u109 (zu 60 1 [61,62,44] (by decide)) 109) 126) 127)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u63 := (R u127 (m.sepC 62 (by decide)) 127)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s26204 := ⟨⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(zp false [17,20] [40] 1 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1782 u102 102),(zp false [17,24,39] [] 0 0 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,(zl 51 0 [50,49,55,59,19] (by decide))⟩,⟨⟨Z187,(zp true [7,19,38] [] 0 0 (by decide)),Z187,Z187⟩,⟨Z1056,(zp false [3,29,39] [] 0 0 (by decide)),Z1056,Z1056⟩,⟨(R Z2044 u111 111),(zp false [23,33,39] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(zu 55 1 [54,39,23] (by decide))⟩,⟨⟨Z372,(R (R (zp true [14,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z372,Z372⟩,⟨(R Z1222 u32 32),(zp false [5,29,33] [] 0 0 (by decide)),(R Z1222 u32 32),(R Z1222 u32 32)⟩,bk43.1.2.1.2.2.1,(zb 3 4 (by decide))⟩,⟨⟨Z565,(R (R (R (zp true [31,35,37] [] 0 0 (by decide)) u32 32) u96 96) u102 102),Z565,Z565⟩,⟨(R u26 Z1428 26),(R (zp false [9,27,51] [] 0 0 (by decide)) u92 92),(R u26 Z1428 26),(R u26 Z1428 26)⟩,(R u45 bk43.2.2.1.1.2.2 45),(zb 37 5 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (zp true [21,37] [32] 0 1 (by decide)) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z934 u90 90),(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1856,(zp false [18,23,24] [] 0 0 (by decide)),Z1856,Z1856⟩,(zu 51 1 [59,35,19] (by decide))⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [7,31,59] [] 0 0 (by decide)) u32 32) u96 96),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1101,(zp false [5,9,29] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z2061,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z2061,Z2061⟩,(R u126 (zu 57 1 [59,61,49] (by decide)) 126)⟩,⟨⟨Z391,(R (R (R (zp true [19,31,37] [] 0 0 (by decide)) u32 32) u96 96) u102 102),Z391,Z391⟩,⟨Z1299,(zp false [6,17,29] [] 0 0 (by decide)),Z1299,Z1299⟩,bk43.2.1.2.1.2.1,(zb 13 1 (by decide))⟩,⟨⟨(R Z616 u92 92),(R (R (zp true [31,41,55] [] 0 0 (by decide)) u32 32) u96 96),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1495,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),Z1495,Z1495⟩,bk113.1.1.1.2.2.2,(zb 42 5 (by decide))⟩⟩,⟨⟨⟨Z87,(R (R (zp true [31,38] [16] 1 0 (by decide)) u32 32) u96 96),Z87,Z87⟩,⟨Z995,(zp false [3,9,33] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1885,(zp false [20,23,29] [] 0 0 (by decide)),Z1885,Z1885⟩,(R u126 (R u118 (zu 53 1 [52,61,21] (by decide)) 118) 126)⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R (zp true [11,26,31] [] 0 0 (by decide)) u32 32) u96 96),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u118 Z1137 118),(zp false [5,17,39] [] 0 0 (by decide)),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2093,(zp false [33,51,57] [] 0 0 (by decide)),Z2093,Z2093⟩,(m.sepC 59 (by decide))⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [21,31,41] [] 0 0 (by decide)) u32 32) u96 96),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u26 Z1318 26),(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u26 Z1318 26),(R u26 Z1318 26)⟩,bk107.2.1.1.2.2.2,(zb 18 4 (by decide))⟩,⟨⟨(R Z692 u16 16),(zp true [38,41,47] [] 0 0 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u26 Z1536 26),(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),(R u26 Z1536 26),(R u26 Z1536 26)⟩,bk49.1.2.1.2.1,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨Z156,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),Z156,Z156⟩,⟨Z1018,(zp false [3,18,51] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨(R Z1967 u54 54),(zp false [20,29,57] [] 0 0 (by decide)),(R Z1967 u54 54),(R Z1967 u54 54)⟩,(R u127 (zu 54 1 [50,62,38] (by decide)) 127)⟩,⟨⟨(R Z347 u87 87),(R (R (R (zp true [13,31,35] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1161,(zp false [5,23,29] [] 0 0 (by decide)),Z1161,Z1161⟩,(zl 41 0 [40,43,45,33,57] (by decide)),(R u126 (zu 61 1 [57,45,29] (by decide)) 126)⟩,⟨⟨(R Z509 u90 90),(R (zp true [22,47,55] [] 0 0 (by decide)) u87 87),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1383,(zp false [9,20,24] [] 0 0 (by decide)),Z1383,Z1383⟩,bk109.1.2.2.1.2,(zb 26 4 (by decide))⟩,⟨⟨Z758,(zp false [5,57] [40] 1 0 (by decide)),Z758,Z758⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,bk113.2.1.2.1.2.2,(zp true [7,19] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zp true [14,35] [32] 0 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp false [17,29] [40] 1 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨bk43.1.1.2.2.1.1,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,(zu 51 1 [50,55,59] (by decide))⟩,⟨⟨Z192,(R (R (R (zp true [7,22,31] [] 0 0 (by decide)) u32 32) u87 87) u96 96),Z192,Z192⟩,⟨Z1076,(zp false [3,33,39] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨Z2049,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),Z2049,Z2049⟩,(zu 55 1 [51,39,23] (by decide))⟩,⟨⟨(R Z379 u16 16),(R (R (zp true [14,31,47] [] 0 0 (by decide)) u32 32) u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1227 u32 32),(zp false [5,29,57] [] 0 0 (by decide)),(R Z1227 u32 32),(R Z1227 u32 32)⟩,bk107.1.2.2.2.1.2,(zb 7 0 (by decide))⟩,⟨⟨(R Z587 u16 16),(R (R (zp true [31,35,55] [] 0 0 (by decide)) u32 32) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1466,(zp false [9,29,57] [] 0 0 (by decide)),Z1466,Z1466⟩,(R (zl 47 0 [46,45,43,39,15] (by decide)) u16 16),(zb 38 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (R (zp true [22,37] [32] 0 1 (by decide)) u87 87) u102 102),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z982,(zp false [39,51] [40] 0 0 (by decide)),Z982,Z982⟩,⟨Z1863,(zp false [18,23,57] [] 0 0 (by decide)),Z1863,Z1863⟩,(zl 51 1 [50,49,59,35,19] (by decide))⟩,⟨⟨Z258,(zp true [7,35,55] [] 0 0 (by decide)),Z258,Z258⟩,⟨Z1109,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z1109,Z1109⟩,⟨Z2065,(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),Z2065,Z2065⟩,(m.sepC 58 (by decide))⟩,⟨⟨Z395,(R (R (zp true [19,31,55] [] 0 0 (by decide)) u32 32) u96 96),Z395,Z395⟩,⟨(R Z1305 u90 90),(zp false [6,20,29] [] 0 0 (by decide)),(R Z1305 u90 90),(R Z1305 u90 90)⟩,bk43.2.1.2.2.2.2,(zb 14 0 (by decide))⟩,⟨⟨bk45.1.1.1.2.1,(R (R (zp true [31,55,59] [] 0 0 (by decide)) u32 32) u96 96),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨Z1503,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),Z1503,Z1503⟩,bk113.1.1.2.2.1,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (R (zp true [31,47] [16] 0 0 (by decide)) u32 32) u96 96),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z999,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z999,Z999⟩,⟨Z1889,(zp false [20,23,57] [] 0 0 (by decide)),Z1889,Z1889⟩,(R u126 (R u118 (zu 53 1 [49,61,21] (by decide)) 118) 126)⟩,⟨⟨Z307,(R (R (zp true [11,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z307,Z307⟩,⟨Z1142,(zp false [5,18,29] [] 0 0 (by decide)),Z1142,Z1142⟩,(R (zl 39 1 [38,37,35,47,7] (by decide)) u102 102),(R u64 (zu 59 0 [57,63,27] (by decide)) 64)⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (R (zp true [22,26,31] [] 0 0 (by decide)) u32 32) u87 87) u96 96),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u26 Z1322 26),(zp false [9,17,20] [] 0 0 (by decide)),(R u26 Z1322 26),(R u26 Z1322 26)⟩,bk45.1.2.2.2.2.2,(zb 22 0 (by decide))⟩,⟨⟨Z696,(zp false [3,29] [40] 1 0 (by decide)),Z696,Z696⟩,⟨Z1572,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),Z1572,Z1572⟩,bk113.1.2.1.2.2.2,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨Z161,(zp true [41,47] [32] 0 1 (by decide)),Z161,Z161⟩,⟨Z1025,(zp false [3,20,39] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z2017,(zp false [20,51,54] [] 0 0 (by decide)),Z2017,Z2017⟩,(zu 55 0 [54,51,23] (by decide))⟩,⟨⟨(R Z351 u87 87),(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1165,(zp false [5,23,57] [] 0 0 (by decide)),Z1165,Z1165⟩,(zu 41 1 [45,57,9] (by decide)),(R (R u127 (R (R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111) u125 125) 127) u128 128)⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [26,31,38] [] 0 0 (by decide)) u32 32) u96 96),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1398,(zp false [9,23,24] [] 0 0 (by decide)),Z1398,Z1398⟩,(R (R (R u109 (zl 44 1 [45,46,40,36,60,12] (by decide)) 109) u111 111) u125 125),(zb 29 0 (by decide))⟩,⟨⟨(R Z773 u111 111),(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1744,(zp false [17,20,54] [] 0 0 (by decide)),Z1744,Z1744⟩,bk113.2.1.1.2.2.1,(R (zp true [7,37] [32] 0 1 (by decide)) u102 102)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (zp true [19,22] [16] 1 0 (by decide)) u87 87),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z883,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z883,Z883⟩,⟨Z1833,(zp false [17,29,39] [] 0 0 (by decide)),Z1833,Z1833⟩,(zu 51 1 [50,35,19] (by decide))⟩,⟨⟨bk65.2.2.1.2.1.2,(R (R (zp true [7,26,31] [] 0 0 (by decide)) u32 32) u96 96),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R Z1091 u87 87),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2053,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z2053,Z2053⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z383,(R (R (R (zp true [19,22,31] [] 0 0 (by decide)) u32 32) u87 87) u96 96),Z383,Z383⟩,⟨(R (R Z1248 u87 87) u96 96),(zp false [5,51,57] [] 0 0 (by decide)),(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,bk107.1.2.2.1.2.2,(zb 8 5 (by decide))⟩,⟨⟨(R Z591 u16 16),(R (R (R (zp true [31,37,47] [] 0 0 (by decide)) u32 32) u96 96) u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1475,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z1475,Z1475⟩,(R (zl 47 1 [46,45,43,39,15] (by decide)) u111 111),(zb 41 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (R (zp true [28,31] [32] 0 1 (by decide)) u32 32) u96 96),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z986,(zp false [3,5,23] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1873,(zp false [18,29,30] [] 0 0 (by decide)),Z1873,Z1873⟩,bk49.2.2.1.2.1⟩,⟨⟨Z265,(R (zp true [7,37,59] [] 0 0 (by decide)) u102 102),Z265,Z265⟩,⟨Z1126,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),Z1126,Z1126⟩,⟨Z2069,(zp false [29,33,39] [] 0 0 (by decide)),Z2069,Z2069⟩,(R u127 bk107.2.2.2.2.1.2 127)⟩,⟨⟨Z399,(zp true [19,41,55] [] 0 0 (by decide)),Z399,Z399⟩,⟨(R u26 Z1310 26),(zp false [6,29,30] [] 0 0 (by decide)),(R u26 Z1310 26),(R u26 Z1310 26)⟩,bk43.2.2.1.1.1,(zb 14 4 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(zp true [35,38,47] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R Z1515 u125 125),(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),(R Z1515 u125 125),(R Z1515 u125 125)⟩,bk113.1.1.2.2.2.1,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (R (zp true [31,55] [16] 1 0 (by decide)) u32 32) u96 96),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1003,(zp false [3,17,24] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(zu 54 0 [55,50,38] (by decide))⟩,⟨⟨Z320,(R (R (zp true [11,31,59] [] 0 0 (by decide)) u32 32) u96 96),Z320,Z320⟩,⟨Z1152,(zp false [5,20,29] [] 0 0 (by decide)),Z1152,Z1152⟩,(R u45 bk43.1.2.1.1.2.1 45),(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨Z472,(R (R (R (zp true [22,31,38] [] 0 0 (by decide)) u32 32) u87 87) u96 96),Z472,Z472⟩,⟨(R u26 Z1326 26),(zp false [9,17,29] [] 0 0 (by decide)),(R u26 Z1326 26),(R u26 Z1326 26)⟩,bk45.1.2.2.1.1,(zb 23 2 (by decide))⟩,⟨⟨(R Z747 u16 16),(zp false [5,17] [40] 1 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1589,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),Z1589,Z1589⟩,(R u118 bk113.1.2.2.1.2.2 118),(zb 59 1 (by decide))⟩⟩,⟨⟨⟨Z174,(R (R (R (zp true [7,13,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z174,Z174⟩,⟨Z1034,(zp false [3,23,39] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨Z2022,(R (zp false [23,27,29] [] 0 0 (by decide)) u92 92),Z2022,Z2022⟩,(R u64 (zu 55 0 [51,63,39] (by decide)) 64)⟩,⟨⟨Z356,(R (R (zp true [13,37,41] [] 0 0 (by decide)) u78 78) u102 102),Z356,Z356⟩,⟨Z1173,(zp false [5,24,57] [] 0 0 (by decide)),Z1173,Z1173⟩,(zl 41 1 [40,43,45,57,9] (by decide)),(R u127 (R (R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111) u125 125) 127)⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [26,31,59] [] 0 0 (by decide)) u32 32) u96 96),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R Z1411 u92 92),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,bk45.2.1.2.2.2.2,(zb 33 5 (by decide))⟩,⟨⟨Z808,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z808,Z808⟩,⟨Z1754,(zp false [17,23,29] [] 0 0 (by decide)),Z1754,Z1754⟩,bk113.2.1.1.1.2.1,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R (R (zp true [21,31] [16] 0 0 (by decide)) u32 32) u96 96),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R Z930 u90 90),(zp false [23,29] [40] 1 0 (by decide)),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1847,(zp false [17,39,57] [] 0 0 (by decide)),Z1847,Z1847⟩,(zu 51 1 [49,35,19] (by decide))⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (zp true [7,31,38] [] 0 0 (by decide)) u32 32) u96 96),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1096,(zp false [5,6,29] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z2057,(zp false [24,51,57] [] 0 0 (by decide)),Z2057,Z2057⟩,(zu 57 0 [59,49,41] (by decide))⟩,⟨⟨Z387,(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),Z387,Z387⟩,⟨(R Z1253 u96 96),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),(R Z1253 u96 96),(R Z1253 u96 96)⟩,bk107.2.1.1.2.1.2,(zb 11 3 (by decide))⟩,⟨⟨(R Z612 u92 92),(R (R (zp true [31,38,47] [] 0 0 (by decide)) u32 32) u96 96),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1488,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Z1488,Z1488⟩,bk49.1.1.1.1.2.2,(zb 41 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (R (zp true [31,35] [16] 1 0 (by decide)) u32 32) u96 96),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z991,(zp false [3,5,39] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1880,(zp false [18,29,54] [] 0 0 (by decide)),Z1880,Z1880⟩,bk113.2.2.1.2.2.2⟩,⟨⟨(R Z294 u78 78),(R (R (zp true [11,14,31] [] 0 0 (by decide)) u32 32) u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1132,(zp false [5,17,24] [] 0 0 (by decide)),Z1132,Z1132⟩,⟨Z2083,(zp false [29,39,54] [] 0 0 (by decide)),Z2083,Z2083⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z403,(R (R (zp true [21,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z403,Z403⟩,⟨(R u26 Z1314 26),(zp false [6,29,54] [] 0 0 (by decide)),(R u26 Z1314 26),(R u26 Z1314 26)⟩,bk107.2.1.2.1.1,(zb 17 4 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [37,38,47] [] 0 0 (by decide)) u102 102),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1519,(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92),Z1519,Z1519⟩,(R u113 (zl 48 1 [49,50,52,56,32,16] (by decide)) 113),(zb 51 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1007,(zp false [3,17,51] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1956,(zp false [20,29,33] [] 0 0 (by decide)),Z1956,Z1956⟩,(R u127 (zu 54 1 [55,52,62] (by decide)) 127)⟩,⟨⟨Z331,(R (R (R (zp true [13,21,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z331,Z331⟩,⟨Z1157,(zp false [5,20,54] [] 0 0 (by decide)),Z1157,Z1157⟩,(R u109 bk107.1.2.1.2.1.1 109),(R (R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨Z500,(R (R (R (zp true [22,31,59] [] 0 0 (by decide)) u32 32) u87 87) u96 96),Z500,Z500⟩,⟨Z1360,(zp false [9,18,24] [] 0 0 (by decide)),Z1360,Z1360⟩,bk45.2.1.1.2.2.2,(zb 25 5 (by decide))⟩,⟨⟨Z752,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),Z752,Z752⟩,⟨(R u127 Z1617 127),(zp false [17,18,29] [] 0 0 (by decide)),(R u127 Z1617 127),(R u127 Z1617 127)⟩,(m.sepC 50 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨⟨Z180,(R (zp true [7,19,22] [] 0 0 (by decide)) u87 87),Z180,Z180⟩,⟨(R Z1039 u92 92),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2032,(zp false [23,29,39] [] 0 0 (by decide)),Z2032,Z2032⟩,(R u118 (zu 55 1 [54,53,51] (by decide)) 118)⟩,⟨⟨Z363,(R (R (R (zp true [14,22,31] [] 0 0 (by decide)) u32 32) u87 87) u96 96),Z363,Z363⟩,⟨Z1208,(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),Z1208,Z1208⟩,bk43.2.1.1.1.1,(zb 0 4 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [28,31,41] [] 0 0 (by decide)) u32 32) u96 96),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1421,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z1421,Z1421⟩,bk109.2.2.1.1.1,(zb 35 3 (by decide))⟩,⟨⟨(R (R Z824 u78 78) u96 96),(R (R (zp false [15,27] [40] 0 0 (by decide)) u16 16) u92 92),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R Z1778 u102 102),(zp false [17,23,57] [] 0 0 (by decide)),(R Z1778 u102 102),(R Z1778 u102 102)⟩,(zu 51 0 [55,59,35] (by decide)),(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(zp false [17,23] [40] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1784,(zp false [17,24,57] [] 0 0 (by decide)),Z1784,Z1784⟩,(zl 51 0 [50,49,55,35,19] (by decide))⟩,⟨⟨Z188,(zp true [7,19,47] [] 0 0 (by decide)),Z188,Z188⟩,⟨Z1057,(zp false [3,29,51] [] 0 0 (by decide)),Z1057,Z1057⟩,⟨(R Z2046 u111 111),(zp false [23,33,51] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u118 (zu 55 1 [53,51,39] (by decide)) 118)⟩,⟨⟨(R Z375 u16 16),(R (R (R (zp true [14,31,37] [] 0 0 (by decide)) u32 32) u96 96) u102 102),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1223 u32 32),(zp false [5,29,39] [] 0 0 (by decide)),(R Z1223 u32 32),(R Z1223 u32 32)⟩,bk43.2.1.1.2.1.2,(zb 3 5 (by decide))⟩,⟨⟨Z573,(R (R (zp true [31,35,38] [] 0 0 (by decide)) u32 32) u96 96),Z573,Z573⟩,⟨(R u26 Z1429 26),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),(R u26 Z1429 26),(R u26 Z1429 26)⟩,(R u45 bk43.2.2.1.1.2.1 45),(zb 38 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (R (R (zp true [22,31] [16] 1 0 (by decide)) u32 32) u87 87) u96 96),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z941,(zp false [29,33] [40] 1 0 (by decide)),Z941,Z941⟩,⟨Z1858,(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),Z1858,Z1858⟩,(zl 51 1 [50,49,55,59,35] (by decide))⟩,⟨⟨Z244,(R (zp true [7,35,37] [] 0 0 (by decide)) u102 102),Z244,Z244⟩,⟨Z1103,(zp false [5,9,39] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z2062,(R (zp false [27,33,39] [] 0 0 (by decide)) u92 92),Z2062,Z2062⟩,(R u126 (zu 57 1 [59,61,41] (by decide)) 126)⟩,⟨⟨Z392,(R (R (zp true [19,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z392,Z392⟩,⟨(R Z1301 u90 90),(R (zp false [6,18,27] [] 0 0 (by decide)) u92 92),(R Z1301 u90 90),(R Z1301 u90 90)⟩,bk43.2.1.2.2.1.1,(zb 13 2 (by decide))⟩,⟨⟨(R Z617 u92 92),(R (R (zp true [31,41,59] [] 0 0 (by decide)) u32 32) u96 96),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1497,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),Z1497,Z1497⟩,bk113.1.1.1.1.2.2,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨Z88,(R (R (zp true [31,38] [32] 0 1 (by decide)) u32 32) u96 96),Z88,Z88⟩,⟨Z996,(zp false [3,9,39] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1886,(zp false [20,23,33] [] 0 0 (by decide)),Z1886,Z1886⟩,(R u126 (R u118 (zu 53 1 [55,49,61] (by decide)) 118) 126)⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R (zp true [11,28,31] [] 0 0 (by decide)) u32 32) u96 96),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u118 Z1139 118),(zp false [5,17,51] [] 0 0 (by decide)),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2094,(zp false [39,51,54] [] 0 0 (by decide)),Z2094,Z2094⟩,(zu 59 0 [58,57,27] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u32 32) u96 96),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u26 Z1319 26),(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),(R u26 Z1319 26),(R u26 Z1319 26)⟩,bk107.2.1.1.2.2.1,(zb 18 5 (by decide))⟩,⟨⟨(R Z693 u16 16),(zp true [38,47,55] [] 0 0 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1543 u32 32) u62 62),(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),(R (R Z1543 u32 32) u62 62),(R (R Z1543 u32 32) u62 62)⟩,bk49.1.2.1.1.2.2,(zb 54 5 (by decide))⟩⟩,⟨⟨⟨Z158,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),Z158,Z158⟩,⟨Z1019,(zp false [3,20,23] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨(R Z1969 u54 54),(zp false [20,33,39] [] 0 0 (by decide)),(R Z1969 u54 54),(R Z1969 u54 54)⟩,(R (zl 54 1 [55,52,50,38,22] (by decide)) u87 87)⟩,⟨⟨Z348,(R (R (R (R (zp true [13,31,37] [] 0 0 (by decide)) u32 32) u78 78) u96 96) u102 102),Z348,Z348⟩,⟨Z1162,(zp false [5,23,33] [] 0 0 (by decide)),Z1162,Z1162⟩,(zl 41 0 [40,43,45,33,9] (by decide)),(R u126 (R u118 (zu 61 1 [53,45,29] (by decide)) 118) 126)⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R (zp true [26,28,31] [] 0 0 (by decide)) u32 32) u96 96),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1385,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z1385,Z1385⟩,bk109.1.2.1.2.2.2,(zb 27 0 (by decide))⟩,⟨⟨Z764,(zp false [6,29] [40] 1 0 (by decide)),Z764,Z764⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [17,20,29] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,bk113.2.1.2.2.1,(R (R (zp true [7,31] [16] 1 0 (by decide)) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp false [17,39] [40] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,(zu 51 1 [50,55,19] (by decide))⟩,⟨⟨Z193,(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),Z193,Z193⟩,⟨Z1077,(zp false [3,39,51] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨Z2050,(R (zp false [24,27,33] [] 0 0 (by decide)) u92 92),Z2050,Z2050⟩,(R (zl 55 1 [54,51,63,39,23] (by decide)) u128 128)⟩,⟨⟨Z380,(R (R (zp true [14,31,55] [] 0 0 (by decide)) u32 32) u96 96),Z380,Z380⟩,⟨Z1239,(zp false [5,30,39] [] 0 0 (by decide)),Z1239,Z1239⟩,bk107.2.1.1.1.1,(zb 7 1 (by decide))⟩,⟨⟨(R Z588 u16 16),(R (R (zp true [31,35,59] [] 0 0 (by decide)) u32 32) u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1467,(zp false [9,33,51] [] 0 0 (by decide)),Z1467,Z1467⟩,(zu 47 1 [45,39,15] (by decide)),(zb 38 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (R (zp true [26,31] [16] 1 0 (by decide)) u32 32) u96 96),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R Z983 u87 87),(zp false [3,5,6] [] 0 0 (by decide)),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1864,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z1864,Z1864⟩,(zl 51 1 [50,55,59,35,19] (by decide))⟩,⟨⟨Z261,(R (zp true [7,37,38] [] 0 0 (by decide)) u102 102),Z261,Z261⟩,⟨Z1112,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z1112,Z1112⟩,⟨Z2066,(zp false [29,30,39] [] 0 0 (by decide)),Z2066,Z2066⟩,bk43.2.2.2.1.2.1⟩,⟨⟨Z396,(R (R (zp true [19,31,59] [] 0 0 (by decide)) u32 32) u96 96),Z396,Z396⟩,⟨Z1306,(zp false [6,23,29] [] 0 0 (by decide)),Z1306,Z1306⟩,bk43.2.1.2.2.1.2,(zb 14 1 (by decide))⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [35,37,38] [] 0 0 (by decide)) u102 102),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1506,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Z1506,Z1506⟩,bk113.1.1.2.1.2.1,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (R (zp true [31,47] [16] 1 0 (by decide)) u32 32) u96 96),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1000,(zp false [3,17,18] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1890,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),Z1890,Z1890⟩,(R u118 (R (zl 53 1 [52,55,49,37,21] (by decide)) u102 102) 118)⟩,⟨⟨Z308,(R (R (zp true [11,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z308,Z308⟩,⟨Z1149,(zp false [5,20,23] [] 0 0 (by decide)),Z1149,Z1149⟩,(R (zl 39 1 [38,37,35,55,7] (by decide)) u102 102),(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨Z455,(R (R (R (zp true [22,28,31] [] 0 0 (by decide)) u32 32) u87 87) u96 96),Z455,Z455⟩,⟨(R u26 Z1323 26),(zp false [9,17,23] [] 0 0 (by decide)),(R u26 Z1323 26),(R u26 Z1323 26)⟩,bk45.1.2.2.2.1,(zb 22 3 (by decide))⟩,⟨⟨(R Z697 u16 16),(zp false [3,39] [40] 1 0 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1583,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),Z1583,Z1583⟩,bk113.1.2.1.2.2.1,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨Z164,(zp true [41,55] [32] 0 1 (by decide)),Z164,Z164⟩,⟨Z1027,(zp false [3,20,51] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨Z2018,(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),Z2018,Z2018⟩,(R u64 (zu 55 0 [54,63,39] (by decide)) 64)⟩,⟨⟨(R Z352 u87 87),(R (R (R (zp true [13,31,55] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1166,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),Z1166,Z1166⟩,(zu 41 1 [33,57,9] (by decide)),(R (R u127 (R (R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111) u125 125) 127) u128 128)⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [26,31,41] [] 0 0 (by decide)) u32 32) u96 96),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1403,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),Z1403,Z1403⟩,(m.sepC 45 (by decide)),(m.conC 5 (by decide))⟩,⟨⟨(R Z774 u111 111),(zp false [9,17] [40] 1 0 (by decide)),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1745,(zp false [17,20,57] [] 0 0 (by decide)),Z1745,Z1745⟩,bk113.2.1.1.2.1,(zp true [7,55] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (R (zp true [19,31] [16] 1 0 (by decide)) u32 32) u96 96),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z906,(zp false [20,29] [40] 1 0 (by decide)),Z906,Z906⟩,⟨Z1837,(zp false [17,29,51] [] 0 0 (by decide)),Z1837,Z1837⟩,(zu 51 1 [49,55,59] (by decide))⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (zp true [7,28,31] [] 0 0 (by decide)) u32 32) u96 96),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1093,(zp false [5,6,17] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z2054,(zp false [24,29,57] [] 0 0 (by decide)),Z2054,Z2054⟩,bk113.2.2.2.2.1.2⟩,⟨⟨Z384,(R (R (zp true [19,22,37] [] 0 0 (by decide)) u87 87) u102 102),Z384,Z384⟩,⟨(R (R Z1249 u87 87) u96 96),(zp false [6,9,23] [] 0 0 (by decide)),(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,bk107.1.2.2.1.1,(zb 11 0 (by decide))⟩,⟨⟨Z592,(R (R (R (zp true [31,37,55] [] 0 0 (by decide)) u32 32) u96 96) u102 102),Z592,Z592⟩,⟨Z1477,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z1477,Z1477⟩,(R (R (zl 47 1 [46,45,43,63,15] (by decide)) u111 111) u128 128),(zb 41 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [28,35] [32] 0 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R Z988 u87 87),(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1875,(zp false [18,29,33] [] 0 0 (by decide)),Z1875,Z1875⟩,(R u118 bk113.2.2.1.2.1 118)⟩,⟨⟨Z267,(zp true [7,38,55] [] 0 0 (by decide)),Z267,Z267⟩,⟨(R u118 Z1128 118),(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2080,(zp false [29,33,51] [] 0 0 (by decide)),Z2080,Z2080⟩,bk107.2.2.2.1.2.2⟩,⟨⟨Z400,(zp true [19,47,55] [] 0 0 (by decide)),Z400,Z400⟩,⟨(R u26 Z1311 26),(zp false [6,29,33] [] 0 0 (by decide)),(R u26 Z1311 26),(R u26 Z1311 26)⟩,bk107.2.1.2.1.2.2,(zb 14 5 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(zp true [35,38,55] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R Z1516 u125 125),(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),(R Z1516 u125 125),(R Z1516 u125 125)⟩,bk113.1.2.1.1.2.2,(zb 47 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (R (zp true [31,55] [32] 0 1 (by decide)) u32 32) u96 96),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1004,(zp false [3,17,29] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(zu 54 0 [55,38,22] (by decide))⟩,⟨⟨Z323,(zp true [11,35,41] [] 0 0 (by decide)),Z323,Z323⟩,⟨Z1153,(zp false [5,20,33] [] 0 0 (by decide)),Z1153,Z1153⟩,(R u45 bk43.1.2.1.2.1.2 45),(R (R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R u26 Z475 26),(R (R (R (zp true [22,31,41] [] 0 0 (by decide)) u32 32) u87 87) u96 96),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1327 26),(zp false [9,17,39] [] 0 0 (by decide)),(R u26 Z1327 26),(R u26 Z1327 26)⟩,bk45.1.2.1.2.2.2,(zb 23 4 (by decide))⟩,⟨⟨(R Z748 u16 16),(zp false [5,23] [40] 1 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1610,(zp false [17,18,20] [] 0 0 (by decide)),Z1610,Z1610⟩,bk113.2.1.1.1.1,(zb 59 2 (by decide))⟩⟩,⟨⟨⟨Z175,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z175,Z175⟩,⟨(R Z1036 u92 92),(zp false [3,23,51] [] 0 0 (by decide)),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2025,(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),Z2025,Z2025⟩,(R u64 (zu 55 0 [51,63,23] (by decide)) 64)⟩,⟨⟨Z357,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),Z357,Z357⟩,⟨Z1204,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),Z1204,Z1204⟩,(zl 41 1 [40,45,33,57,9] (by decide)),(R u64 (zu 63 0 [59,55,47] (by decide)) 64)⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [28,31,35] [] 0 0 (by decide)) u32 32) u96 96),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u26 Z1415 26),(zp false [9,24,29] [] 0 0 (by decide)),(R u26 Z1415 26),(R u26 Z1415 26)⟩,bk45.2.1.2.2.1,(zb 35 0 (by decide))⟩,⟨⟨Z810,(zp false [9,29] [40] 1 0 (by decide)),Z810,Z810⟩,⟨Z1771,(zp false [17,23,33] [] 0 0 (by decide)),Z1771,Z1771⟩,(zl 50 1 [51,54,58,34,18] (by decide)),(R (zp true [13,21] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(R (R (zp true [21,31] [16] 1 0 (by decide)) u32 32) u96 96),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R Z931 u90 90),(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1849,(zp false [17,51,57] [] 0 0 (by decide)),Z1849,Z1849⟩,(zu 51 1 [55,59,35] (by decide))⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [7,31,41] [] 0 0 (by decide)) u32 32) u96 96),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1097,(zp false [5,9,17] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z2058,(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),Z2058,Z2058⟩,(R u26 (zu 57 0 [59,41,25] (by decide)) 26)⟩,⟨⟨Z388,(R (R (zp true [19,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z388,Z388⟩,⟨Z1254,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),Z1254,Z1254⟩,(R (R u107 (zl 42 1 [43,40,46,34,58,10] (by decide)) 107) u111 111),(zb 11 4 (by decide))⟩,⟨⟨Z613,(R (R (zp true [31,38,55] [] 0 0 (by decide)) u32 32) u96 96),Z613,Z613⟩,⟨Z1489,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z1489,Z1489⟩,(R u49 (zl 48 0 [49,50,52,56,32,16] (by decide)) 49),(zb 42 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (R (zp true [31,35] [32] 0 1 (by decide)) u32 32) u96 96),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z992,(zp false [3,5,51] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1882,(zp false [18,29,57] [] 0 0 (by decide)),Z1882,Z1882⟩,bk113.2.2.1.2.2.1⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R (zp true [11,19,31] [] 0 0 (by decide)) u32 32) u96 96),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1133,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),Z1133,Z1133⟩,⟨Z2084,(zp false [29,51,54] [] 0 0 (by decide)),Z2084,Z2084⟩,(R u127 bk107.2.2.2.2.2.2 127)⟩,⟨⟨Z404,(R (R (zp true [21,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z404,Z404⟩,⟨(R u26 Z1315 26),(zp false [6,51,54] [] 0 0 (by decide)),(R u26 Z1315 26),(R u26 Z1315 26)⟩,bk107.2.1.2.2.2.1,(zb 17 5 (by decide))⟩,⟨⟨(R Z665 u78 78),(R (zp true [37,38,55] [] 0 0 (by decide)) u102 102),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u26 Z1524 26),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),(R u26 Z1524 26),(R u26 Z1524 26)⟩,(m.sepC 49 (by decide)),(zb 51 2 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [35,38] [32] 0 1 (by decide)),Z139,Z139⟩,⟨Z1008,(zp false [3,18,23] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨(R Z1964 u54 54),(zp false [20,29,39] [] 0 0 (by decide)),(R Z1964 u54 54),(R Z1964 u54 54)⟩,(R u127 (zu 54 1 [55,50,62] (by decide)) 127)⟩,⟨⟨Z333,(R (R (R (R (zp true [13,22,31] [] 0 0 (by decide)) u32 32) u78 78) u87 87) u96 96),Z333,Z333⟩,⟨Z1158,(zp false [5,20,57] [] 0 0 (by decide)),Z1158,Z1158⟩,(R u109 bk107.1.2.1.2.1.2 109),(R (R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (zp true [22,35,55] [] 0 0 (by decide)) u87 87),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1367,(R (zp false [9,18,27] [] 0 0 (by decide)) u92 92),Z1367,Z1367⟩,(R u45 (zl 44 0 [45,46,40,36,60,12] (by decide)) 45),(zb 26 0 (by decide))⟩,⟨⟨Z753,(zp false [5,29] [40] 1 0 (by decide)),Z753,Z753⟩,⟨(R (R Z1619 u87 87) u96 96),(zp false [17,18,51] [] 0 0 (by decide)),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,bk49.2.1.2.1.2.1,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨Z184,(R (R (zp true [7,19,31] [] 0 0 (by decide)) u32 32) u96 96),Z184,Z184⟩,⟨(R Z1040 u92 92),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2038,(zp false [23,29,51] [] 0 0 (by decide)),Z2038,Z2038⟩,(R u118 (zu 55 1 [54,53,39] (by decide)) 118)⟩,⟨⟨Z365,(R (R (zp true [14,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z365,Z365⟩,⟨Z1211,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),Z1211,Z1211⟩,bk43.1.2.2.2.1.1,(m.conC 10 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u32 32) u96 96),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1422,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),Z1422,Z1422⟩,(R u126 bk109.2.2.1.1.2 126),(zb 37 0 (by decide))⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u92 92),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R Z1779 u102 102),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),(R Z1779 u102 102),(R Z1779 u102 102)⟩,(zu 51 0 [55,59,19] (by decide)),(R (zp true [13,41] [16] 1 0 (by decide)) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (R (zp true [14,31] [16] 1 0 (by decide)) u32 32) u96 96),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp false [17,24] [40] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,(zl 51 0 [50,55,59,35,19] (by decide))⟩,⟨⟨Z189,(zp true [7,19,55] [] 0 0 (by decide)),Z189,Z189⟩,⟨Z1063,(zp false [3,29,54] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨(R Z2047 u111 111),(zp false [23,39,51] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u118 (zu 55 1 [53,51,23] (by decide)) 118)⟩,⟨⟨(R Z377 u16 16),(R (R (zp true [14,31,38] [] 0 0 (by decide)) u32 32) u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1224,(zp false [5,29,51] [] 0 0 (by decide)),Z1224,Z1224⟩,(R u43 (zl 42 0 [43,40,46,34,58,10] (by decide)) 43),(zb 5 2 (by decide))⟩,⟨⟨Z579,(R (R (zp true [31,35,41] [] 0 0 (by decide)) u32 32) u96 96),Z579,Z579⟩,⟨Z1433,(zp false [9,29,33] [] 0 0 (by decide)),Z1433,Z1433⟩,(m.sepC 47 (by decide)),(zb 38 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (R (R (zp true [22,31] [32] 0 1 (by decide)) u32 32) u87 87) u96 96),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z959,(zp false [29,51] [40] 1 0 (by decide)),Z959,Z959⟩,⟨Z1859,(zp false [18,23,29] [] 0 0 (by decide)),Z1859,Z1859⟩,(zl 51 1 [50,49,55,59,19] (by decide))⟩,⟨⟨Z247,(zp true [7,35,38] [] 0 0 (by decide)),Z247,Z247⟩,⟨Z1106,(zp false [5,9,57] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z2063,(R (zp false [27,33,57] [] 0 0 (by decide)) u92 92),Z2063,Z2063⟩,(R u126 (zu 57 1 [61,49,41] (by decide)) 126)⟩,⟨⟨Z393,(R (R (zp true [19,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z393,Z393⟩,⟨(R Z1302 u90 90),(zp false [6,18,29] [] 0 0 (by decide)),(R Z1302 u90 90),(R Z1302 u90 90)⟩,bk43.2.1.2.1.1,(zb 13 3 (by decide))⟩,⟨⟨Z618,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u32 32) u96 96),Z618,Z618⟩,⟨Z1498,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z1498,Z1498⟩,bk113.1.1.1.1.2.1,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (R (zp true [31,41] [16] 1 0 (by decide)) u32 32) u96 96),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z997,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z997,Z997⟩,⟨Z1887,(zp false [20,23,39] [] 0 0 (by decide)),Z1887,Z1887⟩,(R u118 (zu 53 1 [55,49,21] (by decide)) 118)⟩,⟨⟨Z300,(R (R (zp true [11,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z300,Z300⟩,⟨(R u118 Z1140 118),(zp false [5,17,54] [] 0 0 (by decide)),(R u118 Z1140 118),(R u118 Z1140 118)⟩,(zu 39 1 [47,55,7] (by decide)),(R u64 (zu 59 0 [58,63,27] (by decide)) 64)⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [21,31,55] [] 0 0 (by decide)) u32 32) u96 96),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u26 Z1320 26),(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),(R u26 Z1320 26),(R u26 Z1320 26)⟩,bk107.2.2.1.1.1,(zb 20 0 (by decide))⟩,⟨⟨(R Z694 u16 16),(zp true [47,55,59] [] 0 0 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u126 Z1554 126),(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),(R u126 Z1554 126),(R u126 Z1554 126)⟩,(R u118 bk113.1.2.2.1.1 118),(zb 55 0 (by decide))⟩⟩,⟨⟨⟨Z159,(R (zp true [37,55] [16] 1 0 (by decide)) u102 102),Z159,Z159⟩,⟨Z1021,(zp false [3,20,29] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z1996,(zp false [20,33,51] [] 0 0 (by decide)),Z1996,Z1996⟩,(m.sepC 55 (by decide))⟩,⟨⟨(R Z349 u87 87),(R (R (R (zp true [13,31,38] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1163,(zp false [5,23,51] [] 0 0 (by decide)),Z1163,Z1163⟩,(zl 41 0 [40,43,45,57,9] (by decide)),(R (R u126 (R (zl 61 1 [60,63,57,45,29] (by decide)) u125 125) 126) u128 128)⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R (zp true [26,31,35] [] 0 0 (by decide)) u32 32) u96 96),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1386,(zp false [9,20,29] [] 0 0 (by decide)),Z1386,Z1386⟩,bk109.1.2.1.2.2.1,(zb 28 0 (by decide))⟩,⟨⟨Z767,(zp false [6,51] [40] 0 0 (by decide)),Z767,Z767⟩,⟨Z1731,(zp false [17,20,39] [] 0 0 (by decide)),Z1731,Z1731⟩,bk113.2.1.2.1.2.1,(R (R (zp true [7,31] [32] 0 1 (by decide)) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zp true [14,41] [32] 0 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp false [17,57] [40] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,(zu 51 1 [50,59,35] (by decide))⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [7,22,55] [] 0 0 (by decide)) u87 87),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R Z1089 u87 87),(zp false [3,39,54] [] 0 0 (by decide)),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2051,(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),Z2051,Z2051⟩,(m.sepC 56 (by decide))⟩,⟨⟨Z381,(R (R (zp true [14,31,59] [] 0 0 (by decide)) u32 32) u96 96),Z381,Z381⟩,⟨Z1243,(zp false [5,33,39] [] 0 0 (by decide)),Z1243,Z1243⟩,bk107.1.2.2.2.1.1,(zb 7 3 (by decide))⟩,⟨⟨Z589,(R (R (R (zp true [31,37,38] [] 0 0 (by decide)) u32 32) u96 96) u102 102),Z589,Z589⟩,⟨Z1471,(zp false [9,39,51] [] 0 0 (by decide)),Z1471,Z1471⟩,(zu 47 1 [43,39,15] (by decide)),(zb 38 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (R (zp true [26,31] [32] 0 1 (by decide)) u32 32) u96 96),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R Z984 u87 87),(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1866,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),Z1866,Z1866⟩,(zl 51 1 [49,55,59,35,19] (by decide))⟩,⟨⟨Z262,(R (zp true [7,37,47] [] 0 0 (by decide)) u102 102),Z262,Z262⟩,⟨Z1124,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z1124,Z1124⟩,⟨Z2067,(zp false [29,30,51] [] 0 0 (by decide)),Z2067,Z2067⟩,(R (zl 58 0 [59,56,62,50,26] (by decide)) u63 63)⟩,⟨⟨Z397,(zp true [19,35,55] [] 0 0 (by decide)),Z397,Z397⟩,⟨(R u26 Z1308 26),(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),(R u26 Z1308 26),(R u26 Z1308 26)⟩,bk43.2.1.1.2.2.2,(zb 14 2 (by decide))⟩,⟨⟨bk45.1.1.2.1.1,(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1509,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),Z1509,Z1509⟩,bk113.1.2.1.1.1,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (R (zp true [31,47] [32] 0 0 (by decide)) u32 32) u96 96),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1001,(zp false [3,17,20] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨bk45.1.1.2.2.1,(zp false [20,24,57] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(m.sepC 54 (by decide))⟩,⟨⟨Z309,(R (R (zp true [11,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z309,Z309⟩,⟨Z1150,(zp false [5,20,24] [] 0 0 (by decide)),Z1150,Z1150⟩,(R (zl 39 1 [38,37,47,55,7] (by decide)) u102 102),(R u64 (zu 59 0 [63,51,27] (by decide)) 64)⟩,⟨⟨Z459,(R (R (R (zp true [22,31,35] [] 0 0 (by decide)) u32 32) u87 87) u96 96),Z459,Z459⟩,⟨(R u26 Z1324 26),(zp false [9,17,24] [] 0 0 (by decide)),(R u26 Z1324 26),(R u26 Z1324 26)⟩,bk45.2.1.1.1.1,(zb 23 0 (by decide))⟩,⟨⟨Z724,(zp false [5,9] [40] 1 0 (by decide)),Z724,Z724⟩,⟨Z1584,(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),Z1584,Z1584⟩,(R u118 bk113.1.2.2.2.2.1 118),(zb 58 3 (by decide))⟩⟩,⟨⟨⟨Z172,(zp true [47,55] [32] 0 1 (by decide)),Z172,Z172⟩,⟨Z1028,(zp false [3,23,29] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z2020,(zp false [23,24,29] [] 0 0 (by decide)),Z2020,Z2020⟩,(R u64 (zu 55 0 [54,63,23] (by decide)) 64)⟩,⟨⟨Z353,(R (R (R (zp true [13,31,59] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z353,Z353⟩,⟨Z1167,(zp false [5,24,29] [] 0 0 (by decide)),Z1167,Z1167⟩,(zl 41 1 [40,43,45,33,57] (by decide)),(R (R u127 (R (R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111) u125 125) 127) u128 128)⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u32 32) u96 96),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1404,(zp false [9,23,29] [] 0 0 (by decide)),Z1404,Z1404⟩,bk45.2.2.1.1.2.1,(m.conC 11 (by decide))⟩,⟨⟨(R Z775 u111 111),(zp false [9,20] [40] 1 0 (by decide)),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1746,(zp false [17,23,24] [] 0 0 (by decide)),Z1746,Z1746⟩,bk113.2.1.1.1.2.2,(R (R (zp true [11,31] [16] 1 0 (by decide)) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (R (zp true [19,31] [32] 0 1 (by decide)) u32 32) u96 96),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z921,(zp false [20,51] [40] 0 0 (by decide)),Z921,Z921⟩,⟨Z1840,(zp false [17,29,54] [] 0 0 (by decide)),Z1840,Z1840⟩,(zu 51 1 [49,55,35] (by decide))⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (zp true [7,31,35] [] 0 0 (by decide)) u32 32) u96 96),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R Z1094 u87 87),(zp false [5,6,20] [] 0 0 (by decide)),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2055,(zp false [24,33,51] [] 0 0 (by decide)),Z2055,Z2055⟩,(R (zl 56 1 [57,58,60,40,24] (by decide)) u125 125)⟩,⟨⟨Z385,(R (zp true [19,22,38] [] 0 0 (by decide)) u87 87),Z385,Z385⟩,⟨(R (R Z1251 u87 87) u96 96),(zp false [6,9,24] [] 0 0 (by decide)),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,bk107.1.2.1.2.2.2,(zb 11 1 (by decide))⟩,⟨⟨Z593,(R (R (R (zp true [31,37,59] [] 0 0 (by decide)) u32 32) u96 96) u102 102),Z593,Z593⟩,⟨Z1479,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),Z1479,Z1479⟩,(R (R (zl 47 1 [46,45,39,63,15] (by decide)) u111 111) u128 128),(zb 41 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z989,(zp false [3,5,29] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1876,(zp false [18,29,39] [] 0 0 (by decide)),Z1876,Z1876⟩,(R u118 bk113.2.2.1.1.2.1 118)⟩,⟨⟨Z270,(zp true [7,47,55] [] 0 0 (by decide)),Z270,Z270⟩,⟨(R u118 Z1130 118),(zp false [5,17,20] [] 0 0 (by decide)),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z2081,(zp false [29,33,54] [] 0 0 (by decide)),Z2081,Z2081⟩,bk107.2.2.2.1.2.1⟩,⟨⟨Z401,(R (R (R (zp true [21,22,31] [] 0 0 (by decide)) u32 32) u87 87) u96 96),Z401,Z401⟩,⟨(R u26 Z1312 26),(zp false [6,29,39] [] 0 0 (by decide)),(R u26 Z1312 26),(R u26 Z1312 26)⟩,bk107.2.1.2.1.2.1,(zb 17 1 (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(zp true [35,41,55] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R Z1517 u125 125),(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),(R Z1517 u125 125),(R Z1517 u125 125)⟩,bk113.1.2.1.1.2.1,(zb 48 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (R (zp true [31,59] [16] 1 0 (by decide)) u32 32) u96 96),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1005,(zp false [3,17,33] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨(R Z1939 u102 102),(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),(R Z1939 u102 102),(R Z1939 u102 102)⟩,(R (zl 54 0 [55,52,50,62,22] (by decide)) u63 63)⟩,⟨⟨Z328,(R (R (R (zp true [13,14,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z328,Z328⟩,⟨Z1154,(zp false [5,20,39] [] 0 0 (by decide)),Z1154,Z1154⟩,(R u109 bk107.1.2.1.1.2.1 109),(R (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R u26 Z478 26),(R (R (R (zp true [22,31,47] [] 0 0 (by decide)) u32 32) u87 87) u96 96),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1330 26),(zp false [9,17,57] [] 0 0 (by decide)),(R u26 Z1330 26),(R u26 Z1330 26)⟩,bk45.1.2.1.2.2.1,(zb 25 1 (by decide))⟩,⟨⟨(R Z749 u16 16),(zp false [5,24] [40] 1 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u127 Z1611 127),(zp false [17,18,23] [] 0 0 (by decide)),(R u127 Z1611 127),(R u127 Z1611 127)⟩,bk113.1.2.2.2.2.2,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨Z178,(zp true [7,14,19] [] 0 0 (by decide)),Z178,Z178⟩,⟨(R Z1037 u92 92),(zp false [3,24,39] [] 0 0 (by decide)),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2026,(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),Z2026,Z2026⟩,(R u64 (zu 55 0 [63,39,23] (by decide)) 64)⟩,⟨⟨Z359,(R (R (zp true [14,19,31] [] 0 0 (by decide)) u32 32) u96 96),Z359,Z359⟩,⟨Z1205,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),Z1205,Z1205⟩,bk43.1.2.2.2.2.2,(m.conC 0 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (R (zp true [28,31,37] [] 0 0 (by decide)) u32 32) u96 96) u102 102),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u26 Z1416 26),(zp false [9,24,39] [] 0 0 (by decide)),(R u26 Z1416 26),(R u26 Z1416 26)⟩,bk45.2.1.2.1.2.2,(zb 35 1 (by decide))⟩,⟨⟨Z812,(zp false [9,33] [40] 1 0 (by decide)),Z812,Z812⟩,⟨Z1772,(zp false [17,23,39] [] 0 0 (by decide)),Z1772,Z1772⟩,(m.sepC 51 (by decide)),(R (R (R (zp true [13,31] [16] 1 0 (by decide)) u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(R (R (zp true [21,31] [32] 0 0 (by decide)) u32 32) u96 96),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z932,(zp false [24,57] [40] 1 0 (by decide)),Z932,Z932⟩,⟨Z1850,(zp false [18,20,23] [] 0 0 (by decide)),Z1850,Z1850⟩,(zu 51 1 [55,59,19] (by decide))⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u32 32) u96 96),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1098,(zp false [5,9,24] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z2059,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),Z2059,Z2059⟩,(R u126 (zu 57 1 [56,59,61] (by decide)) 126)⟩,⟨⟨Z389,(R (R (zp true [19,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z389,Z389⟩,⟨(R u26 Z1255 26),(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),(R u26 Z1255 26),(R u26 Z1255 26)⟩,(m.sepC 43 (by decide)),(zb 11 5 (by decide))⟩,⟨⟨(R Z614 u92 92),(R (R (zp true [31,38,59] [] 0 0 (by decide)) u32 32) u96 96),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1493,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z1493,Z1493⟩,bk113.1.1.1.2.1,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (R (R (zp true [31,37] [16] 1 0 (by decide)) u32 32) u96 96) u102 102),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z993,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z993,Z993⟩,⟨Z1883,(zp false [20,23,24] [] 0 0 (by decide)),Z1883,Z1883⟩,bk113.2.1.2.2.2.1⟩,⟨⟨(R Z296 u102 102),(R (R (zp true [11,21,31] [] 0 0 (by decide)) u32 32) u96 96),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u118 Z1134 118),(zp false [5,17,29] [] 0 0 (by decide)),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2085,(zp false [29,51,57] [] 0 0 (by decide)),Z2085,Z2085⟩,(R u127 bk107.2.2.2.2.2.1 127)⟩,⟨⟨Z405,(R (R (R (zp true [21,31,37] [] 0 0 (by decide)) u32 32) u96 96) u102 102),Z405,Z405⟩,⟨(R u26 Z1316 26),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R u26 Z1316 26),(R u26 Z1316 26)⟩,bk107.2.1.2.2.2.2,(zb 18 0 (by decide))⟩,⟨⟨Z679,(R (zp true [37,47,55] [] 0 0 (by decide)) u102 102),Z679,Z679⟩,⟨(R u26 Z1525 26),(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),(R u26 Z1525 26),(R u26 Z1525 26)⟩,bk49.1.2.2.1.1,(zb 51 4 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [35,41] [32] 0 1 (by decide)),Z141,Z141⟩,⟨Z1009,(zp false [3,18,29] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1965,(zp false [20,29,51] [] 0 0 (by decide)),Z1965,Z1965⟩,(R u127 (zu 54 1 [55,62,38] (by decide)) 127)⟩,⟨⟨Z335,(R (R (R (zp true [13,26,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z335,Z335⟩,⟨Z1159,(zp false [5,23,24] [] 0 0 (by decide)),Z1159,Z1159⟩,(m.sepC 41 (by decide)),(R u126 (R u118 (zu 61 1 [57,53,45] (by decide)) 118) 126)⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [22,37,55] [] 0 0 (by decide)) u87 87) u102 102),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1381,(zp false [9,18,29] [] 0 0 (by decide)),Z1381,Z1381⟩,bk109.1.2.2.2.2.1,(zb 26 1 (by decide))⟩,⟨⟨Z755,(zp false [5,33] [40] 1 0 (by decide)),Z755,Z755⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [17,20,23] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,bk49.2.1.1.2.2.2,(m.conC 7 (by decide))⟩⟩,⟨⟨⟨Z185,(zp true [7,19,35] [] 0 0 (by decide)),Z185,Z185⟩,⟨(R Z1041 u92 92),(zp false [3,29,30] [] 0 0 (by decide)),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2041,(zp false [23,29,54] [] 0 0 (by decide)),Z2041,Z2041⟩,(R u118 (zu 55 1 [54,53,23] (by decide)) 118)⟩,⟨⟨Z366,(R (R (zp true [14,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z366,Z366⟩,⟨Z1217,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),Z1217,Z1217⟩,bk43.1.2.2.1.2.2,(m.conC 11 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [28,31,55] [] 0 0 (by decide)) u32 32) u96 96),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1423,(R (zp false [9,27,33] [] 0 0 (by decide)) u92 92),Z1423,Z1423⟩,(R u126 bk109.2.1.2.2.2.1 126),(zb 37 1 (by decide))⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R Z1780 u102 102),(zp false [17,24,29] [] 0 0 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,(zu 51 0 [55,35,19] (by decide)),(R (zp true [13,41] [32] 0 1 (by decide)) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(R (R (zp true [14,31] [32] 0 1 (by decide)) u32 32) u96 96),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨bk43.1.1.2.2.1.2,(R (zp false [17,27,33] [] 0 0 (by decide)) u92 92),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,(zl 51 0 [49,55,59,35,19] (by decide))⟩,⟨⟨Z191,(R (R (zp true [7,21,31] [] 0 0 (by decide)) u32 32) u96 96),Z191,Z191⟩,⟨Z1065,(zp false [3,30,39] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨(R Z2048 u111 111),(zp false [23,51,54] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u118 (zu 55 1 [53,39,23] (by decide)) 118)⟩,⟨⟨(R Z378 u16 16),(R (R (zp true [14,31,41] [] 0 0 (by decide)) u32 32) u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1226 u32 32),(zp false [5,29,54] [] 0 0 (by decide)),(R Z1226 u32 32),(R Z1226 u32 32)⟩,bk107.1.2.2.2.2.1,(zb 6 4 (by decide))⟩,⟨⟨(R Z586 u16 16),(R (R (zp true [31,35,47] [] 0 0 (by decide)) u32 32) u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1438 u32 32),(zp false [9,29,39] [] 0 0 (by decide)),(R Z1438 u32 32),(R Z1438 u32 32)⟩,(R u64 (zu 47 0 [43,39,63] (by decide)) 64),(zb 38 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z971,(zp false [29,57] [40] 1 0 (by decide)),Z971,Z971⟩,⟨Z1862,(zp false [18,23,51] [] 0 0 (by decide)),Z1862,Z1862⟩,(zl 51 1 [50,49,55,35,19] (by decide))⟩,⟨⟨Z256,(zp true [7,35,47] [] 0 0 (by decide)),Z256,Z256⟩,⟨Z1107,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z1107,Z1107⟩,⟨Z2064,(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),Z2064,Z2064⟩,(R (zl 57 1 [56,59,49,41,25] (by decide)) u90 90)⟩,⟨⟨Z394,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z394,Z394⟩,⟨(R Z1304 u90 90),(zp false [6,20,23] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,bk43.2.1.2.2.2.1,(zb 13 5 (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [31,47,59] [] 0 0 (by decide)) u32 32) u96 96),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1500,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z1500,Z1500⟩,bk113.1.1.2.1.2.2,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (R (zp true [31,41] [32] 0 1 (by decide)) u32 32) u96 96),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z998,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z998,Z998⟩,⟨Z1888,(zp false [20,23,51] [] 0 0 (by decide)),Z1888,Z1888⟩,(R u126 (R u118 (zu 53 1 [55,61,21] (by decide)) 118) 126)⟩,⟨⟨Z304,(R (R (R (zp true [11,31,37] [] 0 0 (by decide)) u32 32) u96 96) u102 102),Z304,Z304⟩,⟨(R u118 Z1141 118),(zp false [5,17,57] [] 0 0 (by decide)),(R u118 Z1141 118),(R u118 Z1141 118)⟩,(R (zl 39 1 [38,37,35,47,55] (by decide)) u102 102),(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [21,31,59] [] 0 0 (by decide)) u32 32) u96 96),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u26 Z1321 26),(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),(R u26 Z1321 26),(R u26 Z1321 26)⟩,(zl 43 1 [41,47,35,59,11] (by decide)),(zb 20 1 (by decide))⟩,⟨⟨(R Z695 u16 16),(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u96 96),(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96)⟩,bk113.1.2.2.1.2.1,(zb 55 3 (by decide))⟩⟩,⟨⟨⟨Z160,(R (zp true [37,55] [32] 0 1 (by decide)) u102 102),Z160,Z160⟩,⟨Z1022,(zp false [3,20,33] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨Z2006,(zp false [20,39,51] [] 0 0 (by decide)),Z2006,Z2006⟩,(R u64 (zu 55 0 [54,51,63] (by decide)) 64)⟩,⟨⟨(R Z350 u87 87),(R (R (R (zp true [13,31,41] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1164,(zp false [5,23,54] [] 0 0 (by decide)),Z1164,Z1164⟩,(zl 41 0 [40,43,33,57,9] (by decide)),(R u127 (zu 62 1 [58,54,30] (by decide)) 127)⟩,⟨⟨Z512,(R (R (R (zp true [26,31,37] [] 0 0 (by decide)) u32 32) u96 96) u102 102),Z512,Z512⟩,⟨Z1397,(zp false [9,20,57] [] 0 0 (by decide)),Z1397,Z1397⟩,bk109.1.2.1.1.2,(zb 28 1 (by decide))⟩,⟨⟨(R Z772 u111 111),(zp false [6,51] [40] 1 0 (by decide)),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1742,(zp false [17,20,51] [] 0 0 (by decide)),Z1742,Z1742⟩,bk113.2.1.2.1.1,(zp true [7,35] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zp true [14,55] [32] 0 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp false [18,29] [40] 1 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨bk107.1.1.2.2.1.1,(zp false [17,29,33] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,(zu 51 1 [50,59,19] (by decide))⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R Z1090 u87 87),(zp false [3,39,57] [] 0 0 (by decide)),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2052,(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),Z2052,Z2052⟩,bk49.2.2.2.2.2.1⟩,⟨⟨Z382,(R (R (zp true [19,21,31] [] 0 0 (by decide)) u32 32) u96 96),Z382,Z382⟩,⟨Z1246,(zp false [5,39,51] [] 0 0 (by decide)),Z1246,Z1246⟩,bk107.1.2.2.1.2.1,(zb 7 5 (by decide))⟩,⟨⟨(R Z590 u16 16),(R (R (R (zp true [31,37,41] [] 0 0 (by decide)) u32 32) u96 96) u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1474,(zp false [9,39,57] [] 0 0 (by decide)),Z1474,Z1474⟩,(R (R (zl 47 1 [46,45,43,39,63] (by decide)) u111 111) u128 128),(zb 41 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (R (zp true [28,31] [16] 1 0 (by decide)) u32 32) u96 96),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R Z985 u87 87),(zp false [3,5,20] [] 0 0 (by decide)),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1869,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z1869,Z1869⟩,(m.sepC 52 (by decide))⟩,⟨⟨Z263,(R (zp true [7,37,55] [] 0 0 (by decide)) u102 102),Z263,Z263⟩,⟨(R u118 Z1125 118),(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z2068,(zp false [29,30,54] [] 0 0 (by decide)),Z2068,Z2068⟩,bk107.2.2.2.2.1.1⟩,⟨⟨Z398,(R (zp true [19,37,55] [] 0 0 (by decide)) u102 102),Z398,Z398⟩,⟨(R u26 Z1309 26),(R (zp false [6,27,51] [] 0 0 (by decide)) u92 92),(R u26 Z1309 26),(R u26 Z1309 26)⟩,bk43.2.1.1.2.2.1,(zb 14 3 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [35,37,55] [] 0 0 (by decide)) u102 102),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R Z1514 u125 125),(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),(R Z1514 u125 125),(R Z1514 u125 125)⟩,bk113.1.1.2.2.2.2,(zb 47 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (R (zp true [31,47] [32] 0 1 (by decide)) u32 32) u96 96),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1002,(zp false [3,17,23] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨bk45.1.1.2.2.2.2,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,(zu 54 0 [55,52,38] (by decide))⟩,⟨⟨Z310,(R (R (zp true [11,31,55] [] 0 0 (by decide)) u32 32) u96 96),Z310,Z310⟩,⟨Z1151,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),Z1151,Z1151⟩,(R (zl 39 1 [37,35,47,55,7] (by decide)) u102 102),(zl 59 0 [58,57,51,43,27] (by decide))⟩,⟨⟨(R u26 Z471 26),(R (R (R (R (zp true [22,31,37] [] 0 0 (by decide)) u32 32) u87 87) u96 96) u102 102),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1325 26),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),(R u26 Z1325 26),(R u26 Z1325 26)⟩,bk45.1.2.2.1.2.2,(zb 23 1 (by decide))⟩,⟨⟨(R Z746 u16 16),(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1586,(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),Z1586,Z1586⟩,(R u118 bk113.1.2.2.2.1 118),(zb 59 0 (by decide))⟩⟩,⟨⟨⟨Z173,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u32 32) u96 96),Z173,Z173⟩,⟨Z1031,(zp false [3,23,33] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z2021,(zp false [23,24,57] [] 0 0 (by decide)),Z2021,Z2021⟩,(zu 55 0 [54,39,23] (by decide))⟩,⟨⟨Z354,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z354,Z354⟩,⟨Z1172,(zp false [5,24,51] [] 0 0 (by decide)),Z1172,Z1172⟩,(zl 41 1 [40,43,45,33,9] (by decide)),(R (R u127 (R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111) 127) u128 128)⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [26,31,55] [] 0 0 (by decide)) u32 32) u96 96),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R Z1410 u92 92),(zp false [9,23,57] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,bk45.2.2.1.1.1,(zb 33 0 (by decide))⟩,⟨⟨(R Z776 u111 111),(zp false [9,24] [40] 1 0 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1753,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),Z1753,Z1753⟩,bk113.2.1.1.2.2.2,(R (R (zp true [11,31] [32] 0 1 (by decide)) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zp true [19,55] [32] 0 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z922,(zp false [20,57] [40] 1 0 (by decide)),Z922,Z922⟩,⟨Z1841,(zp false [17,29,57] [] 0 0 (by decide)),Z1841,Z1841⟩,(zu 51 1 [49,59,19] (by decide))⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (R (zp true [7,31,37] [] 0 0 (by decide)) u32 32) u96 96) u102 102),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1095,(zp false [5,6,23] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z2056,(zp false [24,39,51] [] 0 0 (by decide)),Z2056,Z2056⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z386,(R (zp true [19,22,41] [] 0 0 (by decide)) u87 87),Z386,Z386⟩,⟨(R (R Z1252 u87 87) u96 96),(R (zp false [6,9,27] [] 0 0 (by decide)) u92 92),(R (R Z1252 u87 87) u96 96),(R (R Z1252 u87 87) u96 96)⟩,bk107.1.2.1.2.2.1,(zb 11 2 (by decide))⟩,⟨⟨Z602,(R (R (zp true [31,38,41] [] 0 0 (by decide)) u32 32) u96 96),Z602,Z602⟩,⟨Z1487,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),Z1487,Z1487⟩,(R (R (zl 47 1 [46,43,39,63,15] (by decide)) u111 111) u128 128),(zb 41 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zp true [28,55] [32] 0 1 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z990,(zp false [3,5,33] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1877,(zp false [18,29,51] [] 0 0 (by decide)),Z1877,Z1877⟩,(R u118 bk113.2.2.1.1.1 118)⟩,⟨⟨Z285,(R (R (R (zp true [11,13,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z285,Z285⟩,⟨(R u118 Z1131 118),(zp false [5,17,23] [] 0 0 (by decide)),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2082,(zp false [29,39,51] [] 0 0 (by decide)),Z2082,Z2082⟩,(R u127 bk107.2.2.2.1.1 127)⟩,⟨⟨Z402,(R (R (zp true [21,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z402,Z402⟩,⟨(R u26 Z1313 26),(zp false [6,29,51] [] 0 0 (by decide)),(R u26 Z1313 26),(R u26 Z1313 26)⟩,bk107.2.1.2.2.1.1,(zb 17 2 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [35,47,55] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R Z1518 u125 125),(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),(R Z1518 u125 125),(R Z1518 u125 125)⟩,bk113.1.1.1.1.1,(zb 48 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (R (zp true [31,59] [32] 0 1 (by decide)) u32 32) u96 96),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1006,(zp false [3,17,39] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1950,(zp false [20,29,30] [] 0 0 (by decide)),Z1950,Z1950⟩,(R (zl 54 0 [52,50,62,38,22] (by decide)) u63 63)⟩,⟨⟨Z330,(R (R (R (zp true [13,19,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z330,Z330⟩,⟨Z1155,(zp false [5,20,51] [] 0 0 (by decide)),Z1155,Z1155⟩,(R u109 bk107.1.2.1.1.2.2 109),(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩,⟨⟨Z489,(R (R (R (zp true [22,31,55] [] 0 0 (by decide)) u32 32) u87 87) u96 96),Z489,Z489⟩,⟨(R u26 Z1333 26),(zp false [9,18,23] [] 0 0 (by decide)),(R u26 Z1333 26),(R u26 Z1333 26)⟩,bk45.1.2.1.2.1,(zb 25 4 (by decide))⟩,⟨⟨Z750,(R (zp false [5,27] [40] 0 0 (by decide)) u92 92),Z750,Z750⟩,⟨(R u127 Z1614 127),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),(R u127 Z1614 127),(R u127 Z1614 127)⟩,bk113.1.2.1.2.1,(zb 59 5 (by decide))⟩⟩,⟨⟨⟨Z179,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u32 32) u96 96),Z179,Z179⟩,⟨Z1038,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),Z1038,Z1038⟩,⟨Z2028,(zp false [23,29,33] [] 0 0 (by decide)),Z2028,Z2028⟩,(R (zl 55 0 [54,53,51,39,23] (by decide)) u54 54)⟩,⟨⟨Z360,(R (R (zp true [14,21,31] [] 0 0 (by decide)) u32 32) u96 96),Z360,Z360⟩,⟨Z1207,(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),Z1207,Z1207⟩,bk43.1.2.2.2.1.2,(m.conC 2 (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [28,31,38] [] 0 0 (by decide)) u32 32) u96 96),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u26 Z1417 26),(zp false [9,24,57] [] 0 0 (by decide)),(R u26 Z1417 26),(R u26 Z1417 26)⟩,bk45.2.1.2.1.1,(zb 35 2 (by decide))⟩,⟨⟨Z821,(zp false [9,57] [40] 1 0 (by decide)),Z821,Z821⟩,⟨Z1773,(zp false [17,23,51] [] 0 0 (by decide)),Z1773,Z1773⟩,(zu 51 0 [49,55,35] (by decide)),(R (R (R (zp true [13,31] [32] 0 1 (by decide)) u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(R (R (zp true [21,31] [32] 0 1 (by decide)) u32 32) u96 96),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z933 u90 90),(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1853,(zp false [18,20,29] [] 0 0 (by decide)),Z1853,Z1853⟩,(zu 51 1 [55,35,19] (by decide))⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u32 32) u96 96),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1100,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),Z1100,Z1100⟩,⟨Z2060,(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),Z2060,Z2060⟩,(R u126 (zu 57 1 [56,61,41] (by decide)) 126)⟩,⟨⟨Z390,(R (R (zp true [19,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z390,Z390⟩,⟨Z1296,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),Z1296,Z1296⟩,bk43.2.1.2.1.2.2,(zb 13 0 (by decide))⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [31,41,47] [] 0 0 (by decide)) u32 32) u96 96),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1494,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),Z1494,Z1494⟩,bk113.1.1.1.2.2.1,(zb 42 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (R (R (zp true [31,37] [32] 0 1 (by decide)) u32 32) u96 96) u102 102),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z994,(zp false [3,6,29] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1884,(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),Z1884,Z1884⟩,(R u126 (R u118 (zu 53 1 [52,55,61] (by decide)) 118) 126)⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R (R (zp true [11,22,31] [] 0 0 (by decide)) u32 32) u87 87) u96 96),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u118 Z1136 118),(zp false [5,17,33] [] 0 0 (by decide)),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z2092,(zp false [33,39,51] [] 0 0 (by decide)),Z2092,Z2092⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z429,(R (R (zp true [21,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z429,Z429⟩,⟨(R u26 Z1317 26),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R u26 Z1317 26),(R u26 Z1317 26)⟩,bk107.2.1.2.2.1.2,(zb 18 2 (by decide))⟩,⟨⟨Z688,(R (zp true [37,55,59] [] 0 0 (by decide)) u102 102),Z688,Z688⟩,⟨Z1527,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),Z1527,Z1527⟩,bk49.1.2.1.2.2.1,(zb 51 5 (by decide))⟩⟩,⟨⟨⟨Z150,(zp true [35,55] [32] 0 1 (by decide)),Z150,Z150⟩,⟨Z1016,(zp false [3,18,39] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨(R Z1966 u54 54),(zp false [20,29,54] [] 0 0 (by decide)),(R Z1966 u54 54),(R Z1966 u54 54)⟩,(R u127 (zu 54 1 [52,62,38] (by decide)) 127)⟩,⟨⟨Z344,(R (R (R (zp true [13,28,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z344,Z344⟩,⟨Z1160,(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),Z1160,Z1160⟩,(zu 41 0 [33,57,9] (by decide)),(R u126 (R u118 (zu 61 1 [57,53,29] (by decide)) 118) 126)⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (zp true [22,38,55] [] 0 0 (by decide)) u87 87),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1382,(zp false [9,20,23] [] 0 0 (by decide)),Z1382,Z1382⟩,bk109.1.2.2.2.1,(zb 26 2 (by decide))⟩,⟨⟨Z756,(zp false [5,39] [40] 1 0 (by decide)),Z756,Z756⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [17,20,24] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,bk49.2.1.1.1.2.1,(m.conC 6 (by decide))⟩⟩,⟨⟨⟨Z186,(R (zp true [7,19,37] [] 0 0 (by decide)) u102 102),Z186,Z186⟩,⟨Z1044,(zp false [3,29,33] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨(R Z2043 u111 111),(zp false [23,29,57] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(zu 55 1 [54,51,39] (by decide))⟩,⟨⟨Z369,(zp true [14,28,59] [] 0 0 (by decide)),Z369,Z369⟩,⟨Z1220,(zp false [5,29,30] [] 0 0 (by decide)),Z1220,Z1220⟩,bk43.1.2.1.2.2.2,(zb 3 0 (by decide))⟩,⟨⟨Z559,(R (R (zp true [28,31,59] [] 0 0 (by decide)) u32 32) u96 96),Z559,Z559⟩,⟨(R u26 Z1427 26),(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),(R u26 Z1427 26),(R u26 Z1427 26)⟩,(R u45 bk43.2.2.1.2.1.2 45),(zb 37 3 (by decide))⟩,⟨⟨(R (R Z829 u78 78) u96 96),(R (zp false [15,30] [40] 1 0 (by decide)) u16 16),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1781,(zp false [17,24,33] [] 0 0 (by decide)),Z1781,Z1781⟩,(zu 51 0 [59,35,19] (by decide)),(R (zp true [13,47] [32] 0 1 (by decide)) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
