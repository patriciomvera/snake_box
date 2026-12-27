import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s35082 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 12617826342) (lf 57349)) (node (lf 88859811120682653817520134) (lf 954849988058529820) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928820162629) (lf 7822320306140008218676) (lf 59928820162629) (lf 59928820162629)) (node (lf 1117024664621449416) (lf 846766899026231304) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 110510650499205) (lf 3342709) (lf 104466221760574) (lf 110510650499205)) (node (lf 7449485355) (lf 1117002666804314140) (lf 7449485355) (lf 7449485355)) (node (lf 102762974726248130400632900) (lf 123159127523406) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946225) (lf 846770197829599244) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 44533509398543) (lf 1008900885470511148) (lf 44533509398543) (lf 44533509398543)) (node (lf 12148170917) (lf 900806791725056030) (lf 12148170917) (lf 12148170917)) (node (lf 1810635) (lf 9298167931624653324364) (lf 1810635) (lf 1810635)) (node (lf 16712130803) (lf 91269397528596) (lf 16712130803) (lf 16712130803))) (node (node (lf 1319063) (lf 86871082516496) (lf 1319063) (lf 1319063)) (node (lf 1663171) (lf 139646432968744) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 1098994318561935396) (lf 1990887) (lf 1990887)) (node (lf 1148553160883421374) (lf 13154648132) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1335443) (lf 3457357) (lf 96768432144426) (lf 1335443)) (node (lf 57727649128457) (lf 139646432772124) (lf 57727649128457) (lf 57727649128457)) (node (lf 990904631520952460) (lf 116560447045686) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129722466349) (lf 96766150443016) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1155085) (lf 3506557) (lf 882809985938522174) (lf 1155085)) (node (lf 7449600015) (lf 1080980466318344220) (lf 7449600015) (lf 7449600015)) (node (lf 778311) (lf 138555109113976) (lf 778311) (lf 778311)) (node (lf 132507192074417) (lf 9002866868873060663308) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88520417976457) (lf 1144014371850010678) (lf 88520417976457) (lf 88520417976457)) (node (lf 12819292339) (lf 9371864810638310735902) (lf 12819292339) (lf 12819292339)) (node (lf 8389402717) (lf 950363984107126792) (lf 8389402717) (lf 8389402717)) (node (lf 1693419988130267224) (lf 9932767252) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1279038238836817932) (lf 8264952072126085890064) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7822338331541218279556) (lf 100067101294636) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 116011094655026) (lf 7315693605) (lf 7315693605)) (node (lf 3293453) (lf 91270471270436) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 8560090987698906873904) (lf 13221568645)) (node (lf 59926672416805) (lf 954862082686615580) (lf 59926672416805) (lf 59926672416805)) (node (lf 999912930287337614) (lf 9298059833138968330294) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104396091565) (lf 9127460872) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112709673787525) (lf 10939072540) (lf 15838576720) (lf 112709673787525)) (node (lf 62125695672337) (lf 1116979577059868702) (lf 62125695672337) (lf 62125695672337)) (node (lf 1630359) (lf 1135019264605519936) (lf 1630359) (lf 1630359)) (node (lf 68727597867093) (lf 93468018163726) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7748434236364146507923) (lf 109962102112320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139100905971885) (lf 9372062969021915398174) (lf 139100905971885) (lf 139100905971885)) (node (lf 778319) (lf 950350790370050062) (lf 778319) (lf 778319)) (node (lf 17114816747) (lf 103365234393126) (lf 17114816747) (lf 17114816747))) (node (node (lf 105014031999119) (lf 136349106503696) (lf 105014031999119) (lf 105014031999119)) (node (lf 44535120437257) (lf 7822338316140471222316) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 14161576004) (lf 7449944167) (lf 7449944167)) (node (lf 3440927) (lf 103365099520036) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3228009) (lf 107763951239216) (lf 13355835527)) (node (lf 103915728511117) (lf 16643981340) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388905489) (lf 15033172032) (lf 44535388905489) (lf 44535388905489)) (node (lf 8523735119) (lf 103364831576076) (lf 8523735119) (lf 8523735119))) (node (node (lf 87420906365063) (lf 89620801388574) (lf 87420906365063) (lf 87420906365063)) (node (lf 92487031301390908245950482) (lf 7527091324072197799966) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1843417) (lf 1144037459110920256) (lf 1843417) (lf 1843417)) (node (lf 136905641205973) (lf 738678309751390228) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 2080563219) (lf 1144052856904466556) (lf 2080563219) (lf 2080563219)) (node (lf 140200551833759) (lf 13422362664) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709958095008) (lf 116009483894820) (lf 123709958095008) (lf 123709958095008)) (node (lf 1139548161054572732) (lf 11812470832) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1368227) (lf 8855355968876922372112) (lf 1368227) (lf 1368227)) (node (lf 1044953874296258756) (lf 116560312827956) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129453998121) (lf 720654014831771656) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506479) (lf 127554355527716) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 107763280150566) (lf 1106053)) (node (lf 126455045701766) (lf 1134993975837704220) (lf 126455045701766) (lf 126455045701766)) (node (lf 100344827939109294114947140) (lf 8265069185507607035956) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 90169080578056) (lf 16040960235) (lf 16040960235))) (node (node (lf 1138699) (lf 3424633) (lf 13154877508) (lf 1138699)) (node (lf 4228259855) (lf 1008918473160097820) (lf 4228259855) (lf 4228259855)) (node (lf 134704738771141) (lf 139651802185806) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129722695761) (lf 792710505600253964) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44533509398537) (lf 900818892459933748) (lf 44533509398537) (lf 44533509398537)) (node (lf 12685058197) (lf 1008893184392560670) (lf 12685058197) (lf 12685058197)) (node (lf 2056415) (lf 9150593980134220103758) (lf 2056415) (lf 2056415)) (node (lf 17114783987) (lf 8560081965106489327636) (lf 17114783987) (lf 17114783987))) (node (node (lf 1220745) (lf 9297870661063897497616) (lf 1220745) (lf 1220745)) (node (lf 97926681115941660810297348) (lf 1117002666804314152) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 116009617457190) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 15570567272) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 3440975) (lf 1044938479052324906) (lf 872488965)) (node (lf 128654404575394) (lf 900814488306286620) (lf 128654404575394) (lf 128654404575394)) (node (lf 1062970472097415308) (lf 138550679928886) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 110016824868412175078228012) (lf 882808890184990728) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 42334217707533) (lf 3408255) (lf 1044939574134571070) (lf 42334217707533)) (node (lf 4362477613) (lf 1117015860944044060) (lf 4362477613) (lf 4362477613)) (node (lf 974871) (lf 927851479636181056) (lf 974871) (lf 974871)) (node (lf 1085498367919587504) (lf 9395896332) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 6493974569610265067656) (lf 13691805772) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12819292327) (lf 9371873817837565493278) (lf 12819292327) (lf 12819292327)) (node (lf 6241820701) (lf 1071972718918615048) (lf 6241820701) (lf 6241820701)) (node (lf 16712114393) (lf 134150351650836) (lf 16712114393) (lf 16712114393))) (node (node (lf 1279072873654419468) (lf 819734301314039824) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1630279) (lf 116559775957036) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 116011228954686) (lf 15906709733) (lf 15906709733)) (node (lf 3457297) (lf 93469494558756) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074183301) (lf 3391835) (lf 882808892869345328) (lf 11074183301)) (node (lf 103915728511147) (lf 1144013269854748700) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535523156041) (lf 8265096208204882935862) (lf 44535523156041) (lf 44535523156041)) (node (lf 130307497500845) (lf 134149546344456) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918813498284261508) (lf 10939269148) (lf 130857453863016) (lf 918813498284261508)) (node (lf 62126769446929) (lf 7822194193255813709854) (lf 62126769446929) (lf 62126769446929)) (node (lf 6510288981) (lf 1080977167783411776) (lf 6510288981) (lf 6510288981)) (node (lf 68727329169461) (lf 97866064740366) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801187861) (lf 123158389325888) (lf 46732801187861) (lf 46732801187861)) (node (lf 138551150149804) (lf 12080021544) (lf 138551150149804) (lf 138551150149804)) (node (lf 1827023) (lf 116009215361044) (lf 1827023) (lf 1827023)) (node (lf 1711436586065756252) (lf 11141382182) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 8191210140627843072142) (lf 918813493921579024) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135164195684672269221896) (lf 8855392013067104190508) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 1826896) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 1098981674178215972) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122313) (lf 3244397) (lf 129754184122416) (lf 1122313)) (node (lf 130304812884133) (lf 112155286831132) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192777) (lf 17046683712) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192058063) (lf 1044923083876270092) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 711647915559436422) (lf 1080971123556745246) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 819754100241744018) (lf 9297978755151535980574) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 761931) (lf 1144050653250650176) (lf 761931) (lf 761931)) (node (lf 139104664330421) (lf 855771900063236116) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1302679) (lf 819734300642738192) (lf 1302679) (lf 1302679)) (node (lf 17047216286) (lf 16107044904) (lf 17047216286) (lf 17047216286)) (node (lf 942181) (lf 122608298491966) (lf 942181) (lf 942181)) (node (lf 2089087) (lf 11946688562) (lf 2089087) (lf 2089087))) (node (node (lf 29140078370853) (lf 8855446040869469945872) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044953874296258696) (lf 138550545711156) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 108807751488355205487591464) (lf 6124985639985762959368) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3227955) (lf 846770199574429734) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 9003056034351061729318) (lf 1597573)) (node (lf 22542605918217) (lf 4295295004) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886871749) (lf 9150593965840568942644) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 7010510420318724866056) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403029131) (lf 3539321) (lf 1540176) (lf 10403029131)) (node (lf 2886000655) (lf 1144026463994478620) (lf 2886000655) (lf 2886000655)) (node (lf 9003002018649834406036) (lf 139652204838996) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312605488510992464) (lf 97865930522636) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10035389090457605750792) (lf 1008905279020490804) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16443154581) (lf 1144001175226941470) (lf 16443154581) (lf 16443154581)) (node (lf 1728667) (lf 9298239993616737894484) (lf 1728667) (lf 1728667)) (node (lf 16577781943) (lf 7010564470111323176980) (lf 16577781943) (lf 16577781943))) (node (node (lf 1777825) (lf 1008885487810969616) (lf 1777825) (lf 1777825)) (node (lf 112713432342661) (lf 1144027563506122792) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 14966636582) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3514795) (lf 6494001601647080685604) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 104465013653546) (lf 2483134469)) (node (lf 1417261) (lf 1008900880973791260) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465414) (lf 927841584031465526) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057873069) (lf 7231979435594699227144) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 81000834017446539126980612) (lf 3539327) (lf 127556100358206) (lf 81000834017446539126980612)) (node (lf 3288670225) (lf 1144046255204073500) (lf 3288670225) (lf 3288670225)) (node (lf 1777863) (lf 1117002666804314176) (lf 1777863) (lf 1777863)) (node (lf 7852679219) (lf 81373390077966) (lf 7852679219) (lf 7852679219))) (node (node (lf 792721505079378056) (lf 15033720928) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 105015642841255) (lf 9371900839435329765406) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305045) (lf 950340894631034892) (lf 15101305045) (lf 15101305045)) (node (lf 8523849851) (lf 103365100175396) (lf 8523849851) (lf 8523849851))) (node (node (lf 10551960982613777399830) (lf 9371765723749927010320) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13490512007) (lf 138550008840236) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 127557510332520) (lf 16443613413) (lf 16443613413)) (node (lf 3375389) (lf 8560081973902582349860) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3440993) (lf 1071960077219250224) (lf 1105927)) (node (lf 95119232770189) (lf 1144014369366392860) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412361) (lf 9298167919530025418806) (lf 53331750412361) (lf 53331750412361)) (node (lf 8855504637150434525356) (lf 78074720927756) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 918828891648401540) (lf 116561319460892) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16107577516) (lf 810734798640676894) (lf 16107577516) (lf 16107577516)) (node (lf 8120967257) (lf 1008922871206674496) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028083) (lf 855761999895183374) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14295408787) (lf 1008922871206674467) (lf 14295408787) (lf 14295408787)) (node (lf 69823350956087) (lf 1008905279020367912) (lf 69823350956087) (lf 69823350956087)) (node (lf 12986944728738600517712) (lf 116011094409236) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139105067245805) (lf 882798996190953514) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 123705863954577) (lf 1116971880478670864) (lf 123705863954577) (lf 123705863954577)) (node (lf 99135754527527676485861384) (lf 819754092523339828) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911047) (lf 15839518828) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 8560145024297365651492) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79791760605864921497911300) (lf 3375473) (lf 12617924658) (lf 79791760605864921497911300)) (node (lf 8707709976289488486564) (lf 131948912050204) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553901283135817486237712) (lf 138551887888456) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1144046262788374758) (lf 6493992581253686394892) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 927828394321764486) (lf 1597480) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1089971177395601554) (lf 112160789856286) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1007699) (lf 8855355999663247949896) (lf 1007699) (lf 1007699)) (node (lf 9298276040563618382004) (lf 6493992585651732906004) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12282159251) (lf 918813493921284112) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028272) (lf 109955995140136) (lf 175926223028272) (lf 175926223028272)) (node (lf 942147) (lf 950357388916310052) (lf 942147) (lf 942147)) (node (lf 14093884494345342271550) (lf 127555966599272) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 125906229502117) (lf 86864103194652) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893214411) (lf 927840484519837748) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803301) (lf 765699906710355976) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522869) (lf 7010555472807673069606) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597575) (lf 3424585) (lf 134151559610406) (lf 1597575)) (node (lf 57727112241161) (lf 116553870016540) (lf 57727112241161) (lf 57727112241161)) (node (lf 121509793800333) (lf 12214337590) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224444023324234301610) (lf 846770197561163784) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624270987) (lf 3391869) (lf 1071986466303623276) (lf 13624270987)) (node (lf 7449436175) (lf 1117005965339246620) (lf 7449436175) (lf 7449436175)) (node (lf 974937) (lf 139653010145376) (lf 974937) (lf 974937)) (node (lf 13577312605488242360368) (lf 1062952875548573708) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 97316511015053) (lf 100066497396790) (lf 97316511015053) (lf 97316511015053)) (node (lf 1499191) (lf 9371846796239801221150) (lf 1499191) (lf 1499191)) (node (lf 9224371956932425629850) (lf 950337595827666952) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1693419988264583272) (lf 12617678868) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 2080612379) (lf 9150359758868735950864) (lf 2080612379) (lf 2080612379)) (node (lf 125908377247941) (lf 1144037459110920232) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258181) (lf 950367285326413872) (lf 7047258181) (lf 7047258181)) (node (lf 3326217) (lf 747687703466000420) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630814725) (lf 3424597) (lf 129753781469226) (lf 4630814725)) (node (lf 24741897609229) (lf 12080021532) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644899552838074382) (lf 1116992771199598646) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091621) (lf 104462731952136) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 95117487743115) (lf 819744752043212816) (lf 13153992772) (lf 95117487743115)) (node (lf 7583703057) (lf 900806791724859422) (lf 7583703057) (lf 7583703057)) (node (lf 2023635) (lf 954875276826345536) (lf 2023635) (lf 2023635)) (node (lf 16846315699) (lf 90169483231246) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 16644595832) (lf 10403094675) (lf 10403094675)) (node (lf 16711606453) (lf 9150666011339979096094) (lf 16711606453) (lf 16711606453)) (node (lf 16980353237) (lf 1098994316951322636) (lf 16980353237) (lf 16980353237)) (node (lf 17114833147) (lf 1098968479770247204) (lf 17114833147) (lf 17114833147))) (node (node (lf 105014166282395) (lf 113259361976336) (lf 105014166282395) (lf 105014166282395)) (node (lf 8486430125394151096454) (lf 8265042159511796252716) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547813) (lf 1728700) (lf 16443547813) (lf 16443547813)) (node (lf 3490077) (lf 846774597486788644) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597689991) (lf 3539297) (lf 8707718983484380266544) (lf 9597689991)) (node (lf 130303739125901) (lf 13825064988) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412305) (lf 13422362688) (lf 53331750412305) (lf 53331750412305)) (node (lf 1957999) (lf 738678309214519308) (lf 1957999) (lf 1957999))) (node (node (lf 5301739535) (lf 136350381572124) (lf 5301739535) (lf 5301739535)) (node (lf 131953275011216) (lf 9371756724247253647390) (lf 131953275011216) (lf 131953275011216)) (node (lf 16711885013) (lf 1144030862041055296) (lf 16711885013) (lf 16711885013)) (node (lf 134706483601589) (lf 1071934784022380558) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14295670933) (lf 1135030259721961507) (lf 14295670933) (lf 14295670933)) (node (lf 4228309023) (lf 954863182198259752) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457315920) (lf 1071972719723921428) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 139104664527037) (lf 103365905481776) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 319523) (lf 8265042144118633463824) (lf 319523) (lf 319523)) (node (lf 128107668906181) (lf 9297978767246163886132) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 16376389748) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244331) (lf 1044925280483409956) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9731907719) (lf 3506545) (lf 127555295051826) (lf 9731907719)) (node (lf 8707709976289488437388) (lf 918844280247222300) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1990867) (lf 136353133035596) (lf 1990867) (lf 1990867)) (node (lf 1144045712696983758) (lf 90169349013516) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 26939175854093) (lf 123156241842216) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987412501) (lf 131951999451166) (lf 64324987412501) (lf 64324987412501)) (node (lf 1007643) (lf 9298276015816687157320) (lf 1007643) (lf 1007643)) (node (lf 2023543) (lf 90169885884436) (lf 2023543) (lf 2023543))) (node (node (lf 10805764245) (lf 1116971880478375952) (lf 10805764245) (lf 10805764245)) (node (lf 21475369008) (lf 123151745286184) (lf 21475369008) (lf 21475369008)) (node (lf 1990885) (lf 116009483239460) (lf 1990885) (lf 1990885)) (node (lf 140204310388927) (lf 104464342712382) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1026919682161262724) (lf 86865713807388) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13893197963) (lf 1116991671687970868) (lf 13893197963) (lf 13893197963)) (node (lf 1117024664621465828) (lf 1044923083607834632) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3350935) (lf 8560090982201348735014) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3506497) (lf 8560145025396877279270) (lf 90117)) (node (lf 127005875298439) (lf 1008893184392282140) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535388872717) (lf 8855337974269622157364) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 7010501413119470108680) (lf 1925227) (lf 1925227))) (node (node (lf 13490004101) (lf 3252619) (lf 1062953978281427006) (lf 13490004101)) (node (lf 4228259879) (lf 1135017065582231580) (lf 4228259879) (lf 4228259879)) (node (lf 102762089264516544363790356) (lf 131955220676686) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913489) (lf 8707628891700623392780) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 26939175837705) (lf 1008913530458210348) (lf 26939175837705) (lf 26939175837705)) (node (lf 16443154611) (lf 918821190502973470) (lf 16443154611) (lf 16443154611)) (node (lf 2056413) (lf 9371954907919625748556) (lf 2056413) (lf 2056413)) (node (lf 17114800375) (lf 93468420816916) (lf 17114800375) (lf 17114800375))) (node (node (lf 1237129) (lf 711647910256951312) (lf 1237129) (lf 1237129)) (node (lf 1613893) (lf 918844280247222312) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 14161313828) (lf 1892547) (lf 1892547)) (node (lf 9408965512754617893054) (lf 127554087092304) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597587) (lf 3490125) (lf 97867943788586) (lf 1597587)) (node (lf 1400875) (lf 810742494416699420) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 123157516910646) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68726792233005) (lf 7010564463514253410312) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42333143932939) (lf 3539325) (lf 8560172060188781084734) (lf 42333143932939)) (node (lf 11142328850567661961230) (lf 1117009263874179100) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 778263) (lf 139654620758136) (lf 778263) (lf 778263)) (node (lf 132507057856689) (lf 104463000387596) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 97316510998665) (lf 1335360) (lf 97316510998665) (lf 97316510998665)) (node (lf 12282388647) (lf 7822347315643144585246) (lf 12282388647) (lf 12282388647)) (node (lf 6510321693) (lf 950367282642059272) (lf 6510321693) (lf 6510321693)) (node (lf 16712130805) (lf 127553281785876) (lf 16712130805) (lf 16712130805))) (node (node (lf 10478164980977407000588) (lf 9150395787665754980368) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412634141899923931268) (lf 11543248940) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 1044951123972915250) (lf 7852564549) (lf 7852564549)) (node (lf 3326221) (lf 6494019616045590200356) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000375941) (lf 3424599) (lf 9002812845468741419056) (lf 10000375941)) (node (lf 59926672416781) (lf 1008905279020367900) (lf 59926672416781) (lf 59926672416781)) (node (lf 1071978770998050958) (lf 9298077847537477845046) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 132507057627309) (lf 8781695088973470040072) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112711552868493) (lf 98966985670684) (lf 15972810832) (lf 112711552868493)) (node (lf 35737416572945) (lf 1134993975837786142) (lf 35737416572945) (lf 35737416572945)) (node (lf 2023575) (lf 1144026463994478656) (lf 2023575) (lf 2023575)) (node (lf 68727597867061) (lf 846773496498749454) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1220629) (lf 112161125400640) (lf 1220629) (lf 1220629)) (node (lf 12685050028) (lf 9372080983420424912926) (lf 12685050028) (lf 12685050028)) (node (lf 1040479) (lf 116011094360078) (lf 1040479) (lf 1040479)) (node (lf 2072701) (lf 855775199403425830) (lf 2072701) (lf 2072701))) (node (node (lf 8191075032088930599054) (lf 138548129792016) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729259970569) (lf 8265060173910305767468) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 14966882372) (lf 7047274535) (lf 7047274535)) (node (lf 3473695) (lf 1044938478649671716) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208417415) (lf 3309929) (lf 1071953475720052784) (lf 11208417415)) (node (lf 130304812916909) (lf 16912449564) (lf 130304812916909) (lf 130304812916909)) (node (lf 62128917192781) (lf 16107044928) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735787) (lf 855771899526365196) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 113809185431687) (lf 954852741804097566) (lf 113809185431687) (lf 113809185431687)) (node (lf 11289920812058490978322) (lf 7822239229252087496734) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 16711885001) (lf 1117024657037197376) (lf 16711885001) (lf 16711885001)) (node (lf 136905641074869) (lf 765699907515662356) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 2080563207) (lf 711647907975233552) (lf 2080563207) (lf 2080563207)) (node (lf 12819284126) (lf 13825065000) (lf 12819284126) (lf 12819284126)) (node (lf 123709958062240) (lf 116010289201200) (lf 123709958062240) (lf 123709958062240)) (node (lf 1139548160517701820) (lf 103366039699506) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1400995) (lf 8265069165716397735952) (lf 1400995) (lf 1400995)) (node (lf 972888033719779464) (lf 123157382692916) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 66527500509225) (lf 846754804398145544) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211569) (lf 129753378816036) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 1044926379995037734) (lf 1138821)) (node (lf 1035927981061849222) (lf 1144001175226662940) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344237589254090412032012) (lf 8855364995867386429492) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846266603) (lf 6494001586253917896712) (lf 16846266603) (lf 16846266603))) (node (node (lf 1006739467) (lf 3449251) (lf 127555966140496) (lf 1006739467)) (node (lf 7449600049) (lf 1080976068271767580) (lf 7449600049) (lf 7449600049)) (node (lf 134704470204565) (lf 123159530176596) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129722695729) (lf 8707655913298387664908) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10035244958226898321416) (lf 927840490224205876) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 16443220149) (lf 1080950779504230430) (lf 16443220149) (lf 16443220149)) (node (lf 1826971) (lf 8855446078252865290324) (lf 1826971) (lf 1826971)) (node (lf 16577880247) (lf 9002803822876323872788) (lf 16577880247) (lf 16577880247))) (node (node (lf 1777813) (lf 9371657637358869921808) (lf 1777813) (lf 1777813)) (node (lf 97926681115943859833552900) (lf 1008918473160097832) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 1062965521677123622) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 15839002732) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3457359) (lf 1062952877561839658) (lf 2483101701)) (node (lf 1053936882281627786) (lf 918828887084204060) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1695823) (lf 139650191573046) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623227781164) (lf 103363220471816) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 42334217805837) (lf 3441023) (lf 1062953972912488510) (lf 42334217805837)) (node (lf 3288702993) (lf 1144037459110920220) (lf 3288702993) (lf 3288702993)) (node (lf 103367511432038938879508502) (lf 954873077803057216) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507124990128) (lf 127552744914956) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 720655664502898824) (lf 13826023502) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16577454263) (lf 8265096195010743402526) (lf 16577454263) (lf 16577454263)) (node (lf 8389369933) (lf 1098994316682887176) (lf 8389369933) (lf 8389369933)) (node (lf 16712016089) (lf 765702107344224292) (lf 16712016089) (lf 16712016089))) (node (node (lf 1302559) (lf 7600878292670588829712) (lf 1302559) (lf 1302559)) (node (lf 5302198343) (lf 123156845821996) (lf 5302198343) (lf 5302198343)) (node (lf 16443580645) (lf 122608298721342) (lf 16443580645) (lf 16443580645)) (node (lf 3522833) (lf 6567833613938326896676) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 103365904826416) (lf 13221666949)) (node (lf 97318390292621) (lf 12214255644) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412365) (lf 9298113876334496874550) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127393965) (lf 720654015100207116) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7527046280383705464964) (lf 112161125400604) (lf 130857722298476) (lf 7527046280383705464964)) (node (lf 91882494649641645356941328) (lf 9150359766565317345310) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 5973385289) (lf 1117005965339246656) (lf 5973385289) (lf 5973385289)) (node (lf 112434528969722038816768052) (lf 855787292823371790) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10182981059645083369476) (lf 131952334995520) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564735) (lf 98960341893160) (lf 1564735) (lf 1564735)) (node (lf 2089183) (lf 950349691261059092) (lf 2089183) (lf 2089183)) (node (lf 1711436586065690716) (lf 792727003643379754) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 8191210140077751713934) (lf 927820693310537744) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99135754491495030974873608) (lf 9150593961442522431532) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15638257863) (lf 1099005866588143720) (lf 15638257863) (lf 15638257863)) (node (lf 3195173) (lf 12617809956) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40134926016521) (lf 3309933) (lf 130853695766576) (lf 40134926016521)) (node (lf 130303739076749) (lf 113254932676636) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750363153) (lf 116561655005256) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203907735759) (lf 1071944681640542220) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7600770206283894702214) (lf 1116982328389730334) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1089971177462849698) (lf 9371765731446508404766) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 1007709) (lf 1144052852273938496) (lf 1007709) (lf 1007709)) (node (lf 134705544077493) (lf 1098966279941685268) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1237127) (lf 9663905808) (lf 1237127) (lf 1237127)) (node (lf 139650796011678) (lf 16643981352) (lf 139650796011678) (lf 139650796011678)) (node (lf 876647) (lf 1826976) (lf 876647) (lf 876647)) (node (lf 14093884496544902529118) (lf 104466222415934) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88253503491431971867082756) (lf 9150593946049359642640) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1044953874296242312) (lf 139650057355316) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 108807751488355205353373736) (lf 7010429355525432049672) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3277107) (lf 93469628776486) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 127554489745446) (lf 1138823)) (node (lf 57727112241189) (lf 109955994943516) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713566560397) (lf 9298167918430513791028) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943787) (lf 8560036922513145774088) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 3187075) (lf 1062977068025610344) (lf 11476770955)) (node (lf 7449436199) (lf 954876376337989660) (lf 7449436199) (lf 7449436199)) (node (lf 9002984002601856041108) (lf 131956428636256) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13577312605488510992432) (lf 882808890453426188) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10035389090457605734408) (lf 1116991674574110772) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 134702859460773) (lf 7822320294045380313118) (lf 134702859460773) (lf 134702859460773)) (node (lf 2056395) (lf 9150666047623862812768) (lf 2056395) (lf 2056395)) (node (lf 9372063017957968363702) (lf 97866467393556) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1777801) (lf 1080943082922639376) (lf 1777801) (lf 1777801)) (node (lf 125908377215173) (lf 1008922871206674472) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 14161362986) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 6567788577942053109796) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3293521) (lf 107763548586026) (lf 4630618117)) (node (lf 26941055131685) (lf 1080958476085461020) (lf 26941055131685) (lf 26941055131685)) (node (lf 100948774286038799349235726) (lf 954863182198341686) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127639757) (lf 8560145008904202862600) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 81000834017453136398098442) (lf 107212047613968) (lf 129755123646526) (lf 81000834017453136398098442)) (node (lf 7583703081) (lf 1135043453861691420) (lf 7583703081) (lf 7583703081)) (node (lf 2023641) (lf 1135017065582231616) (lf 2023641) (lf 2023641)) (node (lf 16577896691) (lf 792721504877281294) (lf 16577896691) (lf 16577896691))) (node (node (lf 792721505079361672) (lf 15033983072) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 105015642742935) (lf 9150593953745941037086) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305037) (lf 116011094343692) (lf 15101305037) (lf 15101305037)) (node (lf 8389615723) (lf 855774099891798052) (lf 8389615723) (lf 8389615723))) (node (node (lf 10551960982613777399822) (lf 9664200720) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503843527) (lf 139649520484396) (lf 15503843527) (lf 15503843527)) (node (lf 15906676933) (lf 129756533588076) (lf 15906676933) (lf 15906676933)) (node (lf 3391773) (lf 8707655926492527198244) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1006706695) (lf 3473761) (lf 1098981674983522352) (lf 1006706695)) (node (lf 130303739125925) (lf 524316) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843434569) (lf 9371954895824997842998) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298240007368015970476) (lf 846758103201513484) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1171471) (lf 123156241842204) (lf 1171471) (lf 1171471)) (node (lf 131953275011216) (lf 8855247890182446678046) (lf 131953275011216) (lf 131953275011216)) (node (lf 8120901705) (lf 1080980466318344256) (lf 8120901705) (lf 8120901705)) (node (lf 136905641320661) (lf 9002866869972572291086) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 117110136283283) (lf 1008922871206674499) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362592287) (lf 1080962874132037672) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600517712) (lf 950367283447365652) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139105067245757) (lf 1044928582776586282) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 15100813457) (lf 1134986279256588304) (lf 15100813457) (lf 15100813457)) (node (lf 128106595147973) (lf 7527091336166825705524) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 15973638254) (lf 16040911015) (lf 16040911015)) (node (lf 3326245) (lf 8707718976887310499876) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740205152082650513412) (lf 3441009) (lf 9002866889763781591090) (lf 9740205152082650513412)) (node (lf 8707655931444491223180) (lf 136347495432220) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 696403) (lf 116561923440716) (lf 696403) (lf 696403)) (node (lf 1080995317913796814) (lf 846766899294666764) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 927828394254614662) (lf 10939269160) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1482805) (lf 113260301500446) (lf 1482805) (lf 1482805)) (node (lf 679963) (lf 8265069196502723313736) (lf 679963) (lf 679963)) (node (lf 9150688575524852891828) (lf 846766899831537684) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10671546503) (lf 927820693310242832) (lf 10671546503) (lf 10671546503)) (node (lf 21475369022) (lf 112155286831144) (lf 21475369022) (lf 21475369022)) (node (lf 106994141370981130044981282) (lf 116011094540324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 115457101795695841518534718) (lf 129754989854828) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 810742502000967812) (lf 810734797835190300) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15772262603) (lf 954862082686713908) (lf 15772262603) (lf 15772262603)) (node (lf 132506789388489) (lf 792721504474628104) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359031) (lf 792724799251415078) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204363) (lf 3457353) (lf 846773498377797674) (lf 1204363)) (node (lf 26940786647049) (lf 123151745089564) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886822541) (lf 109963377180726) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 93467615510536) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 3416479) (lf 15839232108) (lf 11476885643)) (node (lf 4228177935) (lf 1135020364117164060) (lf 4228177935) (lf 4228177935)) (node (lf 729111) (lf 136355548954736) (lf 729111) (lf 729111)) (node (lf 13577312604388730732592) (lf 1071960074803331084) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 88520417992841) (lf 1008906383028650038) (lf 88520417992841) (lf 88520417992841)) (node (lf 11437260579116744491030) (lf 8855355976573503766558) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1810525) (lf 950340894362599432) (lf 1810525) (lf 1810525)) (node (lf 1693419988264583256) (lf 855765298430066708) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10671579283) (lf 6715425569931664982032) (lf 10671579283) (lf 10671579283)) (node (lf 117111747289221) (lf 1117024657037197352) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258149) (lf 1098994319367241776) (lf 7047258149) (lf 7047258149)) (node (lf 3178765) (lf 8560036937906308562980) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9463472261) (lf 3473749) (lf 130853293113386) (lf 9463472261)) (node (lf 59926403964965) (lf 98960341893148) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532717199) (lf 1135007169977516086) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057823949) (lf 882780299124572168) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112709673787531) (lf 13087408144) (lf 129755526299716) (lf 112709673787531)) (node (lf 26941055115281) (lf 954849988058611742) (lf 26941055115281) (lf 26941055115281)) (node (lf 1728663) (lf 1008918473160097856) (lf 1728663) (lf 1728663)) (node (lf 9224480056519836713138) (lf 846767998940528654) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 16913031292) (lf 12013707411) (lf 12013707411)) (node (lf 2039991) (lf 9298239963929923944478) (lf 2039991) (lf 2039991)) (node (lf 16980353229) (lf 14966423564) (lf 16980353229) (lf 16980353229)) (node (lf 16980599027) (lf 11007164452) (lf 16980599027) (lf 16980599027))) (node (node (lf 105014166282391) (lf 116557896908816) (lf 105014166282391) (lf 105014166282391)) (node (lf 1646665) (lf 8855337969871575646252) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 1827004) (lf 15369543845) (lf 15369543845)) (node (lf 3522845) (lf 7010564478907416199204) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208302727) (lf 3162467) (lf 9002866888664269963312) (lf 11208302727)) (node (lf 103915728511141) (lf 14227767324) (lf 103915728511141) (lf 103915728511141)) (node (lf 62127843434513) (lf 13690830912) (lf 62127843434513) (lf 62127843434513)) (node (lf 69826572574799) (lf 747685508469276684) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5301854223) (lf 138551552344092) (lf 5301854223) (lf 5301854223)) (node (lf 1466419) (lf 100066161770526) (lf 1466419) (lf 1466419)) (node (lf 1777877) (lf 1080987063388209216) (lf 1777877) (lf 1777877)) (node (lf 139104933028069) (lf 9530114062) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 117110136283269) (lf 1135030259721961539) (lf 117110136283269) (lf 117110136283269)) (node (lf 8523341879) (lf 1116992771199516712) (lf 8523341879) (lf 8523341879)) (node (lf 123709958095064) (lf 1098994317488193556) (lf 123709958095064) (lf 123709958095064)) (node (lf 139104664395965) (lf 855780696961564720) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 352291) (lf 8855337954478412857360) (lf 352291) (lf 352291)) (node (lf 119310502109321) (lf 9371765743541136310324) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 720652915320127496) (lf 1908841) (lf 1908841)) (node (lf 3260715) (lf 11006509092) (lf 3260715) (lf 3260715)))) (node (node (node (lf 110510650499207) (lf 3539313) (lf 129754318340146) (lf 110510650499207)) (node (lf 3288686631) (lf 927851479636181020) (lf 3288686631) (lf 3288686631)) (node (lf 1728659) (lf 138552156323916) (lf 1728659) (lf 1728659)) (node (lf 1974385) (lf 6494001588452941152268) (lf 1974385) (lf 1974385))) (node (node (lf 44531361898509) (lf 139648916504616) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987297813) (lf 136350046027806) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608356753915930) (lf 8265069198701746569292) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523817079) (lf 6494001592850987663380) (lf 8523817079) (lf 8523817079))) (node (node (lf 10134659209) (lf 1134986279256293392) (lf 10134659209) (lf 10134659209)) (node (lf 565315) (lf 131948912050216) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 1044951123033391140) (lf 1876163) (lf 1876163)) (node (lf 1148555360443678942) (lf 1098982773421408318) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8412526040113556504708) (lf 900806791724777500) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8634004080183119200394) (lf 1135006070465888308) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080992019110461640) (lf 10738532360) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3375425) (lf 97867675353126) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90119) (lf 3522881) (lf 8707718977986822127654) (lf 90119)) (node (lf 100066766635142) (lf 1080950779503951900) (lf 100066766635142) (lf 100066766635142)) (node (lf 59928820162573) (lf 8855355988668131672116) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 8560027915313891016712) (lf 7449976939) (lf 7449976939))) (node (node (lf 13490069641) (lf 3375481) (lf 1071961177536184382) (lf 13490069641)) (node (lf 3288653839) (lf 1144024264971190300) (lf 3288653839) (lf 3288653839)) (node (lf 102762974726248130400632852) (lf 136353267253326) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913457) (lf 93467883945996) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 44531361882121) (lf 13087703092) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702859460787) (lf 927828389891932190) (lf 134702859460787) (lf 134702859460787)) (node (lf 1810587) (lf 8265096221399022469198) (lf 1810587) (lf 1810587)) (node (lf 16712130791) (lf 6567833605142233874452) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805747849) (lf 8855148803294062952464) (lf 10805747849) (lf 10805747849)) (node (lf 46734412161093) (lf 954873077803057192) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 14966620196) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 129753110380624) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 855787294702420010) (lf 7158066364012550996100)) (node (lf 10994736873683535806474) (lf 819749693805658140) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1062970472097464460) (lf 131953610063926) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110016824881924623630630956) (lf 8560090965708674318344) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 24740957921293) (lf 3359103) (lf 9002893917958615629886) (lf 24740957921293)) (node (lf 11142328850567661928462) (lf 1135023662652096540) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 974919) (lf 139654889193596) (lf 974919) (lf 974919)) (node (lf 132507124990184) (lf 107761535320076) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 97317584773261) (lf 1597504) (lf 97317584773261) (lf 97317584773261)) (node (lf 12282388631) (lf 8855364983772758523934) (lf 12282388631) (lf 12282388631)) (node (lf 6241820749) (lf 1044951121154342920) (lf 6241820749) (lf 6241820749)) (node (lf 16712130793) (lf 129752305074196) (lf 16712130793) (lf 16712130793))) (node (node (lf 1279072873654468628) (lf 9297969740255699828752) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8412670170696942895236) (lf 109962706092076) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 14161428530) (lf 7852564517) (lf 7852564517)) (node (lf 3375377) (lf 846770199440212004) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074117765) (lf 3490135) (lf 97868346441776) (lf 11074117765)) (node (lf 59926403915789) (lf 1116991671687872540) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071978770998018190) (lf 7822347328837284118582) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104127590605) (lf 129751499767816) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112711552835717) (lf 1335324) (lf 16375513168) (lf 112711552835717)) (node (lf 62126769446953) (lf 1144001175226744862) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798002143725928598) (lf 954876376337989696) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 66528306044981) (lf 792711605111881742) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 46732801122323) (lf 113260637044800) (lf 46732801122323) (lf 46732801122323)) (node (lf 16912982196) (lf 11543085096) (lf 16912982196) (lf 16912982196)) (node (lf 778271) (lf 1062965520066510862) (lf 778271) (lf 778271)) (node (lf 14020088513050675347548) (lf 91270203179046) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8191210140627843104918) (lf 139647641436176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729796874249) (lf 8265069181109560524844) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 129756532932688) (lf 7449927719) (lf 7449927719)) (node (lf 3490079) (lf 1062952877159186468) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3342697) (lf 11811815472) (lf 13356032135)) (node (lf 130304007577741) (lf 17046683676) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750395921) (lf 16643981376) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192090831) (lf 882793497290637324) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 113810124972175) (lf 954870333990141982) (lf 113810124972175) (lf 113810124972175)) (node (lf 100617462112403) (lf 8264961087021922041886) (lf 100617462112403) (lf 100617462112403)) (node (lf 1777865) (lf 1135039055815114816) (lf 1777865) (lf 1777865)) (node (lf 139104664461525) (lf 801728704534691860) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3691241495) (lf 79167521783824) (lf 3691241495) (lf 3691241495)) (node (lf 17047216310) (lf 14227767336) (lf 17047216310) (lf 17047216310)) (node (lf 843877) (lf 116010423418930) (lf 843877) (lf 843877)) (node (lf 9335178535360133824700) (lf 855781796473192498) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1466531) (lf 8855364976076177129488) (lf 1466531) (lf 1466531)) (node (lf 1044945627757707400) (lf 131953475846196) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 108807751488355205487820840) (lf 7231763262812585050120) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3244337) (lf 130852890460196) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 11140726822) (lf 1204357)) (node (lf 1035927981061849222) (lf 98959536488476) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114947084) (lf 9150512901047276126260) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 6567788562548890320904) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885787659) (lf 3473785) (lf 129754989428816) (lf 2885787659)) (node (lf 7449485327) (lf 1117004865827602460) (lf 7449485327) (lf 7449485327)) (node (lf 9003002018649834406084) (lf 131955623329876) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129722499121) (lf 96766418878476) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10035389073414974177288) (lf 1008905279020367907) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12148056213) (lf 1116979577060065310) (lf 12148056213) (lf 12148056213)) (node (lf 1728715) (lf 9298167936022699835476) (lf 1728715) (lf 1728715)) (node (lf 17114783975) (lf 96766955749396) (lf 17114783975) (lf 17114783975))) (node (node (lf 1319049) (lf 9664004112) (lf 1319049) (lf 1319049)) (node (lf 117111747322053) (lf 1008919572671741992) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 1098994318696153126) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 15973220462) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 3490127) (lf 1071960076816597034) (lf 4630585349)) (node (lf 1053936882281627786) (lf 927836086473162780) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 61028331806735) (lf 900819985864589366) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091627) (lf 1044938476770623496) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 80999653353768227677749252) (lf 3473791) (lf 1098982770468323390) (lf 80999653353768227677749252)) (node (lf 7583703085) (lf 1117024657037197340) (lf 7583703085) (lf 7583703085)) (node (lf 1777875) (lf 1008916274136809536) (lf 1777875) (lf 1777875)) (node (lf 132507124957360) (lf 129751768203276) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 792713258540826760) (lf 14228414548) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12282290327) (lf 8855392005370522796062) (lf 12282290327) (lf 12282290327)) (node (lf 6241755165) (lf 14161084424) (lf 6241755165) (lf 6241755165)) (node (lf 1121531563521933528) (lf 792723705108496420) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 34636696870935) (lf 9150404794865009737744) (lf 34636696870935) (lf 34636696870935)) (node (lf 13893181639) (lf 131952938975276) (lf 13893181639) (lf 13893181639)) (node (lf 15638241477) (lf 116011631607876) (lf 15638241477) (lf 15638241477)) (node (lf 3277077) (lf 846773497975144484) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221798021) (lf 3375457) (lf 1044938479454978096) (lf 13221798021)) (node (lf 130304007577771) (lf 100059853537308) (lf 130304007577771) (lf 130304007577771)) (node (lf 62127843434573) (lf 9371900852629469298742) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007368016167116) (lf 6124958620587021942796) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 918828891648401546) (lf 113260637044764) (lf 134156257230956) (lf 918828891648401546)) (node (lf 132503030833297) (lf 6715425577628246376478) (lf 132503030833297) (lf 132503030833297)) (node (lf 8120901717) (lf 1135020364117164096) (lf 8120901717) (lf 8120901717)) (node (lf 112434676543674628493180980) (lf 103363623125006) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 83418980840616371454885892) (lf 139648916504640) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362592311) (lf 918833285130780712) (lf 4362592311) (lf 4362592311)) (node (lf 1826975) (lf 950350790772703252) (lf 1826975) (lf 1826975)) (node (lf 14020088513050675347548) (lf 801734202898137130) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10805829777) (lf 1008885487811166224) (lf 10805829777) (lf 10805829777)) (node (lf 99135754527523827993837576) (lf 9150666019036560490540) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638257831) (lf 15571083368) (lf 15638257831) (lf 15638257831)) (node (lf 3227941) (lf 7231979450987862016036) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740061023700435124228) (lf 3342701) (lf 134152230699056) (lf 9740061023700435124228)) (node (lf 130304812884109) (lf 116553870213148) (lf 130304812884109) (lf 130304812884109)) (node (lf 62127843385361) (lf 123158724870216) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203773485263) (lf 10738565132) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 927820697673220230) (lf 1144003926154002462) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8929043885775664726162) (lf 10603724830) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 761883) (lf 7600977402648716738632) (lf 761883) (lf 761883)) (node (lf 9298276040563618513108) (lf 10738630676) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1499287) (lf 79169132396560) (lf 1499287) (lf 1499287)) (node (lf 139650796011678) (lf 16912449576) (lf 139650796011678) (lf 139650796011678)) (node (lf 942187) (lf 950350791846445092) (lf 942187) (lf 942187)) (node (lf 14093884496544902398014) (lf 107764757299268) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88255274378863047984037892) (lf 9150666003643397701648) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 900818886352961588) (lf 1663051) (lf 1663051)) (node (lf 136905372803303) (lf 81372987424776) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309875) (lf 6567833615037838524454) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204359) (lf 3375433) (lf 129753513033766) (lf 1204359)) (node (lf 26940786663433) (lf 112155286634524) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886871693) (lf 9371954894725486215220) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846250155) (lf 8781397851398063046664) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624254603) (lf 3219847) (lf 1071984267280367720) (lf 13624254603)) (node (lf 4228210703) (lf 1008919572671741980) (lf 4228210703) (lf 4228210703)) (node (lf 9003002017000365523092) (lf 136354475212896) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 111225344864161882050265136) (lf 103363488907276) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 79724190736521) (lf 12215148598) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322458773) (lf 8855337962174994251806) (lf 134702322458773) (lf 134702322458773)) (node (lf 1663131) (lf 9298276029010826690656) (lf 1663131) (lf 1663131)) (node (lf 2039929) (lf 103364025778196) (lf 2039929) (lf 2039929))) (node (node (lf 972865490509791368) (lf 1116971880478474256) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 117111478853765) (lf 1080987063388209192) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 14966669354) (lf 7315726437) (lf 7315726437)) (node (lf 3227913) (lf 846768000416923684) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483200005) (lf 3375445) (lf 11409162282) (lf 2483200005)) (node (lf 26941055131661) (lf 1116987273641295900) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364644900102929465358) (lf 1008906378532094006) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639725) (lf 8707718961494147710984) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 81000834017453136196747268) (lf 89619861667856) (lf 130854635290686) (lf 81000834017453136196747268)) (node (lf 4362477585) (lf 10603528222) (lf 4362477585) (lf 4362477585)) (node (lf 1777815) (lf 1144024264971190336) (lf 1777815) (lf 1777815)) (node (lf 16846332147) (lf 10738581518) (lf 16846332147) (lf 16846332147))) (node (node (lf 1204243) (lf 16107724912) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 9298167906335885885470) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980386013) (lf 950367282910494732) (lf 16980386013) (lf 16980386013)) (node (lf 8523833459) (lf 90170691551268) (lf 8523833459) (lf 8523833459))) (node (node (lf 10551960982613777367054) (lf 109960827043856) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893165191) (lf 7527172396562072010796) (lf 13893165191) (lf 13893165191)) (node (lf 15906676901) (lf 130856045215854) (lf 15906676901) (lf 15906676901)) (node (lf 3440925) (lf 9002803831672416895012) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 12617908272) (lf 2617319431)) (node (lf 103915460059277) (lf 13422362652) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523123217) (lf 9298276005921082507318) (lf 44535523123217) (lf 44535523123217)) (node (lf 9298226494919463764140) (lf 7010429357724455305228) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 2080514063) (lf 123158389325852) (lf 2080514063) (lf 2080514063)) (node (lf 131953275011216) (lf 9150395795362336374814) (lf 131953275011216) (lf 131953275011216)) (node (lf 15101272277) (lf 1117009263874179136) (lf 15101272277) (lf 15101272277)) (node (lf 139104664576213) (lf 104463134605326) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12147925125) (lf 1008922877850550356) (lf 12147925125) (lf 12147925125)) (node (lf 8523358271) (lf 12214255656) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348696) (lf 1044951121959649300) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 139105067180221) (lf 1098971778305130538) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 123156108132496) (lf 1143993478645547024) (lf 123156108132496) (lf 123156108132496)) (node (lf 110514274869385) (lf 8264961099116549947444) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 15973736558) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 9002866882067200196644) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740205152083120300038) (lf 3457393) (lf 104465550524466) (lf 9740205152083120300038)) (node (lf 8707709976289488486540) (lf 138546787123228) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1745107) (lf 123158993305676) (lf 1745107) (lf 1745107)) (node (lf 1144046262788374734) (lf 7010501415318493364236) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1187857) (lf 13086752808) (lf 1187857) (lf 1187857)) (node (lf 29140480991253) (lf 116558836432926) (lf 29140480991253) (lf 29140480991253)) (node (lf 1007691) (lf 8855365006862502707272) (lf 1007691) (lf 1007691)) (node (lf 9298262528114529304756) (lf 7010501419716539875348) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12282224791) (lf 1008885487810871312) (lf 12282224791) (lf 12282224791)) (node (lf 175926223028272) (lf 113254932676648) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892581) (lf 950363985986175012) (lf 1892581) (lf 1892581)) (node (lf 140204578889919) (lf 134153036365940) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1026919682631049378) (lf 819741997224149020) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13758980235) (lf 1008905279020466228) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803273) (lf 855771899257929736) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424567) (lf 8560081975002093977638) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335435) (lf 3375437) (lf 792726998274670634) (lf 1335435)) (node (lf 57727649128485) (lf 131948911853596) (lf 57727649128485) (lf 57727649128485)) (node (lf 130306960629901) (lf 112162400469046) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727060930637) (lf 846773496096096264) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624500363) (lf 3441021) (lf 15973449838) (lf 13624500363)) (node (lf 7449600039) (lf 1144027563506122780) (lf 7449600039) (lf 7449600039)) (node (lf 680007) (lf 138554572243056) (lf 680007) (lf 680007)) (node (lf 132507192107241) (lf 12617613324) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 97316511015049) (lf 1116992774085738550) (lf 97316511015049) (lf 97316511015049)) (node (lf 11437512784544503578662) (lf 9150503881753393463326) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321749) (lf 950349690455752712) (lf 6510321749) (lf 6510321749)) (node (lf 13872496543863466164312) (lf 9002866873271107174420) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10671579275) (lf 98965710602256) (lf 10671579275) (lf 10671579275)) (node (lf 125908377182341) (lf 1144046255204073512) (lf 125908377182341) (lf 125908377182341)) (node (lf 7852630117) (lf 14161412144) (lf 7852630117) (lf 7852630117)) (node (lf 3195149) (lf 8781397866791225835556) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000343173) (lf 3490133) (lf 134151828045866) (lf 10000343173)) (node (lf 59926403964941) (lf 900818886352863260) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405532684431) (lf 1144014369366474806) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057823917) (lf 107761266884616) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112711552835723) (lf 107212047908880) (lf 130855037943876) (lf 112711552835723)) (node (lf 62125695672361) (lf 1008893184392364062) (lf 62125695672361) (lf 62125695672361)) (node (lf 1827015) (lf 1080976068271767616) (lf 1827015) (lf 1827015)) (node (lf 2007157) (lf 7010510423617259749390) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 17046986878) (lf 12013723795) (lf 12013723795)) (node (lf 2039989) (lf 9372026940224896368670) (lf 2039989) (lf 2039989)) (node (lf 1135030266232471756) (lf 950340894765252622) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 16980599019) (lf 765703206855852070) (lf 16980599019) (lf 16980599019))) (node (node (lf 105014166282383) (lf 123154966773776) (lf 105014166282383) (lf 105014166282383)) (node (lf 57729259987013) (lf 9150485875051465343020) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041038983332) (lf 14161526846) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359007) (lf 8560090981101837107236) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355786375) (lf 3309923) (lf 104465416306736) (lf 13355786375)) (node (lf 97318390243469) (lf 15033171996) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 13825065024) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523751535) (lf 765699906978791436) (lf 8523751535) (lf 8523751535))) (node (node (lf 87420906365067) (lf 819744752982736926) (lf 87420906365067) (lf 87420906365067)) (node (lf 11289650596080848748562) (lf 819741997895434270) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 15101272265) (lf 1117015860944044096) (lf 15101272265) (lf 15101272265)) (node (lf 139104933028053) (lf 129751902421006) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 954862087049461892) (lf 1135030264486920288) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823216672799) (lf 1135007169977434152) (lf 69823216672799) (lf 69823216672799)) (node (lf 1013431976714764448) (lf 14161182740) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1139548161054703836) (lf 1044931881311469616) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 417827) (lf 7600977371862391160848) (lf 417827) (lf 417827)) (node (lf 128106595131529) (lf 12080119860) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642313) (lf 846753704886501384) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359023) (lf 8781695104366632828964) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13490004103) (lf 3277173) (lf 130853829984306) (lf 13490004103)) (node (lf 4228259883) (lf 954873077803057180) (lf 4228259883) (lf 4228259883)) (node (lf 1744981) (lf 139651667968076) (lf 1744981) (lf 1744981)) (node (lf 62129856946281) (lf 91268860657676) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 26939175854089) (lf 810742501865848876) (lf 26939175854089) (lf 26939175854089)) (node (lf 1387172460461588500) (lf 138549069316126) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1827037) (lf 8855365009061525962828) (lf 1827037) (lf 1827037)) (node (lf 8121147447) (lf 7010510426915794632724) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237141) (lf 1143993478645252112) (lf 1237141) (lf 1237141)) (node (lf 1614019) (lf 136347495432232) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 1062965521542905892) (lf 1876131) (lf 1876131)) (node (lf 1148555360443547838) (lf 12751994942) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1368103) (lf 918821190502694940) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 1144013269854847028) (lf 1679437) (lf 1679437)) (node (lf 1117020816129425608) (lf 6125057697579801018376) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408193) (lf 855787294433984550) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 104464745218086) (lf 77978150488493595035746308)) (node (lf 126456052375714) (lf 1116979577059786780) (lf 126456052375714) (lf 126456052375714)) (node (lf 59928551661581) (lf 9298077846437966217268) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742763) (lf 8781388844198808289288) (lf 7315742763) (lf 7315742763))) (node (node (lf 900799099506311300) (lf 3408249) (lf 12752224318) (lf 900799099506311300)) (node (lf 7449485351) (lf 927853678659469340) (lf 7449485351) (lf 7449485351)) (node (lf 102762974726246480931749908) (lf 138552290541646) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856716849) (lf 846773496364531724) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 44533509398541) (lf 98966985769012) (lf 44533509398541) (lf 44533509398541)) (node (lf 12685058213) (lf 954849988058808350) (lf 12685058213) (lf 12685058213)) (node (lf 1827019) (lf 8855446074954330406990) (lf 1827019) (lf 1827019)) (node (lf 16712130743) (lf 7010555462912068419604) (lf 16712130743) (lf 16712130743))) (node (node (lf 1319061) (lf 9150296708473952649232) (lf 1319061) (lf 1319061)) (node (lf 97926681079912863791333380) (lf 1008916274136809512) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 116011094556710) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 1310800) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3408207) (lf 103365502173226) (lf 1089541)) (node (lf 94569476931722) (lf 11543085084) (lf 94569476931722) (lf 94569476931722)) (node (lf 8707854107422429315212) (lf 136351656640566) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016382146554406048989228) (lf 97865662087176) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 42333143965709) (lf 3383707) (lf 107764890763326) (lf 42333143965709)) (node (lf 1450033) (lf 1080987063388209180) (lf 1450033) (lf 1450033)) (node (lf 581655) (lf 918844280247222336) (lf 581655) (lf 581655)) (node (lf 1085498367919587504) (lf 1098955282677628940) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 97317584773257) (lf 13423370312) (lf 97317584773257) (lf 97317584773257)) (node (lf 16577388723) (lf 9150512888952648220702) (lf 16577388723) (lf 16577388723)) (node (lf 8389369941) (lf 1062965519663857672) (lf 8389369941) (lf 8389369941)) (node (lf 16712114409) (lf 130851816718356) (lf 16712114409) (lf 16712114409))) (node (node (lf 1279072873654468620) (lf 100065222246416) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8412670172895966150788) (lf 112161729380396) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 14966734898) (lf 6778560549) (lf 6778560549)) (node (lf 3408145) (lf 8707628904894762926116) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 855787295105073200) (lf 13221601413)) (node (lf 97318390292645) (lf 1135006070465789980) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092016033906830) (lf 9298086854736732602422) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127590573) (lf 130851011411976) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 774698310208405636) (lf 1597468) (lf 129757942218856) (lf 774698310208405636)) (node (lf 62125695639569) (lf 94568603549726) (lf 62125695639569) (lf 62125695639569)) (node (lf 1777753) (lf 1008919572671742016) (lf 1777753) (lf 1777753)) (node (lf 66528305913909) (lf 96766553096206) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 29139004465157) (lf 123156241842240) (lf 29139004465157) (lf 29139004465157)) (node (lf 16912982188) (lf 1116987273641295912) (lf 16912982188) (lf 16912982188)) (node (lf 1843423) (lf 14161133582) (lf 1843423) (lf 1843423)) (node (lf 1711436586065756268) (lf 1062940782262845478) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 8191210140627843104910) (lf 900799095143661584) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135754527527676485877828) (lf 8265096202707324796972) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 1728592) (lf 16040927463) (lf 16040927463)) (node (lf 3522847) (lf 1071960076413943844) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7305658333200028598407) (lf 3195245) (lf 127555160834096) (lf 7305658333200028598407)) (node (lf 103915460010125) (lf 109955995140124) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843418129) (lf 16912449600) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203907735783) (lf 87970326118412) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 113810124955787) (lf 1080953531370700830) (lf 113810124955787) (lf 113810124955787)) (node (lf 133602945179827) (lf 9150404802561591132190) (lf 133602945179827) (lf 133602945179827)) (node (lf 2040025) (lf 1135043453861691456) (lf 2040025) (lf 2040025)) (node (lf 139104664461493) (lf 103364831641620) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237139) (lf 774698303697944592) (lf 1237139) (lf 1237139)) (node (lf 139650796011678) (lf 15033172008) (lf 139650796011678) (lf 139650796011678)) (node (lf 876645) (lf 116011228725310) (lf 876645) (lf 876645)) (node (lf 1139544861982818492) (lf 1098976176351641650) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1351717) (lf 9150539902853831098384) (lf 1351717) (lf 1351717)) (node (lf 8560262138234951729288) (lf 136351522422836) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807456308923179341512744) (lf 78074452492296) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162419) (lf 134151425392676) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 8781695105466144456742) (lf 1335429)) (node (lf 26940786663461) (lf 327708) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344827939107644646129676) (lf 8855446060660679245876) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16846282987) (lf 846767998537875464) (lf 16846282987) (lf 16846282987))) (node (node (lf 9597722763) (lf 3506553) (lf 130854501072976) (lf 9597722763)) (node (lf 4228210727) (lf 1135019264605519900) (lf 4228210727) (lf 4228210727)) (node (lf 8117540287063797563540) (lf 136353669906516) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129454063665) (lf 7010564465713276665868) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10035389090457605750796) (lf 1008905283517022260) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16443154597) (lf 1134993975837982750) (lf 16443154597) (lf 16443154597)) (node (lf 2056403) (lf 9371954912317672259668) (lf 2056403) (lf 2056403)) (node (lf 17114783927) (lf 846774596413046804) (lf 17114783927) (lf 17114783927))) (node (node (lf 14563942537) (lf 79169132494864) (lf 14563942537) (lf 14563942537)) (node (lf 125907840344261) (lf 1080977167783411752) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 14161330214) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 16375873652) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3539279) (lf 12617859114) (lf 1409392645)) (node (lf 128654337392778) (lf 954857684640038940) (lf 128654337392778) (lf 128654337392778)) (node (lf 61028197556295) (lf 918834384642506806) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057873101) (lf 12617580552) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 81000833945388945089052676) (lf 3506559) (lf 12751339582) (lf 81000833945388945089052676)) (node (lf 4362477609) (lf 1135039055815114780) (lf 4362477609) (lf 4362477609)) (node (lf 1827033) (lf 1080973869248479296) (lf 1827033) (lf 1827033)) (node (lf 132506990739632) (lf 134149814779916) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 792721505079378060) (lf 14228676692) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 16577388711) (lf 9298113863140357341214) (lf 16577388711) (lf 16577388711)) (node (lf 8389369885) (lf 14966390792) (lf 8389369885) (lf 8389369885)) (node (lf 2056315) (lf 801730904363253796) (lf 2056315) (lf 2056315))) (node (node (lf 10551960965571011592206) (lf 9297978747454954586128) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503794375) (lf 136350985551916) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 14161510480) (lf 15638241445) (lf 15638241445)) (node (lf 3293461) (lf 7010555471708161441828) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7231862348606289805445) (lf 3408225) (lf 1062952877964492848) (lf 7231862348606289805445)) (node (lf 103915460059301) (lf 1008906378532012060) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535523155985) (lf 9150593966940080570422) (lf 44535523155985) (lf 44535523155985)) (node (lf 9298240007368016167084) (lf 639588118269378572) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 918828891447050372) (lf 116559171977244) (lf 134156391448686) (lf 918828891447050372)) (node (lf 11879678096) (lf 98966650126366) (lf 11879678096) (lf 11879678096)) (node (lf 6510288969) (lf 1144027563506122816) (lf 6510288969) (lf 6510288969)) (node (lf 112434676557187076642734132) (lf 12617629710) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12147925139) (lf 1008919577168183374) (lf 12147925139) (lf 12147925139)) (node (lf 35738356211743) (lf 954862082686615592) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843297) (lf 950356288330924052) (lf 1843297) (lf 1843297)) (node (lf 1711436585663037532) (lf 103365502828586) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 15100813471) (lf 1080943082922835984) (lf 15100813471) (lf 15100813471)) (node (lf 99135754527527676485877768) (lf 100067638165556) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577847527) (lf 15839420524) (lf 16577847527) (lf 16577847527)) (node (lf 3260709) (lf 855774094523088932) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740205138888510980100) (lf 3285391) (lf 1098981675117740082) (lf 9740205138888510980100)) (node (lf 6936768500368374268044) (lf 123151745286172) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192721) (lf 136352864600136) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203773452495) (lf 6272631652368769122316) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 927828394321764490) (lf 98966985670696) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1089970077883973778) (lf 109961766567966) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 680011) (lf 8265060189303468556360) (lf 680011) (lf 680011)) (node (lf 9298276040563618513076) (lf 6125057704176870785044) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10671546515) (lf 900799095143366672) (lf 10671546515) (lf 10671546515)) (node (lf 175926223028272) (lf 17046683688) (lf 175926223028272) (lf 175926223028272)) (node (lf 876611) (lf 950356289404665892) (lf 876611) (lf 876611)) (node (lf 14093884496544365527102) (lf 12617777232) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88255274414894044026257412) (lf 9298275985030361579536) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5302231115) (lf 918833285130879028) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404873) (lf 738678308946083848) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326259) (lf 846773498109362214) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1335431) (lf 3408201) (lf 130853024677926) (lf 1335431)) (node (lf 57727649128487) (lf 113254932480028) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306960629957) (lf 9150666023434607001652) (lf 130306960629957) (lf 130306960629957)) (node (lf 15772246187) (lf 91268592222216) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476787339) (lf 3375485) (lf 15570796648) (lf 11476787339)) (node (lf 7449600043) (lf 1080977167783411740) (lf 7449600043) (lf 7449600043)) (node (lf 729159) (lf 138553498501216) (lf 729159) (lf 729159)) (node (lf 13577312605488510795824) (lf 1044938477039058956) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 88520417992845) (lf 13087719478) (lf 88520417992845) (lf 88520417992845)) (node (lf 9002857884217955877012) (lf 9150485867354883948574) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056347) (lf 9372063005305799114848) (lf 2056347) (lf 2056347)) (node (lf 13872496543863466164312) (lf 1098981673104474132) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1269787) (lf 7600833256674315042832) (lf 1269787) (lf 1269787)) (node (lf 125907571875973) (lf 1135030259721961512) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852597349) (lf 116011094638640) (lf 7852597349) (lf 7852597349)) (node (lf 3293449) (lf 7010510435711887654948) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3391829) (lf 127554758180906) (lf 4630683653)) (node (lf 59926672416811) (lf 1144008871808172060) (lf 59926672416811) (lf 59926672416811)) (node (lf 100949364644900102929432590) (lf 1080963973643763766) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307900154029) (lf 9002866866674037407752) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 81000834017453136398098436) (lf 810737552788455440) (lf 134153170223166) (lf 81000834017453136398098436)) (node (lf 7583834161) (lf 86865713889310) (lf 7583834161) (lf 7583834161)) (node (lf 1728711) (lf 927853678659469376) (lf 1728711) (lf 1728711)) (node (lf 16443662515) (lf 7010501416418004992014) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422724115) (lf 16644333688) (lf 3422724115) (lf 3422724115)) (node (lf 1499317) (lf 9371954882630858309662) (lf 1499317) (lf 1499317)) (node (lf 14832804045) (lf 116007872626700) (lf 14832804045) (lf 14832804045)) (node (lf 8523833451) (lf 1044925284241702948) (lf 8523833451) (lf 8523833451))) (node (node (lf 86441664369572064459407374) (lf 112159850332176) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15503777927) (lf 7600959372857044434988) (lf 15503777927) (lf 15503777927)) (node (lf 16443547845) (lf 134154580099188) (lf 16443547845) (lf 16443547845)) (node (lf 3473693) (lf 96768029491236) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617368583) (lf 3514795) (lf 855780691592855600) (lf 2617368583)) (node (lf 130304812884139) (lf 13690830876) (lf 130304812884139) (lf 130304812884139)) (node (lf 62128917192783) (lf 9372080996614564446262) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007367613317292) (lf 81373255860236) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 43432789811215) (lf 131952334995484) (lf 43432789811215) (lf 43432789811215)) (node (lf 16107577488) (lf 9297969747952281223198) (lf 16107577488) (lf 16107577488)) (node (lf 14564368585) (lf 1135023662652096576) (lf 14564368585) (lf 14564368585)) (node (lf 139104664576181) (lf 107761669537806) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14295408773) (lf 1144030866671910996) (lf 14295408773) (lf 14295408773)) (node (lf 69823350956063) (lf 100059853537320) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457348688) (lf 1062965520469164052) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 139104664527069) (lf 11409817642) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 303139) (lf 7527172381168909221904) (lf 303139) (lf 303139)) (node (lf 128106595147913) (lf 9150404814656219037748) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 16376291444) (lf 15503777959) (lf 15503777959)) (node (lf 3162411) (lf 104464611000356) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740205152083120300036) (lf 3482023) (lf 11946033202) (lf 9740205152083120300036)) (node (lf 8707709974640019669132) (lf 139646432968732) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728707) (lf 131955086458956) (lf 1728707) (lf 1728707)) (node (lf 1144046262788341966) (lf 8707601870102859120652) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 9346855575561) (lf 112161125400616) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987412517) (lf 123155906297886) (lf 64324987412517) (lf 64324987412517)) (node (lf 614427) (lf 8855446071655795523656) (lf 614427) (lf 614427)) (node (lf 9298276040562678857908) (lf 8560027921910960783380) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12282159239) (lf 1080943082922541072) (lf 12282159239) (lf 12282159239)) (node (lf 175926223028272) (lf 116553870213160) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925349) (lf 950367284521107492) (lf 1925349) (lf 1925349)) (node (lf 140204578824383) (lf 1540256) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1026915284114751620) (lf 10603446300) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15772278987) (lf 1080962874132135988) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052579048063176) (lf 87970057682952) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3506487) (lf 96768163708966) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597579) (lf 3391821) (lf 8707655929791062081578) (lf 1597579)) (node (lf 57727112224777) (lf 136347495235612) (lf 57727112224777) (lf 57727112224777)) (node (lf 1062970472097464516) (lf 113261912113206) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68727060930605) (lf 8560081958509419560968) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7453250302387237781643) (lf 3473789) (lf 16376103028) (lf 7453250302387237781643)) (node (lf 7449403407) (lf 1008922871206674460) (lf 7449403407) (lf 7449403407)) (node (lf 679959) (lf 139654083887216) (lf 679959) (lf 679959)) (node (lf 132507192107185) (lf 855760900383555596) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 97317584773263) (lf 1135007172595253302) (lf 97317584773263) (lf 97317584773263)) (node (lf 11437512784544503480342) (lf 9298077834343338311710) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510321741) (lf 116011094310920) (lf 6510321741) (lf 6510321741)) (node (lf 1693419988264484952) (lf 104463537258516) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 86871821664394) (lf 810727102059282448) (lf 86871821664394) (lf 86871821664394)) (node (lf 8412670172896167502018) (lf 98967589650476) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 14966718512) (lf 7315693637) (lf 7315693637)) (node (lf 3244301) (lf 9002758795676143108132) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074084997) (lf 3539285) (lf 7010564485504485965872) (lf 11074084997)) (node (lf 26941055082509) (lf 918833285130780700) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071978770998051014) (lf 7527172402059630149686) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104396091597) (lf 1044909887320621064) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 95117487743109) (lf 89620801110044) (lf 15570108496) (lf 95117487743109)) (node (lf 35737416605713) (lf 1080950779504033822) (lf 35737416605713) (lf 35737416605713)) (node (lf 2023623) (lf 1117004865827602496) (lf 2023623) (lf 2023623)) (node (lf 66528306159669) (lf 846770197963816974) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 12013756563) (lf 17047249022) (lf 12013756563) (lf 12013756563)) (node (lf 16644489396) (lf 9298275992726942973982) (lf 16644489396) (lf 16644489396)) (node (lf 794719) (lf 950349690858405902) (lf 794719) (lf 794719)) (node (lf 17114816755) (lf 792724804620124198) (lf 17114816755) (lf 17114816755))) (node (node (lf 105014032031887) (lf 131951059927056) (lf 105014032031887) (lf 105014032031887)) (node (lf 57729796874309) (lf 7600977387255553949740) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 14966833214) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 97867541135396) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208351879) (lf 3211625) (lf 882802289357127728) (lf 11208351879)) (node (lf 130304007577765) (lf 16107044892) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843418185) (lf 14227767360) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211023) (lf 792721504743063564) (lf 7584211023) (lf 7584211023))) (node (node (lf 113809185431691) (lf 13087522846) (lf 113809185431691) (lf 113809185431691)) (node (lf 11289920813158069854242) (lf 7379517371482252951582) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 16711950553) (lf 1135030259721961536) (lf 16711950553) (lf 16711950553)) (node (lf 139104933028021) (lf 134149948997646) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1237015) (lf 1144037461594194016) (lf 1237015) (lf 1237015)) (node (lf 8523341855) (lf 524328) (lf 8523341855) (lf 8523341855)) (node (lf 1013431976714764448) (lf 14966489108) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1139548161054703804) (lf 1062946279820984368) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1351843) (lf 8265060158517142978576) (lf 1351843) (lf 1351843)) (node (lf 128107668906121) (lf 113261777895476) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642281) (lf 76974940848136) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457327) (lf 9003056033251550101540) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9731907717) (lf 3309941) (lf 134152364916786) (lf 9731907717)) (node (lf 3288686607) (lf 1080973869248479260) (lf 3288686607) (lf 3288686607)) (node (lf 64327135043605) (lf 116562057658446) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946257) (lf 6494019602851450667020) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 44531361898505) (lf 918841537910636588) (lf 44531361898505) (lf 44531361898505)) (node (lf 12685058227) (lf 139648580960286) (lf 12685058227) (lf 12685058227)) (node (lf 1810643) (lf 8855446073854818779212) (lf 1810643) (lf 1810643)) (node (lf 8523800631) (lf 8560036929110215540756) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805764233) (lf 6715326490739862650896) (lf 10805764233) (lf 10805764233)) (node (lf 1630403) (lf 138546787123240) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 1071972720797663268) (lf 1925351) (lf 1925351)) (node (lf 1148555359906676926) (lf 107762877595716) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 3691323431) (lf 927828389891653660) (lf 3691323431) (lf 3691323431)) (node (lf 59928551710789) (lf 7527172400960118521908) (lf 59928551710789) (lf 59928551710789)) (node (lf 1117024664621465800) (lf 6493992579054663139336) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3440961) (lf 1044938478783889446) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p35082 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x197434c518788ea461a3e3c8070f8d4936299855ca4970d6c3b652498a2e1d82923c88b0fe9491638287010b21490e87891f4a37b46f40d85241913622643a5523f8e6248ea91ec7fb1006229c42b87bd10aa06c42768554a4770d448f891f8a37746ec45252398ff60dc291bc66b087d483690687bca46b1d0439f8590a3b311e439f86ba8f5f11d43d747c58f8a47641ba523385324142918c0e5088148be23a8537092148b623a8490a4570e3424652298a4214fc3fd884d112e0dd42ab868d0e95489e40191c70365489623a848ca447215c42a52218c121a748cb521f82760ba290ec3471eed486e19e8342a43314d43b051cd8be247328b4c5c70b5245a290bc2b506dd48562a280d50369484e24d8554a4231c0c2a586d10db61ce490851d388e6474a908c77b241f198c3338590a3af150c8eb520d914e2132905c1750389475e2aa884d114e1ef445291d6a413067406e81c2a40f4374902c373240721548ecc857100520de8ec8836a40321348ffc8a7114947f62fa86aea3f714ec31f8762a3f3150c37f83510ed9477e0a491dea3ef213486e51f58a861bfc1ae876ca3e71db48f8c8a5114e1fec1b951ef8cba1dba8f6c6ff06a2476a8eac54723a947ae15b8374a3d30eb41f45107a20e1d228f3c89b113147968888484a3c7227441c8484902f20dc44d8816a3c31d2488390dc9073222c41c51df8a52477623984c9090a444486e51db8a861cc48db876d1132476644d88a8a3af06c4254876ca3ab137c8e251d3890a20e444587b5034947462e3877aa39f1d242aa9107a20e22628e6c7030a9617b42c887410cc61dea8e5c4f90e91472636886db0b21471e42b87c48f67226c3d951c58a6a157a8e1c71b2383215442b888ea37f0d3c87291bd86e61ef48ddc8a70ff546e62a587030ef946de3988748a36b066487281a523671ef445387b08caf151c32b51b1833a07120f6c03903d946be29b838d091d43fe1fc90fea35b024c89951ab8bae175426251a98c2619c28c2c70f0ef9082e0f085d70415444e0f09113065e13142eb9184a2270784103833f0e0a444a8d3c5870b1604fc17751a58b1615fc02d8208a347010c06751a18126031a8cfc7e70f9146762db848b0ded466e2d485f8a33316b488e85fca32f16a432847e38232031a116c60d0126096411647cb8fc61f2a8cac7590b621952068c09b0a310336066800b01a1464e27184c4a3231834114518f8b6e1bba8c6c60904ed462e2e69156957312c42598ab8a313171c33847cf8f5a21bc3e751878a6212428c2c0650411460e04b822aa3030dec203838aa2ff0024074517d83ca0c0c35b82ec9023212c408517b8faa1f2220ac415083a14628bcc3af07d145de3038628a2eb17242c85173849608b28b8c3b1004945be04680b487130dec23f8388a2db022c07c80aca2d7135c26251698d3a17ea105c0650415444e2eb84c49103012c889478f8f1e2202430c88310c11e7644a879c8f0b1e140035167910621a21d3c37d08360e9a8b2c37b0b4611fc1c54411882e104428c47e791261f9a43fc51308490536366814d0f1b1e3443f475f8ebe140c3b3516386fa0e9a8b0c0650989457e2e385faa2bb171c2fc515b86f60e2c366887d901e21bc43e515983be011413381f2a2af017c10447e3912a1f8a8aac205040e004c2bf822ea2a700540ae486d8f1e21b23eac8930fa945460ef804d0b7607e28a7c37f00c210f42e883b88853077c8a781f70aea15dc214514f8012002c104857f04551fae306822a85bb04dc16e47898f121faa8a6c37d009a16ec1d1514b86fa01342dd83a48f5f1364249478d8f1a1eba3ebc8930fad10a610480130455108e2148501084545261fa8424a28f18a48a2c0b5228721ac3d0c84b0f4145063cf913f9106203289ec1df009a16ec0fb513b90d21f3644187cca273168401a81eea26f185c04e822ca26b1adc17751338c2608aa32bc53109aa1572329c6530aee195a898c7a5225f229c3de4bbd8b5a17da078c5b30eb903be077801301e1279e4d189e70d9227ba5a3cb470bc22ef2896c09d0a3144ae04b860d045d44a62e986090cf1449e37d871f224b0ddc891c88911161ffa55cc5470ef6144c21f46018c022ae458b85df16292b06446881b90ee206a55fc54709ba1572300c6011582177455f46018bc2178c59c45ff8c0215d42ff4e05842e083c70251218a8e137c2af51018a92440288fc0930496031a88ec3d907a6131288dc6130ce5446630a822aa22f43a40e59115833a00921f5c3af076208321f2c3eb09620f92889c37d091616dc1d3460f8c22183c28c5111909e17ae44d88368bd317ac2b285e8a21f14a4241910d8346442e41c888b0f6944263d991079136213a416c3ef08151e463c8882ca20b13742a390ff0a02156a251c4a909461db2881c549075a0fc42205101875a111287fc3ad0a8e110287ec5310a6a2cba87dc5470a66156a87cc3f1083d43de35c82ee8cef184c11746758cee15fc33a50f58e1e0da2879c76d21e31f1442b88aea1df1c442c850ed813608b2875c6070c4943a60b7819b0395439e31986450b2143962a2819921c1438e31a86470b2143861a790daa1bf1a0c33f9092a1bb14fc264851d0aa9436e0b281b0a1b3147c232840aa1af024404a8518a1ab04ec17650d383ae07b2868c0430191) (ReplayFast.packedGroup 6 0xb6625782d925862e8c5a287390e062e948dc834b0a961dec90d8bad17522ecc5d5853526461d8c36d860921f619425d9c2c5174f4a0486e4ba58dba14e49914b9f8bbe4c4a563cb450a7e2ebc5d6926b058a4b7a42ac14324590b6642a82d909c22eaa16cc855095e2e8c5cf8b45175a2ecc5d582c50a8e471497781d3158e0b641ab905d06760d9a5d0c5e30e3d2e7e42a84af17462d145d78bad17662eac16285df0a6a2e7c98382d917420d0c82a4ba1a4ce2ea4266912706a20cdc5d04b9f8a8e2ebc5a28bad0bbe0b145d284d3224e0d5c56381cf0ab921565a2885509ce139499449038e7a1cec2c84855974612bc5a28903173e2ebc291853f175a0b141bc880310ae215486e85571752118c36e853924562e9a5cfc53f09a249ac42a8857111e2eb45d985df0df61c7a481cba3095e2d14291853f175a2ecc5d292c50aa112be48184e7095d20664458818920712bc19e8343173e3ddc0c392511e3205245d444af97462d14961932d095e137496a8baa895f2d14961932d265612ba480c2af102b150491344af8e7212cc257877b0cd6196426384e109b62ee45e5890112062f1c5e285e30a820eac99b8bc308920fbc1c28431102a0f1a99bc7390a764cda996c4e526591eee40387baa65b13849948baaa5ab2ebc39c92d5230a4cfa961cba3168a4cb49619343268a4cf45d55345975e4b5629f873924d6213445387bd0a962b1c8728ba10e1e4b543be5343a5de2eac5d1932d25861ce48c28b45267e2eba9a0c169039a02140ca533f8a7e49ac42a885710064b6c5d052c3968a4b0c99ec53524f94b0e5d78bab0a7e49ac42a885710064b0c5d9522781b6489a99dc44917854ce61848342a66f18fc8fd875d06864cd636b86e7241d4cb65a2932d17564cce2a385350ab54cc638f8885114b229c2a188a50ed94cbe2a391c4a65b4ca4995c739174a133c2a5853f175e49ac2f1884d10aa229c42b87bd111e1c7c98f86f909522e843be918506962b1c0cc81b0a6534ca45d247e991061fa2994c4cf0a7e2ebc5d9926b0bc64c9e37d9325a3821c7a991d21b0ec147be2a191eea3af475c24d849921e515862a381d10ac14c862a5866b0ef61dfc3878362a46315341d69230a63f1bf438f4f3f83fe3cfa98ec5e300d60e141e8531b89b6499a8c2c54d06c2461298cc54d0cd603943bd84bf088920564128814a62f0304012448388e6120a98ac0a7034d1236246922b0726194294dc54525354c4e2a283770ff61ffc453888b0f7a22240d8931189521c7a987c7b30ff91fd63e0888b0fea4af2986c5df20cd2eee2ef85e317750f3e1d583cea61720943d252ab8a5a4aaa984c69b10e722244458872a60f074c55f530589b24942981c2c506ed474e0a491d2a6030e141e352ff829206923c5c00710961e2a933c6e924cd44ce0f19132a5fb16a42c8449188ea14e424852fb810a04c296ac34b25a94be60a181a4a1b715141ae90daa5ef06540b6833ea4db15149365237875a48da97ac3e325e713040ca4e15830e3c3241ec85710791eae40387aa9c0f390c70382131c29209645388248fd7078c3f552f186b64af2977c5350abf151c0e7855ea5db47fc43852eb8e5a47648e652e989f213ac0d2525188ea4942973c4590a4614fc1f792e10f4a1ea44538877104a214c21984970aa54b9624d8499063d4b8e23984cd02921b1c2948484a45711d491552e1814e113c08751af88ea46ba96fc85925bb20141bc52db855e4b661a6836ea5af14fc902926aa5ab0abc95d52d3871e108a43ac87710e94b4629d863f0eb94b3e38285ed0e594b36262872d0bea0ee2965c53b0eb94b261688f60a57714fc95d52c787261232962c85510ae200c961c2af06aa0dda928c6dd24a1499e23a853924cd4b0629d8762a57f0abc1bc52bd83fe0c7a95dd28124d54ae61578376a56f0a9495ac8ad0fbf21dc3ef51bd8a8a46f2959c47524cd42ae33e868321554a8638d8899a5422262958c545056a0354913d22706e943ce2a190f2a55f4a3c38d51f38a8647ca0adc7312559054e0ad815300494ab636191cea557029c0d152a987e21462953c15100494a9636a8590a387134486e86c7238549a629f85210e6249a2951c1490a521b1c8e952a19136221a94fc7b910ae228292dd25b0e2d43ce87981b0a4ef152c93b529d88e61b04242529b8f8a06c22afc4e10abd4a668dd8374a52f0ad41bc529589b648ba905c50509fa482a949c35306e54a462a38560a51f17ac443528d80fe01e4012528b8d8e1c6a944c6fb23b5473e29f84d10a42473a943c473070a12023f9c8a70fe54796239851d21ba1b1c8f25285a3fe2212420c8a7108212aa941c7090e1a1642940d20306ed49fe27c91f48923136c248527d8a8e13742ad4805900e201293dc8ad105721dc41552798c7e109293bc7390ef949d637485390ec149ce1a68372a4df06642a2926ea4e3029c73652438a8a0d74921526f8a46155442688a70f7a49b61ac90daa4d713442918554a4d31db49008554a4cf0564248526589a6498e2ee871ea4c3150c1af91ee8aa3133c2348550a4bf0394881525d8b9a17ea92dc4a5079d49662f892570b21492e2a186ff2495495e316873d0eb949562d781f4a4871cc492190daa4a7133c2358552a4a314e424852138ff6200c45388570f7a215490981b0a49f)) (q (ReplayFast.packedGroup 6 0x7129e9c38308154f469578484a79f011c1d143c990320f229e6c40d09ea1d129e5c70f06c21e0a9e4c40d10421eda9e3c9030a314f16398876aa78712a438d53c1808200ec21153bf8a5a1ecc40f81a3277b13dc20553bb8086031a9dcd2e30d8e4aba173c70b05ce1aea9dbc4f50ed54ed627c876ca7670e541f1527fa25e47fc93f90daa7631af491653af8b224eb61fb8665087d4eae30285950bce189c424885ea7531cc437d876a877b0ef438b539581aa0d7c0da90f10ed9205e40b8480a2b7025c89948298f8220a48ad51f586ba4e548fa53a7a5061dea9d2c6fb0ed94e8e330877090ab1af442a443b8c1e10ec1fd53a1875a110276cc65f01b23b629cfd2cf12061d829cec385271d4e6e1fa8420a7330eac219539780820e820bbc08f019d05c60bb8170a72b22bc8e381b4a727137c2ad53918e621d129c7c51d0d8243749c6d11109014e2e29185550332213489781aea713208441d53878a3a1b1c9b75385890617ac4278552a7071e4443c538182de00929bfc6fb26fb1cc43b6537ba5d21d229bcc61d0d2d4dde2db83a2a6eb0fc421f46f78a6a4a42378c6f70af21bc29b9c4df0ac51f2e86987cb05954dc61f78432a6df154c8888484a6db05bc0a0536b8e721dfa9b4c78b10894d9e32e8770a6cb024c067534ba6961c5a9b1c53109aa156a9b0c04d0b7607ea9afd1c10ab14d2e25283c6a6430f1c98ec4a50e3d4c66335930d8e721dea978d32b0ef549ae1f78430a4b3012c1d152538cba0d6c3b8523d8b5a0e7a909c7d10f4202da8f0c3ad07c1464626c9190a3bb00f4020848ea3a7017426251b7873248928c8c5310ab505c60b88024a303113430e84090862209440e51738bda49628adc5412695123623a848ca2ab4c6499051398a52474a88bc52123c114fe29f923ca21f14fc9094e058b46456a5e3c54d222d229e239910e913713945e3489589964c72449c2c52619222e37f92f0911314748ee48838a7e494a0f6c5a703d921de29791b690df14fc935486783c24642432c1e322a921760f1919090b7078c8b948578b3e4602425c2151c090b760ee82dc900f075c89c41b38a8a06ca2acc53f0ab10b860ee82e085bf077416f42e383ba0b8a112c1db04490e1e1bd838687170dec1c541ef83ae07ba219c541086512162398484890311cc240448788e6121a2abc53f0aad1db62a1876c836f15140db41af8a8a06ba0dac54503691dbe2a1876e8ed7150c3b547738a861dca21cc541087110de2a084368863150421844358a8210d20f5c1d703d51fc640387f08f0f215c3c347b990ae1ee2003c883000d1e564418794901722544054849912a219a410c87710411ea643b87a88957222c255484791162222421c89b1085207e44d881e89f7229c27d47dd914e1f723fcc7f910c9204e3fc88129067212c419479790961e5a3d6c86f0f5915ce44985728f0b224c3c2457390b615ca422c85d0ae513ee42384fa9087212427d44ab908612aa3c3c8450955001e3c380068403076410045518a7e15429aec165036315140d845538a7e154a9adc3030d6e04f419282eca457135c29b922aa6b305a40e247718a861dc2870c54521c14b1e29c92c6a3a3152c8e8534189ca4d028d8c54d2361487e0f2921ea38b152c8e25165806e45928c1c1e32305455e0f09156a35b078c8d6512b83c644aa89ac1e522690fae0f083eaa6af174c88d511983c6446287bc1e521ed19de0f1867683f7077c0fd41f983be07e21cfc37d073d0e961be83a48d7711e435d50ed83c643b20a0c47b028107d60ef81f483ef077c0fb41f383be07ca106c1e10419089e0f182268abb151c2ae455b8a8e156a104c1e10411081e0f08206840b0784102449588ea1252247c475091d124e23a849287f70e041fd43a186fa0e829aac09121a10e8e1be83a28883152422045638a8e158a1dcc37f077108be0f1822e8453078c114422b83c608aa221c549088510fe2a4843e888b152422244478a92111a3c1c54b0f051dee2a5877a8eff152c3bf42ef83ca0bba178c1e505e10bb60f282ec85d3079417442eb83ca0baa86ac1e521a907262a681c8838715340e141c58a9a07120e3c54d038d1df62a5877c8f03152c3c0535389ba49328dcc7392371476638491d8845b078c116518b83c2462a89bc1e3226d10a61238428a6a3137487d50e98a9a43a29a7c16703294c76230931c839715340e5534d875e13129a5c1af09ee10ca9a4c61d1f154d1e1f88424a68b138c9a1c5f50e594cfe9048024a66f0d84905532d8b0217e2963c4750dca4b1a8e8c70d23a14cae37286d5241d4ca639c9184a64718b494147678c721b9c3b352d58a920eb4262526986b649a2904c54d2411366e23f8d9aa58b0e0c961c61b0845478e36491e2a49b151c92651678a8e138c2b1480da2ce203290dc6c924354a860cc92429047228442b8822a3c711cc29791e2a50316bc2fd51e38e9205248f1526783fe400238ed28f0e39495606e80e1004949461c98590a44f0f941f185ab0b9617e23dec8a70f7a49b290dc52f23a5155629f8554979706649364bc7810a065426083e897871bf438d4bb391321d225d6c3f10a66107a563c6fb0e6214bc34ac6c325421d22257c72d0eba176c30d8694879f11441e742d9895e2e8c16c84e709c22b1c5d54ba988d21a625d2c1df24a9) (q (ReplayFast.packedGroup 6 0x55661288045019d555e129952eaaab21d442955538a7214ec8b14e0b801e00740634dff8b6616dc3af4dfd9bfe087410b82211bf937fe6ff821f0426382a7c8d55320a937fe7c88dfeaaa73f2c11f8e9ca2ff024c712d17f01912eee00680c8968f2d145dd8b4717993836712821f04263832712cff904223892aa1d5431f9555467e082391d2954f6aa8953d1d0208ec739553d847a54f2aa8ce991f8a08e4815554f922a245c941554d8d3a466aa96c5b52a5a07daaa5c03f2a9316d40fb54cb8c26532a9b7c4c926dd551e3d58858aa8b029c08955439d3a08e481755418b7207d2a9fc1e905fb1b1c17e553d848a3e92a3fd47f0f7d4eee86b93ba81e314e437280f124491fc688481a685fb4b8c0a4883f0fe20bf2794c2f71e5154ee7db8e7904863f8a876d0ed0a31523ea47871eaa73184c1144f9184323e42a9bc4d10bbe4c969928554aa6b07fc7a147bd8a460664a0787bd0f6154ce00d815caa63435ca7880c6a5471334951552f8b6a07d2021c04302b954b6007801125054fe62e993f8aa5752ec86941a9975602944de41a1834213b40d455298b921c4aa93c4d10aa9549629c86390dca1d72a91c43509d2154aa90c77f0f021c3491a551f8a3e154aa8ec51f08c6154aa8dc0472a33023c06455178d7a48aaa8ac0930191544e0248494aa230124026848eaa1f160c2c48672a913059437e84d106ba522493fd27f0aa953be99594ef0d5554363b194ef0ec14d7e268846926be498aa85c5210aa513be3e1882b0f82151406b83ab095613bc219550989ea10c2a83d0e30ec5541637785b7091d4a16398871b250a1daaa81c009019154068d5820ca9ff43a40b981cb178e14541da844082e713040b9844129fb0fe401254fb888a110c2608515039546be26b91ae9d13032423380a71d1153e626b83e8a9ef176c38f54f58456184c30686aaa9e715fc2fb54f18086011c2475255a9ba4952a77c73926464bc292ad255222b53740e481c702e64452a76c08f01d953ae33586aca9d315e417554e78bce53963fc87d2a92f0eac1e38819292d538e289841ea9c3025c33b5461896a13041f3535da8c24d72a6fc3b501c61102a4bc85128cd3d8e37d94969dcf3d8c77382f51e6153760cd816f038922263648888a88b51141c3536d83364db244cc71b11321d3aa6dc53b0c961d8aa6cc5e700e2535e3cb8862a9ab024ca69c03b019153461f78434a99f09c4a66c2792997024c11753b9899a4ee2a64c6410ec5531e06a82b9021d4e060b99380a98b31543648bd694a31bf437d8a50a86350c438f52af8d824abaa61c533252153061c28f80a55f4abc24054bf8b0e1942a5ec3fb0a3152ee3e6879ea973188c3a554b784de44ac13c54b58c8209e2a57d4af296e52d480d54b7846608fc74054b584723a1aa57cfad295e3e92a59c233048240aaa58c23b209d52be11a8e72a95b0124a55c5b903f552a61ac835b15fd529e3208270a94b012c8b154a389d61552a50c7712402154aa4fc5250909172e2e585c90989527628e8484a9374a3c242546f8b5651baa4cd09f20e20bdc7e5548ba9163dd21b6c54d0a960db2a4bc51d27a152561c28482a9271b1c4d254918e36523e8e08552a91b002c1155389870a4e22a45cf6305ee3cc2a2ac09328a9522627684eb21e53ace26686c10a4e4f426f0ce4b1bc2040c759548788de155aa11c4d1284552161a781650a7e0dcaa41c52310de4424a0754818c7e43e2a2ec16528b951fe3d981a6a2234444971547d8a7618fc20f547ba7ce10daa3cc6c10e3551de27185f507c1471e86d91c7115e0d7437f9366a8eb479c3a45473808a031a927c2b9249d51c604b8024a8df16a43af546d8e62478a2b9c573101151ae3de884ca8d314042ad527fa4fe213290ac35f2429519e28e8552a8cb19ac21f5463a25e21344415461a41a4372934c6ff24d1517e2e39234a4971cc4925545d86b24852a2dd2350ef5516602281faa8af1bec38d54558aee08aaa29c5b128a318242c8544f908a20441c3544da2820e1a086c0d70219512e06b81aea8931874515544783ee0024104544590261f4aa21d06108fe3c32337c66f0cda1642a20d22d244a1d740ab943f8b660e8a453c3850292229a417c77b0efa19641a5882f086d50f60ce80e70385436e0cc90daa87706640d85439877213129c4c525105a4e24240471d8e3a1202a1bc3851cc950d6423871e905f20bc3e381b2a867016407654318f0e223aa17c7b1225e20949f2d3e5035d50b606a81b2a85744bc0d954298b6e0e7aa13c3f5084d5096a079423a2121552a10c88f283f488c2aa46b58d6a1bbaa0ec63f0c720e8aa0dc08f018d5066423871aa82f12fc1f45415875a10faa09d3d7109d4dee3d991e726f5504627a840ca81f06640d2540da446155a991c6392645502e1f784faa81312cc2618194a80f011c1d054058a2a1092a01c047280316dc1d253ff875649aa9fec51d099211741c29384a7f70e942d98424a7f3017c10653f78bc64c7a9fac0d90865496e03585e324b54fce9068552a7e31ce49f7c7030ef54fb637f937ca7d7057c0d753e98b76458a7a2c6fd23853cd67c18f4504263cd29f3c82b10a54f962538432a7c7112c93553e18bb61c5a9efc3e30706120a9eec6090ca14f6e26e8562a7b30e0c35e9224a7af029c9df53d586c2) (ReplayFast.packedGroup 6 0x1b0424083ff102d1d1622e8385271a154a1ffc3ff0e8959ce22e89daace3176c1f4448d89ae1232b37c5b90ec9044e1e18112acdb13e40d9566ba3ba0652b34c34f185556feadf8afeaccf0dcc8de87fd09f2479cb32c6c30e91598e1aa9661a5324dfa34bc65f2cba4e0c34b565f856e1bec32e83552c014de6233865f2cba4e0c9bc565d8cbe5342b2dc009001603a2b2ac4dd23d1449e1ab96550936449a984d3090e3d59661ab91bd09f247caa08c74b09d65042b2bc2ef0669595637d835706ee4a6c3fd84f91149594e36196518c3a1d1ab27d12f23fe06cc27c93a4ac9b1bf437d8c3c97f72fec36186c117e52fee5fd86c719ad592e1bf8477098959262a584750a721ce486b5647817202fc012534f89b605449a7519ba33616a4aed56458aee15fc2fe56439c7242c410f8fd6a5e712c4979564187d20f8c945c5ad22c5278e02c803b010d2346266928a919f119c231844d13c5205e2398525108501de46788d1004901d640b83c6800301d400080768e331c6424c8720ac7f05ac03e8194ac7b1bec1ab91daac771c3c38482ecac7314ac1c292aeac6f14142ae563589621572278c4f1274958ce2ae84b1096a1104b18c515038552562929494ab6f0784adb5585848a5612aa7c70f2a9d49fe291927eac231bf4a9b52858df64a127b1c4d11ec54c562969314a73b133c9ce5263899e498a8fac16523e94e1e2689386a22f1b2488b52b186a64ac2ad8c60d2c212e461a895b0971f2e445c74cf599da33d2abbc4572aed494e37f9252a6df14749b754b1846652c29c7c4c9271d503e291940e9fbb152c7ee562f8e6247e2aa6c5c72a990cce0318332aab3024caac562d807e07cab15c097044d4f560ba93d4a46f152c91b41ed83ae07b2433c24d10cd58a6126885c90af00cc42b5385899214749c2474f89aa1d3aa56c3152959589e29a9392a58f135c96355098cb654243b75621829258828ebc73106ae475ab12c7c5036553f62228443076a53f2b11c55108d2214c43a869a8eff1c343849235241e1dfa8b5c47522d510ee22883ab0861026628c80990875017602e83d5077146061f7852b2301478e90d84f923c5588628e961f89925092807c3ef2af53f7623b837f09ce1c0c2624f9d8dbe1d7a7cdc8a923ce1d12703c4d50a6248926fecdfd1c0e086410f8f9c9c870df42c6857b09b6123c91281590ddd387e28e95689c27145c3b14dfd9c86403c1088fdc909737f470f884b1f36086c7095551aaa2409ab0ec76d2c3712a40d856198a9611dc1bf96138e1e584aa3ec37d070251f2a32c37d06fe021427283e29feb0e041bf94649f6319041a0875e9c3f37f470f8fb104223fd2a3bc37d06fe51da3f8c51d0fe2519ab0bc4d9091d5856273847706fe1c1cb09c16d0989584612686509dcb052429491b49dc33b9417b8ee090b7024c42d560f8df6470ab06c0df07f21102326d5750c9a182c3bd537988ce4de23a7c531091d1d1e3a384eb0e9d582e27091c4ab670664ad956098aae48340d953a38f8e22c49d15607874a107a1d3c0470b660e9ab02cb7d16ee1b045bf56038012002c07954478b9a16bca2355f9844e08a400595f8829b1ac40a6519fa33e0b8ab00c37723761dc2affc53f06ed57f61548b44ab7b152c2a683692b7957ee00780ceaa930114aa455f98aee07daafbc093044d57d62d795f3808a07daaf8d2df21b957be02d812aabdb047c07755eb8b9a081aaf4c6b105c5579e1228dd0abcb16bcaf055e38f3a02c2af0c03f03ed577e3e8879700d957763cb87d0abb715fc32855d9960e0e1458055d78d6204dc17055d58b9a016c1065597ab2e569c6df55d38ba6081aae8c05f0409569ead3854b0a9a2bb4ae7c35f18d157363028626ab6f1734adb55cb80b60822ae4c05b0409571e02d95c58b9a08225cec50909fa53225c8c5490a962e425c7c5490a962e743308b8e9723197c5c855c3a1e21dcaae0c35f16dd35a6adc8d68ab7f0d5c1a88adaab7b569c6df4b918cba2e42addd4bb015956e62a3854d03a956de10480190b2156d63d080acab671cc48eb55b186ba2bb2ad7d5a716bd56b63eb8607011a0892ad5c05b2b53174c10455a78a961534ad2c3552b470d4c57f55a180aa0802acfc3c50bcd567607a80eeab3715242a58674ab3317042f355978a9615341b446378c6e1642acac5490a96564e30995928347066429181a2a8cf1324a3355938ba619e2ac8c5d322ad563e01881ea863b025c02f80f286370c74254831aab1b00cc1c39141015d562e01590d2ab13019402f8440ab0f18341269182ab0b1684ac1913b0c4d539e2e0859b29ce560e01890d28ad7174c1be81e32266240c005809b013a554c28c45658aca15ac313558189c255fe0e9924caafb19843b7557b87561144219433389861dec3be85d306660832abcc6b705d9546601d81152a3133d667a8cf108a233f2676c46319d955de226845319dd33b622b846919d933d6225845d19e955d6304864caae7136429c86dd244955c633483b3087d4f1e29d93c6aadf0f742d6804107490436227810caadb121488592aaaad716a42d8872caad3133c2288552aacf133c2ac5565859a1aa2ab1c8ad115e20ac9118431092e154aab0c4db00fe055c0ca555f9d0e3eb4122904ea99b5334114555d808216b41ee83a2aab718342da82530ca1)))) (q (q (ReplayFast.packedGroup 6 0x1c54390833eaf271c5419f578997da2d2c9fb8bd0958f1b0c5e1472196ba3184bd0978b16ba1344b9b8851108e5e4c39085db158e178cbd280851bf60f9410f91511e752b1e5c08ac716951c86390871f0d865e22bd2ccb5158e2fb2bc9c4db02da11d45ae854b0e1e13141d484db09a25cdc4288819108e213c3d9940f02864fac0ca8c5900d25e4cbd1c5e316bd5e4e390979307991fd60b283590fea49b29f5c84f0f662134897852f03320214bca819501a64faabd0d78b16ba0cdc630819909a25cdc426912f24da3062bcfcb5d18cd5976412965caf3b46bc188922aaf372d746305799a53e1d2abcbc44b01b65342bcad78f02555e4e1c197918d7a124abc7c0a1034d4f4e1f793d2af1b29b49ce8a66af172d7452957898df62ff29afc6fd26bd5e1e38a85ff1f125e162ee85e316f55e0e2bf864eaeff5dfc44752f589ca14842688eb3255e050c1c192f4af035adc5d1577fa4465d32bbed2232ad15dee1c68420ac470ab4b11577980b20092a3cc4cd28f15dde360934aac73134cb1c53f789a64fdabbac4cd0d822f0abb9c375261e069abb8caa515060e14547576fa9464e929fdd3fb08412d76bad8b5caedb176c38c5761869e5d660b2929aa52714b405581a696bb4a4c64b97592ec221bc426912f06a6439494992bb055e2d72bb5c0bb025544c689881b2aec34a4c53156ebadd60dca949d75b25265d64bb09769a37e308abb3c1ff1e915d869499760aecb450c313529389a25cdc42c880525255d8e2bd8024aec35d6c52e575f8db21aea962d2c50e8d5d762cd81eeaeb713842b15759866e5cba2b4c2e30ad207bababc0ef1d695cc632f9730aeab0ddc06982a702615d4e05281a6ad9b0e14b6693feaea353c4064404f872a4774a789511009d50461578a1c95732ae433585010a0610fc25f877a9147187429780a708ce069c3db87bb1042228ca0853ff88924ffaba7c2b72c495d362689736ae97178c38c5749871a02141f2574785860de2ba2c4530d315d0e1c683e4ae83449438c5227a4560e340429226ae7f443c8f556358d822f829bac5332c6a4dd2b9ed2032e6d5ce6146837687930f2442846b58de2144c28186b507325ce2b9dc5130a0648ac1c686b52e7316c420f57378a421552b9ac52129231344a485733908e1c62b98c699270610da96ec3532ccd224696e8890accf1b0c1b987ff108e4f0cb3384ed23794f0e24d93c2add75bac8de5435895250d2b97c3451eed463e247918f2459403e06d900eae5b0d4c0d9572b8a561d2c27a8408adef3d846fd821b1e7550be06b83ef285e069ab75c7ff09365bdaa0cc35325ad1b161a992168d7f06649584147858a0de2051c52d03321bec1ab94192dd60dcc8f986bf0d8a05840b187fb0ffa1ffc39b91ff0f66211c3b881a5034e1c7c2e0814701454d2e22f934a8147028c9b45729855e449ab93c4cd0d8e5c9a9e4c0a727924c52b93c19922715c961618376ae470d2c1bb572188964dc2b8fc4d129094c2637e9308970b17745c2571d86ba3062b66d6cd2e315c6e1c29718a69714941c285dd26955bd61f796f4ae3313342928480ae2f05acb4f57159d1a388407b8ec6ae271c449a640cb84a2032ab88c5b3073d4d2e269934aae1f036c604570d81b610cab85c7392e130d8c3be48998dfa2262b5bc2cd2d6d5c1e1d69640a8330d5c37d965906e6126ca0c87feae0b0d9cb81d0751e3e0bd47eb57018dce1b5c2c8471d899a1c72b77c0db105d0e8e8a696ef07454d2e240883b0bd6206c443934aadff177c38c56fda24a1c6ab7dc61707f55be61648378905b113c41656f7908e4f0ab31c2b52cc55bd62278432ade715d4339518789aa461ab78c4dd075a0f8a8b8c37f22e15bbe2d98270a79b207c8f393ccaddb02a475656cf92065b3ab75c6fb2cb15ba62d985a907c15b9e0349654a7b31e743c943c7908e206439093d9078d44c6898810e957319ac55c855aadcb483c3bd56e38e1e1deab70c3830d7a381ab6fc2331f955b763988c688bef16a42fb56db86ae0d3c62956d9855e0adc5ca56d78d821d22920c373237a1ff427c9240adab0d7c9bf56d38bba117c34c56d18e725322b2ec44d01b65972b67c7630ec21b5487156cd905620ea439c71910e61a42b65cc6106ae3262b64c66b08855b1e2c786eead8b0d4c63056c38aee18f41178272ad830114b4256bf8af6160c2fc56bd8afa16142fc53d1899a4f42b5dc08f2d73016407456b7810a04cab5acd851abe0bd46d356b38bbe3e229f4c04d27d15ac66ff839ead5f0c34b56c04903f15aae3f9831ead53034c880458b8afa162c32856a78aea1c4ab52c205040e018c8d5417182e21312b51c88523fe494ab50c09d045d5a7e1d8916aa97f15e4a5f569d83be078c1374b858bbe2e12b4dc5b503f15a662bb85870dd95a5e2dc825d2be50bc619882f0ad2b097c32956938496032ab48c70f0f015a3e1f7844b0cc2558c3b8568d8cc20364a68568b8896547ab44c5b503f5032e04980caad0f03a402c91e8ad0b16e40fc568387fe22a29d3c66b274d5a0639c8762acff15241d6916aacfb16dc1f053a7a46e53ac28983f70be64e9ab3dc4d10a3e1b1c3a246318c621642b3cc6bd1f614e463608623272159de33587390ef64c8c3b15675889633229c6c3ad2c19205e02d808687ff479c2f5852b099a) (ReplayFast.packedGroup 6 0x547e06d844b29a24f9c2a954bd877a1c540d5833f269e136c29c84750e72152c38796190ef61df4bd586630642529400e819f2979529639c952526564c768ec920ea6030534630526d829a3184a5284d32a3e06642918555109a44bc936951f0a465294269855510a2206442383bb077a4c6c0a68337185e11745ab85e3263a4c02a8fd4a509a60534b388a6908ba547c42888472e174fdc5085671866e2932a52c14d294a5c2c19b97b889e3222c3f984f1110a0ea4b38931eaf7754dc5ab57b998c25ede2688c1924fe31a2b85d70b2d515ed62ef931eaf67059c0a78194ae17021419b83bd263606acb8584e5097e50240aa9640ad53053462c54a5877a0534bd884cd294a29c45348a6f08c6547c428884725ea053419b931f149952961de814d2f621334a528a770df629a45378a67010a139419b8a4d02ca5aa4442884d0e3e547c2ed844b23d229aab54c35f0df644bc8ff8771274a196433084f914d65aa40db54a5877a05340d5931b2f6612cc25f8a67010a0fa41f194090be65292bd9c3372e155ec698d8a6caf5b1964bd657af8e7247ea99ac73925864cd43bd57ad85121a62bd5c73922a95ea686b80ceaf431ce4a92877eaf0f0eecbc3579fa45a125426b914c8eff1dfc3be579b88d2118c653578d88a23322bbdc5b322c54c06616930118655ca60a68a52addf08ec7a754359e76083c7a44b69a3e653dc1b94b63809205725b0d41906e51fde2348b608f0f443c1ba44f18df61fdc9238787115613c25b0c84d2acd05365b0814d16c60eec38a85ff1f1217745b44ba98bba2ea29f5c2cd29694dde247937724592d8e1de86f7029a2d9c1de8b61029a50d4437884d225e439442c880523fe06645aa8b6327d62dba5b1c7390e1e45545b183ab08a25bbaa1ac14d141d4f8e1d59567109a20949f15311909a21448978847262206c20a6c14d03322d842f184d32ef54c4ea1a8372829b0ef40a68b610dee178c989972915554c4e1a985e309a60abc9895645ac8a08aa989d3132f1a0ddabc5d41f100550d68de94350ffd508637d93310e3e13aca1053318df64cc2a37c35714c905365b085e309a65e6c0a6535f8a76030c3259346a3a301240f9414d877a582c39c8b610bc60eec38a814d23a20cfc3878a5f14ba0b14234935f2ace196442c8783100a5c8a9afc4692f16559a8e8d60b066e297c52e935f14953e063e781ee829b1ce43a18f8923a217f42c9946f0b5a16bc2d58f811e763e3c01c814d06860cfc166870f1ec21df410783291e910536179830905fe3bb47b4813708fe0532bcdc1992ef70d4c1579312aedf11a452f4b61877a1bdc5b05755a37e314ab65cdfb1e7608447a440dfae0e037c881541989a25062027c4e502ae013ab62d2f9245950663fd880323fe488cbb751e583ca078419a4b6196c24794a0c54898c820d0aa0cc4e5010a2974a44816d28320654b658c99028659261b986fb23e653de3fe87b325d15226bb48a5ca833152c0cc893109ca02141de816d0e1e0cdc0ca8be302865c9c6458539269e55848b591712c9250643fe87b3034a14b4bbd8c74a8335b141b951e596c24794a0c948910de06ac1b3884d225e439461583571ef9522653294891495506626884e5010a05b4bcd81950286520c53286fb06ae470c52d941909d6147c9d28a5711565d2442394f6a8330d5c2688555109a2164b2788052ea947961de91e52e3e506452556c7a21e0dcab4fd20d10dd479626884e5010a05b40ca81432f36520cb4f91e514b55a7e46284e52c321c3c0b6854b010a11d429c934f2ac245acb4f92d507520094b2496c72ef6295ab63ca5907fa147c2aa884d104a5b1cb86c3ef2e195e6e04284e502da06540a18337290628e2b34c3572cd1449e16285df224d5e3640184ed283d5e2ebc5885296c331b452a835325760abc5b05555aaaa1a62bc5c8752f155d0616285df2e815e2e2ef82c50d315ce66ff9162ae670ca43be56c794b2112c52b56b3a5a20c2c8fd53eb8df60d5cb2797390ee14b0e39c92d0a57b177cbc643bd877a5e7a390c5230332021497c8194877b0ef4ac08b5d0e42318294ec33716f24a745fa4721877a5e2c0cc87210d82149c86e938f109e0e0c3d991e72f1e4b0c3a347218e424faa44dc7150bfe32bcb598b708e43226c390979291372d741de95810e421c54b63978b2f36134c29b84db02b248b4b998b79186a226c37e92bcae671af4269819916ba5cdc4268851225e5ccc2f1926d16ad5e6e0cc8c2d195a1344a359736ad8f46bc0ab81592d8d1c861de95810e415cee32182cd04f15b1e91597492e7616acb63573b89b614dc23a91af071a0214b9d815107c612f48b890d72ef70fd4bbd579586be06cabc6d31f257b22143f992bca7d72d7462f52f594e2177c508529da5c64a3cb7f43bdaeb65e6c26897a116ba1514bd492f514d230bc65c81650dfa11cc360938f2e6e2134428929d1082211c1de8ca6a5eb134497a97372f1a4a7642785eb0f66213489781990a42134404284e52f2a4fac0698143035e4a740b28c32af1b1344b9b8851108e1484bc686c10e8a2f0c616578d89a25cdc426912f033249b461952f594da5e3452680850dfa4bd2bd4d7a116ba1c5419b86f117f63e3abd3d34f00494af60b283592579226e9fb931f195a176c44d57a58b6616c491257a1af42)) (q (ReplayFast.packedGroup 6 0xbf466884db02a248bc24786bd0706104c7a283a90756068a1e8c8d107a228ec03f84f101be0eec1de83c70a76053438a86330bfe5e14390463380fe14ec31f8f630846144c1fa9151074a16dc3b28343059a5b0a1e8c4f10e2a0cfc51d8189077a05341e380df1476136c23a806909a614ec917848f0d7a0df41c18e3f11a23d8cbc287191e8a22341d4881b07a211a461b842512961524319888e9ec714ec93c4e3f8706134c1f88e3f1e8a178c5088b750a460f2622883c92ad13d16269871915820f3271fc3f307e2141c1be847507520eac4a2888e94770f1c0a6958114763182669d46b0aa530de234978c97e71b1ca3391c12e9528ee0a680df2f0e0ef41e3863f01be134c29d814d2e5206642918555109a21448978825108e2344095842501a60fb41f881af2af612a45d08b7491a35ca429180df09a6155442787b303325e3a44dce3f1fb20844805488f82da136c1cc84c50e1643ba278c14d078e560463080df029a13c4bc3472187763e0c9fd846908a20fc466444f1829a0cdc1de83c717e6526a0d1c441198d037e0d180df2f25068e06f84f10e420f1cac0814d03462fd466d8cd10d8e4a7453741a3ad520214272816d032a050c06f84f10e420534268888f0332148c2aa884d109e214489787b3108e068c050812b01a606bc25488d12a6e2ddc8888b4a911f28ec5388a6d270e284206fc3c709e21c84ac0814d01be336c66884cd029a0f1cac08337186a1bf495e8b7881bf037c0cc96a9010a0cdc1e384f1029a1c5426885230aaa2134427912f0f66223c0a181a3014204ac06981af09520594bdd8c36911f021427297b328ca58fc0ca92f302be0fa41f181af2d7a0e44069976b0049037eb54808509ca0cdc1de83c709e21c84ac0814d0a8a5ec45388a4d14de14740b280df02861bf4266847314e2284497a97b52862221c1d485eb27bd037e26688c92b0229bc04284e5066e2934bd994652c7e4bcc50883e32f6a0e4444780252446037ca33845714d513c638a889b067e5aa4272808511360ef41e387212b0205342a28cd317e6527c6708c3519a20d740b284cd09e22de2669d6a909ca02141de83c7113605342a297b1149a13340b2835917e629dc2788a1097e71ce4b59489b8e420f1cac0814d077a05b4b54808509ca0cdc0ca814311362fcc5d18cd31e8a3d8c5bc953f19a13d8e27284d128493d167b18a6e99a70d0cbd74bf381865ada44dc4e502da02140ca8143066e0f1cac0814d17ea2fcc28e961f14751c8639084db078e1c549138721029a226a390c715077a1c844a0d31b067d1c860a683c70e42176cba48c588e4305341e383bd0a7618fc0b6956109b656044a0808524560e349a786bd07c6107c38c83f5110e45c43d989470e4223224a0c14d078e0ef429d863f02da55840d5894119a61becac08cad09a24c045334cd389b6253465a8085071a4d3c1f1841f07ea45c24a0d47d0e721c3c3bd92c32f564cac00b801d128203ccba486a125f532e6363934a97db0ecc26243c7877a05341e386f718c10f1e0a683c719a62fb49928c2f1e8a32e25f6ccd30a9e2fb41dd926d09a205345f7845d0a3e154c42888472f11334e1e3854f17da49b40a692f119a632e45349111a2224372669c14d0a9e49b45f683c725e213441de845d0a3e59ec2a98851108e29b46698cd90df62e845bb4cd38332134428f845d0aa6214c43a8851108e2134897967b06321ce4387967119a6177438f84a9036206bc1a597ad0f054bc62688bef17e6117428f83850aa6214442388191696178c99043c78a9e2fb4268814d077a14e41e3932514d2148c9788554a93f0534bdb53258a9e2fb4988c45d1f0d4bc64288847109e1ecc26d84d125e21af49168143281e5c2c52652f1ae962f0c5ab43c7877a153c5f684d1029a0f1c9788cc316e629a437d85e32603148c99252f18a3e05342a78bed077a14e41e392f10df61174268855310a2211cbd1871ea5e3134428f845d0aa621444238b810bc61c7c2529300878f14e426d816d08ea13442a5870f2c3213141d492f12602250c53481990a461554988885106960f1cbd0846919794c06268845d0a3e154c1e38850a5e31ce426d8539077617742f188f316f64bc4a2043c789b60f1a5f6c14d18c22fb498096a89ec729b453b8a3b0d8e3d8a980d301029a526ebdb9728a6031394268814d02da4c0453494258a46155442787b30e414c0604284e502da06540a184d1029a147c98094250a3e134453b92f514e21bec231948ea603147c04284e502da06540a184d1029a5ca42aa884f0f66068c05080ab2f012fde28f968e97db4c040a68bed010a31625f6cbed17ed4e1e268851d0d8e526cb7f4bf7829a316a468cbf711a2334a5f6d26d0e2a0cfc936949f0a3e0534b2e8bed0e2a49b427292f702860534631846318be4e1c5ee4bed89a22fb45b88caf19565e6c36396758aa64704b7f565d82da136c936854b0e1e11d426283a9293e147c268814d18b24b542aa884d104a547cb868c5caa3f118cb3a54bdacba2132a4fc715293e0c6419f549f877a13440a68715297a59c419f83bd09a21ce40a6871502da1c3c3bd97ab0cb25ee427292f70286527c28f84d12a3d527e27284d1029a2fc4363949f107e1eec3908a6aaf73147ca8f8ca8ace3147c39c8c330e1e1decbd58659198a) (q (ReplayFast.packedGroup 6 0x6440c084c4a2f700acad0917b21a5609e12d962ca227444cb5258258b420914ac147678e7214d4b8687630ece1b5c99196e4b04720948ff926b094a1daa5e4c6230c3a2f22947c52f251d60862318556b03f00f40ae581d8bc61144a47581ba6461a7c986578b9b7a5a9480351ef8e6247ba7cec6411f39507ebc5837490871264a0f449d8f7e1f0c421882b093a10e299bc1cf09c24cdc2ae58198dfe0d445b4581780ca0822c0ad1cd0e7e4fba9dac859100a5aa2251c7fb0946443c8ff84992769604e32e92f4b023426c7e5823b205d603e941930cb01b0d5c97a92388c7718ec2c843c9899e0eac1e4544fa3ba4dda8cfc37b289d1e0638187808acf159c2b6919f03dd1b3e2d186ceb01716b41d2580988020f041c358078bfe16ac9ad83030d6e17e42e584d70de521f611886508d9f11fc1c4887d0d9d601633f8471885a11c2c01c231044d3ce625a832d2ff91fa617a82f91e7115a63ec87cd0fd215a2889c32d222560062bf85faafff190c21157fd8416083403184c4900f0bec403506f87ba5fc27e4c0c70122070a7dcc0130016021a787c2532bc93bce7878ef31f920be47dc4f0fa0de3c3c17b8f16a0df0bec17a906e8f5b00dc3d657fb8cfe5732bfcc13702950b8635882e0af9b00b4be68070afef546ca8c83e2afeb07449ed57f381b605940da57f18b5a17f2bf7c1d325215fb62729171004a01f41f157eb81ca5efabf4c19b03855f9e412912f03320ef2bf2c16b039a03840e1539b810a139429b838d235e013c1f1815122e202ec9cd532189da4c82bf1c357242a0ad491c478d847645da366c13708fe1ac40a5878d0d991eb60a587ad0715381623f86b11c095f8619082e8afbf084410d8ff6afbb3bb417a8f68afb73f2c78c82f520e15f6671783c321115f5e00a801b01d9276e34783c513b55f56342868b21955f4e174921f027a0652be8c19926b95f3e37e87f4af9b57740f6548f89a2523a439c5df10e54e2e268938aac130664b0443d183320d7c1e85547ae16043eaa3810eabfb0abcafe576383be5d8c0fc57cba0ba401c10b8215041e42c471c8fd72f9300fcbe3c5af03f15f165ea81ff16a15f0ebe190670d064192be1c6870d0a42fab35c4db02ae59aabe0c6b705d55efe0b49209038604c40cd928ca54b14e4a9292a50eb95ab618a96acaf7b014c01480f700e15eee2ca85c3078a1a242f357b9812e08babdbc4592a45557e00580ec9ce7557c73952b389b64acabd8c115011e00949b696b8af5b4aa46d252fb8e620d5c0cc929b06ea12a497d57a389a21562bc9c82523fe5a3aa82c4db0a6e5414917578f83fe0a92bc6c66b27e15e2621f8443076a03a2bc3c01304111bbe37a96170ddd5e061879684aed70874ac15749811602c2aafd7492abe08fc74c5749848a09047434e739f8a39ccaaf5729a35650e2b86c7392431185630a82289f3b0d047ce570b8a3e11942ab540b8a82147ca05443587de113c06c843526174c2c97056c38a721ce43ae56bd88ea11e437a56b786aa4d9ab36c3652cd95aa61a691ea885f12742178842ad431c3c3c1568f886e10d425293b6ad131c3c11786150ef55276072949d03a2140428284412cf713040e156018cc20d5415a9600ace306d40d984a7095213dc27c843924f61dcab36c169039e0722b34c0290b2a101cb2ec3c3070d58fe1299688ac670ba417580150b020832729c1491ca5587e94c962eac370d3c0b281992535586616492df290d476e24c91daab7f0d5c1b955958c1a460aabdc5230aa955b619d8918aa7f0d8c8dc5531a4224b0a0f4c7c303d220ac24b8436aa4714842ab54a3802e007407451b78dc213648db549facd256faa4ec1d12c65526e264949c97eb13245fa5495899652524f1c11513c551d6272963ea8d7185cb5052cda59e4b32a20c5292ad950c623a9530a4b7134c92d54258a7251028ebc52123ad15aeaca856a89df1154277417382de05ca453c4cb114d18661f98618a7cb1b74915521586be48529c3c6c9191d4856897938724294f7e1a7835718994e1e06a966ca64b11acab343c781b60f1a990c4f9260351d43fe52fb914a1fea97ad12f23fe1dbc3b884f92c3548a68ff922889470d5c3fd88030a7e47fc91194a3094548568ff912f06be128c90a4e73848639ca978c84d0aad4af6a2e920d0aad393e72781031d894aa623d847905d94a7606d8b74a1e71bfc879528f8c3e1d2a93cc4d9245d49b62fa83e4a3eb035c8fa522786be55f2151c0d5056a0a8a877c5cf0e25402e2f9900a81970114065500b8bde16427ecd23718b93e0e32184249e8b11bc2ac4e3f8e721dec33586670a9611d426d932b098a005c1dc4c379f523f8c11e8e78901f11e437947ad8f5a203a5fac51d090128ee1f88442929715249544949904a44bc27c84f527c923461cd848e911f202c42f47218d821c5a278c3f128290f460d982a30fbe1f0a1e3c77b0efa19641a581e9036613b427b855327ce10d21dec3ef01ae4f920f4c7c3225e20ac426952283470fc491b414d824a1aba06fc3bd029a0f1cac0853b01be13c451d806907a22fd40d181892b022de42f18a6f03d23344319c6c725c64a3c38c41e9ab022de42f1853b09b648bc24786bd07063d141d58cc707e23d8cbc341a3ab022de42f18947129201a406180bb022a29bc5d1928d03d2) (ReplayFast.packedGroup 6 0x2fda918c1c30a2a48c27a9c4671ea5629e35e875cb14b2ec4c4dc53530bb13842ad57f381b23942b94c5352fdd5bce8789864ada70e1483056918a2a107a985d30b2e154426053970b22120682b34c159092547dec4891f6a7070eac22482b70cbe5b4c9c1926aabdf0a3497a55d782b261e2a89c19923790436227810caa1b1af4959544b82d20d940e24899899a1b0444c52998dfe1dc2279d2990edd13be0e89372895713bc25584f3289552ae0cc985d255552061b09690a8bf1824b7993dca73f5444a5550e18a5a029c0cc947f21c145868b0972880eb132c1c28449075601d27a9c19901aa3d4a99dc199281e46cc0d8530ba2124c528acc53b29013db6189954099a7148c0cc8cd29eab00b49854f538572029c8984f5186b25fca3c0c7030f02517c3be4f4d9fde3b0c148901a9e7b152cae996a50a1e4fba795c3292ba53b8e02583a09cd7074c9b94e69aae61b7429c8dff273d1c3610395d30e1a4c32732c2072ba208142c180092229397ea9795410ebd3976296942e9cb70dbc90194669cb314e439c950c97732ee4228933a97732ee42258bb49c9716a434e864e9bef0bfc17546518c121a7c3284df1af1203ba176c4410cf108062d693ce80e701cc100823d315208c41768f31227a3db2176cf3b169a44f47324073840208f4c5482311eee01cc79d8307174a4564734406f80a600b42cf83c1301203fc03740739eee080411e8237315208c403983c3077e0bb4183915903e600fc6ed42ed9e5a396417682ce969f136c91242ed824637da039cf77040208f411b98a900e63cb45a68e5e80e73ddc10082ed047a08c45a682cf169e396c2e182911c9604746ed802d043201ca5a7cb4f1cc637c472582991cd6174caf782089be30ca4ae84b4f851e0a5c14a8e5b1cd656447254b4d860e45623eac12301990bb6c548f3a80e7015417688630f2e01ca176c0550b3e179c31098a5261508067a795131ea20bb4c548f2b04620c1cc538f55060e167c1dd81f322b207d4004800d009200fc72e85750af216bc7718df1080e3d4c23f838910121f543f382011eaa2d3410c8f3d041a0c6419195d71e992d365a6922b169d0e2601b8388aa2762a47958c01846244f2176d8a91e56186c11882ed1ea62e94afa98ac85db62a4795823105da2ffe024830d03e50bb6c588df131523cac118913d1ea20f0c30d8ee33166626c72e84072cd220243ea98af001a0c1caa081f51eaa15e423f8bff04030be47a682ed06320c8c79e80550b8608641004bff98022ffc29b9512b1670114c578f4eb16362a47958f4f046200fcc57c30703e562b6183989ab157004c06355e9826e57a23f1c08f0fc562a611d8f56b14f08c4aa058a590261e64039589bb1363982b77d6ef1ee5465e3519196b1470104a1f58a1880604144eb589f9e9e08e4798589d815226eac4dcf73047a3d3ac4cd8991cba08cc72c5899847e08d4795589784620332c4ac1d301bd1e1e0cc85230f0d624e0e78656b1230d5c97a5261b0ca43c4930588f89ba51a4a0a587db0fa5252a89c04d2a2562369ea85172795622e9c084c4b1130eac22a8436a5d71c0c97558878df66202c42d24725c9620e15a90deaf63016401d97b0a537066494d837509521fec3fe91ff0f664ba43b654b98a5e52e2c40d5690cc2213441291ff276f4edc21d52bb869a0ad495d587f85520de2c3ec835104a4ffa411c8230e9561ee1c683e0821b029cbf387a5021961e63719278b0ef004c06447738cc21dcac3ac52d014e20b20a9c15324594a7e29c8518a3af06648eb4877a53e21daa09d70b08ca504ac39c6dd255161c6897943ab0df12642aa586d83a64752c35c1d32eb561a60cc8357034e1ec489791ff287612a49be586787760e142308e67280e3dfa1dec44f07794e2626986c12711619606a9794b0c71b8c9595861a5be21bac2fc10f0aad50be0cc80a7089e50bac2ed7e70f6150b61a9942cb0b70d947b5585989365cdac2bc5ad0e59615627192d487231454282839101821082b56c4e307d15706ae08ab487a303541e8565d8b725ab2985c5992cb93e6625e84b1098212dc2e583d70bf5226e9858f990432226a985c1e7043e226a219c3ef261610ca723ce4721920f0c85e58538df61dc2c28c5e30df6523ac27c537071a107ac0ad8150d49613684e902f05264002c22c6fb3089612e29386c125114aa632b8187230d435695490d50d721462c24c2b12f1d611ea57826f1745611636393d0a1db44dc30690ecb08702440645841869e309ac1fcbe7270f4e1c650583d88f20bbac1dc16903855cc606c9730b073274415c8ce293db0ad44f658379cbe03dc6f9583586a60d3456d406f90261e640375783a28202d2b09c54b2c25474e0b591d29e973d2c7964fa3847a3e8aa49c5752f053d2e7a582391cbd279e4f3949313752fee5fd8ce719aa1b245fc54b382da05a41b154938d82524aa58c35703321cc48f99193895246f286fd41906e9426630a95390ef517262e485cb223a0e9426c85fea12b17ec2fc870723253f167e290df211619f48464fc5a11e425434490989f5b049408c81c29f4b3e94a5994b120353e967d68fc5046e3e92c19c6a1302960c60ce81c2a1e705940cc90f2b05f1994a0a582d80f202140c19438a5ff14a497f582b839e5d6ac14c523236957b60de95ecab43))))) (q (q (q (ReplayFast.packedGroup 6 0x45d2198c3312c6560be15a82b713d1608e1df94449e9762647a5571b84c60b5279cc39f2852615a4edc6c12e35128e1ab84a28d9f00dc36744c389863ce2250c10913b510be250842e9c0b0be4702542189a2508299ad47d26694de615c9378a55f149c957544580725112996c24f265901d62928074a1331c3c84c5531a8fa54c2c04c59f30111e362d0878caed708fcbb547458a3e1d121c5c5a707155e6638198b6abd30be4af44e4b8c12392a6fbc3211bed5aee08a96baaf270fdcc1743898b460e225aec74316b95cee01f9780adf70974afa554984d6552204ec09d2df546de29b91b69feb3fd400c572da2ae15fc8c152cd80324b329c8c52b27211a5e2268696a6f303649bc52af899a4abaa12c4db28492e862698ba0ae3b030cb9d54c98a6a5322b25c3572e390e2e01c838aaa8f46cc98a436d86da5ff203bc52300ed4f262329546913f14b444f84f709ea5e6498a489f8a5a029c20693c9104213e444f874aac2b200c9119486ac1305a4b03d56124a9570e01d941aa88b169ca2281ecaac7431c7f1821f1c8953e602383a7083653e4a1f554f8b42434aa5ed44329766092a21c031080a03ec0585409860a04fc89a51a7a34e183a7f3c2f505f23f9a468c53711a14f9ea21906ca65b0c1c7c252858426083c8334f299e523be24f2c44b13c93e160fa81f30aee52327bfcf85080e3dfa8f7c5a12b154716272808303293b660ce82269d673aa486082451fb524ee7c68f870cfe3e2a495cb0f160e1b0458649298cae14cc9a99606924f15e499648f18a46582246fc35523dd22ee15f83748df3050c9a0457b839a5efa011c0db2e59006637c89330af6008cc4a857b0df224cc0d5892b003e006407588bb01ae138487d88bb0022007c06493e71ca11be6492857b12561be44639465124e114429180db06a6582237cc57b0a9e06ac0ea857b035624ac00f801901d63b6445d458d81b23b3a2c4c6c1250915ee46f816911e2153401187150b1216342bd893309c2073cb2586f9297a4714aa788c71276390c297892f0dda3acc44c84cd0d82050c95794090abe141429981c3125254642038eaea97b008c0b4854d09c2592c0e787150b1a160c49f8713265e24ec721892f0aba482c1a5984aa8ef14a40a49844862b489418a848e920b11fc72b48f191be24ac011892528ee24fc463886f10a2211c42785eb09a223c45e18917318a24bc9718337120923c64958023124a51dc49f88c710de2144423816909a21534478871f0df21bf4b25891709b624bc3609329127523c647885db06fa0dfc2f1892709ca0f82a3bc8c70df621bc42691ff27c719841aa8770a01f19849d44ebd86aa612a011c02311be249480785471272585475e8916836706640d9495d8a4e257275ec0190b06083400f802301e60d3c49580db06c63af40ff88f08f5f0d7437f95c321b5008e01187af12653d7e402921692af01cc7af47af839e24949f189390f5e255a9f3c8c7014e24a23d7c8bb23aa137cc5f892b1276245c463962f0a5e22a43d9881f23ce1ebc4aa8928a7c724e49f19373201d4f8e0e8900f804624ca49ac53303a24482011c939126a008c4abc957127d008e4958939004624d449489250cc2112c28f83ef2ac6403c3b88351122e62fc27193e3124d4bc6bc992f0a01f112c28f8499094a154c9f3926a926b008c494900f126a24ac225851f11be52f42ab500f91be24ac49c802328ee24a449384cf2d162134412900ea7e7133c9ff882527e556f628f83ef2ac6608c3b5884d0932154aa87d2232f6d542675480f920c94ede05381a08f5f0df40539875262a068427c81430e921af423f87af125d008e01189388cb71bfc32d4ed981ae3ad2011c023276e24ac45d8459126a22ec495801f003203b4a878ed8a76f008ca3b8927118e22ec492852311062164402884d225e0cec48b88f121ca0b0c46f836f12ae0d4449f465b8cb64eda011c54f1256519449383ab099e11444638023124a154c426912f104a47fcade891721ca237c4ab893f2c5e542449d947d126954261a89508b1a7036cbca58d181b63ad2b5fc4e506fa0dfcb5f83e0b19f0b241bb58cd9fc63ab411c9038b1970744a6158c9a05e415411b909aafff030cbff58c788920fbc1d593f4b18b11dc1bf84db2c2550ee321984e8e8b13243a253f3909a5a2a46ac4cf08a2334a03bd3f32875008e01188d50a5e14a403b40238a42008ac61c5170eb92586381970892bb1b248f640238a461474011495782d23f724aac4df21f5236e1be89572ae6258203bc37d12ba55cc4aa402386fa0044011801f003201dcab988dab1830d848dc55bdab7a5852b77c4db091d390e2988e42acd3136cb344f31adde3cc2c5fc7070a9a05d4b25521b8996486aad9c35f2b6544ee287850909890f3e26783ce8c4b18142d086252276562a087c10f0aa5384e2828e12b17b197c6674f6d84b63db231ec539244918c631e8630b17716ac84a58b984920b42c5bc4df0e5946061d58385230162d612395e0b1671ec498a47218996177439058b1861a43441374ddb81f2376aa81c08f2a0653b2b53c6b32d4e1bb2aafc15d0012557aa9ac3132d09480690095269cd339a41be9572a6fb5cdc24c937c9cd3136473454e9a9d207e2732ce652a695a8eb5197b4b15f14ec4a558ad856e13cac54c6ff06b6) (ReplayFast.packedGroup 6 0xcec17544718ada0d8428b8175039615bc23b8471039a1c3c39c850f0a96064419d9113066a43dcbeb92d50ae221644028379056a270a2b8c52310de15542678cf88adf11dc0e78739192d15b623b87390ada073c64b456d88ee0734238873908ee15b41a5856f037a0d1439c89c325ae148c39c85130a1e152c15a961906de200c91188831942327463884e7246e2db48898c8703fe036475d456f8e7230a22b6c739068a30a41a6908688ef1ce4b9744718e72298a213c29f05260e2676597b920490bc63a0908706521ddc800909d309a0a7c11780971d9d0b7610f8f94857b11ecc1e422586e647cc421880283bb36e41128d9303ba095c42e41dd8f120bcc0ee82bd0ade0b7417881eb0fa621b46e98dcf0b421a043028627080a371a178c2bd1b050b86bb280b685bb08fc15e82251b26611411887891afe56541c442bd860e36e20eec789044a364c25b84b903ba109c10a82bd05ba11dc12985d92bca34b216ec427041e360a15ec2e1084e0854107878908ea0bc46a582dd1afe34746be956f1aee167c20382bd10d244fc8b28d81061635ca178c42703b21e2405083071aa236cc6da8301061e18142e288071b4236dc6d686b10b3a11fc1bd88451022215a170c24305c261141838db285c308c42138215041e08946c9847508e215bc6a582dd1a3a0bc417f830b1ae23604ab785a90c1a028428684ff1aee0b84702874308421952238d54b0fad109e0ee8d8e857b1a0430284070c4d07763c481dd057a462c213821b08e20cdcaea44719a3234a2213d18b1afe0e261468d3e85c3100c6bc42bd884e07743c58789044a364c17987850ae208c411f984505760af4b968d7f1af634fc17f830b1ae236042b681370d62346c17087ed0fde2044419878f071235dc2d9847087130e2423f85e30d9511c623a8041074a5dec1dd83fd08e235e22b8c1dd0f0a109c3c5802f0f120bcc3ed821d05fe0c2c6d185711b9604dc3e487e705c2346e18c95c88fb71e146bf95c906520a2c6ba442783ba109c2e68d73043a36c23c2c785043a086c69247859a3a08846bd442783ba1e24ae582070f0a0ca421347858f0a0a2c6bf478584360a2c69444279aea086c69041dd8fb6572c1128d930fb611dc18781dd1a3e349c695824f048644f42138d2283bb0c3c1128d930fb611dc3c58221060e00bc0508db31b6e36c4180918b100e36846a18dad03ba04dc045805306f611fc3c2880910ad34661468d18900f143423a84ff084a4fa223bc1e308f211dc30685b50b211f6e2e687db04420c1c6d847db8fae08946c98575007e07dc23b847b03c6016c0128097049e350c1128d930aea00fc0fb824f0f120a346da478b8f1208946c981e305e611dc23d8d590f16201c2e68d550442346c01f805b004a025c3ed48078f123564ae58d1b044235548c587db851a34f23c5c1e308f211dc23a856f1a9608fc10e821b1aaa346c8c585cd2ade34f46a9808b01f2169c0f787d10f4202c43c5860d25f91e266ae82251b2653843c442dd841e0b723c4cd470f1208c43ed82251b260a9c0508d5704ae0c2c3ec8d6d1b1a35046c5808b100e1f443d094431b11355e0f18d8704f2174c16f83170646081a6a3c2851a8d1f6e18382251b2653843ed8d571a851f6e30981e308f211dc3ed4d57850a361a6a6c2312a712f062d785908fb7174c2c881f12a711f662e98209002619da3c5cd57080e354a3c4c2252a72364a178c23f1ae50896112827b04fa36f41788d8e8ae35d740f785a51b9515be018802f1a9515a623a84b7095a15a22b6c59b0b2e36022b4d77b2e2201041f445678b2a189a112c2251b490bc623c847b05e10b7e23c847728a50b7610b8d7a844b0b7411282df060e0b8e13d8d8685bf09ec6b64225846a023417981e70062089409b82de85bb0b7411a808d05e60b7c0178137044a09fc69f9591050235fa112c5670ad2089216fc235011a0bcc6a88d4b061600c46ad85a503de1f2416f98d885bb0b741838d5085bb08d404681db005e04dc16e87ed0f121f6c112856f04fa1e2c0288205060e0ca46d442dd826e00bc11a808d03b60bcc17182dd0ae215b411287d9000e0c6402882048faf0c1c68f42df8fae1f9c112827f0ada09ec16f82e3063204dc69e93f91a99109e05084ff0706143421384751a4e2f0468d58d9850235625b1c47508f62d8ac6bc0412ef562fe2cd82130b86179a5e0c47f080e2f02379c47908ea16ac39386f2aef31a7c3048672a50f014c07e8070a09f1d649434fa7807611dc23d808f2ef120c607f88309d0714dc2124831880220c273bd04f1d0e08f480d4e6f9cde08fc12182351f4d39be7378e7704663a0a737c237048239bac22c23f048635f2b73d14d2cba4892930c1990e624982943c5b12d7933c6235846f19e1132e265928682175b9c0854cef99de119c23189d899df275c2378ceeabdb62fc0de811f2bda15240ea984509c2156c28085030ef21dec21e95a08ef312fc3bc843ea177140421f50b9b1ae3a9485c8405217562861e098a0b1af635c86084031d59635e20084071d51635604b80e89c77118471d58bf837a0da2c5bc3632dc60da2c4cccb3070a335a8c6d89b03a919c633891a92319615e2d586f2b08b13fc08f81bd30ba075287ad0f506c56016014810500e120c6c0483c1227e20c4c0251758e16)) (q (ReplayFast.packedGroup 6 0x3a12733ce671f6d39c6304869d231135c66b88e71048a3e8a738ce71047639fa73cc5cb0bf9399e81082391d19393e83482451d19383ea1181a69c0b002ca994dd39cf23edc11a8fa88eab1d548764db5857a36d26e5c5ed2391371e2dc945889fb13f4284875c9b6b502428c4da9854e042407e8e4e9b470a9ca9d8241047e3ab26d0d1c12f452eee8d595ca91ef006c5dd48b5918222d405388f69b1f1f1c45892529b1b1c0c178877c8c0318048584d8b8c96108a6c4d54721b5360617889609aff14dca134d7d89ca47a26bdc6432ffe030cb8e8275229651ac7414d79afae557a411c4670c3a208a6bbc5150a0a03040728421008204aa6aad2111aa935d623294670292213c3d993b68d234bb43484d719cde3ecc80f82391d152ece29387310df61b045d99478901b0dd43fd880323fe488c9be46298b3e34f440686289adb610457d4d5b992a43746474d59848a52f26abd83518320d645764a2385b2288a6aac4e30e064d0a6a9c6b71bed352e297937a9a8f052497f8d41a216525269fc67d2b9934f62cf8033070d34b633e93aa9a57025c0764d298d420fa2692c25f2279348e2cd821f21a53486bed88fc9a3f015410880709a3b15d4aed46d18da21aea68dc53b0849346608c94ec99f314d455f4cd3874a2f8629b934697bf16bc2fc4bc18a7610825b6c4e307c52a7e3b1853b0191247e7bf8e66904713dc27c882308192286a8c8e2e8dd71bac916483d851e3d02419c7b1093661c23dcd0550e9b3b3c3a0c28520011bbe32180c3084915b62ff90968ab70a047c642dd85ba383a223c16d22c20cd21e4d7e5267d0bc622388330a5e0bc439785030ab6318c5ee83c918ca4ab46308ab918ba13842af97ef21f62bb44d9942f18b50f26178850307924e4c63043c985e2249439f89230ab6318c8e6870317ba1ce41a28447106614bc3a085130e5e143c281854b0e9a317c26c883d0e5a16443dc88a10286585c1c1856d16be1bbc77395a1031a247c2eb83b318b2317444d83c89143144c178855b18c6249439f8923239a140c397844710662f743a68c5f09b21d04381883d0b221ee439c83451ede061c78a47b9aae23174228844b18b2316c1d7987a8e9b14bc364814929364dbc41f88390f7622740d0874d0142186c202842518b51e2e26c883c8ab7156c1788bdc8ab71ee441982f10f16228462f855b2c4231822adc4e70a06156a450c2f1088e20cc3dc878b09ce24944918739068a1c0c33d873f0e82143c281854b107a164445091212fde56840c3818d25521c9c2eb86ef16be0b5c425491f8e06143c2a583af2b4122864918199035614bc6308f77034a075442785512a463164231939b18b51e2e3c582f10a062bb42af8c60907b1dd4370872c8f17111c41987b90a5e0bc439c872f0a060d145768f7709ce07344d9846f0aae213c8f387490d7a1b243c58c5e8fdb0a3c7a447b9888e20cc29782f10e7e1ce4397850318ca2f74361874911421ee441e92e318be1fb4576891f255a318248fc4d5039e140c2ae47ed8a5e066497c87ec90ab2becb108c8e908b1344361977f178515b639f856c908703544b5483385e2294a3bac5ad0b5648922b7c4cf08d2334a238c33b123d05e61be8fdd02f2585a223c2f10e72319a213c00d010d0db6291888285e31ce4178836d17d10e26b0a921686db20cc1788739068a1e14238836d06c63dac1788739068a20cc3c2847106da0d8c3a0856f0712411c842851303aa047c84084431d9610b45ef436d8f0a15bc3a0851702d20db484281cb084e57447fe436d8f0a210c7bb87750ade144c0e681bd06da26f476784b101b2111c60448438eea3ddc1b68373098e5cf2238c83305e21ce41a2878508e2073c1b190868f0b0d345e7436d8a1e152c843856f037606f41b68784906720cc19d82f117cd20ce28b883327aa0cec17887390e7e1cbc28181cf030e1fb45f19635239d20ce19d82f10e7e1ce4397850317ce28e4567883303326254958899c90672f9c51c8acf17c6520c8e781430d821fb45f0478986a62b3a3c2d09d1d9e11de14f900086db46ac1b642f18e720d1423b82f1030e1cfc19d82eb0f0a1ce428186ef2fb51e1627387030e7e1d04287854b0e5a06047ee878485e30bc439c83450f1211f436488448f131e2423b87390e7e140c0c387ed191d1e2623b878905e21ce439f872f0a06599c36183730ffa479cb3285270a5e061c0c8918f10850b7616e8ffe900f4a340ca47ef8ba20ee23c4c78905e21ce41a2873f0a061fbc0c3880710661fb4422c6f1213d210e5008aa3039e473c54f483386761e22403c33b0d861cfc0c387390a061fb49c347ef86a61e2419d851727aa0bc44fb852f0a2e4f54397850315f65994450922310de4a4457b47ed89b6463a3edc169039e07123ebc05f2a011f2698096f88f130d343c4478fa7f240023c4c35306960bc45258adb0a5e1cfc3a085170e5e140c0b481c5039e073461189a7222e4ab46108c2709b61c0c89d87890f17061c9164789922a245c35e86e10e92164445083af2446220c60d41a58a5e1cbc28187b323ce069442a87488ddf45442dc86ee8f0b1c9c2e58ef303be2f02365c0492f8d11c6281929085e311c4365836306961ce41a282f08d9711c439c8345210e15c61a98afc87134214140828d071115be3bb90868adb) (q (ReplayFast.packedGroup 6 0x4b4e17893ef0e063634a5984e70a960d146dc84c50ba211f40e692df24125b6479e867720aa400481782d12f8a0a440a48ecf1e32039407081bf1a32453c04c977925a65abc13b561785e6585ab18c3791a961ff2b0bc33d17c522260a48888a6870d849a156158c964b2aafdc5e10d31026629e8098ab9b0f1488b54fb8cbe10ea569cb3b23c62b4a257c6bd10ea12ba8b0c61d0ffa20048f388752ca24584349528f8abe14143ed48bb91761fec3fe91ff0f664e9427c84eb034d33e607294fa991b02849a34b85991a2e146474bb18a66157a5c2d28f09c2317cae6986b13760b2457a81cf249a2ec467c82d7170a17fc7ae4bb1937631cc0538f611eee2ec41308e6cabb7138487d55cdb12a56ce35f89baaabf066c021551583fe4b94bda528f98be322c4378859100a0adc1bc406781c2019a8a9c52f251e5d4a688c0852e0d00f601e9153010d2f26a8a8270976331cc32980cd17923ab468886211761551e2278ed09d5350d44dd4e519d1a39440808ea8aa730024c3b55338e061936ab5864c979331cc32980cd17923ab29e4c0a727911fd637f87f4a49747fc925489f8c3a119c44f54b9a3ce1ecc94984f9297154c628085130ec120be335930081af035c1d58455105d3a068ac8dff1d01521e6358c8aa86b0664a17d86521e25b52a11d5f71d394cd62ee83ab05725cc295ec46f25794b7e0e69267a8464f5287ac1cd1eed04be16680c3039a04cc0c4812e9e9f0d947be4ed98a46521a15fc0a5057e5dca097c643059a5ffc0e693411db204cc097956f29c21aa276cd14b04e52f1632197ff2ade1aba3bfcbc51e9d1b9e48191fa89735ebc1a092c30dae1b9c39c854b28fa18fc29d93350efe483c25c928321ea0fcc30c8ed90a3131ae6358a5a98ff0bc49f74c6b98e650bc57a8c5f18fe323415b8c6b0a464b7c2ab4e6590b220149394c7f98be50bc57a8c7f191e21bc42c88051cca30849338c910e1e0d84a1a9297137550d60e693590a2e1df2933c35525ad39961a6943498ff0cec273942f15ea24b46108c7f2a620cf45b28f3d068a499a63fcc5f18420d34291836518fe26eca5e8b6498ff308449681cd1cca2d92635c46f08d2115c4dd8c6b24be31faa17cc5f06a60664291910f285d518ea3198648c7718bc31d5367856e0d541ba87fb100647fc911986f26cd53b61aa880ca97b0d340ff94bd2e4953661b981ff297b1fec40194958fe6488c9728554a81b5034401548da37e3092a41c3532e7d51661579758a8a73e44a27c22d21b550d64378859100a50be95c8b64a84f0d5464854238a2e46129f9c84f2af54ede1a982b70f0d372e31f8f630d5e4b441f98dcaa757148cad9531781764c5a947c4f9251d4e7e05281a0a7270d7cc09537d9e8a480cc6753438672363299fc1cd2601468e32086a4a2c31af42ed9798a1f30b2496f4ef38cba0adcc064d7d810a35f247ed77d115d0c5618a88fc9a43424c7e182451d2d0c568a6831491fb5444b7396852f3d23be27081cf02d206520f2c1df03ca0c5c47788fc922752bc1378b44920f0114be348ef83ca077c77948c39c5e3f2c10f9096838f3a7484d823d205d06ee8e4875e82e706ec0728fe9293a07340b493010386072428a8441038e05cc0f285150882071ca6f86770cd60d94bb1833b11860624477812f059a1a7ca9e8d2091df079409197db1ec2241c15788ee9187079428a84410a0a04ac09892f3054e0b3434f91a31c2643e48ce9499120e243c46198611225071e03f95610256010c97941bb81ca06ec7f49343038e05cc99f8131007604ba105d5d3041611127e4d4df07e245820ddd343038e03947f48343068a0b3432081bb29fe53ec05f8677025a00fc13941bb86860d1432082cd2686071c07281bb26f64df41338fc902594df61b2867706860d1432082cd1fd209cc0909647076a0ca4033537b8c820b343555343af560d120e3c1cd038d4cfe1668342838f039499f84c102ea110428a8365038d4cfe072949d03920d941a5833b118a248c49892d7126d4c060728443088a1454b3d417381ca00940b9963129bd4bf637e948ea5f34c74c0752b189b60624a2747138d661c4a94fc1933059410e17d9042a44b3e3c17d8eeca38318e431f9573248a012c9a2943ea31f46dc4815189a9f20f928b0c0090026033a88bc0550b865362816cecf04fe40b41468ebea21b3a6482a4fe987023fa274cce99205d43de87b900704fa3faa87bc27b050640c286dd02f2dbe41521bfc37f070210fc00c5085812608b488c8762a05710fc8ad91370881407ea4681f69ffb2ee42c84b238cb22c4c9f98b22899714942654bc590ba18543b14bbf8d56171c3574bb98a721cec36a8760976f2ee45e28bbf08ba2eda7f4c37f088200627eec01d2bf501de22e80769f935f243574fb3825a53843554e99846a3a72740c5132ae2240a73bce771d023ecc11a8e989f6740ac740c243046e3a027d1cf571ec209fc75a4f95850a3fa27bfc5750aee19e27b7c475253d3c567a58f149e83160438896569e2b2d147b08f491dce085c5d28f889dcf50d47b04021801e00840ae4ecb802a00240ae4e8b829214a488692e29c1f136c7074e8381ca110a737c03b2b863f226b8ce6f1ae1089e113962b1cff026c0e14e0f8a724d849cf863c892b14e424a423f8a46383a119c233047e) (ReplayFast.packedGroup 6 0x1afc4cc42df857e0bc48c281e5121e0afc01089a305be163c44488b7240d163e0a48d150d920ad4b1842df83ca243c15f80210a523044264858e83cb00840f28907057e0bc44d0870f13320b7c3358783069627bcb1089ed106527be01082bf17cd0b7e01089ef0332588416f92fe93df066415f80211822303486e920d0045268615f857c83cb0afc01089ef133206640f289a10f664bfc9db8c1093df0afc0e6972e93db1b2468a49a3a98a2f5c8ef8c4e9343344cb108c1693332b545998889167d243e15f8021134627ac44489ee8c930adc1578b9a862319ac88042bf866e0afa16fc2df1a110afe0108c27120e0c44b0581cf004214a448786490e721d0c4cc98a5057e2bea4ccc34129b5243e48383112c1600840e989c08d2f03341a38e6086230084613890700420c44c35869686230c444838021039e243c4e082b529863d847bb8c7904c249c2487d86b120d1a5e4e084e1004243ec324cafb033243943df87b3262a31e231bc6490c6d0c460108c27120e13840108311157261ac87d8697019a586c48781cf2439243e077898715962c9c05297f28623241c0108347062210560e78f76862310545e683111671105648786972c362b2c59f89872d5210543fe490fab0246fc5658b3f163a5aa4a5c87fc920f00844838d6d184e3254be88afa862306641549760857f0d3c0cc82be86070b341a08303061e0c449b694a7296a078cb2349079212241c0108529121e309c4e094bd16d5243e01081cd121e0b347b08995855e2daa487c4c90a52155442c88050042309cb548c9a92170adc4f6490980423252483c021192a22d426485290042507c1548bae916f0d3462a48b5869a309a37ac2b5055e265234bc2b5055226622c7c34d056a507a2bec2f1230915ee0cc8afa8a7b187434b44158f66479c8a943498a664d1a16fd1b300450a96425891283cb11f44278d5a837f4c3431a928283733b0c919901a80432e34010409980763ee40644021854a139c381854b0a5211f419e82f11b1a4fbc1a586590cd6198c333833b1e5602642be801d001e077c0f1858f00425c24a5981b90d7a1c9c37a81e5054e1a7c0df82cd05be09843ad836f0ffa200c20a87b30bd6488c1c1842307f60d241f083e5096e063428c8197034e4bfc45a890f121622dc22c8f3486930d240a4949b18090d26487890b1c3e242216fca9f04ed06fe1a181be83cb163c23e857d0dea078c0ef800f003a079435741b983c6005c39692cd0d3a1a8427f875d068a241c0dc41e58c7e19043ac80cf295e0b620dcc1e303be0d247d281e481330a9419e82f127de3634795833b0cd6006433386630cb20d2c27387030a9611f4b8494b31c2a1cb435e9211068a0264153869f037e0b341b78415070606e4b4285b92e760024b5e83e5287106e61a582df01420d140dc8277090f19dca708e7e83730d1432c834b08fa06e40de836f05be028413b946b0cee022420a8383084614f428c8db11b0e35cc6d98daf1a86084c6ac44158ffa17ac3fd87dd0a522fd42438149134230245ea8d6316a10b7e1b787fd23ce1ecc2949773034213e40a4874917d106fe16782292a8207340df811d0d264a7a0dfc1cd032a06fca9e955f1f5906fe4618b4481330d14a598f2b0cd60064333866305e2152c88382df098a1054321853d013215ec0df968522a25cec00483e5077106fe0df8519033a06e4117826f30864d5401d92f2837f51ac1fd809504dd02660df8098882b16c41a294b30452550432a9139082a3c5420e8e6f2776065220ac18d0372212c20a8912a27300640e6929f2f7e04cc0df8414a20f441c60594cf0cee002cb425107845255047d28b451f964a148004e158676006427387030a9617d439391cd25d611e463b82e89ac70364c244c83831a3dda483c271120e09d263bc01502ce50e2605c2712d8209d2602cc6d190261f463a4c03a20e5cda419c19910650a961528b8d867a3634c15963490674bfc41991389717269477289ae95a743ec62147899ea6311c62180d726a23102152c2a50f122b4c5c584c90a521554426912f171a2f0619d8c24971b439457c4b8b89920cf44df8b8b056a46e43818529171a1ff440187b30bd6488ca33836d08b2119460181490342120c6418c7701420e0c1f88bc0980705a42738c031816301496a910305ae06f46b14b8d867a26fc5c582b517192e2e5f2888919392b4e3c484c90a52155442c8805054a0cf456982c9171a0cec5c54ad3899214a42aa8859100a2b4c8dc834b23d52b4e4ce888913851e26152833d06761e249f891b9305e3cac16b8ff71ec238540a497c48f1360bc2b8c34505ae4152152c2a50ae20cf43c496170f121324569962117c91e2696f8c25069a481a2b8cc93054b14a415284c90aaa216440292d3067a585c15b83750ae2478c3c45617ac6a46e2969c4c90a52155442c8805067a0adc5c692df17152e36b9191b897171324294855510b2201415b83752d521e144448c288d2714440e144858a0a070a152d6171b1a58d496996171b1a52cc17893ef0cb20d2c27387030a52073493396d91e7a595c0a48c2306e21fec3fe88010fba1fcc2f58875054a1af42428b6703fe4b92152c72d0bb61a4c34c861b0eba4b2c28281c301a6039415281ff171611345c65657af8a3d22969d6171b1a4b4cb1ac33b06c5)))) (q (q (ReplayFast.packedGroup 6 0x1e1419d8c208f0b0c643b4836506a21bfc2738169039a4824a6e8b69125a24bc0a1880685bf008416f87850e86236c648847509b24c14ab9804b039a20ca3c2c2df067a1e1245bc04d07c90b7e16f8021121222dc577c7390e06153423a84d90dba4c14ab980f10e5a49640b4911c916f46e41b08c21039a1c3445b8f4895ab0a4481749ad8522400249ac44d190123ee1c98492916f07fc5b248558042322a16fc93505bd1e161a281cd06760d945e08f6a8deb17d4ba142df87fa00842738169039a1bd43a1878505be236c23a956110670cec2a6836517825a9492a8f43124207fc47d4785839a139c1fe83bd24ce3cf46358b932ece308237ac1cd07fa521caeb972e877b4c1436e853b0e72585499c876085bf31ac687402190660b7c1de86f503320d5c01088b719424cf42708c6f21f6351c63c46f585be1e1497786f480430ef40108be68f0b008441982df077a11f43788785068a073cc1f8f748f0b0ef442a46f5877a2bea010c3bd0f0a03d401088330dea0d5c90a923880430ef457d883306aa0b7c0108337039e3d3a43bc5331f051e161de89c10f0a0b7c0e984e1265e0b7c0e9972e90ab2b544d68b3e8edf03843b74785877a21544e0883305be0ef40e986f7237e0cdc5ad878518a921561de89c1077a2bec16f81d309c200842ae85050fb60cdc1b2476f83a605a4904949d00321dba0f2c1e518491dbe946802502aa23ba16fc3bd10ee0b7c42a8877106643741de8859100a25741de883310ee0b7c86e884f0f660524974884d23fe0d54abe876f190a196499f42df877a0b7c5f34ad7afd205ca54fc45d20ad0b7e19b82de934b1af4282924885bf21dc86e8859100a0ef416f499d88b24fd24cdd7932ae25c024aecba713810c0e70997e5060521de1de8c94906700841de8ca28f7f0d4c5a9477f8d7a1d121dec77f10660cf44ce89551cd621dc0cc83570f7e4bfc45b87b1067644bc0d980d32c4e066497f87b1104a44bc7728b8b18860ef46a38c47220a31023dfd62710ee39ac4aa85290f7e0cec4ae47bf9cd6255429487be92bb266c5ec8bd3014e61a23dfc19921ca1efc3e387b31162069cb178c07014e269243bce6b12aa2b5c43b933d029226045788a9f15dd21de56b833b1cd6255443b81491cd625541a8895d163e262405381a10f661ff41b782c3158521de0a48ae915c221dc4bf4ad7ac4e2b5c91f833b1599267619e88330efe00844ce819906ae2d249ae962117a92d264ce8be31dca26624cec33b293e481c57b48df810a5ab2419c77f00420cf419d8aff18563b945f54785855e4bea3bfc8df00421e143bf833b067a2d245cd90dd10b220144ce883306f20b0c5aa4b9b97820ad41b78e5b0ffa119422c87b317d6052463e81a10a7618fc6468c8896930cf419d877f25de05a464c883d06ca0ad41b787fd0f662f8c0a48b6725fe065c6119359039607fc0c395d11df92a7e0538a9e933b2674b928b48933b0d445e7483d86a2308a3bfc33d0efe0cec4ce477f867a05a40e6833b06ca4d640e485050a2e57443bf8641059a2e6c3ae477f86861dfc41e8f6a97371c9c3574b538552507a3c2d82b00420cf45a98785194a2fa4419833b18511e1626488892e6e21348ff87852c5e2f523c2c88906761e145cd4bd586762f3a5a9cc9719320d5419d8b52975f2ebc4c64bcd8a22072a5e0c34d18552ebe15794ec974f0d5490b4b53916e2d441578b529737481c60a4b539826587c5ea45e98bd2535c0004b3988c201acaa24b278bea478243bc6c9014e21dc0d04a9f9a8206824f6c5f509c64782406c2b51019237e46f962713da2f0454f802113da327c86e8859100a20cc96d833d16a52b2e1b891bb27c52a7e64989ed867a008415b89ed06aa2e9c0f2814917c527b664c90dd10b220144f649efa4a646ecb54499d933a271441989a693db051c5b749a386ae4a6a46fc8df193a237c0108c9f06aa22dc19e8be491bf008446f8ca503ca05244d14907a5d247e246fc2bf11be008448389ed0d7e2bfa4f6c33b13d7073c1b287db0a0a4a42483c907004227124f3c4c52356605a4d6c355116d237e19d802111be00846528c291066268e19e8be891bf237c6128c9321ba21348ff962f193d237e4d190dd109a47fc46f90dd10b22014b548c2a93470afc64c49a1869a485a483c33b0042241c48481d306ce527c7b5890f867a0d12483c907121e242464e8c9715fa19748fb490f920e242448792a123ae266619d8c22921f2bdc86e884d23fe58bc19d8ada9213073419e972e920f008465280211932222419e8bea916f14a436491db28d9079615b835503ca53dc1ba48338292606215fc65d06aa1cc4c5641e58cba0d54c56402183ca13849998021057e27bc45b819925fe1ec4897890708fa0d4ca1689e7106522de01081e5116e4bbc57d48b780422bec23e802113de0afc378834503ca073c45b490793de008415f81e508fa074cb0586f1068a22de9c38f7483cb00840f2890913de215623e88548f070eac224882526e1163e29d961506861d820f2c9ef0292079401085290b1e242426490dd2212213c3d985eb0342120c05080a5070631e46c58bae8b1f163c0f2802113d6437442c8805265249cc4d6458f93de00840e6890921ba213c42c87b3100a4bfc0cb93d505bf22d41b941e580420afc0f2890f05be) (q (ReplayFast.packedGroup 6 0x11c41a586d30cde1e244d74225a37e089441e86bf296226c2112c1990a62618c3818d8d05e244840bc92a90ef61e2cbf7834b0d7e1b4c400866f056e20544d541a5834a0894c39898c844b14c4c3188e911ce1c0c6c682f125521e2cbf7834b0ef61b4c4c286590cde2c9415a80d906de10d43fd8b1b104a4d44c448b14834b0694112987315d1089611282bf15d5069611281a530e627bc5a141a5844a14c426f8743034a1af448383cb2fde1fd21e5c52f0a6213bcb7c87c9122e1fec3fe87ff09f213d441287b323ce352c40c81a70e8e050c050861b0e9e46bc1c183cb1631069629787430a62151c8c38e0702860e0c41e87f5059213bc4068917071a24bcb7c87fb0ffa1ffc41287b323ce206448481a125d20694050874b0c360f2e1e5934716510f2e23683ab273210c407b867d079520f60e98656844b14c4c318d8083cb051c0f282df00422bd4c3695b283cb0cec0a382df004208940f291bf189652c462641e5844a0794381833d05e21dec32c883d1896309415b86bf06ea45844dd958118e520f6872912f0ff65aa4a46422595c62cb4597822513de2cc2112cb2d0e060cf41788d8d0ef60d2c1b9865909be0adc8b090fb18e507961a78c20828f0b7c112814703ca0cec9828143107a148c46e931b117223b447298291242257a476c35710a9239645c9305028646d45ed48dda60a050c98d88b911ca257c476981911b9257e98d95730dba45441be84d9259e14e492b93052382061c95284fd0a26145c86a8367293e238a472c8b9260a050c56c9819159920f6982814311722bdcb6d89891079238e7bd8f3305ee3d9241ed57306fa4c140a184d90dba4b3c29c925718a6257c8da91c10a5a4a948c78d0283cb08940a382df00420cec41e852311c654fc9ef81e5107a238ca9f91bf1899238e6358ae311c62cc437f923b06a2208c1b984f913761fec3fe91ff0f661dc4949865926f62b22471c8e311ca4fc4bc68d551645051e19d814683cb128c1b9414785be0894010814703ca22e4982814312fe527c42a497f91724c140a18aff30322b6a0f2c8b9260a050c4bf9755237e07924c4c19923262da24bfcae530322cda45cd573260a1b7426c84750a961c0c9f896c30e5a05f488e9168828f22e441e852318d625fc0cc93df291a443c2318557109a44bc872814716b125fe5718b3106a225fa45cd1b9069622e44bf81990a46520ca46497f98d6148c5968463281a0dca45cd1b90696342c5958c49033222e23fac97f131648fc4c442258676089456287f50a462b2e25195be8feb0664a588b970fea3142562c22503320b7c5658ac52db6314ca2c8b98958b148c0cc95a32d8d1b8626c86e10be21cb2112c33b05be2b2c57082df0a462b1458f822515d22b0c0ff8aee844b148c3988224963f0d54562c52315d62b14ad194d895df08941b987310ff6200ca4a8ae895c32b9459a923f166d2b7e224939895970cec4ccc33d1b01237e2fa88de931b2cf459d923f184924be58c923f15bd245e590923f15c123460ab88d091b7197cba248b9856e5d6242ad40f26761ecc24d93f2907b2cac8df8c488ae307c413942dfb0560b7a1f6d7d721d10ef63d483ec86db1ecc8f391cb26290b7e16f8021077a22e446d883d10aa0cec9828143221224bc60e93e5183615c41b64855a60a050cc0c8854907b236c41e89ba91b726644978c8a91730ef416f80211172236c291898d122e05a43ee835518520ad4383941f0932133c5658c712cfe321a4c6cbaf1385245e91f83510a4660641b988230286200c63d91af2446220c63848db877a236c4cc49078a5e47b20a9c4d90dc6054a46dc31911b522e64dd8c8b107b31ac2b8970a901b0d44483837490030cec45c47dd86aa20322b8c57110b1163e3308d628ae320145d343bd85be00842b887dd077a20f498d85232ae60e0c4e289152ae60df436e84d9127a200463e92cf236e240c2c7483d8fba32641dec3bd15dd1f7664889bb23720d2c645882318d515c641e85710fba0cec61547dd85be20f42b887dd122e271248dd70b22124c2c48a884f028613e41c191e72f221d2248bc523297a2dba48ac0a72e164c2c42784f7103e4362400d619193d1f7641e8c990ae30b7c2b8833d05e21f7448a934327de3634335834b134e30a45aa8c1f10024ae248ac8550676148cb0c8c2490ab0cec4d347dd867a136418c8d8d1e7a1f741a583452e5e06f4767852306e6200c0c692231c5e03fc2ab47dd868a40040ff898c8ae3266442a8571067a0ad41788d8d27de0d2c32c866b06de1fec3ee8b671ac63202451c66b27dd15c616f96d9067a15c242ac2df137920f60108c9100420b7c4dd885518d60cf46c6834b10474814b854801aa1e200a3c2c0d925cd0fb6400836e834b11d427b83ed034a1462277c0a71046228a16fc4ef05be00843c284d9107a1b74982957306fa012c49789170a4605a40e6815124120cec48a9609004a0d2cbf28373261e242248bc92f2ae60df43b481cd0676246c48b492fa60a050cc0c492d839a245e1b29608920f1fec3fe91ff0f66241a41ec785067a24b419d883d1852148c0b481cd2ac21cc448b891524aa0d2c112483d86760d140e68769107a616a496c1cd068a1da418c835130b5242628281972d89236e64b923f184505ceb068172906748bc186971c8f0b) (ReplayFast.packedGroup 6 0x1dbe35e87c486db00843b7989506da1dbca5897e313851dbe3b7878315ca0cdc5f447838ede2bf427081cf06da1da41b296370fb51dbe1b6876f03a6138401093630aba14143c187db069647c49bf478380423af455d8355055e59823b7c36d26c60084b318ebd13750db6c35836c8d7f5ed4891930286db1afc1b689c28d7f1afc3b780210d8206641a996ea8edf1afc1b68ae50ede1e0c99b8ace8f0761ac3fa80210f06269c36084cd069a1f1415b89be8f07073c0b480211572530c2af93db0a0a070c06989a70d8213345e18885136e26e43c189b48edf0db435f876f15ca2b9a3b7c0210d8214a42668ae517820d94270876f0dfa1f149e8880702862bfc49e893f03a65374173476f93622bac5ed892103a659b4a6e876e8f8b44945e1436d856a0db40cc83530f8a50b234bcdeb1e36041472a436d86da2bf427090fb18f6029c34b4adb88b64cd21b6cae90d7e0db45728aef159f0cdc567436d89c22bbc1b68adb05922be256dcaef00421b04266889115b50db601086c10a522ae487d82b515e20db43d38af301b24b8257ac6f1068a427a577c0210d824d8c0a38aee8c7718ec20f48918dfa2242574cca515d21afa577c1cf1f1e3ddc18586f095d300843608529099a2ba457f489191221c6a574c4e115ca00840e7924d18fa0db44438bc318562b9e19b8bea8d7f4d8c57386bf2bb64d8c63980a715ea1a5e07a8169039e157c7bb8e6d2e5e1a5c282826104aa070ca8c808f128223ba572d36315ca261c010989513761afc5724485890a157a573d86b13752b96c4d802105e64d8c0a386f1068a2b940a486c71e2e061c7ba4ae5a6c660ac57a4ae3a7a61d3a570c1cd2c112b7e22595bc95b3113ca55490b921660e2569c21122f51b3601b86cc959b0dfca7e4ac981764522562c5951a7d20c6016883093df045ca0d49c181163562476c24511d926be95d80209357618401044c38976130a4d1c2192f75268622797e6933300ac6914995880e34f2368c7010da1263608a95c2931700b4c0449898b365daa4c3d7270041261696b802091a3136c468498190de00820a3c715028d25fe33386630cd600642c8495f8cd63a0c289915492bb4fc433186672f1a00648e44941861262c249cc47d30cd17262ba85c8926f36fcbc5492f8d3e542244cc527113124761bf98148867113c219491786aa620a484c727300d1b362d186cc920f3fd4a7748ed8116510a44dc069113523ae224938891d3170469648e79bc260dc07e8dda91cb0c2c95948dd8a62135413c8271116b024cba848018e222002406d0d72ea1201e15a89c4900312fc38593ae81f303e46f343cd8bba134c1e647f5930246fc4d341e586120c2c8c34021828e07940108c8e8f0f1354abf46f98772004c0cf41e5a6c6051c64a81470042323c0a381e51282051c37c89c103ca148c3c38c27116a0ad44d0941f1006133c9118c6f2e1646bc63c4787828e328437c89c103ca050c0a3910918f2309c29188b5056a2684a0f87fd099e352ca8b8c6e83cb1be40a381e5194227043c387dd19451e1e1e5878683cb1e1c26d86f90a46051c29c93291382328c0f2848f0706245463c91af0fe907960a3878703ca4ca465186f9138224e449b85230286055c8848c790f921fd6637888310b220144ae47c98c7e1e2e2bd984e8df3051c37c88b50a46309c1b987fb10061fcc911855525ca07fc5b546f9828e0084647816d03ca1e1c0e695610df23fd4387836123ca495237cc1470f0e148c6518b6b06aa0abca0f8499099e2da437c8c6e8f134db41734787828e2bec1a989950f0d1d1e21580d92ead1b862a4871117d91b4e22c866125e11926a78951104e515ee1fa91af071a0544bf6447187de2b7a1dec4cf2e6d0dbe13f902e85cf05a40e69209100d0b7e387930d0cce198c39c95251cb24cac90792a505ce5222112cff5303507960f28147193507961b781e5044a0b7c291936685bf148c0a382df168108960a38d171de62cca0f2c14706de0794291822508e20d541c483bc88e307341aa86491ec20dd4a0f8f7705a21fec401849904c647fc9118f8b0ee219fc2ab4431a45258ba1b7c1471936051c1b783cb0af60794291948315f50f2e19b857c86df00840a38b8506de051c0108b851282051c45a83cb2e5e073448583751006488c0f28ed913810f2e0a388b50a9600845c284db08ea05640f2852307120ef49a081cd0bfe3ddc7c486492d4a0c1ca0f8f491e76133c1098b88877b051c4e0436f828e0dbc29183bd07960b7c57343cb8a46051c8df96192d520adc1a689871006507c91184cf0aae2c5c231939b16390ef60a388eb237e24721b7c147166646fc62742df8332520a15fd021051e3fda112c147194507960a38c94834b1c0c37086e30da607920bcd6e12ca1051e01082df028e05e49b181a483cb1c0c17896e4834b0cec0d28225034a2b8c0f28aba844b39ac4dd819912aa31cc6c48b5905864becb138c4a83cb0d4473589bb12aa31cc91f82c321fa49f458983bd1671069673589bb12aa31cc0d28999166106968708e5d189a2ae462241798676051c0f282df034a52348df822502f20afc164836f06ae066426f89a306ea050c3fe93050f664c54569436fb0e6315a15fc5312fde61cc4d74179833214c4c31870311723634178912102f24aa43bd878b2fde))) (q (ReplayFast.packedGroup 6 0x19364fb8a5d09c226fc57397ef03a6037c9ed85310c9a2a2c5508aad14fe0e143818f392111193657397ef0a62074c9ed80df137e295c3268a6095cf297c52b896b08ce4242572ca730d8229b24dfca5328de26fa326c70309be193479c909b21121874bb84acf8d82296a326c70309be193255dcb030c3a2c3a55acaf9193e0d5c63149bf86d2421a450cecf11423a724dec9bd14662a2c3118aae937b26f4c528621151d26f630f944893730a0484e49b7804214b42978cc0936b339c06f8b0e9363576458149af98be31943608c66935700844c180a7160526460398f72930f08c416a4985842a3e8244bc61f0e621d2c9258896930307fc73d495b86be4e8cc694959a56e1dc24abce5d198904ee09d804292a7254c30f86211981254e67286231979253e6578385197924f601080a5015627223c5c8d10f15058e183989b02c520360108c5c841711d4406416384161cd40b1833b00424d8c5fd8af489df3974665416380420db40b184df127a254c4a884ef129d058e1b687370042592c0b18c64929f0084950986b135124f60cc8021129e255426f8199004224f49ed85f5031a47a44ab8d89254233024abc021185e39746184953833200842778c3b1b1243ec6604951b0d6274a4a7c94f248639ac4e9494f9cd626a249ec199004224f461d8d89198124f60cc8021254230b490d9363186513be0cc80210a5e490c61284e109de43ec617493384fe3b3a488c65d0cc23322486d001050a09ec1438ecf205e2406a70909c91f3008462f481589de316a3ffc2b32f1d082e105830700424bbc576478f8042248a39bc02118cd165e0108aec8417082c18385970e6b00845ee459780422bb40108c6706760db42cb8639804231922cbc1cf02c60d2c905855e86db0084634420b84160c1e0108c6082c71b0c0b1420b804227ac57641b18042318a0d4d7c91c5d058e297928882c342743c78ece814744f42114023853e3fc2010c02300420abc0d48ab4804326ac010402380420d4c4c24021927a0c1c01180a306ae066401086fb06da47cc1b9965916d25bac27587370e6a1fec3fe849b02c2058c0a186bd3122593c3d993130b82069c2cb802f011612440d88987122224349b441b192a2254c9b440a386ae52c40cc802106da25644ad8c13130e544cb2496eb1a1a126c0a186bd09b6028c9178d00828f574410540238c7224cc18389b503320db40108147102a008c5c284cd130e0cdcb6c8c0f16a20d4c5cf402386da5b64387819902da00841a983750ff61ffc89788470362126c2548023190259fc47c8b9524ca2e1a47cc16d0e1e59fc5cf8ba119ed2056387819906da3fd498c88f9102a24044c38337055e2d42480c2af172520561b68353033220544c3819906da589419b970e902b205468248f986a61c3c98c82df129e240447c493fa08a0bd47db46398c7224f619b8933860e0db4bb448bb810a0fa231cc30706da325c010836d25ba2f8a183c36d03522bda181c47f170906a618181a906aa26120d4c303060e06a41aa81cd00420db41548371237618e20d4c23100420db41aa89bd035222ea498c15523890c1e1838302912300640728fe8860f0c1c4db802106da0d540e691f10c731becc2993e30cb24c0464042e5829e0b949b643078c72008437d836d060e4c6c645835517561334b2f82b52dfa59e4649463981ea008437d836d13220c1c16c835517c60de48f996012cbe4ee43fe84f909d632046498c8b0f665dcc98a86410a7202849a38c74860f0db40109663192d0c0e181830713022164402987e8c5b5584bd34307860626d444881cd24ce05a40e682312bfa4b2411895fd028e0cfc1138ff512623d644ab834706160bfc18386390c5a18fc7a58fdd25f124c6118822700e64874386836d1262308c5b3822503fe3d1a448c9b50606224419b8021028e24cc49e931b170a1334010836d13621ffc4238c2319265ed45b3493384620b3c1548933127a1ce4b5980cd1d1924f611882cf05522aea499c23106da06a2490c0cd0a6e50c2448c9b505e2051c8c2833e8f8b50fc13c43cb85fe4db2181c3030f8a0f2c4c08859100a49cc4908b548f8b0c0c3e28891066e260442785eb02d2008449f893d17d627144c292e3039a0d2cb039426912326043edc859100a4a5a3e2c36517821f144e281cd1ef91f164d78c2a8bf314dc95944338eea17e2181c303066e0c0c2be89b486070db4611843306da00844dc87db175624cc1a6830319265aa43fd87ff0fe6211c3e24303868219041818fb08fb70db401086fd039a15345d58c9724e61fec3ff87f3108e26fca3c82cd191611d426d8b672d4a1f6a219c9b506da308c219802106da60bc1a683770ff61ffc3f9884711212aee1a39054937f0d34010836d1123324c3e2d51516cd10ce219836d184510ce1b68bab137210cc7d8931b0d7a0db4010834d13221f142668c8a88670db44dc89bd056a0db401092730ffe211c3fd87f3069a1bf464b8b6728f207fc9fb8c8b25ca31b426d8159112246bc35e8c75245a10cc2809237190126e60a3833e936f0db44de49b586da3262219c2b5069a008437e80d925c210cc3d284a72d5526c61bc8991856a0abc4c849a78c7e1aa2490c2af13551c7e442871e900f5bcc9d247f58a5214b463947db855e3cfa3c1d3971dc623ba1b6d89b06d9) (q (ReplayFast.packedGroup 6 0x8c41709091108625c4225846312e625dc1d68bdb23110b8682a8e2f2122210c5ac896e800b320c0024201812e5e4c11740059c5e0b8400283bb2122080474e810521362cbc014840509862d04844913d0462091c05b902f2b5a1e6a5a0c59f172a022c7678b3d823e3dda170d09b04023a748488405098610541708a7908d22a2a59dc23103ed00161008e9d21360eec0028b932111130e1008e9d213641541219091080a2cf451586ab177e09d426195cb29c21d32590c2851d9d130e1008e9d213641548488405167a1aac2618e2f025a564480082151429130e82a82011d3a426c8488843080a25c2100d09b082a08045908119024642447678e2f09860974b7d9097078a44f484483e5080229e2261ce2f1f96130c118823b205e024c89980cf213a011c41890889643080484d8415019a092c12e902f1f962c84a8c803b0192026404a909116822d5484b821315ce2cea5aad091082a55741eb908908821004543845912e12d064b2846514292c86066825d0462130c848420184022d0410095191d9e00ec5909054840341541009559008a40bc5aa8bea980b56445f64beb97d60322100ce2f20aa426c7e5802b043609048f787d110221e5c602905504020eec5a9d28716a53016717909b20aa3f2c120821b23de1f4440880cd04e2024c06480472112262c8484b3b96763b3a5f6c27b20012fae047893297d318243564be784365f340298b5297cb2bd484e4be38652421a5edc21b0d3a42745a2825915ed2f66aca8ece806f0e1c01b8f1897af1004a224b6596ca27962328cf093c31a2484844a193ca2782100d055213642445ac898b250e422476782011eee425c357811709412f5633e959889873f2c7178db91b762f54844804717ae230c108820107b20f4c80096410b9a130c8b5832f2d492f5e02385a11c5e00ac8f787d10fa61e5c43687f917ae2f642ba85ad212e0f144d18071200201441044bd9808e38bc9e791630776135c038805100a601547679001231647a468c4bd781ea1194237969316d32da43134bd59f961684717802b1b7236ec1e084011316511440888c3042221ac3e890012ff607bc2e6909d09861a84af5820906460194c5d949897a70a0484e8bcf84fe09ec5e0cecf2b2240025dac0ad08ca02d25b5c0290f421e5c5b580ac966300a459893d9250d19c674e8e2f0b660df41dd87810ce2041484847819f9638bc11882390ca240bc84e860d2b0e56c48cb8ecf0cf6425c461859b0b825ef4a6b85e68ce33a745948fcb005202b43cf87cd0f2a266484b86711d9e462c68f90008ce31a8cad8902f1f963a74bde829904224274800915d0b8e19440f08f2b0f0219c2017c08d0c0e3c64313802f22890016717802907763f2c1228bb520aa040c10d91ef0fa21e843cb80ad000a01c25dad0911f9609142d08e2f005236e46dd8105080a2d9c05b909d0f3e1f3486988c3042216b4350915d0b8e4004261872522392ebe7878bab971640ba5d3c5b504be57825cfc033020e100ca2680b6973703ec4eb48ff80665e0c1c345a3877638bc0818b9b213616d40ef8033070642441f28403016e1e7c89f83870b46427c5c5902f0c1a556c12986550bde23fcb809556971709ec800827f17152e6e0198243080e26548a080b697333a7482a810300663f2c7c8821b03da5f343e880052b692e5e12f8b291c5e0e0c1dd909107ca2e543518ba50b465a548cd86df213d2e5608284032b192e4e7e58e2f0066101c4ca8245288a204c46182110f4640045988b8ba3163b3a5c4c3bf070d2e1e7e585a7006607b44c481ef041e425c80085a92baa17342fe83230e4e52625c1c5c725012dbe74e802920aa040c7e58f910436169ca9580b696d70014c024b698c0e40ba5b2cb6508c659ca4ebc3bf13ad2d9e05b91432ff5275e20185992b190b86082840505c2275c1668bb51706091411e8fcb205e453421490892002167c10c81ff2b1a425c61f8089174a0ce4b2242e1880a041433d8029078a0f0484b90890d42453484e8fcb0c0a09142d082e0965302340458b29205d2d964f0846913ad2d6e2d993ce96b30f141e09097040242225aac27f16a73b3c08b8f7696a3049c7bb4b49880a100c84d98a321112d0e3519096968304847bb4b3f885a2a5a59ec4050d1a2a2a59dc29921392ce654380db13f926e64dc902e966f2cdc201909b31ae422259bc40521212cd67178fcb118608442d4925d20012cbe2028b2e96670a447674b31811603dc0564b2f820a25c2596cc3503fe2de2595c37331221fea594d5871d9d2c9637f9658964757b47bb4b218192024c1b74b1f837a3dda2c6c287200110562c6841514b92c765298a6506a2292a58dd001053e4272589cb1314a52c665298b1786aa299258ad7d9212d2c4e1a68a4a95fb14d4b404afb85720adc4b64ab18cba2ac2242c16909092be6abb8cf308be33ea4dfc45f13bd1936330909c8b1b19344fb8a5d30d626fc55c858c95ef0a0481748a19142035406d89ca9143260c06c8b049087041c080810911411636421858c95eb0a6481741a9842e083c10a909703523f2a579c0d501b625ca2c6c9ff12c603bc2c64af193fa27ec1c28a0095df57b47674aeb85323b3a574c38514a9210e07788431d9d2ac6558865f15392b9ead5900082c309ec13f828102c11936326989b14b9) (ReplayFast.packedGroup 6 0x262220ad05508061abc84d90910d1a001420a9001050a3b3c08a84c392ee0ad453844159f96415420186af21364244346800500024f041208415098609c451944c38c26533c8d64415800a016c82a9097043a4244346824100020ff484e82e111d204541dd808688074154036890c85c34274848800103d73b3c51d8b3e80db571c002d05500020ff4717800500da07ac11890910212552474e8e990c1a0b8484b8221078a0f6c8c18ece87b700a404597bd27b202ba170d055000a01b40f582312a923a641709001050e42748ad8b2085c31734bc387ea83d701b40028e2f20aa00041fe90910212552474e8029016e1e7c3ca81eb05c2425c11083c5300a2cc402a8bc085c341541708baa87ab440c33942e180da000400290552a9207ac34e825322b60b820f5d055213a2bdc84e90551c5e424408482532b2a3b3c0968a3b085a265a036c0051c5e415400083fd213607ac74e80290486040c05b879f0f462184436909108461a34026856507b601b484b85950442567a036ce9d048600a400083fd020602dc3d1886d0f3e1e541ea902f0806400402a821500d9100e30985c72f0e08ba1edd09121364274bfd859d2f02427a1eac2430c0e2e2c84b868b0acd0df614294e11d9d0b8676787410b8e16bc9ab91030bf507ae84d800520aa07ac11898c9235a427489e82e0866758ac76742e1a112167c717800107fa57d484b82212fb23d544478bd483d7426c82a90910d1a07ac51986af2bea00120f5d0551c5e4244084909b0d1a001400080c304a225dc81786ab1266301482a417184f640ba002ce2f20aa00041fe8db91b763f2c015821b000a05c474e8f9116de040c84480b706fa16cc3cf87cd1312562cac790970b4a427c17081eb213a1824725869d0b8e1d441ea902f04f640040b081e11ce245d48e48333223a17da1eacdb922b615ac3a641eb850207ac81742e185e60df482a81712d3a09bc32581eb213a171c31b86b72fb61c9c8ce41eb851a44ac7674171a0aa3f2c10d802b07fa106c84890890b4e0f04a2283870462436c4098799250e2f62002c00107fa415484d8fcb0b420904717802b0436553c3e9886d21221a3431386030c0e53348174001800a00040b88ba702e2001400081eb1d3a2ca47e5909107aa0f6c261909705c208e481795871d9e03ec5cd90890b66194484e9101085a2d444b942e187b642441ea83bb1f9605c4002800103d63a74594841505c228ac20183ad08ca2cdc8448967072604743288444898742441ea83bb1f9605c4002800103d63a7459486a30b525574ad89089205e08e420143dba1220f541dd8fcb000a00040b881eb1d3a00c459484151b7236ec118824d176a40bc3cf87cd08064224aae83db212e166cac18213200256ac84e82991d9e455c0c191aa8807169c20188fe87ab0014000817103d63a7420a98a31692422453c8469077e2d0c54541eb84ca1f520b8c001000a05c42da803f03ee05c4002905504a62f4c8174171a0aa000400284151b7236ec7e5909103d63a747c88031098642241be955d0b66635cc518041212e135c1dd83d50b361a3c4c4821d29ce1f443e9909d0f421fe4304916d176a62fc2f38ecf011240042df81e127f21644385817089873f2c0188843000200142d38403173e02dc1dd879f0f9a2e1a0f5d055000254647678005045a0dba000c0051c5e00040f5825f2a923a74848879b172e24221ecd3e924ea4d82193c74325022e945ef81f7227a0eec17987150dbe0124844909f0d9e3c620f5c0011c5e00147e5909103d63a7459483d9212e0c9c1dd86712112169c5ca43d99c5e42440f58e9d020a00040028b291f960f144eb8177211216cc3c043278d4616a492e95b1200240bc1499169213907ae000800504ca033408c8ecf03d60c9c1f280470b66033c328809317c90c9e7679091000a10543519221213a44042168a8708c62a5a0f5c00500024244717841516b229e42318a7f0d46230c5094177805656ec4cc40019c5e001420a905503d605dc74e90910f360f6484b83e504420df49f484d723d20fa41d78001064e0b843068e9880031e6c1dd810300520014261879f0f2a00021ecce2f03d605dc74e800520aa0f6409688b30b46565474c45a3a12241544598e2f03d605dc74e879b0b46242689e9088916738bc0f581771d3a42443cd9055000a16d40ef823104a6168c817908906fa4fa4140909d0d3a171caba8bb921c50f66848879b20aa040c00285b503be10544b888b30806112c231908912e625dc9f4804d07b25e4c34e900b2d3607dca0a86d904a614041fc894124591e6e8a6908908060f0453c44c38462094c056808d205d0c9e2da81df1ffa1952170ca2b089628b20bbd05503d65564817800504d601140bb893283d741547178db91b763f2c10d82e101ea130c1dd909103d63a747c88b9916d642243e889892b06563c84b85a505e60f641e9909f11025f6c9ad84c5064e5f020f5ce2f05c2130c1dd8fcb20aa07ac84b83e5008e1e6c118936521b51e6e10d802b165e26620f5d055000a513c1dd8fcb043600ac6dc8dbb17b61e6c8448b2f2b1607ac2d2909f11022424bed4b2f8fa21e5c5a9479b81ea2f9a261ce2f212241547e5821b1426086c20a845d14290b8671790551f96086c1708e9d02062592170cfcb20aa38bc0028415019a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x189a003d09b00b6000c00086a10b8e03ac80081ef1d3a001c94083870006016c2d7832d205e171c350928107762f7c00083fd1b7236ec01482e10f3e1c9489f899505224224767828f22a24474843833903820d8a003c0390006016c075900103de1a847e582111c5e001c817827705223b3c08e82d2800f03ac80080391f96084471780010006016c0f78e9d0062426c12285c70d420ff488d806d1d9e440c02b808b0bf602d42d6879f000e422201cc0010006016c075900103de3a742e386a1213600e47e585af25020cb4817837f070f38bc1ee842286ff00041fe8055005202dc3cf82e0865b091c309901e85c3023411e80b4816f0eec3ca9805212100e6000800300b603ac80081ef1d3a171c350909b07fa091401898250fa21e8420a80b7205e446c5f0909108460414ab78e2e800f00e400341ef826a40bc5998135205e07ae7bb95ed051e421a09ac61310b503ae02d85c700061a840008db91b76574c104806500c642542bb867307e2562202dc135212e000c02d80eb174e38bc12f9549227a3a7484497d9165216645ca909081d7016c84e800300023f2c0758135212e07ac80082e11d9e561c81782391d3a106c0f790912112204434183bf10c662fa170c1eb163507be2cd83fd083642448448039171107ae84e8135212e17047e5859b01d6016c001800107fa07ac81782391d3a106c84890890d0600e41df83871022218c14c85e71d9e0b8446141eb80b6219c00141d7a12e00041fe8e2f118605ee07b83db078a424209ac05b000604d4c26800300b604d4800909d2b0e00da09ad09d23163b3c4338af481d73f2c02d800107fa04d484b859b02f640bc0eb9001042603ac74e84152976560a075c3fd083603ac84841d7a13a0a64767829717c657420bdcfcb026a05ec02d909d0006561c76784771f96425c2cd800107fa36e46dd822d0fd63a740098089006202d43cf87cd21a6230c1048205028b1754196819313cd04d609a902f309a07ac84e41358006016c84e95871d9e0dfcae38476800f44fc3e681d706f6169c1c5800703de11f409a814505e6607c78c437f80b63f2c0bd80031c5e2d141088867200105ee02d909d000600041fe823104ca09343218e9d205e10543cf87cd05326134767918b212e2664717806d823a0b5a02dd09d000600041fe909b0c0a016c118806d02f640bc0ed823d04763a747e596fb2d2e58b4af09097213e44f42c985c121120dec0ec417b846205ecaf084290aee40048c1803683b32ffc18084031e3105ee84d8fcb048a0dfc74e406d80b608c484e909b0c0a000c00083fd1c5e05ec036902f03b608f474e80452df6425c2ca85c1227a4224bec802d233e5a5c0f9909f06021ac4838406d800610a4036417ba136016c7e5823b205e0914118942280b7427484d800300020ff40bd9097158a21a489f81d90aca38bc02d984d0ad762d412385b90b76427c844916517fe3c6202dc03f1b7236ec214805b205e0a64767811d22ae021cae4816d09ca46aa2b2c1d9213a00041fe8ac510d61e84434913f00063d54844856520020a7cc268ecf048e58aa2b2c00300020ff4214913d205e097474e808d005202d20ecd09d00020ff4562886b0f4221a43e680031f96266471781d9205e0a64767841505c23a7220ac03122dd0b8602c8d1909e2278a0ecc00107fa2b1443487cd1f962664717800303b240041099825053e3a74767824b131907667e589991c5e000c8d295c910b63a74018975d06460624bed417ba13605ec001909d00020ff417085af0c0a10a4123900103ee2e9489e81d90b8a01248448f1906f6167c1878301213e100e83891650d6215ca0bdd09d05c20004001909d213605ec71795c7200200dc08e80591a5613c49e0808686ff048c01d911e82f742740bd8e9d08060dfc800440380060a7c14e8ecf1646421a1bfcfcb0056168400083fd23163b3c07b8b67212105ee84e817b05c340bcc2681eba3162baa0bdc00304960014036d001053e0cca002d18b1d9e57ac19482a1210d000e82a817b00da000c00281eb0b6a00fc12981f683d72f3c817417b8006514c7e590550806425c10e9091000600041fe817a80db000c002806d0462552ca29406da0aa427457b909d00da07ac3568003212241543438253146507ae0018005175e4152036d0910006415400083fd1f9601b484b821d02f7159474e841b01d7608c844406da0aa03ac767806d0e8103ae82a909d2316163201bc29f1d9d000e002905500020ff484d817b212e1a2c84886af006e3a74121810700064274ad59001050a3b3c4bb80b382363dda001c595158a2d9c43580030f4202ca01bd055082a00142b5817b0d5e415484d90970d16427401b82313192163484e909100025cb40f54037a13642741bf817b0d5e415484b868b000a105401f81df00020b84047811500b200942c68059213a00fc1fe8db91b76021c1dd84f109ca059c01b80eb2a02422417291508ad756ac800827b205e159e12891ac806f16545628869227e062401b417b882a001400085af2f92159c0bd85c7084655bc83796af30f105ee2b38415000a5f242d7803f000236e46dd86ab084655bc1ee85fb0bfe17240bd98788acf415420a80052bca094481795c717d9105684d905500020ff47e582412122100c84b84151d3a159608380312426) (ReplayFast.packedGroup 6 0x1ac65940298a0a5a4200fc01f20023a7401b806d0146100c84d83d51f9603d4000802116f62de401a8231048e40bc04682911d9e047471790910052076c20295e30f2500d65d180350c3e2dfa1eac001004200c4c1287d10f2e2dec5bc81db1c5e047476789c12121076e07a805500e211a484840a3806e0004010801f1d3a426c0ed82cd174609140558fcb01462dca0edc67b00da1c5401b80010042007c74e90012136076c7e583db08ee425c2e185950bca217c424880b131e165400080a5014e15ac5b441db8cf61c540008021048a0b8484b85f516f2263c848846b16e101b601b80010042007c74e900121360f540ed82d716f601b4717841513c2425a036c02901ea00040108b7b16f22df4261806d0f261e744058995211244f41188247205e023405884632121076e1ea80370002008400f8e9d2002426c7e598250fa21e5c24280f516fa130c0ed806d80aa01b2261c00100420eecbc2856c890b0b5c1eac0370002008400f8e9d21360f547e58403059a2e8c89e80ab08462dca201c01f006e320c1edce9d1c5e00040109091020a263a1eac67b0002008412298250b422d143e982cd10da2de45be898f014e2dccac2862b0e661d0c8e792ad0d7a58142fc8b4a806f400401b83d5042208647e590970b5e3ddc16b811f1d9e0a7c84e832d15a900de01b801f20020f6c1ea800100423a7484d8219212e1a84848909d020a101414f8ecf1eee047c4e4833d22a2108a01bd001080600dc80083db07aa077c10c90970d4216bc7fa909d2a420a7c5918ece88074004201803785ae00dc0edcb511c5d00de10882191f96425c0ed909d1eee047c01b44158b5e076c20a44038002008400f8e9d21360f6c20182cd174608f4afc902e8807400420183d488ef1a842d78415b16a6132201c00100420864848810513a227544e684d1264e21ba1edd0011f9608441eacc831c5d0c9e89b86752352456c193438b8a0621fa1c3c50528090b4e8fd85131a35022e0b481ca806b1d7c36f8e5e803f007c01a813520024274045824b05a500d601a9001205e0464599433396f6008450e40c799b60084553403585ae007e00f81352002427401a808b823200da01ac135213a426c049824b018e011c01d90891c5e42444188332803f007c12e80450fc6022c800401fb09a1a8484d9001205e3f2c84b90910476084c01a801f168a0a4484482cd2a363b3a1bfc6e723f614ec2bc8dff0a2618ea031c06321290dee091803b102d0c9e2e88440862b11b467742ed85da424a147c28f21190b862e1859b0bca5394ac142dd85c20b72176cfc3047640a2170c2e10426086470042e19f8638b41088ffe851f409c11d8fc0846f135418a40ff81fe3b0a0c7c18f02fe1312117c61322364e341174229a82229c20f9cafb098505ee0f982b5055e2592028c17b00a107ce50882b112d907be5728a7483db07b415782b1139d07b64c982b516f507ae118822883b716bc8ae41d98a9a622a0ebd381039507062e786788307060c75f827b1d75060e13f8f9482f704240818e9481d7171c2d785fc816b5384309946b05d9001e0038e2b0202378a057c237210501b6014807080b7073c242405783ba34ca028cddd020e3902017cdb71b5a11fc6a8401f877e2f5a003c10901fa3b32001c1090f950006001805b000e1a7c304801f174e097c2da8e2f0c9e00bc84b8001043207dc80080092b510006001805b000e1a7c00f825f0b6a1824327802f212e2e9c717800107fa552474e8b29005201448008055212204141e280af27b201c2017c5c7064d007e02d8003000e1a7c0008db91b763f2c00f802f1c5e56ac8008213212e16a47cc91692a9a0f7c3928183098900be7e586090d3e01a410888c3166a40042e3918b07a9007e7e5800700b6000c00083fd003e38bc017902f00ae3a740188239082a1e7c3e690d303da166c844909707ba45a202bd5ab20022ccc132898c805f001cb148002803f000c034802f2002007c817829103d63b3a00fc00700b6000c0008db91b76078c1269587045a1fac89b8ecf1d3a007c04d81d70b52171c9e38e4a805f016c00380030002174cbbc83f12b120822003c05b000600041fe909b000e425c2ca80351d3a015c0368e2f2122108c34485bb227a62d4b578231005e40ba045cad51d9d01b603680570006016c003909704324004ac884291e563b3c8178089852a421a036c0570002000c02d909b000e425c01a859507fa01b471795ab007e40042e1909108461a242dd913d316a08c481786070522189c7678869023a016443080870776179a036c0010006016c84d8007212e00d474e8595005201b480090910d120414ae6406d8002000c02d909b000e425c01a8e9d07fa56440bd8ece80af001c84b805b1f96015c461821315cd015e000800300b6426c0039097006a3a74018824507fa60943e887a1082a02d481780890ced00d62ca83fd026a40bc0ed8607006a3f2c022825d2d2e07cc89e909f21120dec02b8e2f2b5640042e181d880af44f48448f5510122ffc18087e71e3257a4838405180d2174cac88209227a3b3c02890892fb23d5401688130f3201c401cc0ff212100d609a902f0c0e0ff411d80391c5e56ac8008213026a40bc11d86070b2a4244344862710d21f34aa7803503123c6201cc59507fa26643e9886d13c2)) (q (ReplayFast.packedGroup 6 0xf5431d836d14ed18ee1ea863b0e991dde6398bef2e4e2c0a3a6c54f02c6294a31dc63b07aa576c9778a5318b62bb40cc8d890e830cdc60c463ba6c618ea338c7cf2ff118ee1ea8a530c76319a311c6231d5e3ab4b4c919487ab4d8c1ea4485804227ec4f984d309090f562ce989b07a91516aed8a5687ab03d4aed85450ce20f54010874114c519c601080f5251e0d2c3a6867115491d36010984b14c51d0629280210d8258f44fb454580421514547473fabb6316a2a2cbb318e512ae1d584d30a8a059437e84ab10511cce54d802119991c2e6728021155d1b9e587802114111b3e18597988b83527c2e046bb80423062358c9ef27f51a560108a548d0f00845314685a6fe4fb461c44778a4e11da341c35730950f561ea86048ce34dfcc2588b11ebe26ea31dc54f02c65b7462f8063113a211c19b964d28f118de0e789f68c5731ccc4e8a2e8c4f008429788148c33250c01088ca8c0b2c1c0108a008c0713544d945fd930600844b145f9960200844fd45f796fa037c55b45e783322bb22f2c7e91ece0bec79745d58aee53ca2e7c911317917266f98f5d043e3cb22e2cf5b1cc6040c6fa45c198d2592c2e045c3b12a27e22e0cb9115b916ee0388b0c8b4f008453045a5804227da0bcc56502f200840f9837882f300843fe91e714c225ac52b84672ca205e4567459d804229920bcc61d23ce05e42ce45a38cbe46022cec81f23ce5caa2c9c021162d16360108a388ae70594592456d8042295a2b5d383153515960108a5e89ab00844b544c387ea02f443b44858e621bec34a44778a5631ca1ead7e313750dbe0108a4a842b48540cc98b280e30c2447740638a4e5b5a001c0030889014e4e88cb108c232fa01cca6b12da113c5344003888612c4280855c800300040018b3d05ad000e00082d11c5e42440319097078a0004767803900a6000c118825f1f96230c4cc95dd00e1018e00082d1000616a47678dbb1b72093481780631359000682a8e2f000200841b782152002564484e83d5212e08843428b7a87ab0dbc10a918b2001085682a8e2f0002008410a8b7b07aa425c347909087ab00040108e2f20aa08544798b7916f623d41b780030b524244143846308ae42745b98b750c12171caa683f10b220f54922827b1ce2105c1d9902e86df4154717800100423b3c3dc8477212e08845bd8685213a1f641b74477800616a43dc8db91b76018a038c003300a01c474e802b2a923f2a21ed081211e0a5c813442d8e1e5cca0dcd0e3037110a625089e8882b183412985b5203d0b961728ddc880712c425f956a87bf113c2328cc6876711e439f83b30ef90f6e671802115590f5e67a8cf719fe112468343d58c12171c8b48673087a2db21d9c54b0eee060a1bfc1e306ca445209ec13d05d10df648186bb21c50c0e6768af885cb386411c8e00859705bcbf44247801a0ba202bc0571b2d01460288e1d1d0e041482541bf887e1de41d9945a8373382c87380cc828b4c8c9864089b13e3982002c647037d000e00180890fb2000c0028089213a051476791570afe5ee20a2c429051a4152002c00301121f640024065848a3a72002d09d00060224000802121360014032867d0cba425c5c095c52bd6004cb444065800200845bd86a5213a0004010918b2b8a3b3c0329091088a10b45ba4005800642746dd8db9000a230cae581452b91018e03195ea811340bc001808920aa06e4ac88932837302244dc9054811340bc00181b92b223b3c7958088837340bc84e8f77052e0a64577908681ff40b40dc4007800e03fc70e40638b9a57140328062845725c401089c883ef0024c5541db846208aa0d4c09304a251ca03bc4cf00ed060e28c809b0ced05c63bd8619250503fe07f904a816f1ce4a6d40b3a3de53944d140a38056577c8f7401f92ee00844e74003803e400405180b7212e000c0d4817120aa085c74e909b0d1642440838285132602cc7674171a0aa425c10b8b4502e2060a0d4c01f200202dc84b800320aa426c0c1803f0462632412181f728aa3a720c1d055042e426c7e58241168a09c4142828712023b3a001d055042e000c0d48b45050e42741238217030506a682a909b046263241218e9d28aa57ca001ce2f2136165482a868b000200847e582410056000c84840b7803e400405190552136000401080b716f61a34848418382e22d1205bc20f042a3f2c71785af2e765abc05b8f19213e17fc1ee83df2112124c18140a381461abc82a909b000200842fa8183016e2d140d48e2f0d56076c123c37d04e9076e82a89e3164106a62fa80b7030619ec848810905961f943e6913f23de262c7e59089229a452c8a886e3061a49e205bc33d0351028e35790552136000401080a3016e38bc35582851d9e02cc84d9055030642442e3906f2112076c07597c9007e077c5a2800107ae424484d85c720de42242008dbb1b7200845bc88f5131e2dcc22c837f0f16108c05e8f7716ea5814bf681d5031e19ac84f82e50d6654a20edcb4521363f2c13c8bd70776278a05bc183168a19ec02a8287213a424408482cb0fca1f348f78fcb01d602dc74e817184a205c20c1c2310486090474e95f51f95028e82a909b041e08540d48fcb1c5e0bcc18683012e763c64838909f026e16745df909120de4224200847f0f5901b60c18f4c806f00fcb42403593a6) (q (ReplayFast.packedGroup 6 0xf54010821514c10f5619e83d48803148460143d5842a31921e5c0210627006452e42158626006410a802114b90c4e10a830b8032318210ac30b042a1a1a184c30926810c2e6338215ae9a2164402821500424afc507421594a608543a0974d109a44bc17fcbcb15d9085610a8a5282f31bf429084d1178622649579735110e10042f591e718b6030c0bc42158e825d3442888470e2a249449184d1042a26cc16a89af17850b5626d815907960b9a10ac6fd2e9a214442384d10e2a08544d7871a842b08545af423582b2136cb34922f0706245462d4215ae9a2144423884f103e1484268961117864fdc63186bd18b24acc0f285011fb107960ac84db2cd248bc1c1987518b5068e0d18c5882f3133436092c5090101c60398f8a80b7135c47d401f8dfa4ee200cd89b068a61ac00f801900e2576c02d833d033200846718cbf046a274202dc33d003e00640388021042a576c65f89d1161a16ec05381cf24ce016cae4890b05ae30e4a8c898116f9007e00c80710e2a05e42709333089262540f28449003201c401095db05aa1b0417f801f2eee227c4e3401f8332008400f894f262a442cb8c42ff80e2112400c821505fe227c30142ff89c20664010801f1cba4c5466487b124fa44141d6912f09fe034cb0981b306b2309216ac19900421c2c4e98235814e4c5423387b70f52531a0f2c0710892006401095db197a3304c4a8627139105e60f28b84803301c410a8019157261ac3c5823502f20bfc1ea986b1572008416a83131b1a0d2c450819925fe46cc0d942d5b0d62ae40108b0d160a17f463f8659156e0ac421a4179846a006403880212bb605e211ac0190f160854c3580711572576c16a823505ff4d8c1854235a6c608d216ac0190f160854c3580712bb611f411a83d502924b8c41f87bb2e4e26ac0d0423580421dda0bcccbf2c4e0d1200cc071004205e4491801882f301c40108c6500e2085455c844930d605e411a936305a908d610a80710892008417f8ba3068205e411a986b03322ae424284ab1952272c3c989da8957008472e89b2890b0854038844900420bfc5d1834102f208d4360847d30d613840d58ab924fa140c45080ef066e5c246ab8363097e1c2476986ed0be659f2224c071004260ac576440981b612aa1eacab9004215ccc35899e8627008427789d086170b5430242ff8462626c1a342d580421cfa11acab900421ccc72e8950831f08c41a34019842a2ae400c82ff0d9d05e631d8070819b62dc9b540759d623b2417a8eb880e301c4c4d834480e3085403a960b30d6294c18980750a8a0854aed807109be54cc0bc407180ea01c45318b5d14c101d60e9807506821d0cc5280710356576c0668313031e0b541b18d570469063e10a83410e86629439c8535213207cc16a830b042a1ce4b7190990e866294aed93dd0b6a399a03ac1d3067a01c40d584e1031e0854aed844900ea14c40ac92b31c864ddc37586d9066e003c33783632a4101d62048a63031e15141ea840900e90f565388a6714e65ddc536418f867a01c40d584dd0812151410a95db0a8e298c224927d220a623c1d6866d09fe1404298965b2fee528cb0996412d7e5ae40c7809705ae1de494196e90ae207ccaed89bd07aa41641a98a72889310240388a630a8a07cc579844914e214f4535444980e22bcc0f981ab01de298c2a28ec72e363b7430e856487ab576c1ea848512d90f56aed89bd0ca60f54859862b069e1b044b48623144910260e98313842a2ae403881ab01de0cdc1b18d5715e63b52038c6370dee01c2185c30b0eb901c6038863726e505e6531934914bd01c631b86570a8a0854038817927b60c4c5008a09140e2814bbb89fa86274f6c32b9267062629cc53a8a6d14e25ddc5334313a93a10241898aa315020f6c2d18a9886275274204831315262a849c18a7c86270c4c37e8a4a88132acc557856b150505e603886370cae151403a8a7314ea29b4538977727b6299a03aca632bb605e2038c6370cae151410a95db15724f6c0388a011412281c4ff89fb15e2149436083ef0892276c03a96cd1076176c32c88210812186c3524071842a499c1a380710ac2158c16685030a0a12cc25a877b0386121c9fc87959eae03b67a4827b1ec101c69ed82151572016c03880591f7203b2189cae9255d0c2e1898d7085ff473418582ff23b11e4e88593148ae700845f88e5d15a108562b9854f042a058a3aad23d2e221aba39fc9571375085619e82148c77008439f42358a6a151c6de8ea320ba090c11a90b30eaa40c22b9ca6514a6085431d92ef067627dc2b98a4a8f031c1c1b2474da6e6137c2fa818d23d118ee4878214890b2e8c32989532dd903e607c8dde842b121431c863b0a6a08543c046838cae2e1231dd86b042a2714242854f02c6085431d8bb3042a270a31dc1e51375121610a848530d625e22e1c3571655121610a863b2e52576c10a86830f2618ec3a6883d08ee170c2429895141512160e993db01be12123c9c6830f174bbc1a2468394c21e2cc1582152bb61a0c29897ef12e2258c4be896d0a565434b1e46838f1660ac10a986b12c625f44b6868313751e2ec1582150e9a14d43c0d7ef0c051d364bd98950dcd18ee26a896c8c47576c054862287ab194c4de8eac842b576c1ea863b19d229cc65f982b042a2c3231dc5a707ab) (ReplayFast.packedGroup 6 0x318c050924f0572044a28bc5150042148c3698c5c8a2b00844918769072211f42e743918e8a0e440108c6518be51dc5ee412f825e494a1c8c4e70e8a1d040b48523004224943018c5f17ba073419d81490da2306428285110a2e066c173815d00860e4436781a10bda31621c8c51518ba196c62c83913152316a32dd3fd2ad2316c4268f63104a47fc32d8c628f17176ca1043c982d207341e44745867a01cc3a081690a460084492860318be07340a78c590ef203940e185050a22145c0d08c5b134a1d123a0c02118d2189e313802118ce3194010815b17ba1344934874087035e741c0477998ca3164c438c5c8c4f00843138c688d9b148c48d46278ef20cf431384e702d215342918021124a319c5ee88890da6317c62e84750676306493484cf18b217d4b3f91e12f261b3438092508ef30084634833d0ef2173e01085cf0c06317c19d892c8ef313240108c6728da2f72073c4e70bea47a4041807d004a039c1fc93a08da70364369462789ce0cf43bb854f0042148c634834518ce318c5ee873111123b6462f884f0c4e3ddc00091e70a6e06149d887488eef0d1487a86028ee70cec60c417189b603c432096c30daa25fc29c96d108ea05a42a684bf28fa05c41248e790d4d1dae29c93050dba0cec3ae8517030e512a3b3c4e712ba1c0cbc685250e591ad616691fc821f0c449d380d3054e043a1a0c341256a188a1c0c4e5097e14dc1c6922b0702108435a943b12411cfe22c82b101b2617a376d1b128660722033d34102a20214a328169039a558426d920900cd055637e981c80cf2b8403383290d25053e042934109ca05a40e6920902aa053c19b86ec8e17118c22b8945273632da088c2b901b20442376c69300cd1bae5e4827880cf00948b880668db3154423485e12aa91b460e6944a8d9f039491846938a9a574434996a48d9b1c149a646b188d6116462c985518b918de1c683e68c57436c8428f90837719a433281ba82e7190416680c30716372a0b7c62b098205bc0b9462b81ca482456b462988d21774a4746238dfe0d6c3b942d38c82030c16945fd80422d7a277c4d90dc613ba2f9d14d0f8917b69fe8c5a8b9f224445e44df8cf6173a170c21305c10e061c084de897f51f425f44b9897247ea2ddc0730ecd0f5e7f494fe86070c0c1eb431581ea0c5211bc531046d168e27288ba83ef3f240fb458f85f21b3217fc6e505fd15ee98d8e0e8ae70064a64431780e60c5a1a1c07306850d1603983448ae3106c5ad456b8e761b422b2c073209d151603998268a7b0064b8645258bda3852277c0731065137e468857a897f23443e444b9a8fa3a0225ac47b18ed12ae10c9116860b0c146da44a3859a35ea24ac1cd2fd512161fe893888930064843439d857a469a1a0c35b0b1d0c261668bc48553101c314412fa56a1ffa039c01900e604bc52e41a187e2537c4a5819d033635dc012412f80320c1c039c073004204bc1a081a1144e4c6c52d84c90a3a0aa458992068553008499487bf13ed0686097807300420d0451382a900e6008418481a114c10d762288a58861301cc010812f06722c74903931b14b50bfe1ce84948583008452d41cbabe2296a0d0c021162e0dd4a0c8a6480e7294c039812f2636317c86e884d225e029619b82ff183101ce0978341174601cc30180a50582318c98d8c5f0992148c86e884f10a21ecc42381a70342065c27c81cb18b6245423f833d066e319415dcbc31831072e097860312460cf463281cb097231a20e5c12f0c7e14ec98d8c5f21ba21348ff816906821bec9d2876b069619649ac81cb01a60aec62e915907e24d1ca0a80470d610aee097931b18be13241a08ba308b2043c15d8b5e80e704bc1608c632636317c1a08ba30612316429190dd109e1ecc40f807318b602ac949845d070a4ef2039c1cd02d218fc0398f8a858304bc98d8c5f099205a4291834117460d7430180a508de0b043f88553021e065c27c884d10a2034c3f991ff108e072c1a5833d18ca4e946348361183254545af435d825e05a41a08ba306120cf40e68c5918ca17740399622868f0d1c2348c5886a31964a40434788ae118c62e925f18b5033639c80cc844f0d5c113412f868e04bc63343478042298c097c12f06a1085661a8021149d04be10a812f0b3a08540978c68846b282c0108b10825f04bc290823500422b2c4fb4235825e2bb40bcd3ab14a504be09782150b3a04bc10a8c68825f04bc11a80210fba25aa097c309042a08d41ae802102f2296c1a38a55025e0cf452b939d14c10f5608f86aa846b08d42248731042a0d741ea423588921b8c5298485046a26ca242c449042a0d721eaca5307aa26ca224c33d0e6231944d791ce86bb07341ae4435846208cc42e8da31c9e54ea119ce670466374a218ce85048a3ea2039c23100e51006584802114050d7619b88e506ca14149ac417982f20d4600c83070625089e3fd84a3225e47fc27684eb2c3905e60bc873702f2298a039c22700e505e619b817885ab06c452f417982f20b542b2802114960d44398843085ab08542ce8179867a05e410a8c690e620b5460c84d115da49fc52942d5987229cc586835d21e505e66318c19042a14846348179112e2e8a0bcc21518d21cc4632892514a6248c1ea89b305aa2e144d7817887ab319426884010d7a08d44d74215867a)))) (q (q (ReplayFast.packedGroup 6 0x185cb7183b90c925684166832b0606430485790c3217e19f455a4137803211d473c81d5230a04dc367ca0f0ce3016c0b14137846211f4ab186711fc23c8c09b90788ce308c423a847d0d9e37b47138e0905ea19c4bae46cf843e08648898fa08d63055c24886bd0a724c1426d951129e2013c4688027001a4c6c23e8dbb0eb21ac41189135029736146af8dd11b4e04de09b85a105ea3e040a546b18d621b3a369c5090a721d8a367c5490a96151c16c8bb7145628d451b8a310a3e1beca4843fb8afe1b841fd46cd94ee0d7c4fc46b19b0a579c69d46999ce646847d2465d8a6e2d3a32dca5f08c6295a31ec2b32bf518de9c987f6862b0c545b289d9137e27a2313c5392d9d17ce48195068bdb136c8a895112d0a2d3a1c7c38f1c81173e37d84d1291e13ac99845c99b1e517218ac9e5062a33dc2308cfe8b135c5407ccda901f1145e344904c8a2b375c6e0847f1ab913be0a88140895f44bc1af95ef2f29120e32e924f25da4f12213c1ff24a60d6cb519885115504be1ad865d025d0e4687f94d283b3143c48185d103b1091e12394e8871f403410c90be8443249cc2b41138b92044c6f782211e6d05c602585f282ab05c40aa97df13090d1e266858885771374b204207840e57acb5285750e0a5af439641e5a0ba38e40818ea28347392471e847f1bd905c60aa8e09041e385a0aace212fbe3eda0a2ca47148a612c52441138b92087410d8df88223115c2378972821f190cbff84ef0d5e2efc1c697f0802b005421340678dfa1c8202dc05b021e04441c881130a460084491892518ca31a45ee82f100ce3174335933f279626cc60c81a3108a1bf463394910a720514c53406780b6044c0108c6905e22f741c88c651246043c26d81110a9a148c03380f510de213c40f815518b20e0462d987507061b346338539071e123a0aac391004231942918111021e044c634805b17ba0bc4033886f109a20944928923075607946338e59068605c40aa41e580422f741c88c65255a13d44ce406789a22494491806713663164570956906c2214460c8847158e2f0c63386bd029f4b0ca12405b8042043c98d84af12460564088839102d215346328c6709a25d344288847029e317419b8c1916be24949fb8bc318b21af41d6916b2f26016c941414f87220084632810f2636319c2918111095e053cba68851108e213c40f84d103ca1af415d4155b18e316a0a7c0671366316419b81cd105e306462e815516bd043e1c88347021e053c994802118ca317c60c801f17b9053e0878391022600846748cd922222ff2087c11100e60d1c24197af0042248c0a7839118ca1344291892518be316c23280a70a2a317498c810f264631643bf875e8a2b029c01085230e7e2d7a0a7c11100e60d1c010811318d25ebc491892518be26cc62d81cd029e3164b5894c0895f044c010894d0e81068e232846b0346316a1a3c02107223194633974d10a2211c62f888917ba13444d782bb866e0aea088c483072200846328c6309a20d1c4d9846f1db2213c42888470a2a11d426d81110a2e31641d684af2c262f7460c8ac71786319c35e84910c7a48ac0a1838327ae316a28bc0210906318c1a389b305720e446328ed910a621d4428884717521964a408c190dfa498a088c5150042318c1c88c6509060d1c4d98c5d15b6316426d80211db2214c43a88590f562134412846f0572197c06c81110f0a10dc34c806918b60ea42ed86368a2b00841c88c6518c6120c1a389b31db2213c2f58c5f25c62f74428884709a212be6318c65066e14521a3c3910042319426889251246148c1a3855310a2211c2578ae106c2145660c97b516bd12be29183910042319426883470aa62144423884f0bd624944918c5f25c62f740a7833718b230649fb8b5e8907044c1b643918722044c0b4802118d21c0c2418c5f08ea1ac445c83452121120e089802118d21c0c491839109ce148c2648483067a1ce49f88bdd0ece19640a48d7518c60ae462d846f0a76154c9b784af10a5120e0108c6711120cf45ee43918eee139c0898021124626cc634833b067a3cf460c8b5f0ece07fc63183472019019e491806713650e3e0a1910882df625c74641138ed2153429180211246189c0898c650df605bc07a9527109e120c1c78c5f0a2e0e0462d8465014e0e4435e9490871f120c272802102263194291816f2a4e21643d5884f0bd6248c3b48627124a4b8c5ee80730a2a317428b9793071e316c2328b5f056255142e780690dae402c8f445cf875a4f24069953108810e3e03984f10a7645641f8863f0cd20e3c4cd89030ec9145e010811318ca148c37d8c632a6e2d7a28ac5230da605ba241c02102263194291952710a2211c37d8c5917422d7a1c8c4db092218f40a18383277d05be010811312461da4313852313660e4403381cd2636319437d8c590c52318c0b787788227008449187690c4e14540898c5f2ae61b7498283830286120c62c922b2826316a241c02112461da4313811318be4c140a1957307061454291888308d6213c3d993d7273e316c5d1864b0ed5044e28b84e70a46008426490dd109a213c8ff85eb02260cf45ee814909060e0c5938c6324a61dca089c5150042316423590dd10a621d442c87ab109e1ecc28b89230ed2189c19e8bdd02924e7c9c293fd17460e0c62d91591b16) (q (ReplayFast.packedGroup 6 0x4c6c013800f013e0bbc00a918d269d027e0b6847509b6009c007931b0dc21604177832107d9003e013801109b611d40b686e10e2216142c1800f0156111c19a854d0a0e142c10180ef09de0b3c012813704c2092404f4137804e00440b6871101560b3c16b864108ea136c37086d3088d02ae0138011059e009c008816d0e2216142c1857f0aea02ac13182d7026e0da426d847502da15342e58711098a174401380110d4a0b5a09bce3f25f102ae0b6847509b61c44008802705ae2e7426285d10b96468a04ec02100b63182013d31b09b6004404e93050156003c29c9377091e009c09b941d028104de1c587628157049409192f6813b009c98d853902da16142c1800f09b611d40a881370156027209bc7112c26174498640ab8156004409b81418c960b4209bc0ab0a725fbc26d847502da1b8498d83031b9204da055c0271b76009c0a880ab0a72160c2c28e590c7e4c6c09bc16d08ea136c38884c5076e46ac0a88f4106d24ac409b40ab8b06161472c800f02da136c98d853908ea02763b18e130a120f248d583691e81009e19d8011004e17fc1668342804f14e40b680110e22003c26d8475013a174426280ab004e12443ac82588157136c0139376813b1c440b684db08ea02ac04e84c50bb20cac28583230281027605584910eb2003c26d853926ee05c4388930d06764c6c2f6816d0b0a160c00884750dc20edc2eb86a5013a00941a18261070e050417f8127023a070c190837b07463f948648213202d0e8e26f83a30b2642ca1d1c67d0cfe42fa1bdc3db156a037c30042ff8d4a175c1db816d026e37f40cf9563064219fc55a9642813b02ec04e40aba63605b40a8832b097a0edc2eb8189026e02ac3a982fe815705440b680110e2215d400784db0a722d3c0559258865705c4388931b0a7217b40b685850b06004400784db08ea44ec26285d9040600941958b4f0eba098ca0e82d08657142c283875905b20dec08e86a53172027a16ccd851b9a087c69741718e2205b400784db0a7211d40b887530eb20b649bb832b098a37543528b8e865705440b6931b076e175c0c4813705ff62dc7a042d98e2205c43ac816d0b0a160c008800f09b611d412c84c5076e0b640a8848b004a4c5c6bf42d982da11d426d8711002216142c1930d02e21d6412c84c5076e003c3528333127607340928d1b070e0fd401281410642570485890ab21690a9655b802113e109662838d6b024a346a0b8c53902da00443888575001e136c2488b4f02a2496401380ab8b0a160c23a84c5076e009498b809d04c60d0a04ec3f51a35004626d847502da1c4498d85390bda02742e591ab098a174400884910312212c35683332f8641ac864868f218500460b6847509b61c4404e84c50ba246ac2e5931b0a7217b400887590d4e02ac7db906b1fee419c83482130cfa0cca055c16d08ea136c388809d098a174400885cb0eb21a9c8d5931b0a7217b405583332faa431c34090c8826f16142c181cd241218b2055c84b031a3b9a04ed31b0a7217b400885bf063202ac3ac809d026e171c6cf8d91050e375209bcdd11b3e36146c88dcd0b2a09045698d2f031a35aa04ec5d30b9a1a9c6cf809d1b0902ae2488027830e35aa008c16d09b611d400891ab0652569c6d540119b760cec013857b0e22003c0b684db0a7211d4b8985cb098a0ea42e883b701561af400881371ce60b645a2884b00d20624958848f134e0e0c51a8a2914665d2c56083cc826f0044013833b08ea136c0b697130b961c4426285d10af614e484286a71f4a2d1c5a28fe120ce083c8094011801e009c23a84db02da5c4c2e58711098a0edc05585850b0614e43a880110ae2435c953848e8023003c013833b08ea136c0b697130b961c4426283b701561d442bd8539026e004495882a4826f15ec29c84750c7e43b4a57984712260b6451a8893146502ae2bd85750a7212445a78151031249644258b450156106c42e8912815716142c18e73262e1a62013c0270afe533c98d804f8a7217b2013d31b0a7217b4325800f02da136c29c8475004e09640558b4f009e0e8a055c0270c96190438885850b06003c0b684db0a7211d43a880ab21ae5c4c2629377076e0544b2390d0815709646cf8d952b360a046ea409d9baa373410e8b8e804f192c13780270c9605b426d853908ea12445a78171009f5c4c2848760804f003c29c87511b76004626d847502da1b8404e87110b0a160cb8984c50a324ddc1db809b254d003e26d853923ba53c4a8880270156003ca5a93330001003e007816d08ea136c3588711098a174429c815705fe02ac982804f1cf200448d182d68023009c09b9090801f003c0ab82ff09221b5400880ab0a72009c2f9419f9136390209bc4db02da003c00888d10a7253c4a88815705fe124436a8027015659ac02781d327d614e423a83030dc217ca055d363001e0044468815705fe12440138137260a14e4027847502da136c3588e792a2253c48ee800d263644d405541378daa14e439c870f0ef625fc337945f0ec502aebed8a23015628345218a49147e291451e851f08ba6142055c02111863a740558b72804f0d0c0ab84910eb21d4c00c82ff260a14e4027847502da136c3588e790daa4774a88966b11a2009c008800d001e002c004931b226a04dc3c4819f1ede0fec2c8861107ee) (ReplayFast.packedGroup 6 0x18aa169c2d3026d05ce0b981368f7308c4a4944c3898604da193c231064d0df61be81368f6f08c4af040b7816e04da3d6c23124410f6611883d88f5708c48e847a9846226f23d0c8dd026d19263248136800b001409b479f90ee04da3cecc0b026d1e6eb0a81368f3308c4bd4479784623f720fbc23103ed0c2618481368f2708c4815478f846234723c4c2311b8d1e169af81368947128c09b4781846257da3bfc2310fd51de61188f848b9b173409b4777846256523bad7ff026d194611886508ee708c49b0476b84622e9230ac2310c291d86b8e81368ae715cc09b4751ada204da3a2c23110b91d0611894be8b1708c42c545098a1204da39fcfb1026d1c8611894468e2308c4af2470b846257d2382cb9d026d1be6118915a8dc3559409b46d7846254b2369c2312a5d1ac611894f48d1f08c4b154673846252b2337c231235919b611891368cab08c488c46358c6a04da134c269026d09ae135813684bf097c09b41fb846207ea131c263026d096e12d813684db09b409b426784ce04da128c251026d095612a813684bb097409b426184c204da132c265026d0316062813684af095c09b425384a604da127c24f026d093612681368497092c09b4249849204da05ec0bd026d07d611881f4859f08c416742d184620b42166c2cd026d190e32181368ca708c4329464f84621952067c231019d09e613c813684e709cc09b46478c8e04da0f8c1f1026d09be13781368c9708c4327434384620d0a05cc0b9026d02fe05f81368c83192c09b40c3818604da318c05b192518b6c1880248c4f184c214425984b2189a0ecc25903b1185e12c878881cf096407341bb84b206ea0d0c259034105ce12c817286fb09641be41b984b206e20dfc259037d0dfe12c837e8c230964a9041d784b2075a307c25910010b9e12c82e6834b09640d2415384b2054a002c2590009180612c93168be7096498e45d984b249122ebc2591aa9173612c8630892b096424a45bf84b239622ddc2592701165612c92ea8b230964c19458384b216ea2c0c2592f6115ee12c900a8a7f0964b3b450984b2591a283c259278d13be12c92548953096488a44a184b2240a247c25922e5123612c91c889170964941444784b248d2218c259178d10a612c8590804b0964012423bb19a30dc11d843087f744cc0b843f7960600844fe43f58042066490d89d287b736646cd8d4e87a33abc4828ea4879b1fb47be43c99d563f8411c9036878f097489e40659f96019484d43b9878e0ee41e4844f08b233fa1e4c429078f233c1e3845708b6277a1e3c8cf13ba11bc67d43b99a0e12842328cfc876f006490c43a38e061e021cec641026d0e667ab8f3b047239b21bdcf3b1ed20bdc7c74355a1f23d12195cfe71e510c0e0f181df2d3a52bc09b427184e23e9409b41b58ff6200c897922330b206d217fc50329c50b7e12c81e328e10aa69d4883713b509de15b8ba884eb0d2c3be870f1aad09664638021124901de0b2807684073e7409b41c3877e38ca0d8c2f11145067e73b8275026d065e7d58fb505f23bc20b8c2772a7a04da0a7c14f06a6573a0a7caff06aa2bb20a5c2272b7d0506bee8f3a826f289c0108ba281e70ac41e840f18952470a066d22721e259c2008c011018f1e3c462405d8bfa283a00eccbb00422a2200bc021150d0046c62800f002e1ce429c847509b6584c387854b230a4c3400e860f0cda004425a86f880231ce429c870f261a631423a84db2c26003c00b801d0c121d7435e854b0c1e065c336877d0696461419d80c70022017406680f1140e5d044f840f181e25bac55440f1ae9e2bcc9cd8b390a3e520a066ca6f14e627e453584d108ae0f1a02ec7390a721c3c98698c508ea136cb09800f002e0074304875d0d7a152c30781970cda1df41a591850676031c008816d0866279c066802100ba33745bc8cc72dfe036ca15888480bb4c6c29c85ed0042136c42a8143091e017497b918d0e1623c40cf929c819b00845848b05161a2adc291845709a259d200ec673075a0072063c7390a7200643b18bb901e251449864011b18a003c008401d89b603c42c88bb90daa0d0cb0a94248023005c0d88010802f1ce499480cd1cb2198c1a1864125490046c6280170022232416f8a70802f1ce4c62870f02da005c99480cd026e4cf43be88d30642529200bd363018d0046c62870f02da052c00b801d0022479446b8361263204dc45f80f3119a0504c68414bb18a052c190836114be5294066414baf42297a0a0c33b258e4c6c29c85ed0e72003cc62870f0a9605b426d8475030e0634248848f235e1af436a91992226212c153814b02820d2c8f296a1066a0e742c8414b91b20f6c994932b0199050626896fd06ee12a4401853f2446155428f932913f904de39c8e3f029d02ae29c86e50eea0e642de409f8b4e3192013c94700b62322008c8f300422302007c011001e0ebc2c085830afe161480585a308ea136c0b697130a9615341b495a71ad1004623a84db02da003cb898509002215fc29c8027013e1d84131848c813f009c007875908ea136c0b68dbb2e25009e23a84db02da003cb898509002216fc29c87430ec613f46e883bb063211f41a1823104c2092412d8d3b1b2a361430380310b420aa46e1848b02960c8c1908d911b7e2b4cad78d2f04260f746e6400f8b02))) (q (ReplayFast.packedGroup 6 0x21343e1882b2d16125cb9047298676139c1a2872706c646e42e0872903fa17f4039964304b65f2a0fec1fd126d1ca619d834506c646e42e0818d031201cc01b833b2f820c1c7b28f3305ea3ba22fec5fd05791bbe02a80a28daf049c09082728c9b00841e589f684fb09f439a42e19fae0b84858463189ce1cb22e8c18d0dad15960c5911288cb062442542e1a00e0b84751437d86fa084c78482f520810df67f682f51df50bde63989bb08ca113c6824005800a0e741a242bf83aa1742134c67102f5065e0cb826384c63c1417b8f0a84c70bd482141498ef61d92002c565029200141348263060e01cc00c837d039a0afc17891850c6a17940f9c1f3004218c402d82b9139918d603997c0857f0c1c039867103e60afc2f24565800a09a41a283070eb20caa140cfa905023c0a1bec149000a09a418382570dad0a0617d903c84af4d6c35b94091bee07120a4c00504ae09a41318149031a16543ca83232b910526002826904c601cc0a4815505020c8cb194281860e01cc19596b50eb21594889872909b61bc20a4c00504ae09a4131830702921f4432686351e0609f4140827b04fe3c7c7938f0106fa3ac2326c30704c609a400287d104ae3ea413e828104f609fcb818fe51f420df475c4635860e098c13480050fa2095c17a902304fa0a0413d827f2e0641f47fd8ec906fb0ca49fc414982920afe3ac83448293001412b826904c60c1c039837d0322179415f833b029258cc982922f21ee54cc1b342bf84c609a40028257057d17967db8f0d05f641b215fc30700e60cfc190832321ee0afc39a437d800a09a43774149860e0df415e814900422dda03bc64d057a008455b8b5716e62dc41ac80768ba317947708eea800b00140a1825704c6061c2e886350c9a0af40108ab710aa3d5c13e8f608c6b01cc93386ce8ba3061c0c4826904c65bda089c11306fb193415e8021156e1ef45ab42bd93e20f2c50840058316061c0be825704c600142b28fa31eae35ac7b087d704f63d22002c005068909b618380730fca5eb2002c18b030e06240be826904da098c03980c7060e487c15e87dd000a0d943e581c90ce22c4c3f381e501ca25aa002c6350c8e001424584c50ba20df23f3c2d50cea2ac47f2907d05ee433a15ec30700e60af46d287e59b060bdc6eb47e3804231ac66847dd9b4e361417b8dd8827f01cc09f82e88fab17041b390ad1e360bec7e747d1927e3c323e7c5c12e091506195818706f50cae1958fbf0a8241fa3e5c5c106ce1ede85b8fd705ee41d23bdc77b1faa0be47dd477b85f60bd483947659e223bd417b8f1c8e6b42dc7eb82fb1e3d1bbe18386d7a44a3cea34fcfdb1e420bd483b46639fb6431417d8f208a830bec789449d8a821272300c67b08c6115c00b86008c9b006455e83cb16f1190e3218cc708b62732321c46f08ae272a300d51f08ae32da2e9c2bd1ac2352417a8d648b2b0504183456195ba27e400f8b0c80df3adc7e6806f1c0510767cf8eef05f23e4a1f9c1031ca90f2e1f98021149610741e58021068a004452d8353240d141e3a18344883b0f2c0a5c02102950fce1f98021083a052e0a58a64883b0fcc0b2802100322c94555415182a200921f9c021003229741f980212e3e29821f9c34f068a008400c88b914ba481c52d43d7a46e144c4514309834a1652183c07305cf1cd451c41db839a13ba0c7c34d18c104c61838a5c821f167c8bb40af89ce0b9a036c57f07e6141a014c029059a1dd48a8806d021e452a036c02901860b343ba841d025a0e341844029805218fc3bd802900da18fc20e86010a76300459d8b4d05fe59ba036c53b0c7e300421182ff2d2e2d343b2402980da30040b480af1f5a552401440af80da10746008423174e0734095406d815e10740c785611a9a016c010806d0ba6572c09881d118c102be20e86430ac235340ef818f0c02076c58c8f2b07ae40948239129015d190e20e818f0ac235340364561883a1584300c045007e04b22b0c601167616bc35441db883a158405d81db3006063c07f41db8ac2190c05d866303b6063cc644643818218022b0c5610e8a1dea2b0c41d031e04b401f8601033d107606e86d70c861dfc2b0853b0c9a063c08f841d221919362b086d7082e107431786430b6a14cc28180e503ea1edc03981330d461a7c32646d78dae1bbc08b877b9802108a377c6d71802158429d86d7031e108c08c86ab0df2264236bc0dd01c2077c3ba804d004a1f2c8a845618ac2003430086d7059a1bbc3ba80c307e6454403997b9033d1b5e2b0800d0c02300459d84230b5e046435746018b6a2cec321456181ca037407081df004a18043e7804d007e1f441f9877508461dfc36980730fba1f54351811f0ac2193632686d70ef519361f287e300422c5453d864d15091f8e1f287e314d6299c53b86611c8d1f8e02d90891ee232b41df90908fab077c070860101ba009402687750faa108a3eec69f22191f56369807301ba1dfc88647cf83be009430087ce8fa3144c28180450f9f013421047cb861a0c049b645998b320f0c25547c99d22395c17c8eae8f8b3c3482282f920d90feebd2864e836b0d4c06a81b5242d096619d921e846308c41fd413784b204da34cc2310d311efe7c181368f7752dc09b46ef8dde04da087c10f026d1bae37581368d6b1ad409b462b8462) (q (ReplayFast.packedGroup 6 0x9e206ac16314ed032e1098e10812f0bcc0b14061950600846594053b05600d6aed80b51572626c04b8053006a29b45838cd91d52335a01ac0b514a602d457680b51366626c4db84e10a6222d455c80b500a6038c38a80350032029c06a80eb19d6018409d8e9480c32ae405a803500c2014c38a989b19d6032c23a84e10a8e078cb2a91e107264b54a6a807d17762e0430798d51c9a07fc61e40eb81aa029c0cc86fb242a6194a17835f0f4a1ec440e87c7255622c40a193a50ee21d3c27a86590706103c205861b08c21a9c65982a70215038e5818a691982330ca1a89c880a7025c05a80e300a632fc8c88c7281c729cc8c88a6c80a700d4030809701c602d455c805326c60cec5838cd9137632ac1b5835f01aa029c075405399d227445868053014e066406a835f22620ac45be40e389c202d455c81e32caa1d348f0817f030a01f466a918731aa0e4cb3f91010c1e1acc877409780c200d4071809701e602d40a28cbf160629a4653819924360cf45f74145812e02d455c8145046a29dc4ea8ce9196a066405388a7067a2ff20a2c097313602d40a2898312da27444e383f5067a267a0a2c09708fa02d455c814513f22c344d58b011362118419d836b15ba0d6c85094071d3d051623e809701e611dc05a8ab901aa0d7c0a28a7314ce11841c2833b06d63b44850965b074105161af80d50332029ca3f81b281e7626c05a8ab90dce339c53a8ceb1982274c3a680a701aa0d7c19d8cb306d603ae2308ed122fe3a7a04bc061313600d405a8ab9012e1b9c53a8ceb1982274c0cc98650f8220640718cb3112a2dfa071c18d2ca9025e2708035016a2ae404b8c68819708d44ea80d5198605b40bf816b06d630f4b2a98d506b204ec7684097812e2bb439886fb0d8211f423b84cd242a50bc9ca883509ee0664253848114d206b41c191e114cd025e39885431392260c4b696d503325a0a030d89b016a2ae49b9865700c227544e98983137627441af984a80c3195cc4d80b51572018404b8a6d160e3364a1a8cd6812f626c05a8c6700c202d455c8097160629a4a1a8cc2812f0184270855d0a024dcc05a8ab915da1b04266809714ee1b34c2540978332029ca208485028603aca3a98d5274101869b9809e806b00d4350844530ba025c2808df0806b626c55c801900c2032c01a80972cb61bac7388200806b00d40a28440806b626c03080cb0032038c375800b04f2534c2228659075a011c3d080b5157200d411b825301e6330c65a8cd9170203541c2806b1bc903ce05a80610032626c06580e30f4209e43758047075a2ae422286590016534c01a823704a6088c1268a6d01e62dda129cb03160226c455b84610562417a126cab9016a018400c989b0196038c3d083ad088a1964375800b04f2534c0238035046e088c1268a6701e62dc2126cab9016a018400c989b0196038c3d083ad088a1964375800b04f2534c0238035046e0934534817b069109361a38731016a06643d7921b049a30e419e8bd0849b0cdc19d8bf8846f27544c1896d138e26ec39887af0332486c4d48337133d03ae53380eb196104ee029846114ce17e4075d435196900d66598cc13132274c5bf80351c7503a64fc8b0d0c0a18cc56840e3957239c422240cb8c1a1f92030c06103c6032c01f97c9067a038c88280ea81c7440400a8acc8197032cc4d80b5157216244e489d513a6260c4b685430e620664071833d13a25b5445483ff26c626ea071c9d322a2267cb788237138e486c4dd4061812e018205ac0b508e6025c071813b00c303a4030824c840337c40a2c50130b9038e07180b5012e14cc1f8879f0efe4d1a09dc201059a051409d9363016a44ac91e80e308e62ae43558659004242e454885c307ed09369d697b8840302d433687930962080408f8562840302d404b86b0828b02d404b81450df21dfc3524145859a051412986ae828b0b3407180b500321eea09dc2010169038e05a80e3027602d404b847307e25384bc4413b822e030c37c937481c702d423980971c4a038c34780be81c702d423980971c4a045c32b86f726e6038caac96bb15725694010801905be13840b381952f6604ec378948b028a290205ac0b50cda353422140b59572167455c84732b4a13ec1d680b50042088c261824d26c6111432c9853115222b42f587df054628241fb8a0113b617e2151d36300420a8cc35897b12e225bc4ed89ba849b2ae423995a5049a169a261ca3b098619da126c4450cb213ec1d6824d26e602d42398ab926c625543aa802103a605ec29584f312e226ecb69896e89e71d5401084f3151e2a0cbb8846120bd14ae11a8a9112fa2a141a4c0d508c23b12126c4fb075a11cc55c82cd049a092c1a4946b0b260da4221867726c6002c7dc83a10fb913eea358440816b2ae49998445096219a405a447388e64ccc25893ad2f721104289866d0ae511ce23981cf26e513ce39882b509e511ce04f949d0c061a1cb318ab90b3906b626986fb0e62150c295847313b620d48ff84fb108206b49bf47e5803239cc34c9897008e2eb2306c60d0b52193a3eed0af214e38e4c508ea28faf40147e982111c6911162228443096251a23dec05b1421017e047805f00491e567368f8b04863d82313c5c70c4d1dee61a805b14991dde4e6805b12d91d963bb812c8eb316ac73c4497a25e) (ReplayFast.packedGroup 6 0x3ce40648697027a04fc17d90a51d426284856413f9f9a39d4c508fce827b380c17d8e3680bf05a403980c7060e2d348a8824704b604f49b6813f031a00fc8d8805f095104fe09f81730302040c23941819c6238dc2c78e2282e73a8417c8e8e827f37ac1f98f06827b061c0c485c480ef01cc06384e7035a01bc301833b060e00640ea85c106ce082c7bd88e31eca2d3412d82f90b8a0624774406f800a13f403980c709ce06b4967833b060e0b3435a8173030215e423c85870ad61c0439d97fd04a204fc123825905d204f43ae86d1001a554c2e0836700ee1f54355914f00de3ebc82d82fb1e0d01be183806f031a098c799406f8fae01bc10d820f1c21060600282cd0d5e0cec03982eb000a1ad416684fd018e139c0d692cf0e4a123c2f884ff0a0a14e421486d10b820d9c1e184b5253e12049668509030204ca240c30700e6002476597c702910f0e33286aa8387070c72090a1078642a20e1c1c31c620f1485141c38782070a20ec6d50dca10a21aec35d0d1a145a1aed08b0d16412a179d3e926a6452a131cee905f63dea10ecac307962dfa0cbc197043a107410b82f2843b098c10e820f06b9075e08b80b9017e075a23fc073071319c4529437580420b241c4837509d61fec40191ff24463d1424c876d14c911f603981630ce2170442a8aec88ef008486e8859100a5d1c5074473a0b60be481f446f8042286c50182c3039a25d2210c42114e50d7677f8ff905f24042179cfdf1dee0be47de424d9496294c4628a0f16264b6c0ff87fb10061fcc911831b25ca437416d85590aaa296c12682f30cb50d5652f8a53276a43721a6ca5f08de294c164834d06aa126426884c9013e296c1ae87fb100647fc91196b72a46299445c8a6286bb0ddc529435594a60d349be42f380421484531858d06320bc417988b90c06027c268835514be2c4c96882b50edd0bce28d802105e6296c28e835c85e7146c01082f314ae147c1aed7ef02610bce3c3813108ea0bcc178851b018e00842908a631172027cb8f89f724e6200c911939b039a5e8c52a81a106b9116e3638a1888ab11d44074139808604e486898af1af1107e1718b2d00b6107a111c5e714a505ae986822328d605aa0a8c15702a107ee02285af03f509a6039988d04d11086183801914da108453b440ba1ae102c13944398802118c1fb442594e6299c5368cb914d11086b078a6e880f00cc2cf8407228d03a603980e8881f0084207441f83fe29321efc3df0487090c1a1909a87bf0d0c74e426b889e0f7a088c1110042190a11ec23d04d5103e1838019170a0664b1092a319b9102e04d912c88131b9436a800f0851100e7b082c912d50c3609488e70c050b1e5bc802114350b161a596a11aad078e16282c71365077e0ef81e304e1032e065830c87ff254c01087a880c31ccc229806087eb182424540cd86be03321f3c6910ee10f7e29680a715b226840a1881d15c50f6e01f88b6876724f41d943c79d6a03ec736403980721ddc02d83df00390ece4b680a914d10c3e2899571088d032e0659003042238ca065c21f01950c367e88f970432380a171c7bd16f10ace7f08fa10432382211ec7c9047a433483d82f91e4909ae8118f0305f240f2128c0c70bb218c2105c4e72fa60ba417597c1002a1c049a240938126033a0f6c54b05e2082a02bc30f00ad057600c8afc821320ac21c405f80b2009202bc50f09fe16e41fa402f84d600bc60082b300e600bc026847527d2143423d84ff00ae1efc6cb82511b2609fc6a1805f05c5015e01782b300e611d49f481df00ae0e9c0618d9702ba371430181090202349c7d38d4482bb01cc6d7868d03d9015e159815d00ad0ace8a8802e82bb00bc026847508f60c340ae426b805e11d49f4850d09fe34941e3842483bb1cdc531402f85660c34017407b80422a3a017c2b3061e00bc0ee826b096e12b4b7d825d07ce048cc4b402f856600bc0398d96805f07741598073005e0ecc0ef847b096e12b41f183e10e2201ea1d9c2b300e6077c23a84b7095a26ec1f18daf1f4e04046a1407b80f614220eec4b7095a0f8c15983ff174e100c20483db0766077469c440988ea296a201c2b307fe2e9c03984751b6e0ecc47c405780e6015a1d9c3db03ba0eca1ffc2b304d601cc23a851518e6373c69984071b590ece698847f1a690ace1d983ff1b7108a6159822887ff12b425b83e70ed60014379850f09fe1d741a243f58ec65af21d9c4b7095a5f241f0426b8a1a12dc27f84ad083e10841f183e10e2209aa192c00b0efd04f639584c5064a04f2088c3b30222116c54a43b3822225d2024c5b500922cea1c9c0650f026042068c66d0c2a0344c01436b8efe002cb1f434993da17d427191e9008239a425c973886130d7c184434787064e3a184d215109a549c27684eb100d0a8e33486650919051645185130cd6247421f8403028909e6ba6920325b109be4388879104a488ca7d84e90aa1094e28f982080db15dc036424d89b20c2211bc45508110786a668270805b00b42cc40ab8c8a02aa02fc1e100bd088e0f18626840335c413941bf8896178c1c284d1292d06b639c895d27de1c0c396869d0ebe01cc3b341858a6218120bfc0c70a4905ae38483b2828b06fc308413b95620b52085d10d04dd03ce2278eda819b036c33080cc81d761ac26a40e39ce6))))) (q (q (q (ReplayFast.packedGroup 6 0xc6019803101da0284009800504e6047476e8299219656ac1489014816300141394033806203b40508013207200141198127073100c607680a10026186c100823b023a0b3401980311f523b0481a85a11382101447687a310da5fec81d95ab1fd6084c81b85ad07ba457a018c0ed0026028430d823b0dae00c42028f868063023407680130142186c100811d00621e8c43680b10a0e1e32058ceb905320a447f295ab1f4100c607680130142186c11d86d701ea02c40188f3a806703b400980a10c36080408e823b0dae03d485c81030066043cba480b1011a3b02087c0130142186c11d8f570f4621b4283810e8207004c8198ed705320a4485e95ab201102b6183906d20c2101c36480ac81db040c2a2803f00e607e40c685752b9603b2081c013031a3d5a04dd3e70346040c1e8401b800a004c18382fd1d16079c05082728027006c1a1824f04aa092400c809b02920554009918b061a04b40ea401380360d0c124824f02920554039803b067e0ca404d8013029e590a0a4c18d00e600ec1a1833f0036093c124814906463b9a0a4c189031a0d0c114409b80760d0c1a2824f000a092403980c7060e05a404d833f031a06240c98487041e0524190861704d21f420a4c1690a9a07249ac94dd00b2144403782df01061d6204dc01b00760d0c127824900e6055419f832306520cbc04d8191030e07d40fe409b82d2121c0e4918b041d006e2fe801300e61b3a009c03b00e60944009801b0aea09342bc814906860d1412387390a9600ec1278249060e01cc0b5884b067e06340c4870f24ee51ac6fb81970eb605cc0c14013803615d41a282470e7219dc009842d0419006e1238677002656a401d807300360cfc0398345048e19dca3587390a96026c7b7857d02d5006e117807306860d14123867728d61ce42a5809b1ede381400d8149049e0924183821b032d08be1a18345048e19dc39c854b0076093c002824900e61d6c22a840a82d700ec18382a5057a0f2c0cc8b7d25462dda0a4c259068a1ce41a1800502d61d7427f82470b8e093401d824f0a9609541248073067e1c3c93b8677064238140a4822f0cd64a7c7d9422f8b8e08bc2ff4259807601cc128c57d067d05ae1238613068a031c3ad85ab091605aa126c2470c260d141a18005018e1074b61424780e60d1439c96e3047b00ec19f420f8686001412486a7041e0b52114c24f0b29083e10790c9218e1a0483340ad8066215c8a080ac843701ccb1d97e10ef9084671382f51bd9083ebea90690cfa1a2c83541fd82ea15344f341f5860e07ce6d28d8305ea35720f1c22914210676168825e830312cca0b417d8e8a550a0bdc3df20a905ce18380730ba50536039803b067e0c84168830704b6150202fc2cd029a09ca01dc05f00760cec31a403b82e606040bd805f007659742738073006e0cec393820f02e605a40ca83450b7207d400295351eda45445a6819d0e1a05f20cec01905aa180c09e81e30b1206f482e417b80be0cec107803b068a05cc0398f6d018e00644ae867106ca04f40bd905c82fb00641ed8423062a0e3a089c2110ddd00ee02f833b068600ec089867b018e06740be8364833b017c393833b09ce01cc00c8715033a355c6c6813c833b07f417041138226061c10783070032075416b824682730c1c1598e0d04360bd41098f228227083c16b859500760d0c002827300be1c9c19d818910ca212c0c0817280770d0c02f87270676098411e803b0272050c0c48112827308f42ca403b868608f41308005041e0cec03980190076180c09e813905aa19c4529837514b904e602f87270d4e05a4107833b00be139c03980c7068a1b743a982a306ca4d6437681c92362144409c81948077017c063834512ba08f41a18261041e017c39387230676139c00c834527e2574c0f9803b058e0b8c199805b080500ee2a680c7060e212c232803b0b024db41be983b1ade06748e98024847b0d0c130820f030e08f2123c1f30fa108f600c81d5060e01dc0bd87d08437383417a8eff043e37a2107c34500be139c063820f2cba185c0b9420f80be0cec10783650e4e006410d818902e6060409e96428437139c19d820f018e0c1c30b87ce841f0cec03991b906c601dc12683128417016c185418180320b1c02d8a0e82fb25741a2417380be0d0c3944149860e006415f413f9f420bec80c405f868a017c8dc8073027e4544ab9833b00324cb41238173000a096c27e806f029205f409e85c082fb0c1c85b907505f23c7a0a4c4e700e6050c0c3817d16c63b2c9ac95010b821934be5847d1421017e039813f00be1b2c1d1863080bf04fc99680730676091c0b9825b060e1f141b2813f0676017c27380190e064fc43968149170505ce5a6830700e61b4c3d5823c82930d8c9a081f2827f0d0c19d826d00be139c18380730032001427e813f02e605a4195814905d61ae42bc85870e021e6c12885fb25aa4d041dc866282e70c1c039818704b20dea09fc33b2a7e04fa0a4c4e70aea15fc2e5825080bf0cec27380c7035a0d0c1b2805e827f0cec1b385c1060e01cc3e582590e6901de00c809c80bf006419d80c709ce06b403b813d000a01bc9ac818700bd04f604e8b1c80df1414c61405f86761d0c03984e700de180c03b805f060e4c140a482eb0d720ba4105870125a2006c006818d268a) (ReplayFast.packedGroup 6 0x3faa01dc06d068600141668033017e00640a1801b002601cc063830700761794140804f09de0cc413d813f060d013e03681cd003500ee06382571aa650240eb40058076013c02a80190286006c1a1800500da00c418381cd02d24d0403780770bfe02c41a28b1900be095cb8183290272283a03bc019028601b400d81cd060e1f4412b85e480df096400d4055803601dc01d801b00da0d0c15380330172031c05f85bb018600640a18031060e07340ca934109b601542128a7080ab0adc52f40198076013c00d834300da00c403980b10afa015415381cd0032099c09480e500de022e16a82b703c501be03982a7000a3bb436596af1efe1a9a00cc06d003601cc2be8343163207341538031018e006401980bf018613bc1948155058e287c5108a150df62fdc24a8a1680ab01b400d854d0686001407a8031002601cc02a90391b26386c78190210aca096c7f581131f510156036801b0162013c1a180f500620154130825b059a01bc6f693411cae3be42ff808d02ee3c8a037c06d00360d141a1800502ea0b3402f875b04b609842a680f5006201cc0c5806f1c8a373c7568fe3011a05dc86385cb08660882037c06d0686001400d8175068a0b3402f8261039a4824039857d006204ac1a1806d059a0b5400d8073018e03840728151027619d411090c30d12432202fc1cd00de05340e2405580da006c027854d0686001407a803100e63c348348d9d0aca181c02a826722a25974746808d015901567108ff700aa05540518fb6809f0084105801b8076006c4fb801b0796294a00dc019026218e4183886f109e17ac971801b0042317c1a28073009d006e0108c650686001403680130036176c02f82cd0402022c00c840100420284111823e811701b41a180c301420b3418386330332022c11f8021000a01cc063801902c6334448396c2811700841838019136e069c3da87b3108e213c38c886f0d86337a02fc3070036176c319806d018e2e14058808b0bfe4e6c02f80df0332061c055834480bf0084183801908020fdc585852309a210e4a8e92fd291e213c56e86fb23ce08d4b2980110dcd006e1a2803101160b6405880210446017c00d847509b600440399113029e0da4065401b80420d0c0368b0701d2006c2ef82cd1615017e01083430446022c058800500da004c06f81870156017c20740ab868601b403980110922058c35e852309a255ec42788510f66211c0d396ff01420b541668032811702c4010806d060e006416385f710de444428384d1030e21445bb821d0922211c00886bd28ae2e02036c34300e603b400c81d501ee19c452e806d01da006403981d501ee0e22036c07301da00640ea80f70ce2180c036847714b501b607c8345000a180c07695b90116031c23a84db0a72003c07e82a704b60de440192232e1615b405584a10eba10241c3806c81fb004c03985ed040103e61a2807301da00640ea80f70ce2180c01d808b006204f423f9207058203f415380f9037a079207ec0c710460dcc1ba856d10060b5491184bf14c24c9486f8a8481ef040c076c345011639b40188dfb068603b475a80f70c0503b63a180131eae03b412d8f610ab6096c7b080131eae09ecac88f4881db00147c580311bf6004c7ab808b1cda3cec0768f8d01fa0ff43c688690f9a6094ac896ca81fb00c46fd808b1cda3e1c0828405045503b61498f4923163e2410f867d0c49022e0188013169a022c1a1834504c200143a18f571bf63cec7b096f71f1647bc2d087d310da43ac3468f86811700640ea8073060e0d0c13080ed011615f40c386032f821f4403b8b132e0606f434f810100e9022e0c3860301da0d0c130801903aa00c4183808b037a354c3e8807501fa0844704408b811603b400c81d52b7200ec039810f08f64db40cd812d0de21d4cc5783ec825b1adc01d80730a6e5414b77875308260c12087c0ed003207540398671060e44d458c9702811703b41a182610032075401d830700e623dc0c3808b226a1f4408186030ce210841618a0e820701cc00c81d50afa02c2045c0ed00e6136c045810303d9022e00c81d5030e136c47b953901da0d0c13086030116023cba881038eb60d12045c0730ce200ec00c808b0696040c5468a7310462aa2045c4db000a05a400980c70862022c282864882070064098834b00e619c4018810f06520554081410f89a21af418380732af229443e880750e3604046d041038f7a208c50a40ed830e03b41a1826100320754183832b0bca040c0c8812d021e05ac0a48603092603f4a8d8eb882d70c1c19580ed11ee01cc1744149807600c418380730afa0c8c338815508b6287a087c12d060e0d0c13085e500260a0400c81d505f609fc0878eb0825b0c1c1a182610bca004c140801903aa09fc76f810f837a09f2076c0ed0689040e01883071c1237b417d8e4881db0d0c130801903aa06ac039879b05e2180c338818700760c1c00c84910bca1084161846f08ee2862058c073047900c6039803b067e00c40c68b4d0312004c1838f5702820c8c19083cc806300c40c68e6c8067004c11980b080630624081801301da00cc018830700e600640ea8f5702821adc6fb803b1efa0cfc19187ec82070624019818d04ae03b42ca407580ea0c1a019c0ed060e06242e84031806603b40508013006208cc11c81271e75)) (q (ReplayFast.packedGroup 6 0x31cc035810c832302fcaed819118b501ce55c95db171a01ca0d0cab918b901ce4708b0d160626ac5828b0700e623ac5874191814e26841c2881d1059022e063819080c70b34355402980c60084014819b14c6022c30192ef02620ad4010846b2ace216440292d92652292a045c1cd00c6022c0cd80290042298c0d68131118a068452c81b114be061c0c88a5714b606fc02e41b18bba0adc13788da83434ca452586fd0e722314bd580e514be60ec31485050a22147c0d08a56835b0744b0540638052018a0bfc08914d5018e6338a5300b64bbc09840298052018c3018131171a027c0bf8a530336073c0d695db1572316c62e8657014e23ac62f41ad89c2073c0cd84d318c611b42ee924d266e316c15c8c190c3a4c220bfc02902624cdc0148131171a027c010819b14961bf40e795db14ae195cb1c8a5a818b201496c406b80d60172031c02930d604c2014c19b00b6133c290802914a6297c04585510bba2144429884710ea4c7c52594810cb209da014c52100b6066c0148a530c06022c99280c5109e46148f385030e5e0bc43a480630d7a4acc52d402980b6294c014836102fe292c0d6933f14b106b6529852103363994ab44029804205fc0cd8cf914b21144045819b09a6542c42c8805109a2094010817f038206b452b81e500521d143c08eb2835b0eac238926b051a0a841b8417f8a42066c32c866b14b211441d59569109a213c41291e724d610ec52b84f503ca00a43a58d4d0c3607d2062c021149605fc301408b813e05bc0108a5f011606b40cd81b1056e00840e5865f14b1022e062809f035a066c4af808b171a257c0dd8659054e00840988a5f0397148436c805c837703949f785130885022e0dd8021011641920ddc09f03362e34010976f0261031604f833b013e13540108b8d026205bc06241ad835a06c604f8b8d026106b604f816f00421a1c45c98c114b60d5452541a5867200b20cdc69518b101ce29a819b03c20894039418b859a0e740dd86aa82ff0ad413c40f181e257fa0b7c33d0059059e37d9638815303d41fe82cf015205ba0b0c06b0159043e89a818a8147059c05683c100d900b60d884e70e0600b40bf872c805b028c07a87270202072c055812d018e139c0d681a5067631fc33381b10e06152c33d8715040e028494f8217015a00b42f48161050a059c1dd810f01fe4544a1486f903b5028e0e580a318fd08a60ea804e8397031c27381ad0e06164439681a50676152c10382f1054e2e344b080a1083e00840e58a5c844f0d5c1138376844729a402d801c844304940274077af36118c2348076843f069c3a28018843b03a407e41ed8c2a08b40f69896843715dcc0040fd815603f40464213b12e006a108c70b0031083e3a281a6800b00141ae4057800a015a0efc00503bd083600282dc841700141a44007800a001a100c00505c907f600282ec83eb001414741ed800a4b020f3c0051629079600284a283c7001431541e1800a1d420edc0050ec10766002823083af001482641c9800a0c0a09bc005026d071e0028698837700140dd41c5800a0b4a0e0c005087901460028050816f001405b41bd800a0f620b0c00502c1069e002910c834700143ce419f800a34820cdc0052d01065e002819e832700147344191800a16fa0c7c0051f89062e00297da81c700140714187800a5eba0c1c0050a7d05f6002870482f700146ff4177800a55420b9c00503c1042e002810a82e3001474b416b800a3a4a0b3c0052111058e0028e28829f0014824414d800a1d8a0a4c005211d050e0029050827f001474d413d800a427209dc0051f8d04e6002817082670014138412d800a36e2095c00520a5044e0028fee82230014825410f800a40ba081c0051d390406002909681ff001476740fd848201d207cc005038d02f600280fe8113008402d8cc6804b059c0124065800a019405e98112a86436c31f812529860222032c00500ca02f4c08863f130d019603280bc800300140004089800a022400040f7800a550a044c123024e0222062c34d149502f600280b7017a03dc062814f0262016c58c40f7800a190429d81710186157c8c69290818b001484340bdabb60014320817104e202f406280c305ad031600280c7097102f6002853b0c821d8c39e875f016e05c406280bd01ee070433c83690aea16140ec82ff09121394a0140f7800a14ec32087630e761cf40b880c305fe37fc036811105aa1a94adb984c81db00148fd40eb800a1c9c3af40e9800a514a070c00502f902fe07589b281732c4c010805b031e1dea058c00502f6159cc6440ad800a38ba055c00520a9028e002905501463b3c002828504fe40043ec902e8147001482a866b2b2203bc8008b1f000a0a0c84340a1800a4002046c0051f9501de0108a7880eb001484d4073800a14d4b408739076e01cc01097af0766625c1818e530b060b9a039c0050ce63e440028673289d01beacb8f6e80db00148484065800a436a02fc00531910156002875e809f00147bb403b800a0e4a019c005302100c60028f30803700140324019800a05ea009c18b03120fa2002c03100da0d0c00d81cd000a099c12d8132800b006c1a1806d018e00141668033017e076c00983290161004e00c8143007601b400d8343000a0b3401980c726da14240708075060e1f44009827f050a) (q (ReplayFast.packedGroup 6 0x1c2c07440618c0224d400e4015998e008454a4013816a0142002c0050c060aac055400580ea014400980bf05aa020c00285c70166030405d80a30b5a602c20c8bbd00c207ec00a406180ea001404185c70c3e077c0a986e303ee032403082ad0221028e05f80a3033502fe00980bf00e9032625092ca817f00049a884dd26660ffa009c0510166004c05ac21d0e16018a059c05101630874aac805e80a3014400c407b80f6254a057c535000102665f4864e811b140c30584a107f501460d3876500a101ae983800080a30144301402b80d600ac0cd8101015a0f14036406b820202b410c80a080570eec031867b00d603d41668c0102020234056802b014101ae1678603020202b4050806d020a040c12e806b011a02cc03a408f864a5dea015c59b005612aa043c11f009d020e041868d0cfe050a041c1110d02052203ec16900b101ae167826480c70f940f3819a80b30b2c31640578cae0bca029d1bd26420dca022c1ff022500fe582802113fd00e601c819b08a201b201cc03918b500f6426884f0077209422580db2f2e5c844a4842e80730b5438a854b030e00e44648a752e9a213c4288085032217ac42381ef14da2fd41c1976d07c900e62a583fd0e2a153c16a8337018e0b9c0c891110fc500d60ae853d0b6249dc1fa936a805b394401680fb020e3b1a016c92f1db5001e54e8021199d000eaed8ab9005a001c01d803f017e011405a8035059a038c08a8003024219649b986f7013e00e42208501007900e604f8657293a0eb40cd89b501be0fdc11a8605125600e426540458266048c09c403f808a066c07a803b000e00b4aed803f09ba0eb4bfb8390808b0eec07a803b000e00b4aed8099007f014c09c403b808a00fc9b1803b000e00b4aed8057026a1a8402c82cd00a501660cd81d9033e3acc00583c5077e0e840b14057807e00b4003866502e5011601f9363000e00b4aed83ad09ba5bc4b208d29008e038a01fc03b00a600b401f850108860f5401f8501282a066c29a851b293a4d8c01d80b5005a2ae4aed9373013e037c4da83f7046a06144d8892b13b61bec41c871d113a176c9c886e0807f00b401d8007007e19b4031403f887e110c258855d023e045c071403ba6c6001c01681392bb600eca038047075a0aea01dd6f10336001c0168133015a00d4166806b017d00d6003802d0075001e003819b006a61ac05f816100b900d6c2e8501007e11041da8034807f016401ac03f000e61ac0434007800e576cc2e853127d2140401683ad09ba4e84a0a83e10d4200d2003d5db30ba14c49f48501000e4e84a8c96f0800f576cc2e85010a6a2ae40cd80072a32110c32c8045293a04849b9809f01be0fdc11a86e705520612022d5db0132001ec3595db008a02fcc4b80c904ba023c003403da93a195c55f80df03360fdc11a86e70552181201cc837275100d6a708196805b617401680350d3a623c0cd95db26c65c440514035805a1a7422295db2a3200e408d8501087e0ed4c4786a3010e00fcc158035021500e62b19291096242ea016c02d2caa066caed93632e22079a001c1150242000a01bc745073900c637d86c10a4e1cc47cd93c4805b0634bad4013805a00340098018802b19bc0994013801a004c099866f0d55004e00680b10d550036600800d008e00b41108012801b00b4006850b0a22141400a402d883618bc60081eb01ed005606880f8801b0054600800d2b2e006c0968410802b300400680f7001a1d141c5400d8832106c00680151592300401681250caa00c2017c4c113cd00b632a8132802b300420d8047038e106c0238013a23e00ca006c41b001a00ec23a802f2295003620984192b2e1462004c009073a080c00684e7005a005401e80eb0676004c8a8926c80270174173839d00aa05f4be0803907d6444c00981f2802b0e7410180c700aa00b401b8139002a4cf4105833b00fa020c695818d06fe08a200ac39d00aa080c01b8014807b066c1ce8203005a03ac19d800d007a45442c98365038500f61ce833b027221941ce833b01d6080c016805d001a00e62c98365019500261ce80550db6080c063817d001100361ce80550db6080c063817d0072002607682cd0316038cb2e81f9006e002400680af2c0604a402a80570e4603acad087ef0d4d00e6c4d820300ba139c1ce805505ce05f40d88039002a00f4075833b2f8207ccb52820c807b06c41ce8039002a017410180550dba3b2c075833b037500561ce80550dba080c00a803d073a080c1738055067606348be8140807326cc01c82288377081410641b1840626cc1ce80550db659740fc803701d606c48a89461007207548e241b1873a0154101803700ba26cc0b0819a81db0e7435a40398676009c105817f01b203d42eb81ad0cc21dec1ad805d0682612439787e101da1e44111803929a106be47e957c835b29dc02d8ce0834302140cd4175901a296209bc70f02ea4b5206bc83d09c2035c6884109801e04da066c0cd09f204220c8d39b070104360cc852303d206bc24d84a728f6154a084c0db019a634c4ad84f50f861294084408189ae02049d940d789ba0eb404083e3072e47a4280915d282901ce0148aed00e661ac05f95db14a62e340cd8199034209ac65f8237185e1c3c06b833705e101ce55c8a530052066cc35807318ba02fcaed87f50322) (ReplayFast.packedGroup 6 0x73c5d8804305ce05d4498943d05ae3a22024c0170c0600949bc804380422ec462d4017804a5fd401298cb293a074435d819b0052010c04f91d5002e178402e401783ba008426f8049000e005c37f835b08be18741f3404980420124438882523fe4ffc9298cc28093114c31e805c80870094a4e98cb033600a401086bb0086177426986fd0e3d010e26f882523fe494c63e93ff199d010601080d301b2440c0bf4025813a1aec01080410a96165c1ac80490262148c95e856f003a5f44301819b179644bc426825310de155cabd8cb718e6186404f8043098e0eb423a80810e061314b8b802480931aec2cb835907fa010402487e32fa204c2024c04d03ba14bc0638131257a15bc024404d801a02da020c6bb0082100411a9253115e488c026825307ed0136010840124a622bc9118ed90c06148c2a8819b11c20ff49cd90dd0fc5010635d8041238e0ff41ac8199004233844a6852326ba4af42b787e30093180c9cd819a808300848e38ce119862f2c9068252803b115c32f801c806f0084897805b0149007606d810c8033010400c88810b6e458c006931b018e4c14084833e80330154c6b81890921003600c8037001a078a00cc019003a06a401b821e803b00dc0d395490099006602780190242001200cc049006e006400e804d806e017a00ec00d009a02ec00e404d806e02c2021c043271a0182025c009013d012601b820e805b12ec5e64017802e32da00ec65502990036016800d003a14e429d804b27d201b4024804d00a2066c02b83bf02d6090c0a7405783ae090c0b840518a7601b400e8049000a00b42808535009a1e5408d93a100c21abc16a404d803a14ec0258005005a556409080708093012c00e8210805b007429d9897059e006200ec5390a76012c03685350a021d5c0268603312e00740cd82cf0c064fa40d3955b005a1ab4a0a87110092026c17b402d834e1be4016401d88d6118400e404d8a6a14ec025804d0a0201b42da8051082a069a028c0130ca20b54030941500850136aa4804b80da14d429d8501009a012c0288057024a03a202bc0f7086a561c00982d500c24e840214051b12e0382025c06d0a6a14ec280804b01f9013610e806d0a6a14ec280804d00a2004c16a8061008650549d086510f5a04740bd83e480a3180cc4b80f72b0e0f1a026c06d0a6a14ec280804b8426004c16a8061008650549d0938d02320762021c19b00ee117c00e4037801a0b3a017c0330356066c0ee8013077a21348978825005e00dc0038a7701b611441d5843703660a2c14b829d1d8a407418e8ff2806f05bc04f81750cf6036c2388f5100723062017c1dd033600cc1de884d225e294c5e5802f013e00dcab68144806f066c1de884d225e2f2c19d8c3c805f00cc63480df002600dcb648117039200ba01bc66b14a607740cd83bd109a44bc0d58513006e034c16281b2806f19ac009946b017900ce0bc81dc8037074c30140098066012c07586a7006e006c00486df2996068a019c01b001200dc36f82e70dba004c125825d00ca23dc021810e8037012c01b86df009a004c01980f90ef2006a019c78903da00ca026c21d0f120062025c0370dbe0e74026804b043a0dac0d3404b80960e72026c39d2a9203a4025c013059d00de02a839d0c7e00dcc4b803700aa0e741678055073a08740d3833d06d500de02a839d00260874aa481a7006e0152023c4e5033500be009866b29d6455435585a9061d00ae4fa802115b9004e166800d800a049c027400b866e0b9a002c005059e002c11080048017002c16880048017003400d800b00560012006c00b000a0034009802b8d46018a009c00d033a0012006c00b00c603e400680050b5e0b3c19680a1027a0a7c04380fe801b002c3908062801700141678013000a002c0068c010056011c049803280573004009801a8017004c00282d50016011c09280010cae015c01585ad2516104c494402b80ea063c09a81f50d1207f2005c013005e0154009807505aa188430f807b009604e403a8eb30d1219fc0cf802b0b5a171c0ec911b00164e34669402f8026006c009807505aa187c310802f00f6012e00093510f0e452a017c5b7005e1dcc02686e92aa601aca00402f802600bc0ae8000805f004c09c82d5064e01d4759867f005704fc122813a802702342d9802b010621f40288745005e004c16a806f00960e54982819b0baa027c2ee83c880df00ac037808300a202bc035943e811b01442d9802b0106162c3c784a10379020e0288745005e16cc1cd8b3b00c90146017802b0ca60e6c2d987450026014459d820080a300bc0158653071a16cc32587450026066c600821b02ee0f141e4402f8056004c2d9802f22960e941cf800b0efe066c0bb806504020f143dc85fb079100be0158051082e00ba037c02b130e0012028c02b0ca602bc017d27d000100ae0098005001a1a8c2b4802b011e4fa407b402b8d4600ac080959700da02b41e2819b0302135c01783e88027001420d85710026014435194f880a3194c3c787410b1602bc03581b880270e9c23a85710836011c2d98005097a0ec41d783d30026194c2c580af09421e62009c2090055001602880050026011c20d85710b660e9c26b8797019e024404a806f010612f41d783d3011a3dbc04c406f8ca61e3c250806e81070144002801329f2)))) (q (q (ReplayFast.packedGroup 6 0x2b7c470939b004500960108cd119b2016c9d58604803f001c1b6833b003d008e010822307ed007e3308013013e133436086fb201e00c4455861b108e4f843574017802e00662a78007012e002a00bc007266e18ecc358603089e10ac077802111423b6a00ac01f07ed001e01080070856005caed986b0c06036400a8b8d013e60ac07780f3185e0fdc0cc97cf00b90056003842b002e61ac30195db09c2008400c81cf2cda4cbca8189b7002a30bc61e80270049005600b8007002a61ac30195db0042008c661803506820172011c015002e576c2708019039e4cbc4db8007085661acb36950302d2180c01080a70046195c66c802b004f009c413402b889e4cbc0ee80d90a8e631cb7a819b0752459c69b809f098a1b04b538ea6804f113c05383ef103e20b420683830c36247a011c035004a49ec3114019800e10ac00b986b0c06576c0778019000e10ac00a801730d603bc1b386032bb600840118359004e330c33080350f5d009e06c95468047001c00a801730d6180c0cc80d92bb600846178c3d0a5a0fbc3308035093a5e5200cc36701b200ac1fb94a92a8d005e02e813100b6001c21580210032228400b40198032017c010813100b6238429180150026008c04f84d1004e01442aa82e710a2211c9fb8bc3263e066c35e85db09ca02142d1818122f200141f5873f109624ac0f88301088e5d7c2f985cd0d51009e00c805f0262148c02d8007295208d490080328047005400c80210262016c470852300be001c004816f03ba52a411a93ed0dfe62a4c4088af07ee066c911939b21ba181200cc0230032180c01381308067198494c402786b2066400380db02ca06dc00a802111aa4e2c9ae8497003e066c04f8c6b010a05bc37a8cc28047005400c86030332001c0108919042a148c00f8c3d02de027c437884d109e00ec617818703ba00bc042939b000a30cc1a387748033001c06d81ab085603d400bc1d52ead005600b82d4800f005c16a803303360084024804d003200540448c31000e00fc93f93ab09a2012c0ee4019804200640d5819906ce009c10a8c3d0a464eac1af81dd0012027c18495270c06213400981472c9e12bc01192f4804f06ac02e97cf03fe0d64013809e803301742a484e50042017c0ff801916120d9c11a94a9004e027c020878b1af901060ea8f431ace5a92013c3ad0bea237cb5681d52b923d0a00cc05d03fe0eb40108027035a013c37f835b0c060ac402082230032029c04f85f52d5a039cae488f71cf9010627880410cb2256200cc7150042009c0278603035a05a402d97930a9213941118057001a0e7400c85ef0af611e496a871300a900668f0801923d1015e053805d0e2a0ac41ad81ff004207743428097309602a445582e719a2211c923847502b20c6c44596a505b64f0c73e8ff70d7a097418b404d809200cc0cd804d07ae48dc2808057013a017c04f802116122384268886f0306014442881dd05ce211cbba8bc32a1a181202fc0210ef600aa02bc05d246e0fe4286831101a60f5c04f979309ca00840d581992f9e246410a938b02be4b54384857b1afa5a1a026c049004200540448c31007e05bc5e5969f013d012600181748067005c0198049009a0b540018006809b01241dd8017004201cc63140498066005c026804909a6133c04f816f1925012609880211832148c01983bb00921554426912f1796165a028c09f00421584422860501160772026c3bb009200846708c3d046a133c9374049804200a40d640338092013404e8032809f004c24a4033802e1da416a8367006600ac20086ff06b6148c267804f001a00241ce809f00a20fdc22e94a10cb23df40ea86e10bb6173a028c00d0f0a180c0ea846b1ef1013e015840124d20772019c76906ce04c41af8199002e0b540108523099e518c019957b24fe180c0068785109a30bc00984af153d01360108015011230c4267927f007d012600b82d50042576c0018cb70092180c73581d326c6027c37b8cc502ce0772024c021002e1da416a95db000632dc23080a701ea0eec02481cf2cda540c32b8cc50f0650da024c021002e0b54aed8003196e029c07a8c3106b61bfc01a88a1007e06645e581650f5e44c43e08287248e0c7a01ac72f0e6207740068572804b113cb46401f8cc2033200bc049013e007c33d8b850d76009400b8035009a0774360802103a66254ac08abb07ee5ddc0cd8abf01ae00fc32f844d10e60172026c09f03a66254b05804e806b012400f86bb002e0094026819b06c6027c33d8b850dfa00d45e587c1108e4cf4a3c81dc806b027c01a804f846a109c02e403580422384301809f0cf62e14294803503ba24ac9a883f713562aec23393cd110e5dd2026c02509c2005c0268d5708910136024809f0bba007c33d8b85099a1aec37e8017004a0d9c027805117961f044238067009a1c5a028d0fb07ed013ebbb934b009b077435e853c8093005c01286bb171a0d9ca548448808761ac301401fa6c6009200bc025002e4bbc0ee4017802e19ec012801f171a624c5c2401f802e00942a786bb0cf6073cb3680d3003e1a0a00bc017013e00942a78b8d0d7659b4069801f803e04bc02e401f80420cf406a4017802e180c01286bb0dfa1b0400f819b005211b49a585dd09062ec463e401f8d76007c00b86030572009433d804902d2) (q (ReplayFast.packedGroup 5 0x772018c025066e0072014c917013d009602780c7004a00a404f819302de077491f8008805300940278319004204c401481dd01162c4c5b08008805304c401484d10fb65cda014c0250052013c26d8169006e004c18c805d0d260abc022402582620b540188025013e134435f805c804b00a4098804f009a00dc01882d5018e136c0b4854d08ea017498187fb100647fc911805103ba1484b178551001201043818195098a055c012807d00760542028c33d05ce0c6429c88b9260a1b742f6921f06ca1eda014c0150262052c098971f013e05941a7804f02de22e416a81dd0a4252140299241099e1af430e801f00521972027c02114b600c4903813080630c64018404d80420d32025c0f503a901060d08602807f030c301403d81ca180a01dc0dd0c0500e603c8602806f0734301403380fe180a009c0130c0500c605c8d56805f346c0068640805700343234029871a066a012c3b10335007e2b68c5a803b0dbc60c40158b4a2bb2004c59d18d1001e0108007003a2bb2003c015026200949d5835f03ba0034003809f10de0c24426860327264bd416a8659073a004c3554007804a4eac0ee800702da007c383800905aa18dc9c9819b109a59fc86e825318d5009629180290336133c2aa8851108e00940ee8007066e0cec04f805d0bc61c6436182e68053001c1b6870f004a05b400f802109ca4b54b3f833706761bc45fd8dd6804b0db4003833b003e001c38793190022027c5c2911105ce21bc01b884c8033177c02e4015803a00540108025001a012400c8b8d0e7202dc04f8aed18c6316c13a8f53312a180a013c33b013d0096c35801d00422bb4301801f00060774297802118c649846348b8d2bb6316c05384670c3a531c3d393cd26c626ba011c1370051007600e8337000d007e00a880c803b027400393370ce1005e19a833705dd005600b8015003a02740ea401d803a005c04e401d802a1d1c3014015804e016c010801505aa00745764015802e04c400a802100b62bb200ac0db0332005433d80070042069404f8039271621bc225849f109a2524a05401580420054013805b003e008c0178234803f009c2918015033655a442691ff104a1144009842b0cc25a3c21d84f5004a06ba00ac027003e0774004809f00461bec00980150a461984215844b17ee4bc4012c289052a0a6c831901d2b263fca00ac05b002a00340e24023802e002404f800d004206b467082350a4613440cc957b109a213c01d81c51985007e00b80210a5e007c0128023035a33844a6823503324e6c661844b007a155a011c017003e00940118027802e04c2011c7310cc2005c010805b2756) (ReplayFast.packedGroup 4 0x1c529854f01b2009400e800f001a4374426882506a210da007c54f000e294c012801d000211d426d83372c260bc41d481b5002a008c9e581750cb21164bdb80d928f5001602d8a5300520cec2a780050039003647c8a5a800b009401d4001800e010c5298025003a0cdc021800714a6009400e800d05ce0cec04f805d055e001452d86c7001e1bc400080130255003e021813105ce001c5298025003a0cec04f805d055e001452d8021002a003c9948008804313440038a5306a603c2007c043000e294c012801d0676027c173800514b6583c0984005800e294c0218025003a0174157833b013e0b9c00680050262031c23a84db005e008400a854d2226499c004815b03ba14e400785ed00620424219802b02f61b942de403180ba0034009815480432d741138020805f001c5298043004a007402e82af0676027c1738131006e005411392dd0043002400881dc80370cec00e400d808a003400d94c2801b00ec010804500620b9c02e8041007200cc0348131004a00740b6818d03120cec04f85e3001a05d422883cf17e6206c52d888d252a1af4ba5400d818e0fc401e801516ba0774006803f005d00f601e8058808b01140218130808b01040c69311003d00c6018803b800e294a018c031305600c400d84e1067a027c00a8b5d265e))) (q (ReplayFast.packedGroup 3 0x27ac098400f8b920b52006c02700760014098800d30560052006c005026200041a9805d0df6449cb9282d50ff600d445240058002001400a854f001a0024003830914a6003c04f4005801a00240028000801f009400d400d8a9e001c5298025003a003c9948001000e294c2a78025003a003c008800d21ba216440286c50029003e2a7800714a6009400e800103ba003c00a804b06762d7404f400f80020774007800d21ba214440c88470026139c023809f08d61b0492d805c802707742a7800714a6009400e8017075212dc009802302e9005e1b0870f02da152c89d84c5279611ec23c802d2b22005a009c00108b2) (q (ReplayFast.packedGroup 2 0x7400c8011003e138499981dd0c3a003c00082c90d36031443d4007800a04c40068009171a027c270933303ba4cdc003801514a60d4cb33800a80230014aed8130801f0014098800108ce113c02482d4801b003400e800100220054007800502620054006801d0002000c01a91f502e900460068769000a) (ReplayFast.packedGroup 1 0x28131000e0b54001817500020364aed801f001e60acace8eda800f00ec0028131001a00245c6809f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35082 : (runProg 6 (evenMask 217) (s35082,get4 s35082 0) p35082).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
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
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h29 h30 h64 h76 h78 h84 h87 h92 h93 h96 h104 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35082 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,(R (R (R Z7538 u30 30) u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z960,(R Z5067 u78 78),Z960,Z960⟩,⟨Z1955,Z5619,Z1955,Z1955⟩,⟨(R Z2680 u84 84),(R Z6784 u30 30),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z180,Z3849,(R (R Z7770 u30 30) u104 104),Z180⟩,⟨(R u23 Z1152 23),(R Z5162 u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2176,(R (R Z5733 u29 29) u93 93),Z2176,Z2176⟩,⟨Z2844,(R Z6962 u30 30),Z2844,Z2844⟩⟩,⟨⟨Z363,Z4350,Z363,Z363⟩,⟨(R u92 Z1335 92),(R Z5268 u96 96),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 Z2315 109),Z5830,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3028 107),(R (R Z7214 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u92 (R u76 Z597 76) 92),(R (R Z4773 u29 29) u93 93),(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5381 u84 84) u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2512 113),Z6342,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3262 u128 128),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R (R Z7577 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1008,(R (R Z5087 u78 78) u84 84),Z1008,Z1008⟩,⟨(R Z1991 u104 104),(R (R Z5657 u29 29) u93 93),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2750,(R (R Z6828 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨Z247,Z3878,(R Z7797 u104 104),Z247⟩,⟨(R u23 Z1168 23),(R Z5179 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u43 Z2219 43),(R (R Z5750 u29 29) u93 93),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2873,Z7014,Z2873,Z2873⟩⟩,⟨⟨Z390,Z4510,Z390,Z390⟩,⟨(R u92 Z1387 92),Z5291,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u45 Z2332 45),Z5998,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R (R Z7282 u64 64) u104 104) u128 128),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4833,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1779,(R (R Z5443 u29 29) u93 93),Z1779,Z1779⟩,⟨(R u49 Z2529 49),(R Z6498 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3378,(R (R Z7410 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,Z7638,(R u65 Z65 65)⟩,⟨Z1108,(R Z5121 u78 78),Z1108,Z1108⟩,⟨(R Z2044 u104 104),Z5678,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2775,(R (R (R Z6873 u64 64) u104 104) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z286,(R (R Z4126 u78 78) u84 84),(R (R (R Z7839 u64 64) u104 104) u128 128),Z286⟩,⟨Z1217,(R Z5205 u84 84),Z1217,Z1217⟩,⟨(R u107 Z2239 107),(R Z5766 u96 96),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2958,(R (R Z7106 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨Z455,(R Z4554 u96 96),Z455,Z455⟩,⟨Z1563,Z5311,Z1563,Z1563⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6114,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3145 109),(R (R Z7311 u16 16) u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z767,(R (R Z4856 u29 29) u93 93),Z767,Z767⟩,⟨Z1850,Z5482,Z1850,Z1850⟩,⟨(R u49 Z2576 49),(R (R Z6650 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3463,(R (R Z7455 u30 30) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3795,(R (R Z7672 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1135,(R (R (R Z5145 u29 29) u78 78) u93 93),Z1135,Z1135⟩,⟨Z2062,(R (R (R Z5712 u29 29) u93 93) u96 96),Z2062,Z2062⟩,⟨(R u23 Z2807 23),(R (R Z6923 u16 16) u30 30),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z331,(R Z4214 u96 96),Z331,Z331⟩,⟨Z1278,Z5250,Z1278,Z1278⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z5782 u96 96),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z2986,(R Z7173 u16 16),Z2986,Z2986⟩⟩,⟨⟨(R u43 Z525 43),Z4732,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1617,(R (R (R Z5364 u29 29) u84 84) u93 93),Z1617,Z1617⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z6234 u16 16),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨(R Z3207 u128 128),(R (R (R Z7342 u16 16) u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4879,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1884 u104 104),(R (R Z5602 u29 29) u93 93),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2647,(R Z6732 u16 16),Z2647,Z2647⟩,⟨Z3542,(R (R Z7482 u64 64) u128 128),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R (R Z7551 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R Z5071 u78 78),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1964,Z5633,Z1964,Z1964⟩,⟨(R u113 Z2708 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z194,Z3860,(R (R (R Z7781 u30 30) u64 64) u128 128),Z194⟩,⟨(R u23 Z1156 23),(R Z5167 u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2195,(R (R Z5737 u29 29) u93 93),Z2195,Z2195⟩,⟨Z2852,(R Z6976 u104 104),Z2852,Z2852⟩⟩,⟨⟨Z372,Z4434,Z372,Z372⟩,⟨(R u92 Z1345 92),(R Z5272 u96 96),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u109 Z2320 109),Z5844,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3037 107),Z7233,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4782,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨Z1755,(R Z5387 u84 84),Z1755,Z1755⟩,⟨(R u113 Z2516 113),(R Z6378 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3324,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3683,(R Z7600 u30 30),(R u1 Z36 1)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z5093 u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R Z1995 u104 104),(R (R Z5661 u29 29) u93 93),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2759,(R Z6849 u30 30),Z2759,Z2759⟩⟩,⟨⟨Z263,Z3882,(R Z7803 u104 104),Z263⟩,⟨(R u23 Z1203 23),(R Z5184 u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u43 Z2224 43),(R Z5754 u96 96),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2889 u104 104),(R (R (R Z7026 u64 64) u104 104) u128 128),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z400,(R (R Z4524 u29 29) u93 93),Z400,Z400⟩,⟨(R u92 Z1391 92),Z5297,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2336 45),Z6018,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u92 Z3094 92),(R (R Z7292 u64 64) u128 128),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4839 u96 96),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1784,(R (R Z5458 u29 29) u93 93),Z1784,Z1784⟩,⟨(R u113 Z2549 113),(R Z6570 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3395,(R (R Z7422 u64 64) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R Z7653 u30 30),(R u65 Z69 65)⟩,⟨Z1123,(R Z5126 u78 78),Z1123,Z1123⟩,⟨Z2050,Z5693,Z2050,Z2050⟩,⟨Z2779,(R (R Z6883 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4150 u78 78) u96 96),(R (R Z7847 u64 64) u128 128),(R Z295 u78 78)⟩,⟨Z1221,Z5216,Z1221,Z1221⟩,⟨(R u43 Z2243 43),(R Z5770 u96 96),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2965,(R (R Z7127 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨Z478,(R Z4572 u96 96),Z478,Z478⟩,⟨(R (R Z1571 u78 78) u96 96),(R (R (R Z5341 u29 29) u84 84) u93 93),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6170 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R (R Z7319 u16 16) u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z775,(R Z4860 u96 96),Z775,Z775⟩,⟨Z1859,Z5495,Z1859,Z1859⟩,⟨(R u113 Z2603 113),(R (R (R Z6672 u64 64) u104 104) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3488,(R Z7459 u30 30),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z141,Z3813,(R (R Z7684 u64 64) u128 128),Z141⟩,⟨Z1139,(R (R Z5149 u78 78) u96 96),Z1139,Z1139⟩,⟨Z2066,(R (R (R Z5716 u29 29) u93 93) u96 96),Z2066,Z2066⟩,⟨Z2819,(R Z6927 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R Z347 u87 87),Z4240,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1301 u93 93),Z5256,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u45 Z2299 45),(R Z5787 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2991,(R Z7180 u16 16),Z2991,Z2991⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z4756 u78 78),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z5369 u29 29) u84 84) u93 93),(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,⟨(R u49 Z2492 49),(R Z6264 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3211,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z894,Z4894,Z894,Z894⟩,⟨(R Z1888 u104 104),(R (R Z5606 u29 29) u93 93),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2653,Z6750,Z2653,Z2653⟩,⟨Z3557,(R Z7492 u30 30),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,Z7559,(R u65 Z23 65)⟩,⟨Z992,(R (R (R Z5078 u78 78) u84 84) u96 96),Z992,Z992⟩,⟨Z1975,Z5644,Z1975,Z1975⟩,⟨(R u113 Z2719 113),Z6798,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3864,(R (R (R (R Z7786 u30 30) u64 64) u104 104) u128 128),(R u65 Z225 65)⟩,⟨(R u23 Z1160 23),(R Z5171 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2204,(R (R Z5742 u29 29) u93 93),Z2204,Z2204⟩,⟨(R Z2861 u64 64),(R (R Z6991 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z378 u16 16),Z4451,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u92 Z1349 92),(R Z5276 u96 96),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u109 Z2324 109),Z5858,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3045 107),Z7240,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R Z4794 u84 84),(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨Z1770,(R Z5402 u84 84),Z1770,Z1770⟩,⟨(R u113 Z2521 113),(R (R Z6400 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3337,Z7399,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,(R (R Z7611 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1095,(R Z5097 u78 78),Z1095,Z1095⟩,⟨Z2017,(R Z5665 u96 96),Z2017,Z2017⟩,⟨Z2764,Z6856,Z2764,Z2764⟩⟩,⟨⟨Z270,Z3886,(R (R Z7811 u64 64) u128 128),Z270⟩,⟨(R u23 Z1207 23),(R Z5189 u78 78),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u107 Z2228 107),(R Z5758 u96 96),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u49 Z2902 49),(R (R Z7052 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z404 u104 104),(R (R Z4534 u29 29) u93 93),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1397,Z5302,Z1397,Z1397⟩,⟨(R u109 Z2356 109),Z6034,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 Z3108 45),(R (R Z7298 u16 16) u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z747 u16 16),Z4848,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1819 107),(R (R Z5462 u29 29) u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2553 113),(R Z6582 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3451,Z7429,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3760,(R Z7657 u30 30),Z88⟩,⟨Z1127,(R Z5137 u78 78),Z1127,Z1127⟩,⟨Z2054,Z5700,Z2054,Z2054⟩,⟨Z2783,(R (R Z6900 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R Z299 u78 78),(R Z4168 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R (R Z1249 u84 84) u87 87) u96 96),(R Z5237 u96 96),(R (R (R Z1249 u84 84) u87 87) u96 96),(R (R (R Z1249 u84 84) u87 87) u96 96)⟩,⟨(R u43 Z2248 43),(R Z5774 u96 96),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2973,(R Z7146 u104 104),Z2973,Z2973⟩⟩,⟨⟨(R u76 Z489 76),Z4673,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1579,(R Z5347 u84 84),Z1579,Z1579⟩,⟨(R Z2456 u64 64),(R Z6198 u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3189,(R Z7325 u16 16),Z3189,Z3189⟩⟩,⟨⟨Z812,(R Z4865 u96 96),Z812,Z812⟩,⟨Z1863,(R Z5588 u96 96),Z1863,Z1863⟩,⟨(R u113 Z2613 113),(R (R Z6700 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3495,Z7463,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z164,Z3826,(R (R (R Z7704 u30 30) u64 64) u128 128),Z164⟩,⟨Z1143,(R (R Z5153 u78 78) u96 96),Z1143,Z1143⟩,⟨Z2072,(R (R Z5723 u29 29) u93 93),Z2072,Z2072⟩,⟨(R Z2835 u87 87),Z6934,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z351 u87 87),(R (R (R Z4272 u29 29) u84 84) u93 93),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1306 u93 93),(R (R Z5260 u29 29) u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u45 Z2307 45),Z5792,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2995,Z7190,Z2995,Z2995⟩⟩,⟨⟨(R u107 Z554 107),(R Z4760 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R Z5373 u84 84) u96 96),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2502 49),Z6306,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3236 u64 64),(R (R Z7365 u16 16) u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z927,(R (R Z5057 u78 78) u84 84),Z927,Z927⟩,⟨(R u109 Z1918 109),(R Z5610 u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2665,(R Z6766 u16 16),Z2665,Z2665⟩,⟨Z3570,Z7504,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3654,(R (R Z7566 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z999,(R (R Z5082 u78 78) u84 84),Z999,Z999⟩,⟨Z1987,(R (R (R Z5653 u29 29) u93 93) u96 96),Z1987,Z1987⟩,⟨Z2731,(R Z6809 u30 30),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z233 65),Z3874,(R Z7791 u30 30),(R u65 Z233 65)⟩,⟨(R u23 Z1164 23),(R Z5175 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u43 Z2213 43),(R (R Z5746 u29 29) u93 93),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2865 u64 64),(R Z7005 u30 30),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z382,(R Z4474 u96 96),Z382,Z382⟩,⟨Z1360,Z5284,Z1360,Z1360⟩,⟨(R u109 Z2328 109),Z5958,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R (R Z7264 u30 30) u64 64) u128 128),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u45 Z622 45),Z4810,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1774,(R Z5411 u84 84),Z1774,Z1774⟩,⟨(R u49 Z2525 49),Z6466,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3359,(R Z7405 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,(R (R Z7629 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1101,(R (R (R Z5116 u29 29) u78 78) u93 93),Z1101,Z1101⟩,⟨Z2022,(R Z5669 u96 96),Z2022,Z2022⟩,⟨Z2771,(R (R Z6862 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z276,Z4002,(R (R (R Z7822 u64 64) u104 104) u128 128),Z276⟩,⟨(R u23 Z1211 23),(R Z5199 u84 84),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u107 Z2233 107),(R Z5762 u96 96),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2937 113),(R (R Z7081 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4544 u29 29) u93 93),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1443 92),Z5307,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u109 Z2361 109),Z6094,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3134 109),(R Z7305 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z753,(R (R Z4852 u29 29) u93 93),Z753,Z753⟩,⟨Z1833,Z5476,Z1833,Z1833⟩,⟨(R u113 Z2557 113),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3456,(R Z7435 u30 30),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,Z7663,(R u65 Z115 65)⟩,⟨Z1131,(R (R (R Z5141 u29 29) u78 78) u93 93),Z1131,Z1131⟩,⟨Z2058,(R (R (R Z5708 u29 29) u93 93) u96 96),Z2058,Z2058⟩,⟨Z2787,(R Z6917 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u23 Z310 23),(R Z4178 u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R (R Z1253 u84 84) u96 96),Z5246,(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨(R u107 Z2271 107),(R Z5778 u96 96),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2982,(R Z7160 u104 104),Z2982,Z2982⟩⟩,⟨⟨(R u76 Z501 76),Z4701,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u23 Z1589 23),(R Z5357 u84 84),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6222,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3202,(R (R Z7334 u16 16) u30 30),Z3202,Z3202⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4871,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1877,Z5596,Z1877,Z1877⟩,⟨Z2626,(R (R Z6712 u64 64) u128 128),Z2626,Z2626⟩,⟨Z3521,(R Z7474 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3831,(R (R Z7726 u64 64) u128 128),(R u76 Z172 76)⟩,⟨Z1147,(R Z5157 u78 78),Z1147,Z1147⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5729 u29 29) u93 93),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2839 u87 87),(R (R Z6945 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z356,(R Z4294 u84 84),Z356,Z356⟩,⟨Z1317,(R (R Z5264 u29 29) u93 93),Z1317,Z1317⟩,⟨(R u45 Z2311 45),Z5814,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2999,(R (R Z7201 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u76 Z592 76),(R Z4765 u78 78),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z5377 u84 84) u96 96),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2508 113),(R Z6326 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3255,(R (R Z7371 u16 16) u104 104),Z3255,Z3255⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z5063 u78 78) u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u109 Z1931 109),(R Z5614 u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2676 u84 84),(R Z6774 u16 16),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3613,Z7517,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,Z7541,(R u1 Z4 1)⟩,⟨Z982,(R Z5068 u78 78),Z982,Z982⟩,⟨Z1956,Z5621,Z1956,Z1956⟩,⟨Z2681,Z6785,Z2681,Z2681⟩⟩,⟨⟨(R u76 Z182 76),Z3854,(R Z7772 u30 30),(R u76 Z182 76)⟩,⟨(R u23 Z1153 23),(R Z5163 u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2177,(R (R Z5734 u29 29) u93 93),Z2177,Z2177⟩,⟨Z2846,Z6967,Z2846,Z2846⟩⟩,⟨⟨Z365,Z4352,Z365,Z365⟩,⟨(R u92 Z1337 92),(R Z5269 u96 96),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 Z2316 109),Z5831,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3031 107),(R (R Z7226 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R Z4774 u96 96),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨Z1731,(R Z5382 u84 84),Z1731,Z1731⟩,⟨(R u113 Z2513 113),(R (R Z6346 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3263,(R (R Z7383 u16 16) u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,(R (R Z7587 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1042,(R Z5089 u78 78),Z1042,Z1042⟩,⟨(R Z1992 u104 104),(R (R Z5658 u29 29) u93 93),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2754,Z6831,Z2754,Z2754⟩⟩,⟨⟨Z256,Z3879,Z7798,Z256⟩,⟨(R u23 Z1172 23),(R Z5180 u78 78),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u43 Z2221 43),(R (R Z5751 u29 29) u93 93),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2879,(R (R Z7015 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z391,(R (R (R Z4514 u29 29) u93 93) u96 96),Z391,Z391⟩,⟨(R u92 Z1388 92),Z5292,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2333 45),Z6002,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u92 Z3082 92),(R (R Z7286 u64 64) u128 128),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R Z693 u16 16),Z4835,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1780,(R (R (R Z5454 u29 29) u93 93) u96 96),Z1780,Z1780⟩,⟨(R u49 Z2530 49),Z6514,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3380,Z7411,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,Z7641,(R u65 Z66 65)⟩,⟨Z1111,(R Z5122 u78 78),Z1111,Z1111⟩,⟨(R Z2046 u104 104),Z5685,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2776,Z6875,Z2776,Z2776⟩⟩,⟨⟨Z289,(R Z4138 u78 78),(R (R (R Z7841 u64 64) u104 104) u128 128),Z289⟩,⟨Z1218,(R Z5206 u84 84),Z1218,Z1218⟩,⟨(R u107 Z2240 107),(R Z5767 u96 96),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2959,(R Z7109 u30 30),Z2959,Z2959⟩⟩,⟨⟨Z459,(R Z4558 u96 96),Z459,Z459⟩,⟨(R (R (R Z1566 u78 78) u93 93) u96 96),Z5312,(R (R (R Z1566 u78 78) u93 93) u96 96),(R (R (R Z1566 u78 78) u93 93) u96 96)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6134 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3158,(R Z7312 u16 16),Z3158,Z3158⟩⟩,⟨⟨Z772,(R (R Z4857 u29 29) u93 93),Z772,Z772⟩,⟨Z1853,Z5483,Z1853,Z1853⟩,⟨(R u49 Z2579 49),(R (R Z6652 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3464,(R Z7456 u30 30),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,(R Z7675 u104 104),(R u65 Z128 65)⟩,⟨Z1136,(R (R (R Z5146 u29 29) u78 78) u93 93),Z1136,Z1136⟩,⟨Z2063,(R (R (R Z5713 u29 29) u93 93) u96 96),Z2063,Z2063⟩,⟨Z2815,(R Z6924 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z333,Z4230,Z333,Z333⟩,⟨(R Z1279 u29 29),Z5252,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u107 Z2276 107),(R Z5783 u96 96),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2988,(R Z7175 u16 16),Z2988,Z2988⟩⟩,⟨⟨(R u43 Z530 43),(R Z4751 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z5366 u29 29) u84 84) u93 93),(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨(R (R Z2486 u104 104) u128 128),(R Z6246 u16 16),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,⟨(R Z3208 u128 128),(R (R Z7344 u16 16) u30 30),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4884,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1885 u104 104),(R (R Z5603 u29 29) u93 93),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2648,(R Z6739 u30 30),Z2648,Z2648⟩,⟨Z3546,(R (R Z7485 u64 64) u128 128),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R Z7552 u104 104),(R u65 Z20 65)⟩,⟨(R Z986 u84 84),(R Z5072 u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1965,Z5634,Z1965,Z1965⟩,⟨(R u113 Z2712 113),Z6794,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3861,(R (R Z7782 u30 30) u104 104),(R u1 Z195 1)⟩,⟨(R u23 Z1157 23),(R Z5168 u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2201,(R (R Z5738 u29 29) u93 93),Z2201,Z2201⟩,⟨Z2853,Z6978,Z2853,Z2853⟩⟩,⟨⟨(R Z374 u16 16),Z4442,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u92 Z1346 92),(R Z5273 u96 96),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u109 Z2321 109),Z5853,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3041 107),Z7236,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4783,(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨Z1756,(R Z5392 u84 84),Z1756,Z1756⟩,⟨(R u113 Z2517 113),Z6386,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3325,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3684,(R Z7601 u30 30),(R u1 Z38 1)⟩,⟨(R Z1091 u87 87),(R Z5094 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1996,(R (R Z5662 u29 29) u93 93),Z1996,Z1996⟩,⟨Z2760,(R (R Z6850 u30 30) u104 104),Z2760,Z2760⟩⟩,⟨⟨Z267,Z3883,(R Z7804 u104 104),Z267⟩,⟨(R u23 Z1204 23),(R Z5186 u78 78),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u43 Z2225 43),(R Z5755 u96 96),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z2890 u104 104) u128 128),(R (R Z7030 u64 64) u128 128),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4528 u29 29) u93 93),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u92 Z1393 92),Z5298,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u45 Z2337 45),Z6022,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u92 Z3098 92),(R Z7294 u16 16),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨Z724,Z4842,Z724,Z724⟩,⟨(R u43 Z1789 43),(R (R Z5459 u29 29) u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2550 113),(R Z6572 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3399,Z7423,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R (R Z7654 u30 30) u104 104),(R u65 Z70 65)⟩,⟨Z1124,(R (R (R Z5127 u29 29) u78 78) u93 93),Z1124,Z1124⟩,⟨Z2051,Z5696,Z2051,Z2051⟩,⟨Z2780,(R Z6885 u16 16),Z2780,Z2780⟩⟩,⟨⟨Z296,(R Z4158 u78 78),(R (R Z7850 u64 64) u128 128),Z296⟩,⟨Z1227,Z5219,Z1227,Z1227⟩,⟨(R u43 Z2244 43),(R Z5771 u96 96),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2970,(R Z7137 u30 30),Z2970,Z2970⟩⟩,⟨⟨(R Z483 u12 12),(R Z4574 u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1572,(R (R Z5342 u84 84) u96 96),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6174,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7320 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z776,(R Z4861 u96 96),Z776,Z776⟩,⟨Z1860,Z5500,Z1860,Z1860⟩,⟨(R u113 Z2604 113),Z6682,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3489,(R (R (R Z7460 u30 30) u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z160,Z3816,(R (R Z7686 u64 64) u128 128),Z160⟩,⟨Z1140,(R (R Z5150 u78 78) u96 96),Z1140,Z1140⟩,⟨Z2067,(R (R Z5719 u29 29) u93 93),Z2067,Z2067⟩,⟨Z2821,(R Z6929 u16 16),Z2821,Z2821⟩⟩,⟨⟨Z348,Z4242,Z348,Z348⟩,⟨(R Z1302 u93 93),Z5257,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u45 Z2300 45),(R Z5788 u96 96),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2992,(R Z7186 u16 16),Z2992,Z2992⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R (R Z4757 u29 29) u78 78) u93 93),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R (R Z1623 u87 87) u96 96),(R (R (R Z5370 u29 29) u84 84) u93 93),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u49 Z2495 49),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3232 u64 64),(R (R Z7362 u16 16) u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z904,Z4895,Z904,Z904⟩,⟨(R Z1889 u104 104),(R (R Z5607 u29 29) u93 93),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2654,Z6756,Z2654,Z2654⟩,⟨Z3559,(R (R Z7500 u64 64) u128 128),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R (R Z7560 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z993,(R (R Z5079 u78 78) u84 84),Z993,Z993⟩,⟨Z1976,Z5645,Z1976,Z1976⟩,⟨(R u113 Z2720 113),Z6801,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3866,(R Z7787 u30 30),(R u65 Z226 65)⟩,⟨(R u23 Z1161 23),(R Z5172 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2205,(R (R Z5743 u29 29) u93 93),Z2205,Z2205⟩,⟨(R Z2862 u64 64),(R Z7002 u30 30),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z379 u16 16),Z4458,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1351,Z5279,Z1351,Z1351⟩,⟨(R u109 Z2325 109),Z5863,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3047,(R (R Z7247 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(R Z4795 u84 84),(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨Z1771,(R Z5403 u84 84),Z1771,Z1771⟩,⟨Z2522,(R (R Z6446 u64 64) u128 128),Z2522,Z2522⟩,⟨Z3352,Z7400,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3694,(R (R Z7617 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1096,(R Z5098 u78 78),Z1096,Z1096⟩,⟨Z2018,(R Z5666 u96 96),Z2018,Z2018⟩,⟨Z2768,Z6858,Z2768,Z2768⟩⟩,⟨⟨Z271,(R Z3980 u78 78),(R (R Z7814 u64 64) u128 128),Z271⟩,⟨(R u23 Z1208 23),(R Z5190 u78 78),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u107 Z2229 107),(R Z5759 u96 96),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2921 113),(R Z7056 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z405 u104 104),(R (R Z4536 u29 29) u93 93),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1403,Z5304,Z1403,Z1403⟩,⟨(R u109 Z2357 109),(R Z6066 u30 30),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 Z3113 45),(R Z7299 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4849 u29 29) u93 93) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1827 107),(R (R Z5463 u29 29) u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2554 113),(R Z6586 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3452,Z7430,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3761,(R Z7658 u30 30),(R u1 Z89 1)⟩,⟨Z1128,(R (R (R (R Z5138 u29 29) u78 78) u93 93) u96 96),Z1128,Z1128⟩,⟨Z2055,Z5701,Z2055,Z2055⟩,⟨Z2784,(R Z6908 u30 30),Z2784,Z2784⟩⟩,⟨⟨Z300,(R Z4170 u78 78),Z300,Z300⟩,⟨(R (R Z1250 u84 84) u87 87),Z5243,(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨(R u43 Z2250 43),(R Z5775 u96 96),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2975,Z7150,Z2975,Z2975⟩⟩,⟨⟨Z495,Z4675,Z495,Z495⟩,⟨(R u23 Z1580 23),(R Z5348 u84 84),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R Z2457 u16 16),Z6206,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3191,(R Z7327 u16 16),Z3191,Z3191⟩⟩,⟨⟨(R u76 Z821 76),(R Z4866 u96 96),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1866,Z5590,Z1866,Z1866⟩,⟨(R u113 Z2614 113),(R (R Z6706 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3496,Z7464,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3828,Z7710,(R Z165 u12 12)⟩,⟨Z1144,(R (R Z5154 u78 78) u96 96),Z1144,Z1144⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5726 u29 29) u93 93),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2836 u87 87),(R Z6937 u30 30),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4274 u84 84) u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1307,(R (R Z5261 u29 29) u93 93),Z1307,Z1307⟩,⟨(R u45 Z2308 45),Z5797,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2996,(R Z7193 u30 30),Z2996,Z2996⟩⟩,⟨⟨(R u107 Z556 107),(R Z4761 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z5374 u84 84) u96 96),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2505 49),(R Z6314 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3237,(R (R Z7366 u16 16) u30 30),Z3237,Z3237⟩⟩,⟨⟨(R Z930 u84 84),(R Z5060 u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u109 Z1924 109),(R Z5611 u96 96),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2666,(R Z6767 u16 16),Z2666,Z2666⟩,⟨Z3572,(R Z7506 u104 104),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3656,(R Z7569 u30 30),(R u65 Z28 65)⟩,⟨Z1001,(R (R Z5083 u78 78) u84 84),Z1001,Z1001⟩,⟨Z1988,(R (R Z5654 u29 29) u93 93),Z1988,Z1988⟩,⟨Z2734,(R (R Z6817 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z237 65),Z3875,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u65 Z237 65)⟩,⟨(R u23 Z1165 23),(R Z5176 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u43 Z2214 43),(R (R Z5747 u29 29) u93 93),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2866 u64 64),(R Z7006 u30 30),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z384,Z4494,Z384,Z384⟩,⟨(R Z1381 u28 28),Z5288,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2329,Z5962,Z2329,Z2329⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7266 u104 104),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4826,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1775,(R Z5412 u84 84),Z1775,Z1775⟩,⟨(R u49 Z2526 49),Z6486,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3372,Z7406,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3712,(R (R Z7631 u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1102,(R (R Z5117 u78 78) u96 96),Z1102,Z1102⟩,⟨Z2038,(R Z5670 u96 96),Z2038,Z2038⟩,⟨Z2772,(R Z6863 u104 104),Z2772,Z2772⟩⟩,⟨⟨Z277,(R (R Z4008 u29 29) u93 93),(R (R Z7829 u64 64) u128 128),Z277⟩,⟨Z1213,(R Z5202 u84 84),Z1213,Z1213⟩,⟨(R u107 Z2234 107),(R Z5763 u96 96),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2942,(R Z7086 u30 30),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4548 u29 29) u93 93),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 (R u76 Z1449 76) 92),Z5308,(R u92 (R u76 Z1449 76) 92),(R u92 (R u76 Z1449 76) 92)⟩,⟨(R u109 Z2363 109),(R (R Z6100 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 Z3137 109),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z756,(R (R Z4853 u29 29) u93 93),Z756,Z756⟩,⟨Z1837,Z5477,Z1837,Z1837⟩,⟨(R u113 Z2558 113),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3458,Z7436,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,Z7665,(R u65 Z117 65)⟩,⟨Z1132,(R (R (R Z5142 u29 29) u78 78) u93 93),Z1132,Z1132⟩,⟨Z2059,(R (R (R Z5709 u29 29) u93 93) u96 96),Z2059,Z2059⟩,⟨Z2795,(R Z6918 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u23 Z320 23),(R Z4184 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1254,(R (R Z5247 u29 29) u93 93),Z1254,Z1254⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z5779 u96 96),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z2983,(R (R (R Z7162 u64 64) u104 104) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z505,Z4703,Z505,Z505⟩,⟨(R u23 Z1590 23),(R Z5360 u84 84),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6226,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3203,(R Z7335 u16 16),Z3203,Z3203⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4872,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1878,Z5597,Z1878,Z1878⟩,⟨Z2628,(R Z6715 u16 16),Z2628,Z2628⟩,⟨Z3522,(R (R (R Z7478 u64 64) u104 104) u128 128),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z174,Z3832,(R (R Z7729 u64 64) u128 128),Z174⟩,⟨(R u23 Z1149 23),(R Z5158 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5730 u29 29) u93 93),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2840,Z6947,Z2840,Z2840⟩⟩,⟨⟨Z357,(R Z4310 u84 84),Z357,Z357⟩,⟨Z1327,(R (R Z5265 u29 29) u93 93),Z1327,Z1327⟩,⟨(R u45 Z2312 45),Z5818,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3005 43),Z7203,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4766 u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5378 u84 84) u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2509 113),Z6330,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3258 u128 128),(R Z7375 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z934,(R Z5064 u78 78),Z934,Z934⟩,⟨Z1939,(R Z5615 u96 96),Z1939,Z1939⟩,⟨(R Z2677 u84 84),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3614,(R (R Z7521 u64 64) u128 128),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3619,Z7542,(R u1 Z8 1)⟩,⟨(R (R Z983 u84 84) u87 87),(R Z5069 u78 78),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1959,Z5628,Z1959,Z1959⟩,⟨(R u49 Z2682 49),Z6788,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u76 Z185 76),Z3858,(R Z7773 u30 30),(R u76 Z185 76)⟩,⟨(R u23 Z1154 23),(R Z5164 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2178,(R (R Z5735 u29 29) u93 93),Z2178,Z2178⟩,⟨Z2847,(R (R Z6970 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z366,(R (R Z4428 u29 29) u93 93),Z366,Z366⟩,⟨Z1340,(R Z5270 u96 96),Z1340,Z1340⟩,⟨(R u109 Z2317 109),Z5838,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3033 107),Z7227,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u76 Z602 76),Z4780,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1742,(R Z5384 u84 84),Z1742,Z1742⟩,⟨(R u113 Z2514 113),(R (R Z6348 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3317,(R (R Z7384 u16 16) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,(R Z7597 u30 30),(R u65 Z34 65)⟩,⟨(R Z1067 u29 29),(R Z5090 u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R Z1993 u104 104),(R (R Z5659 u29 29) u93 93),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2756,Z6834,Z2756,Z2756⟩⟩,⟨⟨Z261,Z3880,Z7801,Z261⟩,⟨(R u23 Z1173 23),(R Z5181 u78 78),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u43 Z2222 43),(R (R Z5752 u29 29) u93 93),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R Z7021 u64 64) u128 128),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨Z393,(R (R (R Z4516 u29 29) u93 93) u96 96),Z393,Z393⟩,⟨(R u92 Z1389 92),Z5294,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2334 45),Z6010,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u92 Z3087 92),(R (R Z7289 u64 64) u128 128),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4836,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1781,(R (R Z5455 u29 29) u93 93),Z1781,Z1781⟩,⟨(R u49 Z2531 49),(R (R Z6530 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3392,(R Z7414 u30 30),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3722,(R (R Z7642 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1114,(R Z5124 u78 78),Z1114,Z1114⟩,⟨(R Z2047 u104 104),Z5687,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2777,(R (R Z6880 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨Z292,(R (R (R Z4146 u29 29) u78 78) u93 93),(R (R (R Z7842 u64 64) u104 104) u128 128),Z292⟩,⟨Z1219,(R Z5207 u84 84),Z1219,Z1219⟩,⟨(R u107 Z2241 107),(R Z5768 u96 96),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2961,(R Z7112 u104 104),Z2961,Z2961⟩⟩,⟨⟨Z469,(R Z4562 u96 96),Z469,Z469⟩,⟨(R (R (R Z1568 u78 78) u93 93) u96 96),(R (R (R Z5316 u29 29) u84 84) u93 93),(R (R (R Z1568 u78 78) u93 93) u96 96),(R (R (R Z1568 u78 78) u93 93) u96 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6154,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3179 u64 64),(R (R Z7314 u16 16) u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z773,(R (R Z4858 u29 29) u93 93),Z773,Z773⟩,⟨Z1856,Z5489,Z1856,Z1856⟩,⟨(R u49 Z2588 49),(R Z6658 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3465,(R Z7457 u30 30),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,(R (R (R Z7677 u64 64) u104 104) u128 128),(R u65 Z130 65)⟩,⟨Z1137,(R (R (R Z5147 u29 29) u78 78) u93 93),Z1137,Z1137⟩,⟨Z2064,(R (R (R Z5714 u29 29) u93 93) u96 96),Z2064,Z2064⟩,⟨Z2816,(R Z6925 u16 16),Z2816,Z2816⟩⟩,⟨⟨Z335,Z4232,Z335,Z335⟩,⟨Z1283,Z5253,Z1283,Z1283⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z5784 u96 96),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z2989,(R Z7177 u16 16),Z2989,Z2989⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4752 u78 78) u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z5367 u29 29) u84 84) u93 93),(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,⟨(R u49 Z2490 49),(R Z6250 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3209,(R Z7345 u16 16),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4885,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1886 u104 104),(R (R Z5604 u29 29) u93 93),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2650,Z6741,Z2650,Z2650⟩,⟨Z3547,(R (R Z7487 u64 64) u128 128),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R (R (R Z7556 u64 64) u104 104) u128 128),(R u65 Z21 65)⟩,⟨(R Z988 u87 87),(R (R Z5075 u78 78) u84 84),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1967,Z5635,Z1967,Z1967⟩,⟨(R u113 Z2714 113),Z6795,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3862,(R (R Z7783 u30 30) u104 104),(R u1 Z200 1)⟩,⟨(R u23 Z1158 23),(R Z5169 u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2202,(R (R Z5739 u29 29) u93 93),Z2202,Z2202⟩,⟨Z2856,(R (R Z6981 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R Z375 u16 16),Z4449,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u92 Z1347 92),(R Z5274 u96 96),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 Z2322 109),Z5855,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3042 107),(R (R Z7237 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R (R (R Z4788 u29 29) u84 84) u93 93),(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨Z1768,(R Z5398 u84 84),Z1768,Z1768⟩,⟨(R u113 Z2518 113),Z6394,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3326,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3686,(R Z7602 u30 30),(R u1 Z39 1)⟩,⟨(R Z1093 u93 93),(R Z5095 u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2006,(R Z5663 u96 96),Z2006,Z2006⟩,⟨Z2762,(R Z6851 u30 30),Z2762,Z2762⟩⟩,⟨⟨Z268,Z3884,(R Z7806 u104 104),Z268⟩,⟨(R u23 Z1205 23),(R Z5187 u78 78),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u107 Z2226 107),(R Z5756 u96 96),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2891 u104 104) u128 128),(R (R Z7033 u64 64) u128 128),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨(R Z402 u104 104),(R (R Z4530 u29 29) u93 93),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u92 Z1394 92),Z5299,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2338 45),(R (R Z6026 u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3099 u128 128),(R Z7295 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z736,Z4846,Z736,Z736⟩,⟨(R u107 Z1815 107),(R (R Z5460 u29 29) u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2551 113),(R Z6574 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3417,(R Z7425 u30 30),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R Z7655 u30 30),(R u65 Z71 65)⟩,⟨Z1125,(R (R Z5128 u78 78) u96 96),Z1125,Z1125⟩,⟨Z2052,Z5697,Z2052,Z2052⟩,⟨Z2781,Z6887,Z2781,Z2781⟩⟩,⟨⟨(R Z297 u78 78),(R Z4162 u78 78),(R (R Z7851 u64 64) u128 128),(R Z297 u78 78)⟩,⟨Z1243,Z5235,Z1243,Z1243⟩,⟨(R u43 Z2245 43),(R Z5772 u96 96),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2971,(R (R Z7139 u30 30) u104 104),Z2971,Z2971⟩⟩,⟨⟨Z484,(R Z4586 u96 96),Z484,Z484⟩,⟨(R u23 Z1577 23),(R Z5344 u84 84),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6178,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3183 u30 30),(R Z7321 u16 16),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u76 Z808 76),(R Z4863 u96 96),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1861,Z5503,Z1861,Z1861⟩,⟨(R u113 Z2605 113),(R (R Z6688 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3491,Z7461,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3817,(R (R Z7687 u64 64) u128 128),(R Z162 u12 12)⟩,⟨Z1141,(R (R Z5151 u78 78) u96 96),Z1141,Z1141⟩,⟨Z2068,(R (R Z5720 u29 29) u93 93),Z2068,Z2068⟩,⟨Z2827,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R Z349 u87 87),Z4250,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1304,(R (R (R Z5258 u29 29) u93 93) u96 96),Z1304,Z1304⟩,⟨(R u45 Z2301 45),Z5789,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2993,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R (R Z4758 u78 78) u96 96),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R (R Z5371 u29 29) u84 84) u93 93),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u49 Z2499 49),Z6294,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3234 u64 64),(R (R Z7363 u16 16) u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z906,Z4898,Z906,Z906⟩,⟨Z1890,(R Z5608 u96 96),Z1890,Z1890⟩,⟨Z2659,(R (R Z6763 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3560,Z7501,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3652,(R (R Z7563 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z995,(R (R Z5080 u78 78) u84 84),Z995,Z995⟩,⟨Z1979,Z5646,Z1979,Z1979⟩,⟨(R u113 Z2725 113),Z6803,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3868,(R Z7788 u30 30),(R u65 Z227 65)⟩,⟨(R u23 Z1162 23),(R Z5173 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2206,(R (R Z5744 u29 29) u93 93),Z2206,Z2206⟩,⟨Z2863,(R (R Z7003 u30 30) u104 104),Z2863,Z2863⟩⟩,⟨⟨Z380,(R (R Z4470 u29 29) u93 93),Z380,Z380⟩,⟨Z1353,Z5281,Z1353,Z1353⟩,⟨(R u109 Z2326 109),Z5866,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3052,(R (R Z7259 u30 30) u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u76 Z613 76),(R Z4796 u84 84),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1772,(R Z5408 u84 84),Z1772,Z1772⟩,⟨(R u49 Z2523 49),(R (R Z6448 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3353,(R Z7402 u30 30),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3707,(R (R (R Z7622 u64 64) u104 104) u128 128),(R u1 Z43 1)⟩,⟨Z1098,(R Z5099 u78 78),Z1098,Z1098⟩,⟨Z2020,(R Z5667 u96 96),Z2020,Z2020⟩,⟨Z2769,Z6859,Z2769,Z2769⟩⟩,⟨⟨Z272,(R Z3986 u84 84),(R (R Z7816 u64 64) u128 128),Z272⟩,⟨(R u23 Z1209 23),(R (R (R Z5197 u29 29) u84 84) u93 93),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u107 Z2230 107),(R Z5760 u96 96),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2924 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z406,(R (R Z4540 u29 29) u93 93),Z406,Z406⟩,⟨Z1412,Z5305,Z1412,Z1412⟩,⟨(R u109 Z2358 109),Z6074,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 Z3117 45),(R (R Z7301 u16 16) u104 104),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4850 u29 29) u93 93),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1828 107),Z5473,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2555 113),(R Z6590 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3454,Z7432,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R (R (R Z7659 u30 30) u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1129,(R (R (R Z5139 u29 29) u78 78) u93 93),Z1129,Z1129⟩,⟨Z2056,Z5705,Z2056,Z2056⟩,⟨Z2785,Z6909,Z2785,Z2785⟩⟩,⟨⟨(R u23 Z308 23),(R Z4172 u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R (R Z1251 u87 87) u96 96),Z5244,(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨(R u107 Z2269 107),(R Z5776 u96 96),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2978,(R (R Z7151 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z499 76),Z4676,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u23 Z1581 23),(R (R (R Z5352 u29 29) u84 84) u93 93),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6214,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3193,(R Z7330 u16 16),Z3193,Z3193⟩⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R Z4867 u96 96),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1867,Z5593,Z1867,Z1867⟩,⟨(R u113 Z2616 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3498,Z7466,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3829,(R (R Z7711 u64 64) u128 128),(R Z166 u12 12)⟩,⟨Z1145,(R (R Z5155 u78 78) u96 96),Z1145,Z1145⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5727 u29 29) u93 93),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2837 u87 87),Z6938,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z353,(R (R Z4276 u84 84) u96 96),Z353,Z353⟩,⟨Z1315,(R (R Z5262 u29 29) u93 93),Z1315,Z1315⟩,⟨(R u45 Z2309 45),Z5798,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2997,Z7194,Z2997,Z2997⟩⟩,⟨⟨(R u107 Z557 107),(R Z4763 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5375 u84 84) u96 96),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2506 113),Z6318,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3250,(R (R Z7368 u16 16) u30 30),Z3250,Z3250⟩⟩,⟨⟨(R Z931 u84 84),(R Z5061 u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u109 Z1925 109),(R Z5612 u96 96),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2671,(R Z6771 u16 16),Z2671,Z2671⟩,⟨Z3575,Z7507,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3671,(R Z7572 u104 104),(R u65 Z29 65)⟩,⟨Z1002,(R (R Z5084 u78 78) u84 84),Z1002,Z1002⟩,⟨Z1989,(R (R Z5655 u29 29) u93 93),Z1989,Z1989⟩,⟨Z2748,(R Z6820 u30 30),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z239 65),Z3876,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u65 Z239 65)⟩,⟨(R u23 Z1166 23),(R Z5177 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u43 Z2216 43),(R (R Z5748 u29 29) u93 93),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2867,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z385,Z4502,Z385,Z385⟩,⟨(R Z1382 u28 28),Z5289,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2330 45),Z5970,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3076 u28 28),Z7270,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4827 u29 29) u93 93),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1777,(R Z5414 u84 84),Z1777,Z1777⟩,⟨(R u49 Z2527 49),(R (R Z6490 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3373,Z7408,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,(R (R Z7632 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1105,(R Z5118 u78 78),Z1105,Z1105⟩,⟨Z2041,(R Z5671 u96 96),Z2041,Z2041⟩,⟨Z2773,(R (R Z6868 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨Z283,(R Z4012 u96 96),(R (R Z7831 u64 64) u128 128),Z283⟩,⟨Z1214,(R Z5203 u84 84),Z1214,Z1214⟩,⟨(R u107 Z2235 107),(R Z5764 u96 96),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2946,Z7087,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4550 u29 29) u93 93),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 (R u76 Z1455 76) 92),Z5309,(R u92 (R u76 Z1455 76) 92),(R u92 (R u76 Z1455 76) 92)⟩,⟨(R Z2381 u78 78),Z6102,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u109 Z3139 109),(R Z7307 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z758,(R (R Z4854 u29 29) u93 93),Z758,Z758⟩,⟨Z1840,Z5478,Z1840,Z1840⟩,⟨Z2574,(R (R Z6626 u64 64) u128 128),Z2574,Z2574⟩,⟨Z3460,Z7439,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,(R (R Z7666 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1133,(R (R (R Z5143 u29 29) u78 78) u93 93),Z1133,Z1133⟩,⟨Z2060,(R (R (R Z5710 u29 29) u93 93) u96 96),Z2060,Z2060⟩,⟨(R u23 Z2796 23),(R Z6919 u16 16),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨Z328,Z4206,Z328,Z328⟩,⟨(R Z1275 u29 29),(R Z5248 u96 96),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u107 Z2273 107),(R Z5780 u96 96),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2984,(R (R Z7169 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R Z510 u78 78),Z4704,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1591,(R Z5361 u84 84),Z1591,Z1591⟩,⟨(R Z2483 u104 104),(R (R Z6230 u64 64) u128 128),(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨(R Z3205 u128 128),(R Z7338 u16 16),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4876,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1879,(R (R (R Z5598 u29 29) u93 93) u96 96),Z1879,Z1879⟩,⟨Z2645,(R Z6722 u30 30),Z2645,Z2645⟩,⟨Z3536,Z7480,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3847,(R (R Z7731 u64 64) u128 128),(R u76 Z176 76)⟩,⟨(R u23 Z1150 23),(R Z5159 u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2155,(R (R Z5731 u29 29) u93 93),Z2155,Z2155⟩,⟨Z2841,(R (R Z6958 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z359,Z4318,Z359,Z359⟩,⟨(R (R Z1333 u28 28) u30 30),(R (R Z5266 u29 29) u93 93),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u109 Z2313 109),Z5819,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u43 Z3009 43),Z7207,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R Z4767 u78 78),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5379 u84 84) u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2510 113),Z6334,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3260 u128 128),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z936,(R Z5065 u78 78),Z936,Z936⟩,⟨Z1943,(R Z5616 u96 96),Z1943,Z1943⟩,⟨(R Z2678 u84 84),Z6779,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3615,(R Z7531 u30 30),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R (R Z7545 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R (R Z984 u84 84) u87 87),(R Z5070 u78 78),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1962,Z5630,Z1962,Z1962⟩,⟨(R u49 Z2688 49),Z6790,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3859,(R (R (R Z7775 u30 30) u64 64) u128 128),(R Z190 u84 84)⟩,⟨(R u23 Z1155 23),(R Z5165 u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2180,(R (R Z5736 u29 29) u93 93),Z2180,Z2180⟩,⟨Z2850,(R Z6973 u30 30),Z2850,Z2850⟩⟩,⟨⟨Z369,(R Z4430 u96 96),Z369,Z369⟩,⟨(R u92 Z1344 92),(R Z5271 u96 96),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 Z2319 109),Z5843,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3035 107),Z7230,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4781,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨Z1754,(R Z5385 u84 84),Z1754,Z1754⟩,⟨(R u113 Z2515 113),(R Z6366 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3321,(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3682,(R (R Z7599 u30 30) u104 104),Z35⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R (R Z5091 u29 29) u78 78) u93 93),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1994,(R (R Z5660 u29 29) u93 93),Z1994,Z1994⟩,⟨Z2757,(R (R Z6838 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨Z262,Z3881,(R (R Z7802 u64 64) u128 128),Z262⟩,⟨Z1201,(R Z5183 u78 78),Z1201,Z1201⟩,⟨(R u43 Z2223 43),(R Z5753 u96 96),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2888 u128 128),(R Z7025 u104 104),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z396,(R (R Z4520 u29 29) u93 93),Z396,Z396⟩,⟨(R u92 Z1390 92),Z5295,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 Z2335 45),Z6014,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u92 Z3093 92),(R (R Z7291 u64 64) u128 128),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4838 u29 29) u93 93),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1782,(R (R Z5456 u29 29) u93 93),Z1782,Z1782⟩,⟨(R u49 Z2532 49),(R (R Z6532 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3393,Z7419,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R Z7652 u30 30),(R u65 Z68 65)⟩,⟨Z1122,(R Z5125 u78 78),Z1122,Z1122⟩,⟨Z2048,Z5691,Z2048,Z2048⟩,⟨Z2778,(R (R Z6882 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4148 u29 29) u78 78) u93 93),(R (R Z7845 u64 64) u128 128),(R Z294 u78 78)⟩,⟨Z1220,(R (R Z5211 u29 29) u93 93),Z1220,Z1220⟩,⟨Z2242,(R Z5769 u96 96),Z2242,Z2242⟩,⟨Z2962,(R (R Z7117 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨Z476,(R Z4570 u96 96),Z476,Z476⟩,⟨(R (R (R Z1569 u78 78) u93 93) u96 96),(R Z5324 u84 84),(R (R (R Z1569 u78 78) u93 93) u96 96),(R (R (R Z1569 u78 78) u93 93) u96 96)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6166 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7316 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z774,(R Z4859 u96 96),Z774,Z774⟩,⟨Z1858,Z5494,Z1858,Z1858⟩,⟨(R u113 Z2602 113),(R (R (R Z6670 u64 64) u104 104) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3467,(R Z7458 u30 30),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z139,Z3811,(R (R Z7681 u64 64) u128 128),Z139⟩,⟨Z1138,(R (R Z5148 u78 78) u96 96),Z1138,Z1138⟩,⟨Z2065,(R (R (R Z5715 u29 29) u93 93) u96 96),Z2065,Z2065⟩,⟨Z2818,(R (R Z6926 u16 16) u104 104),Z2818,Z2818⟩⟩,⟨⟨Z341,Z4238,Z341,Z341⟩,⟨Z1284,Z5255,Z1284,Z1284⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z5786 u96 96),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z2990,(R (R Z7179 u16 16) u30 30),Z2990,Z2990⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z4753 u78 78),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R (R Z1621 u93 93) u96 96),(R (R (R Z5368 u29 29) u84 84) u93 93),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u49 Z2491 49),(R Z6262 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3210 u128 128),(R Z7351 u16 16),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z883,Z4891,Z883,Z883⟩,⟨Z1887,(R (R Z5605 u29 29) u93 93),Z1887,Z1887⟩,⟨Z2651,(R (R Z6747 u64 64) u128 128),Z2651,Z2651⟩,⟨Z3553,(R (R Z7488 u64 64) u128 128),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,Z7558,(R u65 Z22 65)⟩,⟨Z990,(R (R (R (R Z5077 u29 29) u78 78) u84 84) u93 93),Z990,Z990⟩,⟨Z1968,Z5643,Z1968,Z1968⟩,⟨(R u113 Z2718 113),(R Z6797 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3863,(R (R Z7784 u30 30) u104 104),(R u65 Z221 65)⟩,⟨(R u23 Z1159 23),(R Z5170 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2203,(R (R Z5740 u29 29) u93 93),Z2203,Z2203⟩,⟨Z2859,Z6984,Z2859,Z2859⟩⟩,⟨⟨(R Z377 u16 16),Z4450,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u92 Z1348 92),(R Z5275 u96 96),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 Z2323 109),Z5856,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3044 107),(R Z7239 u30 30),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u76 Z609 76),(R (R Z4789 u84 84) u96 96),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1769,(R Z5399 u84 84),Z1769,Z1769⟩,⟨(R u113 Z2519 113),(R (R Z6398 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3328,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3688,(R (R (R Z7604 u30 30) u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5096 u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2008,(R Z5664 u96 96),Z2008,Z2008⟩,⟨Z2763,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨Z269,Z3885,(R (R (R Z7807 u64 64) u104 104) u128 128),Z269⟩,⟨(R u23 Z1206 23),(R Z5188 u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u107 Z2227 107),(R Z5757 u96 96),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z2892 u104 104) u128 128),(R (R Z7036 u64 64) u128 128),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R Z403 u104 104),(R (R Z4532 u29 29) u93 93),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u92 Z1395 92),Z5301,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2339 45),(R (R Z6028 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3105,(R Z7296 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R Z746 u16 16),Z4847,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1818 107),(R (R Z5461 u29 29) u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2552 113),(R (R Z6578 u30 30) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3418,Z7426,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z87,Z3759,(R Z7656 u30 30),Z87⟩,⟨Z1126,(R Z5133 u78 78),Z1126,Z1126⟩,⟨Z2053,Z5699,Z2053,Z2053⟩,⟨Z2782,(R Z6895 u104 104),Z2782,Z2782⟩⟩,⟨⟨(R Z298 u78 78),(R Z4166 u78 78),(R (R Z7852 u64 64) u128 128),(R Z298 u78 78)⟩,⟨(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R Z5236 u29 29) u93 93),(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96)⟩,⟨(R u43 Z2247 43),(R Z5773 u96 96),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2972,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2972,Z2972⟩⟩,⟨⟨(R u76 Z488 76),Z4654,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1578,(R Z5346 u84 84),Z1578,Z1578⟩,⟨Z2435,Z6186,Z2435,Z2435⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7323 u16 16) u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u76 Z810 76),(R Z4864 u96 96),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1862,(R (R Z5587 u29 29) u93 93),Z1862,Z1862⟩,⟨(R u113 Z2612 113),(R (R Z6698 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3493,(R Z7462 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3823,(R Z7703 u30 30),(R Z163 u12 12)⟩,⟨Z1142,(R (R Z5152 u78 78) u96 96),Z1142,Z1142⟩,⟨Z2069,(R (R Z5722 u29 29) u93 93),Z2069,Z2069⟩,⟨Z2830,Z6933,Z2830,Z2830⟩⟩,⟨⟨(R Z350 u87 87),(R Z4262 u84 84),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1305 u93 93),(R (R Z5259 u29 29) u93 93),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u45 Z2306 45),Z5791,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2994,Z7188,Z2994,Z2994⟩⟩,⟨⟨(R u107 Z551 107),(R Z4759 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z5372 u29 29) u84 84) u93 93),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u49 Z2500 49),Z6302,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3235 u64 64),(R (R (R Z7364 u16 16) u30 30) u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z908,Z4901,Z908,Z908⟩,⟨(R u45 Z1892 45),(R Z5609 u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2660,(R Z6764 u16 16),Z2660,Z2660⟩,⟨Z3561,(R Z7503 u30 30),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3653,(R (R Z7565 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z996,(R (R Z5081 u78 78) u84 84),Z996,Z996⟩,⟨Z1986,Z5647,Z1986,Z1986⟩,⟨(R u113 Z2726 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3873,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u65 Z232 65)⟩,⟨(R u23 Z1163 23),(R Z5174 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u43 Z2212 43),(R (R Z5745 u29 29) u93 93),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2864 u64 64),(R Z7004 u30 30),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z381,(R (R Z4472 u29 29) u93 93),Z381,Z381⟩,⟨Z1358,Z5282,Z1358,Z1358⟩,⟨(R u109 Z2327 109),Z5867,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3073 u64 64),(R Z7263 u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z618,Z4806,Z618,Z618⟩,⟨Z1773,(R Z5410 u84 84),Z1773,Z1773⟩,⟨(R u49 Z2524 49),(R Z6458 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,Z7403,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R (R Z7626 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1099,(R Z5101 u78 78),Z1099,Z1099⟩,⟨Z2021,(R Z5668 u96 96),Z2021,Z2021⟩,⟨Z2770,Z6861,Z2770,Z2770⟩⟩,⟨⟨Z273,Z3998,(R (R Z7817 u64 64) u128 128),Z273⟩,⟨(R u23 Z1210 23),(R (R Z5198 u84 84) u96 96),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u107 Z2232 107),(R Z5761 u96 96),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2928 113),Z7074,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4542 u29 29) u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 (R u76 Z1442 76) 92),Z5306,(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R u109 Z2360 109),(R Z6078 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 Z3119 45),(R Z7302 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z750,(R (R Z4851 u29 29) u93 93),Z750,Z750⟩,⟨(R u107 Z1830 107),Z5474,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2556 113),(R Z6594 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3455,(R (R Z7433 u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,(R Z7661 u104 104),(R u1 Z100 1)⟩,⟨Z1130,(R (R (R Z5140 u29 29) u78 78) u93 93),Z1130,Z1130⟩,⟨Z2057,Z5707,Z2057,Z2057⟩,⟨Z2786,(R (R Z6916 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨Z309,(R Z4174 u78 78),Z309,Z309⟩,⟨(R (R (R Z1252 u84 84) u87 87) u96 96),Z5245,(R (R (R Z1252 u84 84) u87 87) u96 96),(R (R (R Z1252 u84 84) u87 87) u96 96)⟩,⟨(R u107 Z2270 107),(R Z5777 u96 96),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2979,(R (R Z7157 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z500 76),Z4692,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1582,(R (R Z5353 u84 84) u96 96),Z1582,Z1582⟩,⟨(R (R Z2459 u16 16) u64 64),Z6218,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3201,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4868,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1873,Z5595,Z1873,Z1873⟩,⟨(R u113 Z2617 113),(R (R Z6710 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3517,(R (R Z7467 u64 64) u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3830,(R (R (R Z7722 u64 64) u104 104) u128 128),(R Z167 u12 12)⟩,⟨Z1146,(R (R Z5156 u78 78) u96 96),Z1146,Z1146⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5728 u29 29) u93 93),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2838 u87 87),Z6942,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z354,(R Z4282 u84 84),Z354,Z354⟩,⟨Z1316,(R (R Z5263 u29 29) u93 93),Z1316,Z1316⟩,⟨(R u45 Z2310 45),Z5807,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2998,Z7197,Z2998,Z2998⟩⟩,⟨⟨(R u107 Z558 107),(R Z4764 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5376 u84 84) u96 96),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2507 113),Z6322,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3252,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z3252,Z3252⟩⟩,⟨⟨(R Z932 u84 84),(R (R (R Z5062 u29 29) u78 78) u93 93),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u109 Z1930 109),(R Z5613 u96 96),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2675,(R (R Z6773 u16 16) u104 104),Z2675,Z2675⟩,⟨Z3578,(R (R Z7511 u64 64) u128 128),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3672,Z7574,(R u65 Z30 65)⟩,⟨Z1005,(R (R Z5085 u78 78) u84 84),Z1005,Z1005⟩,⟨(R Z1990 u104 104),(R (R Z5656 u29 29) u93 93),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2749,Z6824,Z2749,Z2749⟩⟩,⟨⟨Z244,Z3877,(R (R (R Z7796 u30 30) u64 64) u128 128),Z244⟩,⟨(R u23 Z1167 23),(R Z5178 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u43 Z2218 43),(R (R Z5749 u29 29) u93 93),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2870,(R Z7010 u104 104),Z2870,Z2870⟩⟩,⟨⟨Z387,Z4506,Z387,Z387⟩,⟨(R Z1385 u28 28),Z5290,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2331 45),(R Z5994 u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7271 u64 64) u128 128),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4828 u96 96),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1778,(R (R Z5432 u29 29) u93 93),Z1778,Z1778⟩,⟨(R u49 Z2528 49),(R (R Z6492 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3375,Z7409,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,Z7635,(R u65 Z64 65)⟩,⟨Z1107,(R Z5119 u78 78),Z1107,Z1107⟩,⟨(R Z2043 u104 104),Z5672,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2774,(R Z6869 u104 104),Z2774,Z2774⟩⟩,⟨⟨Z285,(R Z4122 u78 78),(R (R (R Z7836 u64 64) u104 104) u128 128),Z285⟩,⟨Z1215,(R Z5204 u84 84),Z1215,Z1215⟩,⟨(R u107 Z2238 107),(R Z5765 u96 96),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2950,(R Z7098 u30 30),Z2950,Z2950⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4552 u29 29) u93 93),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u96 96),Z5310,(R (R u92 (R Z1461 u84 84) 92) u96 96),(R (R u92 (R Z1461 u84 84) 92) u96 96)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6110,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3143 109),(R Z7308 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z764,(R (R Z4855 u29 29) u93 93),Z764,Z764⟩,⟨Z1849,Z5481,Z1849,Z1849⟩,⟨Z2575,(R (R Z6628 u64 64) u128 128),Z2575,Z2575⟩,⟨Z3462,(R (R Z7443 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,(R Z7667 u104 104),(R u65 Z126 65)⟩,⟨Z1134,(R (R (R Z5144 u29 29) u78 78) u93 93),Z1134,Z1134⟩,⟨Z2061,(R (R (R Z5711 u29 29) u93 93) u96 96),Z2061,Z2061⟩,⟨(R u23 Z2797 23),(R Z6920 u16 16),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z330,(R (R Z4212 u29 29) u93 93),Z330,Z330⟩,⟨(R Z1276 u29 29),Z5249,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u107 Z2274 107),(R Z5781 u96 96),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2985,(R (R Z7172 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨Z512,Z4706,Z512,Z512⟩,⟨(R u23 Z1592 23),(R (R (R (R Z5363 u29 29) u84 84) u93 93) u96 96),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R Z2484 u128 128),(R (R Z6232 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3206 u128 128),(R Z7339 u16 16),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4878,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1883,(R (R Z5601 u29 29) u93 93),Z1883,Z1883⟩,⟨Z2646,(R (R Z6730 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3540,Z7481,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3848,(R (R Z7732 u64 64) u128 128),(R u76 Z178 76)⟩,⟨(R u23 Z1151 23),(R Z5161 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2175,(R (R Z5732 u29 29) u93 93),Z2175,Z2175⟩,⟨Z2843,Z6959,Z2843,Z2843⟩⟩,⟨⟨Z360,Z4340,Z360,Z360⟩,⟨(R u92 Z1334 92),(R (R Z5267 u29 29) u93 93),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u109 Z2314 109),Z5828,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3018 43),Z7210,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u76 Z596 76),Z4772,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5380 u84 84) u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2511 113),Z6338,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3261 u128 128),(R (R Z7377 u16 16) u104 104),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u23 Z941 23),(R Z5066 u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1949,Z5617,Z1949,Z1949⟩,⟨(R Z2679 u84 84),Z6781,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3616,(R Z7534 u30 30),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35082 ok35082)
