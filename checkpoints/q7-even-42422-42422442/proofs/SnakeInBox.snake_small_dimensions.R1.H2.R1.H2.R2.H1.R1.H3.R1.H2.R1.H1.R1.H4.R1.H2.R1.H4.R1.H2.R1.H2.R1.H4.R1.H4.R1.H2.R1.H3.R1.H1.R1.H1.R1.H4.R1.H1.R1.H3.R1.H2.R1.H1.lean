import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s32695 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2056315) (lf 8707746001783609655338) (lf 57349)) (node (lf 1946378259) (lf 711647907975233552) (lf 1946378259) (lf 1946378259)) (node (lf 9076626847213796245654) (lf 17046683712) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729159) (lf 8781415867995595816972) (lf 729159) (lf 729159))) (node (node (lf 79791760605869320014209028) (lf 3244301) (lf 9003056057440805912656) (lf 79791760605869320014209028)) (node (lf 100616656707719) (lf 7527172385566955733016) (lf 100616656707719) (lf 100616656707719)) (node (lf 140200551866551) (lf 116009215361044) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510321741) (lf 6567779561946705330196) (lf 6510321741) (lf 6510321741))) (node (node (lf 2080497671) (lf 3408201) (lf 2080497671) (lf 2080497671)) (node (lf 1053936882281627786) (lf 1008918473160097820) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107668906181) (lf 1004403883784994864) (lf 128107668906181) (lf 128107668906181)) (node (lf 6778560549) (lf 1044928582776586282) (lf 6778560549) (lf 6778560549))) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941055115281) (lf 102266124582956) (lf 26941055115281) (lf 26941055115281)) (node (lf 131405532684431) (lf 8560036922513145774088) (lf 131405532684431) (lf 131405532684431)) (node (lf 130307900154029) (lf 7231925407792333471780) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 7158066364012550996100) (lf 2072701) (lf 7674701315354766327856) (lf 7158066364012550996100)) (node (lf 1279072873654419468) (lf 7822176171160722800656) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 101717040758936) (lf 13691125836) (lf 101717040758936) (lf 101717040758936)) (node (lf 2023635) (lf 8707691942095406694412) (lf 2023635) (lf 2023635))) (node (node (lf 7379382255801213173892) (lf 3490077) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31338833174537) (lf 837756396002066460) (lf 31338833174537) (lf 31338833174537)) (node (lf 1614019) (lf 122606687879206) (lf 1614019) (lf 1614019)) (node (lf 778319) (lf 7010555462912068419604) (lf 778319) (lf 778319))) (node (node (lf 9346855575561) (lf 3490133) (lf 9346855575561) (lf 9346855575561)) (node (lf 97318390292621) (lf 16912449564) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893197963) (lf 950367285863284792) (lf 13893197963) (lf 13893197963)) (node (lf 15638257863) (lf 1044932980823097394) (lf 15638257863) (lf 15638257863))) (node (node (lf 954846693886673028) (lf 10940039198) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3959873587) (lf 837769590544482358) (lf 3959873587) (lf 3959873587)) (node (lf 53331750395977) (lf 8707691939896383438856) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773452495) (lf 8707800041680603316260) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 10000375941) (lf 14093884496544902529118) (lf 7674674294856513683506) (lf 10000375941)) (node (lf 88521357598865) (lf 8265042144118633463824) (lf 88521357598865) (lf 88521357598865)) (node (lf 12550758555) (lf 138553498501216) (lf 12550758555) (lf 12550758555)) (node (lf 14564368585) (lf 6789140487533087719438) (lf 14564368585) (lf 14564368585))) (node (node (lf 1155085) (lf 3309863) (lf 1155085) (lf 1155085)) (node (lf 128104447402149) (lf 954857684640038940) (lf 128104447402149) (lf 128104447402149)) (node (lf 125907840311429) (lf 950356289404665892) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101272225) (lf 9002893894868871446548) (lf 15101272225) (lf 15101272225))) (node (node (lf 97316511015053) (lf 3539297) (lf 97316511015053) (lf 97316511015053)) (node (lf 15906218125) (lf 8265042151815214858270) (lf 15906218125) (lf 15906218125)) (node (lf 130306155323595) (lf 1099008065611399276) (lf 130306155323595) (lf 130306155323595)) (node (lf 128108541542600) (lf 1062963872007028816) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10671546503) (lf 10939662400) (lf 10671546503) (lf 10671546503)) (node (lf 7852154917) (lf 109963645616186) (lf 7852154917) (lf 7852154917)) (node (lf 114912858284177) (lf 7231790286609372577804) (lf 114912858284177) (lf 114912858284177)) (node (lf 13577312605488510992432) (lf 9002812839971183280166) (lf 13577312605488510992432) (lf 13577312605488510992432)))) (node (node (node (lf 11208351879) (lf 3162371) (lf 8707746009480191049784) (lf 11208351879)) (node (lf 1351717) (lf 711652308303462424) (lf 1351717) (lf 1351717)) (node (lf 4362592311) (lf 950349690724188172) (lf 4362592311) (lf 4362592311)) (node (lf 1827037) (lf 8781695092272004923406) (lf 1827037) (lf 1827037))) (node (node (lf 112711552835723) (lf 3391803) (lf 112711552835723) (lf 112711552835723)) (node (lf 128105521160329) (lf 113254932676636) (lf 128105521160329) (lf 128105521160329)) (node (lf 8486430125394151096454) (lf 1062965521677123622) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990891) (lf 765703206855852070) (lf 1990891) (lf 1990891))) (node (node (lf 114910844559497) (lf 3457393) (lf 114910844559497) (lf 114910844559497)) (node (lf 7449600043) (lf 954855485616947240) (lf 7449600043) (lf 7449600043)) (node (lf 8707854109071898083468) (lf 765699906710355976) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846250155) (lf 6789167521225479897124) (lf 16846250155) (lf 16846250155))) (node (node (lf 101715631349909) (lf 15033172003) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015777091763) (lf 112157702848576) (lf 105015777091763) (lf 105015777091763)) (node (lf 1990867) (lf 6789140486433576091660) (lf 1990867) (lf 1990867)) (node (lf 138554908754148) (lf 7231916403891613597738) (lf 138554908754148) (lf 138554908754148))))) (node (node (node (node (lf 1138821) (lf 8523833403) (lf 8707908131370195288106) (lf 1138821)) (node (lf 3959676955) (lf 918813493921284112) (lf 3959676955) (lf 3959676955)) (node (lf 4362543159) (lf 7822347338732888768584) (lf 4362543159) (lf 4362543159)) (node (lf 679959) (lf 7010555458514021908492) (lf 679959) (lf 679959))) (node (node (lf 92919001325703) (lf 3408145) (lf 92919001325703) (lf 92919001325703)) (node (lf 1035927981128999074) (lf 8265060162915189489688) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 139650796044470) (lf 950350790772703252) (lf 139650796044470) (lf 139650796044470)) (node (lf 8389369941) (lf 9002749779680795328532) (lf 8389369941) (lf 8389369941))) (node (node (lf 87420906365063) (lf 3457357) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941055131685) (lf 1144026463994478620) (lf 26941055131685) (lf 26941055131685)) (node (lf 7969930299079227113608) (lf 1044957720908464176) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241445) (lf 801737501433020464) (lf 15638241445) (lf 15638241445))) (node (node (lf 5704425491) (lf 3539327) (lf 5704425491) (lf 5704425491)) (node (lf 62125695672337) (lf 109962706092076) (lf 62125695672337) (lf 62125695672337)) (node (lf 8781650092566125265038) (lf 7674611221371986198536) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135037413930598604) (lf 8781451909986754379812) (lf 1135037413930598604) (lf 1135037413930598604)))) (node (node (node (lf 2483101701) (lf 1711436585663037532) (lf 9002866888664269963312) (lf 2483101701)) (node (lf 10551960982613777399822) (lf 9371720687753653223440) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 67623924949035) (lf 116562057658446) (lf 67623924949035) (lf 67623924949035)) (node (lf 2023623) (lf 9003074034455920082956) (lf 2023623) (lf 2023623))) (node (node (lf 2885787659) (lf 3440927) (lf 2885787659) (lf 2885787659)) (node (lf 26940786647049) (lf 927828389891653660) (lf 26940786647049) (lf 26940786647049)) (node (lf 46734412161093) (lf 116010423418930) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827023) (lf 6789203541226405904404) (lf 1827023) (lf 1827023))) (node (node (lf 44531361898505) (lf 3539287) (lf 44531361898505) (lf 44531361898505)) (node (lf 11611234445) (lf 92369580261406) (lf 11611234445) (lf 11611234445)) (node (lf 59928551710789) (lf 1062972119954849848) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781927) (lf 936849888300892216) (lf 16577781927) (lf 16577781927))) (node (node (lf 1677910035) (lf 918828892922937388) (lf 1677910035) (lf 1677910035)) (node (lf 102816619585683) (lf 7527172402059630149686) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750395921) (lf 8560226073697495678984) (lf 53331750395921) (lf 53331750395921)) (node (lf 139654017630414) (lf 6494019617145101828134) (lf 139654017630414) (lf 139654017630414)))) (node (node (node (lf 13221666949) (lf 115457101795695841518534718) (lf 7674701316454277955634) (lf 13221666949)) (node (lf 88521290481808) (lf 112159850332176) (lf 88521290481808) (lf 88521290481808)) (node (lf 16980074669) (lf 139654889193596) (lf 16980074669) (lf 16980074669)) (node (lf 14564270233) (lf 7674611224670521081870) (lf 14564270233) (lf 14564270233))) (node (node (lf 24740957921293) (lf 3309867) (lf 24740957921293) (lf 24740957921293)) (node (lf 101716168335497) (lf 918834384642424860) (lf 101716168335497) (lf 101716168335497)) (node (lf 8412670170696942895236) (lf 950360687451242532) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 876645) (lf 747687708834709540) (lf 876645) (lf 876645))) (node (node (lf 114908697059465) (lf 3178857) (lf 114908697059465) (lf 114908697059465)) (node (lf 3288686607) (lf 112160789856286) (lf 3288686607) (lf 3288686607)) (node (lf 130306155323589) (lf 7674476113383164837896) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108541313192) (lf 1071984265401319528) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 31337759285257) (lf 548928) (lf 31337759285257) (lf 31337759285257)) (node (lf 7852204053) (lf 123157785346106) (lf 7852204053) (lf 7852204053)) (node (lf 123709085556881) (lf 747685508469276684) (lf 123709085556881) (lf 123709085556881)) (node (lf 1990771) (lf 8781478932684030279718) (lf 1990771) (lf 1990771)))) (node (node (node (lf 7305658333200028598407) (lf 3293443) (lf 8707908139066776682552) (lf 7305658333200028598407)) (node (lf 125905692598437) (lf 92369177608216) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523358271) (lf 950357387305697292) (lf 8523358271) (lf 8523358271)) (node (lf 1810587) (lf 747685509006147604) (lf 1810587) (lf 1810587))) (node (node (lf 112711552835717) (lf 3408193) (lf 112711552835717) (lf 112711552835717)) (node (lf 8560118005452542083208) (lf 524316) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259970569) (lf 950360687853895722) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990819) (lf 855775199403425830) (lf 1990819) (lf 1990819))) (node (node (lf 7674638247921714299016) (lf 3449251) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7449403407) (lf 7822320299542938452008) (lf 7449403407) (lf 7449403407)) (node (lf 100948774286038799349235726) (lf 1044923083607834632) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930661) (lf 8560054952304818077732) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 119309428007061) (lf 1335408) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015777091751) (lf 1008919572671742016) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762089264516544363790356) (lf 6272640659568023879692) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 138554908639444) (lf 9002803834970951778346) (lf 138554908639444) (lf 138554908639444))))) (node (node (node (node (lf 1138823) (lf 16980599027) (lf 7010564485504485965872) (lf 1138823)) (node (lf 12550627475) (lf 9663905808) (lf 12550627475) (lf 12550627475)) (node (lf 35737953558553) (lf 123158724870216) (lf 35737953558553) (lf 35737953558553)) (node (lf 974871) (lf 8781442889593360089100) (lf 974871) (lf 974871))) (node (node (lf 92918464454789) (lf 3358995) (lf 92918464454789) (lf 92918464454789)) (node (lf 1384489) (lf 116558433779736) (lf 1384489) (lf 1384489)) (node (lf 1441187619047669808) (lf 950367283447365652) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8389369885) (lf 8781397857995132813332) (lf 8389369885) (lf 8389369885))) (node (node (lf 113810124955783) (lf 3457359) (lf 113810124955783) (lf 113810124955783)) (node (lf 59926403964965) (lf 13825064988) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443753096) (lf 950360688390766642) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547845) (lf 936845490254381104) (lf 16443547845) (lf 16443547845))) (node (node (lf 5704458261) (lf 13087473688) (lf 5704458261) (lf 5704458261)) (node (lf 91882494649641645356941328) (lf 113261241024556) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 62127843434573) (lf 8560081958509419560968) (lf 62127843434573) (lf 62127843434573)) (node (lf 1135037413527748780) (lf 7674674287159932289060) (lf 1135037413527748780) (lf 1135037413527748780)))) (node (node (node (lf 4630618117) (lf 16980549869) (lf 8781587024572645507120) (lf 4630618117)) (node (lf 105014166282383) (lf 900799095143661584) (lf 105014166282383) (lf 105014166282383)) (node (lf 11585104751532957843482) (lf 138552290541646) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1777753) (lf 792721504877281294) (lf 1777753) (lf 1777753))) (node (node (lf 11476770955) (lf 3178789) (lf 11476770955) (lf 11476770955)) (node (lf 57727112224777) (lf 10603446300) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115943859833552900) (lf 116011631378500) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 12986944728738600517712) (lf 9002812830075578630164) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 44533509398541) (lf 3539291) (lf 44533509398541) (lf 44533509398541)) (node (lf 97318390243469) (lf 100066161770526) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551661581) (lf 936853181668393022) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129453998121) (lf 1098979474886524984) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2080563219) (lf 13087719478) (lf 2080563219) (lf 2080563219)) (node (lf 1089973376620322978) (lf 116560447045686) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 62127843385361) (lf 9003074032256896827400) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856913489) (lf 9002776811174164250662) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1006706695) (lf 17114718399) (lf 9002947954557074407474) (lf 1006706695)) (node (lf 303139) (lf 123154966773776) (lf 303139) (lf 303139)) (node (lf 16912957612) (lf 950357387037261832) (lf 16912957612) (lf 16912957612)) (node (lf 1007709) (lf 9002812826777043746830) (lf 1007709) (lf 1007709))) (node (node (lf 80999653353768227677749252) (lf 3326257) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318121808009) (lf 1135007169977434140) (lf 97318121808009) (lf 97318121808009)) (node (lf 6912860231) (lf 1062972118612672548) (lf 6912860231) (lf 6912860231)) (node (lf 1925349) (lf 828752502127525924) (lf 1925349) (lf 1925349))) (node (node (lf 88520417976457) (lf 3342697) (lf 88520417976457) (lf 88520417976457)) (node (lf 7449485351) (lf 116558836432926) (lf 7449485351) (lf 7449485351)) (node (lf 121509793800333) (lf 720657313366704136) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315742763) (lf 6272640672762163413028) (lf 7315742763) (lf 7315742763))) (node (node (lf 10330573028832560988168) (lf 13423370312) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1387172460663029780) (lf 918844280247222336) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1008921229322190992) (lf 828750301762093068) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9224480056519836713138) (lf 8560226090190170095654) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 8560226103384309628990) (lf 40133852274697)) (node (lf 8412490009117514285188) (lf 100065759117336) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228341791) (lf 950367282910494732) (lf 4228341791) (lf 4228341791)) (node (lf 1728715) (lf 828750302298963988) (lf 1728715) (lf 1728715))) (node (node (lf 918828891648401546) (lf 3522881) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3959791659) (lf 927851479636181020) (lf 3959791659) (lf 3959791659)) (node (lf 99135754527527676485877768) (lf 1044951123436044330) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852597349) (lf 1071947981517602854) (lf 7852597349) (lf 7852597349))) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (node (lf 3288702993) (lf 113260972589096) (lf 3288702993) (lf 3288702993)) (node (lf 131405666967755) (lf 6567779555349635563528) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129722466349) (lf 6789194542823244169252) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 6789122479188201341064) (lf 17046986878) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015642841239) (lf 116555749425216) (lf 105015642841239) (lf 105015642841239)) (node (lf 134704738771093) (lf 8707610877302113878028) (lf 134704738771093) (lf 134704738771093)) (node (lf 8523800679) (lf 9002812842170206535722) (lf 8523800679) (lf 8523800679))))) (node (node (node (node (lf 1335435) (lf 17114816747) (lf 7674674293757002055728) (lf 1335435)) (node (lf 10478164980977407000588) (lf 7379409277394614468624) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35737953443865) (lf 113263388508236) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777863) (lf 9002812825677532119052) (lf 1777863) (lf 1777863))) (node (node (lf 110511187435657) (lf 3375389) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727112241189) (lf 138548666662936) (lf 57727112241189) (lf 57727112241189)) (node (lf 1441187619047669808) (lf 1098994317488193556) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 14832804045) (lf 8707628896098669903892) (lf 14832804045) (lf 14832804045))) (node (node (lf 927828394321764490) (lf 3375445) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 59926672416781) (lf 14227767324) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893214411) (lf 1062965522482430002) (lf 13893214411) (lf 13893214411)) (node (lf 7449944167) (lf 1098975076840013872) (lf 7449944167) (lf 7449944167))) (node (node (lf 117108257235077) (lf 138546786885660) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879678096) (lf 11543642156) (lf 11879678096) (lf 11879678096)) (node (lf 44535523123217) (lf 8707664918298619166728) (lf 44535523123217) (lf 44535523123217)) (node (lf 8523751535) (lf 7674701308757696561188) (lf 8523751535) (lf 8523751535)))) (node (node (node (lf 9463472261) (lf 16980549869) (lf 8781713125362212110384) (lf 9463472261)) (node (lf 8191210140627843104918) (lf 79172353916944) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16845889723) (lf 1144030862041284692) (lf 16845889723) (lf 16845889723)) (node (lf 6510288969) (lf 1062937482520002574) (lf 6510288969) (lf 6510288969))) (node (node (lf 13624270987) (lf 3326245) (lf 13624270987) (lf 13624270987)) (node (lf 57728185999369) (lf 954855485616750620) (lf 57728185999369) (lf 57728185999369)) (node (lf 125908377215173) (lf 134154579869812) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457315920) (lf 8707691946493453205524) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 10035389090457605750792) (lf 3440993) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 130304007577741) (lf 954849988058808350) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947084) (lf 1062965523690389572) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282160193960348811304) (lf 1071961175657136190) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10268893319) (lf 12482797626) (lf 10268893319) (lf 10268893319)) (node (lf 3825623077) (lf 139650191573046) (lf 3825623077) (lf 3825623077)) (node (lf 114912858317001) (lf 6272559594774731063308) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129722695729) (lf 8560081975002093977638) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 10134560903) (lf 2081020) (lf 7674701319752812838968) (lf 10134560903)) (node (lf 1351843) (lf 756688302966538264) (lf 1351843) (lf 1351843)) (node (lf 35738356244535) (lf 1062965519663857672) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007691) (lf 8781532962685419290638) (lf 1007691) (lf 1007691))) (node (node (lf 81000834017453136196747268) (lf 3408183) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 128104447385737) (lf 102262098051100) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490512007) (lf 1004396186532397094) (lf 13490512007) (lf 13490512007)) (node (lf 1925351) (lf 1044925284241702948) (lf 1925351) (lf 1925351))) (node (node (lf 114909770817677) (lf 3309933) (lf 114909770817677) (lf 114909770817677)) (node (lf 4228210727) (lf 139648580960286) (lf 4228210727) (lf 4228210727)) (node (lf 8117504253868195217548) (lf 8707529810309797806088) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726059) (lf 8560036937906308562980) (lf 15906726059) (lf 15906726059))) (node (node (lf 101715094462613) (lf 14227767331) (lf 101715094462613) (lf 101715094462613)) (node (lf 93694038668630720082395158) (lf 109958679560256) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 942163) (lf 1098966279404814348) (lf 942163) (lf 942163)) (node (lf 8389566549) (lf 8781713119864653971494) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 79791760533807327459983364) (lf 3293449) (lf 9003074061943710777406) (lf 79791760533807327459983364)) (node (lf 3691323431) (lf 954846689523925016) (lf 3691323431) (lf 3691323431)) (node (lf 8523341879) (lf 1004396184921784334) (lf 8523341879) (lf 8523341879)) (node (lf 2056347) (lf 1062937482922655764) (lf 2056347) (lf 2056347))) (node (node (lf 2080514063) (lf 3227973) (lf 2080514063) (lf 2080514063)) (node (lf 90068884532266470469812234) (lf 13422362652) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128107132035271) (lf 1071979318270083114) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693637) (lf 828755800662409258) (lf 7315693637) (lf 7315693637))) (node (node (lf 10403094675) (lf 3506557) (lf 10403094675) (lf 10403094675)) (node (lf 4362477585) (lf 11275206696) (lf 4362477585) (lf 4362477585)) (node (lf 131405666967695) (lf 6494001586253917896712) (lf 131405666967695) (lf 131405666967695)) (node (lf 110016824881924623630434348) (lf 8707655926492527198244) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 7969822190145161576584) (lf 7822104113566684741648) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 135802505322663) (lf 123152819290176) (lf 135802505322663) (lf 135802505322663)) (node (lf 8117540287063797563540) (lf 6789167508031340363788) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114783975) (lf 8560118005998136262698) (lf 17114783975) (lf 17114783975)))))) (node (node (node (node (node (lf 90117) (lf 8523849851) (lf 8560226092389193351210) (lf 90117)) (node (lf 3959660571) (lf 756683904920027152) (lf 3959660571) (lf 3959660571)) (node (lf 9076653869361651826838) (lf 7822338331533634011208) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974937) (lf 9002776796880513089548) (lf 974937) (lf 974937))) (node (node (lf 84122371432583) (lf 3293453) (lf 8781713142954398154832) (lf 84122371432583)) (node (lf 127005875314855) (lf 7822320290746845429784) (lf 127005875314855) (lf 127005875314855)) (node (lf 140200551866527) (lf 122606285127700) (lf 140200551866527) (lf 140200551866527)) (node (lf 8389402717) (lf 6789140490831622602772) (lf 8389402717) (lf 8389402717))) (node (node (lf 5301854223) (lf 3424585) (lf 5301854223) (lf 5301854223)) (node (lf 8633913990596238000266) (lf 112157702848540) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595131529) (lf 950363986791481392) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906709733) (lf 1062942981286101034) (lf 15906709733) (lf 15906709733))) (node (node (lf 1220629) (lf 3441023) (lf 1220629) (lf 1220629)) (node (lf 62125695672361) (lf 11543248940) (lf 62125695672361) (lf 62125695672361)) (node (lf 8781650092566125297862) (lf 8707610875103090622472) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127590605) (lf 7674647265562168016932) (lf 139104127590605) (lf 139104127590605)))) (node (node (node (lf 1089541) (lf 1711436586065756268) (lf 8560145030894435418160) (lf 1089541)) (node (lf 1302559) (lf 756683909751963664) (lf 1302559) (lf 1302559)) (node (lf 12416516248) (lf 138552156323916) (lf 12416516248) (lf 12416516248)) (node (lf 1728663) (lf 9002839847275296391180) (lf 1728663) (lf 1728663))) (node (node (lf 7379454313395251101828) (lf 3522845) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57728185999399) (lf 86865713807388) (lf 57728185999399) (lf 57728185999399)) (node (lf 1630403) (lf 116009886548010) (lf 1630403) (lf 1630403)) (node (lf 1040479) (lf 7674638249566820237332) (lf 1040479) (lf 1040479))) (node (node (lf 26939175854093) (lf 3359063) (lf 26939175854093) (lf 26939175854093)) (node (lf 130304007577771) (lf 17046683676) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772246155) (lf 1044951124375568440) (lf 15772246155) (lf 15772246155)) (node (lf 15638257831) (lf 1062947379332612146) (lf 15638257831) (lf 15638257831))) (node (node (lf 116558232961156) (lf 10603749406) (lf 116558232961156) (lf 116558232961156)) (node (lf 3691405331) (lf 102266795671606) (lf 3691405331) (lf 3691405331)) (node (lf 62127843418185) (lf 9002839845076273135624) (lf 62127843418185) (lf 62127843418185)) (node (lf 139654017663206) (lf 9002947946860493013028) (lf 139654017663206) (lf 139654017663206)))) (node (node (node (lf 11074117765) (lf 14093884496544902398014) (lf 8707691962986127622194) (lf 11074117765)) (node (lf 123705863954585) (lf 900799097828081680) (lf 123705863954585) (lf 123705863954585)) (node (lf 16845856939) (lf 139653010145376) (lf 16845856939) (lf 16845856939)) (node (lf 14564368537) (lf 7674593210272011567118) (lf 14564368537) (lf 14564368537))) (node (node (lf 15944059559947) (lf 3326247) (lf 15944059559947) (lf 15944059559947)) (node (lf 101716705222823) (lf 11543085084) (lf 101716705222823) (lf 101716705222823)) (node (lf 8412670172896167502018) (lf 1004399484933111844) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101206689) (lf 8781587009179482718228) (lf 15101206689) (lf 15101206689))) (node (node (lf 114908697059469) (lf 3162467) (lf 114908697059469) (lf 114908697059469)) (node (lf 8707655931444491223180) (lf 900806794409476126) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082829) (lf 720652915320127496) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108541542568) (lf 1071971071261786192) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 12282224791) (lf 7516741696) (lf 12282224791) (lf 12282224791)) (node (lf 7852154901) (lf 112162668904506) (lf 7852154901) (lf 7852154901)) (node (lf 123709085573265) (lf 8707529812508821061644) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510795824) (lf 7010591501604692099110) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 13355835527) (lf 3187075) (lf 9002893914660080746552) (lf 13355835527)) (node (lf 3020234789) (lf 86871619387416) (lf 3020234789) (lf 3020234789)) (node (lf 35738356211743) (lf 950350790235832332) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810643) (lf 8781713106670514438158) (lf 1810643) (lf 1810643))) (node (node (lf 95117487743109) (lf 3506491) (lf 95117487743109) (lf 95117487743109)) (node (lf 6789194545579406164104) (lf 116553870213148) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1646665) (lf 950356289807319082) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 792724804620124198) (lf 1925315) (lf 1925315))) (node (node (lf 114910844690577) (lf 3482023) (lf 114910844690577) (lf 114910844690577)) (node (lf 7449436175) (lf 1008898681950699560) (lf 7449436175) (lf 7449436175)) (node (lf 1695823) (lf 792721504474628104) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 7010528450110397169700) (lf 15772246187) (lf 15772246187))) (node (node (lf 119307817394325) (lf 15033720928) (lf 119307817394325) (lf 119307817394325)) (node (lf 101717107957927) (lf 13690830912) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728659) (lf 7010501415318493364236) (lf 1728659) (lf 1728659)) (node (lf 138554908754132) (lf 7674638261661448142890) (lf 138554908754132) (lf 138554908754132))))) (node (node (node (node (lf 1204357) (lf 8255332411) (lf 8781713122063677227050) (lf 1204357)) (node (lf 10671579283) (lf 927820693310242832) (lf 10671579283) (lf 10671579283)) (node (lf 3825655849) (lf 954873079682203720) (lf 3825655849) (lf 3825655849)) (node (lf 778263) (lf 7231916387398939181068) (lf 778263) (lf 778263))) (node (node (lf 110511187370119) (lf 3457297) (lf 110511187370119) (lf 110511187370119)) (node (lf 1035920284480454790) (lf 918817894384107544) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 139650796044446) (lf 950352989795991572) (lf 139650796044446) (lf 139650796044446)) (node (lf 6241820701) (lf 6272640663966070390804) (lf 6241820701) (lf 6241820701))) (node (node (lf 113809185431687) (lf 3490125) (lf 113809185431687) (lf 113809185431687)) (node (lf 26941055131661) (lf 954876376337989660) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560226109437932765320) (lf 1062965522348212272) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443613413) (lf 828759099197292592) (lf 16443613413) (lf 16443613413))) (node (node (lf 15944596496389) (lf 10939924496) (lf 15944596496389) (lf 15944596496389)) (node (lf 35737416572945) (lf 112161729380396) (lf 35737416572945) (lf 35737416572945)) (node (lf 1712209) (lf 8707628889501600137224) (lf 1712209) (lf 1712209)) (node (lf 1135037413930598572) (lf 9002812838871671652388) (lf 1135037413930598572) (lf 1135037413930598572)))) (node (node (node (lf 4630585349) (lf 2072827) (lf 8707746005082144538672) (lf 4630585349)) (node (lf 10551960982613777367054) (lf 100065222246416) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11584834533905444192282) (lf 9371900865823608832078) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1630359) (lf 738678309348737038) (lf 1630359) (lf 1630359))) (node (node (lf 2885804043) (lf 3473695) (lf 2885804043) (lf 2885804043)) (node (lf 57727649128485) (lf 954849988058529820) (lf 57727649128485) (lf 57727649128485)) (node (lf 55530505183301) (lf 122607493185586) (lf 55530505183301) (lf 55530505183301)) (node (lf 2089183) (lf 7231925398996240449556) (lf 2089183) (lf 2089183))) (node (node (lf 44533509398543) (lf 3359067) (lf 44533509398543) (lf 44533509398543)) (node (lf 15906218155) (lf 94568603549726) (lf 15906218155) (lf 15906218155)) (node (lf 59928820162629) (lf 1071957873766588472) (lf 59928820162629) (lf 59928820162629)) (node (lf 15503777959) (lf 1044936279357980728) (lf 15503777959) (lf 15503777959))) (node (node (lf 2080579607) (lf 11544059948) (lf 2080579607) (lf 2080579607)) (node (lf 133603213631667) (lf 109963377180726) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843418129) (lf 8707800026287440527368) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856946281) (lf 6789167522324991524902) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 13221798021) (lf 17114816703) (lf 8560145031993947045938) (lf 13221798021)) (node (lf 123156108132504) (lf 113259361976336) (lf 123156108132504) (lf 123156108132504)) (node (lf 1523884) (lf 950340894362599432) (lf 1523884) (lf 1523884)) (node (lf 1008925627771322520) (lf 6789194530728616263694) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 42333143965709) (lf 3326251) (lf 42333143965709) (lf 42333143965709)) (node (lf 128105521160359) (lf 954863182198259740) (lf 128105521160359) (lf 128105521160359)) (node (lf 8412670172895966150788) (lf 1004403882979688484) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 876647) (lf 765702107344224292) (lf 876647) (lf 876647))) (node (node (lf 97317584773263) (lf 3211625) (lf 97317584773263) (lf 97317584773263)) (node (lf 7449485355) (lf 8265069173412979130398) (lf 7449485355) (lf 7449485355)) (node (lf 114912724033677) (lf 720654014831771656) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108407095464) (lf 1099005863165591656) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 10330428896601853558792) (lf 1597504) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 7852040213) (lf 12483166266) (lf 7852040213) (lf 7852040213)) (node (lf 123709085524113) (lf 765699906978791436) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443662515) (lf 9002839861568947552294) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1122313) (lf 3318163) (lf 8781713129760258621496) (lf 1122313)) (node (lf 125905692565637) (lf 94568200896536) (lf 125905692565637) (lf 125905692565637)) (node (lf 69823350956063) (lf 950360685840629772) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827019) (lf 765699907515662356) (lf 1827019) (lf 1827019))) (node (node (lf 774698310208405636) (lf 3440961) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8560118009301034123400) (lf 138546787123228) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729796874249) (lf 950363986388828202) (lf 57729796874249) (lf 57729796874249)) (node (lf 8929278100447367282850) (lf 882796797167697958) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7674638256168252850316) (lf 3187075) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 7449600015) (lf 109962437656616) (lf 7449600015) (lf 7449600015)) (node (lf 100949364644900102929465358) (lf 1062937482117349384) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722662989) (lf 8707628904894762926116) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 101715631349897) (lf 1597552) (lf 101715631349897) (lf 101715631349897)) (node (lf 101717107859607) (lf 113257214492736) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632852) (lf 6494001588452941152268) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 6789203553321033809962) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1204359) (lf 16980599019) (lf 8707664940288851722288) (lf 1204359)) (node (lf 12550627467) (lf 1134986279256293392) (lf 12550627467) (lf 12550627467)) (node (lf 4362543145) (lf 13422690376) (lf 4362543145) (lf 4362543145)) (node (lf 103367511432038938879508502) (lf 9002803818478277361676) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 110511187370117) (lf 3375385) (lf 110511187370117) (lf 110511187370117)) (node (lf 26940786663461) (lf 1008889886931681304) (lf 26940786663461) (lf 26940786663461)) (node (lf 1441187619047669808) (lf 950373880517230612) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101305045) (lf 6494019607249497178132) (lf 15101305045) (lf 15101305045))) (node (node (lf 711647915559436422) (lf 3490127) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 59926403964941) (lf 1135020364117164060) (lf 59926403964941) (lf 59926403964941)) (node (lf 1663051) (lf 1004403883919212594) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 1044931881311469616) (lf 16443547813) (lf 16443547813))) (node (node (lf 1946329093) (lf 92369915805724) (lf 1946329093) (lf 1946329093)) (node (lf 97318390276241) (lf 9371873825534146887724) (lf 97318390276241) (lf 97318390276241)) (node (lf 44535523155985) (lf 8707655911099364409352) (lf 44535523155985) (lf 44535523155985)) (node (lf 1957999) (lf 8560118002699601379364) (lf 1957999) (lf 1957999)))) (node (node (node (lf 2483200005) (lf 2072821) (lf 9002947953457562779696) (lf 2483200005)) (node (lf 105014032031895) (lf 918813493921579024) (lf 105014032031895) (lf 105014032031895)) (node (lf 12819325107) (lf 139651802185806) (lf 12819325107) (lf 12819325107)) (node (lf 6510288981) (lf 828750301896310798) (lf 6510288981) (lf 6510288981))) (node (node (lf 13624254603) (lf 3195173) (lf 13624254603) (lf 13624254603)) (node (lf 31339370061833) (lf 1134993975837704220) (lf 31339370061833) (lf 31339370061833)) (node (lf 117111747322053) (lf 129756533358700) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600517712) (lf 7010591491709087449108) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 44533509398537) (lf 3318163) (lf 44533509398537) (lf 44533509398537)) (node (lf 130304007577765) (lf 837756396404949022) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947140) (lf 936853182473699390) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282160193960349040680) (lf 936853186835775550) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 3691241495) (lf 102265520652346) (lf 3691241495) (lf 3691241495)) (node (lf 1089971177395601554) (lf 123157516910646) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62128917192721) (lf 720657313635139596) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856913457) (lf 6789194543922755797030) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 2617319431) (lf 140204578824383) (lf 9003056040948131495986) (lf 2617319431)) (node (lf 319523) (lf 9664593936) (lf 319523) (lf 319523)) (node (lf 16912957612) (lf 950360685572194312) (lf 16912957612) (lf 16912957612)) (node (lf 761883) (lf 7674674275065304383502) (lf 761883) (lf 761883))) (node (node (lf 81000833945388945089052676) (lf 3391797) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 128104984289445) (lf 1144014369366392860) (lf 128104984289445) (lf 128104984289445)) (node (lf 98531217785703672605851654) (lf 1098994318561935396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990885) (lf 855774099891798052) (lf 1990885) (lf 1990885))) (node (node (lf 97316510998665) (lf 3178861) (lf 97316510998665) (lf 97316510998665)) (node (lf 4228259855) (lf 123155906297886) (lf 4228259855) (lf 4228259855)) (node (lf 130305886822541) (lf 6272559592575707807752) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960235) (lf 6494001601647080685604) (lf 16040960235) (lf 16040960235))) (node (node (lf 10330573028832560971784) (lf 927853686511222860) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1499191) (lf 927851479636181056) (lf 1499191) (lf 1499191)) (node (lf 1008921229322158224) (lf 882793497290637324) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007157) (lf 8707800042780114944038) (lf 2007157) (lf 2007157)))) (node (node (node (lf 40134926016521) (lf 3178761) (lf 8781587032269226901566) (lf 40134926016521)) (node (lf 1026913085091496068) (lf 837753097870065688) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8523341883) (lf 1062965519932293132) (lf 8523341883) (lf 8523341883)) (node (lf 2056403) (lf 855771900063236116) (lf 2056403) (lf 2056403))) (node (node (lf 918828891447050372) (lf 3547567) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3020251147) (lf 954873077803057180) (lf 3020251147) (lf 3020251147)) (node (lf 114912455614661) (lf 1062965521945559082) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258181) (lf 1098969579281874982) (lf 7047258181) (lf 7047258181))) (node (node (lf 3422724115) (lf 3416479) (lf 3422724115) (lf 3422724115)) (node (lf 7583703085) (lf 116559507521576) (lf 7583703085) (lf 7583703085)) (node (lf 114912858300559) (lf 6789140484234552836104) (lf 114912858300559) (lf 114912858300559)) (node (lf 110016824881924623630630988) (lf 7231916400593078714404) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7969714099905612644488) (lf 17047249022) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 100617327796375) (lf 14227767360) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007206549) (lf 9002758782482003574796) (lf 134705007206549) (lf 134705007206549)) (node (lf 8523800631) (lf 7010591503803715354666) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 1597579) (lf 17114816699) (lf 8560118009296671146032) (lf 1597579)) (node (lf 1279072873654468628) (lf 711647913478176784) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 101717107875993) (lf 116561923440716) (lf 101717107875993) (lf 101717107875993)) (node (lf 2023641) (lf 7010591487311040937996) (lf 2023641) (lf 2023641))) (node (node (lf 110512261177481) (lf 3391773) (lf 110512261177481) (lf 110512261177481)) (node (lf 31339370061863) (lf 139648178307096) (lf 31339370061863) (lf 31339370061863)) (node (lf 175926222979120) (lf 90170691575844) (lf 175926222979120) (lf 175926222979120)) (node (lf 16980353237) (lf 9002776801278559600660) (lf 16980353237) (lf 16980353237))) (node (node (lf 927828394321764486) (lf 3391829) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 59926403915789) (lf 1144030862041055260) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 1098994319501459506) (lf 15772262603) (lf 15772262603)) (node (lf 7047274535) (lf 828760198708920370) (lf 7047274535) (lf 7047274535))) (node (node (lf 83572884127876) (lf 138546787147804) (lf 83572884127876) (lf 83572884127876)) (node (lf 11879645328) (lf 1144008871808729132) (lf 11879645328) (lf 11879645328)) (node (lf 62128917192783) (lf 9002812823478508863496) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211023) (lf 8707718976887310499876) (lf 7584211023) (lf 7584211023)))) (node (node (node (lf 10000343173) (lf 16980549853) (lf 9003074054247129382960) (lf 10000343173)) (node (lf 8191210140627843104910) (lf 9664200720) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12550824107) (lf 138552693194836) (lf 12550824107) (lf 12550824107)) (node (lf 6510288921) (lf 1071944681774759950) (lf 6510288921) (lf 6510288921))) (node (node (lf 11476885643) (lf 3162407) (lf 11476885643) (lf 11476885643)) (node (lf 97318121824421) (lf 1008898681950502940) (lf 97318121824421) (lf 97318121824421)) (node (lf 117111478853765) (lf 134155385176180) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101305041) (lf 9002839851673342902292) (lf 15101305041) (lf 15101305041))) (node (node (lf 10035389090457605734408) (lf 3473761) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11611185293) (lf 1008893184392560670) (lf 11611185293) (lf 11611185293)) (node (lf 100344827939107644646129676) (lf 1098994320709419076) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13282160193960214593576) (lf 1098982773421408318) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 12282175639) (lf 13087752250) (lf 12282175639) (lf 12282175639)) (node (lf 3825623061) (lf 1008908577555349562) (lf 3825623061) (lf 3825623061)) (node (lf 123709085573325) (lf 6493920523659648335884) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129722499121) (lf 8707655927592038826022) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 11208302727) (lf 17047716064) (lf 8560145035292481929272) (lf 11208302727)) (node (lf 1368227) (lf 83567178907672) (lf 1368227) (lf 1368227)) (node (lf 4362592315) (lf 950340894631034892) (lf 4362592315) (lf 4362592315)) (node (lf 614427) (lf 8560226076996030562318) (lf 614427) (lf 614427))) (node (node (lf 81000834017453136398098436) (lf 3424567) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 101716705222793) (lf 12482723868) (lf 101716705222793) (lf 101716705222793)) (node (lf 15503843527) (lf 1004399485067329574) (lf 15503843527) (lf 15503843527)) (node (lf 1990887) (lf 1062939682751217700) (lf 1990887) (lf 1990887))) (node (node (lf 114910844559501) (lf 3342701) (lf 114910844559501) (lf 114910844559501)) (node (lf 2886000655) (lf 94569274638376) (lf 2886000655) (lf 2886000655)) (node (lf 8707800064226900869260) (lf 9002677715489687502856) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846282987) (lf 9002758795676143108132) (lf 16846282987) (lf 16846282987))) (node (node (lf 88520954929289) (lf 14228414548) (lf 88520954929289) (lf 88520954929289)) (node (lf 93696104730989123407855654) (lf 13422362688) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 679955) (lf 6272631652368769122316) (lf 679955) (lf 679955)) (node (lf 7852564565) (lf 9003083055948826001446) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 79791760605864921497911300) (lf 3326217) (lf 8707908145663846449220) (lf 79791760605864921497911300)) (node (lf 3691307015) (lf 83570400428056) (lf 3691307015) (lf 3691307015)) (node (lf 69823216672799) (lf 1004399483456716814) (lf 69823216672799) (lf 69823216672799)) (node (lf 9224371956932425629850) (lf 1098966279941685268) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 43432789811215) (lf 3293509) (lf 43432789811215) (lf 43432789811215)) (node (lf 129204227498123) (lf 1135017065582231580) (lf 129204227498123) (lf 129204227498123)) (node (lf 128106595147913) (lf 1098994318964588586) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693605) (lf 855777398426681386) (lf 7315693605) (lf 7315693605))) (node (node (lf 12013707411) (lf 3539325) (lf 12013707411) (lf 12013707411)) (node (lf 7583834161) (lf 138549740404776) (lf 7583834161) (lf 7583834161)) (node (lf 131405532717255) (lf 6567788562548890320904) (lf 131405532717255) (lf 131405532717255)) (node (lf 110016824868412175078228012) (lf 9002803831672416895012) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7969822190145161560200) (lf 8264825971336519286800) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 7010591510958326464662) (lf 15033172032) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406036) (lf 7010528436916257636364) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783927) (lf 8707691958588081111082) (lf 17114783927) (lf 17114783927)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8389615723) (lf 8707800044979138199594) (lf 77978150488493595035746308)) (node (lf 2080595987) (lf 837748699420655632) (lf 2080595987) (lf 2080595987)) (node (lf 9076653868811560468630) (lf 8265060189303468556360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729111) (lf 6567833600744187363340) (lf 729111) (lf 729111))) (node (node (lf 92918464454791) (lf 3326221) (lf 9003074071839315427408) (lf 92918464454791)) (node (lf 127005875298439) (lf 109961363914776) (lf 127005875298439) (lf 127005875298439)) (node (lf 140200551833759) (lf 950349691261059092) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510321693) (lf 7674584206371291693076) (lf 6510321693) (lf 6510321693))) (node (node (lf 87420906365067) (lf 3375437) (lf 87420906365067) (lf 87420906365067)) (node (lf 1053944578863022218) (lf 13690830876) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128107668971721) (lf 1004407182319927344) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443580645) (lf 1071950180540858410) (lf 16443580645) (lf 16443580645))) (node (node (lf 46730922074131) (lf 3473791) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737416605713) (lf 7527172396562072010796) (lf 35737416605713) (lf 35737416605713)) (node (lf 8191291231262545068174) (lf 6494019600652427411464) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307497500845) (lf 8560090981101837107236) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 872488965) (lf 1711436586065756252) (lf 8707718983484380266544) (lf 872488965)) (node (lf 10551960965571011592206) (lf 774698308261478416) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1531963) (lf 139651667968076) (lf 1531963) (lf 1531963)) (node (lf 2023647) (lf 8707718963693170966540) (lf 2023647) (lf 2023647))) (node (node (lf 7379454317793297612932) (lf 3359007) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57727112241161) (lf 900806791724777500) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663171) (lf 122606956314666) (lf 1663171) (lf 1663171)) (node (lf 778271) (lf 8707655917696434176020) (lf 778271) (lf 778271))) (node (node (lf 44531361898509) (lf 3424599) (lf 44531361898509) (lf 44531361898509)) (node (lf 11611234469) (lf 1144052852273938460) (lf 11611234469) (lf 11611234469)) (node (lf 8634004080183119200394) (lf 1044957721445335096) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911047) (lf 1098976176351641650) (lf 16040911047) (lf 16040911047))) (node (node (lf 116558434312324) (lf 13087522846) (lf 116558434312324) (lf 116558434312324)) (node (lf 7717969971) (lf 1008906378532094006) (lf 7717969971) (lf 7717969971)) (node (lf 44535388905489) (lf 7674701293364533772296) (lf 44535388905489) (lf 44535388905489)) (node (lf 131407344877774) (lf 9003074047650059616292) (lf 131407344877774) (lf 131407344877774)))) (node (node (node (lf 13221601413) (lf 14093884496544365527102) (lf 8781478939281100046386) (lf 13221601413)) (node (lf 123705863954577) (lf 8265060158517142978576) (lf 123705863954577) (lf 123705863954577)) (node (lf 105015911276715) (lf 16912449648) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272265) (lf 8707610878401625505806) (lf 15101272265) (lf 15101272265))) (node (node (lf 42332338626571) (lf 3162411) (lf 42332338626571) (lf 42332338626571)) (node (lf 97318121824393) (lf 837769590141796380) (lf 97318121824393) (lf 97318121824393)) (node (lf 7822338331541218279556) (lf 950357388916310052) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8302034753247350751392) (lf 9002947938064399990804) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 88520417992841) (lf 3195235) (lf 88520417992841) (lf 88520417992841)) (node (lf 3288686631) (lf 109961766567966) (lf 3288686631) (lf 3288686631)) (node (lf 112713566560397) (lf 6789032397843495747592) (lf 112713566560397) (lf 112713566560397)) (node (lf 1049465172316979368) (lf 1098992669026058320) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12282159239) (lf 524323) (lf 12282159239) (lf 12282159239)) (node (lf 3825508373) (lf 113262180548666) (lf 3825508373) (lf 3825508373)) (node (lf 123709085556937) (lf 9002677717688710758412) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488242360368) (lf 8560118003799113007142) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 11208417415) (lf 3195139) (lf 8707800052675719594040) (lf 11208417415)) (node (lf 88255274378863047984037892) (lf 7527028270378879615000) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823350956087) (lf 950352989259120652) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810635) (lf 9003074035555431710734) (lf 1810635) (lf 1810635))) (node (node (lf 112709673787525) (lf 3350935) (lf 112709673787525) (lf 112709673787525)) (node (lf 8560118009301034123428) (lf 123151745286172) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729796874309) (lf 1004399485335765034) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925283) (lf 801732003874881574) (lf 1925283) (lf 1925283))) (node (node (lf 6493974569610265067656) (lf 3506545) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4228177935) (lf 92366493450280) (lf 4228177935) (lf 4228177935)) (node (lf 61028331806735) (lf 828750301493657608) (lf 61028331806735) (lf 61028331806735)) (node (lf 9224444023324234301610) (lf 7231889378995314442276) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 101715094446217) (lf 15033172035) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107957911) (lf 1135019264605519936) (lf 101717107957911) (lf 101717107957911)) (node (lf 1744981) (lf 8707601870102859120652) (lf 1744981) (lf 1744981)) (node (lf 134706416615636) (lf 8560081977201117233194) (lf 134706416615636) (lf 134706416615636))))) (node (node (node (node (lf 1335429) (lf 8255266875) (lf 9003074050948594499626) (lf 1335429)) (node (lf 10671579275) (lf 1008885487810871312) (lf 10671579275) (lf 10671579275)) (node (lf 3825655833) (lf 116561655005256) (lf 3825655833) (lf 3825655833)) (node (lf 974919) (lf 7674638245168773726220) (lf 974919) (lf 974919))) (node (node (lf 110512261111943) (lf 3490065) (lf 110512261111943) (lf 110512261111943)) (node (lf 8486322021408760414342) (lf 112160387203096) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1144019321196298398) (lf 950356288330924052) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 8389369933) (lf 6567788569145960087572) (lf 8389369933) (lf 8389369933))) (node (node (lf 113810124972175) (lf 3359055) (lf 113810124972175) (lf 113810124972175)) (node (lf 59926672416811) (lf 1008919572671741980) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262138234951729288) (lf 1071979318672736304) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676933) (lf 855780696961564720) (lf 15906676933) (lf 15906676933))) (node (node (lf 1946361877) (lf 9664225296) (lf 1946361877) (lf 1946361877)) (node (lf 62126769446953) (lf 9371864818334892130348) (lf 62126769446953) (lf 62126769446953)) (node (lf 44535523156041) (lf 6789194527430081380360) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135037413930401964) (lf 7010591500505180471332) (lf 1135037413930401964) (lf 1135037413930401964)))) (node (node (node (lf 1409392645) (lf 16980599029) (lf 8560226095687728234544) (lf 1409392645)) (node (lf 88521357615247) (lf 837748699823554576) (lf 88521357615247) (lf 88521357615247)) (node (lf 11585104751532957909034) (lf 123159127523406) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 2023575) (lf 747685508603494414) (lf 2023575) (lf 2023575))) (node (node (lf 9597722763) (lf 3490079) (lf 9597722763) (lf 9597722763)) (node (lf 31338833158153) (lf 1008893184392282140) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681079912863791333380) (lf 116010826072120) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826975) (lf 7674647256766074994708) (lf 1826975) (lf 1826975))) (node (node (lf 26939175837705) (lf 3391835) (lf 26939175837705) (lf 26939175837705)) (node (lf 130303739125901) (lf 6863008537417445982238) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388872717) (lf 1098994319904112696) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 1062950677867495480) (lf 1908841) (lf 1908841))) (node (node (lf 1677910023) (lf 13087637548) (lf 1677910023) (lf 1677910023)) (node (lf 133602945163411) (lf 112162400469046) (lf 133602945163411) (lf 133602945163411)) (node (lf 62128917192777) (lf 8781587002582412951560) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946257) (lf 8560054953404329705510) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 7231862348606289805445) (lf 17114783983) (lf 9002866889763781591090) (lf 7231862348606289805445)) (node (lf 123156108132496) (lf 116557896908816) (lf 123156108132496) (lf 123156108132496)) (node (lf 16912957612) (lf 122606285029384) (lf 16912957612) (lf 16912957612)) (node (lf 761939) (lf 8707655914397899292686) (lf 761939) (lf 761939))) (node (node (lf 42334217707533) (lf 3211569) (lf 42334217707533) (lf 42334217707533)) (node (lf 128104447402121) (lf 1008906378532012060) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630279) (lf 1044957720103157796) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 792723705108496420) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 114909770817679) (lf 3228009) (lf 114909770817679) (lf 114909770817679)) (node (lf 4228259879) (lf 927828392173748254) (lf 4228259879) (lf 4228259879)) (node (lf 121510062301325) (lf 7674485120582419595272) (lf 121510062301325) (lf 121510062301325)) (node (lf 1925227) (lf 1071986464424575084) (lf 1925227) (lf 1925227))) (node (node (lf 10330573011789929414664) (lf 918844288233209928) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1387139474911428628) (lf 138550948364346) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 1008921229322191048) (lf 792721504743063564) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577880243) (lf 8707718977986822127654) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13745036271623) (lf 3326211) (lf 9003074058645175894072) (lf 13745036271623)) (node (lf 774711505958748292) (lf 7379517368183718068248) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 4228341815) (lf 950363984375562252) (lf 4228341815) (lf 4228341815)) (node (lf 2056415) (lf 792721505279934484) (lf 2056415) (lf 2056415))) (node (node (lf 918813498284261508) (lf 3473729) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8560118009301034107016) (lf 139646432968732) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99135754527527676485877828) (lf 950367284923760682) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1876069) (lf 1044926383753330726) (lf 1876069) (lf 1876069))) (node (node (lf 7674638256168252850312) (lf 3219847) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1450033) (lf 7822338313941447966760) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929432590) (lf 1098966279136378888) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930637) (lf 9002776810074652622884) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 119307817394313) (lf 16913031292) (lf 119307817394313) (lf 119307817394313)) (node (lf 135802102669479) (lf 13825065024) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726246480931749908) (lf 6789149493632830849036) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523800691) (lf 8560090984400371990570) (lf 8523800691) (lf 8523800691))))) (node (node (node (node (lf 1597575) (lf 16980598971) (lf 9002812845468741419056) (lf 1597575)) (node (lf 837756402512576650) (lf 1143993478645252112) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362543129) (lf 138551887888456) (lf 4362543129) (lf 4362543129)) (node (lf 1777875) (lf 6789203536828359393292) (lf 1777875) (lf 1777875))) (node (node (lf 110512261111941) (lf 3408153) (lf 110512261111941) (lf 110512261111941)) (node (lf 31338833174565) (lf 123155503644696) (lf 31338833174565) (lf 31338833174565)) (node (lf 175926223028280) (lf 1044951121959649300) (lf 175926223028280) (lf 175926223028280)) (node (lf 15101305037) (lf 6567806583544469602324) (lf 15101305037) (lf 15101305037))) (node (node (lf 7600770206283894702214) (lf 3539279) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 26941055082509) (lf 1008922871206674460) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 950367285460631602) (lf 5302231115) (lf 5302231115)) (node (lf 15369543845) (lf 1062946279820984368) (lf 15369543845) (lf 15369543845))) (node (node (lf 5704491029) (lf 1335324) (lf 5704491029) (lf 5704491029)) (node (lf 97318323159184) (lf 116559775957036) (lf 97318323159184) (lf 97318323159184)) (node (lf 53331750412361) (lf 7674647250169005228040) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574827) (lf 8707691955289546227748) (lf 69826572574827) (lf 69826572574827)))) (node (node (node (lf 4630683653) (lf 2072813) (lf 8707908134668730171440) (lf 4630683653)) (node (lf 105014032031887) (lf 927820693310537744) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325099) (lf 123159530176596) (lf 12819325099) (lf 12819325099)) (node (lf 5973385289) (lf 882793497424855054) (lf 5973385289) (lf 5973385289))) (node (node (lf 10403045515) (lf 3227941) (lf 10403045515) (lf 10403045515)) (node (lf 57728186064937) (lf 1144001175226662940) (lf 57728186064937) (lf 57728186064937)) (node (lf 125907840344261) (lf 129757338665068) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457348696) (lf 7231952420594004721684) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 10035244958226898321416) (lf 3375457) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 11879686285) (lf 102265185058846) (lf 11879686285) (lf 11879686285)) (node (lf 100344237589254090412032012) (lf 1071979319612260414) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807456308923179341512744) (lf 1044939577892864062) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10268893331) (lf 12482723875) (lf 10268893331) (lf 10268893331)) (node (lf 1089973376418857106) (lf 12214730806) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 101553901350691461298487368) (lf 6051198665889813790732) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129856716849) (lf 7231916401692590342182) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 4764803079) (lf 9408965512754617893054) (lf 9003074055346641010738) (lf 4764803079)) (node (lf 352291) (lf 138548129792016) (lf 352291) (lf 352291)) (node (lf 2064556) (lf 950373879711924232) (lf 2064556) (lf 2064556)) (node (lf 778267) (lf 8781478919489890746382) (lf 778267) (lf 778267))) (node (node (lf 81000834017446539126980612) (lf 3424565) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716168319113) (lf 102258876825628) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893181639) (lf 1099000915631702052) (lf 13893181639) (lf 13893181639)) (node (lf 1876163) (lf 882795697656070180) (lf 1876163) (lf 1876163))) (node (node (lf 114908697043081) (lf 3195245) (lf 114908697043081) (lf 114908697043081)) (node (lf 7449600049) (lf 10604118046) (lf 7449600049) (lf 7449600049)) (node (lf 130306960629901) (lf 6789068426640514777096) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846266603) (lf 6567788577942053109796) (lf 16846266603) (lf 16846266603))) (node (node (lf 88520954929301) (lf 13691805772) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339772796967) (lf 954873077803057216) (lf 31339772796967) (lf 31339772796967)) (node (lf 1008921229187940496) (lf 1044923083876270092) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8389566579) (lf 8781587019075087368230) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 40134926082057) (lf 3211529) (lf 9002947961154144174142) (lf 40134926082057)) (node (lf 1026915284114751620) (lf 102264782405656) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 69823216705567) (lf 1098994316951322636) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728667) (lf 882793497827508244) (lf 1728667) (lf 1728667))) (node (node (lf 918828891648401540) (lf 3178821) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7181017131) (lf 1008916274136809500) (lf 7181017131) (lf 7181017131)) (node (lf 128106595147973) (lf 1062972119015325738) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258149) (lf 792727003643379754) (lf 7047258149) (lf 7047258149))) (node (node (lf 82814444134824463330082835) (lf 3441021) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362477609) (lf 1008898683024703528) (lf 4362477609) (lf 4362477609)) (node (lf 131405666967751) (lf 7674584199774221926408) (lf 131405666967751) (lf 131405666967751)) (node (lf 110016824881924623630630956) (lf 7674638258362913259556) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7969822190145161576596) (lf 684626312492679184) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 135801968418983) (lf 1135023662652096576) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470204565) (lf 6494019602851450667020) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783987) (lf 7231952432688632627242) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1335443) (lf 16846315707) (lf 8707691961886615994416) (lf 1335443)) (node (lf 1279072873654468620) (lf 86871082516496) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12416630952) (lf 1008918474234003532) (lf 12416630952) (lf 12416630952)) (node (lf 1777815) (lf 7231952416195958210572) (lf 1777815) (lf 1777815))) (node (node (lf 110512261243017) (lf 3440925) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786663433) (lf 756691601501437980) (lf 26940786663433) (lf 26940786663433)) (node (lf 565315) (lf 116009483894820) (lf 565315) (lf 565315)) (node (lf 16980353229) (lf 6567833605142233874452) (lf 16980353229) (lf 16980353229))) (node (node (lf 927828394254614662) (lf 3424597) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 97318390292645) (lf 15033171996) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980235) (lf 1099000916571226162) (lf 13758980235) (lf 13758980235)) (node (lf 16040927463) (lf 855781796473192498) (lf 16040927463) (lf 16040927463))) (node (node (lf 954846693886673028) (lf 89620801388574) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 97318323159184) (lf 138550008840236) (lf 97318323159184) (lf 97318323159184)) (node (lf 53331750412305) (lf 7674674271766769500168) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523735119) (lf 9002866882067200196644) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 11074084997) (lf 16980484317) (lf 7010591508201761865778) (lf 11074084997)) (node (lf 8191210140627843072142) (lf 7527172381168909221904) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12550824091) (lf 139652204838996) (lf 12550824091) (lf 12550824091)) (node (lf 5973286937) (lf 1098966279539032078) (lf 5973286937) (lf 5973286937))) (node (node (lf 13624500363) (lf 3211559) (lf 13624500363) (lf 13624500363)) (node (lf 101716168335525) (lf 92366493253660) (lf 101716168335525) (lf 101716168335525)) (node (lf 125908377247941) (lf 950352990869733412) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101304993) (lf 8560145015501272629268) (lf 15101304993) (lf 15101304993))) (node (node (lf 79724190736521) (lf 3490145) (lf 79724190736521) (lf 79724190736521)) (node (lf 15906218149) (lf 10603724830) (lf 15906218149) (lf 15906218149)) (node (lf 100344827939109294114897932) (lf 1062977069569114216) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108608430249) (lf 1062957274937262148) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10671546515) (lf 113260637044800) (lf 10671546515) (lf 10671546515)) (node (lf 7852204083) (lf 12482773050) (lf 7852204083) (lf 7852204083)) (node (lf 114912858316945) (lf 6567707499954620760076) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129454063665) (lf 6789203551122010554406) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 13355786375) (lf 2080992) (lf 8707718987882426777656) (lf 13355786375)) (node (lf 1400995) (lf 918817891967795224) (lf 1400995) (lf 1400995)) (node (lf 35738356244511) (lf 87970326142988) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007643) (lf 8781587005880947834894) (lf 1007643) (lf 1007643))) (node (node (lf 95117487743115) (lf 3522871) (lf 95117487743115) (lf 95117487743115)) (node (lf 128105521225897) (lf 1144016568389681180) (lf 128105521225897) (lf 128105521225897)) (node (lf 13893165191) (lf 1004407181648838694) (lf 13893165191) (lf 13893165191)) (node (lf 1892547) (lf 1071946882005975076) (lf 1892547) (lf 1892547))) (node (node (lf 97317584773257) (lf 3375473) (lf 97317584773257) (lf 97317584773257)) (node (lf 7449436199) (lf 100066832859176) (lf 7449436199) (lf 7449436199)) (node (lf 8707854109071898132620) (lf 738678308946083848) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943819) (lf 6494019616045590200356) (lf 16040943819) (lf 16040943819))) (node (node (lf 101715631349911) (lf 14227767363) (lf 101715631349911) (lf 101715631349911)) (node (lf 93696104730989123407855638) (lf 927853678659469376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1745107) (lf 6493992581253686394892) (lf 1745107) (lf 1745107)) (node (lf 139104664576213) (lf 6567833617236861780010) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 79791760605869319544422404) (lf 3178765) (lf 8707908152260916215888) (lf 79791760605869319544422404)) (node (lf 6912663591) (lf 10201071640) (lf 6912663591) (lf 6912663591)) (node (lf 8523341855) (lf 1004407180038225934) (lf 8523341855) (lf 8523341855)) (node (lf 1810525) (lf 6272631656766815633428) (lf 1810525) (lf 1810525))) (node (node (lf 5301739535) (lf 3342661) (lf 5301739535) (lf 5301739535)) (node (lf 837764100167843978) (lf 927853678659469340) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128107132035269) (lf 950357389721616432) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564549) (lf 882798996190953514) (lf 7852564549) (lf 7852564549))) (node (node (lf 12013723795) (lf 3359103) (lf 12013723795) (lf 12013723795)) (node (lf 7583703057) (lf 139649252048936) (lf 7583703057) (lf 7583703057)) (node (lf 113813078204559) (lf 6789149491433807593480) (lf 113813078204559) (lf 113813078204559)) (node (lf 110016824881924623227781164) (lf 6789203550022498926628) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1269787) (lf 684626315713904656) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 917568) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9002984002601856041108) (lf 7231889365801174908940) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781943) (lf 9002839863767970807850) (lf 16577781943) (lf 16577781943)))))) (node (node (node (node (node (lf 1106053) (lf 8389615675) (lf 9002947950159027896362) (lf 1106053)) (node (lf 2080595979) (lf 79169132396560) (lf 2080595979) (lf 2080595979)) (node (lf 1515577) (lf 918844282663174216) (lf 1515577) (lf 1515577)) (node (lf 680007) (lf 6789194529629104635916) (lf 680007) (lf 680007))) (node (node (lf 110510650499207) (lf 3375377) (lf 8781713156148537688168) (lf 110510650499207)) (node (lf 819747502366670982) (lf 7822338305145354944536) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 105015844192414) (lf 1004392886789505044) (lf 105015844192414) (lf 105015844192414)) (node (lf 6241820749) (lf 8707601874500905631764) (lf 6241820749) (lf 6241820749))) (node (node (lf 113809185431691) (lf 3391821) (lf 113809185431691) (lf 113809185431691)) (node (lf 1417261) (lf 1135019264605519900) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 950367285326413872) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241477) (lf 1098971778305130538) (lf 15638241477) (lf 15638241477))) (node (node (lf 1946329107) (lf 3506559) (lf 1946329107) (lf 1946329107)) (node (lf 62126769446957) (lf 7822320301741961707564) (lf 62126769446957) (lf 62126769446957)) (node (lf 8781650092566125297806) (lf 6789167505832317108232) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127393965) (lf 8707664933691781955620) (lf 139104127393965) (lf 139104127393965)))) (node (node (node (lf 1409359877) (lf 1711436586065690716) (lf 8781505959779352690736) (lf 1409359877)) (node (lf 10551960982613777399830) (lf 94567664025616) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 34638576115755) (lf 954876378217087054) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826967) (lf 8781713105571002810380) (lf 1826967) (lf 1826967))) (node (node (lf 1006739467) (lf 3408159) (lf 1006739467) (lf 1006739467)) (node (lf 31339370061861) (lf 918821190502694940) (lf 31339370061861) (lf 31339370061861)) (node (lf 1613893) (lf 122607358967856) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 9002803822876323872788) (lf 1843423) (lf 1843423))) (node (node (lf 26939175854089) (lf 3473751) (lf 26939175854089) (lf 26939175854089)) (node (lf 95119232770189) (lf 756691603112132638) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 1062965522885083192) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 855785095008075832) (lf 16040911015) (lf 16040911015))) (node (node (lf 1237015) (lf 92369916002344) (lf 1237015) (lf 1237015)) (node (lf 63225610002451) (lf 12214337590) (lf 63225610002451) (lf 63225610002451)) (node (lf 62128917192781) (lf 7674728314962298044424) (lf 62128917192781) (lf 62128917192781)) (node (lf 139654017663182) (lf 9003083054849314373668) (lf 139654017663182) (lf 139654017663182)))) (node (node (node (lf 11074183301) (lf 14093884494345342271550) (lf 9002839868166017318962) (lf 11074183301)) (node (lf 123705863905425) (lf 918813496337596432) (lf 123705863905425) (lf 123705863905425)) (node (lf 9224227823600260169882) (lf 17046683760) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272217) (lf 6789167509130851991566) (lf 15101272217) (lf 15101272217))) (node (node (lf 15944059559941) (lf 3244331) (lf 15944059559941) (lf 15944059559941)) (node (lf 128104984289447) (lf 100059853537308) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412634141899923931268) (lf 1004400584444756004) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843877) (lf 9003074038853966594068) (lf 843877) (lf 843877))) (node (node (lf 97316511015049) (lf 3309923) (lf 97316511015049) (lf 97316511015049)) (node (lf 4228259883) (lf 8265060166213724373022) (lf 4228259883) (lf 4228259883)) (node (lf 130305886871693) (lf 7010393326728413020168) (lf 130305886871693) (lf 130305886871693)) (node (lf 1049465172316979368) (lf 1062977066146562152) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1253401) (lf 1335360) (lf 1253401) (lf 1253401)) (node (lf 7852204069) (lf 116560715481146) (lf 7852204069) (lf 7852204069)) (node (lf 114912724066449) (lf 738678309214519308) (lf 114912724066449) (lf 114912724066449)) (node (lf 13577312604388730732592) (lf 8707691956389057855526) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 9002947957855609290808) (lf 13356032135)) (node (lf 95119098552453) (lf 7822176175558769311768) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592287) (lf 950356287794053132) (lf 4362592287) (lf 4362592287)) (node (lf 2056413) (lf 738678309751390228) (lf 2056413) (lf 2056413))) (node (node (lf 112711552868493) (lf 3375425) (lf 112711552868493) (lf 112711552868493)) (node (lf 8560081976655523119240) (lf 7516717084) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535120437257) (lf 950357389318963242) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990851) (lf 828753601639153702) (lf 1990851) (lf 1990851))) (node (node (lf 7674566190327676371080) (lf 3252619) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7449600039) (lf 11274813480) (lf 7449600039) (lf 7449600039)) (node (lf 100949364644900102929465414) (lf 936836692550746120) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941613) (lf 7674611236765148987428) (lf 1941613) (lf 1941613))) (node (node (lf 119307280490633) (lf 15033983072) (lf 119307280490633) (lf 119307280490633)) (node (lf 135802102669491) (lf 954876376337989696) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135043605) (lf 9002749775282748817420) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513980628) (lf 8707655929791062081578) (lf 1135041812513980628) (lf 1135041812513980628))))) (node (node (node (node (lf 1597573) (lf 17114833147) (lf 6789203556619568693296) (lf 1597573)) (node (lf 12550660251) (lf 79172353622032) (lf 12550660251) (lf 12550660251)) (node (lf 35737953558569) (lf 1008916275210747976) (lf 35737953558569) (lf 35737953558569)) (node (lf 581655) (lf 8707655913298387664908) (lf 581655) (lf 581655))) (node (node (lf 84122371432581) (lf 3522833) (lf 84122371432581) (lf 84122371432581)) (node (lf 1035927981061849222) (lf 113259898847256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 35738356228145) (lf 950360686377500692) (lf 35738356228145) (lf 35738356228145)) (node (lf 6241755165) (lf 6789149498030877360148) (lf 6241755165) (lf 6241755165))) (node (node (lf 113810124955787) (lf 3408207) (lf 113810124955787) (lf 113810124955787)) (node (lf 24741897609229) (lf 113257214492700) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443769480) (lf 1098994319367241776) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676901) (lf 882802294725836848) (lf 15906676901) (lf 15906676901))) (node (node (lf 46731190542357) (lf 13087408144) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446929) (lf 927836088755142700) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750412365) (lf 7674638242969750470664) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298226494919463764140) (lf 7231952429390097743908) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 2483134469) (lf 16980599021) (lf 8707800048277673082928) (lf 2483134469)) (node (lf 105014166282395) (lf 102264245534736) (lf 105014166282395) (lf 105014166282395)) (node (lf 11585104751532957909018) (lf 13825343566) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9076798002143725928598) (lf 765699907113009166) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 10403029131) (lf 3522847) (lf 10403029131) (lf 10403029131)) (node (lf 57728185999397) (lf 86868935032860) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681115941660810297348) (lf 122607895838776) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843297) (lf 8707664924895688933396) (lf 1843297) (lf 1843297))) (node (node (lf 44531361882121) (lf 3490139) (lf 44531361882121) (lf 44531361882121)) (node (lf 11879686309) (lf 819741997895434270) (lf 11879686309) (lf 11879686309)) (node (lf 59928820162573) (lf 1099000916973879352) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129454227529) (lf 1071957877122252856) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3691192343) (lf 12215148598) (lf 3691192343) (lf 3691192343)) (node (lf 837769598262853778) (lf 113261912113206) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53331750363153) (lf 9002947931467330224136) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856946225) (lf 8707628905994274553894) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 1105927) (lf 17114783935) (lf 9002893911361545863218) (lf 1105927)) (node (lf 123156108083344) (lf 1008885488885170192) (lf 123156108083344) (lf 123156108083344)) (node (lf 2064570) (lf 950352988990685192) (lf 2064570) (lf 2064570)) (node (lf 761931) (lf 6789203537927871021070) (lf 761931) (lf 761931))) (node (node (lf 42334217805837) (lf 3244337) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716705222821) (lf 12214255644) (lf 101716705222821) (lf 101716705222821)) (node (lf 5302198343) (lf 1062965521542905892) (lf 5302198343) (lf 5302198343)) (node (lf 1892581) (lf 801730904363253796) (lf 1892581) (lf 1892581))) (node (node (lf 114910844559503) (lf 3309929) (lf 114910844559503) (lf 114910844559503)) (node (lf 3288653839) (lf 113260301500446) (lf 3288653839) (lf 3288653839)) (node (lf 130306155323533) (lf 8781289765007005958152) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976939) (lf 1099008062188847212) (lf 7449976939) (lf 7449976939))) (node (node (lf 10330573028832560988180) (lf 927851487487967304) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1387172460663029796) (lf 139650460008506) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 941365585509941392) (lf 801728703997820940) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16846315699) (lf 8707745999584586399782) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 22541666230281) (lf 3350935) (lf 9003083065844430651448) (lf 22541666230281)) (node (lf 1026915284316102818) (lf 7527091320773662916632) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 69823216705591) (lf 1004407179904008204) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826971) (lf 801728704534691860) (lf 1826971) (lf 1826971))) (node (node (lf 7527046280383705464964) (lf 3506497) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1400875) (lf 918844280247222300) (lf 1400875) (lf 1400875)) (node (lf 99135164195684672269221896) (lf 950373881993625642) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315726437) (lf 1062940782262845478) (lf 7315726437) (lf 7315726437))) (node (node (lf 7674638256168252833928) (lf 3375485) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4362477613) (lf 112161460944936) (lf 4362477613) (lf 4362477613)) (node (lf 100949364644899552838074382) (lf 6272631650169745866760) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727060930605) (lf 6567833613938326896676) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 119309428072601) (lf 17046683683) (lf 119309428072601) (lf 119309428072601)) (node (lf 105015642841255) (lf 1008922871206674496) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311307415701) (lf 7010510422517748121612) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986896951) (lf 8707664936990316838954) (lf 7986896951) (lf 7986896951))))) (node (node (node (node (lf 1204363) (lf 17114816755) (lf 7010591507102250238000) (lf 1204363)) (node (lf 1279038238836817932) (lf 711647910256951312) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 3825541145) (lf 139651399532616) (lf 3825541145) (lf 3825541145)) (node (lf 1827033) (lf 8707664920497642422284) (lf 1827033) (lf 1827033))) (node (node (lf 92919001391241) (lf 3424537) (lf 92919001391241) (lf 92919001391241)) (node (lf 22542605918217) (lf 10201464856) (lf 22542605918217) (lf 22542605918217)) (node (lf 175926223028272) (lf 1062965520469164052) (lf 175926223028272) (lf 175926223028272)) (node (lf 16980386013) (lf 6789167512429386874900) (lf 16980386013) (lf 16980386013))) (node (node (lf 927820697673220230) (lf 3244369) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 59926672416805) (lf 116555749425180) (lf 59926672416805) (lf 59926672416805)) (node (lf 7181295691) (lf 1044951123972915250) (lf 7181295691) (lf 7181295691)) (node (lf 1892455) (lf 1071953479075741744) (lf 1892455) (lf 1892455))) (node (node (lf 117108257235091) (lf 1597468) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879678120) (lf 123156845821996) (lf 11879678120) (lf 11879678120)) (node (lf 62127843434569) (lf 8560090965708674318344) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574799) (lf 9002839860469435924516) (lf 69826572574799) (lf 69826572574799)))) (node (node (node (lf 4630814725) (lf 2072797) (lf 8781695110963702595632) (lf 4630814725)) (node (lf 8191075032088930599054) (lf 1008885487811166224) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325083) (lf 14227996756) (lf 12819325083) (lf 12819325083)) (node (lf 5973385241) (lf 936836692953399310) (lf 5973385241) (lf 5973385241))) (node (node (lf 11476787339) (lf 3309861) (lf 11476787339) (lf 11476787339)) (node (lf 57727649128457) (lf 92363272028188) (lf 57727649128457) (lf 57727649128457)) (node (lf 112713432342661) (lf 130856044986478) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457348688) (lf 7674674278363839266836) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 10035389090457605750796) (lf 3408225) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 15906250925) (lf 900806791725056030) (lf 15906250925) (lf 15906250925)) (node (lf 100344827885064449117683724) (lf 1099000917376532542) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13282128667113555558440) (lf 1062953976402378814) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10671562903) (lf 12483584058) (lf 10671562903) (lf 10671562903)) (node (lf 8929061901273685835922) (lf 138550679928886) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 101553901283135817486237712) (lf 6124985642184786214924) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129722695761) (lf 7674638259462424887334) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 9597689991) (lf 17114833121) (lf 9003083062545895768114) (lf 9597689991)) (node (lf 417827) (lf 139647641436176) (lf 417827) (lf 417827)) (node (lf 1564735) (lf 1004417075240370184) (lf 1564735) (lf 1564735)) (node (lf 679963) (lf 9002839848374808018958) (lf 679963) (lf 679963))) (node (node (lf 81000834017453136398098442) (lf 3359031) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 128105521160357) (lf 1008908577555300380) (lf 128105521160357) (lf 128105521160357)) (node (lf 15503794375) (lf 950352991003951142) (lf 15503794375) (lf 15503794375)) (node (lf 1876131) (lf 936838893184614436) (lf 1876131) (lf 1876131))) (node (node (lf 97317584773261) (lf 3244397) (lf 97317584773261) (lf 97317584773261)) (node (lf 7449485327) (lf 138549069316126) (lf 7449485327) (lf 7449485327)) (node (lf 8707854109071898132676) (lf 7674512142180183867400) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726091) (lf 6789149506826970382372) (lf 15906726091) (lf 15906726091))) (node (node (lf 84122774184073) (lf 13826023502) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638307680295) (lf 1008916274136809536) (lf 34638307680295) (lf 34638307680295)) (node (lf 696403) (lf 1062937482385784844) (lf 696403) (lf 696403)) (node (lf 7852679253) (lf 8707908129171172032550) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 79790579942186610048679940) (lf 3227913) (lf 9003056047545201262654) (lf 79790579942186610048679940)) (node (lf 1368103) (lf 918817891968090136) (lf 1368103) (lf 1368103)) (node (lf 4228309023) (lf 950352989393338382) (lf 4228309023) (lf 4228309023)) (node (lf 1663131) (lf 1044923084413141012) (lf 1663131) (lf 1663131))) (node (node (lf 1171471) (lf 3195205) (lf 1171471) (lf 1171471)) (node (lf 3959775243) (lf 109958679560220) (lf 3959775243) (lf 3959775243)) (node (lf 110514274869385) (lf 1071972721200316458) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852630117) (lf 801734202898137130) (lf 7852630117) (lf 7852630117))) (node (node (lf 10134659219) (lf 3473789) (lf 10134659219) (lf 10134659219)) (node (lf 7583703081) (lf 123156577386536) (lf 7583703081) (lf 7583703081)) (node (lf 114912858267791) (lf 6272640657369000624136) (lf 114912858267791) (lf 114912858267791)) (node (lf 110016382146554406048989228) (lf 8560081973902582349860) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7969822186296669536392) (lf 7526956208386795044880) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015642742935) (lf 1144030862041055296) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406084) (lf 6567806579146423091212) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880247) (lf 7674674290458467172394) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1597587) (lf 16846250171) (lf 9002839867066505691184) (lf 1597587)) (node (lf 10478164980977407000588) (lf 756683906530738192) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12416630936) (lf 123158993305676) (lf 12416630936) (lf 12416630936)) (node (lf 1728711) (lf 8560117989505461846028) (lf 1728711) (lf 1728711))) (node (node (lf 6198790635083801870468) (lf 3473693) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128487) (lf 819741997224149020) (lf 57727649128487) (lf 57727649128487)) (node (lf 581699) (lf 122606553661476) (lf 581699) (lf 581699)) (node (lf 794719) (lf 6789194534027151147028) (lf 794719) (lf 794719))) (node (node (lf 1187857) (lf 3473749) (lf 1187857) (lf 1187857)) (node (lf 11879686315) (lf 917532) (lf 11879686315) (lf 11879686315)) (node (lf 15772278987) (lf 950363987328352312) (lf 15772278987) (lf 15772278987)) (node (lf 16577798375) (lf 936846589766008882) (lf 16577798375) (lf 16577798375))) (node (node (lf 116558434312338) (lf 10603487262) (lf 116558434312338) (lf 116558434312338)) (node (lf 1466419) (lf 139649520484396) (lf 1466419) (lf 1466419)) (node (lf 62127843434513) (lf 8560117987306438590472) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203773485263) (lf 8707745998485074772004) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 13221568645) (lf 2089087) (lf 7231952437086679138354) (lf 13221568645)) (node (lf 8191210140077751713934) (lf 7822320286348798918672) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16845856947) (lf 15033303136) (lf 16845856947) (lf 16845856947)) (node (lf 15101272277) (lf 6567779558648170446862) (lf 15101272277) (lf 15101272277))) (node (node (lf 7453250302387237781643) (lf 3227943) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92919941079177) (lf 11274616860) (lf 92919941079177) (lf 92919941079177)) (node (lf 117111747289221) (lf 1004396186398179364) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101272273) (lf 9002866873271107174420) (lf 15101272273) (lf 15101272273))) (node (node (lf 88520417992845) (lf 3514795) (lf 88520417992845) (lf 88520417992845)) (node (lf 130303739076749) (lf 7600959365160463040542) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082885) (lf 1071984268823871592) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108474212521) (lf 1044949473497514064) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12282159251) (lf 123156241842240) (lf 12282159251) (lf 12282159251)) (node (lf 3422855189) (lf 1144016568389730362) (lf 3422855189) (lf 3422855189)) (node (lf 123709085573321) (lf 6789068428839538032652) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488510992464) (lf 8560090982201348735014) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 10134610055) (lf 2064608) (lf 9002866893062316474424) (lf 10134610055)) (node (lf 1466531) (lf 10200776728) (lf 1466531) (lf 1466531)) (node (lf 69823350956091) (lf 116009215295500) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584825608356753915930) (lf 9002947934765865107470) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 112709673787531) (lf 3359035) (lf 112709673787531) (lf 112709673787531)) (node (lf 128104984289417) (lf 109955995140124) (lf 128104984289417) (lf 128104984289417)) (node (lf 15503777927) (lf 1044951123167608870) (lf 15503777927) (lf 15503777927)) (node (lf 1892515) (lf 1098968479770247204) (lf 1892515) (lf 1892515))) (node (node (lf 114909770817673) (lf 3408241) (lf 114909770817673) (lf 114909770817673)) (node (lf 4228210703) (lf 900812289283194920) (lf 4228210703) (lf 4228210703)) (node (lf 8707854107422429315212) (lf 747685508200841224) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 6567806592340562624548) (lf 16040943787) (lf 16040943787))) (node (node (lf 88520954912905) (lf 14228676692) (lf 88520954912905) (lf 88520954912905)) (node (lf 93696104730989123407757334) (lf 1008918473160097856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728707) (lf 6567779557548658819084) (lf 1728707) (lf 1728707)) (node (lf 139104664461525) (lf 6789194546121779052586) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 79791760605869320014209030) (lf 3195149) (lf 8781695128555888640080) (lf 79791760605869320014209030)) (node (lf 88859811120682653817520134) (lf 1143997876692058136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 105015911309471) (lf 1071979316391034894) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321749) (lf 6493992585651732906004) (lf 6510321749) (lf 6510321749))) (node (node (lf 2080497675) (lf 3293511) (lf 2080497675) (lf 2080497675)) (node (lf 1053944578930204834) (lf 954875276826345500) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912455598217) (lf 950360688256548912) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564517) (lf 936842191719497770) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013756563) (lf 3383707) (lf 12013756563) (lf 12013756563)) (node (lf 35737416605737) (lf 100067101294636) (lf 35737416605737) (lf 35737416605737)) (node (lf 131405532717199) (lf 7674593206973476683784) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127639757) (lf 7010564478907416199204) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 2080612379) (lf 83572547584016) (lf 2080612379) (lf 2080612379)) (node (lf 9076653869361651925142) (lf 16912449600) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002017000365523092) (lf 8707628891700623392780) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144050111280365750) (lf 8707718980185845383210) (lf 1144050111280365750) (lf 1144050111280365750)))))))
set_option maxRecDepth 524288 in
private def p32695 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c3c0218dab06323522882c86304b24414387833d04dd441643190db1b4e127412c8dab10d636bc37b909513520c946c4910504e6008c02180471a92355c05485312206448417c510590c621ac6d789a9064a362484a8dab0dee436c6d390fd1b1e1c246d487b921f243fe19d8d48a1f302a429890f905f1436e12c804b0e2a09ca858c6f7093a00c429884b10fb21dea4d4c86b1b5e36ac87e8d8f04b24434137826d1b4e1b3c0038043008e35242ad8d570a620f0c1e489a91b2a36741f1828ea12b36ac12c874d0ea2362419290b104d921ae6d590fd04b21c4c13782730046010c02580471a92369c6ab909510d61d4486d50959b56363c3dc90951b52220e38e874290d736ac37c8531093a1ddc4ab895910ce21ac47c88830962065406c80a921b70c946c448bf90ce22fa431d0db1b2a43f46c7825910c60c1c8828d9d057a43fc6bf510584b20eec1de8d57229236ba431d0db1b2a43f46c78259220a362487182bd058236746d483bb077a355c6d780470e2609d419d833d1a9236ac05486ef0f721d4417c88c510c6254c3bb85270a6243546d35105a1fa363c12c91051b4a452c6ce82bd1afe0d441a78dad1a9a1d7c05b84350609452e12c83bb077a355c6d783252293011c3898274a28f15fc33d45f18be217d4317850b2223128c03185810e4a1382882d0fd1b1e09641aa83531b5a35343af80b7064a0c0286dd0fd1b1e09648888d57008e05ec882909104ea1b4c84691410602436c05b8da506a635328a2c43b1b11450e42887a2a20b450c1928d8921fa1d5e8828d8e8eab1d543ab867aa28336248a08d8ea2870c946c491111aae05ec87e8d8f04b20ebc8a0d0e3068e0fbc6d2513f838a100a888d1111b1244f6192913b84b244ec36886d308760ed400b8302a277096413a8009001610ec1da86e1060544e612c87130f9609d400583b2a2230bbc87e91112272444e8898d9ca27309a41e48daf0f9644de41987e0a22344dc6ce83c9222236ba89bc2ef226b43f4889c2bd21c5444687e8d8f04b21c4c13a800b222a441621983471b4943f612c832f222236748828d5707760f248898d951b5e0aec3898d7f04ea002c88a843321f9448e15d8259226a09c436786d1224544d6003800905161b641805113865e44346d3825904de444c1365133865e44c612c871304dd43f66d283591b120d9c1b290fca25f36941ac8d7ea1ef096487b512d8942012c38a84c6a257214442e51298942012c38a84c8a24f11143d4512584b21c24137512192d62312882c32f04b2011c8828dab0e1e09d2882d1051a92011c197825904da0aec6bf91211b12449407581571acd44960569100a2430cbc12c9091220a35240588300a20b0cbc12c9121220a3622891c28b00220c02890c31301821d9c023832f04b209d438a8da70a62156c5c545618c3a100a2adc5610cca156a88fc231049144764ac911b9266220a88cc881222f259c47c51158f960ed2888c2cf04b244346d3911104de444e0238d57008635240118009093a096436886ed0e1e1c4c6d58daf0a62179c25888f511f2218c43388c512ae0c046c482550ea202a418982f90ef610944108452a2230b3c887c25904d9443612c804b0e2a09c2885c9572213259c45a51078ec602f41815105a20a355c8838d9d059e09bc13686d10e2600246d78303078610ec6ca510787760f246ca8daf08761c4c3e583b5001609d2882c04704da09d416786d30e2636746d783bd1b2a10ec0bd83b4a20721f447a80d9032a12c2880c35b1a9926a66bf89a906da43fe871834f06a243f66a68dad016e43ee3af8300a1f31ddc462896b12a543de21983af0762002c36982748f231a4c31f86c48f1b1e343688790a1eb221c879c97f1149046e38e874082330464008811aa1e31f2c3f250ef949a1f6452a50ed96b61cc45c450eb97b6105454250e985d60b8c3848740a1cf02f433d50e5817219ea3a5c74b1689438e6bf8d8f068a3622870c6a70c8a172c362474b96521cc45aa47498e961b3c3a450df8d4e177431f862ea1bb1a9c2dd85190b09430635490c08a033de42958f7489eb140427a862e98df1d7c3d24c6d98da31bc31750db84be11141da86e105fd1d863b08300a1b3207c40e86eaa1af42bc11f8511841a0082285c5110c32142a86ac4a10bea1c4426550d3909e21723adc75d0eb619ea868c64903ed433e32481f8a19b24dc39dc97312351ce639d86c70e71432e48e89691139432644d90c792e624da489c5150a6921c643889128c1718443058842a18b1aa426a85190b721612861c6a70b7e430626a85889af335e46c682a31b211ea63af83048f4f1ea436c87a6a17f22944bf8892a17b1a941048809045242ee42190b9915a24fc4c350b7840610ba0fdc7630cf507c60fd861d03e142d622080bb060542ce3a88774a163002418050af837a082c11f50ad8e0a1d023c1c77f0f061baa855c38f0b56032c09b50a58d4a07fc85250a9841e08e2853c40908b20e841ee43d187420f42852c4632131428e0f981f5012e1072850c69f0c6619fc35a509f8472082c0cd509ba136427620a840d174d426e53e840914e142660d98226a12f1a7c3508c2ca12b36b46d587af1b1d424e34f85b30c761ae2059c0af016619ea848c6e50da2423e0238274a11b05ec1d9508b84a20992844c04101d9) (ReplayFast.packedGroup 6 0x201c412519b881a0f728a0c6a3228146664bf8934a32f070c11c51418d6a24d44bf88a512fa45028cac20d020a08da8a7c6370bae453a46ec8f311b9464e8509191892a463e49e918d927e23ba8c5c935231325fc4be51878d461fcc2328842a30b24d4850518388fe070c85451818c761ad28bfc84322fb25f44bf88e7092945ee3cc8844a2eb0dec24b516f89aa143a8b5c97312e125d6352845d0412089a48dc975123a17aa480c91b12e6240248ec969123943362eb86330bd643348504d898d46200c6c4884312e2458e4b98980a29f17ac0e79145923625cc44a5141844e1844421512f8bd624744b4889d0435431e8638970a23f1f4c4125101927e22b2871d0c9043542564b9889a9b5b118c8528dab892a36a64528da792fe239a6c7c1bb0ff60ffa6c4c803104935fe0ff90a51aaf086c6a6c8a518af25fc44c4c55836e42a23c8c6a70f212316106823884cb00dc13248bb8d3212cc2fc472b917625ac43947298e561ca431748b38ebe1e8a1f6c25b083a0fb4317872b22d50ed637086e502fe0ed23a3c04101e511163818742884f1c1c27a8746876f0504075426b8682425207ac0f521c609ac07a844504be095c2138da507de0edc8a788b3060a35346c483631b5a1c9c144913505d922ce03083f505da0a1a3abc75901620cb4181442781ea363c21383471b1117c62f888b2884f09ac07a8d8f04be0d541a9842684d709ac8a243f58e464502135c75701eb09ac21983f481e303c400480f484d723146c48da504d6359c1af8d4d02960e62462c43b07e922d639182c70e850fd62228d9d04ae0fd46ba426b888a367412b8d7504a20c1c18f8337066a36246d58d490df61d4401780a904d636a41578265116225ac46282f9084a0fd61e283c71aae447c6d7426b87ea0c7c6c483351a92095c6ba802f066e36ac3a886fb04d60c1c2228d9d04a2315462b9101086644bc6bf829504ca22d44b3835d12ae36b438e916f22c6369c298877b22d3208422751638e0e45a2897c25f07de1c8c1638288a2030c7c6c4825f1b4a458c6bf835f22010fd618f8d8904d6111412f861b0c5a1f340fb817b076a423421983f5225d45be0db83f1090d447e12f9174a203450c6a6474d8e221f82135d1011afe1d34030826b223d450e39182c710c509ae2228d9d04be095c6ba8291055e09ac145511f863e362419a8d490152095c6ba802f066e36ac3a886fb060e11146ce825f04a20994458896b118a0be4212916f222a0f1c6d7474da20235fc3a6831f1b1235341af83631b4a36b43939142a2030c7c6c491632202447c6b35179817215f4089917780be18ba8bac17b22291d363a683351a911d363a683371b551d3618f8d890152095c6ba802f0e9a1b64183825f04a21bec8ba842508660be46d288c712ce22d4132835f06b20a446a688631afd45d68b791738dc245c612f83b4a23f052c88f516f84ae35d42228d9d02f60f146ab516d8d2617ea8b5c067051545a627a8740a2cb02dc180516386b236928acc2dd0735111622283e31afe0f846d291630876456284ac04101e6425422a4445a2c6111412f843b086645928b3c67b0166151407951659b1236941af835922ca35340308d7e91f724cc47d4555a20a22c22a3c5470aaa19ea8b2c3591afe0b0c143516384be095c6ba916307620ebc3e5817b1b5e0f2c6ab5163888a0f841f18da51afe112c18f9158a2c30784211515f82f64576020819aa2b7151433d515986b236228abc7510ef5454e3d59152a2ab13640105127893a179c25744459b1e438c89383e304be455414787271b5a0d2c6c4844506aa36928aac0611a9a0d246c4844506a63692893d0e307c6449c6c743b784be1b64370828f00260eda8a7c25f229d449e12f9127229f004400b828f0db60eda893c25f224e0a3c0098061076e35343708349229d449e36c8727060a36b41a58d88a1c7363c12f8d7f069e438c1a8834d1a9a36b46d280b7224d454e3a78774a2a3029c09180d0a29f0c146c4514d8c8218ba8a5c0490bea068a86ac04921a925364b3894ca293084c1088020a2830184147487f92da21fa430c861000944d638e914290cb219400251138f661cca87fc96712ad43f6021827584b209d284ac83d105e02ca847c49d0dfa179c25849a984b2423a4adc7230e85132e25084ca90d7019c31748678e3a1d12136c25900860cec136486380c20a2a2f8c96d1199109e6d68d4d016e1ea2135c7231b51095e21385f1060e095c6d7833d10d5095e213825904d609cc0238d57001617c412b8863084a43f41e18d95075e0c948a0426b8be243fc2f88307084e1c3c4d490fd1b1e1c246d48dab0f721c4c6d7909504d61bb436790db1b4e127412c80310a621ddc4ab886711f212c487185e50bce0a2c6ab80130345109e21385f184ae218c212844a884f43f41929113084e3654192825710c6109487e82590be236bc1e48d5702f645041d745f1864a109c6ca825710c6109487e82590f9645041d84427864a44d46ce83bd1b5e0eec6ab8257064a218c6c484271b4a09a487e8d8f04b2315462b90e305820d241a58d4d1b5a0184393828f07ee0fe42f8895aa27720cc3f3495b90661fa2437c86f12b544164b588ba84af09546c4832504ae365412a913b1b1126a619289a890c743f46c7825910c64414183826f04da)) (q (ReplayFast.packedGroup 6 0x468c8f141d390262e0c0e9861b0c62191c3248b97101e1aac5ad869f0d0a2e641c686b5127a24fc4778965092e115c42a8b8921da1e4c2d687c483a72e0c0e98813113625f642b8b9691372d6c209889a914b116c24b489b8d0a1a7c5c08375173247dc24d8a2711ce23a4477897f12e624fc452889b127a46cc35886b503062e24302924b12ea2caa409cb8303a62d6c4098b8112fa2e7a8eec183239125f691f880908be2e64535838d22fe18443019244902747744098647172d204e5c18b5b08262e0c409820323ba2d6c91c8b9f0d46202422f8b9717321a9c34b838d093645fc473861112fe36ac4be8b2b108a090c3cb86c50b7e2e4291ccb97173e1d24404845f22fe18446d58b2b048648e2409c1d31701204640988110dd5493e2de8556a3bb2e0c35781d323ba2d6a481c9691205225e44b896911d61252926d23d092123ce4a091b3114723cc451524b836e090404c81f2a3bb2e5c5c08b9f1012117c8ee8603082645fa8eec2030d0a1a7c40491dd0d6949264bf897d08e72024239521592fe25f4239c47322f71a8c8bd516390121a8c23787f3108523863f99243242a458c47051418d0a202410184752282491e30290bb8c0642ea921c80908de47ba8e6c6ad09aa17048e6521590121a8c90a523b81ca00822f4c5d70bd148be065821c83a748ec0e98b83245e07fc5ad885724862e7a922c18d2446126a921d23f08d62e641c69209035629aa91fc41914d548ee917885724762e7a904c6a5241148f684a88e8a47748bc0e98b830d2e48ec1ce8b5b144a11ac0ff86a5144e48f4920897f114a48fc11485bf01f62e42920c8e7092d48fe35288a512fa08a411380f701f618445c888470f26430291ecb990e922e2487685b11e261b0c816523b848e48d43a4923996b62e641c690ed072e3c4a91bc90d110d483e347920ea46b091c87052339062156a897c195225d48c60ca821aa45f2e5c0e98b8316b648bc5cc4869800a24cc434522f871a1a140ff86a50826126c23391e0a3bf1a140ff86a523bd48b62098494a1f7097487d522b8356073a2fdc5dd0d3617ea914c18304354266352847b213147d60f881f3037610728dec6a523e9392e324809902de05b405680f3008a0104284862b03e509e684a888883a709e40e98b2a924324fc490488f91e6223a5c6c063022d24364bf890c83a72e0c5ad841303a6083c725881517062d6c8de824508461a5c3538375072a289c67f90170cf61b0c42b901908d22e6c2cf85ab172614645c651bda30610848de4a25871a0e2c5124e4b96b62e0c0e98697102a11fc21091bd048a08c41ba83951c960dd467f86a70d86406451381250252381c6c680b3244f00e407551bd96b60dd48de41d397062d6c1219183072e0dd420e8f0a8397074c30281ca84f309e459552258cba194410d5223839e46068ea88ea84f309e45c18b5b23022e5a8e3c5dd238d487e0658593026d22ee2ee88baa303104c8c1869f0d0a47dc513824114d6487c8c045f7928247f424d427997062d6c13c8b9708261a7c5bf85f714d509e65c18b5b08262e5c3568b5b0d3e1a1413c8c55048247dc513521f927a24fc477921e84f31a145ad8457090609e45cf5221896a156a4b0c96312c117de0c681af23b112e625c85f6a3ef0e2c24d88ef127e24f435b85b317314696473849891af18dc8fb42798d462dfc3f9837504f2126447388ef12fe24fc46b893d234a0f7a6bccfb9057235e290fc375093536ae3528daaa43b12546d48974a3831a941bc80f92382125a90dd16b11d14866348818d23ce46bc0e750bb8d4642ea8bfc6a322fd485e35681c3041e08fa90ac4731085484e10191e6a42318ac31483fea41f032c10c518b8a3219ea1fec69f0d06200c8c543fb87f618b41fe520d914224fc4bc50bba176089a905c1bb0c8607d28c1c6ad2305482611391979b5212626d3cda7092d19863348661232d481e04c90cea40b023c041802091b32364901c97311c148064bf88d6924725fc4918612a3ff1fd43fc86ea8bf7190c2fd51fd91e623c28fdc9851223258c48851f980e207428fbc18f039d47d623b9098a3e7032c6eb518b9086462c35a51f188b212528f7c3a1216d42a63568483215147b6351847d22f51ac631c85ad0d6147ae2f0867aa3d302cc01051e7831a086a8f2c0710399315e62b897ca3c71a148c051e191ce23bc4bf893f114a24f48d28226a2db17748b651dd88be1a8c8ee51dfa30206ac4a08227115f23cc45751dd926a24f44bf893f11be25f44778431108a0d2c24b51db8d2a172436248db92d2236a8ecc6850c7646040e791d7927247564b488969b5736ac113497192e625c441351d391ce23bc4bf893f114a24f411386530d6945f6232917d230d369e6d3897ca333466445251d18af21e928c6c0410336005c07948178bc2205c3e848ad915a463424b51cf8d56206c2418854a39b04342c251cb8bba1a642fd51c98bba17ea8e3c4b30bed47162de85190ab1470e78b8ef506ba3b8a8e0c8ef220208a28dfc7030f1546f61cb8f0aa3770dec24d51b98bba17da8dbc93f127946d60bd83aea367080c10d51b1843646be84a8894a35b07fc0d58d57044d42fe85f81cea35706ac4ba51a986f2125a8d3c6a501f208aa8d2c6050d69468e4798940a3430dec24c519f831e44be2eb912ea33b) (ReplayFast.packedGroup 6 0x241429c486d90da260a974d2e904494c9605980eaa647487c3d78538a64303e411450ad8e0a42b498fc6db0fc14c7698390c90d694c6e8db86b4a63301440025317815a03aa98ac81b10a94c4e0dd81f8a6231704987c4d50b054c368ca8972a61702240dc81f2a51342548b59288a613196429c530783fe086a982d1b70d6d4c0e28a8924a603186c31681f2a5ff011426252fd8e22132297dc4cf23b14be633f86330b4212a49485297a52e17aa97bc4c90e1a157297ac09703e14bce1d587d0a5e31c5426552ef8c5a07e2976c91112754bae0db81f8a5d3183c2b452e78f2e15b42b5860f25cb196c11252e3a3ae474a970c48504714b7e4888985108d4b7602284c6a5b702b4077526d832249b496cc68903221f642f552d783861fec24283fea5ab129c0c185f8a5a7183c0e852d18ff6121442a52cf8a724b36484889ea597015c05052c981424b1e009819aa58b24444554811902219ea961c57910a94b0601f80390ab54afe32d8534a57b01040755145a28a072a95dc51b0dd54ae63c1851b0aad4ade32c8840a56b197442152b3816603ba958c20f047d4abe00b819aa55b02dc87d51dd8fa64772955c75b0afe1492954c5310f854a9e28e8558a54b133c2b449298e6624a44a552a3a1ae0282950c37d02714a7e28d867aa53b02b4079509f838a427a919d1c7096648ca94dc1ab03fe0892417c82f0cf54a6649a90f304494a5e39d89370d69247e25485e90a66242448f529581ee15aa949c56d23f62112948c5e90e7624dc35949018d0e12a448085e8a51f159c3df887190e22592946c1bd00414a2e11b820f09114a269128824a50f1db43e152858e22131a941c5190b054a06267856c8fd31e6c2b647e38fd21b4c3f145f1a11617c41c8527f8eb61e92434c869125549f63cc8846a4f71c1c263527983fa19ea93bc7ab0acd49d632091c8a4e71a448ce526da28a073292dc1450122251a89fc281227d491605880f2a3cf012c8f0c71504e9476628a8566a3a71a1493651ad8cb2209a8cfd1b922a70124263512f8a32161223cc79908f2211a881c7970acd43e64328874a1af00ec01f85f8a19b071402e862ea17b060c2fe509f837e0082512c5330ace2416486890492ff127488149738c86496a4b6c415248925ae37c90f892d31a2c897469f8d3e47624b3c69f23a5258e35291ac92ab1a2c8cf49518d3e47824a3c6ad21ad2516356909e928719fc866493f8d22479a1e8c40907a124ce23a90bc92630dfc51242658e020992497c6ef22a508a635282288d731a7c35c42f984aa0be2256c49d095912be24e84ae8963127425845698d4215a22f5c5d70bd517b62eb85ec8d6f1a7c35b48438d46210a112c6a5044908ae352822a908b1a8c42248418d462102424c6a3109115be350856e8adb1a842b645678d42159a2b5c6a10ad5249e49f8926911b24fc44648a1927e228243bc96710ed24a64b6892890cb25b443248f792da23da496c96d12a924264b189089117258c445486d92d221b246ac96911a923fe4b988fe920f25cc48348d392e6234a492c97f124905d64bf817491bf25fc46f48e591ca254247ec8e511f9134e49984d290f324cc43c46cd92d61b32430c96b10c11b364a186cc9257251c3664929928a1b3232fc9310cbd249e497865e924b24ac32f48ff925a197a309c9270c252246494861290db249430944d391fe134a0bac89102e900164368004a4e31c6c13fc25304fd1ac634f86b0a26f1c1489b526f8366089e3528226a4db18ec359c69f0d65471e3208699238d49ae0db8238908f1a8c42344b98d3612e28edc6a723b5492e324924a918b1ab446251b584be46d262ac6ad18a9423e01a908e87eb096c1fa516584ba4592431c25b10c543c638990f0a22b097c88a50b58e4e31ba3b0c25d0ec11ea612e87a884e7096413944c38942130a264c4a109911f462f087d09aeb097485a41818bc60602137c25904dd09c612c8270851b096c146428f84b60a3a17ec25d05f91b1635386c48517096c145428984b60a22143c25b050d17fe2ee85fe8bf317742fc45fd8bba17f2292c4a50a49131625084c4898f128426345858d521612270c4a309c10c1612e830485ff097417f430384ba0c0a180c25d0601161e35485868b071aa42c145898d52162242ac6ab10a9095e12b8d749b2b03d46ca43b384be0eca1d7c25f075d0ec612f83b0a11b097c846423d8d5a08f211bc6ad046d08e6356823884771ab411d50ff8c8a43fa90bc47f242d205e3fa88168eaf09743ab514384b6450a883c25d220d448e18e9122a15f1ab48575269836a07ca11fc6ad047d499e83685e720c1135e26b862ea4cb14642ae5263a32a0082930c4850cc1497e36d8742897317743ef84b8a4bb1aa426a862ea4b707d40fc8197240946563569194a4b311fc0e183fea4af144c060855ca4ab179c687491b8fb2246a87fc6a70d2a171436248f9a1fe23e2929c691236548e63ec9238a4a325e4485c93f1215246e2eb8691104a065448d4901920213b28f1c69f23c548fe0828109004148e6348912ea3ef06dc85446b58d3e1ad28dec1ff2379468e8d881caa1db090c0fa497d8d2a16ec2ab493d8486460a409c6a7048631520e9c81303a625f2478c6a50356089a44dc68b031e46ca0e9c1d317062d6c5cc923f0d3e0e3424d8a6b11e2))) (q (q (ReplayFast.packedGroup 6 0xf047334107820e14842c24901899e1a3c31e84a9031e17a44808919121a247a4aac5ab250d10b634985f8885710b432e842a905318dc4aa482390461944414436b86d63394686836318f550d63cb8beca6631c8c15d8709266109c617e82ff001209c2a19c05b013d09c63688270a86302c417e542f8e12010c138542d8bee4282653cc9f196a0c5c653542b82960462a14c72307d20a22a13c709284d21fe43f80d4a84f0b6401e8270a83b0b34a0e5425812e092aa11c87900ed508603d8879116d2e162988b84a83f1c8c146541d8e46016c1464cd98f3a1e64587436b86d6336269ac72305153416091839098ff014403d4c7d8242014403b436798fe31f41aa836698fb31f46824c7f98fe34d41a98d0ca83718e45ea4cdd8d4e1ab41264c7d86ae0d4463e8d0119b95066162805b282f1c9c14553878d561ab42454cf980a609fa66dc6ab0d4e217266cccf9069231fa63cc7b30e321cd21b5c6a90d5a0d2c1a8835719b231e403080ad02390d9e1b38cdb1a020dac63d47818f021baa9a3c0b70f51446635b86b90c9e18042b44d258c664d1a684c72710c5340635486ad016e018408e4ccd999a349468082ab199533366668d09055e330a666c2a7056a33321edc195270d0f661ed861107b1034e01884ad2232034aa0ac0292115442e37d86cb22161dda9d1c7190dea4e8c36551d18ea61c9c8e846cb805e422a363c6c70d961ddaa09c07b282323f443d43dd881a0f72a07c647048e476aa06c79d1089502e3cd859b0ad550263e583b2a80305f41f883b280b301640eb940090231a74408540782f202d401054058c721ae2a01c06127914666300860f0d6646641134987930a261c48891b70ace180435952df8f2e440c3f992de811f190c047819903e53d3634291910d693d267a68f170f723d22971c9b11322277c4ea89eb132e4b8c4f34fbf92c224ea6cbc69b0d3a132a6bdcd9705620a646bd4d979f7e0a5c6cb5401807602929ffcecf1dca0a6479052e38b4e06bc97153fd83be027a9fdc88f12814fe6065813aa7ef010c88753f581922872747c3c31d1d4fce7b68fa5061a3dea9f8cde71f4a0c647bd53ef862239e29a8d35124254fb656d83a1159d4fae168910ea7d32f241d08bb2a7cf4f9c9f48311061e385a9f4cf870626377a9f3cfef1ebe0c6c6fb4eb19d624f9c80983091f0d4f9e18683111edd411e00b81a29d633fbc7ee83171ebd3aa605993ad01d53a067548eb11f160f247404eb1878e0f147584ea9a08e3aa41e58f7ca7cb4f946ef83091c094f96187830b1edd4f8e6fb8fdd062a3d7a545c70f04dd088602081a2842f085c329822093ef27dc2d485b3151527de4fe85a713ed4f8628382e10a114f7e2b5864f0d654f7634086b2a7b71a042d386b2a7b304440878020a7af1f4c8e353d5929e1cd29e9c0470bfd4f46023804b0bf14f3e36e86e30f494f3636b800d0dd2066c3f091c8a7971b443d253c9851e1fe43938854a78f19642b353c5930a244488153c38c7e1a4c9de87cb211a4efa9e0c70b0fc14d0e8dc934323914efe3f087110bf14ef68e491b902f64d0e024819aa13311ec9a19098a7771ca414753b9a15e4edc11f89470cee13742c253b78c5607042c293b58a4200829d9c5890b0e18ac33b823e9177190445d53b1869e3bc29d7c6d90e814eb602080450bf148fe9cd923f0a234e6c11e823b038214429d5c091010a00829bac04326e94ea60568116a5c74b8c46b53a78c761ad29d2c6d307614e8e39a93a191ca22e29a2c20f047549be9a2926ea73f13740858584a73b1b843f243fd8fe60ff29cdc20b037a08e29ccc5b3163d4d6e3ec8942a52f19fc94b532fa65e12b2063c0c726b54e5e39a807b272b21e44a75393841619ea9c8c5790ba14e3e0d7869ea71b163c946c5150ad5453e0c8914e91bb06bc46e527783824a32881c5a30a2a133c881491f8b46145493b891ea7171f645db50bf831e18dc0ff90be98571e6c61548f183fe23c29c4c76d100e209a9c3c7d91d7d249e4938978a29f1a248a750bf836642fc9375385a21222029c1c04727031c4c13a537f835642fc478537d8ca21ad2282c1b3035e298a27cc50509f218ba9bdc7210e3e18ba9bcc67f0bd54dde548863b18694dd6387833f04e9123635686ab0919073e0d781cea6e712a42f4524380120c0246ec1ab1661236646e898887bb06bc1d0846f0fe6490c46c83dca6e316cc35b536f88c606cc9b6c96709294dae04e841b0376433a9b4c18d0d3d4d3e0c6934e834b475446b419f834a002c0cf5367831e1a7a9b2c723051d4d8e4bc88a1127d4d8631a891ea6bf45ac412535d831a103434f52159012485444c535b8196030c256800591fa00129acc04301d54d5e2bc85d2a6ab200c48d5353831e1a2c0ff90e3a1c6478a9a8d0c923c54d3e20681cea69b02c4180534b894a19ea9a4c1030449469e23e91a6a68f19fc3595345a33242829a1d0b9108d4d061be80f902714cfe3ec919ca67b1d8c05e8300812b08242388228811b023404a8020a6771cf439f86eaa6731d4c375492b925623ec25644b58e7e12d42835337a23212b2972c0fb25ca15aa99ac0fb04494cce104847111e14cc6138800705154cbe47e88b8a65b1e843cf86eaa6571c342635329841a043c11b509983fe4262993c1ff044d260e270862e920b) (ReplayFast.packedGroup 6 0x42d422355358e1a1c2c8dc551982065462a99c915115e0892906d20d104d44be357885e981716f48974c09981216b42ca8c269813302c2cd8c08aa631d646ba552f8ece50bc18983191fbd54b625f8558aa57144c2ae552980ae0082a93c497247a087297bd2f70ab1549604b839303f20bb417181b926c94bfe2a592fea413118c0d99208aa4717243c855218d1e033c10e50f5a1ea08a28efc46723bd547e25e85fea8f714642de855c95732c5c1c68ab8a8f347f424b4931926251eca3c8a22aa3b0e1424b551b907e2162a8cc79b29fd545e064821ca8df0e3c07d946eaa2b0e1c24d551380c2044a026c4bb21ae4eb49e8804ca6130dec456c8ad044d4bee3b68691019616ac10e889f114624244bd93088b1b163497d52cd88ce040c1bd94548a6b4b3429a55118966142aa87c53f0cf55436073816eaa1725448ba5509871e03eca2a55078b761b12a82c5cb0f21540e8a4867aaa0312f4a2654ff8f8a21c42b654fd85ba1d22a7dc46706f64822a4fc5c9293d53e63298daa8e9b17e43a691c8a32f06cc8cb54f788ce125aa7ac467045114ce34688270cb214caa79c7ff293a1e92a78c8a3122953be0ff91c0a9db07fc2338226a9d70e3424d52cf81964b3c91754e98a563d1226cc1b909b1135e3fe84d6a9cf1fec2409314a9cb1c3426154e38376106c0fb54e18376027420d90d0a9bf106c97a54dd8a3e47faa6dc7630a4953661c7849a9227164c489453ba99614eaa6bc6cf0f4945b631f916c8b7f191426a85bf0a1145562519154a9ab060c216547d8e5a01aca3e54d385ba108aa68c8eb0931533e2d580cd0ee214e287ad0f5026d53362e1939ea997129c3e9944ca993170c3c854c782520892a62c7030e812dd61ba837b16e9530e24a8dab11d219744b854c18fbe47228cbc379232d4c7e2c881032901476628a890d124a181e30391d88fff1b3c98f46e78dba1b9c3ff946aa97f1b5436e8740a97b4dec3a043f585c60fd417654bb8dae1b7c3a154b98376100a4fcc40307f61fdc8b8407394ce01cc4fc52f180964bc2a5bc6d10db21d0aa5ac04704e552ce3b887c6a963011ca4a54af815a044aa56c17b22e10a1e143828900ca1ca2a55c63f22da4a1421654a98ee20e240668e0ea29b02f418244d989b2453229ec08505020b8a29bc5370c9e14f2a53c61b0c3a100293dc4fd24f552962b9867aa9471c3c13954a18c3618741ff549f8b861492a4ec6d10dc21f829e0c6e106091e263c493c0a937015c04f54999e5a39e40e48d6aa92f0fec20181bf22e1185e30b867a8f131b4c3708788930f14542c7879d130e211a9eec58f27b952563878274a9271c4c13953d58d5213548a6449f893e4f52863d0c7233952463f18eba8ac3186c2b0548f8b1e2faa083c4d5020d4e76368939c94871684521548d85e210c28ebd1d7274d522e32e8228a913435c0f9548786f6116c3cd84930f8a258447654858412470290dc4932436208aa41c79b290221c43e154818f364a32a3fd21b092d51f632285bf22dd465e07c8467232e08aaa3dc931070a2d6a962d2c50ad1406680c8f0aa8f30e341c38b5aa8ef0e1424d547588d636ac32e917ea6134c244135471a8e23cb2984c651261151ce3b68822a0331b0c80c54718d864192a37c45d28a925964858964a8db0c0c3688274a8d7128c2ef862ea8d31dc43e154678d021ac2934c6ab0bba1a6c40780b2a0ef03740718020a097190c0cb92689d7b412c75e83c320ed519616b84fd0099518e30a862303e54fce9f99463062e0c248065463a0760c447f454619c26179c6dd4fe19fc20c6418590009fc340ac1898fe0a8bf06d40c0545d837201a2a2dc25f04b610023b5c4d900d1020628785090e0e132a03fc64903e607d404e841c800301fc00080808957168c3b584ab0a6551663cb884723f64a32a2bc1bb012e106c0fc54438372022c0f953fd8ff61fd41d953eb8c8a16fc36253c78f2e16443e153898b861b1430c861d0b0a19dc11b53738d0e4dca885c31b2215453e3ec914ea69f1a349c4522f8d1e48ba936c63724d94c1e0d7934ea383119c8e045db80764ff223cc7f308f1134e342930682eb176c0ba449f893e134a98ec803230d111638e8444a5c300f49f552d983864b82132c63725b1094612882648f9f1f3437086db0f4a1f3c42a52918c6619fc948442d8c7e10b225cc6410971480e3cb93c7108944060ca931c91c710bc471920322022604a215455915a08a29dac5890b0e13749da514d8bba4532955c595099e159a304c609124913de33d80b92555017602e84f709c1289628a8a24923748e432e891aa8a7083c35688150d3a19eaa28c20f046d4a8603892a0a89f09040db81f9232a481298ec67f0c664c724bec4a1094a25f2a26c63f0d2646e2a25c4a1094a1a542e48556a893128425186dd0daa19142e585070a12026c3a154478b8e50daa22c4a10dce1b5432187e1237141fe0eb862ea0fb41f481687af20fd3a267408ebb07723a22a21c209288311d4a1fc843287b1844113543ba8723fec18b8fdea8730c24188901c9aff18d44b449d38d56177c25189cf8ff635fa4e6c9cd0b1e16844e749cd93a616544e654378942128c04c86490a1150be7038e21061a37e2943c2d3285d35fe0dd862e9a1b474c864921299cb070c2014c7b832a1a2c6bf491f9cde)) (q (ReplayFast.packedGroup 6 0x58364c4960ba3fa53aab04c06705155766aec8238a9d70dec45252b5882653aa4b3c8e712ce25448c486032569581e3cc937ca2fb10448be492b9256510449a560590a2340ab01c46b26fa4902541d0d7250928fe95b87fb1a121012510c8510f4d01d6391886280e7148c3b28679017d01be0398a2100ea01bc51f407380e62a0ab00c707099157fe29584e7095915963d685648b6f38ac769835f1d9515962b285b6abfb056c07843ed877e0f0c76f43eb87d60fb2afdc307072d57e6197826e85f31d4417c53b1abf23c5c9d88e3aabf357e41ab83691dc557e671883511c59028e0088009014541ce83986c31e7157de20891f0abeb11ac4b141cf8822073a8fcc63d23f157ce32491550042022c28455f18eda0deca4155ef829255de1058236a28b06448a28264a58b243487981ff2aed21262e18848a333040c233822923324b12af6c1b90482042411b52a78132192434c84b31176171c0268509032e455406f92a6a8b31644a2c51578622455aaf5c3e1075d57a60098017022d510e00380130346510aaf3c1790429579613381a2abc71e5cae455e18cfe1a043428afeabbf07fc94c86b6a4df07fc93755dda12a24dc35b55db848a43829fdd3fb026d447e88f916ca8231bcc2748001282212b2aecc1f903ea015c01d9406abaf00f4aeac70904e5574e2f185dd034520be41e882ea913190c0cc9488aba3214478b55cf8dde1c6c27587b70e69573616d81eb013d572e05b8304a807002408b44f18c0a183c27853c9a792500c0e0823eab9324348c4860cab8f1a24acf5253882a453a8cec691212a45ac92995412339571644c896f24a649ccaa0c1832a814efe3218699277e472aae1c5830b0e13740894f939ee23e4c14f8f569d073a0c1e18f96ab831ca44c155bf831a258a974c90d21e64ba2adec6810b521adaaddc5150b2603f42b595b9a46e487aadbc17903351f9e2ee85e10fcd49f6234927ca517090c0db928b2b694a862d892a0a34311848d052b78ff62152306c56d0ad6183495b553387520f8c010826705cd21260869389048a199433485850c5608da115c22b0452183c308865b0cba15bc8fd8848a64714542c980fb0d1e032c0ff82252a66229c455890711164c8aadac1b7048608f2062c49d117a230447b886510f212b4062807aa2e7002c004843b064a45cc181497f8df214c44bf55b3804a1bbc29895b189d212b2ad7c11f14622f5c2d88bf8ab5b080c4b4531d88ca369c98e55ab88c606ccad4c1ff1159569e1c785f726e136263018d888eb31d648b2405b80b60b1414555a58d0a1ad2ad1c0f123e556860e283feab3f063c4b1460b88d6182a9efc4090921491e20984909257082440492470d71182e8c490f30c151f5e37e87d712554b9648690f325c9180645593df122218042b6559d8d061adaa40c59129014e261229388a6f318cc9bc545f8422517a979c7f725e54dce31a9372a8871924a21514d8ec64532754c5dd1d514f3600e93cc92ff00c44bf53b7837a4eda4b5c25512d524062c88900ab37146c3b251a788fa469aa20c209231243cc4049440aaf311ac3cb937ca9171aacabc48b38e4e22ca8d3d0f32916469aa89c0b72a25522e07c948aaa6703eca99856aab33119c8ba5479a8f22502acbc2c70735182e114822b0cba182aa1ec5af28090dfe1bf841309354dbe204936ea6bf36ac24a865d26be23a29bed0f323122114423865d2879259e23588e711de259c8c491b726fa182a8d3d18921e611f430591a6944328840388b68ab2b1c244d455938866100aa8fd3812a3e09d2ac8c803104d56362f185e1076548862e39220a407211c3069202aadb040cac647a38eb61e8a5e9cbd32ada2f625e9c5ad17a5563e0d5822a820f1704083558d88ce08aaac5c61d0809562628e80bea697177c9a5558786de125aac0c5b30d7128c6ac08a310b662f62ac2c7250f49560e2af855b0a32174aac0c5af0b5a28e2a2fc3a928bd55fe28c8586a3171aa48c5557d897e17e2973c0fb25cd55ee47b894aa5cb03ec97254b3871252caa34c38928d14b96972860f0ad94c3e28c85b9261d55e628c87a123d71bac86c91eaaaef1454974c0fb25d14f7e45590f3122224d49ef556d8b5a55b2a8cc4cf06ee54625e9c59b17a547a631181b923d155d626d862eaae74dec3a15571809214224c3c681130d523e2d3948ea5df186c9774ba1831e17aa2b3c5970acd11c62388ba0aa1b02cc07952b981360e4ca86473d8d3a171c04d91c709661f74285873d25724ceaab7d1c90bfe19048964bd18b5a169c5e8556d8b2a2faa985c643261617e425f8020aad745fcab4d5450929559e0bd9565808e068aab1c7991e2d558683b8164aabf0a04034555d870e125aaadc8ef236e5012aacc5ad0d71555e38a84c8aaab1abc42e52858bf24a148e4531ba63623baa3dc69d01ce1e1ca3d5553808e443aaa8c1b308c608aaaa7c5c10a1101363248199009955363fd85e302f205ec92e90b4a45348a48e4554b83761fec2409549262a1aac40a85dd0d36190c4e9862f22921c94270857b0cf5552612f825b0809551e34d85dd102a20cc21e915b2371551647490952449550e7df87c4aa831f4c8b6553f8fba4bcaa86c5c72a1954f623391a0a9db06aca76553ba73e4522a9cc47d045154de3838742a16b1fec2409315080a) (q (ReplayFast.packedGroup 6 0x46e21b4c3110636372c21f8d6100720c1c18b8ef502a61d9c0759699194a03c434c80b3262e38bc28e965101460b14770836906ca3c1477d843910a6122a21fc3110636372c18b8ef50df61d9c130830700d600a421f94951b2e36cc15696931cd60104a048eff09ce435407880eb002e14741e381a30aae17cc78354098082056c07880eb0a9a005c0d1819b0c8607e48dc81bb28120ee477b4d97862e0c4477a83071b2e49d616e83969b2f1d9c130843f292a00a4188831b1b960c5c77a86fb2d2a0ac42748d9721aa504c2939274a82713a415880290df62bfc25650d5823e05040ad8e2f1dfe0144a0995fe9b2f0c5c1888ef50636372c18387b71dfe056c1cc45f59066115221fc3110636372c3b3843f1cd601146529699060e17d4b4d83c11dee05ec22a844b03461a6c40a85ef0166551c07945f5808a43542fa85510a8a068c0bc867b089b20b422a443f86220c6c6e58ca50ece5a6418383bf07963bdc7838711087e011422a844b1b2e10f48b3443f905a10fc22643b7815a0edab49c261078a36caa4cc07d0002014408f93171c5d5256b4b8ed49b673b441888ef882e70c1c89893830e264e0487e82910046012c01e8db32d065a4cb1582bb059e5a7c7818e791e7a52547a394991dde0954054849d0e36014c03e8873220a218467c817307a644e4791569f862639ac77e8f011df23b8427495b30392014cb4ec8fd10f601f26d9c291060e36ccb408dd71ba6350cb1582bb059e1be46ea8dc91ba213a438d8053039201f443a887b11ee239425687710e695a6e78383111e9d5a66651831119655a5e79e83111df94fbe9f78e6aad2b3c041888f46a4eb49d4183969506220c1c078968d1bad5a560788dcaad2735ac1898d60ad23291c0678a0ead1f10f41da568d906a1e329cac737272a01f2b45c30713521bb4387968a950f14c42f38a86ad170c1cb158025008e443c14882bb2c420c4c7a38f3d292a3bbc38d80530e6e252c4a788f710f212b4066807aac433c0c7808efd1dc256cc274871b2c415a2641987e2a4eb49d406480cd160952567a384e91e7949d652480cf142120f618394948f1f5a1cb428ef50f1e0c1c41e845495ff55ec39c478f9b9a0c3c766870f060e2bfc41c87e10dc21e3a57fc3070e1e26a47368aff2929132e265927522592bfe78c93d300963c3c2f38a4d0192033457f5687860e03c2b42c3072d0603c4b405683ad060c641898ef4ad073c0c1858f14ad0337346eb830d1b9559fe91e94ea89e323ac48191d509e247e2b3ec21b004207f4af6567b848a460a9bed19d11d147b6235937c8c1b22bc4c488ab122203ec3cb860ca17354e485c91ecacf31e4c423567780c2045a48cc91926e54f4e02593d28cf34b6433c92d0aceb093c12681b7256142fe2318411217d59ce345818f08ba258ab38d2770c5d59be10488aca683221c9a0566d899e16642b652938f3a4a4aaadd55b093134fe3d787b91a7d59ae0ff88ad092e184447388e9231242549128842acd31a14064838527f556d60c785e892332464486858c847742a4241881b0c5a56d411d5251a4a2209a29dc89f114624244bd88271046196429d4ba18d162e82b33c18d082a599c10b889d212a475447481cb0266126ab33c131025e599624d91810395598e061886111ea12c210cc68b031e086213cc279042d4a962cc92a492271a3c0658912acc31a6c33d565f841e06dc1208238acbb1224930565b836e0904a2855ef8d2e2162a9cc0f92a71483e0c1920ea40b06dc12091952bde48129fdd3fb0d6d596607b8123047e115c24b532188ce4c82b2bc4911b5246aa4c3c469130d59563ae8524a9a34754a68488d911a23bab29c6770cd2171c25b80e50ab156e62bc87a6a4c306dc93055738e1255caad8c25f04b60fea730c6f32b61396628a95b90ad1353e7308e5909d2353ab28c6990966155ab27c47d23da42e4993564d813a433a8c8d19123c517462e891c70ba548260ff9208ac971174a3f564987724152b23cf370f5641cab22c25f04ba111ab21c1f305b607d2b20c5e122e1287e3a482dd05be07c2498ca3b06fa2ff21c1c37914a50e064988b8307022d941c48a1e87030e041c18a38ac7f1024515563d8172045ab1dcb570fb22d42596c46708c2116c596563991fa21ec03c40d389d2034a4e7c6ab139d58de427862e9ebb0c4c7ae563597fe1f645f95585988a1f6461b54a588b62cd28f4c62f0eb656125c7c1b523d1248e3cc879d171d224e11a94a48caf18f40e7464d835e4c1c0c68893112a248c84a86570c9a086a448c5d71136228c44856338c8e091ca2b56318e3e13d43a4562f9a9a48c2b16c0f10d3a02cab15c2d3224958a62048daca4631a2c91856278b3e4b92b12c24123ed50ae118942aa83f0b2ca0f5623804e1bc427485e7095e5886abd8736ac3f07bc0ee862e8aab00a467c8555211557e616795f887d70cbc970428787d60a1ab0ec43b22e1586e37d831b0d9558660db824328a1541e34a9506ac2f0b1c69a48e39012082423a88e2a1c70634871517b900645eab0ac40909294c6e98d8496abb3119cad4517d900645f294fd29f0dd555fe2dd957eab6b13dc42a52618486191caec95b4971b090c32381c30d4e1fec24292d924c256d446286750d8a18bc2bb8b8cac271fcc232956aac2320248be560f88e6) (ReplayFast.packedGroup 6 0xc3418381731e263754795804327023d2c0ba89a90da609b415d8395077a3c821cac17b211a52b40cd843325de52e20bac30700864e047a58f2b079239da0b9c43f06261d9c18381732c565a020b9c3071c5d03be051843f06260c3418380ef02e6358c6a192871ad105ce183942707d63c4a077c3691aba0da40518ed9060e10fc1868ecd0626371c16f81530739028e253843f06260c341b4830701de138c27484e5014605cc0ba839504da443c01e8d42872b0b3c16a8d6282eb3b346e38d5d02ea0e52051c3a71d9a371c6ae8175008203ac98b80a31c560d6c30943a7808e4e0c1d38dcd1ac63c440aa80f101d6153400880170142068c0f391b8874f4e0c02383eb1a86359c0ba80f101d6153400b82d18346066c0c2c643237105ce07784e9087e0c341b481731cce35441f58e6c82e70da421f817301de139427483131b8e0c1c1868ecd02ea0e620b9c0ef09d210fc186876702e6061416883c91e150b460c283eb079235920c2cf1907d635b20bac15302b6359a077c43f06260c341b480ef02ea3b341368dcc82eb57ec077c43f06260da418380ef004600ac0ba8613030a371c6ae8153262e0d6c715418582ea184c189830d05a20d6c1d3417586260c347668d63057e127c1ad8ee281df10fc189830d06d20c1c077871b02ea3b346e68ee300860af415f93811e163c641e483bd21fa39b478486d302f642341f981a30336190c0fc417581de1c6c21f831306d20c1c2ec8175059e0aec7738dc900864e0477983c9077a43f47348ee50da605ec84681a30336190c989417586d210fc1868751062603bc0ba871b0c26014405582910df209541838dc71d920b0c6d98185095a57fc226c5272bfa3b5a0c2c49d11ea23f4430887b02e201f40e381c922ba399a0bac7190e361be40ba8613030a371c7158ec91dba050403093a90ac615e476b87b70a5657fc47d911712b2245c3b985b5104244ba0c2c71b060e0aec6e481851c5905d638d83071d9a37347188ee304b2010c0568061057a4e047858f1907920ef487e8e6d1e121b540bd802081df0a4437c843f06260c341b483070caa03bc7668dcd093e010c1d393811e32588c39b94951cd903be32a817505221be421f8313060e1b3415d8dc91c5a1cdc02180ad0282252c07788f708991b361b48655087e0c4c1838dc71c5605041cc465585221be421f831306d20c1c1ad86551296253c47b8879095a149c366861300a201ec08f878f057603c46e3478f81e23722366c291087e0c341b48ecd1dc61e3c15f811f18fe358a32ac2911949184e2ec8d5f057635722ecc2c505a23b2224fc3071d9a3734718803d10a505d614886f9087e0c4c3a8830d04aa0da418382f306b60d741ac8175074e176439a894b11ee12b4293852b093e1e3c6e681551e2117663db852905a2371c0a983988a5338c478b8f0d1e225744adc449f85a2371c715803902a64b6a1d3c3071aba358c6a18d4b030b010c1db41758df212740298ca51292252c4a791050d9a218447b887919f21764aff8e61095e01f403d81af074e1fbc3b885290c6e061409b8887111624340ba856b0caa127c3094ca58df21cda21fcdcb1df2478477e86f9087e0da47658767060e05cc73582d5059e0b5c6b096831dea3c046529681264a365a735cf070df2138c887826f0016011c01e86d30e1239ac6b08f01006a23d48828ef69b970da47658767060e372c0b98f07221e011c1e48e6a9b970a448f08efd0df210fc27183691d961d9c183912702e658ac1f582bb1e0e3c046b08ee10e36588439b96231b964c964a58e6b0086504a893c3691d96478477e86f9087e138c1488767060e5a0c77a968100864e0478390fd0e123c043dc8739129623dc01a8e6b264a358404d809d2d0a471c0cf4035806a449a8f0c36915fe3b2a86ac715135110fe1b48ecb087e3bf457fc04b060e478221fcaff06d23b2ca0482d31e020aec770871b087e1bbc16782910ece358427484a7060e05cc78390d5008e5a2c39b8dcb292b252ca09c8f72649502657f83691d960c1ca04962b1e0150261b48ecb060e554c21f8d6106d23b2c183910d1dfa39ac9fb8dcb2b6623d4882910f001644c41378f070da6435477bc3c31dee0ecc1e983e31dc24fbe029871b054a09fa86ace6b07923be257fc3691d961d9c18396832d02010c887830706d23b2c3b396832d02010c77a93811e0e1bdc21f8d61052243544d487090e2a3c0477e84e90f722bfc992c02b09d212bc73085e50a4e068c00b8746a1ab0c1c1b48ecb0ece5a0cb408043087e35847358ca51dfa44b4aab85512a3d32960138291060e0da476587672d065a040218ef527023c1c37b8ca511f623f44a7887b1b2e3be40e4949909d23c04717c70921f9365e14882bd05ae3b84780871b09d21ee439a4ca5804e0c1c1b48ecb0ece5a0cb40804327023c1c37b912709d23c043848274887f0da47658767060e00f421f96831dea5a0441d82bf1dc20d3c7178853827a4c5a41dc3070be700f4887443f86d23b2c18392e086d30c1c18b831106363bd46e5843f1ac2054c1b4839585b60e52226c527095910e6416883b26490da61308db30ece0da41e293ee86d30c5c1888ef50636372c21f8d6102a600e465287672d320c1c07880eb262e005c05781a303361a6432181d7016608dc1b4854b089a))))) (q (q (q (ReplayFast.packedGroup 6 0x149c28a868f245e032c076889918ba24928b3c45f22c720243cb8844a2b70e8422c903ca24f205487ac6ad041e4d2a7cbc69328893a267408e8907760efc7cb42d985b2575a870c6ad038651aa853c635247127362c59437139941ce6f08df906223882686c6851a19189631286210ec60bf4220867a9f871a6c8dc4f4b88ce116c5ac9217179d3d063fd885c806b1bc427480349e430c9421d946c8ee71dcc1ac83471f6521b6267886c9e1f068c00394029c0f381c6f083091bf13bf604d8e2a9def4e941394eeb812e38aa76ec7cf076538ae171936505d92e7634e918a935706bc9ae48d9a31242549129186912310448d046cd86f6369a237c46f0fe623648b14563846e19dc8e64529973a3bac77b85891586212412285290d9a191c31f86310ac62e045c88b9514d61a8426781af10ae3bf444846cd8ac6215c8ed8b83170211643664529848a158c42488571706118429491db0d991e8e4c289110b191b365cf8b9917224b7c5c54529848a215c2b1861d28a22e7c5cc8e2b0a51162677b8eeb0f462e74561858913562e0c42b8a271dba1b342b14edd944e2e0c34b88570c8e58645cf86c5073256e45cc83792ac526ae76e840717063c3c4d689ab10ae597277ad1d51ba53b765c18b8123e2239c8c491631db916265c1824310ae1b0c5138589173d2e2647591a08b133bf4787846517321b341c78ef5171212645c888e711da13548c4888b2cf21622366cf0f14d62e645cf81af071e11943664f0f882229aa77ec7f3173d3bde3d18b7e8b134a0c2c48e77171503e62d580f89deb0e3c232878d23493bb68c4927c9dd71e8c5bf8b2b170658a456147a3973a1e8c76e4ee5831a599276ec857173d12de287850b096e455276ac025284539de07b90aa9cd70a5480d47a3973a2e0c3d18b2b173239a63cc837b2c051e8e5cc8b830f46485c3cc846906f62e04730c8091b4d1e8e3cc81c3107e1a5c3538529170611a41bd8e2b0ac62e241228231045a19141cc8d03204e135c3d14e2b8b62165c7158a268a531e6441f8b8308d20dec294824504620e6483995b9204114a607b8529073221240a787a71e85396600482749c6b108c684840291b323640d783a1233538b61bc88a49ad335a4ade4b9b819656f48648216930f1fcc4c34b93a3da4612514c04924f525d635a860512e9248ea2092408457167c115478da31224343cb859f2405158e5c4878d0ac62b0c5148a27145243fc5c18923071e2e62491c0f11716032c4914a29907e57bc91a456397121e342b18e35246a1a5c5958e2d08a1158e5c48b8308aa1a5c42b93eb14522e6c2b18b929c6b43fc5c58b831c6a1a5c22a4e358c8e4fac91a86c50b162e645c88a27158638be07d838f2646183c72c422b88d608aa716d1f710b1249e493934e8c1b0e3ca6c8497080e115c930422b8f2e183407d822a8f1b2e243c68a6a8ac70e3c3d383990ac63c5a6e5c4f72629369e6d388448f1b2e6487f878d21c203c45c58ac3144e2e0c065838f12470e646e6478d97321a5c5ce8ac321fe1a5c3c68dcb01e22e2c3b689229b9743fc5c586bb15862e0c87f86970f1a1a4c3b68f410b222e444248b2b1b962e52715c8491721248e8f98a268ac7158c491879b1735375620a81912455374e31e91e49b97119cae34dc9a7a24e026d9c86b2b811f8608f95a281f307fc07c87e0905307fc4144d97803e003c0cd94aa9a9b07fc2698d4d044d35b62f193929ad3432491741fb83f6111a6b0cfcb1eae0f047de45eb8d1217aa6afceed055e3b226aecd8d1afa0a4c6b94d51a402429a6a1c6db0ffa45c41ff4ca580764b2263fc0ad211125160d788619136214e8d788d6905b1fd41d847ef805639823f0c37d019643d23c7c09704991dce80b83451f851b36a6891f88cab3f141558fb28bd718d42f5464d844a24d430286b28c27171c2ae45d9807606822dbc549265516d631d930689771a44adf44b183fe48e224fc6412372472425d8944889b1a2cacf443f83fe06ac90c443983fe4dfa1f9c4cf0c990da634795be82e710cc1d84119846a02d4ae18118800b0c1c00284548157152c93d400586d210fc18980ab1b8e001476a830d1d9a0c1c0228c9f193a0edc225881502e620dc1d3c04522cd05ce21b85b681df1edc27582b90e7102ae002843f15fe0c1c1868f0f0626374c02183b704da38d415d835b1dd5028e022915b2565001621f8313061a0da418380a3000a02ac0778dcd1c5e3c4a077c2cf2c5609b46ea40ab9d9a49d476c400581de028c21f8313061a0da418381731d9a371c6d98ed9000a399c0e480ab1d920b1c8a18e2b072a3b5c0ad839c872b014401586f909ce57fc09496388157399c0e483131b8e0c34766802b0df2014c15080ab1dae139cb4e95fe8157399c64f8c9d060e056c1dd8ecf015605d61e48ede81571c1407887cb0a8615343f0882d087219ec005843d222900161b48173087e0c4c6e3830d1d9a03bc1838041076e38ac0288005193e00ac37c84a702ea071c0d185e50c8602ac47e887b08aa1a6c8dc882d1d52047c0ad807909ce3b5a055c02b0df257fc22684b0800b00ac37c849d04aa005c0b880eb0282056c7158ed70156014400295fe82eb0104015849d04aa067c8c6819b0bca149c00b8171096203ac47e81411c5602ac98c417381de01ac051843f0626) (ReplayFast.packedGroup 6 0x22464488ef106963b82448c351068a3c12430c6d324bd211e854862d239d1e2e234917a8dc7068c01081b912e51b5608194f48b3b1b8c36a859c8edf032409b46e7831e4a5a326c69b224d18063ce8469108d16d6b3a93448b3b512c62e859c834b069447543fd8c7622448c793da81430264868401f8c721634486919a802b10449b3400f801e0ff44d28015048a12942ef801f13760284a29885e802b12942ef801f137602841fe89a528a6003c00a80e710be167625084a50b921a542ac4015803e26ec1fe89a5001e02842ce801b0dc60c044d680150dba460c14784a50bbe514c36a80050f163c0c777835b068a38e40a08f148b3b003c00f89bb07fa269400d86e3060226b400a86dd23060a3c25285df0142514c4f689d709421b544f5878b279e1e6c3b783730ab63f6480590390b8e053c1ad816113a252fc6a743fd87fa2644050800f13ae265c30089e70d0a16d42ce460183fe128425285c90d2a15640608601113243cc2ce4601894208644ef94d5042d16d68798935274d0ff6050800f13ae503ca2389e713a218e42ca89cb132e1a14359893521e60ff44f9957913d50ff685289b123ca44044ef40a18142003c00f89bb0b6a279c353864707fa26940db893d2c4a1b9a1fec00f048e275c00f89bb07fa1b8c00d86dd002a088c08e89eb0f4a21822dac99713ae007c4dd800f13aa02842da89a503fe275c00f89bb001e275405085b5134a1a044e685152332272a2dad6250482272c4f99183130e26c21fec0f70206596c4d240a193ae275428a800f003e26ec4c880a113ce163c4cb91d3126a43cc48683fd0b3a26948c189b10b6a03dc9a284831396261c4f945b5a81627aa2cec1ab03fe4d221fec99113aa275c00f89bb001e02844f3858f132e474c49c91d5126a243412583fd0b6a26c21fed21701ee4a343c98912822b104423091908143265c4f5899113aa51244e889011b2e277a007c01f1376275c250800f0946006c4c783fd132216744cb89cb13d6167c1c7864d0142275407686011c5e032c32289a51b9a460c4d884111ba2108416d82dd0a19028632689d7003e26ec1fe859d1396263c4c8800f0036005434a90ff13a2028403888ab134a04546a448ab894a177c8c1945321ea26c44f6881b22fa27ca326c01f13760ff42ce84a50bbe092432694530d2a43d440d88588c9b0ff44c789cb13ae16744f5838f0b3e265c007801b13aa03b406586010c8a1b0c250800f0946005470685090a0e0b7c04f4601932e263c4ea80cb001e006c07689d707fa27ac2cf8991002a274405085cf124d16764c789d701fa006c00a8117003e26ec2ce89a507fa275c9e7824f268a38ec241864c8b3b263c1fe899113ce275c2ce80fb0356265c0ff929923a50ff600f89bb13ae0ff445589a513ce265c342898f0b3a03ecaef898f132e18043c981b31362244ea73864d8f3a27ca300c68503fe167407d860125ca1932455c98f07fa26944eb80fb002a006c08a86e30dba272c4cb837903fe4c8445589111116487c4ea89eb0f4a167c3cd8e5d2cda17144e843fd803e26ec00d801507fa279c08b961887fb007c4dd81b7041e006c00a83fd13e6120c74443fd93ae263c2ce801f1376272c0db86ad094a177c41f8f3513621b9c23286310c92190c35c83fd13a2277c49b89ed120e514c4cb891313a93cd600f89bb0036005408b92169a9303ec6a54c5d81ce1e2a493c0711a91235616b94b490c31e6c71d467d848206dc90345fda47a53621e8c649139d007e43089cb13ae007c4ef83d113ce19fc4cb89eb0b361adc49a89371282462484a91fd22ce226c4f989910c92274c90189b087a3275c4e58861003e277c1e889910bae265c34589eb132e080ca24898f0bfa090ca3789a48bfb51244c789970406003c00d90ff13aa249c62e89ed1012215c4f943d190c219144eb89cb003e277c31b89eb132e226c0c79673113222744d2918923aa073c4d890e10ff6459c4f9401f803e279c8d586931f2e48d442b898f13e627ac1c7880908be1e5c6d3401f8c82007c1e889ed23e627542c7959d126e45ac9a789ea87a312844cb86850d3617e48dc81830fa646cc44c889d212a462446a893707a226c48f289f30d6a202422f86031085007e4c8800f003e066c32084a10bf217f44cb867d0d361f4c8f190c713d921864eb88611e6a490434d89eb13ce27442cd9261132234344cb52618c72128432189970bf21a140c188f32ab149064e5886113ae279c4f589df0b36349490cd60b12813cd642f8861a97e272c4eb921913d63cd443051ab8942003c00f91aa90c3215c43051ab833610b2430c997132227b443089b10ff646ac4ef967f113546ae43089b10c7e467487088a723562692430c411035e47c443088e9233a277a79ac4250bbe128c3238857139e3e5c4e8899713da26c44ef859704061a2c22c85d7124e2754a07898f071e3cd4a8489a49e6b215c32386a7048606dca35884d109e3cd4b238f0d066e1142493c8070d421454493521993d6272c4eb89f32c1a459a489c4a91225480e22c9614a3e71a64a2251e58bbe128c32189cea3c30914a9151a5885a4e0ca264e499c92390c1ae8e5c9d1b2434b364e89822e08fa741ce9d1d2a0d147464e819d123a041de83c11d05466e49a93dca30f0f1478d51858676059262ec11f0d42)) (q (ReplayFast.packedGroup 6 0x335c029807b09c6139cb008cec8103313c2618cef00520aa484588b710f223ec1b68339033a09842ee861f0c2a33cc1a18f0519da1c1c02280ab099202040e380e7049e328a261cc4f06da245c27191f319e2130c63b834f2332335a261c9171e6a138c19c85790986174a79acc4f06da245c8f98cf1232233da48bcc4f00520aa484588b710f20db40ce82af19d209848a58c77122e31941a1812d00f6014c66b91d119e21c0c165895a922f313c1548029211622dc43c914b18ee0ce40a18f3523b24e4467882af19d233dc1a88916a3b3067418391d89e6b0aa4014908b116e21e48a58c771172239437a8c7919ee3cd466b80530e3601ec1be8734a3a3338c0ce830704c231941a191d119ee1ecc9d151f3833a09842fa85490685130e0a68ca286730ce42618c4ea3b3149c2a5803719d9474e6848cf68987338c8e984c2a3330abc67482cb0e9146461578ce906a2335c165872306ae218c63b44c380520aa484588b911ca19c42ee866319de1ce4678919909c6139c67687072c02130c022855d298a1c8c38e919119ad46661578ce9026600a4154908b116e21e48a5807b18ee014c48bccd7059601d239cc2a90f7a13ac39c4339989e00a40ce82af19d2466414882dd0586422c6788cd7116e22e4029887911ca474c67784eb2b9e245c679833918c915262ee84e309d233b42a494e4a33346641cd508b833a0c1c84586ff0dea33ec8bc8cf0a33346648e9c6c3194546661578ce90cc618543628247084545ce627861f0c2a0ac414b8cf119ae1d2439195370a1106760ce845485271c1c284419d85260674410852923b231948b986630c2a056c0ab86c4a2e70e640ce45f58bba45ca149c5f50526217c8e98b5b23b231948cc85f4a3b30c6c41a8cf2a3a70a441cb819c8bb317742f181e50bb13bc67788ca2a37f052c65145f58bea33ea8cdc157049d06762ee819d2d1233ea0cecce3033a0c546329199879645ec645419d99c606745ad8293855e33a42ee83c10796339c645958d0836067a0cec2af19d20aac14982a919e2335c627941d07c6339c1e18ca3033a322a8c8c35119ed177e2f085df0e064ce28c3c14f073502960b18ca2813f00e430f8615014a027c0aa8506a2e7138c27484eb19da4bfc677514b80a2049c03d4f598d8e1cca055c5dd008a580405584e319de04cc00042af878a0f1c6458cfb22f233c4157917b18ca178c8a5917319da3d64627517b8082574a7acc70b19e645e467884e906363d62385c8390e1545e62f09136a2e717742f1803b0345455e2f085e3086645c20cec5dd0bc600ec0ce44c58ce2177433184c4a24f04840968c771946017c67144c5a5ee1312870d0e1194543d601c85df0bc602b4a9450e18bba178c0cec1df0339185e30a86168acb04a429585648e571cac03b50c7aa5e50bc1858ffa9ed754bc80e4ddb9bb60c5418c830b1ed5376e6ed8de5061237fa6edc30d062e376a85ac3150632333a425c30707311f9e183845480bf08c402f814b0732122c224885882330f1cb24405f829608c412686c30d7a0924323942b109e017c354867122f1017e0a588510232017a385c70b0fcd017ea15884b1faa21440a582310d86160c338805e980f16bc2d98c06a03710cc7404c05980a16ac2d38a40980b28f42d98c04a01712a458c4fd983fe51527eac6a90c3e15f433d4fc58fb22c62089c013002e044a02fc05f0a42044a7c9c6290801017e02f80630d823e4a7dfd5830ba93e4e35496369eb314c401b4917804a04bc03d45659e0a139c88b89170ac9382ea308e0a9c0f381c7ac8f7106163d827acc315061e3f7a7abced31d9a123c7684f53866e0e627a4c35b06c63f523b7c3890edd12be27484ae9e6b02b40a185792ced259e2358966925700aca08470188ba24aa01bc0370e0131f60128c7c84e30c9413846e78c661b9a790c6372b693c1637c95fe9de30574ae64e898df6455a4b5c31312d539ae8b98f209cc71d4c8df4e5d866e5a320b9c3e102e52e8631b8ba09b030b2ca14481d903a3602722c10d27110cae1959530817b02f4a6d497d92fa003a3cfc79f291538ee34c930a9c7305dcaa64e2fa8ae5492063c49d018d38362cf92e69b9b206c85a4dc58d4247626dfc591290536f617094649b3f16aca344d978b5652ca343c68726c125ae3a8896a8d131a2499f4d918c7255626c6c63b245536063fb953e9afb011c0cd4d25a3f659b2435c7c51f7e3492032c48d051e019443549778d1e25dc32d8659241a48ba4bbc68f019614e496789090cba25dc4134d7991de46dc9b84d5d836e023c91f4d4f836635326a4c039262d317640e92f29527072403e47018e024cbc1284a8995124e14b0d4a89805e14bc09280d493f72144adc49f7ad1e1d6a4f6c29d053635724ebc6992af927564ea89d71af20ad41598d8093af27546be8fb3056e3f124eac9d513ae0a7414f8d9e93af27546c682a52035275614d82a30542364232ac65513aa3e4c14d82a31eed19564eb8655054e0abc7dc49d79eae3d4c15a8f5893ab0a4c14c8e6a93a327dc4fd8a930b562a224e6d0511d8a0eec83349b19b46356c1dd8d9a935b36fc6e283bd1b79264637d9414930f3d2449cc9390f5e1ecc7a349399e2a1eac7894927924e3f641ab8e44924f0d441a78e6292270efc8c34901841a1ea2455c1c313f1) (q (ReplayFast.packedGroup 6 0x33cc2af853116da0a7c1e18cd719ce0f8c1d9426984fe00a465e8cf119d200cc67182b5033a31940528ced0ce2198c3878cf30abe0c642988b6f04d22e2a13fc029197a01f414e8cfb19d200f413982bf04fe0ef4673429d8bc217740d0c713227506760148cbd00fa00f419d938119f609b48bd82d519160f2467440a5805232f438a80a50bba00a465e912900fa13fc97886710cc6157419e91e680fb00cc6718029197a19c42ee8663189e06840e3807d19e20aa415b82a1067a3194679812d0f72067467692f1225215742e38a52833b14c4495407d805232f40ce8ce9189e00cc67186710bba198c384917905ae01f467d826d224a436ca5a800718ca0cf4676855f191633cc29885e716da0a741e18cd719ce0f8ca0f41a1805232f40ce8ce9189e00cc67186710bba198c0d0870922f20b5c03e8cfb04da449486d94b500463194183833d19da157c645812d19e614c4543908f11fa063444280da834300a465e8c4f0066338c67882b70542319409682a9060e0cf467986ef0f72068467684e92b6614c447d8959129e1b1c39a41a1805232f433885dd0bc6198c9789129009615740d085c7191627f40c88a4c855333c41508029197a313c30f861523ce33b428684e905561c2ca588cfb0552322a155cced18ca00cc67186710cc633cc2af831917090aa66278029197a479c67684e90066338c2ee85e7170e0dbc5ea42a18066338c62782b7005232f40ce8ce900860cec2fa826d26ea45ec13a938123ce0af46798c8b0dda33ec6768cd70f7200d438d957b0e6906760148cbd00de322c0ce8c6500860cec9c083c919f506760ce8cf1189e00a465e840700de322c0e486150c4607dc0198ce30bba187c09682a125e244a48f3850f067a171c67987b913f90a860198ce3189e04b40ce8cf1005232f40378c8b03920acc676892b0a6233cc1e4870b19f506766278029197a101c0378c8b0392185431181f70066338c159819d05420b046328029197a19c4331912521b60cf4676855f19e614c453242a1880e09fc1dd8ce684ff17842f186210c4645c4ac983b2833b00a465e80ab8e120296021833b04e901f616b95d480df17742f19564806700a465e832f005232f403791310066313c0148cbd00de4e0c645802705220aec16782d319ae33a467880530e3601f467684e9152621cc882827f07a60f5489c8ce680fb00a48f38cbc80df00cc0148cbd19f601bc052829105760b3c1698cd719d233c437890d519e21c6c627805319da00ac27487371292253c882887904fe103403e40a58052554c65e406f805232f40528ce900de33c438495f880df322c0148cbd014a33a4167910d19da179c0198c4f0c3e188c30a872d09d2143403781f301564fdc63240ab8bba2e1c3388663018202ac601855902c60e72055c0cf15e501be30f861500661cb42868c4f19da13a433885dd0cc601bc651815702c6319467785590a5a300a052c033189e322c0138029197a17743118615080e07240fb80a505220aec1698cd719e2014c38d86f12c4633b489484e3272902960198c4f039200a465e85dd221a33b42f38a6705420ae466b933119e1027e2988c1a806700a465e92e100520cbc65e4029805202946454029994600a41578ce900660b6c0ae839a80670abc674802903d600cc63b83cb19f606741308ce3067200e40a8834f19ae0b24a194033879633ec01980ab19e21bd4014819d055e33a4130861f0c2a015c26482a9194607ac2758ce30556422c45c88e5067200e404f92cb09c64f8463c91d919ee1b0c9c844eb855e33a40148261033a132416d839a85530abc6748029079633ec02b80330bba00fc97e84e31de202ac67886f500520abc6748ce30556422c45c82a911ca335c63c82c923a513260a3813d06731c2c1a142a9815633c4014803f117223940ce82610bba338c1a78c770672132427184ff05521ef467743398dae1c3487a834285531bd414c871b0e6902ae0528c8b22f20f2c67d40a5805200ec870408182c205541a14029814a33bc62782a918ee04a402880290672138c04094212115020605580a50102338c1578ce905ba45ca19cc08119c60abc67494fd01550aa60408ce3237e02ac0408ce3055e456467440a58156020467182af19d20b741cd8081014a338a055c339189e00a467882b1211622dc43c80ab023e0aa427184eb0bea01c46778c6518fa449c63b86730c42217496185d2855302046718cf10156047c62780290562422c45b8879116244141578ce907360b0c66b805324e201f41e981c7083d02ae62780290562422c45c88e5116e21e488d86f50102338c19c819d060e0abc67480ab19de0aa467b854900f601440298c7719ae0b0c6844549989e138c2fa8c650a92149c06a80a718ee053c9ab454989c602942ea42a9855e33a462780290102338c37a82b1211622dc43c88b911ca02ac677886f0672067418382a90a9233cc49784c39042217a154c0ab19de01ec028805318ee335c0a782c3073502ae275807b00a2014c63b8cd70586218c684871719ee1ec439a4081989e00a41578ce90552422c45c88e5098633bc0408cf706a2335c1aa8ceb1b0233c437a84eb18f1020662784c319de00a4154908b11722394040873919e1020662784c319de04cc01482a9211622dc43c85dd0e3a02042ef825b001a) (ReplayFast.packedGroup 6 0x4254879893712e94a6684a929791d238b2372c6e500414a4e46f91eea51304b478552719356132454849ab93562c625cac241230526ae5e389ab24e22e5293ac38927f52e56357927510be2fcc5a89183242e090407b8a4d186e16ccb348b94a4eb2fcc5a895552c4a29345d8868524ea30da943c7d3189d49d620495a696e71a146148b73186e4ad42cd930511dd49c65f9926383fe1a1461b8eed88ce542a5cac449172926ae58c8bc7152226ac35792632306485c127810d17e6485c07b856f9dda539c3c991e3128247f449b9095126a2434342818d082a4da424d856f04353bb661e8469031a1054776956aa4c72a448f1893521e62fcc930d4ed16a115be32d860f06f615bc613523b8cb60d542b751f1831a10547594f4d926e5692776c61126d1372e06f923a93572c6454889ab17612b065608a4d28f62c2a5c2c7f308ca585477688e68e5f032410b43f988fa581a0d6c4831036083c31586290c3e372c958418ba9b223b444588eb23aa0e3c03883f923f2072c09d8b850e5e06a40d6818b2cc5354620484591e9a47c430286031aa2239a278c38f0bed0fe603884f109350fde1fb83f91b6522ae8c188aa98071a4c31f90ad09d6300a23ac47522c502f605e867aa4bf066437147898c7e1e24a9a8c02a4a3191c12181b703e5296e34a918a8e17018c30f867b1faa58f22a4c70b0a92296a927c3131b413a3e7478fbca0e73a7c80f83c3201d32f665e8ffb20e60c3c7ca524181e60882541c64303ca2a0a915c5dd275a543290fd20d24060c5c08c520d87720ef49f84cc587964052642cc85198a0f0c6694c87998e321c1e18cd4a407377c7b783191f0d47ce9f293e2a2e7381c63b83b9077a45ca8adce290786385a429c0530e364e5a2c1c4a3094a160c007421983fe06ac429821881e7005c00580f2a27744ec73f47f78bba5982374c6e90fee00841d687d09db3456c76c507f83ce574c83f51dd8026001c0d14f71a01e3df418b90429db33b647b851d98082010c74051d38c86431a8e8d0472bcd14de2d184a90a6d466600291bf23323c528dfc0051e0546661848eda99e7376c6795191817608da863c69b23ce37247e14fe98d3617fa74dc3191fb93a5674a8e971ffa0f0c7f54e959d2a3a6c1dd8ff09d2b0f241de8e949ed70ef472c4f5d9d260c646dc4e599fd2380c18c900c9b7736ec18583131d4936ee6dd830d1b850bfe17f82fd0da239626eed0c71ed533ce6798ddd06363d726eecddd062237d28add43b22b545ce6f3830b1ed9456e7b0830d1f2944ee6af830d1d0d449eae9867aa227005c00580eaa08f0024823510d81621d1a87ac3bd198943860ef803b0335435618c8cfea1970c647ca50b9a0be3acc1e58f8ca117188c31083fe9f370b048924f79a0860f048364f6386223a9276cd4391fbd357e74c8e93062e39f21fdc3fb1abe3b9a1fdc3fb1e560a5476c43fb85320a8c768428987f61c9c1444ee986ba3ba2144c28905161fecad04f1f9dae3ca41dc8f1e9e6b202485c48aba736070c11e88ab1a86218a787c5c70f0e156a778c7870d3a560a6f1c0fd2525360622c91ef055e58526bcd5e91e1d14e62d5876d0a71352e28c924e9a1b471c45d87d30306313a67dd2a301e933de40d844699e7376c7bc8fe7061e383a485c0cb1142242c95f922e91f31a442d580cb0eda14e491746f98df204cc47c877a99e32ecc5678bb119df1a14676c8f3214133ae204915a99d32ecc8508bb099cf2f248508bc699c70c0499e82ff042619ea597d6832d012a2618d8a88965b05e40d14471965a11c42368477166511c62388b2e99af335c6718f630626378a671c31b062237ea66bce251f360c3c7ff441988322a4a65ed07306260c6c7b04ca381661d1a20cc419081e29c2645c4f7047d31de63b8c8b202a0ee47bd4c8b878e0ef47b74c799c0a0ef47094c77a03e3dc41e0900e98cb1a6ca604c4f8d224a22601d44d22a645b25c4c411039e47545c44b87832a48c48659372970b18f448191d525a613ba5b6c0570af2052405b41338df200c4256412b97662b3c5388d0d174502de05b8116825304a409581331a9504a66b181291c612a4e5348b6708222d72543c69d0ab9299e0a093a894cb00146eb8f03061e3b6a4fec69727d5252634c9264925f1a742ac492b8d0a577410b45398cb619749288538922f080c97d48fba6ee18cc31b8a94904b4d0c0cf48018c7e4d0a149c2930e911d3698b800727511ce600392c6803f2a545428a8f003e2a32389c0e70ab91c3e14184028e1706540c68a788daf002495746c7837636cc2024667abda498a304c729080917d60c68a7c8bbf182444c45d9966a44045e3454983222b8a143c287080913ae383870523711326342935086d335e48d4434fa8fe209a032c72900c90cf6407885e867318fc3a642db8826105453442d38c861d32164c6911002199c84a916b0436477441242bf9036203c22742b788ce0da2143c41b050d0abe46f88e68557178cb2042a98406549a150c231029a093213fcc971a82179c69c42698df21ebc3a785310eed067633885dd0cc64bc489484fd0ab9029638d873280fb1c6437882b5222500ce118824a805300a465e807d05b200a465e807d007a00cc67186710bc217742f1866319e20294676819d18ca0a7467d82690bb20b5464594a30bce)))) (q (q (ReplayFast.packedGroup 6 0x185c84a9231040629d45e58ce717230dec2fbc4150bed185e2f288e9126e339c85094eb187d111615f8483041e1114716833d108e18b420f93c910be186c31487f9049e0534698814521d20b8c284844923cd111610782bf0d561c742229183242e093c09f814d10be04340a287a518de1b443a9875d0e822a1c41b8449035a185c28484a723ce33cc5cb8a6b17322e442cd818f2521111638e820f09060afcb2285e52136107c9e491ad088a31bc08692b10c3a18ac42f8a9125c63b7416c870925e2553c3a04edd8e3a31bc086934525623b743a491cd2323112499e4edd821a0b8c048815f276d111684d841f235a120c10782bf27921c74b228d6310be1124222912505b21c2487491cf04ea04340058edc888b1c748c884451db2074a8c8d19105c5473e24190af0766217c3e784490b8243f40b451ad8bca067c12781951ce1464604d8091297e1d0491f86d3028a460685783b2a193367c6ee4f53908e18b4789c14b049d2d4616e82c719c9005600a845b16a133963fd848519c92d46a3c8b50802b2e8c53a8015179138b63fd8485067934c68e788470c3618a43fc8145029a34c2316c62d239d371638e93cb11050cf619e88549b3f20d442f4b518bca23ec34586b5187e2a545a88bb28c5b120c31692b09ac7120c10784469aaf2e5c9b38a6a987b3b8c78982a51ac530ee3d49347232130de2a1854d0cf5260e00981b513052e2636d8b88881f103c8d04c35a53246ca614c72910c5303623091929817196c9184c09832a4d6a0e7c411039e4604a6c4bc788ce11325d8cd5726692e2637087a496a3063c31b8b88952304346054a79acfe46ca4efc14d0ab5206640c851b25a21d4c2ae49db86f6118424b49d986f656aa00ac1af0029245e3cd92aa91ff432444d48978822225c0e7434f86f61db41a744b580e2166409c43fd986e0ff45f989d90c8e0dec4ed8243096a30f43cc8469122e29347308bc7127a58645d888ff01ee11e4a8389851836222c8554917a81e212460d8c290c0e2f1c49e9619176203dc3f994588c0f14542c8868f0f321a8c10184731012181a25ac243036e191c5f990a910ae2f1c61d84b5149a245c7168c1b11ce541c87f890d185230343cd89dd81fa59b225ac8070d22080ca078849183612d461449db97e62d444ed8e691879276e233837b13b653bc52649dba81e091c60d885718761db44ed95ab178e2ec42408f0d1cba3cda4edd64b269d27665f983fd186a302434285a70d6e24d44a090f3231247f444789d9176242945a881b7259253ac5e39625041e120c5268e77047d276661a868517e630242d386b71282223c8fe83fd29d62f1c9318b95242e39dc52648ff8c8e06dc94582430f4e23fc78b839b1af2590a4b2d0170732112442f456f890616d225ac5911b8a4d3a1fecc37152215bc1fe8bf3096a10448d088e7231211e442b8c3c8adf2a441fe8bf3096a2ec42b78bc710ae30f44b2967b149a0e3c20a818d0936239c4749189212a1e642349225108925965f984b507fa15bc5e38857187a20845a881ab08d64c9c87988e72aba249622485288adf215cb078c3c87fb30dc548856f17e649c41fe8c348adf2a444928bf3176230d48f1893521e615bc127918324c115be8f1893521e6498490b80f7021a15ba492ca9117e630d45e3921923c523e681187b7204919166cf8965299d12d64928bf3187630dc5488bb1082245f46d68c3d16a2217c68f8bc7090612d43b688f9149a0914424934514f230a225aca91176245f461e84111b5a2d444ee89d91a3e2f1c241881b041e277c4ed8c1b0d2a46841bd846111ce23b4486888b12c236fc5268bf7181a19142e28d33096a30a26dfc245215218748ed4d1f900e360247cd4d9247a23e225ad30f09aa296c3cf8d1f096a1082699c79b0b3e03f43e1856b026e1d9c92b495d8f8625744af890d22d646b42b54d3185261d0a492d12f2a3624925fad1890f1524964928bf317ea216452686ab10361fec42f8a9129de2d440e1820f2306485c36086c30d7a067c0c69667192630e6385862e97ef16c40c54bf597e6249442f967b16a230dc5488bf183562f9e1bd95d8924b24945e34a7981ee0dec6df4925924a29e461d8c37269e582c4bd4a7984062fc45fa8bef17ee4d3c4b7897921e62434450922f149a29e459c81c3090a0914424823d25662f9a53cd33314f124965e38c3b0406306c403869118722fcc61b8a91186a30f45a88695090a1afc9658a4d071e4b3c716845b11ce549c6988d33204224940608f52a59f2934b338bf2a597091442495db1852303422d85971e653d4e7a9952a8d7f12140e187fb0d56171436192d90cf208f433a91110d7e18ba61ccbf3186e2a4422e81ab06f659ba615c51f0ec9309e23e80f891ff23fc3ce8799184d23fe6158c388c0f26044c288ff1222181a6e2c96f0f363712964c479187925de3b685ab12ed4ace07b94809a4b1e7407e8d24a55f0a4c2875271986a30264d58b1896e7569c24a86530ca20aba4d5c9ab183649c49578b7325650abe157842e96e72fccaaa92c9090a06dc3fd95490d0a090496c823d021a003c91f965318121adc49b90952366060ca6f8b72a59329343428c37258f116c1b452c380260a2a95fc68526e10e1606483852a4d4ace4d58bb11aa22fca957cbf324c7498c5a849759132) (ReplayFast.packedGroup 6 0x129c59881bb0ff6539c62e84030f261c9c09c8617169104e634e87830abe352c28d87a4821f119c191405580362d4c0ff9231212a23a4acc88fa8037065400a81b710be0afc345801b12d6043c31990a112862e6c49a893712821f6c48690950e7647f444792312366085c2f481fd0cb6080406080c9094e59640e98bc3136a2e043c38ef11796156c271838f0b6616e40638139178a01542b441d3894e0324060856f0d560e0c24d84090222112441a88371716157cac1870b0ce20f42088c44916fd043e4b581950d16043c61a8bc8821f006c2b780f7041e120c00a91f712d6217c0ca837913c6279c15f8c3f03a62ecc968831d0af215fc3d0810f022209e460f869d0f3e514c36985e30982008213cc0cb04f242aa260c69d0f0613042ab431d857e005442f8195003625ac1bc91f70906074c5d992d10f2630fc2b780f70bca35e4616859f2b76307c34e831d11ce23a44869095181615aa18ec3790f2630b4add8c1f0ff630fc241856f29b24ad42038b7719ca44fca7087272752174c18e41d3881211844b281e103a63a824b5c01b032a217c15f868b14a218cc8508935126e250449d890d212a1cec8fe8961246246cc10b85e90cb628bc2b780f7094e0304529838313b6502c5158a4b25a215e42bf8793125e292430bc5a72551006e0ca80150bca0904b128617214224dc4a0909523fa48c40fe92d907b6585400d4617802a58945e481950d1646cc84a8616928b1f6462748ffac4a113a47dd101187d20665a98c0916ad1fa6a778b34855f0abc24b437586f60dd45bc44ed89da13bc39880768dab1b54616478596aa0e0cad5478197861a5487f95070d8a2f045e2858b0ea7133c07e87e88d3f1e143c04689848647da32ac4d327ea085a1c1c37b070512d612092f487b7116c2308ba2839f0de41b78a26802b12d40e78a750406005491888a312f6215c3448a98839f12d40e780150bca120442b8a990caa298c0cf87e308ce0f6a32ac4b5039e005442b8a9910361fec35585e5038659ec8c19217041e1af4360819f0fc606543ec8c99187112d600a84b50c5b215c22744b58c6e005442b84b5123618dc5ab81ff1baa46bc91844b5839e179400a88570fc60afc0cf818f0ff61aac0e1967b2306485c10786bd0d821b0c385862f19263264b3390ee889b28bc5e08bc506f259b491b84b4881f113420785f796aa59fc59a450f96aa53ac59a440f831e1a2c44d821b03fe2cd218ec8190f49086622d8a2e839f073c0ca841f213617940cf8015081e179441087d92921073e00a81cf063a237492941cf8bca067c20f909b031e39c400a8245039e086442b8bb6843317940cf909b083e063c7388015048a073c10c848308c23aca0e7c18f0c6e179441087e31d7643bc9c581cf2b091116282846306f656a2207c85715310c7642b831c8433215c10c43fb8b7649920a2c18f0c6e051218ecb57217e2eda10ccbb708222edc4a28bcc828b118444b401b99e22e8a00ac5e511f61a2c00a8145033e086418e848100360db41f981ab12d90fce5a985f70d69086654a910114c5006e42f824b0bca23ec0c7831d1cda39cc24784491b3e006c73c8387063208645aa432386f607fc4a888a4863b0c743458b53166a23fc35a431dace64d4c5e44145802a0514144c46708c22cc20a2c5e511f60a240c788dd028a10e49b38b5285132a54531926f14e105162088bb326a62cc200dcb2b14d606ac6ab4015802a17945cc4015828a34c40a28f530f26217c10784831036591400a909b083e4f24191875f0036074e22483988037074c144801b063a0e5a191c14521360db4241881b1ac6339c1cf849b04c223a446981950799007e230955a80370db41c9916506024cf495893450012006c30e81a70c4618ac0b193b728a6143c00f81a509350a260e982e9072e106419182890296053c1fd8f2b1e5a3ca43db8b78851310640e9836d25624d1430e81a70c56058c2878289152a2a5c5388a8508c216b4aad4289831e235c34f91d5187e2ecc5bb88eb081d074e0ae81472689051610784831036591421280150d5617940e9918329ce070c90b824f10be04140868109029a051409f819f001e3734144842307c654cc17391e7255a43c46cf88370ab613dc13f8029032a325462d8c91191a1ee44b54289841e120c40d964503a6460c127921702120414086800f038637341d480210bca067c09f8145029a539c3c9885f002a1aac672872710c61e941768753106e012c2ad875b0a16007c0ca8415191d074e1078483103600542f288fb2136107c9e491ad03a60cf4423862d0c3618a43f5810d029a051484b850f05d627545b58b7114d20fcc5ae41d3a136107c00a91ad0bca074c3af8483083e083c40d93c90512591442f844508920c04004910e888b1d7c20f828921360bac224844483a70054241909b083e083c40d93c9051246b435585e51ac6217cac6820f0892107cb2288370eb6111417581d304da4322222c03d088a535c13a4445821a4ac49a2862b02be2a4497193b6851319541728a9316f22d741bd8461202d005615f844506da33a400a848525a22d4438e842310c20a2467292c322e133a62228ce91a63460c789921699d31114241885f06da339c224962a99cf107c84d85e5033e217c419849b11de46dc6748461217111162f284451733)) (q (ReplayFast.packedGroup 6 0x18ec98d46e588b629a21dac3b50eb5163e86c929e8843163c210938c8a73032c29c92fa8d43117c9e291628cd3119496f465591ce2364474460f8cd207f4914460baad217668bf84950c22180c91145898f3a1e8ca064585836e09048ca86ad041e205447d95ed0cf61b942924421a5da1ada1b7d095120e45ac0e7d4730fa61db40e7882686471644af842018b0a003a0e7c533244a129c85e41a9822a2ed20d2c69114f104e62e186c480db11cc5e1401580da06a4036836f032a073c09c8821002a01b423484490349073e0368421089e162403681391026115c1008323039d16260368589128a2a622c4c60b00d908a620a8a62844f119422f8ba283a7060c10b41cf96ae24f45db41a5823e14a42ec923d2a3900560368139002a08040e78a2b145e069449e8a1d035307fc2358228834b0054036894513fd00560d2806d002a11ac0ff8139048e191c2c492311132425487988e9044e12540d3840703f2025c1ba401580da0dbc09c8247281e191c036801503521a5c91a86c50b86183c0db8b952cb631548518149029e115c0c181f9081e101c0e9460f96922d545a28b4f032a175e3cb8918835301b40d484218c162d5a0d4c139048e01b45ca8c5508ae08041918bb6834b0654036868b034a57d432a8a96834b06542f2819f00da04e40d284210352073c53a41a580da11a40d24421acf6426c40c41a5834a298a20ccb31176a108420c824510921e643d38f2e881f2cc45da824510920dec3cc87a71e2d06a60368139035221245b5840e835301b40d48bcb185e11a4404889b18ae50320d4c18f063a01b20a2c31d176901b600a806d16b22a4c00a806d16b207fc918909511d231ec5dc8bc7153604e4b198b7d256a311a063c78707f501b600a89f113e604e4345819500da031c52b8145179e46cc84a88e90c1a311a0a2c015018e295c09c806d0486191c0ca868b1026586449e845701ee2ee4b0a88e711d2243484a8144818f01b40ca8139002a1a2c2eb8849281e30cc61280c7179e080c8d98b871132305c3509235100e1a5c62440c7802a01b409c940f184a2124619967b2cbe58645dc845701ee5854473890d2902311a036c01513de2a6c0638a5700da311a063c015153610542f2819f032a04e43078819179d01b620a8637032a1a2c1c794d91dca25b4474807100da06a484a873b042e2e8479087db018d2066122967b083e39c2350c6a12605183e00a889b212a23a4a758c46828b086c10b865b01963094a8390ff18664a9460b4139827205141b7c1cf0caa2f2a0e7c80908be065434591b31132237c85b909511d2462442184950c060ef4ad64145827200543458c4311e62f3a09ccb6f039e428449a8469028a18cc345931b06de04e440c84491655073e0a28b6f002a44045ac414596de18cc345814508d2464c850931b126a24dc1bc9189212a183c5b88b95039e30242248a5496e32dc447d963e96e311a40ca8201244a50345d7460f96de05148508937212a24d48c484692326426c9189183242e1974127940d021a1054547414596de00540ca8c09189205143078bb9172a295c8508937212a085c0648449173d183e5b784091819051600a8b6f032a2a6c0a28bb92306485c12780f7021a183c6194b6f802a310c32a8c3e827304e45c94b6b88be11ac59a4b2983fe080c59a4a93a9de295a3c7c78f29c5248e235892294d3032ca934a2799e6279e21a843b07fd275604b94e292d711a48d44965a49a46ca4a2c4690349183e20a868b26d242848c9860f126a24dc4a0890d212a47f410d923b093524ae2a180f0845348c444c90f3045216241ab91ec91f70434b2d41a5882a063cab584950c220692479c19519d91e863f990988f3f18b420042af8406202422f82ae8f07167c3b787972b92221a397c69d23891b3612195068d3f58bca9c458988d60654b354385870a162232ac195063918d62cb92808c5b18bc39496088c2f187c86e460b88d20c8a2ecc72f0b1116e60ca89448ad32fd44b744c184b6096417143238d161f646c49354863b0dec234801b2a8a125a100c1950812584a0e9c7f32ad504e61ab860a80ab1e6423488030d99006e3cc84690d99005600a862d0035005600a88570035005600a81ff246242544748055070653da00ac5e50fc6065402a801500361a2432382bf134258ec4d28b5716aa2874627891b071e23a44af8635256a125c24d8b451652115c2038409013a2cc40dd87fb29ce31749b594e108061e4c36190471c721c9c4aa81a304422d24024855b096e1a7c7314055802a006c42b940f0d1201540ff8c7b2462228c4bd81392c6648c4451897b212a23a444e891d032a179400a801b048e215c3f1940f0d16074c5c382012b0a311460988230bda172ca744201a56a2dec3ec947283a7308495a8b6e82732edc9c58bb528e62eb202ac5e5002a006c12388570fc6503cb1d8b5716aa2d2448d876d08aa18d47a78b450682397404c85cb02dd006e02a8195003604e4126885f002a1a2c88090a116aa287449b85b32b4e2e6c84a892b252210242098b490caa03042538b3116522cac9b58ef08273006c02a8139032a1a2c2f290a111e6176209cc19500aa18cc00d885f002a1a2c88090a1128626844d28b55126e250449d87d306f6425439d91fd12c2125c24d82170bd2276c22b84070182) (q (ReplayFast.packedGroup 6 0x3c1578c4714ae27c46198c170c1a03f43cd8e8d11cd0abe07f8375030606ec31f85dd0d4e11a42c384971012398415788e7073e462442187eb1b66100420d81e50e920e6c3cc8c3d16f101b626d806d179e295c4f88c2513e61a3c22d944f080e2592036c4690b0e01b424b4375870658cc1ba406d91ce23a48c4909500da1a3c8d94587863a2f2a26dc37909b62f3c612820301961a3c276c45b2a4d136e234849711ce23a48c49095042e032c036c06d184112fe84a89ee893f1e744ee446581ee24ca218c6a90ffa55d21f9c6eb0fbe12f40c242f789721baa143d629175909f654c8411176d06c65a784cf168906960ff8b6e81ff03fc42e414588ca0512095c38f1245045651596291439043e5ac96291771040698e95ab16ad03fe095801507fa045432180ff187e2f2c342820308b606945aa810129de25440c18a53114a0dd404b94e3021d069607f812b179630fc00a83fd022a09f4087cd51176903fe095801507fa045432181c70bba06940dd87fb13a6273c13e8b2910be03fc3428287021e2ca43428287036200541fe850f06f623bc98d91b70c721adc5a2859b27aa2d3a0d8c45d294904063428b29043625d42fb40ff8d362ca426685dd13ca27844f18bc916a653bc22e94eb06f64b3452888e711d223aca2a88ad185a237c84a890301ee040407f86050362497426d8c1105ee060c0c98c65239217e443287dd094e21d499686eb0a3e161c2c584ec85ef086c912868f291a307ca3d8b96850f3bb459a427d8bba190c4e789d30ff606ec3558e2d090a1c94aa4885f0d3609ec1da87a50b0213748578947222a06648e4427b837606a614383fe834b045400a83fd034a04ac1ed801507fa0454321885f0d3609ec342836904fa0bdc0d48a2a85ef06dc12090a284fb0f6c3428369030606640cb8a79036e26dc4dd8ba3145e276c12088e9232a4254b3e427b87b627944f08bc917664fa42049615100e36040c3819306f6239c47488ed0306202c406920111be234c4b091c907b210ac3e9827d04f60d7417b83cf10d21bec37a87c083531a146a884092b4e28ba095c12b002a0ff408a86430bba217c34d81a9187e27a45aa89eb0d0a07fcb148bb529ce273c40e872508ce2a4c4a88183245a31942fc8b79265a0174a7141a9802a0ff442f869b02561aac08a86430bba06940dd87fb0902539c4e989cf103a552439281a918ca47242fc932d0dd620c402e875b0eba07dca7181fd080e0dd424d88e711d223bc8799095236e0fcc34286b7043a162c2cd85a70182157460c43f38daa2d4a0d4c01507fa0454095885f034a539c2ee8643139e1c9424081bb0ff6552434d86ab0332065c0d487a50eb6084c8aa81c1887a1b1a0d4c5dd0c86273c3fd81bb24ba1374aa541a5834a1a140e083f303522cc21f9c6852c521024ad391a106f6118450e88ef263646dc31c86b7168a169c9538b4883832684b1489ae834b2d4cb148bb28257120c40d820f2c8a04540db92b12c4a1aac00a83fd0c86177442f869b0c9a19ec38589cf0c5e1fd409593fd211a236463294dc8257206c8c88d62822b04540d2868503821a1431d812b23be0dec1f941c194c62a5c0d4c1ff1dd9069608a8c3f152a2fc45a9412ba3be2d5208ac85d002a0ff40d2824f03520e0c08a8c3f152a29445e49667040610545e3812b0bfa3b940e184850cc231040388c111066127a0d4c6ad0bba083c2b7881b108e42a442f81c10d3619ec05c857f022d069642e81a503520456342801507fa045421881c30ff612fc54b8a7506f6116ca75931b11de18e48db8a850d6e4f542cd8a8e897f1a148f18937212a12fc9098bca897f2e448f141a9802a0ff415f885f0d36193425f841f21361774356820f0cf6120c0d28685035229c454b837b08c24c6c79390170c6211246cf8157218e29ac99e8cd6835306940d491e3128247f431a44bf8906083cb2286ad0bba070c8c192171c5a0424082810d029a04fc27b8dcd0752008425f8d9f0ab518d684d91ba822b04546a88a7488632ed453883db06f61f6a0d2cc3f152a18d45e4820306f6116c5fa8415031a12440d2881912ca239c6208bb30ca21a3c46f81c30ff61214a468431085e307c5cb82ef073e039c3c383ff080a108c16182bd06852fd661f960f18852f1e0c688068c6b2a5461f86ad002a0ff42ee820f178e2ecc8c1921701ee043409f814d06f630b43cd885d29ce206c42f869b082a13dc24d923311ce30444868634978f083c54a8c3f0d5a00541fe85dd07a6104442e848310360dec230885f0d3619ec20f8f27202e47c40ab814b089242bc5cb933d1b3e35f466b4ba1a99651ca5cfc8090b112e6e1c99560973343640fd86ea97271a4c8b68801277a05dc2004b8b848e53225c3c1ab26112e0682f8f8d078240f25becf3b1da60f0478e4b7b9e123c641e08ecc96ef11a48ba4b71886646d24bac68512ea46ca2fec4150bfa24fa332c7652b3619948cf91c896df06ac20a8daa93af06644eb4971a2921d6a3dfc7bf251e257c32c897096d718f421f4b2b94d22ed2549c4d31a9a42543028f4c94d310446d649ef91d225aa305c4150c1525168ce929691f74df4a7548f38a722ed246cd5e9215d195639894fe88cb119432a8496913744b41a14819881211649ef896511ce1944949480788b23604aa296148fb7) (ReplayFast.packedGroup 6 0xb24087428980da03fc0d8828908ce0dbc28290a51152236c42b8445188e2a5c3f987a108220f7c1a89208888b03fc03681b105120dbc42b90a5115e262428281ff29f611e42088a9a86df01b423381ff176a29c41bd88dd11590a265988b5514c610448d088e7231211e42fb41b1836201b414482c91456276452942c981fe2e2c0ff806d2c522ed49668bae851306c403680ff143a2d545ab8289281e182c5a441b185922d5c24881b114390b261c2844500da29c446e8be6836301b407f89a513422cc45aa8b5714c60a2468f86910822125459a860b11ce23a4475881b169224348b591d5056e0dbc3cd84eb030622ec88f82c9036219642b344eb8cae313c9eb831c892301b45988a6322fa2d6208ac06d0229043e07f869300da28745988b55171648d45a78857168a19a4087428780da0a1c5a4444d80da2edc5ab8a6915310e160368b5516562a5a1b7c06d175e2d3c5348a8e863b2a14164c06d175629a45a242af89d61d0213dc0ff188e0e1454d404d8d26177435384b3009a171491980b32be508665a78b450362165c2b641d383a623a20c5c0cb0b561a3ca6c88e911de425448592d5042d03e60cb945e80db00541fe80ff01f2062c8f081c30d2601b4353821904f62f34107921710b21fec40d870b21bd09ee03680ff01f2062c8f0821914aa31141c181c30d2618fc22d94eb11ce23b44869189111625842398c490d7e1fec2428b8d1a66437c54c8c3127aa137460a85b100e24a8c6d2421981fe03e40c591e103861a4c353831d0ff6437c10c820f242e206c38542198316070c07f831d0ff6437c26680f923c22e3424286bf0a4e06944a28bcb14ea08645e280fd0f36167c2b6844d1a1a243a10cc9b9136a29d407f90df0d2618fc00a93d509ba2f045fb85b100e2101c67d83fe834b03fc52988fb145d062e036818b16ae0694a778a54834b07fc0368c45055e03fa0c5c69101f203fc349863f0bba01b40c581ff08ce53bc42c87fb034a0e0c529898b131e56a4a938497259a069c06088e91496437c8ce82c90a3216ec26e8a5b043228ba0d2c06d01fe03e40c588590ff6119c0ff940f0b3a09ec240881b034a2f9c96681a703562a3caa482b6834b03fc07c940f034909ee23380ff04f60dec5f38497035623a4169d19d14e909ee07f8a97179653b487995c483171a4407c80ff0d2618fc2ee806d0d4e26944d08b5506f601545ac87fb06de28741ba84811036539c3c9818b139e1334392827b07560b4c0cc8229169e1e9407e859f293a1d6c2b694f10c1d08a652d84dd2291062e50e89a3133e149c07f801514c6092436290ff0b162d14114818a86eb03fc3f4937d0a1d0dbe07c80ff281e18d407c80ff281e298c4d089a50d2618fc84a919d166a206c15b818d127e313c0fe87d310024ef40df8dcc856f172434985dd0a32296ca6682111b960866a969148835b1db434887c306de257a07cc49101fe1a4c03686a701f2070c10c8c23184a30843fd90df035a23ec5e1421981fe01b407c81c309221a4c353868f0432312462287fb06f6437c0d682b7179a295410186e484331a3c07c81c3092203fc34986a704320de40658539188e1fec86f81ad1796080c276421981f2070c07f869300da1a9c42c87fb21be06b415b8a530432182a15bc48503860914aed8679222208f2081c5fd2a4d03e607f806d02062d5c61181ff08ce311407c8a55055f0dec23388ad259a06ac6188b8b1531040e07f810318422d245f381ff29de06ac9668a49151a2e2c60c41038d22040c15b8539055d0ade07f8a53143a119c305410381fe1834233860b056e2a5c5c58375185e040c7ec460d8d22124407f869316aa2d643b6837b0c165294a7387930c1a2e2cb199235169e1d2c0d885910f7d18365aa876d0d22298c0c6864d244a209c4bd91fd0c19193684a863591d21836114849a8c170dec348834f092e1974474909522d6086caa094728bfb23a432e81d38d22074a248c83f063b01b442c427990061a3c07f80cb12d623a40e9d09522d6074c88f406d802a0ff4036831d04f203fc2fe885715362d6462381ff170d0ade61082b716a909e618e806d01fe215c54d8279184a478452b80ff188e0e1620a818d29b223a4475909523aa085c0e580c100e2305c2e2923284f30c7407f885700da2a6c07f8857082a0634623837b070a116c7a58bcf01ee59ec13c8a56870b1a3c07f896509222f3c476967b242e222c73b8a56863b01b418e84690daa06965aa81a5152d0c7607f863523c20e0c03680c788d203fc34b8821063a19343188b770036239c32e86510f1a549c1c2860d0182031a18ec469063a182c54b463580da18d433086d5863a39a40c68a628cc330845aa8a970d1e1934afa463581fe18d42c344bf897e19345bb801b11ce23a48c490950cba49f491786110c0625b4546464d831a2a5a31ac635030603fc34b8469063a30845298e452bb659ec6178c13173e2f2a31ac183097f0c7461080cb097e085a318c18d13fd18360c68a8e80db03fc0368587906645b2036c58700da03fc3068857188e2d6452b81ff259a2e2c619460d8b0e01b407f885729de2d622fec4670bef215c5ac458780da060c07f837508d20c74b358b54855f53bc5aa406d81fe18fc34b824310ae1b1407f893d04860dd40cb81830c7e01b42dd85c50b92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2124a83821f1476032c5f14505904214a422484a10c8e1a5c12186c5036e0054a4484ed177a080c2398981212a127c5f6884913fa541c51d8be3241e52aa24fc473130a244400a860717c6503c2e28a3b093e2f6a276c01517f913ae00a8b8289b7005459e44bf802a2fea257cbfd0eda2f8a254c1431135128600a8c008923005453e44898ffa1c3a226d33d0fed11163568c8a85030a0417344198d32157a208d5cb02d1103e20d86430f1e482a1efc9710f490f7604b904b24be4bd21ebc0f10d323aa21c2d24b032e45521c1c4f90e810dd653684a914dd0dbe345868f1835023699d85c5011a12da18ec47f083d0b4e31f84a112fa20c47e142c98ffa1ca45c942a984823572088c76102210a261c18930850f0a5c2aa427d8b064ed213dc0e71e1d09e6015856484d704fc98b423b8de612ba113c0a7151108660a793908427164c96241d39036358a0e7c329221904ce2988132837f04f46a441b18d163c820d2c02b1e09062e32189d6818b00940624145893a1f5a08bc5270fc10456346853a82231894180410f8c4e2e3a081c6a9112504068bd826a81ff01ac0e540fd8d2618fc35385dd277a200462e9501042206fc5cc87fd0c11031e109851d23d501b692e87a480ab479c8d24015802a0ff4036805501fa122408780c702220f6c08f80ff0c7e04041c18103048606dc945879109b63c348c381832c85044603683db175a2e8c34780cb06f20aa2080c0c700aa043c0808287018e015408780ff0d2618fc036909b031630945e183dd151904060368bad17722e8c5da868f0196089c101838f2a4d031e02a810f023e03fc31f806d07b60e0c07e8489018e04040818243036e4a2c3c895071e1a231408b95b907320c7c0308f391dd23bea063c0fd018d04065dc8ba3176a089c404838f1b4e248c3cb8b310d9a2eba02ac0fd00aa1184087811f0706040407f86930c7e01b424b810311d2425408a81830222090c0db925103ea01fc5414115823e0e0c0368145042e032c6124111821e047c1c1810100da426c25f810101fa043c07f86930c7e30940c58c4680ab043c08080fd00aa205407f86930bba01b43538bad17722ed43478c270f322cc4107867b0a2619140884101821e047c07f80550c7e03f434985dd0202040ca2980c704861e4429f88332371031e087811f00aa0e0c063827a82070e0cad58785170a2d62080c0ff00aa03f440a810f0d2617740368bb9176a0454234896b041e239c8c5878d175d03f60d28055889e040407f81b100aa043c07f86930c7e01b407e8c2304fa062c62240fd80aa043c07e8103151a09e454d4103839e1184348810f01fe45f42088c25092a032c1bc8102839f043c03680ff175a2ee4065880303a625aa07ec69100aa043c07e8a8d0a722a5a07ec10f00da015407f81010d2603f420886a70bba06b4361848308c201b420f966720b103f634888f3175901562938101021e047c07f863f00da03f41ed805504861e4487f95070b160e0c24b88e711d224340e7919d188a30543a98c30839f1e045e54055821e0de403680fd07b6015424b88e9039e2a645e38bcc839f03fc169810f01fe10440d7849b11d223ac8ce91d523f234345e040fd820203fc07e81b18d12216207ec0ff00da043c08f810100aa2164107881b09060e0c9e4909b083e4f0c6b18455063e405c7d983d7201d015608780ff00da2edc02a8945174501560368bb70d22040408780ff041e2ed402a80fd17721a2453840fd86f21a4c2ee86a700aa2ee440d867b2316144c5d780fd0f36167c4ae856b0ece245444792a1026e2eac06084b30b8a156a080c10f036204040e7838f2b5608ec5ab4101820206c408781cf823e1e12080c10f071e06c4ad58b5706ea06c4087838f2b5604045ac89a101fe18fc0e789d71f2e1a4c2ee86a71036276c47388ed121a222c4b082190b7608a452d928321ba4524426917684332d3c07e879b1a66171410c41cf821e06c40e78385071e1134ad5823b8d2214e45a441cf870a0e3c07f811f049243fc2938015063a56ac4cf89a314c610445fb41b1821e045603694ef1661043e087811514ae01b45158b8514a5045608a81a590ae03fa087c115021e03fc349863f0bba01b48f08e452bb609140078857039e06dca4490a30306065c2c281a50362311c4708bca836301b40d888070475073e08a80ff021e215c34995db1c8a47841118289039e311c6108c2f18261fcc3ce87a30c01073e08a80ff021e215c8f086931c8a576c111828913b6239c4868b85184a30cc0e78c16851301b407f8bb5175a2ebc5d58bb9220611a42078419121e16241c990950cba54845bf4287952e311cb088bca84772f0c5e28bc125be2f3a0d8c459044e2f3a0d2cbb5175a2ebc5d58bb90d422e8a08ac859021e04540d880ff14aa1a240d241b191fe216208ac10f022a295407f86930bba01b451589ff22fa295c2308411092a23a48ce8a2f1036043c107848314a6182c524918b11b21a4c31892871001045607f86930bba1a9c8f08e452bb609143c8858b10b204540d681b11796311454b919d11d257da0d8c9db11ce23a448681b1184630c460a81cf8f3616320d8c69101fe18fc84a890722d646740e78bc2835b083c11d411581fe18fc0368bb5176e2eb45d7837b0f3606b2087c0ff03620a2408a940f050e) (ReplayFast.packedGroup 6 0x8fa2c3cb65002a2af22c2c5b11809119600384648b07018453344ed85b6105c53e40d38e361bd439993a10d95029e053812101a507b60f681db0c5d0df61be84ec8a6f587c20f45358d5a59c206dd277047d035e021804b0abd000e06b800301b51456012807a89db283c1bc8ae6897f1d7c190c3212699128627e912c88fb14ac01b444d889a11ee2d48c0688cb1b3c1454453806204c4296933701b5113622685a71485034e377853101a5113652385ad147910e638692dc886f033458143ff8af231ba1bbcb7516c60ddc5fc439d860e0e721fcc3f915aa11b456343f988b61184562437d86fa0dec50343d78b4629121b7c68d2b21085e3f58464835f0054347869117c904d689d8d5f06123d8a065c0051cf1015632381b721d9013602680cb00aa12fc183818d094204d400a844b2cf62cf423e8bfc826b0c1c22a818d038e005409a824914762cf406481ff0356085c44c889d21e6475499a8dd317da27f45ed4135860e1154225818d038e005490b80f71476032410b889d113e247444581af07fa06c42538bfd019200541c4876f0f0604d42d88bed00d616fc5ed41af841e205434b86a7060e1fdc419863f041e11fc9de933d088d0156065804d097e128435181c7083e427402a830708aa1a5c0c68015174e2ff40d787f306de2cf4aed884917b614d43d38bed0c7a11e4695886c86df11ec21c4213862a432a02ac18d038e005484e841f109601540cf8e9f14760e245fe4055860e01542258455102a18fc35383d71c0e11042264117a38e3292081c64323ce37240c240cf8b7a1464a9d918a809b12fc25080cb02061f9c34b8015009a033c1b783fd0922191c08b9235048e2ff45ed8be30d8a06543b885a30d0e170c28a8bec822f159c0ff8015032a087c44c889f111624244b08bfd14762f8c1c487710a6e084c6cb85ab27f22f6ca3e8bec819f1a5c00a811707f22e2c91a8bfd17c62f6c5f687710d1e033c2d18515120a440a1fcc30700aa18fc34b81ff0d4e005453d8a770ee21a3c067821d113251045398815245618fc34b8833106a4ef471481379bca0f0470b4117822e04dc2b3830701e2015422582d3906620d46e38dd914ca0f0421d8dce826f159c18380f100aa005409b8a3314721dc4419883522da38a46f281e1078e388209bc567026e20cc8b6818307f2085a09bc1ff002a0ffa08bc3070446005453d824913ea29dc3b88835022d01363f38015009a04dc24883fd0d2e07fc1698647002a541c362858b147613b42298bec85a71a7c21b404d802a013409bd40f14f901363f38491060e015400a844b106a28ec064863f0d4e0c1c40a83d707f600540268583042e2264879890d1c1a2fb2026c0c907f6205416981ff0d4e00540268beb01f616642c28899113e4ba44458513026e1fdc2208dda8b0b032410b85838306161a1fdc697106a0fea26dc17b0441040e00a8b3d0196128424885850fce136c08181b7232a1a5c32386c50d4e0c1c225882b2cf6596c10790a3029e050c2b2c5652122011ca4f912682070c1c07885670d2e191c3628307089620ac41a8c552c3210d41cc8583020600a4633830d18e5159e00a85668b0b1f9c26d8015167a503c3239507002a28ec0648583860e0054225883518aa586421a8a21073214d43a68e271c220c3470045678192033c5194565860e112c41a8c55086a33ca26dc24309b5114e0ff80fb0ede221c44492e9212a193ca8b42c9860e114a065c0cb059215942504439835607fc4b184390ca242ea23ec1ab08fa593c32889628acb063423e801512c623c432888af131221143cc8bfc895300545ff449f9c5e06d4af2446f93f2350c14543f987f22262164c4bf019621642508697002a1244323846f09520b245f98195086e1b145fe8a3b281e127a164c697002a0b2451d8bbd17c648d45c58bfd17b62fb429dd10323f611d2254c4ed03fe005479a8bbc893f2f8c91a85c317b6175c5f6446f904224921ffc3ff17c110de1238504809b27045ec804d032e22ea1ffd22f234e2262164c015281e28ea12bc437087a0ffa11bc695066e0cd41fd420b821e07e2065c49f10b212fc26d82c9002a2e0c2378407002a2e0c22480cb038e067c34b818d002a0ff410588492bb61e9c25084ed0a6a2fb429d8bda84171a2c0c6801509422ef451d8bfd0406202410d91a31132227403580712312475448e8bdb11ae06c430884a7108216fca1a40cb802a2e0c0e3842308921a5c35381c7002a20d4419882b289a20048b684a704161fdc289823714762ef45fe820301962f8c8e3853f17b632942b285b104ae36bc1e08d94846f070c12295db23c20e4c3c88237229a12a2164c01505922e0a29ac7990f3a2faa164c015167a112423782c9002a2ff4600853507f914ee48c85971d8617245f14535802a2ef4101921524610b2600a8c01177a080c00a89c7038e46ac0e186970d4e20cc4158bfd289a20048b682c9094e0124009801704161ba43fb85130a762f8c0658a3b1092181c5f640cb8d1e032c91785ab0a69159600a855580e22f6a29dd50125750b2631f85dd0d4e0b22237c449094214e42378015174d14e600a8bbc8a1f18dc48d4505802a28ea24fc859097e124400a8b3d0c8e1a5c4108529002a090c3628449094214141fe868b09da2ef41018473093e06544c08bed212a)) (q (ReplayFast.packedGroup 6 0x1c65f996350fc6065441189791142248410f85eb0bda03045ed852d0b96421419b816e809f1abc0268857089e081c05b804f083e108c5ff8a3b090218444e589c714fa11440c6850f07fa03f43e98c4f112a072c0388bdb21fe12cc45d82490b7e1b5c046404f8d5e013442b820717fe081c51d86af009a215c22780b7040e1a443448647057e215c3538611139627144e489c7167a07fc4bb8be30d2a031c36181dd03c215542ee818b0caa45b419c88bb113225bc3e987ff215a1f243fa8bdb0436087488f88232c3e16c40c98187018620143b4822909c22fb46d9804f00c603ec4348e5b0e36390a2aac1ff17e658d43f185b912d2065476288a70c0a531c6ad40c78d2a1a2459e81ff138e272c34886470d4e43fc5ed90a707fa195482588990436060c8b6842d23ea52743ff84bd018e38ea258d6350fc6067c75d40b789621abc0268857089e0afc1038a3b17fe184453e84510a1e0ff42ee863f0aaa1b0c12485c9041e120c5ed8a5b09661a1c8e388bb0a1244dc39c862b0f964ac405b81d28aab359487f855489631abc0268857089e081c34482bf10ae28ec5ff8611167a1a440ff897717c6069c36181b517e658d43f184b10b72368c8338605114e531a0dac6950d122cf40ff8bff0d22271c4e586470d4e062c32a88990436060c8b6842d03ee52743ff8711037206d406380208cab062c2ee8689167a271c4e5864721e646f45d394e7139e1e4c114962717d9069e0ff864703e207e4a838183034e2ec45f6418f835607fc345818f2362235a2e4c5b100e23672228cbe315d225dc51d43aba9e603f2103c60f08a20eac103882110b200544cb899515621724a078a5f0356113c15f8415229e2c64326c2b70c9a2c422e4c4510c1e081c3308015160a1144558860f0756081c2e484150826297cb198abe8b9300541a78a5f2c662afc1c6876d002a119c916921b11ce1f644868b19263e2e2c58844518756081c41088590c1e09144248821002a2c4432d85c91b7e43fc2288af901ce165c267816f02ce0db41c980f70f36195455f465b802a2084582844f0647212400a8b11048a120c9a280f706450eae103882110b2196c1d5860f104208da343c5c52a2108de15f8455089e00545088ab1046e2b3c2049196846f0e3c34a80150d4e539c3c994f711ce589c5888519046e119c8e0960524f10eae103882110b2196c132860e811b177410786950d4e1fec8c194e7242e070c36090df0eb644446e683a907560232132c821089e083c34482bf08aa1a5400a86a71422297c1c784150936239c474890d0e76099458c85dd0cf6296c2898b110b3e19a420f93c320320c7c0e94669a9ce485c3c992948cb7081c27bc821089e216427b860f0cb6198600a8b0515622b3c346876d08c606cc20494c28cb7539c3c9801514222c141c785ab12aa257c8b5853b1f8a51ca27bc821089e216434484f72136107c307801514222c141c785ab0eda406472e947089ef2084227820f10b21a2415f80150d4e460ca7392170d861af427b85dd163e067c41087e314222c1452f8b190b561f640c88ec48c9f005452f464daa7a36a4ab64569802a0e341c78a028acb45ac29d8564869f06ac1bd868d08ce0d3c32e88ac86df28242b4836e8bb300545848a5d141224f41c7931d1591159600a836f28e61f6458d453b8eda45ac5d08533920e45ac29940bd888602f21b7c76d06dd081e00a820710ae2c8c10388370bb2191c29d82430d8a4bac92881b710561a9c307864d281e46543278449041e58642948747029e1592327c64704864bac32692351092503c00a8adb16222c1466c8af90f46459a326c0150c9a24f4234464d880e005456d8a1108be0e3c249924911cd14ee00a853b1562081c224852910ae20dc2ec8647002a1934a078247246a2c14362861116462be43b885c3070e1984588464d840e215c00a8b23002a18dc508453b840e215c41b85d9002a2ac432380150c1e1934a078247246a2c143628adb16462be42e1853b1621193600a8e6915ba521450a4603970a2b422ecc01514be081c419882b106e215c3088b2309562ac42ec8449040a11feb3d8469970a2b3a102c611002a2b0c1c38415041e1a9c508947711ce2e14567921708fe03dc1028b1107321e6423490271a06451a2ecc01516462b6c00dc80900361842255c01508d610543278b6f16321974326916c840f005459042058b3e578a0e8c46b035600544cd899928ea36ac24a86030fda1fc4329865b0cba081410388e711d223ac2ec90f32af247b448391d52b1e2c4c3c9879503a203dc0288027218655fc4348afb09562c1a330d10310e24f1a32bc5dd10364ef49a1821119ee13dc18f832902d1193e235841503222dbc32e85d88c8b19146a2464d83061762322d24f1b0d18de8d388e712d518d60268ae88c63005457c423b805608ea312d0af049518465fe860f802a2c7a306d61f0495182e1fe8b168c132fec00a8b1c894b05f41d744a3837a55da100c4a3094a0802262c01517d1016600583ae807f140c01f8745098a0164b1846078c4607da300c2c10c01018609f80608c031c244ad406180c208c4a574301860e0c022fec7790d921df2193c0b1064e4d621ffc71d07fd17de50785d7802a28e22d4c87f10e9145602985148b2709bc88786d1248516361268589836e) (ReplayFast.packedGroup 6 0x37aa0c3c59b0f3621aa09dc01b17f504e61bc8a0c8257006c42f41178b362c42078c01b187d03ae20f909b1979030e22e9656816f18a430d92ae815f485c8c040a384122b52049c4a91641015638e8382809f405c82e87b920b5006e308804f002a024c02a80a310ae2ac4591801b08fe2b6a051c055009e00540498859036a2ac422780151b7e0c8c5824055809e0054049805501462164415883714be2ac4591801b15b6112410240a3809e005404981b51562099427b404f95d2013c35780ae809f2ba4410809300aa013c357804d089e29f459e80a3048a59ec84d80c3016d028e53e818d0d2220840358451031e468c8a281cb0cba0ff444a916b189e447c3e98116812703ac0d580930146215c00a804f00d606d4227841524da2c64078812b069e2c12095c2bf002a265c4ca864c81e3024c00a80a3036a215c111823709ed03ae049801500aa297a051c093002a015432780a301d620cc2558b2281d70054592841503a1028e410885881271abc0c58055009e2ba4075822300d607fc3488a7d0356063449f91a3113a105c8ea8b67039a18f4875809b0492061a02ac12b014606e442b8837106a208404980150c8e013c4ca899716462ac458282430d8a4814508805515b6112429480f1073252a202ac015132a265c32382430d8a4814508838f036e2c1422f813926524fac57c84731302262439d91fd0926101c2098055157e060c01d808926e600840cb8b1882730054508838f1622173c3c6809d11ce491c55f412b814606e442b88371042024c00a8647009e01ac5918b0508d604ac56d84490a520e1c09c8a11012e02641238abf0e9217cc57c86c504c61cc40b08f7682730e1c2d580cd092e223409d412b802a191c0ed8b1102562844123813883b7005411584751422261404c891122062be2051c1b910ae20dc04980a3281e00543238b2314222ac4121950721fe1b145888af90b16133c0ed8adb230611a20edc80908be378a051d40f0372215c41b882b106a024c00a804f16462844115838f1622248c2dd8adb0892028a0dcc093002a013c0dc80970132503c42c81b5160a2afc57c876d071a168c39887c712be14ec80585328373113c04980150372076c27b81b483b700540ed820703ba07e2103c015164a2acc12191830c0507761c78015040e2ad458482431026460c0ee845715a623a49ef4207838e084400a8207154d08462ec82078f1607744c041db802a076c50981f986de28520edc01503b618dc59241db83b623a400a81dd0c6e2c220eec5ab0ac9076e1c794f68373113c04988590d1208da049c6af0316024c027844f15d2091ca078099012e191c357804d0d121d245b38bdb17c62cf42d1873103721a4c35d96350fc642020dccb6717b61cc45f185a30d8a170ca8c8bec81271abc049818b90ae18d2049c0eb08a203ac22786470d5e024c12186892306541c87f804d158e2b8456f8a0715da349423c40eb8d5e2bac057c18b0099024e227804f15d21a5432386af009a0afc4e589c714762cf40ff80af0d86076c0ef80930bba435c9df842d0db61fd486f822900b9024e4e389cb2c6a1f8c5f98d7f032a2f6c64c8ec50126022c2cf914923162fb2057c1ff0d2a191c03590ff0d8a2f6c2c590a717e619549a040a3a5821a9c28c83fb0aae06fc07580af0c2e028a0dac857164106be2ab83410ab1069e59c80151555064e5168015140903f650b80151401023659b80151549013e1038ae90d5e013c42b804c809f03f404682450d7a1b043618193009e081c42c844f17fe06bc59e81c70d4e07fc22a909b034e539c24086570fa612bc9b18822835f167440d81c7167a069c9e682b72136539c24083aa834f0ff4b1a8828811b064c07e804f040e069c42b81c717fe1a4422a8bfd0a1e0ff434995230f2254142578be30b16170c3c490eb180602345f6419381fa013c10381a710ae064c2038a7d0c8e4c4c2278455139606b440d81f10c8e07e40bb81b90c461a9c1c981af09821a4c0cc83dd1736452487241af83e2191c24f81f8835b2e9c2058b66834f1abc0264193848e29f207ec0fd040e2ba207ec0fd009e081c357804d10ae113c0c7c20f0d120afc3538bff0c2229f484d84510386485c3fd850f0d2a1c2c86f83fc8317215c5ff40fd840e2ba410386af009a215c5ff804f040e03f40e3824917fa2cf40c3ca3b035607fc0e38451127e063487f889d1dea43aa07ec207030e03f459e4187840e28ea07ec20717fa1abc0268857089e0afc0278407040e03f412481ff25f62f8c0da83fd2472429c2dc860517b6229c112933501ee43145f640fd880e03f208ac1ff166503f63488a7d0c222cf451d8977034e2f8a07dc3ed1e4a0f2c76740c78da24eba038cd6525123742027c20715d2081c357804d10ae2ffc10386af009a215c0278071089e115415f8a7d016e18fc34980c30d86091459e843f03fe12ec31e893f08ae2f6c44c88a321e625ec94d80f7018e2f8c2578115104603043e9816926864ef418f8211088d031e07384b30ab60cdc0b440c38d26177435395232a0a06b45ed8b6b167902de53e818d17e612c40c7841f2cf62cf2038c247089e1abc026868917fe503c0d784550c222f8c2578b3d03fe01c4349950517161e445ed8c030f122fb42c5808d899e35ac7a3873109d22d9c51283931271))) (q (q (ReplayFast.packedGroup 6 0x1f74418947b0dd60bf43b241c19c5a1214888894680c702242ee8643139e1fec35581bb049213846d980630382485c2428ce5047a1b1c0f08257a22a17ea0e0c7fb0c861aac2ee80890d36095ca738481038249fa12bc5dd0c86273c04484e100221aac3fd824923ca203c34d82150fee453493f82570a4a0fcc2ee8643139e022427080110d56203c3fd8249042a1fdc8a6869b24fe095c292885508ae018c86688570c221f743e885fb030a0f840c1853f0a8a4c4c126816906da11d400a849711de46dc3188d91163902365568d910119095e355880f0c86177434d87551066099207cc7fb0376022421f86ab0c8603e424082568863116c56c440f84222ef21b5c01514210a1600a89948507269c00a89928113177432181bb08a202241b5839b050902261b58285037611a436d841b09121ff41418401003610c4044843f081e52b4aa5885c88d3106c141801b19ca2172218c41b0c86538c98994ad00be485c1264397a30645c21b5c1bb0c860e5c20d828306d627521cbc69b050a1b3c21f86430bba20cc2fd8185032e454c2188449072d10c60c1883500360db40dd84310ffa1b7c36e86db295a11bc2038cdb10ba18bc363848509be115c01084690b1611cc23acb3d15d22a4c5fd4473802a124c47791b7163a501457c446f8ffa1e7c9c38d4288d3037c1f4c51d150d0dae3fe86db0806100421994ac850f2c9c00a8a9c850b190c2ee81bb0ffa1b7c36e86cf087e1a6c234841b07ba0a1426b862f09be20cc2fd8185032e454c010851d0dbe1b7434d85dd105620d4059867b229202ec1a1844a850b20cc34d846908360f7421f85fb22c2065c0f288350e2e0f4c1428c9f1942313465d8ca70dfe0a1a1b3c32926990a1636f86dd0e4e0a141f483e300420dac2378d0106cd11be337866d0686111c22544698ffa1b7c36e843f0376190c34d85dd08d21ca4393828505061c8c35686ab07ba333441985fb032e008441a846f06d702c4056836a88df11cc224848b08dd11ce2258a2716b511a63fe81bb08061b6c2008433295a10e20d8c1b1205a40d43d69036836306c43db87b1207106c60d8902e88bf41f43da87bb210d11563d987bd2105114666d84d6889b539c42e443f833210e641985fa85ef003c0264257ab62207440a85dd28d6095c31784030fee019c01085210a460bdc270442d88262afa011c0231ce110ae1e08ed08843177434c80e52a05102e12187a482371c2408d43fb836e4c321ebc69903090d3e1a7844d14820f5c52743dd8c86436c9e8949303090f66508800f14a10d3e23d834f181e169460e40ff830603fa1e6cce529ce342490b405980b23bda1dac63b16390e1636983b286cb0d9477142f1a3ae3632154cb1f0b4e2c1213bc59b0b66282a11bcecf07763b4210fd5430d69008e1e38e66801f003c10f95550d5e008cb12856f01ee0054342912f08922e0c0648bfd0b6649d210fd555001e008cb128504831f065497c4145836e09043334023804614e2047c5a70b3626f49538bdc8047080c0078685002a008c51d8bfd257e24dc84a916b046e46cc6b48bf303062f8c32191cb0fa649cc4198092806f1d3c1154023801e06dc3428015048246548979555101e271c4e58bfd00462e9c0a28407083a0a440c78bdb249619240c183ab17da00dc5f985dd0552023c1c2884f0a6900de31983a108da166c3598935126e480446f890d11a61cec1ec842b079a17a41ad82f1290200da0c7c00f012e0e8423682410d0a005435885ad126a24ec90088df121a25841ec91ef085609dc1ae835b068a196417887c50ad62e0c3968bed072604348c282e6828b11b400a89cb138e003c0db8241232a080c342867d12e62f6c0c78bf30d62065449a893725f2237c48690950e762f8c8f7821f0bd2196406084a7122e1cbc5f64023801e00544e589c5138e09040db8685090a4b4411e923f05521e4c07b810d00462fcc5f68633032a166c3598935126e243439d940b0ada4a349bc85e90a2e133c2688144875704342b1438d8e921924ab94323800e004c19141b18f5640c2007c00f213612440c680150361003e357800f049e0054248918307190e668579170846f0654677400f802a003c84d8491031a06c69c78ba6801f555415f86ad002a070c24287fb25a255241cc820f242e0414086800f1c6a12448f18935121a06c489787f70a26595439e8bd30cd22fb20d8d555057e4b443c98399002a485c07b810d0922478c49b873b126a24348c1813f029a0ff437381b12c6a2fb4253823717fa2f8ca058513125d0e6600a8491071b13245de43798d3a2a4430f918a81a70a64069436f852213b2100c20127710d3e08f858486830714aaf43398036367a134c31904d108a61b68228866f154c21c43238dc6066a15bc0111c550996368866484c70db490f4085810a496a032c48d00c909262f18982848f0a944294245807641fa0fdc81f03f5090e15583b4846f1a04210422b8a621be2114c27713d907e623581f8844b001479b421d843a425449b91e314f9076e31981da83bb11ac0ee421b974a00545664211802a2b6a103c551074d081659d8015155907e624b81dd91ce259c87991890ca61944a1f41db8cfe4c6a0e8c015039b006c58e41cbab7a2c120dccea52056179c81d41b588ee2b1a0c7c6332835062e6fa8e0906b2) (ReplayFast.packedGroup 6 0x217211ed2d1090a06dc1208b95273608f40868b8922e2363c20d8a3e89db192404c91f489d740cc75183cb1ee913861fe8b1889bf054c91344d9a7da003c9f44437886e3d7c7b683bd1ec1135e187843e855f4e6c45583ae826f0abc09b42498ebe1232035c24900d51086124842087f709241fd44d384924f62067c249019d1346124853481b7092406d44cf8492163a266c249173513161248dca810b092404244c184924eaa25ec24924ed043e124810e8977092471d44b7849241da258c249213d12be124944e8957092440844a98492501a253c249247d127e1248510892f092499d4493849247fa248c249128d123612486ea80430924010447f955e2a9c2d18aa484174fcc76c83bd1d610396124815301ca082a23dc19b033e01247e14479890e11c45be447790aa15c43e7417597a62f5c5f4859717f1008e0118477078a05d223bcf3107963b4211bc477122608da23bce6f1ce20ee4733446f8496008c2a48f5707960f147984023804639ea0c7c01b002a11bc5b18b61031e2d7a237c01b002a11bc5b142db85b62d9a239ca312b5e28da237c015135644045934469830a426a22ac451199234b41e08d1088a3114487a8cd288a30ee41e38d1a88934e6c8c183b303a510fe21f8e230782385221fc3b9078e386221ccd0724aa323221bc4371ffa0ee47f84437878e0f047f5442f9bba10a4186831318f10a162178e59050a179c7ae442f861a0c4c70544299d3637da213c4271bb90f7e1ef842920860f0c836442987be0f241dd9054884f0fcc1de903b1c520c2c80643f3a026385c1858fee87bf3b1c75783bd1d710f7621d8a6486d30f249f94365878e0f2c75c4323864639f2196c3151ed90c8e74383131b690c567d283131bcd0bf665f8cd1061a330a158ccc1216a3182157c315063640ec1e09012826f0abc09b83c1062e3812157ce29062e384a109cc7704c63dc41098e2307823782151cf831f460ef47c84299a2e647ca064d691019210da14bcfa9063237a2142cfe11bf90a0e01d957084fb06ec202426589e2560212fc285138d096e224808c84af1b3c9e5410b89ba042ca2e4011849200441914249932e00544e54235826a3ac41e193f283fb3dbc7bd83c31cfd070671883651e19051619692448173118c9af408988b20e8424a88e711de237c8db80890d6902962789092812b07742358494811f19fc1b4408d89d62b0a044c6530ca210ba039d2c1096d01ae1208145046a48fa031c8e711de24348db911880bb0db422a845e803b0a8c05240198ff606ec044805d28b6552420d8457090212144ca801b0d56203c00e8019042a1fdc289828304b2096c12f8015136626744df82030d4a1a1403194bb00d601cc9ff8c9b1d9210a432f835b115e0252039c1e1087101ae03593ff03d635ea035c6850d4a080c1df842909a6177c6a640638506097412c825b04be1a6c355806300e652ec035407385620a6477081eb1aed01ae7f68f011f5a0efc0f081eb052e354a031c6430bba3b2c7a881e103d617e46b78427054a3da202ec06b09021214046805d2bce10e202ec08d00d6214424287fb0376018c9ea864323ca022442b86110d56177493480b5017601cc8e3805d011e09349b5862d07364ec202ec5dd0c86273c031869b23ca022404680bb00d6214405a926900e6061427986ab0ff606ec27a848510ae184402e824d26d63d0c79f839b0f663c4202ec5dd0c86273c031869b23ca022404680bb00d6214405a926900e6061427987fb03764f5402e86ab09ea17ec240816902ce078405c879f0726112a05cc69b07de0702046c06b10a2121424087fb0376018c9ea84b90c86479404488570c22203c21f869b0bba273c35587f7229a02348aa92690a3a02e429180730dd606143e884f500ba13cc1f083ef262609340b4808f038307041c991d305d107061ee8e491e923d9c7fb83c7200d023e04781a90b22131458641a997be0054580408f8b36023c2d38181802a2bf2046c0890d3606ec3218197030217e41f0805d03ed01ae3fd86ab00c613640dd93d523ca0224407843f0d36177495b83df0ff6018c0dd93d5101e4adc044869b0d561e9412181a880c7190c8f28857101e10fc34d85dd139e1aac0dd806309ba552c0e0806b10a215d42bd867b035202340bf8256811b1aac2ee880f0d3619ec0cb95e724d24454a5681850da602348a941a98ff61aac0dd86430bba06a2046c69b106a1572035c063037647942ee8643139e10fc044885709ba0704124880f0d361aac21c8197004209f493485210cf602ec03981850b6e1a6c8f2808900c606ec2ee8643139e10fc3fd885709ba07041248439032e008493486ab101e148433d80bb00e6061425381fd04fa162c0c1885508ae0abc30884cd04ca1b4c3e8915307c216f4126898726260db40358475002a125c47588ef120646dc04688ad0c0a1ae42778af484cb10fc2ee8643139e018c26e954b23ca02240dd87fb10ae07041248439032e008493486ab101e1a6c290867b017601cc2258265030a09f40c1885508ae1baca5684bd0e2a17541a1836d07261e7c23a84070ff6215c407885508ae184400a849311de46dc57c8b0528ce2c72039c7df0fba20c403986ea849310fc2ee8643139e1374aa5880f01121a6c8f285810aee15f47ea9407016a570c2fd8c65250a)) (q (ReplayFast.packedGroup 6 0x6c0ee81f902a616440e641f9a91e166c5ee41dd987e523c5f041db803605d404981db187e2d0c2ca8b4c83b7006c0ed81cd0b2e2d020edc5ad0b362cfa0e6c01b1696024c5f4415380362d1c0498bde822f327464083bf195104462ba86d106cd02e608b825f066a112c3f385a32d0e1a7400283270162110421a843b0172137c088946309760d9c0fd939d19060fb4655411185860cd4225843b086a110405887e72d0e1a7420f811106421014311862703f5045e19a801b02a6112c00284bf064210d436885750172045c00d844d083d045e98084ee81730cd400282370876167204acff920d20c4c70f4093822e08240e884250896113c04a8093017200648e08611002a3bb4966867f1582578204ac0151646045c212844f0446122c04981d108ba1c0404a81f911c6162c203836d073e0ee41de83bb2422422ca508833084a112c111801b1e763afc7ce8d37049a092c0ea81df067618bc10b81688367005421640cb8792032a08bc015022e07320d5d5930801045e00a81b3035606cc04982110172006c42f825b0032005455f8117163106ce05c80930422005400d841b0366217c12d80f90c222c641c3846703b506ce0d98211002a2c8c590846b03ba561c12d41b38036130a0d5cabf0826083208bd0a1231e0dfa049c093002a2b3a05cc1d10c9e119c31d81ab082a4db2049c01500362c7408b84090366118c00a809304b6487456d4093881206cc231801501261a0c24a936f232602e4477863916321f4c8db8af90d6e471c154420d802a02545914117802a2c7c10681d108120054a8a811726de239c477863921e646dc31895510d6e03dc86282a8841b10240d9846329f1045e0e88409002a545447791b7022e1ada0c3c37b285904261bd818681af1bbc38d82a50e6901a65dd801515ad013e02785550fcd013e1978069225e013c13380e700d2003c22f811f04b2149c410869d041a13dc5c4825b0472129c1928241109a20cc1bb81c306f20b5c15e80d7080a45c4857814d081610c408487bb0f72400c1a28fd088630424218834d1fa510c63de834d1fad102e2188ae686f3070c356848908164b5a06bc25904ce129c0e1808507a62e24148811f0d5a0b5c15e840522e2090c85787a5029a1c5c1bc80d7204a3ffc1a28fcc81af17f423680d7204111b63dd87b920e10de64a98959220a446c0018d4719f237ba1bbc3f92136107c82f905d1c363fcc37b8751000644743bd423990a2117a027c45f10a20ddc106825b09ee1a740738069001e371486d855f0ab619dc027823f029a08e2027c1b70386108c84d83f9009e2c7a1bbc379089d0d0631d8a5e86070c0c10780da80d3006c034885e8213023408487b71f723f941ac9022821340847db83591fc502368128fbb06b23f9a034c20d0d3a006c22f82590d5a214441a855501ce0cbc1928069011a157c2ad86710cee053493f84a725b249ac3938376811b01a408281090aaa0cbc12d883508be2144106869d003630fc12c86ad0096129c010822d029a178c93f871d17f60dec04688f92041035e3db9022811b005422d8ad680d31554192832f04b6039c41a883308be2144106869d003630fc12c90af0be617a404680d70abe184c24f8021097a436c894811b0482057c9a1861900d20d0415e821b2136013c230846d177517a612c86ad0ce219dc93f823f01b61c9c0db81c306ef099c84d841f06ee1dcc7ef4555906a117c428820d17121a7415f86ad08962bfc1078555215e485c95883b30c46074c2dec1fb0b5515562aa8449027e277a1bcc45f1b7e217a106c5190b7a4e7c22f869d101e0de410685e88bf317e4586859715e917e62d6859b15e1117e00d885c87e7396481d83131c250a167ee83f3062638120d8c285037101760d8805d0f72117a255c6d90a3612aa2f9c0df041a56222f6c0150bd7003c5fd45e98d5a35b412c8021098a012c2ac44f38de613a4123416b82d650940b44417882e2d92078d55501e10c1e18384f289bf0c1c26f45df860e4fda046c7130119081e1838206835f06bc0464593860e164a2ecc3071255173e18389a882070c1c08145cb860e474a2e4c30725791336266808c8b870c1c94e45bf860e4902079c30701e516ee183962c8b730c1c65145b7860e56522d8c30726b10bfe18382fe8b570c1c67145a5860e3e6a0dfc307037d09ee13d808c8b470c1c889459d860e50c2135c30704d50206040808c87030c1c1c04111860e04422c7c3072aa5161618391248b030c1c3ac43b7860e0eda1d3c307074d15f6183962a8aef0c1c8984575860e43f22b6c307267915ae18393808acb4ae404644b7896e02322b1c307284d155618392ac8aa30c1c87d453b860e4c5a29cc307151514d618393828a670c1c725452d860e4632294c30722c9148e18387468a430c1c883451d860e43da28bc3072271144e18387608a230c1c848433f867e0232199c3330119099e133808c84eb0c1c13a432f865e023219dc33b01190ca6194808c86630cc40464335866a0232074c0e90119143e1838d74864b0c94046431f863e023217dc2fb01190386070808c84df0c1c1374505860e443a181c30706050d0e1a1808c88970c1c22543938726023206ec0dd0119038e071808c89ef1e1c04640e781ce0232279d2bd22f6411c34c80b289e305049a244ef867a) (q (ReplayFast.packedGroup 6 0xce47c3875104aa1bdc399894b125a42cc3ea89290c1e270a00ec02f1f1600fc7c283391f0e101c01d84370ea203041a186f71d0200c402b8e3f00be0a8c297877712ae2534077801d1ae250647aa405f8036053c073405786723e1c1ad8f55283235c415c80a90242015c63e887310ea448449681d680af071c20a8379072628e2018c02f007e3e14203803b086e0ce406083431f0e006c3db82a30062149c10c8e3f06be44ac7bf4031803600bc19c803b080e10dc01f8f851f0e1edc151803101521d447c586f71d0201f402b403181820d0c01280311ae23e04040941909fe3d542e9857906b638fa02bc0a901e100fe19c80c100760d0c2038437005e3e1c00d8e8100ea00fc02f8f8901a602a402b8f81006203c606a811f01ce38fc090811881cf15e42e88d7880af1c1c27e886707260b7c2e98d710af2009471f812101a900fe203802f06723e1c03a803b086e02a406083431d020a8c02b80d301aa00940188d711f020b7c383803e81a7101c01783391f0e01d401d843701521d447c586f700fb21f4442912110de0be4069877a80af047c09781251ae23b3c71f82df00ae176a03ace810a4e14c4073405f86c60d7471f91431ea900ee01783391f0e3e2c00d84071d020c7c63b805f00763e2403e8f850c1e03c443788d100ea047c09681199d9e10146b840f18e9e3e2c37b8e810eee09a429380e78a5e3e0451482a280eb0e44148829b06ae3d5403a8e3e80fb0ce47c3874f0dee01f44a588e5125a23443ba882101ce123c7bf8435089d039e15a83911a0a0d541a8811f1c7e3dfc7aa951304623b3a01dc05f080e0c7c63b802f1f160ce47c386f700763e1415a80e70546183c5b282ed05ca2db44598e3f10a20d4c7bf40e78a5e04c40738391002a000c4408885129a21bc7ac40e7919e23344a6892d1eb100ee38e875f00be101c18f8c77005e0ce47c3825f00760a8c297860f01822f842ad8707091a205c078405f880e0c7c63b802f06723e1c3dd87af0f720a8c7c48f8500771d7c1ff8e3f06a644d47bf402f880e0f1c1dc814506720464073803b005e3fc418f8c770f761ebc3dc905120ae0fb43af83ff1ca20d4c89a904c805f101c205833902320ee41e3801b1d020bbc1a1802f1b3605840a3805e82c3394413c816120a2089c3d6829520ae50647e04279880a3c9202fc3b9078e0e6c16f82c508c60fb47e090570f6e0d6482889fb209900be054833902320ee41e3801b055a264445888b9224221bc17c8425005e04840978e511e4a414402f844f209a20841b084431d1100be054833902320ab44c888b122420be445b8879223600bc1dc83c70036034406a85270a6214bc8279051009249ec1f687ab20ae08647288c7d06be13248268851009900ee20380e70816051419c81190df60ee41e38e8108a209e480a831f086e02a41538e5108a600ec6cd82ad132222c445c912110de075e17c90b301a710948b4403b87720f1c01d82df058a0fb40698fc08077051c01d83b9078e526c0eb81e718523f0414a8a2288a70ee41e3801b08a5118e162835d1f81114e08f8453049e3c92229cf250ea2017c0ef904d1b360ab4097910b20a20d84221c5270432415a153c3c707720ce408c8279202a006c153811f0242110a153c2a70726161c184c41317f90a9e153841314710a9e054802f0df61b2c45b911b0bae034213cc02f0df60a9c36588b7223609e422985f1061200548a88e5088a7006c09684439e4a10146cd43098df60a9c36588b7223600bc00d85f1002a123c0018f25209a14bc150905084f31bec15386cb116e446c017811f0be2005400191511e4a14bc728814d20a1039e0a283b9078e101c7408335065231dc21b80e704f20d24728813f1e4909e663f83491ca1039e0a283390232101c1948437066a31dc15391d91d021bec1dc83c708a2097c29380e7089e208434e8e8912ae44241a48251282a39448278d9b00ae1514254882b0cf5039e00d83c70772039c13c832904b6074c42d4279849a3c920a2c3b9078e101c228845323b209e463b8317061241547f8814506561d5c221854684f30f1c1dc84071d02114c8ec83b71ca211443f3844b102a0ce408c83111fe220dc0588441039e12fc1d384df0cf6150c82b904f1b3609e4828445d8d3616fa229c3b9078e101c205831b06724152226c44d078e0ee468e444d99aa0ef4663440b887e102a218cd2f0782332a0ffc1ff0d0a438a216c15d02a20d0a215ccad19520eec640441783861292205cddf077a379a202c1df049d0fb61dc83c720a50f1627286f308a5019e03393ba83fb07f41e28e9d07823a9a1e2c3bf19890e5e0b9939b072e0eca0fcc01b08e6024c0fc8204831f063c1bf40fb81f6247c73d437f953a024c55b4379882e2a5a1bbc2ab08a90d9e798842b1e350366018908f0bce23f444280d9002a26ac5f743219e8a3ca41e38ed6858710f40bf83ae846f006c11b42a985523a147d183c91f210aa61548ec5078e3ada154c3c50796419a11cc7fb080908de0f0824a841b08347d18f8307863a12106c20d20a20efc7624223a0823e4410bc3c120cd084683a8f9907824122106c3c107963ab2104cae101262aa20fcc1f90b6616bc5a141f9943216b450d41818b4e166c0c081f883bb07745f4859f146d07762d9859b1469073688089aa82a7) (ReplayFast.packedGroup 6 0x37e2ee8087225231c462d819106e903668bd8331008617740439129017e15ac13f40bf8156006c13683eb0172034c8cd40ab81560b3c13640ab859e02ac197913307d6163c2c280bf01be03640a4c5e10bc6187c31086230c2a0a54b0e843307660f8c0148c6d06b2318a06fc5dd010e44a42f085e31a7209e462c827f1a7a0ecc1f184e919c20a945b440d9859e0cbc28280092bf21b441898301005102fe2c785e10bc645c41388279052a0c4c01440ab8a720cca04dcaff065d021e043804b0bba4bc433885e10bc6188c331801b15fe436c19d83390c26157427f812b04b645c40d1809b057a4344127842a8137026c2f185dd010e012c57f812b0346178412d917106760ce41928029033a006c38a87e504f2184442e87b91a7e214466f83591d79026e2f185dd010e012c57f812b0346178412d9171065e323467e83c31066343a043c0ab02aa01bc14d803d010e15ac41e80750117037c14c829718b60f2463a408784b202ac14d803d0c3e185416c8507064a021c0148339053a006c03784e30cea19cc33885e10bc61884311822b013609cc36782ad0116008405f80d903d60a8422383b310c606aa06cc01b06720362043c6750ce2178c0438149017e008204dc09d01360ab612780d8854f0ff455c8ae28537185430f850d0a1201bc0aa80ab09c6006c14d8325005245e4115827784b6217a115c3390bc2178c2279171104209dc13c82950ea208aa14dc7090c42188c13a85850b4a36f486883390896037c0d5909a8533037c64b83c91a810a5e3b3831901be32341e48d0e852b316c63a83c318d109e664b8d410786346213bcd3b19220f0c68a41558c3e18541f5850d0afa0cba06ccc5f196632c429880d88157187c30a8155015614320aac2770c3e185416c850702aa5a1c19d42778c3e185413b85c70b8a09e414a85df0aea1c24286809d049e045a14ac27904ee171412c86710bc2187c33186150abe20f429c803d0a1a125c3bf885e81b3177462f8cb11972320405480d884f309dc2e286710cc60cec2af84f710bd04e609c8ae484ef19c430f86630c2a155c2ac85090a0e158c19f416186e60582134c48308bd045e08b937504d1045e64e917b08961f9c08b8c8108760f2c0028cb9107232ca134c327000a32ca131d4a70a1218ac7c9425d881610fc6f042499efa331c008423d9bb2371c1e08dce844f4e6c269849e844b4e6458e420f841e09dc2cf8b0c843308947778359237d083e13b8a0c840f1414137800b070902468ca84a3098102160488085094d077e36884aa83af203c11e41cf890611220b0c02b09e5051e12083fa821704fc63f407d84ba01f2041c083021501ce6798342801b0024006800b00e504c63188bda825f2c2c2cc8af2825302cc2d8412782523c4471b81271acd049627b855a823334641dd8c96820300542048ace81e317ac57440ef8c36562a073c8330fcd037e63590d51a4d034e30a860681930e1c1c48030817b0c3414b834d1bf502c61268b2e8103083c225407d8e3a092203ac2d51075018622e85b880af0c1cb43403b849a3b7a018ca37001e281a017c015082a297a00ec44b00220ef4017801b006200748c1909a803b1f9c00d802f00220ef400e824f0076058c41a93f08077006c12787e7080e3a040cf8815005e00441de8031041e1fdc34d86d7003a114401d8835241a0c540a58f6d0aa210d49d980bc8077101c740851b106a0ef412f920d062a156c0a58f6d009210d4181403184963b7a00ec02f080e3a04228825f23b21f9c296844b0e72067cadb88150d3a471c1838b9d0842081c2a191b908d20a8c30d925903b5004601784071d020074008803100ae00ec0a88ece80af015c0188011003a00bc00d84071d02114414c920300c210d476785810c4a4382030c32b00c20b2202bc407005e004402b8e8080c31484417405783be3b3a018c02f002200c40ae8ece807f0dbc16d4031802200bc2038e811d9e006c20240118062101c0178011054635c400e8e810fce112c40a803f0d3a0ce418393e70ada157201fc01b080e5a1c205812f0ace283450485a7141d00c619c8031005e3b3c0ab801d0fce4f9c41b801d08961f9c40a845100c100c6203802f00220a8c6b8801d1f163a042288c77006200fc8ec80571d62073c3f3844b0d3a2054030c43500bf11042de405782020acc29385531f021bf401584e7095a23f443d914b1c7e09ac767403f880e0a64901858102d100c6203801d1d0200c401dc5c92d0e411c36b80b1238e0f5c19b8eb0806300740178339240500460178d71006238fc20384511d020074008840b024200ec01f83391f0e03242b38771141100fe01d801d1096101c2288e81003a0044017829924060cac2a0882f025500ee20384511d020074008802f0076480c00e88350fcd00ee0b18ece8023097c01d815b02b2004401f81cf02023ac201fc15b01be15342a1854f098a3ac40bc85130cf500ee2e49687208e1b5c2a583d680630074203803123b2050c29d4031880e00ec63b801d00621604131403b803a053c4254031880e00c40a7803b23b214ea01dc33927cd00c620382991d6247642a785c2803b101c00e840b005e101c1948437066a31dc1a28f5506920d1c71f8ecf00c23dfa00ec02f1f160ce47c38407007610dc01f8f85003a3e243d587190612))))) (q (q (q (ReplayFast.packedGroup 6 0x26490380a102c64774a568d3504c5073e0a081cf090e112c13e8189033a040414b839303410a5e3a4867d07350a2e1268366839f073c13ec2dd0839073e0a786d30e121c1414a9047086a10cc21b8141038e1c1c38181cf0256096c06f8cbd0622137c2e491d9076e056c7208f8f1ae60e5415141cf829e1b4c3848705052a477421a8433086e006c12481cf10b903960ab80e4839f1c242198705089a00441dc86cf10a23e9c147835d1eb5053e0a087070e0a006c3218fc310bd050638287090da6006c0a794d30282073c1458295033e09f4225848310b90a5680d83b11d010a2e0a0814f003609fe242885c839f073c0a74141829e05040e7c03f003621745a8909a8283534c0a787050e061c2436986d1039e1f9c22580811056050474084470dae0c020a0c44b003610ec0578cbd0282168c12791830765073ea69814f0e0a1c24369801b063e09f40cf8e8104fe02bc12d885b1e26073a13fc7050e121b4c00d8e81076245c47a09497228642ba13ec7070e0a1c24369801b03f2113c25c8fe929fa52b43a48393049e0d9a0fcc01b04ed053e38387050e061c24369801b04960a2ca7e8023033e1ce40fc827f06ce52b48af843b0866053cb0b827c84ff006c382870904960a2ca7e80230dae067c383870304fe0a543f3844b000a3f0c21a85510c3613ba14ac01b0e0a1c24125828b29fa008c39c819f2c2e1c1c38286d30036217c84d8fc304b652b4a53414f829e17442ea8573083109fe7a783c71db507e614587090e0a006c12594fd0642076c35481f904fe008c0cf85dd0dae1c1c38186d110ba217c01f82bf106e0e4c2d58d4b0a462992145c01b04961c1438486d30da2097c24b885f084612e40cf802284ff006c12587050e1253f401183670036092c38187090da605eca56915f2c3a299413b427d84fa3be4719835b1dcd09f613e83c71e0e38f41ad8ef284fb3b4c76483591d9509ce12f8c5d0356123431189f684e307dca7184a484db0054582420f861a3d9a0eec20f002a077212cc81708661f3a124c3c7077a0922129c25307920eec80a42539d4e0ef474e423b87e60f24115cdbb1d2506c66ee842718f20c347b58428835b06b470c83bb1c4506b61e483c31c29045e81d8ea50786404a05ec0e7000e02f46dd830d22b610cc1a38e2481b30b5c2c240cd87c60af410340bd81ce001c6ff8e591b720f0c1e48df71bba10cc066820707c602f2066c2bd0179001e1858319000d032600d815507f9031627480d8800f40340648e9915fe400437e858f0b6e40240628007077a3fbc0bd91bf008e2bfc6be81a303c63f0c3f340c595fe400403a80c51b15032657f90010dfa0f241e18ffb1fde01d46c580c50b0a081c80483d307c600d47d788f50e360a948828cf8818b0a4416b82bd059e40247d78fe709d21c6c06683730e6902c670183111c5102b642587e710661aac3f3844b102a006c05880ad049a466408b85bb0b6102b63f3844b102a02c4b43869d0d56015c00d856f010202b429d81b10b6201148fb81850c224fcc09a80c9079633047b9807b173a179c0628f748163006c0588081035a06c600d824f25b2107a0d6c7e70896006c058807315fe172c8fb861103c203240d884e0817702ec87341a18036103c9f68b1d159e0f64308845916e5067600d80f08313006c2f64155a2022fea099c00f002a2cf45d384711a9d04665b180151575037e40a8d291a4e3e54419883720da0d941e09043087605ec21e8cbd074e018411083d722b9017e21a843b00bd035e22b92b708e103163058a4d07fa167c58540a7835a104c2048b5c8137456c6e14095883a09f4211407b80365a1c3f3844b049a1764a294079997a02546ee807907d6191203cc0070136377465e802b09d201ec062831302663eac47e82bb10f6163c1378e970d9e218c723812100a2029c0c68078818b37b415d826f08ca141203dc007013600ac24e86ef197a094c38d8053018a4fbc1e9807b1bf21d441ac82f31c36147406f8e1480f7001c04d8053054a13a40158ddd026623f443d807b023e212a04dcddd197a035c189809b1fe9035e6ee8cbd01363872062c8c311ca22f447b84e90fde1dc406b40079bba32f47fd8e2104aa02a41f5809b0c8a41842748025093a1bcc003906d226614d414882bb1d723f1c0298119117a031447b818904750466029871b04aa4fbc1e982f50a2e410c06fc3a3074a21a2003c09b20c21bcc3e980df0b1e09bc2828eb907be1b3c0038035040e23d41e9910527de0a2c7e340df89d20a4415d8fc701b31c6c39b80cd89d2252c4a788f710f21fbc0668514817f0dac51d40ab8156177427040ab867217742f1956501be036405585dd010e44a42f085e30c42188c19780bf2c3a455c1d9802908060c4c15d8c7118b615dc2f38c7481bf177404391290bc201bc0d0827e81b302ac06c8d271a320cbc08c83bd0a6a350206cc0d901be0aec8918029065e163c89983130529037e2ee85e32aca0fac33886630bba021c89480d90abe0cbc05580d30c42188c20085dd010e44a42be80df1a4231ac6298c8f1a4614c427481911501037e06f840d033a0554634419d87760f5464441558bba021c8948d1518a2345c29884e91501037e2ee80872252037c0aa819107760dd468a41558bba021c8948c91192a312c29884e91751) (ReplayFast.packedGroup 6 0xce41ef83251d2a02a419782d901ce26c480f9063025a0354293852f09422732073c32f0786403c81f90db05820d1474740d9800603642be87e7089616dc13a857501ce20d400482391cd60f7c0d6831904a641ca11cc0e71bba02f411d422586d204d20d6c1ad1359088e226805a81df092c114403788fe024c5e88ae4800700dc11180ef0e0e1c1438480230006025600a809502cf032459e40038006059c0dd870901de1c1401b8e8104461b4c00d82f719ca121415f92b7042e3424116885f059a095c41b80d3173a11120b3c0370446005407787050e12006c0a1c0f1042500de11180ef000600dc38287030e121b4c00d822502ce092c0a1822986ce092476f83b9089a00420b3c1c305ee4b5c3fd8166844b088c001801b10ba217c00c815507f9088e0778003006e1c0c38486d300362ba40498ab10446089442e885f25ae0064a5684db087601ca112c22300062ba40498ab101de00dc38187090da6070c00d885d1e82059c96b422381de000c00d822510ba217c7a088370445089657480030e0e1c14396821f81262ac400d8b1d10ba217c30880951c5a075c2708793142218cc33f838f044a087a111c2bf0e0e1c1438187090da6006c740821325a21214106873f04ae085c2bc810d0afe0aa42ab834e842f485c1cc42138036092c011420d879a070c968848522e238d48574167a95a457c4f3807281df101c07781550006059c00d885d10be18440f98093163a2ac4319826503ae28420f9cae902ab006c00a80f102aa2cf20b3c0ef080e006c0b38015032a1a2c0788b3d17f60bc453e4167880e059a0dac1c30471059e00d8611163a061c57440ef800600dc38387050e061c24369801b09c2059c21182cb10ba217c3088095106e060c077845707c21214125847506f62dea0b3c0b700050506125814081df17fc8dc80ef028752b421d915f00e5050607d8b7b0dae0c1444840b78036217442f801909c1000e01b87070e0a1c0c38486d300361cb40018407083a107c39f885d10be20dc0c2814109c2006c42f8167016e184457490a1128247f40a183b106f607f205bc195016d059e00d86088287545412d4141883e101c00d81830c22138405b8b1d0c6604c457485ad25f2024c1328b05156228446a5962501c32c44a43840e816f006c00a818917b62cf45fd92f90399026600d821b12860ff4565405b8862344a001c0370e121c14369805b211a31dc38387030dda1b4400d8cdb10ba217c15f8821106e0264148873f016e000c070824900220ee4074c4d9007503860708f791f290386225801b0282560c194843701d20384293845504be1d443bd895722120d240a18e4102ce174c61b817909a6579a0b3c1410036155c151851903ba18420a1c2510369050600d85d5069e088a001c44b05221b4c84681830d9e006c08f814102ce06d412888b722363de40a18437065209742988003002a073e0998bfa82873de463b82ef028601ca0dad063078240fa0a1c251117221bc1a48e890a5606d40a181ce836b395c1e08e4e82cf1b4c8468c770da2059c21b80730692390409e83f482cf059c04b81758dae0c120b3c2b70609050684d8097030a0b8c08cd1dd051d02de00d885f106e217415f8cdb08aa096c109806100ae352c05b8249020205149f981750a1e30dc15140b7906e0afc22a825b042602cc1808ed88133006c42f80370e121c14369805b211a31dc3678749014e12e40cf91dd054e0a346b080990702096c05b40998036026433e822902320a1c880837e816f006c0b3405b8e121c1474086d3076210ec01b87030da2097c00d885f00b6096c24b80a71db1016e38487050da63a041d883b3052a016c3838095006e05f4009825f00361d24775846f015e02141fa409580363fa442f405b806e1c2438187051d0210ec039801b0b4609da01bc7070e0a1c0c38486d30da2006c0a0803710be20dc0c2805b04fa025439f80b7143e3a041d8825b0876212c25a815719ae32f40808b3d019206d205bc837030a006c42e908d208e02dc1c9844b060233dc21b8b2d00824f9c65e84d7077a0cb205bd047003602dcac185c9066902de00d85d5069e0a8c05b819d0202073e10b9040816f006c1268f1e812b016c13e87050282006c42f885d006e1c243698749014e02548468455039e02dc0ea8366839f029c00d839d04b6059e145814f831206840ce40b78c921b443678099240e058c05b806d0679025674083b10766096c0be80a10739016e38281410e0e006c42f8837030a217415f8cdb006e1c0c38486cf1e8206ec95b805b05ba53f43248095029e08e4a0c862d282e565c12b91f50ce2058c9cf414f8c920b7415f92b70376095cafd925d04b60aaa04ac01b10ba0afc95b8f410da647740f09417012a52b426d83dd04b5016e15f92b70376100c163805b282e1d248ee90d0806f006c0e780370902217201bc01b0282073c13f81bb1e82053c38287030e12112c2278335106e20ac1318cdb07c20b74a7e912b0736488401b916102c6052c10690c102a600540498aaf03022ab201bc0990c92138c227882108961c1c38287030e1207cca21904723a2059c27c823d196e32cc01b8cb082cf059c1498fd50239098e225801b0282073c13f81bb1e82053c369826305be0b1c1c98401049a52b40f8426383761c1c36987490736)) (q (ReplayFast.packedGroup 6 0x3944fb806c807f0044001803f0376117c441874910c2539ca5680a0806f0d241a58e54802304ac415800b106611541118837006e20d40088073016631dc04c825b086e3a04001825f0036217440b8053012201dc06784972c9a03a4844810b0cfa0564af3867b0a3e039c0a983490546394c1e38e5e81d3097c8e381df02f20882067d4bd0e82079c39182e28123000c005812b106620dc415809904b600dc41a801100e6014c22a822301664764740825f01de12f406787410e460b8c652813d085a0242067c12b1056002c4198837006e20d4008807301de006c42e92d71d021ce40cf80030132096c02980e51f86140c715405384463a0402980f100ee03ba008c12b0132096c005883308aa20dc001801b10ba03d406780110e861d24053872107a10046001800b025620cc41b809904b603d4067822300220ee4124801b058e0e4c11e80e881eb088c740801b01de03c41c9824f045103c63a4805301ca0092067c01b0006033c45a823c819f04ac04c825b001620cc74082230006033c0db80530726053a029c7430e92039402940cf8256026412d88330016121c2388b80813304ac419800b006e10dc11184551d0220ac41b883504be006c225820b10ba074c07795fb10960b7c163823d0132037c65e831102ae056c8ec85b900ee3e4486780cf03b502660778e810306088c1248011028a00747ad83d50c86026201bc00b025620cc1118455105620dc01b805f089500de00d885d025620cc005831f18ee096c11184551d0220ac41b800304be00dc30d84930ec60bec33d81792bce2094257818906f900de40b807d063e088c22a8e8110aa00dca5b80c70ec60bec072867b02f2579c119822f2c9a209201bc81704461154740825f091a1c8439180f1048a0b8c3a48649006e4dea078c1751d0103be00d80ee81cb1924320819e81b3089476c40b582fa00ec25281bb08f5019e033862e810f45ec03940838036093c011407784be476408740718036093465d8c9f078e32ba029c6db26f652b422a403b9d02129420b81bb042500de0ea8228804b06f40db8824803b10dc111845504be006c00e8249028a4fcc18a803b01ca0182010c10709aa170412f82830336020c010400b804a01dc06c95d5001621840fc9170804b009422f4027803600540498aad04122abc08481a6804b0094428884d057e1aac06c826705ae0b0403b832f06760ce419282d90036217c08d8833106e096c0438027006e100c27a82c3236a156c22290d101e100de12f861d0c56129425881bb0a124ef41f492f0804f000c12f80250e3a01dc35580d90036217c12d88370486123408d80871066214442682bf04ce0b0419782d9070613f40be84a5082e12c40dd81c51afa092c04a84770cf602d4266837d0381009615f86ab01b2099c03b8003003607e422782ab106e06b4869802500560e0c27c86db295a45c4013817f2a1e131a015c3f10949009e06c807703f2113c4198fe9004a006c15f81ad21a60aac35582d70582000c39683b1280233941c184f926f602543258ae9012a087a012c0d900ee07e4227801b057e06b4869883710660aac35582d705820a44197833b06720c9416c800304be01c41e98ce502d60434a5691710026005c0bf8113023a19ec08f816f18561464125848d092e44b40e38717012a1844012803701e900960128027005633e4029872a805737cc6db83c91bd9009e013802b1b81009601281a519f2014c76a88c0834b3eac74583c91f61009601280a901a2220445f911719f206941a58e911f920f247ed41a59f763ed40d28fb6821b01dc15f80d903f206b400182d9064a0cec19782c105ae113c41988370036434c03883f119ca0aac35582670db60eb43a084f5021a35f400c81a2821b006ca70824b012a05bc1be91c280e30afc0fc81ad05561aac19c801b05862dc41d884a5075e19ec36d86e1002e1d0427a90d10ab6426c0788525218200cc086807107b106b642a92b7105901de00d807710bd05ae0b5824d276103c600d909b04ad01de06c8077008e5754160800311aa060c1978325035a35f40bb801b0476426c129801501e2095e1258f0b1df20d14773425384b62ba40e7c01b081e2b3c52f8459076a225a0d6c0d904b601dc02395d50582000c46a8183065e0c9400d823d039e09449f681ac84a30404574423d837608ee7a08400839f005400d81ce835b403c7f583451f7901de03b82d7084610740dd81ac8393006c58e919309c106b616b8749010e0b5c66d838c80ef117c0e48093002a03640d6844f106601dc3008ab1089e005419288331d2a4b5c08083f9047a3a3c11d8ace847b006c7e5905f06ba44ac837423b803633ac1d0912b06ba41120e4c01b01e203640d6844f106601dc064c01b17f62ba459e84c9019217ec53e41ad81b207e2073c01501ab024c5584077865e0cec19c832505b206b41ef8e9501521d4417c88c71192232c890911710ee446c437807701ce355475d8e9f004a04b485880d51d6a149c29784a11d6d039e19c83df064a3a543a8833b035a02a419782d904a6039c1de90b11d56436c1608e8281cf26c4012812d01aa149c2978531139a12847604077864a3a5419d81ad01520ce41ef832f05b225fc01680e704a60f241dd8d9b209e0acc09681c921b601dc16080531f81039e19d81ad005a) (q (ReplayFast.packedGroup 6 0xc003843b040e10cc00483e30431002603c80cb1e9d001e41a88330b1e177c04d826f0da214140048301000e57ec08b402b9b6235641e18d98803f1abc1ec8015159e0404308802b0b660e3c00f813080571abc308885f02021924015803b09c21184047403b90663f0a015c6af07b211841c780150932023c47784e1236e12cc0e5402780362174427885f1066000c01585fb003200ecb12844b004d00ee00d885f106600ac2fd818308ae039c23a402b8016067400d885d090a062422b82510391009e0cc81970c86177412f81b7028e0904035841d03ca01941c9816506760b9a010c67b04be1fec96884d10af647a200bc0170406045200bc0a31545004e19680b1061e0c6c80640119ee63e7c1868f648017039c01f40038042004c008800b0006006c42e8cdb10be0afc41b802704b60aac01d81ad21a60f840b9841f2bd600ac5b8827d05861b6c3708017070619ec3a0807f0c9213d492e852504f609340c4861106fa0774275403b8042006c42f802704b60aac41b885d057e336c19c80130022002c001825f0e3a2134441912b04861d0416e82e1091a02143d287a909aa0d0c029867b173a11dc2bf803b01c605b4100860c80770aac00d885d080e00ec84480ed07ca0f44022823f049e01b404a812713a20df45038193018603f2029c0030e3a1d040108cdb0036217c41b802704b6090c3d284d500160ce442e82bf0556004444182dd010a1ea4271829122562134009867702fe0b0c10a83e507a201548e684f527aa014c12781af00da27440388e671cf211f473a4071831a064458c406d8036093c2758f33068e3bfa01dc01b083e46d4252858d00fd009e00d885f106e217466d8339004200440058003089610ec21e8433004e00ec12f94e7262a09f43fa87f927fa01cc26780f280770084225843d0036217415f885f106e336c001800b00220ce4013867b087602b4009825f0e3a213444189f724fe1d0416e82e1091a13542bf857118ba14dc0b64027889610ec0568433003618842f0958d067a220c16e841b00e64664125813f042d00860088003003600ec010833910ba336c42f82bf106e009c22580ad00fa10d498a862100bd009e001801b10ba004401082bf22b201b4013807110be096c203814e80e3106c44192d080db006c42f825b0042006c126800b00262dec013837d02aa02dc23c402780360084127800b00260044a69828916f5008600980110016006c42e8cdb10be20dc0108423083e0b2c3fd802700a603ec1258061890a06d2029c19f01ca01b42ee8fc302ee13d2013c01b10ba000c0088021083e108c16594d30026002c3a080c70e3a0244a7381408043006c42f8cdb10ba0ce4008800b0006014c0f481d9004e0b740108741018e52f438e871f0bba45ec19e904700e610d418240218022000c00d885d19b6217c029802705960b740ec81e903c220dc15f8013080e002c3968061033a00fc2ee8197030a471c01084f509fa14cc0a9884f109a096c06b821080c3006c42e80150126184455896250756112c2b2806103022c342c881a880c30054070402783b207a400d872d0e86220c3a4841d0e464dec00c8e2d0bc600fc010802680a7006c42e885f00260044001872d0bf6014c3a18749083a1c8492580b707a219c40f9802711064c42029c01b10be004c2fd801100160b740fe861106f600fe574815517e500ee009801b102e2172009c01b1066217a008c01100261f2c89b40138036217c008803b2b1a00fc009908d236a10ec12d86db02f620ac41a800b0006006c42e8cdb0e820394029807309b6551c030405381ca218412c82c70041004e01f803b106a0044005801b0026096c21d843301b2217402982130bf601c40ab8cbd04a204040b34071943e4bd42764053ac4a03ac0ab84f0802700fc008803b0016000c22583af0762004c36d87430e820e4c77e403f802200ecac6800b0006014c8da83b1094a1b6c3e68741010600fc0434053801601c4415883500ee004201dc82b106a0044005803b00e2014c03bc25b0876212c06c805700e5014e005803b00e220dc008801b06ee014c04b885d007e3d0405a925d0c5e13ec03b817b03ee020a03bc01b22e201dc3e7964d090a093204bc003012e1b6c3a0408581660212038c6ad00e1025e005803b002252b40118003003609343a080918e3a38b442e4087a1a207d427d8cdd03d901de0368082807f03943248082807700ec01f805280db0394412405380160ddc0088003003621743a1874910c2256c6728721295a0f44109403f807600fc41a80110016096c21d95fb1db100ee01f8837106a0044005801b0076096c21d84330752037c76c8cbd058e055c7a081ab0ac202e40dd8824807720ac41a80110016000c00d844b06ee014c03682130076015403b408581760d0a03bc6ad08960e4c4158837106a0044005800304be006c42e92d1090a1c7412180850e8201dc24b40558d5a21747a0805525a1014e225839300160ddc41588370022000c00d805310b900fe00d803f10b901de29e86e1075a12dc2088342807f00fc4158837106a0044005800304be1aac3fd807704b610eca738c5d0e3a09cc24682c713ee021c06c40778036112c1bb839300a600bc0a1806d8726457ca5686d727820d0a029c7fb0d56025c0dd82e30e460fbc3a081ad29c2) (ReplayFast.packedGroup 6 0x20cc2fd801121b644a4324809d04e1004641981830bf600fc41981830bf620d400d80150126138493383c9091e2ac483c824104620f640918e64801b179c270400b906a00141a18007005a0e7c0c1826104b620cc001801b080e002c7f4800d002201641f18013003a065405b401d95c600745724013906a000c00d80150126004c05b801da14224dc46983cf0bce2afc83d829f1f9d004e00a8abb155a0e2c1208a0c802320cc0c18fe9080e001412d801b083600fc00a84e107f2464c58e400d9066060c41a80050686001c016800b1fd2006c125824f08460af40068125009e0534493400d883e001441a834304ce096c00d824b082e0aac1f383e307c2001400d824b0d5a093c41a8343105620dc12f800305aa0034325862f002205a4116810500422172008c25f0036053424884dd0b990036285814d0ed61242005c005106a20ac41b88330006006c02587150002092c127841f07c2132c004c04f256e117a000d0db057a0b54148825b0556071c2fd841b22524bc416184e3000233d48068d8b1f5e402433d812d0de214fc12387bd2009000629380a900020d146c14001825a16a40004007800a096c41a88331c5237fc1e48e210012016415e8006801320d44198e29079238841f18007868a37c2002c01d0026001441a882b106e20cc2258025000e01cc0058009046a010411b81e104d601aa004c833106e20ac41a8013003a000c0028025000e002c9f98073089601942198029026a0f2c02185fb001207ac1e58073003600442f3800d049a069c0ac80930a162b8c5f78bd5039a168403e8fa0801b07bc203801b0b12090407b853b015a01ecb4380bf001a0bdc8c58ae3162a04bc585806328ed010e00e8013106620d4003800500e620dc41580250016112c00d824b049e04fc035402983c2457a005d3f300e603641058ed900ca01141e3800985fa0e9a003c01d0026001441a882b106e20cc0018aff0016011c02980090086001c0f08028800f112c6be817b088e0c740034043803608dc12580298b96559c003c007084d002600585cf0d9e20cc41b8aff0896011c00480530b1e000c41a800500260074012882b00361724291804504d605640a8918b0aae111c024850b0cd608dc12582eb0b96078c1fb811880172bfc0018833106e20d40028013003a00944158029008609ac00580498086112c12f86ad010202cc13480da801720cc7f4800a80532bfc2258087017a08e421983f300ea0334046818b0dee0c4c7f08fa91fca361415280c4804b112c014802504c201bc02480bd0116342a024c06f0bc21854225801b0bbe010c1358049061a09e4219958d015e09344ea824a8093010c13585df00de178430a844b0036323468783c9078633fc67e807502e6563405794e304950096014807327e645ec09a83cb199e0c34660401d802620d4419801d089610ec012917b00de04dc1584025800a00744158837106601dc225843b00be1ab411b8222803b007417f801d227a09840098835106e20cc0128049011609e2024c01d10662bfc7f4882b106e002c356805e804b044400ec013106a20ac41b8833089610ec0fe8055062e3214643805e802701b40028835105620dc41980030896004c00e802500f2212c0a58241242e426a012c0810d5a112c00d81572d0e093c1ce8057004a406c2da81bf05d2034c8c58582804b02ac094401d80260204356844b00da20ac41b8833003a02ac02f401d886a10ec35684551d0207ec294823f0c3a0092009c44b00da001441a882b106e20cc001801b049a055c00e801300f210ec024845500b5012600d824d02ae164c03c4013812a0074002801b049a05740ab816300da20d4419800300ce004c57f80968027004c1e3824907920c8c0bd81a30092025e285818f082600fa033c01d089601b4419843b0b261154225882b106e20cc0334095800620cc41b882b106a01b4225801b000a09340ab801d0bba092c081805b014e006442e40678876113402f405b80f210ec02d805e803b001400d824d02ba055c125844b00da20d441588371066000c00585dd020617ec0cb864305d2075466d885d00be03e403c801d27fa019a036c0051066006c0368237049602462fd800a80db00140368241109501b622580050036093c0a5806ba42e107a003c42f00f206c41de831907e50016225800500d6001c41a8837106601b404580ab1939022e33885dd05622bfc2af806f0116052418c8439013e341a03bc51100ed021e05e83f3050a0f0c115406d80da20ac41b8cdb00bd01f6295820f0a01001622588371056001c035800500fa327464f805e80fb001c088800480ef0024180406d800a001a035c007062220d4225806d000e0c4441a91bf00d6112c41588371066098407d917b00be32ec1e08caa80db10ec8df406b8896001c18d826105a5019621e844a80ab01540329055077e3b1a032c3cb07823aba02acfa51d0e0f0c7c34053ab6e06145964007800e20d4415883710663d3c65a8cb31db60f2c1e08e791e46014c53280b309b60114291844b0bde551a029c43b0895011626d818522bd001e41a88371066000c57f80071e8e3cf40228f2d059e0b5415e8f151ad63bbc1b88160808b3d3c57f83c9077a39e4791804702f60b4201dcda11b620f246ac40098dae172c82340078896177c2c788351066)))) (q (q (ReplayFast.packedGroup 5 0x24008802701ce090407184a68023024c00a8ab1000a040400a825b0341002600280150c22024c12d801b00260742000c45f0022024c00a8001106a00141a1825b0036074400f80090c22004e00c84e10cfe103c0098ab0801320d40028343000200440e8801f0126005441588371066006c017864f076a2ac4308848504ca0f64004818709c1007e00a800504b6073c04980151562001412f801f004e0904253803d008e099c20e81f080230004002825b00360044574802117f604cc00780258032059a010cae9000a096c6008bbd009a0bdc8a08b3c80232ba4002825b003600440348a73001e00760ff8b328023006c53e84c917f500269e985dd03864b4400484452b6e55ba000c835000a0d0c00080110bea2ba2008c01514be005400d83b5082a20cc41b8183001a024c415885d00e255bc3088b1d15620994242800907b1003600a800504b6297c56d801521362b3c00a801b163a001e31d8088800320d40028343000220cc0c185fb000a096c00d885d000e0044308800d012613842078b1d156219fc009c1d7258e0f62008c19507f9003641985fb007d001e41981830bf600fc0c1800d032a001412d8093000e004c55083f90021001e0498183001a065400d800504b6086c54f801f04820fe400340138126060c006819508b22ac4008c005030600340ca825104b6001c12081a0800f06dc0c18611003620cc2fd8835106e000c03f9129000e44ac0138fbf00b9001e93582c3000d003641985fb09c1001e0c18ebd0f7240a41e19010800320cc0c180110bf6001c41a8005068620ac41b80031bae3d3c78a802d07860f247918f2d0002003479e4011800e20d4002834310663c0c7a78f1507923cb421182bd068a3bba005c01b10ba19e4030825f072e1b6c37083e1044e1e92003c183106a00141a180070016006c125883510660f7c211841f057a018442e400b830620d441983df22b6045c00d81eb005604b4005824d0062005450685f7003e106c2b4400b8482004a003c835000a0d0c0038e0f1fce0954054800b0022004e41981830121004641a883320760f2480e81eb1b26060c2fd81c7005a001412d824100224094009841b21b606e427040139066060c2fd800504b60f6c01f401187c257ac118805902e23934148812100a231f44c690f8801720d4419903b07924074211841f057a0f840464007906a00141a1825b105620dc41980030036001c0058011049e092c0c180132ade013c22f92d1035a426c01980371ff5004e08f802d0306152400a802f1ff641b483480a901a2220488b834b20d6013c9789061078a00d4832815f007500460c1800504b6) (ReplayFast.packedGroup 4 0x34002800104b620ac0048ae90026001c0074013838612149689347120208fa007c01b001a2c72004c00d000a000412d8835000618440ce8009020206840db82411876261a006c01b002a17ac00a800504b6003c00b804d002600740064017800a006c000800f04960c9412d8835105620dc41986ab001617740428017042603ec20f83e10f5206b200bc00500020c9441b86ab106a20ac00585dd010a096caf3914d0fed003e00a801e801700540b34001801600040078017003f007c012845e803f001412d883300362ef423884750306032200bc01b0bd5003e0058ae88003002c00080c1000a096c574813b001e1a1400b821c803b29cc8a08a6080270bdc008c4c90039003653f8bbf09922bb2005c0010022117c0068005067620ac419825f0006006c00580dd01c612c400987fb04be092c0ac813f02a21214100823f092256dc14084231d021f3c1064013800a002c071800d0126005419d8833002656dc96c8ab08027097c01180fb07c2129c558400b800a00bc0068093002a0cec41980030036093c009802301f6108c1f182e70072002c10280fd155e0d041324013800a006c127802f001a024c00a833b106601048af95b716f64b6452f813901fa02945574007800a426c00a825b081e297c0038ace80230004002825f08be)) (q (ReplayFast.packedGroup 3 0x138413691c70261002600d885d0006001c1208001000a0e4c00a832f04b620cc0eb802707f210741578b808007074441980050002000c1b685e5033e50b400a832f080e1054209808307262962001c02f002a00140008335106a20dc419800300360d0400a836d093623ac47791d5236e1ad435c86810b16002460d92651616166c30540098b160024006894900162972006c00d238e17e457b400d83022c0a005c94915de19048b780ff239100262c585ad0b2a2c3c4a48b02800f039c574800504b604ec0088a7d00362fec00d8ae910ba001412d8833001617ec00c8183026500060068ae90002003406a400188be) (q (ReplayFast.packedGroup 1 0xc00a80070002001412d801b020206cc58e8adb07260f64308885d08b6006404784e080130024000836d106602fc0e8849b11de46dc850943d2b7a) (ReplayFast.packedGroup 0 0x12b0002067400340018012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32695 : (runProg 6 (evenMask 217) (s32695,get4 s32695 0) p32695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 54] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6607 := (m.poolC false [30, 39] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h26 h60 h64 h78 h87 h90 h94 h96 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32695 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3105,Z7614,(R u1 Z3 1)⟩,⟨(R u45 Z625 45),(R Z4751 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1410,(R (R (R Z5787 u60 60) u96 96) u124 124),Z1410,Z1410⟩,⟨(R u43 Z2212 43),Z6968,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z167,Z3375,Z7835,Z167⟩,⟨Z970,Z5021,Z970,Z970⟩,⟨Z1611,(R Z6170 u16 16),Z1611,Z1611⟩,⟨(R u45 Z2331 45),Z7191,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u23 Z317 23),Z3653,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R Z1091 u87 87),(R Z5167 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1877,Z6456,Z1877,Z1877⟩,⟨(R u49 Z2532 49),(R Z7327 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z455,Z3882,Z455,Z455⟩,⟨Z1213,(R (R Z5461 u60 60) u124 124),Z1213,Z1213⟩,⟨Z2041,Z6801,Z2041,Z2041⟩,⟨Z2770,Z7437,Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3158,Z7661,(R u65 Z34 65)⟩,⟨(R (R Z697 u16 16) u30 30),Z4793,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R Z1464 u96 96) u124 124),(R (R (R Z5832 u60 60) u120 120) u124 124),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u107 Z2233 107),Z6997,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z189,Z3456,Z189,Z189⟩,⟨Z997,(R Z5062 u78 78),Z997,Z997⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6240 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7230,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z354,Z3713,Z354,Z354⟩,⟨Z1124,(R (R (R Z5190 u60 60) u78 78) u124 124),Z1124,Z1124⟩,⟨(R u109 Z1931 109),Z6542,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2604 113),(R Z7348 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4242 u60 60) u124 124),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1255 26),(R Z5653 u96 96),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2060,Z6844,Z2060,Z2060⟩,⟨Z2830,Z7475,Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3232 u64 64),Z7691,(R u65 Z66 65)⟩,⟨Z808,Z4871,Z808,Z808⟩,⟨(R u94 Z1500 94),(R (R Z5866 u60 60) u124 124),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u107 Z2270 107),Z7072,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z247,Z3505,Z247,Z247⟩,⟨Z1019,(R Z5096 u78 78),Z1019,Z1019⟩,⟨Z1776,Z6302,Z1776,Z1776⟩,⟨(R u128 Z2480 128),Z7276,(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z382,Z3764,Z382,Z382⟩,⟨(R u94 Z1141 94),Z5280,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z1972,Z6694,Z1972,Z1972⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7384 u16 16),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4574 u96 96) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1316 26),(R (R Z5722 u60 60) u124 124),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2082,Z6910,Z2082,Z2082⟩,⟨(R Z2862 u64 64),Z7520,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3317,Z7750,(R u65 Z126 65)⟩,⟨Z883,(R Z4927 u96 96),Z883,Z883⟩,⟨(R u23 Z1577 23),Z6042,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2313 109),Z7164,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z283,Z3591,Z283,Z283⟩,⟨Z1035,(R (R Z5150 u78 78) u96 96),Z1035,Z1035⟩,⟨Z1833,Z6386,Z1833,Z1833⟩,⟨(R u113 Z2515 113),(R Z7307 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z398,Z3829,Z398,Z398⟩,⟨(R u23 Z1163 23),(R Z5376 u96 96),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1995,(R Z6766 u16 16),Z1995,Z1995⟩,⟨(R u113 Z2725 113),Z7413,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z603,(R (R Z4697 u60 60) u124 124),Z603,Z603⟩,⟨Z1387,(R (R Z5764 u96 96) u120 120),Z1387,Z1387⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6936,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2994 u90 90) u124 124),Z7571,(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u45 Z3121 45),Z7623,(R u65 Z20 65)⟩,⟨(R u45 Z634 45),(R Z4760 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u26 Z1414 26),Z5796,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2218 43),Z6974,(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z175,Z3393,Z175,Z175⟩,⟨(R Z984 u87 87),Z5031,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R Z1620 u87 87) u96 96),Z6178,(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u45 Z2335 45),Z7200,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z331,Z3675,Z331,Z331⟩,⟨Z1096,(R Z5171 u78 78),Z1096,Z1096⟩,⟨Z1885,Z6476,Z1885,Z1885⟩,⟨(R u113 Z2552 113),(R Z7332 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u26 Z469 26),Z3886,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1217,(R (R Z5478 u60 60) u124 124),Z1217,Z1217⟩,⟨Z2047,Z6812,Z2047,Z2047⟩,⟨(R Z2781 u120 120),Z7441,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3184 u30 30) u64 64),Z7665,(R u1 Z38 1)⟩,⟨(R Z748 u16 16),Z4812,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1484,(R (R Z5840 u60 60) u124 124),Z1484,Z1484⟩,⟨(R u107 Z2238 107),Z7032,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3463,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1001,(R Z5066 u78 78),Z1001,Z1001⟩,⟨Z1742,(R Z6250 u16 16),Z1742,Z1742⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7238,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z360,Z3724,Z360,Z360⟩,⟨(R u94 Z1129 94),(R (R Z5205 u60 60) u124 124),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z1949,Z6556,Z1949,Z1949⟩,⟨(R u113 Z2616 113),(R Z7356 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u43 Z516 43),Z4338,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1292,Z5672,Z1292,Z1292⟩,⟨Z2064,Z6869,Z2064,Z2064⟩,⟨(R (R Z2838 u87 87) u120 120),Z7489,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3237,Z7706,(R u65 Z70 65)⟩,⟨(R (R Z824 u78 78) u96 96),(R (R Z4880 u60 60) u124 124),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u94 Z1554 94),(R (R Z5872 u60 60) u124 124),(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u107 Z2277 107),Z7101,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z261,Z3524,Z261,Z261⟩,⟨Z1023,(R Z5130 u78 78),Z1023,Z1023⟩,⟨Z1781,Z6310,Z1781,Z1781⟩,⟨(R u49 Z2491 49),(R Z7293 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z386,Z3793,Z386,Z386⟩,⟨(R u23 Z1151 23),(R (R Z5289 u60 60) u124 124),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1981,Z6725,Z1981,Z1981⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7389 u16 16),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z579,(R (R (R Z4579 u60 60) u96 96) u124 124),Z579,Z579⟩,⟨(R u26 Z1323 26),(R (R Z5744 u60 60) u124 124),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2090,(R Z6918 u16 16),Z2090,Z2090⟩,⟨Z2893,Z7528,Z2893,Z2893⟩⟩⟩,⟨⟨⟨Z139,Z3325,Z7759,Z139⟩,⟨Z922,(R (R Z4949 u60 60) u124 124),Z922,Z922⟩,⟨(R u23 Z1581 23),Z6058,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2317 109),(R Z7174 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z292,Z3615,Z292,Z292⟩,⟨Z1039,(R (R (R (R Z5154 u60 60) u78 78) u96 96) u124 124),Z1039,Z1039⟩,⟨Z1853,Z6410,Z1853,Z1853⟩,⟨(R u113 Z2519 113),(R Z7312 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z402,Z3861,Z402,Z402⟩,⟨(R u23 Z1167 23),Z5384,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2018,(R Z6774 u16 16),Z2018,Z2018⟩,⟨Z2745,Z7418,Z2745,Z2745⟩⟩,⟨⟨Z607,(R (R (R Z4710 u60 60) u120 120) u124 124),Z607,Z607⟩,⟨Z1391,(R Z5769 u96 96),Z1391,Z1391⟩,⟨Z2177,Z6946,Z2177,Z2177⟩,⟨(R (R Z2998 u90 90) u124 124),Z7576,(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u109 Z3137 109),Z7635,(R u65 Z24 65)⟩,⟨(R u109 Z663 109),(R (R (R Z4765 u60 60) u78 78) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1419,(R (R Z5808 u60 60) u124 124),Z1419,Z1419⟩,⟨(R u43 Z2224 43),Z6979,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z179,Z3401,Z179,Z179⟩,⟨Z989,(R (R Z5044 u60 60) u124 124),Z989,Z989⟩,⟨(R (R Z1646 u16 16) u30 30),Z6206,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u45 Z2339 45),Z7212,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z344,Z3684,Z344,Z344⟩,⟨Z1102,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1102,Z1102⟩,⟨Z1889,Z6494,Z1889,Z1889⟩,⟨(R u113 Z2556 113),(R Z7337 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4112 u60 60) u124 124),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1227,(R (R Z5491 u60 60) u124 124),Z1227,Z1227⟩,⟨Z2052,Z6824,Z2052,Z2052⟩,⟨(R Z2786 u120 120),Z7447,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u128 Z3195 128),Z7675,(R u1 Z42 1)⟩,⟨Z758,(R Z4859 u96 96),Z758,Z758⟩,⟨(R Z1490 u30 30),(R (R Z5850 u60 60) u124 124),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2242,(R Z7056 u16 16),Z2242,Z2242⟩⟩,⟨⟨(R u65 Z226 65),Z3488,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1005,(R (R (R Z5070 u60 60) u78 78) u124 124),Z1005,Z1005⟩,⟨Z1756,(R Z6266 u16 16),Z1756,Z1756⟩,⟨(R Z2456 u64 64),Z7246,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z369,Z3741,Z369,Z369⟩,⟨Z1133,(R (R Z5255 u60 60) u124 124),Z1133,Z1133⟩,⟨Z1962,Z6605,Z1962,Z1962⟩,⟨Z2647,(R Z7360 u16 16),Z2647,Z2647⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4504 u60 60) u124 124),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1302 u90 90),(R (R Z5695 u60 60) u124 124),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2068,Z6879,Z2068,Z2068⟩,⟨Z2846,Z7499,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u128 Z3246 128),Z7721,(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4895 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u94 (R Z1569 u78 78) 94) u96 96),Z5986,(R (R u94 (R Z1569 u78 78) 94) u96 96),(R (R u94 (R Z1569 u78 78) 94) u96 96)⟩,⟨(R u45 Z2300 45),Z7126,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z268,Z3551,Z268,Z268⟩,⟨Z1027,(R Z5136 u78 78),Z1027,Z1027⟩,⟨(R u43 Z1801 43),Z6336,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2507 113),(R Z7297 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z390,Z3800,Z390,Z390⟩,⟨(R u23 Z1155 23),(R (R Z5300 u60 60) u124 124),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1987,(R Z6748 u16 16),Z1987,Z1987⟩,⟨(R u49 Z2688 49),Z7398,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4612 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R u26 Z1330 26) u30 30),(R Z5753 u96 96),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R Z2099 u120 120),(R Z6922 u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2942,Z7552,Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z159,Z3337,Z7803,Z159⟩,⟨Z932,(R (R Z4999 u60 60) u124 124),Z932,Z932⟩,⟨(R u23 Z1586 23),Z6074,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2322 109),(R Z7178 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z297 u78 78),Z3619,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1044 23),(R Z5158 u78 78),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1862,Z6430,Z1862,Z1862⟩,⟨(R u49 Z2524 49),(R Z7317 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z406,Z3874,Z406,Z406⟩,⟨(R u23 Z1204 23),(R (R Z5400 u60 60) u124 124),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2025,Z6782,Z2025,Z2025⟩,⟨Z2750,Z7424,Z2750,Z2750⟩⟩,⟨⟨Z612,(R (R Z4726 u60 60) u124 124),Z612,Z612⟩,⟨Z1398,(R (R Z5775 u96 96) u120 120),Z1398,Z1398⟩,⟨Z2197,Z6955,Z2197,Z2197⟩,⟨(R u43 Z3016 43),Z7586,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u109 Z3145 109),Z7646,(R u65 Z29 65)⟩,⟨(R Z693 u16 16),Z4775,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1430,(R (R Z5820 u60 60) u124 124),Z1430,Z1430⟩,⟨(R u107 Z2228 107),Z6990,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z185,Z3451,Z185,Z185⟩,⟨Z993,(R (R Z5054 u60 60) u124 124),Z993,Z993⟩,⟨(R (R Z1650 u16 16) u64 64),Z6226,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2360 109),Z7223,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z350 u87 87),Z3707,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1111,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1111,Z1111⟩,⟨(R u109 Z1918 109),Z6518,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2576 49),(R Z7341 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z500,(R Z4181 u78 78),Z500,Z500⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z5503 u60 60) u120 120) u124 124),(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨Z2056,Z6835,Z2056,Z2056⟩,⟨(R u23 Z2796 23),Z7462,(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u94 Z3202 94),Z7682,(R u65 Z62 65)⟩,⟨Z773,(R (R Z4864 u96 96) u120 120),Z773,Z773⟩,⟨(R u94 Z1496 94),(R Z5859 u120 120),(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u43 Z2247 43),(R Z7064 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u65 Z233 65),Z3496,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1009,(R Z5082 u78 78),Z1009,Z1009⟩,⟨Z1771,(R Z6286 u16 16),Z1771,Z1771⟩,⟨(R (R Z2460 u16 16) u64 64),Z7253,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z378 u16 16),Z3760,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1137,(R Z5271 u96 96),Z1137,Z1137⟩,⟨Z1967,Z6638,Z1967,Z1967⟩,⟨(R Z2653 u60 60),(R Z7374 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4543 u60 60) u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u26 Z1309 26),(R (R Z5706 u60 60) u124 124),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2076,Z6904,Z2076,Z2076⟩,⟨Z2853,Z7507,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u128 (R (R (R Z3312 u96 96) u120 120) u124 124) 128),Z7742,(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4905 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1573,Z6014,Z1573,Z1573⟩,⟨(R u45 Z2309 45),Z7155,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z272,Z3574,Z272,Z272⟩,⟨Z1031,(R (R Z5144 u78 78) u120 120),Z1031,Z1031⟩,⟨(R u107 Z1819 107),Z6352,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2511 113),(R Z7302 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z394,Z3816,Z394,Z394⟩,⟨(R u23 Z1159 23),(R (R Z5311 u60 60) u124 124),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1991,Z6760,Z1991,Z1991⟩,⟨(R u113 Z2714 113),Z7406,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z594,(R (R Z4681 u60 60) u124 124),Z594,Z594⟩,⟨Z1381,(R (R Z5757 u96 96) u120 120),Z1381,Z1381⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6930 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u26 Z2965 26),Z7561,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩⟩,⟨⟨⟨Z163,Z3357,Z7813,Z163⟩,⟨(R u23 Z941 23),(R Z5015 u96 96),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u23 Z1590 23),Z6120,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2327 109),(R Z7184 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u23 Z308 23),Z3635,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1067,(R (R (R Z5162 u60 60) u78 78) u124 124),Z1067,Z1067⟩,⟨Z1869,Z6440,Z1869,Z1869⟩,⟨(R u49 Z2528 49),(R Z7322 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3878,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u23 Z1209 23),(R (R (R Z5412 u60 60) u120 120) u124 124),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2032,Z6794,Z2032,Z2032⟩,⟨Z2758,Z7430,Z2758,Z2758⟩⟩,⟨⟨Z616,Z4745,Z616,Z616⟩,⟨Z1404,(R (R Z5779 u96 96) u120 120),Z1404,Z1404⟩,⟨Z2203,Z6961,Z2203,Z2203⟩,⟨(R u107 Z3042 107),Z7592,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u45 Z3108 45),Z7618,(R u1 Z4 1)⟩,⟨(R u45 Z628 45),(R Z4752 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1411,Z5790,Z1411,Z1411⟩,⟨(R u43 Z2213 43),Z6969,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z172,Z3378,Z7837,Z172⟩,⟨Z971,Z5023,Z971,Z971⟩,⟨Z1614,(R Z6172 u16 16),Z1614,Z1614⟩,⟨(R u45 Z2332 45),Z7192,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u23 Z320 23),Z3654,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1093,(R (R Z5168 u78 78) u120 120),Z1093,Z1093⟩,⟨Z1879,Z6462,Z1879,Z1879⟩,⟨(R u113 Z2549 113),(R Z7328 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z459,Z3883,Z459,Z459⟩,⟨Z1214,(R (R (R Z5470 u60 60) u96 96) u124 124),Z1214,Z1214⟩,⟨Z2043,Z6802,Z2043,Z2043⟩,⟨Z2777,Z7438,Z2777,Z2777⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3180 u30 30) u64 64),Z7662,Z35⟩,⟨Z724,(R Z4795 u120 120),Z724,Z724⟩,⟨(R (R (R Z1465 u90 90) u96 96) u124 124),(R (R Z5835 u60 60) u124 124),(R (R (R Z1465 u90 90) u96 96) u124 124),(R (R (R Z1465 u90 90) u96 96) u124 124)⟩,⟨(R u107 Z2234 107),Z6999,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z190,Z3458,Z190,Z190⟩,⟨Z998,(R (R Z5063 u78 78) u96 96),Z998,Z998⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6242 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7232,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z356,Z3716,Z356,Z356⟩,⟨Z1125,(R (R (R Z5191 u60 60) u78 78) u124 124),Z1125,Z1125⟩,⟨(R u109 Z1936 109),Z6550,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2605 113),(R Z7349 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z4243 u60 60) u124 124),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1257 26),(R (R Z5660 u60 60) u124 124),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2061,Z6846,Z2061,Z2061⟩,⟨(R (R Z2835 u87 87) u120 120),Z7477,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3234 u64 64),Z7693,(R u65 Z67 65)⟩,⟨Z810,(R Z4872 u120 120),Z810,Z810⟩,⟨(R u94 Z1501 94),(R (R Z5867 u60 60) u124 124),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u107 Z2272 107),Z7089,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z249,Z3506,Z249,Z249⟩,⟨Z1020,(R (R (R Z5099 u60 60) u78 78) u124 124),Z1020,Z1020⟩,⟨Z1778,Z6304,Z1778,Z1778⟩,⟨(R u128 Z2481 128),Z7280,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z383,Z3765,Z383,Z383⟩,⟨Z1144,(R Z5281 u120 120),Z1144,Z1144⟩,⟨Z1973,(R Z6715 u16 16),Z1973,Z1973⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7385 u16 16),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4575 u96 96) u120 120),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 Z1317 26),(R (R Z5729 u60 60) u124 124),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2084,Z6913,Z2084,Z2084⟩,⟨(R Z2864 u64 64),Z7523,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3318,Z7752,(R u65 Z127 65)⟩,⟨(R u26 Z894 26),(R (R Z4934 u60 60) u124 124),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1578,Z6046,Z1578,Z1578⟩,⟨(R u109 Z2314 109),Z7167,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z285,Z3595,Z285,Z285⟩,⟨Z1036,(R (R Z5151 u78 78) u96 96),Z1036,Z1036⟩,⟨Z1837,Z6402,Z1837,Z1837⟩,⟨(R u113 Z2516 113),(R Z7308 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z399,Z3830,Z399,Z399⟩,⟨(R u23 Z1164 23),(R Z5377 u96 96),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1996,(R Z6767 u16 16),Z1996,Z1996⟩,⟨(R u113 Z2726 113),Z7415,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z604,(R (R Z4698 u60 60) u124 124),Z604,Z604⟩,⟨Z1388,(R (R (R Z5765 u60 60) u96 96) u124 124),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6938,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2995 u90 90) u124 124),Z7572,(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u45 Z3124 45),Z7627,(R u65 Z21 65)⟩,⟨(R u109 Z657 109),(R Z4761 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u26 Z1415 26),(R Z5803 u120 120),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2221 43),Z6975,(R u43 Z2221 43),(R u43 Z2221 43)⟩⟩,⟨⟨Z176,Z3395,Z176,Z176⟩,⟨(R Z985 u87 87),(R Z5032 u120 120),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R Z1622 u87 87) u96 96),Z6182,(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u45 Z2336 45),Z7202,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z333,Z3677,Z333,Z333⟩,⟨Z1098,(R Z5172 u78 78),Z1098,Z1098⟩,⟨Z1886,Z6478,Z1886,Z1886⟩,⟨(R u113 Z2553 113),(R Z7333 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z470,(R (R Z4038 u60 60) u124 124),Z470,Z470⟩,⟨Z1218,(R (R Z5485 u60 60) u124 124),Z1218,Z1218⟩,⟨Z2049,Z6814,Z2049,Z2049⟩,⟨(R Z2782 u120 120),Z7442,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 (R u94 Z3188 94) 128),Z7669,(R u1 Z39 1)⟩,⟨(R Z749 u16 16),(R (R Z4846 u60 60) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1487 u30 30),Z5842,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u107 Z2239 107),(R Z7053 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R u1 Z206 1),Z3464,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1002,(R Z5067 u78 78),Z1002,Z1002⟩,⟨Z1743,(R Z6252 u16 16),Z1743,Z1743⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7241,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z363,Z3733,Z363,Z363⟩,⟨(R u94 Z1130 94),(R (R Z5219 u60 60) u124 124),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z1955,Z6557,Z1955,Z1955⟩,⟨(R u113 Z2617 113),(R Z7357 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4358 u60 60) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1293,(R (R Z5677 u60 60) u124 124),Z1293,Z1293⟩,⟨Z2065,Z6870,Z2065,Z2065⟩,⟨Z2841,Z7491,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u128 Z3241 128),Z7707,(R u65 Z71 65)⟩,⟨(R (R Z826 u78 78) u96 96),(R (R Z4886 u60 60) u124 124),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R (R u94 (R (R Z1566 u78 78) u90 90) 94) u96 96),Z5962,(R (R u94 (R (R Z1566 u78 78) u90 90) 94) u96 96),(R (R u94 (R (R Z1566 u78 78) u90 90) 94) u96 96)⟩,⟨(R Z2294 u124 124),Z7108,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z262,Z3525,Z262,Z262⟩,⟨Z1024,(R Z5132 u78 78),Z1024,Z1024⟩,⟨Z1782,Z6312,Z1782,Z1782⟩,⟨(R u49 Z2495 49),(R Z7294 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z387,Z3794,Z387,Z387⟩,⟨(R u23 Z1152 23),Z5293,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1982,(R Z6732 u16 16),Z1982,Z1982⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7390 u16 16),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4580 u60 60) u96 96) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u26 Z1327 26),(R (R (R Z5747 u60 60) u120 120) u124 124),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2093,(R Z6919 u16 16),Z2093,Z2093⟩,⟨(R u113 Z2928 113),Z7529,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z141,Z3326,Z7763,Z141⟩,⟨Z928,(R (R Z4963 u60 60) u124 124),Z928,Z928⟩,⟨Z1582,Z6062,Z1582,Z1582⟩,⟨(R u109 Z2319 109),(R Z7175 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3616,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1040,(R (R Z5155 u78 78) u96 96),Z1040,Z1040⟩,⟨Z1856,Z6418,Z1856,Z1856⟩,⟨(R u113 Z2521 113),(R Z7313 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z403,Z3866,Z403,Z403⟩,⟨(R u23 Z1168 23),(R (R Z5387 u60 60) u124 124),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2020,(R Z6775 u16 16),Z2020,Z2020⟩,⟨Z2746,Z7419,Z2746,Z2746⟩⟩,⟨⟨Z608,(R (R (R Z4712 u60 60) u120 120) u124 124),Z608,Z608⟩,⟨Z1394,(R (R Z5770 u96 96) u120 120),Z1394,Z1394⟩,⟨Z2178,Z6947,Z2178,Z2178⟩,⟨Z2999,Z7578,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u109 Z3139 109),Z7639,(R u65 Z25 65)⟩,⟨(R u109 Z664 109),(R Z4766 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u26 Z1424 26),(R (R (R Z5811 u60 60) u120 120) u124 124),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2225 43),Z6980,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z182,Z3432,Z182,Z182⟩,⟨Z990,(R Z5047 u120 120),Z990,Z990⟩,⟨(R (R Z1647 u30 30) u64 64),Z6210,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 Z2356 109),Z7215,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z347 u87 87),Z3686,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1105,(R Z5176 u78 78),Z1105,Z1105⟩,⟨Z1890,Z6496,Z1890,Z1890⟩,⟨(R u113 Z2557 113),(R Z7338 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4126 u78 78),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1239,Z5493,Z1239,Z1239⟩,⟨Z2053,Z6825,Z2053,Z2053⟩,⟨Z2787,Z7448,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u128 (R u94 Z3197 94) 128),Z7676,(R u1 Z43 1)⟩,⟨Z762,(R Z4860 u96 96),Z762,Z762⟩,⟨(R u94 Z1493 94),(R (R Z5851 u60 60) u124 124),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u43 Z2243 43),(R Z7058 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R u65 Z227 65),Z3489,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1006,(R Z5071 u78 78),Z1006,Z1006⟩,⟨Z1768,(R Z6278 u16 16),Z1768,Z1768⟩,⟨(R Z2457 u16 16),Z7249,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z372,Z3756,Z372,Z372⟩,⟨Z1134,(R Z5258 u96 96),Z1134,Z1134⟩,⟨Z1964,Z6607,Z1964,Z1964⟩,⟨(R Z2650 u60 60),(R Z7371 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4514 u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1304 u90 90),(R (R Z5699 u60 60) u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2069,(R Z6901 u16 16),Z2069,Z2069⟩,⟨Z2847,Z7502,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3252,Z7725,(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4898 u60 60) u120 120) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u94 (R (R Z1570 u78 78) u90 90) 94),Z5990,(R u94 (R (R Z1570 u78 78) u90 90) 94),(R u94 (R (R Z1570 u78 78) u90 90) 94)⟩,⟨(R u45 Z2301 45),Z7131,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z269,Z3564,Z269,Z269⟩,⟨Z1028,(R Z5137 u78 78),Z1028,Z1028⟩,⟨Z1807,Z6342,Z1807,Z1807⟩,⟨(R u113 Z2508 113),(R Z7299 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z391,Z3810,Z391,Z391⟩,⟨(R u23 Z1156 23),(R (R Z5304 u60 60) u124 124),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1988,Z6751,Z1988,Z1988⟩,⟨(R u113 Z2708 113),Z7399,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z591 u16 16),Z4624,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1360,(R Z5754 u96 96),Z1360,Z1360⟩,⟨(R Z2100 u120 120),(R Z6925 u16 16),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2946,Z7553,Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z160,Z3351,Z7805,Z160⟩,⟨(R Z933 u90 90),(R Z5002 u96 96),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u23 Z1587 23),Z6086,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u109 Z2323 109),(R Z7180 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3620,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1045 23),(R Z5159 u78 78),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1864,Z6434,Z1864,Z1864⟩,⟨(R u49 Z2525 49),(R Z7318 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3875,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u23 Z1205 23),(R (R Z5405 u60 60) u124 124),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2026,Z6783,Z2026,Z2026⟩,⟨Z2755,Z7427,Z2755,Z2755⟩⟩,⟨⟨Z613,(R (R Z4728 u60 60) u124 124),Z613,Z613⟩,⟨Z1400,(R (R (R Z5776 u60 60) u96 96) u124 124),Z1400,Z1400⟩,⟨Z2200,Z6957,Z2200,Z2200⟩,⟨(R u43 Z3018 43),Z7589,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u109 Z3147 109),Z7647,(R u65 Z30 65)⟩,⟨(R (R Z694 u16 16) u30 30),(R Z4780 u120 120),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1447,(R (R Z5825 u60 60) u124 124),Z1447,Z1447⟩,⟨(R u107 Z2229 107),Z6993,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z186,Z3452,Z186,Z186⟩,⟨Z994,(R (R Z5055 u60 60) u124 124),Z994,Z994⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z6233 u16 16),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2361 109),Z7225,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z351 u87 87),Z3708,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1114,(R Z5182 u78 78),Z1114,Z1114⟩,⟨(R u109 Z1924 109),Z6526,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2579 49),(R Z7343 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4183 u78 78),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R (R (R Z1252 u87 87) u96 96) u120 120),(R Z5505 u120 120),(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R (R Z1252 u87 87) u96 96) u120 120)⟩,⟨Z2057,Z6837,Z2057,Z2057⟩,⟨(R u23 Z2797 23),Z7464,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u94 Z3203 94),Z7683,(R u65 Z63 65)⟩,⟨Z774,(R (R (R Z4865 u60 60) u96 96) u124 124),Z774,Z774⟩,⟨(R u94 Z1497 94),(R (R Z5860 u60 60) u124 124),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u43 Z2249 43),(R Z7065 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u65 Z237 65),Z3498,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1016,(R Z5083 u78 78),Z1016,Z1016⟩,⟨Z1772,(R Z6288 u16 16),Z1772,Z1772⟩,⟨(R u128 Z2475 128),Z7255,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R Z379 u16 16),Z3761,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u94 Z1138 94),(R Z5272 u96 96),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z1968,Z6646,Z1968,Z1968⟩,⟨(R Z2654 u60 60),(R Z7375 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4544 u60 60) u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u26 Z1310 26),(R Z5712 u96 96),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2077,Z6905,Z2077,Z2077⟩,⟨Z2856,Z7508,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u128 (R (R Z3314 u96 96) u120 120) 128),Z7743,(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4911 u78 78) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u23 Z1574 23),Z6034,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 Z2310 45),Z7158,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z273,Z3575,Z273,Z273⟩,⟨Z1032,(R (R (R Z5145 u60 60) u78 78) u124 124),Z1032,Z1032⟩,⟨(R u107 Z1827 107),Z6356,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2512 113),(R Z7303 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z395,Z3817,Z395,Z395⟩,⟨(R u23 Z1160 23),(R (R Z5324 u60 60) u124 124),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1992,Z6762,Z1992,Z1992⟩,⟨(R u113 Z2718 113),Z7409,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z596,(R (R Z4682 u60 60) u124 124),Z596,Z596⟩,⟨Z1382,(R (R (R Z5758 u60 60) u96 96) u124 124),Z1382,Z1382⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6933,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u26 Z2966 26),Z7564,(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩⟩,⟨⟨⟨Z164,Z3359,Z7823,Z164⟩,⟨(R u23 Z953 23),(R (R Z5017 u96 96) u120 120),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1591,Z6124,Z1591,Z1591⟩,⟨(R u109 Z2328 109),(R Z7186 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z309,Z3639,Z309,Z309⟩,⟨Z1078,(R Z5163 u78 78),Z1078,Z1078⟩,⟨Z1873,Z6442,Z1873,Z1873⟩,⟨(R u49 Z2529 49),(R Z7324 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3879,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u23 Z1210 23),(R (R Z5415 u60 60) u124 124),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2034,Z6795,Z2034,Z2034⟩,⟨Z2759,Z7432,Z2759,Z2759⟩⟩,⟨⟨Z617,Z4746,Z617,Z617⟩,⟨Z1407,(R (R (R Z5780 u60 60) u96 96) u124 124),Z1407,Z1407⟩,⟨Z2204,Z6963,Z2204,Z2204⟩,⟨(R u107 Z3044 107),Z7593,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u45 Z3113 45),Z7619,(R u1 Z18 1)⟩,⟨(R u45 Z631 45),(R Z4757 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1412,Z5791,Z1412,Z1412⟩,⟨(R u43 Z2214 43),Z6971,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z173,Z3380,Z7838,Z173⟩,⟨Z982,(R (R Z5026 u60 60) u124 124),Z982,Z982⟩,⟨Z1617,Z6174,Z1617,Z1617⟩,⟨(R u45 Z2333 45),Z7196,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z328,Z3671,Z328,Z328⟩,⟨(R Z1094 u87 87),(R (R (R Z5169 u60 60) u78 78) u124 124),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1880,Z6464,Z1880,Z1880⟩,⟨(R u113 Z2550 113),(R Z7329 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z463,Z3884,Z463,Z463⟩,⟨Z1215,Z5473,Z1215,Z1215⟩,⟨Z2044,Z6806,Z2044,Z2044⟩,⟨Z2779,Z7439,Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3181 u30 30) u64 64),Z7663,(R u1 Z36 1)⟩,⟨(R Z746 u16 16),(R Z4809 u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1466,(R (R Z5836 u60 60) u124 124),Z1466,Z1466⟩,⟨(R u107 Z2236 107),Z7012,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z191,Z3460,Z191,Z191⟩,⟨Z999,(R Z5064 u78 78),Z999,Z999⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6244 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7234,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z357,Z3719,Z357,Z357⟩,⟨(R u94 Z1126 94),(R Z5192 u78 78),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z1939,Z6552,Z1939,Z1939⟩,⟨(R u113 Z2613 113),(R Z7351 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z4244 u60 60) u124 124),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u26 Z1258 26),(R Z5667 u96 96),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2062,Z6857,Z2062,Z2062⟩,⟨(R (R Z2836 u87 87) u120 120),Z7484,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3235 u64 64),Z7694,(R u65 Z68 65)⟩,⟨Z812,Z4878,Z812,Z812⟩,⟨Z1503,(R (R (R Z5869 u60 60) u120 120) u124 124),Z1503,Z1503⟩,⟨(R u107 Z2273 107),Z7091,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z251,Z3517,Z251,Z251⟩,⟨Z1021,(R Z5127 u78 78),Z1021,Z1021⟩,⟨Z1779,Z6306,Z1779,Z1779⟩,⟨Z2483,Z7281,Z2483,Z2483⟩⟩,⟨⟨Z384,Z3767,Z384,Z384⟩,⟨(R u23 Z1149 23),(R (R Z5282 u60 60) u124 124),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1976,Z6721,Z1976,Z1976⟩,⟨(R Z2677 u120 120),(R Z7386 u16 16),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4577 u60 60) u96 96) u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u26 Z1321 26),(R (R Z5735 u60 60) u124 124),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2086,Z6915,Z2086,Z2086⟩,⟨(R Z2865 u64 64),Z7526,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3319,Z7755,(R u65 Z128 65)⟩,⟨Z906,Z4944,Z906,Z906⟩,⟨Z1579,Z6050,Z1579,Z1579⟩,⟨(R u109 Z2315 109),Z7168,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z286,Z3613,Z286,Z286⟩,⟨Z1037,(R (R Z5152 u78 78) u96 96),Z1037,Z1037⟩,⟨Z1849,Z6404,Z1849,Z1849⟩,⟨(R u113 Z2517 113),(R Z7309 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z400,Z3831,Z400,Z400⟩,⟨(R u23 Z1165 23),(R (R Z5378 u96 96) u120 120),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2006,(R Z6769 u16 16),Z2006,Z2006⟩,⟨Z2731,Z7416,Z2731,Z2731⟩⟩,⟨⟨Z605,(R (R Z4699 u60 60) u124 124),Z605,Z605⟩,⟨Z1389,(R Z5766 u96 96),Z1389,Z1389⟩,⟨Z2155,Z6942,Z2155,Z2155⟩,⟨(R (R Z2996 u90 90) u124 124),Z7573,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u45 Z3125 45),Z7628,(R u65 Z22 65)⟩,⟨(R u109 Z659 109),(R Z4763 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u26 Z1416 26),(R (R Z5804 u60 60) u124 124),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2222 43),Z6976,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z177,Z3397,Z177,Z177⟩,⟨Z986,(R (R Z5033 u60 60) u124 124),Z986,Z986⟩,⟨(R Z1624 u87 87),Z6186,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u45 Z2337 45),Z7204,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z335,Z3680,Z335,Z335⟩,⟨Z1099,(R Z5173 u78 78),Z1099,Z1099⟩,⟨Z1887,Z6484,Z1887,Z1887⟩,⟨(R u113 Z2554 113),(R Z7335 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4039 u60 60) u124 124),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1219,Z5487,Z1219,Z1219⟩,⟨Z2050,Z6819,Z2050,Z2050⟩,⟨(R Z2784 u120 120),Z7445,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u94 Z3191 94),Z7673,(R u1 Z40 1)⟩,⟨Z752,(R Z4849 u96 96),Z752,Z752⟩,⟨(R Z1488 u30 30),(R (R Z5844 u60 60) u124 124),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u107 Z2240 107),(R Z7054 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u65 Z221 65),Z3465,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1003,(R Z5068 u78 78),Z1003,Z1003⟩,⟨Z1754,(R Z6254 u16 16),Z1754,Z1754⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7242,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z365,Z3735,Z365,Z365⟩,⟨Z1131,Z5247,Z1131,Z1131⟩,⟨Z1956,Z6562,Z1956,Z1956⟩,⟨Z2628,(R Z7358 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4360 u60 60) u124 124),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1296,(R (R Z5684 u60 60) u124 124),Z1296,Z1296⟩,⟨Z2066,Z6871,Z2066,Z2066⟩,⟨Z2843,Z7496,Z2843,Z2843⟩⟩⟩,⟨⟨⟨Z87,(R u128 Z3242 128),Z7710,Z87⟩,⟨(R (R Z827 u78 78) u96 96),(R (R Z4891 u60 60) u124 124),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R (R u94 (R Z1567 u90 90) 94) u96 96),(R Z5968 u16 16),(R (R u94 (R Z1567 u90 90) 94) u96 96),(R (R u94 (R Z1567 u90 90) 94) u96 96)⟩,⟨(R u45 Z2298 45),Z7114,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z263,Z3546,Z263,Z263⟩,⟨Z1025,(R Z5133 u78 78),Z1025,Z1025⟩,⟨Z1784,Z6332,Z1784,Z1784⟩,⟨(R u49 Z2505 49),(R Z7295 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z388,Z3795,Z388,Z388⟩,⟨(R u23 Z1153 23),(R Z5294 u120 120),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1984,Z6742,Z1984,Z1984⟩,⟨Z2681,(R Z7392 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R Z587 u16 16),Z4592,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R u26 Z1328 26) u30 30),(R (R Z5750 u60 60) u124 124),(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨(R Z2096 u120 120),(R Z6920 u16 16),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u113 Z2934 113),Z7542,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z146,Z3327,Z7764,Z146⟩,⟨(R Z930 u90 90),Z4993,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u23 Z1583 23),Z6070,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2320 109),(R Z7176 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3617,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1041,(R (R Z5156 u78 78) u96 96),Z1041,Z1041⟩,⟨Z1858,Z6422,Z1858,Z1858⟩,⟨Z2522,(R Z7315 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z404,Z3868,Z404,Z404⟩,⟨Z1201,Z5391,Z1201,Z1201⟩,⟨Z2021,(R Z6777 u16 16),Z2021,Z2021⟩,⟨Z2748,Z7421,Z2748,Z2748⟩⟩,⟨⟨Z609,(R (R Z4724 u60 60) u124 124),Z609,Z609⟩,⟨Z1395,(R (R (R Z5771 u60 60) u96 96) u124 124),Z1395,Z1395⟩,⟨Z2180,Z6949,Z2180,Z2180⟩,⟨(R u43 Z3011 43),Z7583,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u109 Z3141 109),Z7641,(R u65 Z27 65)⟩,⟨(R Z665 u78 78),(R Z4767 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u26 Z1425 26),(R (R Z5814 u60 60) u124 124),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2226 107),Z6982,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z183,Z3433,Z183,Z183⟩,⟨Z991,(R (R Z5048 u60 60) u124 124),Z991,Z991⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6214,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2357 109),Z7216,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z348,Z3688,Z348,Z348⟩,⟨Z1107,(R Z5178 u78 78),Z1107,Z1107⟩,⟨(R u45 Z1892 45),Z6506,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2558 113),(R Z7339 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u26 Z478 26),(R (R (R Z4178 u60 60) u78 78) u124 124),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R Z1248 u87 87) u96 96),(R (R Z5496 u60 60) u124 124),(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨Z2054,Z6833,Z2054,Z2054⟩,⟨Z2789,Z7449,Z2789,Z2789⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u128 (R u94 Z3199 94) 128),Z7678,(R u1 Z44 1)⟩,⟨Z764,(R Z4861 u96 96),Z764,Z764⟩,⟨(R u94 Z1494 94),(R (R Z5854 u60 60) u124 124),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u43 Z2244 43),(R Z7061 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u65 Z231 65),Z3491,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1007,(R Z5072 u78 78),Z1007,Z1007⟩,⟨Z1769,(R Z6280 u16 16),Z1769,Z1769⟩,⟨(R (R Z2458 u16 16) u64 64),Z7250,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z374 u16 16),Z3758,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u94 Z1135 94),(R (R Z5265 u60 60) u124 124),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z1965,Z6620,Z1965,Z1965⟩,⟨Z2651,(R Z7372 u16 16),Z2651,Z2651⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4541 u60 60) u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1305 u90 90),(R (R (R Z5702 u60 60) u120 120) u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2070,Z6902,Z2070,Z2070⟩,⟨Z2850,Z7505,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3263,Z7728,(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4901 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R u94 (R (R Z1571 u78 78) u90 90) 94) u96 96),Z6006,(R (R u94 (R (R Z1571 u78 78) u90 90) 94) u96 96),(R (R u94 (R (R Z1571 u78 78) u90 90) 94) u96 96)⟩,⟨(R u45 Z2305 45),Z7134,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z270,Z3566,Z270,Z270⟩,⟨Z1029,(R (R Z5138 u78 78) u96 96),Z1029,Z1029⟩,⟨(R u107 Z1815 107),Z6344,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2509 113),(R Z7300 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z392,Z3811,Z392,Z392⟩,⟨(R u23 Z1157 23),(R (R (R Z5307 u60 60) u120 120) u124 124),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1989,Z6754,Z1989,Z1989⟩,⟨(R u113 Z2712 113),Z7400,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z592,(R (R Z4640 u60 60) u124 124),Z592,Z592⟩,⟨Z1362,(R Z5755 u96 96),Z1362,Z1362⟩,⟨(R Z2101 u120 120),(R Z6927 u16 16),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u26 Z2953 26),Z7554,(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩⟩,⟨⟨⟨Z161,Z3352,Z7806,Z161⟩,⟨(R Z934 u90 90),(R (R Z5009 u60 60) u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1588,Z6094,Z1588,Z1588⟩,⟨(R u109 Z2324 109),(R Z7181 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z299 u78 78),Z3632,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1046 23),(R Z5160 u78 78),(R u23 Z1046 23),(R u23 Z1046 23)⟩,⟨Z1866,Z6436,Z1866,Z1866⟩,⟨(R u49 Z2526 49),(R Z7320 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z429,Z3876,Z429,Z429⟩,⟨(R u23 Z1206 23),(R Z5408 u120 120),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2028,Z6787,Z2028,Z2028⟩,⟨Z2756,Z7428,Z2756,Z2756⟩⟩,⟨⟨Z614,(R Z4741 u96 96),Z614,Z614⟩,⟨Z1401,(R Z5777 u96 96),Z1401,Z1401⟩,⟨Z2201,Z6959,Z2201,Z2201⟩,⟨(R u107 Z3037 107),Z7590,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u109 Z3150 109),Z7648,(R u65 Z31 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R Z4781 u60 60) u124 124),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R (R Z1461 u90 90) u96 96) u124 124),(R Z5828 u120 120),(R (R (R Z1461 u90 90) u96 96) u124 124),(R (R (R Z1461 u90 90) u96 96) u124 124)⟩,⟨(R u107 Z2230 107),Z6994,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z187,Z3454,Z187,Z187⟩,⟨Z995,(R Z5057 u78 78),Z995,Z995⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6234 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2363 109),Z7227,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z352 u87 87),Z3710,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1122,(R (R (R Z5184 u60 60) u78 78) u124 124),Z1122,Z1122⟩,⟨(R u109 Z1925 109),Z6528,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2602 113),(R Z7345 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4214 u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1253 u96 96) u120 120),(R (R Z5506 u60 60) u124 124),(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨Z2058,Z6842,Z2058,Z2058⟩,⟨(R u23 Z2807 23),Z7466,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u94 Z3204 94),Z7689,(R u65 Z64 65)⟩,⟨Z775,Z4868,Z775,Z775⟩,⟨(R u94 Z1498 94),(R (R Z5861 u60 60) u124 124),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u43 Z2251 43),(R Z7066 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u65 Z239 65),Z3500,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1017,(R (R Z5084 u78 78) u120 120),Z1017,Z1017⟩,⟨Z1774,Z6298,Z1774,Z1774⟩,⟨(R u128 Z2477 128),Z7267,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z380,Z3762,Z380,Z380⟩,⟨(R u94 Z1139 94),(R (R (R Z5274 u60 60) u96 96) u124 124),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z1969,Z6674,Z1969,Z1969⟩,⟨Z2664,(R Z7379 u16 16),Z2664,Z2664⟩⟩,⟨⟨(R u107 Z551 107),(R Z4562 u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1311 26),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2079,Z6906,Z2079,Z2079⟩,⟨Z2859,Z7512,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u128 (R (R (R Z3315 u96 96) u120 120) u124 124) 128),Z7744,(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4913 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1575,(R Z6037 u16 16),Z1575,Z1575⟩,⟨(R u45 Z2311 45),Z7160,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z276,Z3579,Z276,Z276⟩,⟨Z1033,(R Z5147 u78 78),Z1033,Z1033⟩,⟨(R u107 Z1828 107),Z6372,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2513 113),(R Z7304 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z396,Z3826,Z396,Z396⟩,⟨(R u23 Z1161 23),(R (R Z5360 u60 60) u124 124),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1993,(R Z6764 u16 16),Z1993,Z1993⟩,⟨(R u113 Z2719 113),Z7411,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z597,(R (R Z4683 u60 60) u124 124),Z597,Z597⟩,⟨Z1383,(R Z5761 u96 96),Z1383,Z1383⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6934,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2978,Z7567,Z2978,Z2978⟩⟩⟩,⟨⟨⟨Z165,Z3372,Z7833,Z165⟩,⟨(R u23 Z954 23),(R (R (R Z5018 u60 60) u96 96) u124 124),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u23 Z1592 23),Z6140,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨Z2329,Z7189,Z2329,Z2329⟩⟩,⟨⟨(R u23 Z310 23),Z3641,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R Z1089 u87 87),(R Z5165 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1875,Z6450,Z1875,Z1875⟩,⟨(R u49 Z2530 49),(R Z7325 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3880,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u23 Z1211 23),(R (R Z5416 u60 60) u124 124),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z2035,Z6796,Z2035,Z2035⟩,⟨Z2760,Z7434,Z2760,Z2760⟩⟩,⟨⟨Z618,(R Z4747 u120 120),Z618,Z618⟩,⟨Z1408,(R (R (R (R Z5783 u60 60) u96 96) u120 120) u124 124),Z1408,Z1408⟩,⟨Z2205,Z6964,Z2205,Z2205⟩,⟨(R u107 Z3045 107),Z7595,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u45 Z3115 45),Z7621,(R u65 Z19 65)⟩,⟨(R u45 Z633 45),(R (R Z4758 u78 78) u96 96),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1413,(R Z5792 u120 120),Z1413,Z1413⟩,⟨(R u43 Z2216 43),Z6972,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z174,Z3392,Z7843,Z174⟩,⟨(R Z983 u87 87),Z5030,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R Z1619 u87 87) u96 96),Z6176,(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u45 Z2334 45),Z7198,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z330,Z3672,Z330,Z330⟩,⟨Z1095,(R Z5170 u78 78),Z1095,Z1095⟩,⟨Z1884,Z6466,Z1884,Z1884⟩,⟨(R u113 Z2551 113),(R Z7330 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u26 Z465 26),Z3885,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1216,Z5475,Z1216,Z1216⟩,⟨Z2046,Z6808,Z2046,Z2046⟩,⟨Z2780,Z7440,Z2780,Z2780⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3182 u30 30) u64 64),Z7664,(R u1 Z37 1)⟩,⟨(R Z747 u16 16),(R (R Z4810 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1477,(R Z5839 u120 120),Z1477,Z1477⟩,⟨(R u107 Z2237 107),Z7031,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3462,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1000,(R Z5065 u78 78),Z1000,Z1000⟩,⟨Z1731,(R Z6248 u16 16),Z1731,Z1731⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7236,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z359,Z3721,Z359,Z359⟩,⟨Z1127,(R Z5198 u96 96),Z1127,Z1127⟩,⟨Z1943,Z6554,Z1943,Z1943⟩,⟨(R u113 Z2614 113),(R Z7354 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z512,(R Z4274 u96 96),Z512,Z512⟩,⟨Z1270,(R (R (R Z5669 u60 60) u96 96) u124 124),Z1270,Z1270⟩,⟨Z2063,Z6863,Z2063,Z2063⟩,⟨(R (R Z2837 u87 87) u120 120),Z7486,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3236 u64 64),Z7695,(R u65 Z69 65)⟩,⟨Z821,(R Z4879 u120 120),Z821,Z821⟩,⟨Z1518,(R (R (R Z5870 u60 60) u120 120) u124 124),Z1518,Z1518⟩,⟨(R u107 Z2275 107),Z7097,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z258,Z3521,Z258,Z258⟩,⟨Z1022,(R (R Z5128 u78 78) u96 96),Z1022,Z1022⟩,⟨Z1780,Z6308,Z1780,Z1780⟩,⟨(R u49 Z2490 49),Z7288,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z385,Z3773,Z385,Z385⟩,⟨(R u23 Z1150 23),Z5287,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1979,Z6723,Z1979,Z1979⟩,⟨(R Z2678 u124 124),(R Z7388 u16 16),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z565,(R (R (R Z4578 u60 60) u96 96) u124 124),Z565,Z565⟩,⟨(R u26 Z1322 26),(R (R Z5740 u60 60) u124 124),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2088,(R Z6917 u16 16),Z2088,Z2088⟩,⟨(R Z2866 u64 64),Z7527,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3322,Z7757,(R u65 Z130 65)⟩,⟨Z921,Z4946,Z921,Z921⟩,⟨(R u23 Z1580 23),Z6054,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2316 109),(R Z7173 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z289,Z3614,Z289,Z289⟩,⟨Z1038,(R (R (R Z5153 u78 78) u96 96) u120 120),Z1038,Z1038⟩,⟨Z1850,Z6406,Z1850,Z1850⟩,⟨(R u113 Z2518 113),(R Z7310 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z401,Z3854,Z401,Z401⟩,⟨(R u23 Z1166 23),(R (R (R Z5379 u60 60) u96 96) u124 124),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2017,(R Z6773 u16 16),Z2017,Z2017⟩,⟨Z2734,Z7417,Z2734,Z2734⟩⟩,⟨⟨Z606,(R (R Z4700 u60 60) u124 124),Z606,Z606⟩,⟨Z1390,(R Z5768 u96 96),Z1390,Z1390⟩,⟨Z2175,Z6944,Z2175,Z2175⟩,⟨(R Z2997 u90 90),Z7574,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u109 Z3134 109),Z7633,(R u65 Z23 65)⟩,⟨(R u109 Z660 109),(R (R Z4764 u78 78) u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1418,(R Z5807 u120 120),Z1418,Z1418⟩,⟨(R u43 Z2223 43),Z6978,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z178,Z3399,Z178,Z178⟩,⟨(R Z988 u87 87),(R (R Z5039 u60 60) u124 124),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1630,Z6194,Z1630,Z1630⟩,⟨(R u45 Z2338 45),Z7205,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z341,Z3682,Z341,Z341⟩,⟨Z1101,(R (R Z5174 u78 78) u120 120),Z1101,Z1101⟩,⟨Z1888,Z6486,Z1888,Z1888⟩,⟨(R u113 Z2555 113),(R Z7336 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z472,(R (R Z4040 u60 60) u124 124),Z472,Z472⟩,⟨Z1221,(R Z5490 u120 120),Z1221,Z1221⟩,⟨Z2051,Z6823,Z2051,Z2051⟩,⟨Z2785,Z7446,Z2785,Z2785⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u94 Z3193 94),Z7674,(R u1 Z41 1)⟩,⟨Z753,(R (R Z4856 u60 60) u124 124),Z753,Z753⟩,⟨(R Z1489 u30 30),(R (R (R Z5847 u60 60) u120 120) u124 124),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2241 107),(R Z7055 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R u65 Z225 65),Z3467,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1004,(R (R Z5069 u78 78) u120 120),Z1004,Z1004⟩,⟨Z1755,(R Z6256 u16 16),Z1755,Z1755⟩,⟨Z2435,Z7244,Z2435,Z2435⟩⟩,⟨⟨Z366,Z3739,Z366,Z366⟩,⟨(R u94 Z1132 94),(R Z5248 u96 96),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z1959,Z6564,Z1959,Z1959⟩,⟨Z2640,(R Z7359 u16 16),Z2640,Z2640⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4502 u60 60) u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1301 u90 90),(R (R Z5690 u60 60) u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2067,Z6872,Z2067,Z2067⟩,⟨Z2844,Z7497,Z2844,Z2844⟩⟩⟩,⟨⟨⟨Z88,(R u128 Z3244 128),Z7716,Z88⟩,⟨(R (R Z829 u78 78) u96 96),(R Z4894 u120 120),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R (R u94 (R (R Z1568 u78 78) u90 90) 94) u96 96),Z5978,(R (R u94 (R (R Z1568 u78 78) u90 90) 94) u96 96),(R (R u94 (R (R Z1568 u78 78) u90 90) 94) u96 96)⟩,⟨(R u45 Z2299 45),Z7118,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z267,Z3547,Z267,Z267⟩,⟨Z1026,(R (R (R Z5135 u60 60) u78 78) u124 124),Z1026,Z1026⟩,⟨(R u43 Z1789 43),Z6334,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2506 113),(R Z7296 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z389,Z3799,Z389,Z389⟩,⟨(R u23 Z1154 23),(R (R Z5295 u60 60) u124 124),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1985,Z6745,Z1985,Z1985⟩,⟨(R u49 Z2682 49),(R Z7393 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z588 u16 16),Z4596,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R u26 Z1329 26) u30 30),(R (R Z5751 u60 60) u124 124),(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,⟨(R Z2098 u120 120),(R Z6921 u16 16),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u113 Z2937 113),Z7548,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨Z158,Z3328,Z7766,Z158⟩,⟨(R Z931 u90 90),Z4994,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1585,Z6072,Z1585,Z1585⟩,⟨(R u109 Z2321 109),(R Z7177 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z296,Z3618,Z296,Z296⟩,⟨Z1042,(R Z5157 u78 78),Z1042,Z1042⟩,⟨Z1859,Z6426,Z1859,Z1859⟩,⟨(R u49 Z2523 49),(R Z7316 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z405,Z3873,Z405,Z405⟩,⟨(R u23 Z1203 23),(R (R Z5394 u60 60) u124 124),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2022,Z6780,Z2022,Z2022⟩,⟨Z2749,Z7423,Z2749,Z2749⟩⟩,⟨⟨Z610,(R (R Z4725 u60 60) u124 124),Z610,Z610⟩,⟨Z1397,(R Z5774 u96 96),Z1397,Z1397⟩,⟨Z2196,Z6951,Z2196,Z2196⟩,⟨(R u43 Z3015 43),Z7584,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u109 Z3143 109),Z7644,(R u65 Z28 65)⟩,⟨(R (R Z692 u16 16) u30 30),(R Z4774 u96 96),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u26 Z1427 26),(R (R Z5815 u60 60) u124 124),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2227 107),Z6988,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z184,Z3434,Z184,Z184⟩,⟨Z992,(R (R (R Z5051 u60 60) u120 120) u124 124),Z992,Z992⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6218,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2358 109),Z7217,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z349 u87 87),Z3691,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1108,(R (R Z5179 u78 78) u120 120),Z1108,Z1108⟩,⟨(R u45 Z1904 45),Z6514,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2575,(R Z7340 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z489,(R (R (R Z4180 u60 60) u78 78) u124 124),Z489,Z489⟩,⟨(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R Z5500 u60 60) u124 124),(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R (R Z1249 u87 87) u96 96) u120 120)⟩,⟨Z2055,Z6834,Z2055,Z2055⟩,⟨Z2795,Z7451,Z2795,Z2795⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 (R u94 Z3200 94) 128),Z7679,(R u1 Z45 1)⟩,⟨Z772,(R Z4863 u96 96),Z772,Z772⟩,⟨(R u94 Z1495 94),(R (R (R Z5857 u60 60) u120 120) u124 124),(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u43 Z2246 43),(R Z7062 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u65 Z232 65),Z3495,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1008,(R (R Z5078 u78 78) u96 96),Z1008,Z1008⟩,⟨Z1770,(R Z6282 u16 16),Z1770,Z1770⟩,⟨(R (R Z2459 u16 16) u64 64),Z7251,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z377 u16 16),Z3759,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u94 Z1136 94),(R Z5268 u96 96),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z1966,Z6624,Z1966,Z1966⟩,⟨(R Z2652 u60 60),(R Z7373 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4542 u60 60) u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1306,(R (R Z5705 u60 60) u124 124),Z1306,Z1306⟩,⟨Z2072,Z6903,Z2072,Z2072⟩,⟨Z2852,Z7506,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u128 Z3293 128),Z7730,(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4902 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1572,Z6008,Z1572,Z1572⟩,⟨(R u45 Z2308 45),Z7135,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z271,Z3572,Z271,Z271⟩,⟨Z1030,(R Z5143 u78 78),Z1030,Z1030⟩,⟨(R u107 Z1818 107),Z6350,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2510 113),(R Z7301 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z393,Z3813,Z393,Z393⟩,⟨(R u23 Z1158 23),(R (R Z5310 u60 60) u124 124),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1990,Z6758,Z1990,Z1990⟩,⟨(R u113 Z2713 113),Z7401,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z593,(R (R Z4664 u60 60) u124 124),Z593,Z593⟩,⟨Z1371,(R Z5756 u96 96),Z1371,Z1371⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6928 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u26 Z2956 26),Z7557,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩⟩,⟨⟨⟨Z162,Z3353,Z7810,Z162⟩,⟨Z936,(R Z5013 u96 96),Z936,Z936⟩,⟨(R u23 Z1589 23),Z6118,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2326 109),(R Z7183 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z300,Z3633,Z300,Z300⟩,⟨(R u23 Z1056 23),(R (R Z5161 u78 78) u120 120),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1867,Z6438,Z1867,Z1867⟩,⟨(R u49 Z2527 49),(R Z7321 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3877,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u23 Z1208 23),(R (R Z5409 u60 60) u124 124),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2029,Z6793,Z2029,Z2029⟩,⟨Z2757,Z7429,Z2757,Z2757⟩⟩,⟨⟨Z615,Z4743,Z615,Z615⟩,⟨Z1403,(R Z5778 u96 96),Z1403,Z1403⟩,⟨Z2202,Z6960,Z2202,Z2202⟩,⟨(R u107 Z3041 107),Z7591,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u109 Z3151 109),Z7650,(R u65 Z32 65)⟩,⟨(R Z696 u30 30),(R Z4789 u96 96),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R (R Z1462 u90 90) u96 96) u124 124),(R (R Z5829 u60 60) u124 124),(R (R (R Z1462 u90 90) u96 96) u124 124),(R (R (R Z1462 u90 90) u96 96) u124 124)⟩,⟨(R u107 Z2232 107),Z6996,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z188,Z3455,Z188,Z188⟩,⟨Z996,(R Z5061 u78 78),Z996,Z996⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6236 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7228,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z353,Z3712,Z353,Z353⟩,⟨(R u94 Z1123 94),(R (R (R (R Z5187 u60 60) u78 78) u120 120) u124 124),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨(R u109 Z1930 109),Z6538,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2603 113),(R Z7347 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z4241 u60 60) u124 124),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1254,(R (R Z5507 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2059,Z6843,Z2059,Z2059⟩,⟨Z2827,Z7470,Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3211,Z7690,(R u65 Z65 65)⟩,⟨Z776,Z4870,Z776,Z776⟩,⟨(R u94 Z1499 94),(R (R (R Z5863 u60 60) u120 120) u124 124),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u107 Z2269 107),Z7071,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z244,Z3501,Z244,Z244⟩,⟨Z1018,(R (R (R Z5085 u60 60) u78 78) u124 124),Z1018,Z1018⟩,⟨Z1775,Z6300,Z1775,Z1775⟩,⟨(R u128 Z2478 128),Z7270,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z381,Z3763,Z381,Z381⟩,⟨Z1140,Z5278,Z1140,Z1140⟩,⟨Z1970,Z6678,Z1970,Z1970⟩,⟨Z2670,(R Z7383 u16 16),Z2670,Z2670⟩⟩,⟨⟨(R u107 Z554 107),(R Z4570 u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 Z1315 26),(R Z5716 u96 96),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2080,Z6907,Z2080,Z2080⟩,⟨(R Z2861 u64 64),Z7517,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u128 (R (R (R Z3316 u96 96) u120 120) u124 124) 128),Z7746,(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4918 u60 60) u78 78) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1576,(R Z6038 u16 16),Z1576,Z1576⟩,⟨(R u45 Z2312 45),Z7161,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z277,Z3589,Z277,Z277⟩,⟨Z1034,(R (R Z5148 u78 78) u96 96),Z1034,Z1034⟩,⟨(R u107 Z1830 107),Z6382,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2514 113),(R Z7305 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z397,Z3827,Z397,Z397⟩,⟨(R u23 Z1162 23),(R Z5373 u96 96),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1994,(R Z6765 u16 16),Z1994,Z1994⟩,⟨(R u113 Z2720 113),Z7412,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z602,(R (R Z4684 u60 60) u124 124),Z602,Z602⟩,⟨Z1385,(R Z5763 u96 96),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6935,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2989,Z7568,Z2989,Z2989⟩⟩⟩,⟨⟨⟨Z166,Z3373,Z7834,Z166⟩,⟨Z960,(R Z5020 u96 96),Z960,Z960⟩,⟨Z1610,Z6160,Z1610,Z1610⟩,⟨(R u45 Z2330 45),Z7190,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u23 Z314 23),Z3649,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R Z1090 u87 87),(R Z5166 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1876,Z6454,Z1876,Z1876⟩,⟨(R u49 Z2531 49),(R Z7326 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3881,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1212,(R (R Z5451 u60 60) u124 124),Z1212,Z1212⟩,⟨Z2038,Z6800,Z2038,Z2038⟩,⟨Z2768,Z7436,Z2768,Z2768⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4748 u60 60) u124 124),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1409,(R (R (R Z5786 u60 60) u96 96) u124 124),Z1409,Z1409⟩,⟨Z2206,Z6967,Z2206,Z2206⟩,⟨(R Z3047 u124 124),Z7608,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32695 ok32695)
