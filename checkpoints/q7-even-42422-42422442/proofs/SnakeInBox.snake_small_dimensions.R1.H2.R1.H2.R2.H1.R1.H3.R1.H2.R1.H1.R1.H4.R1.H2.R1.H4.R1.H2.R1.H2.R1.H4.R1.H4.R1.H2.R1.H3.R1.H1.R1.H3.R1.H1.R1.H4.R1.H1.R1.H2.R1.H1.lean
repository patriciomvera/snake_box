import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s35555 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14093884494345342271550) (lf 134153170223166) (lf 57349)) (node (lf 123708011454609) (lf 1008913530458210348) (lf 123708011454609) (lf 123708011454609)) (node (lf 1040447) (lf 1004407181514620964) (lf 1040447) (lf 1040447)) (node (lf 1013431976714764496) (lf 792724804620124198) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 92918464454791) (lf 3178801) (lf 92918464454791) (lf 92918464454791)) (node (lf 792726454291169416) (lf 9371720687753653223440) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128107132035269) (lf 846766899026231304) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282160193960349040680) (lf 1099008062188847212) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13892837519) (lf 3318163) (lf 13892837519) (lf 13892837519)) (node (lf 12819161231) (lf 105563719991326) (lf 12819161231) (lf 12819161231)) (node (lf 62127843385361) (lf 765688906225369100) (lf 62127843385361) (lf 62127843385361)) (node (lf 13503584177088541540430) (lf 936839987327336486) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 954862087250813060) (lf 1080971122617221136) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 64325255864357) (lf 139651802185806) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288969) (lf 855771900063236116) (lf 6510288969) (lf 6510288969)) (node (lf 16443662517) (lf 8781505959779352690736) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 109964249628744) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115691421873) (lf 855781791305809970) (lf 106115691421873) (lf 106115691421873)) (node (lf 1990887) (lf 1044928582776586282) (lf 1990887) (lf 1990887))) (node (node (lf 7379454317793767399556) (lf 3350935) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 24741897609229) (lf 86871619387416) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893197963) (lf 1044909887320424456) (lf 13893197963) (lf 13893197963)) (node (lf 16175145161) (lf 9002776810074652622884) (lf 16175145161) (lf 16175145161))) (node (node (lf 88520417992845) (lf 3195245) (lf 88520417992845) (lf 88520417992845)) (node (lf 62125695672337) (lf 123156577386536) (lf 62125695672337) (lf 62125695672337)) (node (lf 1080987069898670224) (lf 96766418878476) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 17114718415) (lf 8707655929791062081578) (lf 17114718415) (lf 17114718415))) (node (node (lf 84628054252196339615170568) (lf 1144021517937393688) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1098981675319574676) (lf 1144001175227039774) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 680011) (lf 6494019607249497178132) (lf 680011) (lf 680011)) (node (lf 1040503) (lf 134152230699056) (lf 1040503) (lf 1040503)))) (node (node (node (lf 11074084997) (lf 3178773) (lf 11074084997) (lf 11074084997)) (node (lf 1035920284480454790) (lf 1080987068958376032) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926681079912863791333380) (lf 14161526846) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 103366039699506) (lf 7315693605) (lf 7315693605))) (node (node (lf 42332338626571) (lf 3408201) (lf 42332338626571) (lf 42332338626571)) (node (lf 103915728511141) (lf 8855148807692109463576) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644900102929465414) (lf 666609714423037964) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943819) (lf 103365099323428) (lf 16040943819) (lf 16040943819))) (node (node (lf 114909770817673) (lf 3228021) (lf 114909770817673) (lf 114909770817673)) (node (lf 11879653521) (lf 12080218164) (lf 11879653521) (lf 11879653521)) (node (lf 134704470204565) (lf 8707718963693170966540) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312605488242360368) (lf 1062952877561839658) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1269787) (lf 13825761358) (lf 1269787) (lf 1269787)) (node (lf 3825541145) (lf 8855337980866691924032) (lf 3825541145) (lf 3825541145)) (node (lf 1728667) (lf 9002812830075578630164) (lf 1728667) (lf 1728667)) (node (lf 1024123) (lf 134152364916786) (lf 1024123) (lf 1024123)))) (node (node (node (lf 10134610055) (lf 3178789) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999397) (lf 105562780467216) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893165191) (lf 738678308946083848) (lf 13893165191) (lf 13893165191)) (node (lf 7047274535) (lf 127555966599272) (lf 7047274535) (lf 7047274535))) (node (node (lf 43432789811215) (lf 3391829) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879669927) (lf 8855337958876459368472) (lf 11879669927) (lf 11879669927)) (node (lf 62127843434573) (lf 1098966279404814348) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057823917) (lf 114360215797796) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46732801155093) (lf 3408255) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 113263120072776) (lf 1466419) (lf 1466419)) (node (lf 1777875) (lf 10738581518) (lf 1777875) (lf 1777875)) (node (lf 1085497268139327664) (lf 103365904629808) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 105014166282391) (lf 900827138461597726) (lf 105014166282391) (lf 105014166282391)) (node (lf 139101174472885) (lf 1004392886252634124) (lf 139101174472885) (lf 139101174472885)) (node (lf 794719) (lf 129752305074196) (lf 794719) (lf 794719)) (node (lf 139105067245805) (lf 1099008059235991608) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 1106053) (lf 1148555360443678942) (lf 8781695128555888640080) (lf 1106053)) (node (lf 1008911880453079184) (lf 954862087988478004) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 17114341567) (lf 1099000915631702052) (lf 17114341567) (lf 17114341567)) (node (lf 1013431976446263456) (lf 936839992696242214) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 84122371432581) (lf 3375413) (lf 84122371432581) (lf 84122371432581)) (node (lf 1044931881915941000) (lf 7600959357463881646096) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128107668971721) (lf 747672308692598792) (lf 128107668971721) (lf 128107668971721)) (node (lf 13282160193960214593576) (lf 6494001601647080685604) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 26939175854093) (lf 3473761) (lf 26939175854093) (lf 26939175854093)) (node (lf 855780697633505422) (lf 116558836432926) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 132505178595529) (lf 8560054939110678544396) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194347) (lf 8707718977986822127654) (lf 16175194347) (lf 16175194347))) (node (node (lf 253975) (lf 13087473688) (lf 253975) (lf 253975)) (node (lf 103915996995749) (lf 139652204838996) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564368585) (lf 1071944682177413140) (lf 14564368585) (lf 14564368585)) (node (lf 16980549845) (lf 107763951239216) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 872488965) (lf 3293449) (lf 872488965) (lf 872488965)) (node (lf 95119098552453) (lf 1008916280780783688) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115624304816) (lf 1099000916571226162) (lf 106115624304816) (lf 106115624304816)) (node (lf 1925315) (lf 801737501433020464) (lf 1925315) (lf 1925315))) (node (node (lf 2885804043) (lf 3473729) (lf 2885804043) (lf 2885804043)) (node (lf 59926672416805) (lf 105563317338136) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162629) (lf 104462731952136) (lf 59928820162629) (lf 59928820162629)) (node (lf 8855486620552901755048) (lf 846773497975144484) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 97316511015049) (lf 3162479) (lf 97316511015049) (lf 97316511015049)) (node (lf 62126769446929) (lf 98967589650476) (lf 62126769446929) (lf 62126769446929)) (node (lf 942163) (lf 9002812825677532119052) (lf 942163) (lf 942163)) (node (lf 62129856946257) (lf 846774597889441834) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 84122774184073) (lf 13087604776) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825623079) (lf 7600959370658021179432) (lf 3825623079) (lf 3825623079)) (node (lf 614427) (lf 9002776801278559600660) (lf 614427) (lf 614427)) (node (lf 17114783987) (lf 1098976173398360114) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13221601413) (lf 3375385) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 1144052856904466556) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026937276696404162) (lf 6272523563778688778248) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906709733) (lf 1062947379332612146) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887797105876965343236) (lf 3539273) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130304812916909) (lf 7379454317788934766616) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644899552838074382) (lf 738678309214519308) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9224444023324234301610) (lf 1062939679261130788) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7674638247921714299016) (lf 3449251) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16174686353) (lf 131953475846196) (lf 16174686353) (lf 16174686353)) (node (lf 9002984002601856041108) (lf 107761535320076) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192107185) (lf 114360618450986) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 221195) (lf 15033720928) (lf 221195) (lf 221195)) (node (lf 35737953443865) (lf 1080973869248512072) (lf 35737953443865) (lf 35737953443865)) (node (lf 9224371956932425629850) (lf 936830091722686484) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16980599027) (lf 882809985133166648) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 7305658333200028598407) (lf 3309861) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727649128457) (lf 116557896908816) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874309) (lf 801728703729385480) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 1062953976402378814) (lf 16040927463) (lf 16040927463))) (node (node (lf 87420906365067) (lf 3539285) (lf 87420906365067) (lf 87420906365067)) (node (lf 12819243175) (lf 1134990677303197720) (lf 12819243175) (lf 12819243175)) (node (lf 44535523123217) (lf 6567779557548658819084) (lf 44535523123217) (lf 44535523123217)) (node (lf 9298240007368016167084) (lf 134151425392676) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10182981059645083369476) (lf 3539327) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 133052988022946) (lf 138551887888456) (lf 133052988022946) (lf 133052988022946)) (node (lf 1777815) (lf 846773496498749454) (lf 1777815) (lf 1777815)) (node (lf 16577880243) (lf 1062946276330897456) (lf 16577880243) (lf 16577880243))) (node (node (lf 8191210140627843104910) (lf 1008913529518686238) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 138551351550132) (lf 122606553661476) (lf 138551351550132) (lf 138551351550132)) (node (lf 1843423) (lf 792723705108496420) (lf 1843423) (lf 1843423)) (node (lf 139104664527037) (lf 12752224318) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1597573) (lf 9408965512754617893054) (lf 130855843250256) (lf 1597573)) (node (lf 319523) (lf 1144013272338382900) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 1004400585250062384) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 11141382182) (lf 942183) (lf 942183))) (node (node (lf 110511187435657) (lf 3424567) (lf 110511187435657) (lf 110511187435657)) (node (lf 15772000427) (lf 927820693310636048) (lf 15772000427) (lf 15772000427)) (node (lf 8560226109437932765320) (lf 846770197561163784) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257865) (lf 8560036937906308562980) (lf 15638257865) (lf 15638257865))) (node (node (lf 44533509398543) (lf 3195235) (lf 44533509398543) (lf 44533509398543)) (node (lf 1071961176731336846) (lf 139648580960286) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 132505178595473) (lf 6567833600744187363340) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203907735759) (lf 129753513033766) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671546515) (lf 864780748853870616) (lf 10671546515) (lf 10671546515)) (node (lf 134702322573477) (lf 138554572243056) (lf 134702322573477) (lf 134702322573477)) (node (lf 1843417) (lf 6493992585651732906004) (lf 1843417) (lf 1843417)) (node (lf 16443416757) (lf 114361021104176) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1409392645) (lf 3244301) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113757855906) (lf 113262784528460) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115489988768) (lf 129757338239032) (lf 106115489988768) (lf 106115489988768)) (node (lf 8929278100447367282850) (lf 882802294725836848) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624254603) (lf 3178821) (lf 13624254603) (lf 13624254603)) (node (lf 97318390292621) (lf 116558433779736) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947140) (lf 127552476479496) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960491) (lf 8707655926492527198244) (lf 7449960491) (lf 7449960491))) (node (node (lf 114910844559503) (lf 3342703) (lf 114910844559503) (lf 114910844559503)) (node (lf 11216124835161333661712) (lf 113261241024556) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1728659) (lf 1062926485121597452) (lf 1728659) (lf 1728659)) (node (lf 62129856716849) (lf 103365501976618) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 119307280490633) (lf 13087703092) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228276263) (lf 927833887450169384) (lf 4228276263) (lf 4228276263)) (node (lf 1810643) (lf 7010555462912068419604) (lf 1810643) (lf 1810643)) (node (lf 135256306680024) (lf 104465550524466) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 1006706695) (lf 3490073) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128487) (lf 7600743184681767469072) (lf 57727649128487) (lf 57727649128487)) (node (lf 1026937276495052932) (lf 7674476113383164837896) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443613413) (lf 104464342564920) (lf 16443613413) (lf 16443613413))) (node (node (lf 95117487743109) (lf 3490125) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739076749) (lf 7822194189957278826520) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297862) (lf 801728703997820940) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722466349) (lf 882808892064038948) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1543675923) (lf 3391869) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766673) (lf 12885524544) (lf 106114751766673) (lf 106114751766673)) (node (lf 729111) (lf 129751768203276) (lf 729111) (lf 729111)) (node (lf 132507057856721) (lf 801737494453698608) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1302559) (lf 16912769148) (lf 1302559) (lf 1302559)) (node (lf 8254906419) (lf 1008919572671742028) (lf 8254906419) (lf 8254906419)) (node (lf 8389402717) (lf 12617678868) (lf 8389402717) (lf 8389402717)) (node (lf 1144052860663513322) (lf 12751192120) (lf 1144052860663513322) (lf 1144052860663513322)))) (node (node (node (lf 40134926016521) (lf 3227943) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447402149) (lf 139647641436176) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485877828) (lf 936836692550746120) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577847527) (lf 13154648132) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731956871) (lf 3473751) (lf 9731956871) (lf 9731956871)) (node (lf 16040583345) (lf 8265096191712208519192) (lf 16040583345) (lf 16040583345)) (node (lf 53331750395977) (lf 8707601870102859120652) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135039063399366828) (lf 792724797640802342) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 99516071190661) (lf 878288798419763216) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482805) (lf 15033172044) (lf 1482805) (lf 1482805)) (node (lf 1826967) (lf 129751902421006) (lf 1826967) (lf 1826967)) (node (lf 64329148440629) (lf 882808892869345328) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 106113677910169) (lf 878300894658461736) (lf 106113677910169) (lf 106113677910169)) (node (lf 1564735) (lf 129757338665068) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 855774099891798052) (lf 1843297) (lf 1843297)) (node (lf 1139548161054703804) (lf 15839232108) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 1400995) (lf 1008913531800387648) (lf 1400995) (lf 1400995)) (node (lf 175926223028280) (lf 1004407182319927344) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990885) (lf 103365502828586) (lf 1990885) (lf 1990885))) (node (node (lf 7379382255801213173892) (lf 3359035) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1417261) (lf 8265069165716397735952) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 7010555456314998652936) (lf 1663051) (lf 1663051)) (node (lf 132506789388457) (lf 765702100364902436) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 44533509398537) (lf 3228009) (lf 44533509398537) (lf 44533509398537)) (node (lf 26941055115281) (lf 109962437656616) (lf 26941055115281) (lf 26941055115281)) (node (lf 132506252353681) (lf 7231916387398939181068) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114718443) (lf 846773498377797674) (lf 17114718443) (lf 17114718443))) (node (node (lf 31337759285257) (lf 1008895936929988632) (lf 31337759285257) (lf 31337759285257)) (node (lf 134702859460757) (lf 7379454321087469649950) (lf 134702859460757) (lf 134702859460757)) (node (lf 1777817) (lf 8707601874500905631764) (lf 1777817) (lf 1777817)) (node (lf 134705544077493) (lf 8781713125362212110384) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 4630683653) (lf 3211535) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 1008919577168183374) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 1728700) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 1071953479075741744) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476885643) (lf 3293509) (lf 11476885643) (lf 11476885643)) (node (lf 130303739125925) (lf 139648178307096) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523139655) (lf 720657313635139596) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846266603) (lf 7010564478907416199204) (lf 16846266603) (lf 16846266603))) (node (node (lf 97317584773261) (lf 3482023) (lf 97317584773261) (lf 97317584773261)) (node (lf 12953460909) (lf 138550008840236) (lf 12953460909) (lf 12953460909)) (node (lf 102762089264516544363790356) (lf 1044938477039058956) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129454063665) (lf 855787294702420010) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 972865490711134356) (lf 13423370312) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 3825639465) (lf 8265096202707324796972) (lf 3825639465) (lf 3825639465)) (node (lf 1827019) (lf 96766955749396) (lf 1827019) (lf 1827019)) (node (lf 16510681304) (lf 8781695112063214223410) (lf 16510681304) (lf 16510681304)))) (node (node (node (lf 2617434119) (lf 3440927) (lf 2617434119) (lf 2617434119)) (node (lf 31339370061861) (lf 86871082516496) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893181639) (lf 720654014831771656) (lf 13893181639) (lf 13893181639)) (node (lf 16443547813) (lf 134151156957240) (lf 16443547813) (lf 16443547813))) (node (node (lf 94567664820362) (lf 3457359) (lf 94567664820362) (lf 94567664820362)) (node (lf 8707655931444491223180) (lf 7822230218754297856024) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092016033906830) (lf 882793497290637324) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091627) (lf 12617809956) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12013707411) (lf 3506557) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607913) (lf 131954281152576) (lf 132504104607913) (lf 132504104607913)) (node (lf 974919) (lf 765699907113009166) (lf 974919) (lf 974919)) (node (lf 1085498367919587536) (lf 8707664940288851722288) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10551960982613777367054) (lf 878296495940796446) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1414197357364789274) (lf 1004379691844468744) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 15101305045) (lf 8707908119275567382548) (lf 15101305045) (lf 15101305045)) (node (lf 1711436586065756252) (lf 1062977062656868408) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 79791760605869319544422404) (lf 3195179) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318121808009) (lf 8855193839290336739344) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595147973) (lf 10738532360) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 1071984265401319528) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10671480971) (lf 3440987) (lf 10671480971) (lf 10671480971)) (node (lf 16040419495) (lf 9372026936926361485336) (lf 16040419495) (lf 16040419495)) (node (lf 53331750395921) (lf 6494001588452941152268) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826572574799) (lf 8560081975002093977638) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 810731505810817156) (lf 878307490117713936) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 29140480991253) (lf 116562057658446) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002143725928598) (lf 792721505279934484) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 112434676543674628493180980) (lf 12617908272) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 123708011454623) (lf 1134999476013858856) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362592287) (lf 1004400584444756004) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348688) (lf 1071946882005975076) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2089087) (lf 8707800055974254477374) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 90117) (lf 115457101795695841518534718) (lf 114362363281476) (lf 90117)) (node (lf 864779649745617040) (lf 1080971124496269356) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8523341855) (lf 1062965521542905892) (lf 8523341855) (lf 8523341855)) (node (lf 8302034753247350751392) (lf 801732003874881574) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 92919001325703) (lf 3211569) (lf 92919001325703) (lf 92919001325703)) (node (lf 1044931881915957412) (lf 7379562399781945344016) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 114912455598217) (lf 8560027915313891016712) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807456308923179341512744) (lf 15839002732) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7600770206283894702214) (lf 3375457) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16040583335) (lf 109961766567966) (lf 16040583335) (lf 16040583335)) (node (lf 62128917192721) (lf 846770197829599244) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503584176538450182222) (lf 1044926379994841126) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1237015) (lf 1135014318145765392) (lf 1237015) (lf 1237015)) (node (lf 64325255864341) (lf 123159530176596) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288921) (lf 882793497827508244) (lf 6510288921) (lf 6510288921)) (node (lf 139104664576213) (lf 104465416306736) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1597587) (lf 3178761) (lf 1597587) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 927851487487967304) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115691421857) (lf 950363986925699122) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892547) (lf 1062942981286101034) (lf 1892547) (lf 1892547))) (node (node (lf 1138699) (lf 3375425) (lf 1138699) (lf 1138699)) (node (lf 59926403964965) (lf 92369177608216) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772246155) (lf 9127264264) (lf 15772246155) (lf 15772246155)) (node (lf 16175145129) (lf 93469494558756) (lf 16175145129) (lf 16175145129))) (node (node (lf 97316511015053) (lf 3244397) (lf 97316511015053) (lf 97316511015053)) (node (lf 35737416572945) (lf 131952670539816) (lf 35737416572945) (lf 35737416572945)) (node (lf 8855446076609906933904) (lf 801717703244398604) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9372026984762366017742) (lf 9002803834970951778346) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10330573028832560988168) (lf 10940039198) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1098977826827436180) (lf 9372026940224896368670) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1007699) (lf 6567806583544469602324) (lf 1007699) (lf 1007699)) (node (lf 2023667) (lf 103366038847538) (lf 2023667) (lf 2023667)))) (node (node (node (lf 13221568645) (lf 3195157) (lf 13221568645) (lf 13221568645)) (node (lf 1384489) (lf 1144037463741677664) (lf 1384489) (lf 1384489)) (node (lf 97926681115941660810297348) (lf 14966833214) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 855781796473192498) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217707533) (lf 3424585) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318390243469) (lf 9297870665461944008728) (lf 97318390243469) (lf 97318390243469)) (node (lf 100948774286038799349235726) (lf 8707529812508821061644) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943787) (lf 855774093315080228) (lf 16040943787) (lf 16040943787))) (node (node (lf 114910844559497) (lf 3277173) (lf 114910844559497) (lf 114910844559497)) (node (lf 16174686377) (lf 113261777895476) (lf 16174686377) (lf 16174686377)) (node (lf 9003002018649834406084) (lf 104463000387596) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312604388730732592) (lf 12617859114) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2080595987) (lf 13826023502) (lf 2080595987) (lf 2080595987)) (node (lf 35737953542185) (lf 1008911876090331200) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056395) (lf 97866467393556) (lf 2056395) (lf 2056395)) (node (lf 8523833459) (lf 107764756545592) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 13355835527) (lf 3195173) (lf 13355835527) (lf 13355835527)) (node (lf 57727112224777) (lf 109960827043856) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486430125394151096454) (lf 747685508200841224) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927751) (lf 129754989854828) (lf 7449927751) (lf 7449927751))) (node (node (lf 9961376916589078724614) (lf 3424597) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12819243179) (lf 954846689524023320) (lf 12819243179) (lf 12819243179)) (node (lf 44535523155985) (lf 10738565132) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104396091565) (lf 127554355527716) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10182836929063844724740) (lf 3441023) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 434227) (lf 116561655005256) (lf 434227) (lf 434227)) (node (lf 1827033) (lf 846766899428884494) (lf 1827033) (lf 1827033)) (node (lf 7852679219) (lf 855780690384846896) (lf 7852679219) (lf 7852679219))) (node (node (lf 105014166282383) (lf 107212987531294) (lf 105014166282383) (lf 105014166282383)) (node (lf 139101174472877) (lf 122608164110348) (lf 139101174472877) (lf 139101174472877)) (node (lf 778319) (lf 134150351650836) (lf 778319) (lf 778319)) (node (lf 139105067245757) (lf 15838576696) (lf 139105067245757) (lf 139105067245757))))) (node (node (node (node (lf 1138821) (lf 1148555360443547838) (lf 127557308317776) (lf 1138821)) (node (lf 8265006124671624741008) (lf 1008905283517022260) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 140200686117023) (lf 14161313828) (lf 140200686117023) (lf 140200686117023)) (node (lf 843877) (lf 1044926383753330726) (lf 843877) (lf 843877))) (node (node (lf 92919001325701) (lf 3522869) (lf 92919001325701) (lf 92919001325701)) (node (lf 1400875) (lf 7822320286348798918672) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 8560036922513145774088) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175145191) (lf 747687701855387684) (lf 16175145191) (lf 16175145191))) (node (node (lf 44531361898509) (lf 3490145) (lf 44531361898509) (lf 44531361898509)) (node (lf 1071961176731369638) (lf 123155906297886) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 114912858284177) (lf 8707628891700623392780) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203907735783) (lf 104464745218086) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10268893331) (lf 878288798956634136) (lf 10268893331) (lf 10268893331)) (node (lf 103915996995733) (lf 131956428636256) (lf 103915996995733) (lf 103915996995733)) (node (lf 1777877) (lf 1098966279941685268) (lf 1777877) (lf 1777877)) (node (lf 16980549813) (lf 8560226095687728234544) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1409359877) (lf 3326217) (lf 1409359877) (lf 1409359877)) (node (lf 125905692598437) (lf 1080973874818842696) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115624304800) (lf 14161428530) (lf 106115624304800) (lf 106115624304800)) (node (lf 1925283) (lf 96767761121328) (lf 1925283) (lf 1925283))) (node (node (lf 9597722763) (lf 3506497) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416781) (lf 109961363914776) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388872717) (lf 7674728314962298044424) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 7010555471708161441828) (lf 1925227) (lf 1925227))) (node (node (lf 114908697059465) (lf 3211631) (lf 114908697059465) (lf 114908697059465)) (node (lf 11215908654132547092496) (lf 105564659515436) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1745107) (lf 97865930522636) (lf 1745107) (lf 1745107)) (node (lf 62129856946225) (lf 8707664936990316838954) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 88520954929289) (lf 11544059948) (lf 88520954929289) (lf 88520954929289)) (node (lf 3825623063) (lf 7822320299542938452008) (lf 3825623063) (lf 3825623063)) (node (lf 1007643) (lf 6567833605142233874452) (lf 1007643) (lf 1007643)) (node (lf 17114783975) (lf 11945836594) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11074183301) (lf 3408153) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241189) (lf 83572547584016) (lf 57727112241189) (lf 57727112241189)) (node (lf 954873085387358340) (lf 6493884492663606050824) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443580645) (lf 1098976176351641650) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887797121270128132100) (lf 3375437) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 130304007577741) (lf 7822176175558769311768) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858267791) (lf 747685508469276684) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941613) (lf 1098968476816965668) (lf 1941613) (lf 1941613))) (node (node (lf 7674638256168252850316) (lf 3187075) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 106114751766697) (lf 138550545711156) (lf 106114751766697) (lf 106114751766697)) (node (lf 9003002017000365523092) (lf 114358605185036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192074449) (lf 8707908131370195288106) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671579283) (lf 15033983072) (lf 10671579283) (lf 10671579283)) (node (lf 11511056563710483300376) (lf 8265069196502723313736) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1810525) (lf 1062930883168108564) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 936853181466918968) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1122313) (lf 3326245) (lf 1122313) (lf 1122313)) (node (lf 57728185999369) (lf 123154966773776) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120437257) (lf 87970057486344) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 1098982773421408318) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731956875) (lf 3359063) (lf 9731956875) (lf 9731956875)) (node (lf 11879637135) (lf 8265069170114444247064) (lf 11879637135) (lf 11879637135)) (node (lf 62128917192783) (lf 738667308461096972) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080994218402152620) (lf 6494019617145101828134) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 99516071190675) (lf 878285499884830736) (lf 99516071190675) (lf 99516071190675)) (node (lf 1089970077883973778) (lf 139651399532616) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 2023635) (lf 96766553096206) (lf 2023635) (lf 2023635)) (node (lf 16846315699) (lf 1071953475719856176) (lf 16846315699) (lf 16846315699))) (node (node (lf 8191210140627843072142) (lf 1080971123556745246) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 138551351550124) (lf 122607358967856) (lf 138551351550124) (lf 138551351550124)) (node (lf 1827023) (lf 801730904363253796) (lf 1827023) (lf 1827023)) (node (lf 139104664395965) (lf 13154877508) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 1138823) (lf 3162371) (lf 8781713156148537688168) (lf 1138823)) (node (lf 352291) (lf 1144021519816441908) (lf 352291) (lf 352291)) (node (lf 35738356228145) (lf 122607358115888) (lf 35738356228145) (lf 35738356228145)) (node (lf 106994141370981130044981282) (lf 792727003643379754) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110512261177481) (lf 3522871) (lf 110512261177481) (lf 110512261177481)) (node (lf 129204227498123) (lf 1008885487811264528) (lf 129204227498123) (lf 129204227498123)) (node (lf 8560262138234951729288) (lf 8707628889501600137224) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257833) (lf 91270471270436) (lf 15638257833) (lf 15638257833))) (node (node (lf 26939175837705) (lf 3228003) (lf 26939175837705) (lf 26939175837705)) (node (lf 1071961176328683662) (lf 94569274638376) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 132506252353737) (lf 792710503989641228) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114734831) (lf 130853024677926) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671546503) (lf 878307490654584856) (lf 10671546503) (lf 10671546503)) (node (lf 134702322573461) (lf 139654083887216) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101272217) (lf 6567779561946705330196) (lf 15101272217) (lf 15101272217)) (node (lf 139104664461525) (lf 8707908134668730171440) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 2483134469) (lf 3293453) (lf 2483134469) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 131954482479180) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 565315) (lf 134154579509304) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 936845490254381104) (lf 1876069) (lf 1876069))) (node (node (lf 10403045515) (lf 3195205) (lf 10403045515) (lf 10403045515)) (node (lf 130304007577771) (lf 123155503644696) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344237589254090412032012) (lf 129751499767816) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8255266859) (lf 9002803831672416895012) (lf 8255266859) (lf 8255266859))) (node (node (lf 88520417976457) (lf 3375473) (lf 88520417976457) (lf 88520417976457)) (node (lf 11216124835161333628944) (lf 116559775957036) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1744981) (lf 1098955282677432332) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 1062942977796014122) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 119307817394313) (lf 12886237248) (lf 119307817394313) (lf 119307817394313)) (node (lf 11437512784544570687510) (lf 1080956277062467624) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1810635) (lf 8560081965106489327636) (lf 1810635) (lf 1810635)) (node (lf 16510779624) (lf 8707800049377184710706) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 2617319431) (lf 3522841) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174537) (lf 7822104113566684741648) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 8559919828922833928200) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 114359947362360) (lf 15906676933) (lf 15906676933))) (node (node (lf 774698310208405636) (lf 3359055) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304812884109) (lf 8264916047727113371672) (lf 130304812884109) (lf 130304812884109)) (node (lf 8191291231262545068174) (lf 87970325921804) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68726792233005) (lf 936852087592583204) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3422724115) (lf 3416479) (lf 3422724115) (lf 3422724115)) (node (lf 132504104607917) (lf 113262583201856) (lf 132504104607917) (lf 132504104607917)) (node (lf 680007) (lf 720657313769357326) (lf 680007) (lf 680007)) (node (lf 132507057856689) (lf 846774598292095024) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10551960965571011592206) (lf 16913031292) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228210715) (lf 1080977167783411788) (lf 4228210715) (lf 4228210715)) (node (lf 6241820749) (lf 104463537258516) (lf 6241820749) (lf 6241820749)) (node (lf 2072701) (lf 13153894456) (lf 2072701) (lf 2072701)))) (node (node (node (lf 40134926082057) (lf 3309863) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121824393) (lf 7084306408210998558736) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135164195684672269221896) (lf 1044923083607834632) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911015) (lf 1071971071261786192) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671497359) (lf 3490135) (lf 10671497359) (lf 10671497359)) (node (lf 16040468623) (lf 8855446045267516456984) (lf 16040468623) (lf 16040468623)) (node (lf 62127843418185) (lf 9002749775282748817420) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 846773498109362214) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235077) (lf 878294295977984016) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339638579237) (lf 16107044940) (lf 31339638579237) (lf 31339638579237)) (node (lf 2023623) (lf 738678309751390228) (lf 2023623) (lf 2023623)) (node (lf 68727329169461) (lf 936852088397889584) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 123705863954585) (lf 864783498371137576) (lf 123705863954585) (lf 123705863954585)) (node (lf 532543) (lf 950356289404665892) (lf 532543) (lf 532543)) (node (lf 12986944728738600517712) (lf 936838893184614436) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1139548161054572732) (lf 15973449838) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 1466531) (lf 1080971125838446656) (lf 1466531) (lf 1466531)) (node (lf 175926223028272) (lf 14161412144) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876163) (lf 855777398426681386) (lf 1876163) (lf 1876163))) (node (node (lf 7379454313395251101828) (lf 3391803) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941055131685) (lf 8855364976076177129488) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302231115) (lf 8560081958509419560968) (lf 5302231115) (lf 5302231115)) (node (lf 15638241481) (lf 846770199440212004) (lf 15638241481) (lf 15638241481))) (node (node (lf 10035389090457605750792) (lf 3260777) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 62125695672361) (lf 11274911784) (lf 62125695672361) (lf 62125695672361)) (node (lf 1080987069898670280) (lf 8560081960708442816524) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16040943823) (lf 7010555475006696325162) (lf 16040943823) (lf 16040943823))) (node (node (lf 10330428896601853558792) (lf 1080953530968047640) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 134702322458773) (lf 9371720695450234617886) (lf 134702322458773) (lf 134702322458773)) (node (lf 761931) (lf 9002749779680795328532) (lf 761931) (lf 761931)) (node (lf 9298262528114529304756) (lf 9003074054247129382960) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 4630814725) (lf 3244303) (lf 4630814725) (lf 4630814725)) (node (lf 10847144904496058220550) (lf 1008919579315667022) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1663171) (lf 1540191) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 1098975076840013872) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624500363) (lf 3342661) (lf 13624500363) (lf 13624500363)) (node (lf 103915460059277) (lf 6346391613663047041048) (lf 103915460059277) (lf 103915460059277)) (node (lf 61028331806735) (lf 6272559594774731063308) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726091) (lf 8707664933691781955620) (lf 15906726091) (lf 15906726091))) (node (node (lf 114909770817677) (lf 3506545) (lf 114909770817677) (lf 114909770817677)) (node (lf 11879686289) (lf 139649520484396) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400632852) (lf 1062952875548573708) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510992464) (lf 882808892466692138) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 972861642219094152) (lf 1335372) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3825639449) (lf 900818886621462580) (lf 3825639449) (lf 3825639449)) (node (lf 2056415) (lf 801722101290909716) (lf 2056415) (lf 2056415)) (node (lf 16376463576) (lf 8781713126461723738162) (lf 16376463576) (lf 16376463576)))) (node (node (node (lf 4765048839) (lf 3473695) (lf 4765048839) (lf 4765048839)) (node (lf 26940786647049) (lf 92368640737296) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503794375) (lf 78074452492296) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 1310776) (lf 15369543845) (lf 15369543845))) (node (node (lf 94567463469188) (lf 3539279) (lf 94567463469188) (lf 94567463469188)) (node (lf 8707709976289488486540) (lf 7600959361861928157208) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 936836692819181580) (lf 1712209) (lf 1712209)) (node (lf 132507057873069) (lf 8707718976887310499876) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12013723795) (lf 3539325) (lf 12013723795) (lf 12013723795)) (node (lf 132503030800529) (lf 138551351017536) (lf 132503030800529) (lf 132503030800529)) (node (lf 581655) (lf 792721504877281294) (lf 581655) (lf 581655)) (node (lf 1085498367919587504) (lf 8781451916583824146480) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 86441664369572064459407374) (lf 810737553727979550) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1414197357364723738) (lf 14161084424) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 16980386013) (lf 8781695095570539806740) (lf 16980386013) (lf 16980386013)) (node (lf 1711436586065690716) (lf 1071984262045827128) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 79791760605869320014209030) (lf 3244331) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128104984289445) (lf 7379472327789397770256) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107132035271) (lf 6125057697579801018376) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 1099005863165591656) (lf 1908841) (lf 1908841))) (node (node (lf 113810124955787) (lf 3473755) (lf 113810124955787) (lf 113810124955787)) (node (lf 12819193999) (lf 92369580261406) (lf 12819193999) (lf 12819193999)) (node (lf 62127843418129) (lf 8560036924712169029644) (lf 62127843418129) (lf 62127843418129)) (node (lf 13503584177088541573222) (lf 96768163708966) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 954846693886673028) (lf 900827137522073616) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64324987412517) (lf 123159127523406) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510288981) (lf 801728704534691860) (lf 6510288981) (lf 6510288981)) (node (lf 13724936101521842143284) (lf 7231979457584931782704) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 106113677861009) (lf 1144021519011135528) (lf 106113677861009) (lf 106113677861009)) (node (lf 8523358271) (lf 116009483042852) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457315920) (lf 1098968479770247204) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14093884496544902529118) (lf 114361960628286) (lf 14093884496544902529118) (lf 14093884496544902529118)))))) (node (node (node (node (node (lf 90119) (lf 140204578889919) (lf 129755526299716) (lf 90119)) (node (lf 1008894837821472912) (lf 1135014320024813612) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8523341855) (lf 1062972118612672548) (lf 8523341855) (lf 8523341855)) (node (lf 1013431976714764448) (lf 91270202982438) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 110511187370119) (lf 3244337) (lf 110511187370119) (lf 110511187370119)) (node (lf 8560081976655523119240) (lf 8855301925681393827856) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107668906181) (lf 90169080578056) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282128667113555558440) (lf 15973220462) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1187857) (lf 3408225) (lf 1187857) (lf 1187857)) (node (lf 16040386703) (lf 10603823134) (lf 16040386703) (lf 16040386703)) (node (lf 101553901283135817486237712) (lf 7010528436916257636364) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140203907735787) (lf 11140530214) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2080579607) (lf 1144021517400522768) (lf 2080579607) (lf 2080579607)) (node (lf 64324987297813) (lf 131955623329876) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973286937) (lf 1044923084413141012) (lf 5973286937) (lf 5973286937)) (node (lf 139104664576181) (lf 7674728336952530599984) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 7158066364012550996100) (lf 3211529) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 954873085252239432) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115557105825) (lf 1062972119552196658) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892515) (lf 1098971778305130538) (lf 1892515) (lf 1892515))) (node (node (lf 1006739467) (lf 3408193) (lf 1006739467) (lf 1006739467)) (node (lf 59926403964941) (lf 94568200896536) (lf 59926403964941) (lf 59926403964941)) (node (lf 1053955576127045770) (lf 12617580552) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132506789159081) (lf 6567833613938326896676) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 114908697059469) (lf 3309933) (lf 114908697059469) (lf 114908697059469)) (node (lf 62126769446953) (lf 138549740404776) (lf 62126769446953) (lf 62126769446953)) (node (lf 1080987069898621072) (lf 7010564465713276665868) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1974385) (lf 96768432144426) (lf 1974385) (lf 1974385))) (node (node (lf 10330573028832560971784) (lf 13087522846) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1098981675319459988) (lf 8855301938875533361192) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 679963) (lf 765693304271880212) (lf 679963) (lf 679963)) (node (lf 2089207) (lf 855781789896474674) (lf 2089207) (lf 2089207)))) (node (node (node (lf 10000375941) (lf 3277077) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663461) (lf 1135039060579942512) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681115943859833552900) (lf 720652915320127496) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 936846589766008882) (lf 7852564517) (lf 7852564517))) (node (node (lf 42334217674757) (lf 3457353) (lf 42334217674757) (lf 42334217674757)) (node (lf 130304007577765) (lf 6641584554839210524696) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929465358) (lf 9002677717688710758412) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250155) (lf 936838887815708708) (lf 16846250155) (lf 16846250155))) (node (node (lf 114910844690577) (lf 3309941) (lf 114910844690577) (lf 114910844690577)) (node (lf 12953460881) (lf 116560312827956) (lf 12953460881) (lf 12953460881)) (node (lf 8117540287063797563540) (lf 7674728317161321299980) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107241) (lf 104465013653546) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2080595979) (lf 14228414548) (lf 2080595979) (lf 2080595979)) (node (lf 35737953542169) (lf 927851479636213832) (lf 35737953542169) (lf 35737953542169)) (node (lf 1663131) (lf 103364025581588) (lf 1663131) (lf 1663131)) (node (lf 1040507) (lf 129754989428792) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11208417415) (lf 3227941) (lf 11208417415) (lf 11208417415)) (node (lf 31339370061833) (lf 9664299024) (lf 31339370061833) (lf 31339370061833)) (node (lf 1646665) (lf 765699906710355976) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 1540256) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961593089371192508422) (lf 3473749) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11879669903) (lf 1008889885857775640) (lf 11879669903) (lf 11879669903)) (node (lf 53331750412361) (lf 6272631652368769122316) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127590573) (lf 9003074047650059616292) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10182981044251920580612) (lf 3473791) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 133602810945683) (lf 123158724870216) (lf 133602810945683) (lf 133602810945683)) (node (lf 1777863) (lf 90169483231246) (lf 1777863) (lf 1777863)) (node (lf 111830139851395719213236274) (lf 936845484885475376) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 8191075032088930599054) (lf 954870333990141982) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139100905971885) (lf 14161117196) (lf 139100905971885) (lf 139100905971885)) (node (lf 1040479) (lf 747687708834709540) (lf 1040479) (lf 1040479)) (node (lf 139105067180221) (lf 16375513144) (lf 139105067180221) (lf 139105067180221))))) (node (node (node (node (lf 1204357) (lf 1148555359906676926) (lf 8781713142954398154832) (lf 1204357)) (node (lf 1008911880453030032) (lf 1008913530995081268) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 17114325151) (lf 950373881725190182) (lf 17114325151) (lf 17114325151)) (node (lf 876645) (lf 1062940782262845478) (lf 876645) (lf 876645))) (node (node (lf 110511187370117) (lf 3359031) (lf 110511187370117) (lf 110511187370117)) (node (lf 10994736873683535806474) (lf 8265042144118633463824) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8560262142083443769540) (lf 91268592222216) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789404873) (lf 846768000416923684) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 26939175854089) (lf 3514795) (lf 26939175854089) (lf 26939175854089)) (node (lf 1071953479747289230) (lf 131951999451166) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 132506252353743) (lf 9002776796880513089548) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192058063) (lf 114360350015526) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671562903) (lf 756694357796782104) (lf 10671562903) (lf 10671562903)) (node (lf 134702859460787) (lf 138553498501216) (lf 134702859460787) (lf 134702859460787)) (node (lf 14564368537) (lf 10738630676) (lf 14564368537) (lf 14564368537)) (node (lf 16443547861) (lf 8707800048277673082928) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 2483101701) (lf 3178765) (lf 2483101701) (lf 2483101701)) (node (lf 125906229469349) (lf 1135017070347386952) (lf 125906229469349) (lf 125906229469349)) (node (lf 869299194305052832) (lf 116011227922488) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1990851) (lf 103365905481776) (lf 1990851) (lf 1990851))) (node (node (lf 10403029131) (lf 3522881) (lf 10403029131) (lf 10403029131)) (node (lf 59926403915789) (lf 10201169944) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 107761266884616) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 7674638258362913259556) (lf 7449976939) (lf 7449976939))) (node (node (lf 97317584773263) (lf 3244399) (lf 97317584773263) (lf 97317584773263)) (node (lf 11216124835161333661736) (lf 109962706092076) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1728707) (lf 103363488710668) (lf 1728707) (lf 1728707)) (node (lf 62129856913489) (lf 9002812842170206535722) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88520954912905) (lf 13087637548) (lf 88520954912905) (lf 88520954912905)) (node (lf 4228325415) (lf 8265042157312772997160) (lf 4228325415) (lf 4228325415)) (node (lf 104576584825608356753915930) (lf 792714902036152340) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577896681) (lf 12617924658) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 13221666949) (lf 3424537) (lf 13221666949) (lf 13221666949)) (node (lf 31339370061863) (lf 7379382255796850196496) (lf 31339370061863) (lf 31339370061863)) (node (lf 1026930679425286276) (lf 846753704886501384) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241477) (lf 11946688562) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887797121270329483268) (lf 3391821) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 103915460010125) (lf 8264898033328603856920) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967695) (lf 765699906978791436) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727060930637) (lf 11006312484) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7674638256168252850312) (lf 3219847) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 97318390276241) (lf 139650057355316) (lf 97318390276241) (lf 97318390276241)) (node (lf 729159) (lf 127552744914956) (lf 729159) (lf 729159)) (node (lf 132507192074417) (lf 9003074050948594499626) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10671579275) (lf 16107462768) (lf 10671579275) (lf 10671579275)) (node (lf 4228276267) (lf 8855365006862502707272) (lf 4228276267) (lf 4228276267)) (node (lf 6510321749) (lf 1098959680723943444) (lf 6510321749) (lf 6510321749)) (node (lf 17114816755) (lf 1062953972912341048) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 22541666230281) (lf 3162407) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318121824421) (lf 131951059927056) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729259970569) (lf 103364831543304) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 12751994942) (lf 15638257863) (lf 15638257863))) (node (node (lf 113809185431691) (lf 3408215) (lf 113809185431691) (lf 113809185431691)) (node (lf 16040468647) (lf 8855364980474223640600) (lf 16040468647) (lf 16040468647)) (node (lf 53331750412305) (lf 846766899294666764) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135039063399415980) (lf 846770199574429734) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 117108257235091) (lf 10939924496) (lf 117108257235091) (lf 117108257235091)) (node (lf 1089970077883973778) (lf 13825065036) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1728663) (lf 12617629710) (lf 1728663) (lf 1728663)) (node (lf 9224480056519836713138) (lf 1098975073886732336) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8191210140077751713934) (lf 1135014319085289502) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 138551150149804) (lf 116012436684880) (lf 138551150149804) (lf 138551150149804)) (node (lf 2089183) (lf 90170691354660) (lf 2089183) (lf 2089183)) (node (lf 139104127525053) (lf 13960183888) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 129757942218856) (lf 1204359)) (node (lf 1351843) (lf 900827140743299136) (lf 1351843) (lf 1351843)) (node (lf 1441187619047669808) (lf 122608164405296) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892581) (lf 801734202898137130) (lf 1892581) (lf 1892581))) (node (node (lf 110512261243017) (lf 3178809) (lf 110512261243017) (lf 110512261243017)) (node (lf 15771984011) (lf 1080943082922934288) (lf 15771984011) (lf 15771984011)) (node (lf 8560262142083443769480) (lf 792708304966385672) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108608430249) (lf 6494019616045590200356) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 44531361882121) (lf 3178857) (lf 44531361882121) (lf 44531361882121)) (node (lf 1450033) (lf 98967321215016) (lf 1450033) (lf 1450033)) (node (lf 123709085524113) (lf 846773496364531724) (lf 123709085524113) (lf 123709085524113)) (node (lf 16175194319) (lf 6567833617236861780010) (lf 16175194319) (lf 16175194319))) (node (node (lf 711652314142883974) (lf 900827138058944536) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 103915996881045) (lf 139654889193596) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777865) (lf 738671706507608084) (lf 1777865) (lf 1777865)) (node (lf 139104664461493) (lf 8781695110963702595632) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4630618117) (lf 3326221) (lf 4630618117) (lf 4630618117)) (node (lf 8412526037914533249156) (lf 138551552344140) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 581699) (lf 1728568) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 1044931881311469616) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476787339) (lf 3227973) (lf 11476787339) (lf 11476787339)) (node (lf 103915460059301) (lf 131951596797976) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939109294114947084) (lf 134149546344456) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7181262891) (lf 96768029491236) (lf 7181262891) (lf 7181262891))) (node (node (lf 97316510998665) (lf 3408241) (lf 97316510998665) (lf 97316510998665)) (node (lf 91882494649641645356941328) (lf 123156845821996) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 64327135043605) (lf 9395699724) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695729) (lf 1098971775351849002) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 720660063086346376) (lf 13087801408) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11437512784544570589206) (lf 810742496027377708) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 2056413) (lf 8707655917696434176020) (lf 2056413) (lf 2056413)) (node (lf 16510779608) (lf 114361155321906) (lf 16510779608) (lf 16510779608)))) (node (node (node (lf 2617368583) (lf 3359007) (lf 2617368583) (lf 2617368583)) (node (lf 57728185999399) (lf 8264825971336519286800) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302198343) (lf 8707493781512778776584) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 127554087092280) (lf 15906676901) (lf 15906676901))) (node (node (lf 79174300680324) (lf 3408207) (lf 79174300680324) (lf 79174300680324)) (node (lf 6936768500368374268044) (lf 9371720692151699734552) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125297806) (lf 103364831576076) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110016824881924623630630956) (lf 1044938478649671716) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10134659219) (lf 3441021) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833297) (lf 116561118134336) (lf 132503030833297) (lf 132503030833297)) (node (lf 679959) (lf 738678309348737038) (lf 679959) (lf 679959)) (node (lf 132507057660081) (lf 7010564485504485965872) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10551960982613777399830) (lf 17046986878) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1414164371210584090) (lf 1080987063388209228) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 8389369941) (lf 7674728321559367811092) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050675347548) (lf 1062963868517138488) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 79790579942186610048679940) (lf 3326247) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289447) (lf 756683907336044560) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135754527527676485877768) (lf 1062937482117349384) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781927) (lf 13959954512) (lf 16577781927) (lf 16577781927))) (node (node (lf 113810124972175) (lf 3359067) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819194023) (lf 9298167903037351002136) (lf 12819194023) (lf 12819194023)) (node (lf 44535388905489) (lf 90169349013516) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826572574827) (lf 7010555472807673069606) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117110136316053) (lf 878296495001272336) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638579221) (lf 16912449612) (lf 31339638579221) (lf 31339638579221)) (node (lf 1630359) (lf 747685509006147604) (lf 1630359) (lf 1630359)) (node (lf 13724936101522781798452) (lf 1044938479454978096) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 106113677910161) (lf 900827139132686376) (lf 106113677910161) (lf 106113677910161)) (node (lf 4362592287) (lf 1004399484933111844) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600517712) (lf 1044925284241702948) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1139548160517701820) (lf 16376103028) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1335435) (lf 3326211) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 1135014321366990912) (lf 1351717) (lf 1351717)) (node (lf 1441187619047669808) (lf 14966718512) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876131) (lf 882798996190953514) (lf 1876131) (lf 1876131))) (node (node (lf 7379454317793297612932) (lf 3506491) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941055131661) (lf 8855446040869469945872) (lf 26941055131661) (lf 26941055131661)) (node (lf 5167996939) (lf 96766150443016) (lf 5167996939) (lf 5167996939)) (node (lf 15638241449) (lf 7010528450110397169700) (lf 15638241449) (lf 15638241449))) (node (node (lf 10035389090457605734408) (lf 3309929) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 35737416605713) (lf 113260972589096) (lf 35737416605713) (lf 35737416605713)) (node (lf 1008921229322158224) (lf 8707655913298387664908) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 140203773452495) (lf 7231916403891613597738) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10330573011789929414664) (lf 1080971123154092056) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 846776247694688404) (lf 8265006123018195828766) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1007709) (lf 90169885884436) (lf 1007709) (lf 1007709)) (node (lf 2023543) (lf 129754184122416) (lf 2023543) (lf 2023543)))) (node (node (node (lf 9463472261) (lf 3293455) (lf 9463472261) (lf 9463472261)) (node (lf 11342766215) (lf 1080980471888609364) (lf 11342766215) (lf 11342766215)) (node (lf 1613893) (lf 1827004) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 11812470832) (lf 7852630117) (lf 7852630117))) (node (node (lf 7453250302387237781643) (lf 3342663) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884139) (lf 7600770210677578252312) (lf 130304812884139) (lf 130304812884139)) (node (lf 61028197556239) (lf 6493920523659648335884) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906726059) (lf 9002812838871671652388) (lf 15906726059) (lf 15906726059))) (node (node (lf 114910844559501) (lf 3359091) (lf 114910844559501) (lf 114910844559501)) (node (lf 16174686381) (lf 105565196386356) (lf 16174686381) (lf 16174686381)) (node (lf 134704738771141) (lf 12617613324) (lf 134704738771141) (lf 134704738771141)) (node (lf 111225344864161882050265136) (lf 936852087995236394) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 972865490711134344) (lf 1597516) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4362543145) (lf 954862082686812212) (lf 4362543145) (lf 4362543145)) (node (lf 1728715) (lf 7010564470111323176980) (lf 1728715) (lf 1728715)) (node (lf 2056315) (lf 9003074055346641010738) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9597689991) (lf 3490079) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128485) (lf 94567664025616) (lf 57727649128485) (lf 57727649128485)) (node (lf 13490512007) (lf 720657313366704136) (lf 13490512007) (lf 13490512007)) (node (lf 1892455) (lf 107764757299268) (lf 1892455) (lf 1892455))) (node (node (lf 94567664820356) (lf 3244369) (lf 94567664820356) (lf 94567664820356)) (node (lf 8707709974640019669132) (lf 7822320290746845429784) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523156041) (lf 1044923083876270092) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127639725) (lf 104464611000356) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607889) (lf 139650862661696) (lf 132504104607889) (lf 132504104607889)) (node (lf 974871) (lf 87970460139534) (lf 974871) (lf 974871)) (node (lf 1085498367919390896) (lf 9002812845468741419056) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 88521357615247) (lf 878300893987373086) (lf 88521357615247) (lf 88521357615247)) (node (lf 11585104751532353863706) (lf 1004380791624548364) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 16980353237) (lf 8781713109969049321492) (lf 16980353237) (lf 16980353237)) (node (lf 14020088513050675347548) (lf 15570108472) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 79791760605869320014209028) (lf 3309867) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 128104447385737) (lf 774698305845559312) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455614601) (lf 6493992579054663139336) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129453998121) (lf 15570567272) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13892706443) (lf 3490139) (lf 13892706443) (lf 13892706443)) (node (lf 16040583339) (lf 94568603549726) (lf 16040583339) (lf 16040583339)) (node (lf 62128917192777) (lf 6494019602851450667020) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503521126143666995278) (lf 801731996895559718) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 954862087250813074) (lf 107212048007184) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 64324987412501) (lf 131955220676686) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973385289) (lf 87970862792724) (lf 5973385289) (lf 5973385289)) (node (lf 16980549875) (lf 8560145030894435418160) (lf 16980549875) (lf 16980549875))) (node (node (lf 123705863905425) (lf 810742501865848876) (lf 123705863905425) (lf 123705863905425)) (node (lf 69823350956063) (lf 122606552809508) (lf 69823350956063) (lf 69823350956063)) (node (lf 123709890896033) (lf 11007164452) (lf 123709890896033) (lf 123709890896033)) (node (lf 14093884496544902398014) (lf 127556100358206) (lf 14093884496544902398014) (lf 14093884496544902398014)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 140204578824383) (lf 8707908152260916215888) (lf 77978150488493595035746308)) (node (lf 1008911880453079192) (lf 864790095440904244) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953575583) (lf 1098994318561935396) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976714698912) (lf 103365234393126) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 110512261111943) (lf 3309873) (lf 110512261111943) (lf 110512261111943)) (node (lf 1044931881915957384) (lf 900799095412162576) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128106595131529) (lf 6494001586253917896712) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960348811304) (lf 16375873652) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 9346855575561) (lf 3440993) (lf 9346855575561) (lf 9346855575561)) (node (lf 16040583311) (lf 113260301500446) (lf 16040583311) (lf 16040583311)) (node (lf 123709085573321) (lf 7231889365801174908940) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192090831) (lf 12617826342) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 204823) (lf 10939990040) (lf 204823) (lf 204823)) (node (lf 11363716797751741530132) (lf 138552693194836) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 15101272277) (lf 1062937482922655764) (lf 15101272277) (lf 15101272277)) (node (lf 16980549861) (lf 8707746005082144538672) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1089541) (lf 3227913) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 1008916278633300040) (lf 99517413531813) (lf 99517413531813)) (node (lf 869299194305052832) (lf 1098994319501459506) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1990891) (lf 11409817642) (lf 1990891) (lf 1990891))) (node (node (lf 2885787659) (lf 3440961) (lf 2885787659) (lf 2885787659)) (node (lf 26941055082509) (lf 98966247473176) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 7231979435594699227144) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638012073) (lf 792723698129174564) (lf 15638012073) (lf 15638012073))) (node (node (lf 88520417992841) (lf 3342701) (lf 88520417992841) (lf 88520417992841)) (node (lf 62125695639569) (lf 139649252048936) (lf 62125695639569) (lf 62125695639569)) (node (lf 696403) (lf 8707664920497642422284) (lf 696403) (lf 696403)) (node (lf 62129856946281) (lf 801734195918815274) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88520954929301) (lf 11275624488) (lf 88520954929301) (lf 88520954929301)) (node (lf 4228325427) (lf 900812289551695912) (lf 4228325427) (lf 4228325427)) (node (lf 1007691) (lf 8707628896098669903892) (lf 1007691) (lf 1007691)) (node (lf 2023655) (lf 1062947375842525234) (lf 2023655) (lf 2023655)))) (node (node (node (lf 11074117765) (lf 3293461) (lf 11074117765) (lf 11074117765)) (node (lf 31338833174565) (lf 1144046259834699888) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377215173) (lf 6124949611188743929864) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 1044932980823097394) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887652990688889487364) (lf 3490121) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915728511117) (lf 7084306412609045069848) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929432590) (lf 81373255860236) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15772246187) (lf 1044925280483213348) (lf 15772246187) (lf 15772246187))) (node (node (lf 6493974569610265067656) (lf 3252619) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16174817457) (lf 123157382692916) (lf 16174817457) (lf 16174817457)) (node (lf 9003002018649834406036) (lf 8707745985290935238668) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107217) (lf 8707746001783609655338) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 253979) (lf 14228676692) (lf 253979) (lf 253979)) (node (lf 31339638497305) (lf 1008916274136842312) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056347) (lf 855765297222058004) (lf 2056347) (lf 2056347)) (node (lf 17114833147) (lf 1540152) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13356032135) (lf 3260709) (lf 13356032135) (lf 13356032135)) (node (lf 57728186064937) (lf 113259361976336) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729259987013) (lf 792721504474628104) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 936853186835775550) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961593097067773902854) (lf 3490133) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 16040468651) (lf 1080947480969445400) (lf 16040468651) (lf 16040468651)) (node (lf 62127843434569) (lf 6493992581253686394892) (lf 62127843434569) (lf 62127843434569)) (node (lf 1135039063399416036) (lf 129753378816036) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 83418980840614172431630340) (lf 3506559) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 98968060313746) (lf 131954818023496) (lf 98968060313746) (lf 98968060313746)) (node (lf 2023641) (lf 846770197963816974) (lf 2023641) (lf 2023641)) (node (lf 16443662515) (lf 1044931877552980016) (lf 16443662515) (lf 16443662515))) (node (node (lf 8191210140627843104918) (lf 1008895937332641822) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105565801316524) (lf 116009483894820) (lf 105565801316524) (lf 105565801316524)) (node (lf 778271) (lf 765702107344224292) (lf 778271) (lf 778271)) (node (lf 139104664527069) (lf 936853188714823742) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1335429) (lf 1148553160883421374) (lf 129756331606096) (lf 1335429)) (node (lf 303139) (lf 1135014320561684532) (lf 303139) (lf 303139)) (node (lf 139650863194270) (lf 122608164356138) (lf 139650863194270) (lf 139650863194270)) (node (lf 876647) (lf 1098969579281874982) (lf 876647) (lf 876647))) (node (node (lf 92919001391241) (lf 3408183) (lf 92919001391241) (lf 92919001391241)) (node (lf 11611234443) (lf 8855337954478412857360) (lf 11611234443) (lf 11611234443)) (node (lf 7969930299079227113608) (lf 6494019600652427411464) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789404841) (lf 7674593222366639472676) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 44531361898505) (lf 3539297) (lf 44531361898505) (lf 44531361898505)) (node (lf 1071961176731369614) (lf 138549069316126) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 123709085573265) (lf 93467883945996) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194343) (lf 127554489745446) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268893319) (lf 878294296514854936) (lf 10268893319) (lf 10268893319)) (node (lf 99517816152213) (lf 139653010145376) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272265) (lf 6272631656766815633428) (lf 15101272265) (lf 15101272265)) (node (lf 16443547829) (lf 8781587024572645507120) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4630585349) (lf 3195149) (lf 4630585349) (lf 4630585349)) (node (lf 6641602578041397330052) (lf 1144024269602144328) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115624206496) (lf 116012436029496) (lf 106115624206496) (lf 106115624206496)) (node (lf 1597603) (lf 855780696961564720) (lf 1597603) (lf 1597603))) (node (node (lf 11476770955) (lf 3547567) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511147) (lf 113259898847256) (lf 103915728511147) (lf 103915728511147)) (node (lf 59928551661581) (lf 114358336749576) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742763) (lf 8560081973902582349860) (lf 7315742763) (lf 7315742763))) (node (node (lf 114909770817679) (lf 3285391) (lf 114909770817679) (lf 114909770817679)) (node (lf 11216124826914660876304) (lf 11543347244) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1990867) (lf 882782497342423052) (lf 1990867) (lf 1990867)) (node (lf 62129856913457) (lf 97867943788586) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 119307817394325) (lf 12080930868) (lf 119307817394325) (lf 119307817394325)) (node (lf 7986421799) (lf 9371846801737359360040) (lf 7986421799) (lf 7986421799)) (node (lf 1827037) (lf 846773496901402644) (lf 1827037) (lf 1827037)) (node (lf 16443580633) (lf 8707718984583891894322) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 13221798021) (lf 3473689) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663433) (lf 684626313297985552) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670170696942895236) (lf 7010393326728413020168) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 12617777208) (lf 15638241445) (lf 15638241445))) (node (node (lf 95117487743115) (lf 3457357) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304812884133) (lf 774702703892070424) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405532717199) (lf 792721504743063564) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727060930605) (lf 855787294299766820) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7674638256168252833928) (lf 3375485) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030833321) (lf 109964048269376) (lf 132503030833321) (lf 132503030833321)) (node (lf 974937) (lf 9003074034455920082956) (lf 974937) (lf 974937)) (node (lf 132507191877809) (lf 129753781469226) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 86871821664394) (lf 16107724912) (lf 86871821664394) (lf 86871821664394)) (node (lf 4228276251) (lf 8855446071655795523656) (lf 4228276251) (lf 4228276251)) (node (lf 6510321741) (lf 9932570644) (lf 6510321741) (lf 6510321741)) (node (lf 17114816747) (lf 1098982770468175928) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 40133852274697) (lf 3211559) (lf 40133852274697) (lf 40133852274697)) (node (lf 92919941079177) (lf 138548129792016) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874249) (lf 882793497022201864) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 1062957274937262148) (lf 15638257831) (lf 15638257831))) (node (node (lf 87420906365063) (lf 3424599) (lf 87420906365063) (lf 87420906365063)) (node (lf 12819243151) (lf 9298086838244058185752) (lf 12819243151) (lf 12819243151)) (node (lf 62127843434513) (lf 7010501415318493364236) (lf 62127843434513) (lf 62127843434513)) (node (lf 1135037413930598572) (lf 8707628905994274553894) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117110136283283) (lf 13087408144) (lf 117110136283283) (lf 117110136283283)) (node (lf 133052920774802) (lf 14227767372) (lf 133052920774802) (lf 133052920774802)) (node (lf 2023647) (lf 114358739402766) (lf 2023647) (lf 2023647)) (node (lf 2007157) (lf 11811618864) (lf 2007157) (lf 2007157))) (node (node (lf 88521357598865) (lf 1144021518340046878) (lf 88521357598865) (lf 88521357598865)) (node (lf 1135012671898681516) (lf 122609506451536) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1826975) (lf 103365100175396) (lf 1826975) (lf 1826975)) (node (lf 1139548161054703836) (lf 15570796648) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 130857722298476) (lf 1335431)) (node (lf 1368227) (lf 954870336271843392) (lf 1368227) (lf 1368227)) (node (lf 1441187619047669808) (lf 950363986791481392) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925349) (lf 93469226237994) (lf 1925349) (lf 1925349))) (node (node (lf 6198790635083801870468) (lf 3277113) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1053936882281627786) (lf 1143993478645645328) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262142083443753096) (lf 846773496096096264) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175145189) (lf 6567806592340562624548) (lf 16175145189) (lf 16175145189))) (node (node (lf 44533509398541) (lf 3211625) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416605737) (lf 105564391079976) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178546321) (lf 7010555458514021908492) (lf 132505178546321) (lf 132505178546321)) (node (lf 140203773485263) (lf 792726996664057898) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1253401) (lf 954870333587488792) (lf 1253401) (lf 1253401)) (node (lf 134702859460773) (lf 6641584558137745408030) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564270233) (lf 7010501419716539875348) (lf 14564270233) (lf 14564270233)) (node (lf 139104664330421) (lf 127555160834096) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 2483200005) (lf 3162383) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 139651063988300) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 1540179) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 1062946279820984368) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624270987) (lf 3260741) (lf 13624270987) (lf 13624270987)) (node (lf 95119232770189) (lf 138548666662936) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 78074720927756) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 801730897383931940) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697043081) (lf 3457393) (lf 114908697043081) (lf 114908697043081)) (node (lf 11879686313) (lf 131952938975276) (lf 11879686313) (lf 11879686313)) (node (lf 102762974726248130400632900) (lf 882808890453426188) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722499121) (lf 11408965674) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7969714099905612644488) (lf 13423108168) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362543157) (lf 9297969755648862617644) (lf 4362543157) (lf 4362543157)) (node (lf 1810587) (lf 8781442893991406600212) (lf 1810587) (lf 1810587)) (node (lf 135256306680024) (lf 8707908135768241799218) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 4764852231) (lf 3408159) (lf 4764852231) (lf 4764852231)) (node (lf 57727112241161) (lf 8855121781696298680336) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217785703672605851654) (lf 76974940848136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547845) (lf 129753110380600) (lf 16443547845) (lf 16443547845))) (node (node (lf 774698310208405636) (lf 3440975) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488486564) (lf 7379508360984463310872) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125265038) (lf 855771899526365196) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110016382146554406048989228) (lf 1062952877159186468) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10403094675) (lf 3473789) (lf 10403094675) (lf 10403094675)) (node (lf 106114751733905) (lf 123158187999296) (lf 106114751733905) (lf 106114751733905)) (node (lf 778263) (lf 747685508603494414) (lf 778263) (lf 778263)) (node (lf 132506789224625) (lf 8560090987698906873904) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10551960982613777399822) (lf 17047249022) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1414197357364789290) (lf 8855446074954330406990) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 8389369933) (lf 114359142055956) (lf 8389369933) (lf 8389369933)) (node (lf 1711436586065756268) (lf 13959299128) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 79791760605864921497911300) (lf 3162411) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447402121) (lf 7822176171160722800656) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485861384) (lf 1098966279136378888) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15503777959) (lf 1062977066146562152) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892722831) (lf 3391835) (lf 13892722831) (lf 13892722831)) (node (lf 11476983951) (lf 9298239960631389061144) (lf 11476983951) (lf 11476983951)) (node (lf 62128917192781) (lf 6272640659568023879692) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574823) (lf 7674638259462424887334) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117110136283269) (lf 878300893047848976) (lf 117110136283269) (lf 117110136283269)) (node (lf 64325255864371) (lf 17046683724) (lf 64325255864371) (lf 64325255864371)) (node (lf 2023575) (lf 765699907515662356) (lf 2023575) (lf 2023575)) (node (lf 13724904574675183108148) (lf 1062952877964492848) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 123705863954577) (lf 1008913530189774888) (lf 123705863954577) (lf 123705863954577)) (node (lf 8523358271) (lf 950357388916310052) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348696) (lf 1062939682751217700) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1139544861982818492) (lf 107764890763326) (lf 1139544861982818492) (lf 1139544861982818492))))) (node (node (node (node (lf 1597579) (lf 3350935) (lf 1597579) (lf 1597579)) (node (lf 88253503491431971867082756) (lf 1144021520621748288) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 175926222979120) (lf 116010422566962) (lf 175926222979120) (lf 175926222979120)) (node (lf 1925351) (lf 936842191719497770) (lf 1925351) (lf 1925351))) (node (node (lf 7379454317793767399558) (lf 3522875) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59926672416811) (lf 9298239956233342550032) (lf 59926672416811) (lf 59926672416811)) (node (lf 15772278987) (lf 855758700152291336) (lf 15772278987) (lf 15772278987)) (node (lf 128108474212521) (lf 8707628904894762926116) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 79724190736521) (lf 3342697) (lf 79724190736521) (lf 79724190736521)) (node (lf 62126769446957) (lf 116559507521576) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080978823360086160) (lf 9002803818478277361676) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 17114718439) (lf 8560081977201117233194) (lf 17114718439) (lf 17114718439))) (node (node (lf 10330573028832560988180) (lf 1135014318682636312) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1098981675319574692) (lf 9371810767442782191646) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 761883) (lf 747678905762365460) (lf 761883) (lf 761883)) (node (lf 8523800691) (lf 130853695766576) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 10000343173) (lf 3522833) (lf 10000343173) (lf 10000343173)) (node (lf 15503532199) (lf 1144030866671910996) (lf 15503532199) (lf 15503532199)) (node (lf 46734412161093) (lf 950373883335802942) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 97867272749106) (lf 7315693637) (lf 7315693637))) (node (node (lf 1155085) (lf 3375433) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 8264852997332330070040) (lf 130303739125901) (lf 130303739125901)) (node (lf 61028197523471) (lf 6567707499954620760076) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846282987) (lf 97867541135396) (lf 16846282987) (lf 16846282987))) (node (node (lf 97317584773257) (lf 3195253) (lf 97317584773257) (lf 97317584773257)) (node (lf 12953460905) (lf 109963242962996) (lf 12953460905) (lf 12953460905)) (node (lf 121510330671253) (lf 7231979437793722482700) (lf 121510330671253) (lf 121510330671253)) (node (lf 13577312605488510795824) (lf 1044938479052324906) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 972865490711117960) (lf 13825064995) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4362543129) (lf 1135006070465986612) (lf 4362543129) (lf 4362543129)) (node (lf 2056403) (lf 8707664924895688933396) (lf 2056403) (lf 2056403)) (node (lf 8523849851) (lf 129754318340146) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 11208302727) (lf 3522847) (lf 11208302727) (lf 11208302727)) (node (lf 31338833158153) (lf 98965710602256) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503843527) (lf 8559955857719852957704) (lf 15503843527) (lf 15503843527)) (node (lf 7449944167) (lf 114361827065936) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171471) (lf 3375445) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488437388) (lf 8265042148516679974936) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750412365) (lf 1062937482385784844) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091621) (lf 107763145932836) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 8855301943827363070096) (lf 13422395464) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 103367511432038938879508502) (lf 855771899660582926) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1085498367650955440) (lf 97868346441776) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 105014166282395) (lf 878307491057238046) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557138605) (lf 950349690724188172) (lf 106115557138605) (lf 106115557138605)) (node (lf 138553499295956) (lf 9003074038853966594068) (lf 138553499295956) (lf 138553499295956)) (node (lf 1711436585663037532) (lf 1071986461069115448) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 84122371432583) (lf 3326251) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104984289417) (lf 8855211853688846254096) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595147913) (lf 738665109437841416) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282160193960349040712) (lf 1071986464424575084) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10671480967) (lf 3539291) (lf 10671480967) (lf 10671480967)) (node (lf 16040419471) (lf 98966650126366) (lf 16040419471) (lf 16040419471)) (node (lf 53331750363153) (lf 6567806579146423091212) (lf 53331750363153) (lf 53331750363153)) (node (lf 13503584177088541573198) (lf 103365233541158) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 954862087049461892) (lf 1008913528579162128) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339638464533) (lf 138552290541646) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973385241) (lf 103364831641620) (lf 5973385241) (lf 5973385241)) (node (lf 16443662549) (lf 8707718983484380266544) (lf 16443662549) (lf 16443662549))) (node (node (lf 123708011454617) (lf 107213927055404) (lf 123708011454617) (lf 123708011454617)) (node (lf 516127) (lf 950363985986175012) (lf 516127) (lf 516127)) (node (lf 123709622460577) (lf 765703206855852070) (lf 123709622460577) (lf 123709622460577)) (node (lf 14093884496544365527102) (lf 129755123646526) (lf 14093884496544365527102) (lf 14093884496544365527102)))))))
set_option maxRecDepth 524288 in
private def p35555 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x460e1d98891929222428c0c90722ff2524426517d8f4e1e8c318517b837e44624a8c95312a21f6a8bcc7c5222145de45188ab12be243442a890b03aa167c2fb5175a1a60752888c3fb22224472867d0cf12b945ce4518416a2e317b420581e70b8e202a897d12f10a945be3e787cd0c6145b600d80da8edb14bc3e6876c908f14ac423516b8a56151a8b4c1892205459e2e885e11146240c4a7841b0bf21cdc3ed51658c921ba28b1c6cd0fbd45862958542a2bf2434485515d8d6e1d14860515b82b20d9a8acc187033d4106820819ea2af061488140a18bda1034389880e813f027c00480a0a2ab17b4206880aa2a7176c3f95151830a0fd4881885512be228c8a7c3bf0831437634b90dca29b21544af914b9146106a44ac6690c9222528a4c5510bed451e7d68ed906e63f1a8a2c67b0f71450e1b18faca2831c6438f8630a27f1e043c78630a27b1c4c40451398f4a17b43be87870f8e44e289dc7c10fb144e640491378e0a1c2c31851358bc2409c481895f10aa4092899c599037144c61dd83b2a1cf1794873512f92be240a873c5f71206257c42a895d21cd44362f2910ca22b17a488a512d839a03a40f250eb8afe149c8754893915e224a895d02722531064485890d1155446e2e6911aa24f165435087b8a24b240c891c95f12b944863df90271206257c4ae9118a23f1efc88ec5e50f420fec3fe511b82c243c288cc5e50f4210143fe51178b0617da88ac58b0bb21812889c7fd222325744af910f91461062886c5d1219643bc4a8854f12a624142fb510b838e1f042f3818906c60ffc1ec889b12a6215c0ea51098f420fec87750e58bd24392883c459092944164a98950a207179c1fa81c703a944064829026a1ff239c48689590fb143f623b88e191c243ee4a988c0a1f31f0487bc7d921eb413c81350f386c60f62871c59921c5238e4a488e2a1e3149c2bd853b0d12409a877c5e50f7e432c3fe90ed92a2254c4b050eb8a76067c874c8e112a6212a873c1d50aba1ff2872c59121ad438e0f8818d037143863348808a1bf1f642fb904fa09e254286ec7a50bda1a2c31887cf0e0a202286dc52b0f1a1b0431850d98efa1e1c318485d921a217286bc5db0c0943562bb87b4a1a71064868c855219f257c45150cd8bda1e9440550cb8f7e1f62864c7a5218f1e44436c58b0f69088601d82208cef01dc436894b104519d633b86750af1019e10b867700cd431602280da90a3243442850c3815e034a860c6490dd542fe20883eaa17b086405782bb052d42ee09180d2a1731af405782bf052d249e4938862a16f1fa432886ee81bb19443f940d981b2002c06e50b58ed215e2859c57703750e4e10d8392a1631ac4857505f8aca159c82f439382b20e4c1b650af81520a32433c845125e219a856c5d90a8d42ae2ca86a70f6d42a621984af0889429e83c88609173240445c50a582b201140bc50a3886614d422150a190c6249c196501d8436407284fc0a50212031a82ac64b0d5111e623c86a8912b1d14354406780ce09023ddc04d20a91ece3d985670f7521de44a8876a13b221448cc947123120be4a6882e928321ec40b90669027204c003432b82120caa491c941128e248a40ac815127e1dda84dc93f129a245a84cd07f0665425e21986430a6a111284ac21500960e5411b48538b12151a410c1a31042214a3fbc81b12891fc63f885b50fed424e031857888a310dc228509180ce15e2847c6690d51423645b8943925e250a845c763103322dc40c89430eed422610a8047059a08ba493c94d11051bc610a86f0903f207c4935087929621b2438c215009e196c11a4817902e21c2842c6e721071ae435d85c8a1030cb483fc86d12962202834c21520d141f64378879929a21e244ac94b112941ee21b804f0cb61132423c58b0a91206e40d8846a0f3252c43b5077924a20ce4808832a0eb20c445ac947116941ce10a804f0cb608ca838c92310cb251c432506f8c8200dc112506d8d8e02ec14b506b82b20db63b3836ca0d319643b3836d001a08da489c8171226184a378c36706d2003430c82368ddb1bb430b86f0a0cf084c02a823aa0cb257c42a4bcd8abe21644a488ee95132a24833906509e6137454d4a89979a419454784e115112f368348bc909c62f32834c4fb09de2f12833c50109ea13a45e9506595222a542738a86a0c7014c330823aa0c318c438686eaa0bf17a42ff88090b861342462c9391189320e1288245190541762f485910c09416e2f59048890b02bc15880d288f3121423c8578a0b31b043915057a06607b424bc1cd0049124624b85650921415621b85410cae1142360c6c10d7e1722829c597037541462cb81bc8d132414343c95311c1182e344860b0d0d413e4a989048967126c259504d89421362825c1ff1601155e2ae85570ff9412622c84d6a08f11642f4850709a541166438c9504aa326a821c1a3208321544af8848a07f16640de503d8bce071c3e281d720771ff40dfc85d121a259a0dac1bf0ad206d281cc0b9052d40de35786d4a06b197c35886fca06706440e581eca0631b743728630a05f0edc1f98363076540b62b98567012a124a815c363070d40a61fc9024a04f17842bd85cd0bed40960c481d4a047160c2f95021815a02c42e4501f8c56185c0258236a03b05641b5501b841e088280cc04501a9) (ReplayFast.packedGroup 6 0x1ff20edc5e703b5074e2f381d283b3179c0ec47ff8bca1ffa3fdc5e50ff5200e2f288028993178c26444c78bc6131a260c5e3098113162f184c48447083c111421f841e087a44fc8af113d222e457888a91e7243447948bd921a22f2463c90d118d209e4a388268c27253430948ff929a24fa459c94d1165210e4a6884290c7253443148f1929a2482467c939119d23b64a488ec91df254c47748cd92a623323b2c95f0ec922864af88f09133257c44c44579142115a47ec8a1126123ee450891e9177228445d483d920220f2414c9011051225e4978896908b24bc42248139296204a47cc94b125120de4a588368ecb24f43b246139222184a2d6c8ff0b5923de47d85ac91eb23e42d648f391fa16b2478c8f50b5923be47b85ac8abf23c42af48ed91de157a45ec8f30abd2076476855e88af22f422b4007903a001a8e5c7c5038e472a2f9c5e10be5497e0c481d58bce075292ec5830beb17842fa525b831a079a400c5e5100140a62f39028a3b717748ed50e18bda4382824c5092091456e3e391dea163086c8ad50978072425a834c21321610db610d836c87230e44834504d8bd6413211bc215046d08d610a8234889310dc224444f886e113a81cc21920710576298815c846308541184233842a08ca117c215045d090610b82408c0f17a430346058bd21812301c5e90c0518062f486008a9714ac2a545458a5615122a4c52b0a91129621d84a4889710dc225444d886e1132269c5eb09a518262f4860888c710e4231429784320a5a26ac5eb09a913462f584d089af17ac26b44d98bd61362408c5ed102120262f68808901b17b4406436f84360dba1b5c21b06d50d9e10d836686d3086c1b441eb8bde07aa0f2c5ef03c9079e2f781e683d317bc0f4480b8bda202a407c5ed101d43363e390cc8edb1ea43b650b9843242e2836c21920d940ce2f79032a4b319ec3d951918f6a1ecc8ee87a32321495e3e787cd0e16437489f87b283db17bc0f6525588b615e2929c4f724a31b34807524f83a616a4261524d88b2142c24a524b8d9a3a0a924c6cd093612c2811c1870b0617840d191812045491e2ca86a10f6149160a0809ea3b714ac3c991daa1c31eac87052438bd611642bc52419136215a896c5ef225948fe2f485950a26182291ec95911a3243446848e791ce256287dc455096611cc87d88cca477193c35450df8bc2437a91cc7a50f6a1ee43c090dc81df238423840e981d203bc01245f78bc217da91bc5e7030a075291ac4e523fd461e10a9186a4671e2c3da5231a2fe068a917d0cf082d48b63e587c90c61230e4a488c2a3db47b43d951e1882a47840d152278dbe489a915c54f222548a62ed91aa94f701cc53d52278db218c2824c715209148963e3920892bb257c2f2895d0ff9435e2f490d6a41317b43899208a27b17b489e52238f8e48862f687a52279487e35b86eaa43b16643da521b920648664af895d242b1f142f284012429439e87392178aa2153c81d52158f421ff2909c78b0f6548460f7818d0bde0d24079814d03ca01fc04481cb092d483e0f7818d0bde03d428881e50b8a1c5426a520d83de06342f785b701e60792905c5ed0e2220242b980f72329151e2c68546a4131034406520791a622fa824c5ef0202412229cc5270a7148162f785db0b2607cc30245438a86111c37551d9a3c6107a426d1d91099480e2f486050c02480628c8202a38f179c8e351ff88aa11d28a4c58b229147f61de8325083947ee10a839ea3f31ee43368578a3ef1e943da51f5887e11c28f4c39f23d20e828f9c3bd0839445e2f391168a8f1e5c2a351f18c9218c28f7c185033d47b63a287f0a04b179c2029024a3d709ac64251e9809608ca8f3c8c5109d47664a491d8a3cb03dc82348e7921a239a41fc8af107d234e4af88d2834b0c941918a7e833706942a8819aa3bf17b48ef51e3833e47868bf88a6a29314ac8a451df8e26203249bc939126d43562b490d4a3bb1e9c34587b0a3b7111c2a151d9914e107a429c52b0bba1e5c42951498f1245228ebcc991dea092475545478a5617742a351d5831a17bc0f781e5037a06e407491d4a08b3be41359044a3ab05ac8df490b92162434455841ea2eb179c8ba51d38a56151a8e8c3f5030a10648689102a39f441445251cd8f8a472e201903b8bca40ea889c5e5222505be0bb816f0049467e2f085d10f7e467a81dd03b03a947262c681b8a38f0754868841ca38b433c20d51c3812241428cec5e92339470639387d4a37f022403f8024a37b0d7421851bb8f8243fa8dcc1c7111f0ecc1ec888f1137254c44d51b78a4e10fc29b51b5807a035a446c95f111946ce38c91aea3631154475c95f11d6157a8d7c7a90f5618c2869c3f921a645a28d6c5ab223146ae2f485130b1e1802456c8af115946a64b288d9927223628d3c06f034546963cb85dd0fe5468e194841ea2f7179c202917aa3430f84218519f8ffa44942fb519d8a32181a8cdc3f30831151e0ba85468be7160427e85f2a33319bc35451978f921fca8cac51109ad464e3df9118a3231a5c8c48630a31f061c0ce518d8ab606728c5c06f0339462636c87cb0fdd461e3278230a2f71efc8bd9024a29317742a34855914622ac4af890d10aa242c8a481d4a15b14ac8565117a22e061448781d510bf22bc42f5179877e45e28c2c3eb1cc9)) (q (ReplayFast.packedGroup 6 0x1ffc23984750a6a470208dcbb926c615a42b38ad116562ccc59c8b2d204e243c41f890722fe230c48291051206448c27e85cd154a4d84082820526a201bc205880b0f7a171c0f680df02361f643ed873508ed4da63b9913aa6cf1024390880ea6c72ce45998ad117724d8c59653658cd245ba9b1caa5204e241434392cf1652240c89184fd0b9a26b44d58b2b26c204149a5820516264d443d291f708161ee4405878f0d2645ba9b0d06525ea3f4a9afc80b101e47dc3dc87cf0f9a19a43258630a6bb45bc404535ba04e4d661ff81c71206439e832925e9773165459a8bb926b22ccc813890322464d4234fc1c708061f148734695808e08da116c22d0505115e34a869f0c61001e22b8006847b08f4140535995a22cd455293591666173481389050d0e14ec0b08b290f1647da9acc76f23ed4d5e32893558d6e18c29a9c40910152ee65998b3917722a929a6d07508814bc607092f109892ee65dc8b34a2431a9c3dc4bb99772175456890270a06240c482890722461a1c8bf818726a614dc9a6843d167644843d283c10f721a9c58953538ede1ed43d29351a42a2cea890c1a3269601ac9a88b1297732b4459a9027120a1a1c5528bb9259e2ca25dccb3517724484595534d8f7e44142ea87d8a5c7071c97151219fa60f048908b130d4e4c5459d4bb9966a409c483917f16563f4c0c281a300d6241434385d5177214dc21e934d26a31a9c95b534f8d9a2cba9a6cb13204e241c8bf8b2b1fa606140d18fe50f1e4d347b784251f8d4d3612d824f04d23b347828fdd046619bc004824097731dbc8bb8bb89fa729740fa8afc97732c4c3b78187033e068c0af85351fa641cc1d28ecd084a2b4e12d8f6e95a32b4c568858317712b4e2bf857b15a54d2e0369022a69322ec435471d96521dcc59c47178e3a1c5c3185347a2d645843f7817320c103ee01281cd01f607929a2c4630af14d0e3669341887e401299fc18923954cf64a787d4a677038494f53398f82228299bc18923261e84476896280c7018c23153358cae112244fc3d9113e256a999d15f0bed4cc60c7809aa65f1164268532d8b4e12d2995c9592653457c2fc53278106063c97f532589362282991c57703714c863519212a63f16648c8531d81c2075a98dc45523294c662cc93178d461ee2941c5cd0af613c421f928281ff03e407f8024a62b1e943dc53138e2a24ba988c23d00d14c3e04781b4a61b1f1c985c7a510114c2604781bca60f131c0868740a60b15942ba81baa6071e8494053018d3a18c297fc59903754bf632d8450a5f715dc0de52f991b2242297bc18d03794bd61ff81c724bd4bce3d18368a5e316a40e952ef88b21482976d12311a61efc37c87fb0ab2131a975c71f0e324362974c05f05054b9e2b984d8a5cb23644b28800a1fb10fc2e990fd0a714b8e2019236a5c3012422648bd8bca061c3d088bd12ce1fea96fc71509a14b7626091a90ff54b6e8bf895ea5b302ac06b52d78aee079a96ac6a30f654b4e22a80e125a6257a933d2670a754b4e4618474a31b058493392ce88ef11dc23a853523194b463b78536a59f17540b087730a754b363c49160a59711cc461895ea59316243c6844722c14b1e3e39154a58b1ecc353869d08994b0e02e8098a583026400a8178a57f258c0c388eca57b14cc21f929d20094aee46c885aa5731efc94952b7892615cc3dc52b5808a034a959d0e903354ac62d387faa55f16ac3fe51ada0ca448c8d690248e0f18c424f870709a14ab62d281d2a5571a1c29b52a9807e0262953c01b02f14a9623b88e191c214da951c8ed12bf216446b895ea52710149499118899f1b0426784a4a3bb477491687f2a543061c1dd81a2a53f115426146138c26245a94ec04308954a6e32887b6a533176c30352978156036a94ac5db25214a4e4b3885d03b14a462c88600a51f03dc26a528d81ee0532945c71509a94a263df87d48d131a2429b52878fca1722892d1250bed4a1621f85390962233c47252838a721a1c48285f481df174c21f80ef0a714a063df87fca4ff171426c527d881a43326c1c43f1b0549ee4768963100549e632b844ca15f160c85752778b22182293ac5a9098549ce2fa86890a7505760c8815ca4e323ac46f526f81be130a936c54b20f60e92935c64d089949a62c4916aa4cf43a40ce5265815e036a420c8131081498e3618296a4c3013c32d8236a4bb1c44927c7c71011465624d84c0a31f162c3d9916122d61a7487851778d4e1eca87bc4b10b4e1f6a878c04d0899436e8748538a15f4974483917f231d42a637c84c0a1171934224506f87e243324a9c9530ebd41ae22c848ca097162c82550238782408a831c04320c3194c2265057807e010c2a2504b8bb2180281ec4e10d9a40ae25884c111a6232a641c77f21b5257e2f1924e8a8714ac2a149538d6e41824a6c5992471252e2e890f6929317848bb48558bc221524a3c377211524fe2f79056927b17348784939876e40aa498c4032079069618b81a4925f17ac8ca42218c8e0882494c211215d248631f90a8923f093c6414911871641aa486c25720c52406107906e915f07cc82541d78bce075a2fdc5e10bf508ee108823a851b084c146444188661102221c433088511162198444844b083c11244c38bc6130a29dc5270a7514de29385368bf317842fc47fd8bca) (q (ReplayFast.packedGroup 6 0x36a51dc655046528ae1a58428945328a451d8a2b09ee288251dc4fd09e228ca514ca411452139c51d52738af649caa24c3cd1e85511e0f881e6830315ec0c0544583fe435aa21c659046151061568e9aa87f011c117543d8d8642f2a1dc3631f553c2e7d883a91e154ad614d829f053a3adc7d393931a45408681092b49f433d7c7b7837706ea0dcc7d08db9274e3ad2772c21504323a8a679ccf31dca0aac759543986f6378aa1bceb519ea0aac77354359d060a947135433879a389aa18ce5b285f0dcc6fe542da0da1b0ca15d0390b9150a67a28f8305360a7c14e8edd1ffe4e4c6a1542787623c12a12c08b01060092a11c2571d11508672883731be13ea613c822e9b8337047d48f5905363aea7d4c29f05463a9275ec01b02fd37067958f1505523a5a6c9cfa91b823af41c18d929b830e041bf8dc09f533ea46dd83851d6d507ea0f8ce905363442a0fc2a1053a3a92a0eccff1e2a0a9c74b541b8caa08c2a0cc04502fd293e52784f90a062b9a527ca5709ee293aa0bc5cf0be950562e784f70be9504e024941181560352a07c0af01a950363b084cd0eb5502e06c8d3ca813012c2a54bbf8096013c2a24bb7a6e217da5dacbb70d9e1b345da4bb7977e1b445db539ba7362412a03c5d10be9501642d88d910b2179c070845511da168426154038b4e13029fed16127fa45aaa00d0310fe94ffe8b5916102b24ff60268178832715d40c984d3094200929fdc58909294fe602280490a8903a69ef80e8a7ef48b43fa40e981d246be9ef81eb03d2064c24b40f1a35e203a075c0eb01e200929c9c04727254fd68b791b3901646cc40653f38b0617da9f8cf910226352a9f7c68327db23ec43553eb89d6222a9e6c1f527994fa63e2888aa7cf15a42ba8492a7cb0aa474e53b181264ec29f1c7a1233d4f8692083d8a7bf072c0c881e6a7bb4d24220415d839605729edc68300ee4f66414891ca7af133429053d5807a03529e9c49b09894f462e1880ca15313cc24d845521514f3e07981e8a79b101c9e5c0f303d54f269e486050ace15a48b853c98b6e16d420592d7278f102c40553c5880e07aa8d8c5e323614f0e2c785150c114f06462855ea77f1b343e087daa77b189c37551cd8f4247329ddc409101d4ee64798958a1ff43fc29d53b7852e0bfc3e78810a76b219441851bb8afe17543b991bb259d4ece36987daa7631a9428b8490a75f15a430253a9a7524ec49d78f18a7630a6c1538d02a75f0a8468a53a99d524ea474d53ad85360aa47a053ab85463dda9d4c29d19d94e9e02593a58cb208da873d0e711bd4e8e37182d6a08306148209236a4f7115493d53a18b3a17da9cfc5d30a751226244847b0af119b6336866b0af14e76269830709a14e6e46684b4a6ab192c9aa539984260a6c11053979fea3eb41bd8ed8a72b1e84445c88b0be94e4e32a82d1046d4e468c085f6a71f10fc29c538d91ce432a9c5d15f0be94e262868606a70f0d2c16f4893912625a29c2c58f0c094e0e90c894ea3071e848c18962a70321e4441537f8a0617e29bec3f90312252420c537b8f1616448c853798f2a1fc24aec7a5014123a640186f30eb5222e4ae8902830344bc5dc417d830200340be43878a7623a4445838694f701b453d53758b2a1a8424652578f4a202c92b880ea6df441442b52858afa4a129aac6490fe143ae1ab842895a3102c866471d82021362309c6130d09046e595811b15a208040fc8a5d15fa2a9459b8b33030a15fc38e9229165a01bc87552cb8a1a47b638a875ea1d748a459685db2522136c2868b2f166210fc070845525951c7657e8b390baa15fc293818523da1c745948161077643aa8f6c591165e06142f389ad135648e459d87a10f7e101497181c710ae216442e88ef11da259c24c849b08a6200c59886f30a1a13427e9c5b30c012b4608d8b2b26aa2cdc59a8b33154a2b440c385cd135a26ac8f68b3b0f424dd47e9840126f24dbc59453798f161ecc3518b2f16264dde27c934aa6eb1e840c385e10b9a149c0e383ff25ea2164832885d10be240c4b38bb909b61f1447685ad1006114c25c84990de6134459851ed8f8e44e43d290cd1012108c8f6419d833a068c1ba83d8a6e7409c9b8d1ad12054dbe0b083bb06c6067c1d9888d10914db63a987b2a6d7010c2285363887617229aac11b166e2ce459a8b33154a2b449aa8b3b26c31e84200919ea6ab1e949aa80a115f94d563e087a50bc2173429389ad1356071c97a885720ca1a1c4778903259e12645dc8b2909b6449c91c8b2d0aca139423a8b30a6a30d6421452b98e26203a5dcc5cd0be911d638884d082372cac08d8aa508ea176c0fc8afd135a26ac2c88bb9167632d60c287a123952ee63e387a5219a202421191f70f721fd43c3877d0cd24d5223acb2b02362ccc0fc820116562ce42ea8aa50afe2bf40c28a5d17722cb4280806f196a11d459d4cb58b221e948fb87b90ede19ec952843f165d2ee659c8afd14ba1c943768b2f09f61b348078507166203845dc92b916752ee620483ff1ffd046e59a8b2b02362ee45688aa516662cb42e6902709fa061c481890726c2230c8bf806f269606749508b1302be2ca41f0878b0f660e9433d827d08ee32d28e0c69d0f65046e08d8b3488eb1efc0c285d525c6071c201885710b2217481d9105118645fc4b38559033a) (ReplayFast.packedGroup 6 0x2c4aaaec49b01c2074c95d84c2aab70c9418f8b12a65b24cc49a9123119a1ff42ce932caab31b343eb5557844e0a02aaac2970c2e08daaa9c4390a5a15e2aa8c6d10e7d3e1e7a384df16c1033e06780d100493d1e26e84f116f53c7678e82ab053a3d1a78ecf87054a3c72991c5610ada06e2988c5672645117622e9310aa9f0d24288928caa9b1254247864d08a1552e02e803d01352a6627d84f709c22a62aa4c96111360f62470c5270ba623ba238c9c5138e009203ec8e108e101ee0ba930e800301ec000807caa8f1c5499755458df220048d493d2a673071c99c5543844e55061d2839d0ece0dba826c0fd20994b1e86b8567258d4ebe0f481eb0b6e4eba26bc0f70e42135a301c50f0c0615942b484d30b8a07929c7c5d3271d54fe3128217043218ac391830aa0ff094483f550d8bae4efa9dbc0b5276d46362bf918c816f16cc05b529383124a4a87ec57d21f903be2be80eea92f1af4a86547f89d651fa515c3df145549ce2e69272a757096ca4b476585364eaa294c5290ec93f0e2f68fc2aa7b0f84a9b43d78cae0f5aa23c18d288d517e057945e9f5301047d4553b8b2247da967c57f259d08861078220924300d4490491184362442227c587089d51162c99444a79307e49e453a787364e9a8edc58923b5500e37c94030ffd1eae49b87428f5307fc88a44cf8f561ea48b79137101902de05b84cea057126c815503d8936175c81e4fc583de06340de912d237d3f0e29684390b321e942bc4d2d9f8a34b42578fc2aa73102486655378f161fc2a9ac3450861281607b84d89407280c5028a350da229129c5c08f0d5143fe3b990fe94674e2c4ac4a0394661b343698a02946728cc36789feaa67161c2ec9160aa6310ec21c850f2a5f03dc269552d86a254ae1ef8430aa531e94a4c5527881210ba804c43b0c5218b42968023003e073c803c7d10b9137368038f8b0e5640226cdcd931b9a0dcc6cd551984f208ca643c5172a39247e6439519123e3a4412d8c8aaa4b4f9c82855238ffa15740ea552187c60d44218551f86e64c765188f3305523c5a518c29b05463da2511c4032639288626d93751442137c2788a22944328c42728a20a737173c26f849b27362ee2a8ec437087202442cb848e88eb144423a551b9a2634c414f8d0088eb10ec21c8474aa33321c64d8eaf04923be29bac43708724dd2a8bc27b17e154560e38180aa27162c2a25511831a44caa87c161138d06060c081d4aa1b0acc375550b844e0d2c14455098f16541e2cc91f6aa0b28dc517843f147d1286113839e81db03b425084d2aa0751f437386b9101141ae284906a889f17642a243d78a82113a1eac3d70b560f52980c69326011afe33486bf0c6154062c894ff8f4a4d7a3efc32129fd1f5e3eb859d0fbd53fe367873ea9fb02543538288a9f71744a7cd3710bf153de2ce85ab222d53d61f893e2a9e7002400980d6a9e30124a77c65308a10206040823c8e1f1c3c3848630a9db09ec11954eb86060a1a486c21112194fb69f68680a9d3086414b86290049539e2e7869e9477011c51d4bf18c9e2fae023823297d32fa45f882a917d5539660982ab1861538e1cc87b4a9c3071c91b54df8c9e09f40208232a99b09dca6654dd905221a2a6dc61f0dd5536641b80e4a9270a74a4954d78ea60d7aa6ac4011711534e245809aa9a319bc12054b9987a0f7ca5c85ed0bde2e7e1f9840107fe2e7aa5cc3df297143be2eb90eea99f218483c9068a99b19bca65c05f04815326357828ca98f1ab436b54c5897640d2a61c03f013553060288076a97f05043af4927924e0caa99fc7a1267d52f62e8869ea76b4ed406354bb9066031aa5ccc430bda17bc20754b780a6529aa5ac883065d52ce054828ca9631ac414654af8e5e52b632f8682a9570154a5354a980aa08eaa53c6650475529602a86610475528e3dc87b50d1644fa5dcc57b1771528603b88271109527e341949d91f621d2a4dc033043d429e853828c8c0b164c30254998b321ee2064c035088241d4064549785365256016901aa7df197c9f75493814e522a9f7c63b27de5246019901aa91f41ec226804305115236241907aa9171ac41979381051941fe02a8661065e41fc11d548980ee22ec4155487814e0a329e7c40703ea4f3aa42c57710120c0c4055411807a047ca08548386fe0dd47525481a9020dfc1ba8ebaa9033b241bc8fa6978b13dc5e2547f89c2139c5e34bc589d613f45e2547d8d6e1b9aa3dc12b0a4951e66eb8ee106fe3f5a966c58b0bba4b32386c70d08be1342a3bc649253551d62c084e50be951ce0ab80b30049501e2c09406a8e316042fd546f8a9a156c2fa912f03a951b64b2896711b2457c260854d0be94b9637c90a90f424b92a35d1290bed51a62c084fd1115519e68a8ea9055a3ddaa32c69d0f6d518e3db81bb28c3010c3268487089939fe35e865505721baa73cce7f1c721cd473c545f856e011c06d545d8572506aa2dc00f003a036aa2cc00f003a034aa11c6530cae1fc2643cc8704ba09441348c7a990f508c131824b190d515ea2b8f78a847508c63e54579db20a9c69e4ed59e7e3b5414d8f74a8ab0d1406c5453874a51460ac836ea8835144a208d03054633b2a20c2a52881514669d8ed705423d02a27c00b003605eaa26c009002a05eaa25c24b04a23aa2520c01f0022)))) (q (q (ReplayFast.packedGroup 6 0x15f495252678afe499a87dc4dd21f555e63d29578a5cf4b9c40756a18d221ec2b4fc55910055a76384913eacf71a8c04f55818ba2560456d55a1831259ea2a6c0e109da5a542fd859f0b3615340eb92bb2b415a6e2a89626ad33167c2fc562781c2589c2625697876e1062aafd55f121d155e0eb81d90b56155aa38c4ff28e15a5627685f92cea240ab49c16124e55a4627585f8a743448c8b3494987fa228c45589492246457c9d08556ad1f1efcb46c3b722215a2e16d95a705a933b61558cecad131e9c3dc50ff8ba215ec87f5687a6020a2253bca7700de2eaab42c64f009608dab41c23f050d5a0634887b8acff1efc3ed540390021564a01537d8b060efc9be408186820202b3cc06d2cf14d2e281934aacfb457c42e93f30b3e48da81dc583030a10143d08bb729ee167c81d567b8f4240ea994d32912cd408e0399022acf30f040d156778d2e1ecab3ac8d320ca038493ac1d903ae156c93a44d78a16135aab9c50b2ae559ce0498288a6c714b49b14bc18a0617ea541d6731506140c5e0567389fe13f454256718ba2432aab6c21b2ad902160429052acdf211445b566d8b9a14dab35c5310a5e0dbab34c7c10d9e1f6ab33c31d06462c4ab32c09520a5598e4598916a5e30384978855b098d59863529072827304ec09c8760acbf1164989561b8682586ab2ec1bf03b54bee2b392faacb7062c0b581b6acb31be45a95637817e58dab2bc00f004205e2b2ac3e52b7d594e4768906aca345ac2a5858920f5482e3e3920aac9f003430c836aac9b37f41228e10ac97012c0bf43d7809a0f5ab24c31f0835591e1568e36ac8b215420d564389fa17eab20c28705021a6411b563f91fa21d2b1ed3331155219e025822e844b219c112563b89ca0602b1cc18907f20762b1bc147029e037c26d84c2ac6b215420c5129a25217ea8cec5db233958ce3cb90acac63093ca5b44d788b2135ab17cb4d02c22e22936c5dd24d903b628780eca62703dc989562d8b6a202ab0fd61f238511ce22a84dd08e558ae329865122c158a60d091e723fd589e46d885f03a5589619d8146ac471bcc98d5603ac06181c2b385b5227958861ff9116ac3f15d4aa6561d8d7a40e2b0dc0eb028d5866365951b054a0aac78b55db8baa576a88bc5d1222d490692083daac2f2e1c5b4843f16e9585604581710369471e0c491c6a08f16cc8235613a0ee1b5ab08c61b0049583e31d8224aabf22b420d555b8652106a0d2c1a52abe556c53c5567aace1d0a511c1c71445583618e841aac172a941138aa292a30fe44a8514da7f203523eac4b12bba1f520ead14d03a9417e82f87110a1a16cc2da84d10ae6202298dc4dd2635558e2ea913a8fb31f04ab187d895b717442fb4a5191fa21aa526ca4d09de140456d4a4d949a139c5284a5795c22bb42748a56ac131c8428f50f78bae43dab03c7150eb5581628b8760ac07146430456018d9a2e2aaffc5d30a6d35ae6908c9d020e35aa7e4c43f1f9157a6070849b2bd157f615b90c2abf7194c22455f98e8a1fbaafbc40f1cd94ece2eb93b2abeb175c89d55f39f62374c1bc8edc8f2b1e543c28630abe3143482540ef88aa03ba8fac4f323e957be2c785070c0157a60ec92bb2bd157b683290288aab038424d85d70bce071c1fa87c103ae154c42b855511dd57ae9b792f4abd3138c261533b89ea126c99d50ad8b0e42b2af3c58f08b2141c24747d7a20a1f5aaf2c58727f249e2af1c0c31aa157864178824a713229c20e505f8e2214349c4905f0c01154e2f38552a26f44dc404455389360384271955d03a6154caefc8ef10ad577621e876f2a65576e0b090feabb30a6c76c55d789362382abec5d72af919de48680530ced575618b841e92a310648ba88a50b562542034c46100d1574e46c88f6aba3011cac54dc59d823e8c1bc8dc4913f227c89d50078cea0902565c62d0c5210ec8034a53959601c452955cf80da319aae6c48309020a24ae5c04f25f95726225844920f6010c3268288ab8f1d1c40455c580de31e247ac8ed11e9570e0258234ab83012cac655bf844e0e92a29d453073d18ae30e862b0dd549e62c390ad24f2113aadec48320ae1132addc6d12b730c840618d1ca77b18649de55b7a0da1722adac6bd052d56ce10a821905a956c611f8630ab5f089c16a55ad893e1722936c79724d91eae3d58956a70f089c9c3526b890249aaad5c65b212956a619f8426ab4f195411a55a58d7a1b9aad1c3530861568607084c2ab3f017404b559bab36395aacec2d10dd92fae32c82c317d5566e6c3819918e93f7e16286ec9fb33da47ec872f1fbd56661b98dbea67b1f0499c933cab2f158c2e455958c32189c37355938672109aac8c34708614ce62f39338ab1f137ca0b558d8caa08daac5c659046956262048fe8ab0f1f1c3fa55858a221c549475583929e448c8c95581a09e44ea267c4cf257155fe1a98428aafb1f049d9557b8db618c2974d50b044e4ba404c557988124ae2abbc6d3018612d2aa3c5092a8d4bbe20484288927124c9778490aaeb1efc445557388b203b2344c4f1087e1a242fa557189aa136422c8524aadf0ce4214526da2d61624936556d842a0e72ab5c4f1151d150e2c48542aad3173c9f953e988064fa2ab3c937115155960c291caa77f175c9df9563a39e106aab0c58f0a0e441aaafc1a5063a) (ReplayFast.packedGroup 6 0x41029c4d17f27115d960c283c92ec95df60e39116aef719343d857798186337abbbc18b22655dd62ca8494ab871964ae1562d8f4a58b482e56b58c725ad2b8ec6650d625c7239ec6cd0e7924a6843907920ce183c4945773881a040440885c30b8e13642ba81eca0a302548285771831605ac899576f9f86287a87ed31125f6057c03590fca85741b435e942aac670f843cb85dd2c6654cc3f887f302ee194c3e5844d23561baabb6c0ad01a95dae1b98fbc974b09fc0da41dba80a076a542c1c7113d29ce3b9889e93030c744c041a5834a2cac5428ba5064229ca542c31906362a127c0cf7d1f021c9c7bf53ada0ea032a76bc46d01913aa67548de89d2b0a9474a4ea99c260a846674e9b842e086418647659d364eb43b28f189d373aa476b829f1d355da62c585dd0cd55d9e7e38ed9048e3c1abb2c06d0afe410ca705763839a0792bb0c00d06dd5d7e13d9186aebb13d421f92a4a6f31b7c9bc575ba932192ca8352f189de4bc2bacc1f32e595d5e2cc9120aeab00ac31b846d0a6a110cba9d6630d095d461608fa8a32b190415694908ab3234c89191950ab21fea8cfc583233d5d3e27b85f8ae9b43b4a86574ba47a1f72a0bc5910bb60f84a9e878b2e6619aa827d04f282d51cea3981eaae931f142009548ae8f0ce4218554986c6552490a57459fa210847b757438dc654daba0d63d08354cce2a79332ae7f448c88f51d187924742b9ec3fd083646b4451459b8bce235c46d88ed10be166ab9dc7bf2e6d437686e87cd26155ce62e885832c7a5c52b64c4092a01227e3e08363113d4bae3d292eb249d4e8697a87c120ca459a957d6c9120525269d0930290ab228c4a488552246153c957466b8fe61ecc3da866b24595cde1df9110ae6b433c90a5217a6e2485a894c3c50b0644a28e3c3b7238d49e62ec905724f15cce3c78add8c921eca4a0c94112512a2e3d2880e8ef7190c3bd4a77ad362042529ca5314ee01cc0368a8a94a7294c56e54b38d5e52cab98c4a908d61102b97c48108915cb62c98608a11b0a64375477b8a6a428c846877a903314d440c90a28a0b1ca428243cd86f20f32282c4bb0a09240609e80d8879b240435782a310c241e41e6828d0152357ab95c37906fa37ea032c067048201942bc490185462402b94ccb902ce3342a6bc2c929ad5c9e009800b01355c9615c94deae471ca4a6342238c8a0e1401b8222a9bb00bca6e8076ae4318ec111571f90ea21fcb8ec23b000a0a32a09d4132822123ab8dce651cda5c662108e3cae2f171c0f65715877e466a8acc3bf22b15c4e0fb93c2ae2314542c78600ae1f07f430251a78b0a469a896c0f50a2244b2b86c7a103125c2e0e387c506c6223ab84c7c507ee1ffab83c1cb03c95c1602e94c2aa8b07fc30252b3a5664e3a2d2c50f0b494cc60dc9331036950ce27095448fef39b4a198e4c8ef30b345f8416782a614d43b181670fee1de2b37c1672cde11126e1cdc306fe0de47d54dc39b9e0dcc6e1570382a6058ab7ed6fd09261492b80ced91ba20de47d656ff994a11b47f556fd8b2a164429256fb893e1362547c73908de2a3ab7cc72f0e6a405ab7bc157039d5bd62e685cf16dd5bce10a821705015bc61ff89a4a9bb537411056ef8e460c3ab76c4db01d60532b60c1fb012206d2b5fd6bf2d815bae7288e17079a38fab74c95922be2ee28b8c1f1031a1e948b854738b3206f40dc805d007e51cab08c2152c2208d2b73c0412dcb193c11a4e2f9c5e0ec471456e3a61e023c84a8280adc314c4295817eadbf101c21752878fda4a1ab6ec18d03e24f12b6dc76706d15b660c693cca25b063489681e5029a072c8df41d3838e06240e955c38736570ab6bc0510052041c03b56d58c6a198423787330d055b4e31c890d088222cc437546789da5a92676d46719d9474e2c691d2ada307fc08d46c58d8a0a5ab67c1892a292fbe5f68bef0b915b3626d8180ad970d8c1dc8efcad93234c8918602acef1e9c3d1863121b259dab63c7112619544ea89879aad8b0974a4856c380be09bc04e4ec79d4e3b1c1288e8aad8337a46f682671be936566ca837d1d95519eb609467054e34eab60c2ad05523452676ced719da519ab5fd6bf04ba096472a56bf9c6a098471556bd8cea4d12b5dc7c722a55a663d083b4aac30cf4420c70f0eb505964208164aa6f0f94a9b52b18b9e13e42fc4de39bc63f941bf8ee8a353055c0bc4bcd8d4e0254ab04603898e13142ac92b08b4b03d430181f70b6616dc26985a38aea07922adc55b0ffa258c4b388ed10ba166e2d281da8ab716ac2d18bcd03b5132627692f112065a642cd41d783b2075c2ad855d0b5216ac26491a910055ae6006800b056a0a5c313836aad6f00a431a84af2d6b11b422056b385725632b58c3fb238a447ab57c8ad23355ab628c9276a3ab47540e58fc4ad571e9498c490b8652242c9bf455787fa155ab54c7c70e424c2ab53c7a526cd5a6e34d869122dd485e0e387c5242e17ea2abd12320ca155a978c8d320ca4bc22cdc5f90bf6166cb4d56a58ba217e2b51c4ed0a9b59d4481854c88bb1744b344087810e1172301c1f70c0502de2e280b6a3bf10248ef566d8af659b29c7c57d271d552e08f954a88ef161423b530789de4c1a95ec46525794d1e2ee93469f430dc47d0540589d250120c9c19103254cde2f29336a54b)) (q (ReplayFast.packedGroup 6 0x14d48518e190ef30e2470a89471c2d14f63408c651c72379c36582992f5a384cbd580471c3214f43bc9073045e388470e839508da09a46bb8e17036a0664564453d853238e46f386cb2f5a5eac0238e131c325ebc712863d0d0231941218921212a0e54327865b1c42387423687350a7a4b16017846d088614cc0bf801b2189248671c8de70d0231946bb89211ab341ec70e49218056090c14c8e391bce1b2cbd697ab008e3864bd78e250c7a14d449088bb1056385c0cc89471cde385423683891c42193c34a492180560a6471c8de70d965eb4bd580471c325ebc712863d2146425c23686d31c42193c11b8e1706e20e240cc81671c291a0671c8de70d960a6402094df1c4218d449097ad1c265eac39a8e19258a090c1378dff0cc21a0448a908729523564a1ac11f25b14b1614c80412f5e3894bd697ab29be3884839822f1c3a0dc41c483951c2a35dc3b18039103211a470f8fa9826e5ec2490ce391bce0a64a6f8e210c6a01043658fa924d209e432c865b1c4a38748608845199a0e241ca8920a18304d4b9380d284eb09d48cc50bb815642ea737c0790002014408292d91ab138e61518e2690270a64a2193a70cb24e9434a8243004e013c02090c12f5a4b14baf826d286a388c6c38e6f1c72566c7068213014e10cc02980791046204c0a983911c9150d61528d771c3a388470b8dff08da5adc0cc8053117620ac03c50c184860a6465c97ab19be3364622975f04da18fc66e8ccb19a611b43308053033201e4412882b177b22cc47d84410da21a0a422c84519a9206e29a8e70902b14d473746338ea643020b4cbbd102a114414c881b108a4b1402082791f5249a4bd7907306e20e541c4863302d20a947128e1d124335dc70a8e170a6a251c49041699cde3a046c38e49006a05a2962cc75054a319240dc81508a20a6432a926918f105a629a876302a61ddc4a2881b02d149a60209518902b20545dece27054237f240ac451053220544228655177a012cb314bbd902a01ac6bf8e4f036a50d240ac815177a572c228829915c649a496287b30ea65d7c13d94d707c21bb2962c6550fd20e5c37786270f3549a615295cb005201ac14c8e6f24d20e5cbaf94432b3639dc71c824304da18e4706866100a61a149ec8078a4d30a946c395cb1cde544c7404ae385322b8a40acbbd2b96114414c8e19102a2b8e84a83950c66195493448159c2e38645de95cb1c3a00a40358451053235dc0da8199258a20545718e24a58b572c70e8e23258a18fc1cb975f2886090c1368e62acc75704119838f04da390472783a91c0d56aea4e8684a86b06649b65409a10e24329b6caad0186292a571c53514d2030c57152c580d606d47118d771c4a385c70e8199095e14d4571526985325d7c014804b045e090c1368e63054a39dc7378e391c1a19840298685122e247445988290882030c03b4e639c46388470e8dff2d6e11b43309752977b2ef432c845105321e443c4823107da21141a186ec977b114414c8bbd108a162c731854920e6013c9624e638caa012c119827b0f6538e673b846d1cdd2ef614c858b177a17742288299286a4db43764bbdaca256ac8b048459cc60a9470c48158caa0e5c3f494430dda1bbc12187250c4e1e6c351853324d2388231bc637199a0a6c6644637854e0a746f34451af66338c018829d1c4d00c6bd997b10532384c66782a11c5a37a432a90951af200c422887ed0dda1bbc39286b71c72502471d884520f641cc02792fd08ca1a94121958d0a6638d41b883890c6e197c71486830ec6205448b4845853238b41508de90caa42546bc80310fda1bb437794091c76189c71885352cc629a40619097116e2114bda8237177a00341be836b1c515ed61b8838902d2054c7145663854237a471682990caa425442354098c4e1c941cb94432f5e1e6c121804f00821a8c2998e3118ce38d4934c63908da110c29ed6630c15114666782a11bd21954716829908a21fa429e86270ddd114614c8655212a35e4a04958d071238a471597b508a249a483d57b59c7635e4718854b2f69502671d9409009e38c4a89c53514d2030c5b7453da12a0e5cbd7879b2a2614f45df57b58a6a190c4a38a690186425abd9c29901b15ec614c97ad01b25eaabd7c39727495eb6bd682ab054a384abd6ce23053a38dabd5cccf19be0a7c66657a9811e40fa8f9c32323e55e9e20c88a722fe4562bd2c0ff127d03ee0c6961520a206f40dc851f010605ac07d57a3a0e61522820c3f5038e4102301c85f12d2216c46c80e10df2180a997c58f0a0e3f4c997527591aa215c93a52b78b2a4adabd0c64708864d269a48220af375e6c9c75409809e5022bcfc1c703a958de22a849b2c6e12cabcec357011e051a0edc1890f4210140ed5577893655da957d2af17715e6e46f88d32635415e100905c81d303cc07493f920ae051a91ed23d0fb54f461a881f5084d4b9e9e892e6ab270f7cac95799807a026400980d4af2f16440fc8608af2b07e486b416f82de45aabc9c5930bb618043c492cd229205cc93587b2af2307f4872578fa06254dabc6c59923a916b642f85270b595e2e0da93110916526287ec7b3243a19ec87e5789868a10babc3c7a70f4640c2bc2c08b0375474e3c891d2af0716647e25781881216649af577f887e11ca868c41521a2455a820c3c502c2) (q (ReplayFast.packedGroup 6 0x3954017806b087a36140da8199070614d40b38e4707121a020b3c5350c7e059a342c613005e399431f853d054a0a7c36582990c9e425443797ab19a632e4baf819906e20e5c1c48ce119a214d4b9481530d0921be14c864f212a00bc31f804717e21a54bd7827b06e20e247158d791c7638a40cc853502cf054c0b386858da659ba309c0270a7a0a9414f82990c261a146338c452a2e31ca342c29929be38d43428cdc8c2738e46fe421391f21bf2013ce650a7a0a9414f8e390532009c2368469042621bc6f48613199121be4378ccf18ce38cc458c13701b121be1ca9751188a184e30980d88427009c23684651cca14f4152829f1c72084c6b98c5d1afa32e46bc827900825d4409a809b0712017c6bd8847875235d240cc3a910e9084e71c853d0426009c14c82a5199211a4236829f1bd2184c63084650cf600f406980130132204e988949884271b2c109881324b11a064238ad88427009c23684651cca14f4152829f05320e5c1098e3b18ee1a046704213804e11b4232853d054a0a7c14c821318d638ac669868184f2010486042138a6a39941c483710072009c234846d08ca18fc29e82a504261a046228cdb19a209e40a18947013e11140cb86d32e511a06bd98613826a04f46384213804e11a4236853d054a0a7c3658ccf18ce3ea471940279cca14f4152829f1c720a6401382131bd2333c02390892f5e0dc41ca8e3b103235e2109c0271cca14f43578213053221bc458804721122fac1198371072a0e2430a868129962b143098e4b07523962309c63f086620646bd8d7d0ec6198412a86128d0321bc7328027116242241c4839506e22fac4908c6b0d0231da490c86f1cca009c4589089072a0dc45f5892112862b12490c02710de22c45f58e6521120e2417489211cd6392c1d38e589243009c43788b11cca42241b8839507121a04b7548b18a7a3994013886f0c7e0a9436582991592204c117975104623384004804b188a185465c89211162421c486824119952b261b88395072e32e440c8ce08d03206462e8d7b0ec61a02562cd751032383a437c53d054a38e414c8cc910de379456482ed1bf22b1425489011be52b1631f8ac508812b26017861118c12b1632f87270ef322e43bc486f9c7221bc630894384ae22da437ce390a7a0a9466486858532184609a80d8804f18fc29e82a51c720a641218611004e00bc43788750cc2250c6648c61026a4b643428d54928721bc43a8661048618fc152829f04f21a14562486f848618fc152829f1bd2319c1378ad71c021984342d5ab20cd1846732853d054a0a7c71c82990d0a1844330886f1bd2333c700804704de5ebc7158c671c761a041b8838306ee1a546bc89431c5121be34286610c22399429e82a51c720a6443a886f04da381466580472f5e383c340837107060ddc34a8d751c06250e30c901c90df38e434286610cbe2eea342c2431cca18fc29e82a5053e38e414c886f128637a46678ad7008e2b14bd78e3b2eaa1a146bc8917072a2b224a1c86f15c614f41528299177a09b466589431aad2ef671c886f15c635541758de490df090c437853d054a38e414c9067177a24744148c5910ea014403b810518c609b406c8cc898c703646654c59848614f414f8e391bd23804018826f020a53046334bbd848618fc3424bbb9bca0bb46fc487590ea318c1368c6090eb09cc13c8de490df18fc4378bbd10e92b8e12188b70a7a0a9414f8e3905322b1456b82791992355401e813525b12b5e14c8de9199e356c0209434958b0a646308c67188a31644a1c047217522de330846d005e18fcb69890d0da2527a40cc0390c7e24843bd881911721b3c3088779923a19fa340c63f005e09ac34084410da61b443ba909b0c151a0645b88b9128624743ba86cf0c1514f670b86811c3a18fc29e84651c72379c365829915ae2b8c7128e190ef208bc118804b0082193c6bb8c652a4a38841c1826b03322b12571c299102619643bc8233008e211256bce1904861a0470e863f0a7a119471c8de70d960a643bc8ad710265d7cba8826d1c4a38846328dff0cc2398c3429755199a245c6bb804715912b5e71c8de70d02387431f853d08ca1de412186cb05325eb470997ab008e5ebc71286950c9e388439a860b122e22cc4908d77258a319404997b0924300e485147798ef20e5401c8d768d0338e46f382990cb6013c83982371c2e2484632826f0d0237fa490ce171c72379c02782990cb641cc121853d08ca1b2c4908dff04da09c4bd68e131c425eac39a8e190c16425448e8d77105200ac0cc8e6e924338e46f3804f0532196c11b8681875238541c48e188a7b38e46f38d590a7a38e46f3892104f638841368dff0cc21a0431a82430d963864632846d005e10f414c87791026389456b804b15c61a146668917159322cc9624779872a0e5c6bb8e250ef2428a490c53d1c72379c365829920e6387431f89211c42193cbaf8bf104662114666804b072e12bc6bb8e250ef2425a490ce391bce0a64490804b045e0e5470c49218d02319471c8de7053241cc70e846d005e18fc29e86cb1aee24844228ccd095e5adc564800d0ef2510c1188e250c322eec1be836b1c292b5e6bb8c651c2e06d40cc838315ad1de61cb8778959341cc70e822f2f5e1de671285350ef124868398e1d0c7e011c5f5822f1c4a) (ReplayFast.packedGroup 6 0x5054597485387f638cc4278b39166a48544b1896722fe457c8608aa50b06224c81391592c862ca4599815f10a62cb2860c9ab135a063407981e5038242fcbc68b28a17f1f14aa450a38df2156284dc4eb0df24aba833c35b0d461d82719c84f16722cd44d689ab166e2cec5978e3316525e343c58aa50b06419c59880f50a22426c2b485750aee24bc26987b10b66170cafc509b83ca17149454e339676424455289ab135a38cc59885112421424620088938f42224c90a5067a436563a719c5cf242a259c8af84df0bf1213e59c8e33109e2fae0fb90e494f745fc714484f967238cc872929503f207cc595884f2452141c55283bf14ba2cdc598902f24fa2cea427d0e503e6213c55248c5a38a4852427d0e503f22cac0f99295077e213c4628b13248a29ec65148c58f12176c8c7484fa1ca4a540fc8b2b077e061c5f58a5d165a2ccc2c2806f234e213c4628f6f06522cdc2868b2f2efe2cc25f5c18721ca07e4595831514ba2cb45f583f107f6433459d4e339672419c8488201288a38cc20881630235424657e906716722cac84881050406426c2c985db0c02136c19483f921462cc48a591ad2d522cea851c32907f2075cb3a8b3b1146542420e83b71651426e2c985db0c022cac84d8b310a1a2cda84dd09b24522cda84dcb2d01c258e442d88d926762cba848d06721222a9484bc1fd14b9424657e9151165540be19483fb205e45ca833d0e5167138ce10196331c6538ee0378e3aa0b3091c7b348939126061c1b19130a0a705d42a450438b224c5a0ebc4ef03ad41068bf88a7233540be89188d30df213bca01502d86522cda7d4d4211c85075e1fe81d69ecb138436687bf2cfe3c0637c8efd8ab2253a77bd3b92a19180e0c680f303c9075e37c860301c2075a762d50d0def0efcb57895a8deb1bdc37a89409d5b5cfc4a748018df21e844004e9ba38a1ffa747c04522da05ea73dd17706bd39ae7358b2c9cdf0bcc2174e6b965e163c86b8b39247e1bb49258b369cc7147cbcb4e618a1a182272ec6f90d9a405a725c47300d658da628cc51253a3512723c1f72d59076e07081da9bf337e43d94e3b878a251a71cc3c502c247ba719c2030822046a32bc5912356144c35091270bb21ecc2b986569c631e840c488ec9c5316148c54e2581c213a422a818525b6469a710c44b253a06d270ec1c72bbe074a5dfcbbf2749385e2c2806f25a5385610b82150505383e00b801d02063a6a32bc48d2eea195c9b547078ae61e8c3834e0ba1225af203ec57d087e137422a807c9c131ecc0bb926a9c0710fc69f4e0183fe37fe204962c9bf3412c8569533009a49aa6f3ceb7048a3d426f2c6a10b3252642b987b3091a12543c4878726d5361627c81809aff122c2924d77a6321a8c1a196770db21c243ad474983121d226adc2950619356674583791df9355e70582611bc935563d3868b0f7133861cb944299a71e9c3d18cd299bb33747b28f01048a3b1266eccdd1d5a09347474cdd848e096477b4cdb8aee40b404a87bb20a5334e3b093570ebd250e1dd894298ff3254644824518fd33361a396de9997223481741638bba14ac966878922921ecc43684370c9a0134b2b856f0f4e1e8c8d48631245a058a63bd45106de0e9400694ec98e70d74638c1f5085d31b601f92c098d702ac80c4c698bba162c3c4919098cf07ec8de4c65868e549a631c02f2d6931860fd930898bb006401181952aa531662c587b8988b061c5f5c3bf177b4e248d34bbb8f4a1654b4d87b895c73c0c12e8ef095b31e94545936510152b5e3d29780959310fc87d444b809a112a562c1fd2d59251e0b092b2928b410c9714943880a1e840c3970a9243160c48dc1872cf1240696687890bba508c8ee40a18816477c05085c725ad23fe0f581e90aee171c9e34897803e008c0e7936290eb174cbae486fa836510c3f841a1a1d20682421c1fd2e5920662bf90408eeb1e840c483f92e151d261b191b88d0b4454900904a8d03144c825460b82c25e6a29ed18122b1058e84187ee82a719243a286e880631adc3a486ea805717243e39058804f193497040019c7237f4013853d054a0a7c34280011c62336414c80472f5e545c3d940018d0a14f414f8e390532196c0279073212a08dcbd78371071200ac7158e3b1af238a431e8763000238cc0188e3504e2054a018c63d04861ccc0188c6704de054e1d48e0080631d8c23781990c16245c48d88ff112e1dd41e587d3217d000602782990cb608dc1b89073048641ec97e948d006211942998c67020a1ddc0cc800110522512015c04f0532196c11b838920e60a94136802b02a624046698cd10752332a0a9ce531c8a0ea4704402b853241cc136827b0cb6013c11b83890056391c72a83a91c1500ae14c907304da196c934804f046e0e241b88243212a1ccc34088751aea380c702846f0c1606640158153122e210c0b1468184861a04635881918d11a0634096d48d0b009c29e829f0d960a644228e5d1c5a393c32d907324d21a54121827b04da31b47308e0700a6240472f846f2daa247441483a91c820e3c6bf8079833200ac03c41678cc2059a340d4091229184e330825702cf1a0ca4e9066804f38e46fe8613004e399429e82a5053e0a643428e3519ba39540b39095072a1864844826d1c1640741d48e4682cf0a6402397af1cf6))))) (q (q (q (ReplayFast.packedGroup 6 0x17e44da863d2a8a16dc42d889313c6380499f8a368ec7258497a87629127270c31e95450b6e216c4499445134a274c0e3849b0bc61f04470885725e9224e3d489e50f52380499f8a3e90b7101ca23463d8022008c00f8019261211c431e85f9136a216c0fc89a490b718f44d285f9136a164486b89bd1312004421b80192792275c200885b1c8e445c4b78099137210fc0378407194d216e4eb89d3138618a4311861b0e461b9c72e89ce8c7b17e44e189bd0c7a26d487285db086e4b343e981d10bd2080444b87bd0f8e216c9dc849b038e178c2e988e10aa6215c971898490b7126c0e385e3132e25ac4d088e110ae288a31ec8931312216c2f4899503a218f24cac01f004607440e781c70a5a248c56585cb0aa625ba42dd30903a20804b5693c30c7a2654491885b133d26563e0885b132e26744ca89a113271be481e485b90b6275a31ec5910bd218f242dc49b038e178c971885710b6238446c8a3d21522892449ca1d0bc6071c24d89930f82175c2a989791126215c9719237143e0fc43d2880b101e4ae42da86f314364c24b8891c5142d224e3e088e12612285a2a9c1850aa518f63d28c5c898f217c4b4885b11b21be4201969f098d17e644985f90c7a26940e389c30bc60624510849b13a640a48e689f710ad28d60fe930e944328d40c485e9038e176c44b91cd0f8e28da4fbc5e90bb6225c3de87c711c24d5a449c5f90b2217a431e89a5038e224c4fb8c5d0f4a45ec4d049f78bf218f44d289c3137a1f040e385e3093627dc4708857205127de2aa80110046007c00c84710bb25c3c4b745f98bf2272a4c5c3b722e918f62fc889313860fcc31e89891316272a4f6c7732211262e969818d03e643944eb89cf13a6445c82e9277223e26f44dc85b709b6259424d845503ca236493749238f8a1f04524463d9126262439285f9138618a431192d30e4618f4521921512d222b48fe89f70eee556c4bf477783de38ca31ed2d313ae07cc37c8e848bf3270c54f898b0bf210dc31e89ed259a2794813890322461ddc4f5892313de4334a8483f113ba0edc895492387ee20023bbd2230ec748544f7463d93862a7c4c585f90ec618f47e1818322064194481902727711d8e1fa89c3153e262c2fc92170d3e13ac51085cd148918f60e383f50be210dc52492cd262d17e62fc81890c7917e63b185f9243627ba3b1cfc303061e942e8863d0bf22414882913b0ede48722fcc5d128ea17e4a3389e109b654744b8463d8ba21f041fa81c722ea440cbcf885720ca226c882890322ce0f641ed87db2276409c2fc876306ee1abc14f863d09be1ddc49186d693172a7c44989c31316071c9b285d11d9657b44814ecba8ea3b2c2fc536591262a7c4c581c707ea10dc4cf9389259a265c0c48180953f224c54f92d313113b2e4ca84db09d64dd44ce4a9f91262a7c4c49365204e174421b89d7138e44243b78ecb2d1e26c254fc89326d629244cf921512ce457c54f93c18b9a4ee254fc9c328ea28b42fc84db09da13ac510951d153d4e264e184eb144226729b5c437259a0044011801f003211c481393659206448c90a89d6948b10dc51e92cd14894ace3d293652565445e28993749127445c44989c2a6d3145c9ba5317948644d451f4893a2a24c5c4d289d32772275c1fb921512ce25a49b588ad21ca07dc4b783bf112640bcb0689b126d2273a9abc437147e4b3452453178f825cdc4eb5117a62e269488b938926ae4ee621b80110046007c00c8471259a274a9abd15720ca240c9ab53898f4a17b40cb859118b9445e8ab8857220a065c88b93092a761dbcab189c6a22f071c1fa911713954e1e0e39134a6d7457c9abd02713954c5e98b935724fa274a9b4d74313594c5e3d292b326ca274c3d292b3262e10dc1f983bf0afe466c45288a7220a45fcab191590a6a39c40f08ff6a6cb43340f090e4a62f4c5c4e35357ae72272a98bc7a50b1617b4aa98437259a065c2088011004643240bc83e90a8a16d473281e110154c2621b80110046113ca99879102f14bf63b79562a5b715fcaed52d78f2254ca969c18d1f854b161fd93e2a5831e44765505387be4e1a765c58d20a5366e6c98d9b06ea0de476552b38bd21644aa952af84fa5b9a931c40b0855496620381f52f1149160fa8c76a46b16fc2dd8578a0e316bc2d8866c9a0b160491a46d58d5a190436a907129291c0638082a705423c6a380cd170536341237fc6ff0c1e1c02908c2c119c148062ee91609c2f061470b51fb82760362370c6e12af547be47e887ea2cb420c8b251e980960e5411751dd8fa60faa8e4c5910f6147165a7903d88aa10fc81e51b9856a0e24aaa51a985f610a2381c6b10e05462e2e896e926d106862be81a1271d34066898ceb05363402261c455087e126c23992070985392e22a93c108e524060ba91c8917f240421b92cc903b2b6c2a792808abf178c26e84550a4e174c21f881d11d6157c46688bf11b2392a63bc3e118ed24062c58900a2ef160c9f14c778f1654f4a9091bd08625ccc3d993bd06ae31dc8b9d1fb23d145b6a408dca8c3f101c032c5ef01e64f3c9e68345226217040e685690aee019430f8673052e0c3a898c0f3279e0d141848311039a498a874c2591df543061ab84269c670634bd44853967638cc427885316562cd407996dd242a2a944b3858322be) (ReplayFast.packedGroup 6 0x3a142088cb5048a329c65c8d939b0e465439590a0996b37c41d883671bd5329e1228037043e218c441832d0e560d9c73483b11c91321e7428e750e523a0a63bc7212ee531ce04792fe98c31034390810125cd3176390818d081a0404bb981ed0ae649fa610c59903e24bda54fc567249d291e1b59700931f0804b56448f891e01cc4bd4973931e25ca522c201278527b62ea89ec948715fc426c3bf109a456251fc40d2c5928f61df902e946f004400f80d49453175c7b24957919e255c9d947fb8b9e126ca3685590ff6240c2a785f4944b1efc9494a21a25e5a9250ec67d23fd28660fd842e93b343b43ed45458bba10dc008802313b215122fcc7c50bf1283e205944693c707bc0c689e2941b07bc0c691c294030fcc9c349f786521f141fb86f91d3527664ec916093eb505497c931a93c710349e549d98f2e05e24e1c7c10bc6126c77b499d886e412c801843f138d263e247898e8c7b3d0c7bc829f1fe117e6200888a8bbf113c9d395328a9b071c0c2955c862717e44da854d020a0c4c2ef89c3133a13b431e862d004655e4204852306de3fec7eb83a71f69123e037806d13e90c4e2ef854d0f4a0414189863d086e004421c80190b2a449c49180970a42123a491c5952241224e2e889ea8d1315ec34444c781c21f1426345df938618f42a685df13ad131e27784c68bbf265c2ef89ca8a9b15344eb8923062618f44e1896f13c626244e589d9138e061c50089f7112528060fa889391262694b78818093c7004401189e3219205e24fbc40b01e623fa4f7c40b18e5278e3d285ed086e162c2a285b5278e31724ecc4e509d626e49b489ce932b0eec1b18fa692eb366c6c9837706f63652491c5f9136915362fc89b50a9a25d4491896f08021e842c187c50c7a270c4cb93eb139e23cc4d24975924618f44bf925913d1248e65a854c91e707d4666454d93120c4e4ca896f0a9a0c4c31e89c3139645c44fb89d6862718f44cb899513860c4c4798313143a18f44ca8997138625bc97a885f12d24854b4a8a4291e727a44b889ef0bbf13b44f54313862615342ef889d881255ba2efc54d2a7200444ca801f01a618a414b854d062618f44e185df113a1bcc4799441140225d426489d891e754a4008861b046609ec977489d8a9a21763d293ba8bbf18a430d86ee862715342ef840910ba0c4c2ef854d2a52008c316836f0c522a2c21790cd0e9a054c1768a032de23ebc7e683a91e1121760088313132a177c7e1854d2a52008c316836f0b3218f43148439084606ac54590cd02a60fb486495790a42280caa68a291f663fe41d38fd48627177c7e187a50a9a0c4c2cc84370c5a186c1f183df0f36217421181a7101616d42a2485d8a9a177c3e8c4090ec70ce421745df8626007c01181cf112618f44cb854d132a270c50e87631246217444e84210bbe54ac51245df8c5a18a43e8801f0046073c21b85de913b18b4314801f0046073c50e87630fa210dc217889d0bbf0fb49608399226615c42ef9362913b287444980230c5a0dbc16083df1f52283a42ec62d12462874011889306de178c2118425141a0f7c507836307b2308444e88f310ba126c97a89e2941b0044314801f052e034cbd789ad0e031c047558e9d053a33ba3b1c437002210ec2968023259a1e2c3f587e302fe17242b891330846310a189c9950a9a008c316836f0c7a270c21b80110c36541c50e90d506264b341f183e1046e05fc89984231dba370c50643138a9a541c86a87b3143a224c00c8995003e040c2cc86290c46248c1898421084606f450c94cd0e460c3414583db113a226c42e876286271534a8390d50f6600644ca801f020616643148623144210940de8a19299a1c8c19c8297062528862a69507124628744498a2107be2896507836307b2227442e92f51349283e5098a0f22f62772510d507003e1ecc00c8995020618a4311829714421a8c12083089443265400f8629052e006408186232ddd283650689772d46277250ec3ff080227ba50cc5990022006435186a1013606f22a6c5f9138618f44ca89790a9a277c0c6976f143227de276899713d74ca490a454d943213b41ff854c934307c466649958bf226d40fd9789132a17e44da84370022008c00f801913d627dc50e835d133e26844fdd2c108e12686008861b046a26842048a129343188c00c8241004618b41b78363081227ec4d096ca943f0dfc71f4a1d8812291a4fbc3f1133a18f44e18997132a273c64389f70b0226e24f5c99d0af60fc431e89c30bf226d44cb89eb143a02444fbc7a10f8a27dc4dc4a1d8ff214cc0fd8599002214b4011801f25ee06f40da81cf0ae205fc63b85df1595285e22a933693ef139444549eb933a18f42fc89b5132e26544fb89d70a66004401181fb036a05fc0af859925ee15eca83876f073214ec21888df06ba419497a89ea93ef270c2fc89b5132a14cc50b899d0c46186c04780910d5227dcabc8a2e93ef14cc50b867b13ed285e0fd8011004654a4523835d29321ecc2189311073205fa4fbc4e500d634144618907177126861dc8de6933f166498c857718c1265e4cb89ca932b270c4ca8903133a13ac4d08bb9133d26864ca89032d22270a4cfc5d12771267631e89ca932b48644ca49978ba24f024cac5f9136a07ec4eb896b868a549a470c2f11015224e0e389a48c7b)) (q (ReplayFast.packedGroup 6 0x448630a85bf0b6a4ff48b0801502aa111c9a24dc9877637227d1c7c716952f365dd85228c0b07cc302480587e6456440291311f461f1c20883e90f9a1f3c4d789b122420ef45e68b14a2b31f1c20883e91fd144c67d187c708220fa455383bf22430fcc8698fe9081a2bfa88bc40d22070fcc7f450ef840e3992867c7a50b2254ec32587b8a1530dd46e85097831a07cc0f343b187623eb2816c3051e0d3e8e20887cd06d2393e3e383e9228539063e683689c0f012cb724bcda602526253ec411109e1f4c53e81fd23092a060478341051129f62cc8a7d0f4a2a04735905d0c1211942da8809227a5822540c84f03e629742cc89ad13562bf41f9910b03125e7c594832924722cda53ecb3b15022c4c52e8bcd166e0ca453e876f109e0fec9818969115a442420b85d5076e2ccc3c88b28979b29f43b7884f20861e7459783fb21dd2a0653e876f109e2a0430285cb22112a06427909707f64c0c86791f294fb29f458983bd109e1f4c20883eb1f8d1eae36687ab2a1929f654092d514fa40b451a8a5c94fb54ec59d8a7d2e7a2bf2540ca7d2a764b5454081fd02be213c52e8b3716762bf40eb8b31179a2cb4b4791ad1652237c0ba8b33271e2cba540ca7d2a764b545408a5d166e3f5457e832903125e7a540ce6b2a764b540478341166e2cec7ea8b2f25ca2cc4287928c94fb54ec96a884f0fa61664208818d03e61ddc81f913307d629f48168e2d1c9e09cc13f8e070f6e1e8ca2883a91c8129f654083fb14f929fe1db83631f4529f64278a8114fe4c0c4b091052a1a29f2850c7c507ee10648899333115541f68ee884ea0b31934b97504589064a72817d613019940a6119800b2b693f3639586ad095e1b5a296c2190a5e14b47e64fd59676101457e4fcd8d7a47c27d9c25129493e1e1418ae316253dde307828c8df71ac4a58872f0cbe21fc47e86fa9ecb049cacf45318a5614c4b254f338cb21eda78cc04329dd3c2e31d824b0cc21a0a784c74b27ad3c0e3ab86009df30144086807685a70b4c8fd45058ac2565a087c10f0952141277bc665295658fc37e487390e620f40724cbb85320a7c6819095197534567bb8d15054a3c62778d6192a360a747994e9fac323da2678ccf1054e0aac14e8e9e99e33394678829b1a15339614f82a919c9300e15382ab18053b2e1c0976a979313fc2818bc89a9715f48db45578aae240a5e3cbc709f613dc5464bc7950e140c5e34d4589ea35126a4cd4b1a92400c25690049a97352c80784ab1aa1352e25484af1a953b1e20e90cf0ffd3abe2ed947c9d531ac4a5b907d05192376014811500ed141672e846b116a23742824e9d82b205ea680cd011d3a3a9c14e8e989d3b0a9c1508f168c6f18dc754444988924cd4bbd4e9b80de32b242ac74f27ad1dee1fe8854807300e43bd4a8f82322a3a748c3ff2e193a2e1fa9216994300ec650448f8486123a2e0c5d70b8101f62e9807c9d13173c9bb48ff881623fa3bac3b70ee939e601d97a09cef07ecbce4e758b0e49e272ec63f2e61395e3d2975a9c930a9cb6246898b9e1a22222c647088938fe14f94b29c6b0e248dc4e338f4a47220a9c6b702a538be02096c287130e24b5c45bdaa620c4a05bc5bd016d380616195169bcf0af4b0e4a3b85a228ea23ac4750625366e1a592e89b2b1614b144a578b1a4d1a526ca4d14ad364eae695c8959714b45654d898be23e1a6c3c5d3250935e62ec95e49aeb0e540258178888b00ec2224c5988121e948b8859915161c84189935f0436085c4ed83ff1e163f423cdc7a70cde5262310c6150c421e9c3498c590f35357e72d8e3d04ca357ca668c789abf38f472d824d1c2135760f8842e9aa70fd4bcf4cd1838e1744b224cc987c22d32662c03d25b132d667097a29943191c9ee822099370124a7893fb20c1322e15482ab199131fe127824d18fd07a60f496de86573b241558cea83d3322c0f4832b20da108417393df196a0a5c898834705ca189cb6e93af06de55c470885211936293c1e08e51076238fa64dcfd7048e37ca645c1e904860cac6708407085e0b9486a81ea9913326c644904504ce09946454c899936322477882691e05326e64d8cc5049e09446504cc59936325412b8f669937093412a825319352b8e5718cc51d8e093412a8eae95c73344571825904c23be2668ce8b1d12099c7484cc5848a092c82c4cc1994609247664cb98d7a42da54dd72b2872367252ac4df1535293e5278a5515e613ec5724cb58432002c00f80b5235d329e118822f0c2e002c14b4c87998233141bb8cbe924f1904a4a41e983d2101c172842e8b83138cabb43119cf20c44395872f1ced0c4671b87271c6907a6203832b0bde07a40f585b70b82171cb0e942d06220d1419f8347275e41b42ba84d90a42321c591432b9c220cac1ef82b5080e4f7c65a432b9c2232e465382ff055e0f7c15e82b505760a6420393df06ce0cac66883b119ad0cae9ef83670822249c1238d8910c6220c19583ad1abd0cae1958e2e924f38ac72b89271ab9287e1bc8a1e9973329c15782bd056a0aec14c8d7505fe35e42088cb91b0e35cc6a989278c82091449394909b1300dc10f91952901329e15783df057a0ad415d82991c22101c9ef8ca71b2a32d420882451b3632e46c98d889b370de420393df06ce39326cacd791bd20dfc7154ca79c7a) (q (ReplayFast.packedGroup 6 0x3262677d44324c226541378f7b1efa4adc64c846d167d300660b8c01274e33ba7d8cb2906c63ec2810cedb0fd21f8c3f5842508460f8c1f08c412852310c7ff903905560aa430b8d430d2a3b7276dc21d0846100476d8fd09eab071c92092f49db70f841f18423084a08746cb84011db62ca47aa8fafa67e2bfa7aac1f103ea2a9c52f83c106422c5496a8b48897315ec2e6852708021e843e285e5038e4bd40c0885710b2136c47788ed0932114c25c92f916853c5e32790949db7108c8008fd106ee3ec26cbc4011f0521063be87870d462102677cdb106ea3d52600cd971f5e3aac6008edb05563c5c677906d015e3cdc2e44faf86e63d541548fae9e6f40840fa96f69e2f0a7c9f24dbd8cb21a526cbcd97226236f26cbc37306ea365a65fcfa11e6e0a6c14f829d1d9a3f8c9c98d34932b09c48c3421d884a4a9c21183e307c22cec10e8995197e2ae45a68363272a0eec95a8f26997f265465f83e1254e2d341f18b3b084a108c78b501f808208ba78bc1fb14e24e54190831917263ae696a8b2697bb4fc46574995932a0f8410e92a707c610949778ab9169a2cec1b383bb0036003406d8d0097b34bcc3da499587c20f8c378421d87c20f8c10e862786d20d9c313801b052d087665f83e1254e2d34212842307c608745ec8bdd052e3ae45a68b3b203e517c1b19395132a0aac6438d23070634a25eec00b17ba08dc32787b297bb3ae45a64bd9843a0f8c1f092a7169a108cada800b2b1a3ae210ec3e320da32fc1f092a7169a2cec212821d12ea3acc15382a91e2e42e46f395b5001602d440296e103f606b49438a7117b204345ee4f179d963e9c1bd8fe09a4b28c41bf8da1054636d2518ca311e2d32fe3f483e1254e2d341f18b3b084a108c3c4878717125b6c1b18995272a0aac1548eb9212a1a5465f8d2502c24e229cac3631eaa4e547a8499586c63ebc4ca93889d730d8c75b8eb9272b0eec9c4c3ff157207c45884d8f9b4e36841548d8e99df35041548cee9cab0c54a1b82a9054e3542702ce83084a3e726fad59326ad355e6fa8d571c0937d69c48e55048e37d29c4c24b04aa37b254fca9f21ad4e060dc818b2a814dde2818a2097671dbc87e4a79976629e427b8a749767140c27c8bb29c8b37cc72983731c894dd6025901d0c3208d29b5c50314654da69ef83670fed4d9644f8b24a6c7511c9afc5b70c094d5e3d2842b10154d4e0fd8089036902160c78084a68f5d3490a533383e20634a39925a913f227c57d532b8ba2543427b932aa6530f7c44e524d8f4a10ac9a9489f9642071c92685d11b762a8c1ff81c72a0e1dbc44f8b150f2244d458f524da2f62c9a2cbc59724994c5e0fd808f06ae5b8c140864f050d4be626884d30de6037cb2e8802a5df0da4b6d876924394ba6a1281b4a5cf0fec9ca4eb1837606d40c682089a3b33c47588f210542347296cc41b114622ac40ed12322be2072774c37306ee3ba274ec17d1d3a0e7a953c423219940e681c95b69edb5eb4bd54eb39eda4a9c7ae83731d654a9e1c083771d493db67b68ea706f63d42947c1c707ea58d2946c56b0d8245f2942d2d506b2334c3dc527fa6021eca93cd53321e242b2937c50d24ed49660f99510a49f1664919523d8e4e531a91bc63f006a110290bc3ad07523d528f8c63b04c6406a8eec053049201da30ac61529b519de12b86769d53029c12482a11d5119de0148676a39b000466f8e23054237da8e4c64f04f61aa28e2c31327ea1c8a8dcc655059e42528dbc29f021a38fc9c0832ea31716a42d5923d096945aea088ca48f331e648b551858a1e4a3a8acca891fd903c63e687cf228203c2890ce3d08463de2827d7451dba0dcc7d84e4f8cc22502720cfe928923eb262cc21704320c2a5e6cecd06ea3afa507c4f7209e54324fac3ff1cd9201600592a68c97162c32546bf88465402325c64b0f1a1ec2215c80510ba201c40287cd06d21afc3e3842f08560fb415787f68d7f20144fa8c59141e442c35f4a0f8b8e20144fa8a0f1346269456b49f59c8220144fa86bf0bda2a9c4c4898715661e945e68aa1081607d45458a4b1c9e2ad4281918b22b22ac2727d57910092f364fa8bcd0d7d390640289f50d7e16d49e4954515422f368858aa6900b39044028e4f167927d65e687c707d227d43e683692285375e27e9022979b27d45e6821b19070eeca1d4bcd832e1e949b384091516320c0be91850b06171c89093cf279255e44fa86bf0f9a1ef48db8b79170a13acac08bcd07060df41b48faa979b0c4c5e68dd6a36f160caed5185a2424f243d2936708122a2c4fa81970d7e1ef44e48c8325b62e0a890c7a526ce102454589f5032e1afc8db912119064612890c9f522421afa8dbc6bf13ea1ef496d5121a216268a641c58b0e3e0c4c3d287cd0b8e16d42f69141190644848b55185a2162c224fac7a5100a26bc4d88b3d230a2d1c2c18bbb167e1024abc936715162d245a186f313ea2d028c2c805167a26c44d796c8a2cf1c849974fa382c22d526ddc1c72c411afe8b387c70d7e2adc7d187cd06d20eec1b1918502fa2e1c0b08dbaa30b2a2c3d287c713a2274c2f69158a2eb58ac325875aa2cf1f1c402840916b51afe3e3880516b610243e389d313a21f3454595291cae1afa325c64d0c9645828acc5c70b6a162c43687b90cd2320a898c37f1d71) (ReplayFast.packedGroup 6 0x3dbc1228f048d13091c87446639d9a3ad4132824d190a17e6a668e928bc3001c1ae8411086229040998435023617743c184bf162616ae2b18ecd1d6a099464245638ac6328c12c8c9c8ac7097c56944bfa6aa1a3c1408217244e4fda229cf3d05363dca21acf432bb23de20e1c439087613441894139827610c2062c21518a608c2003c1c3043a158c7d7835d0822031408d800702721d6c84a8cec800f070c2b1821d0fe2076410c84352272001a21ac563038608743f88faf06ba47ec900875c800f070c10e867b1f5e1044062811b0ac61fc43b781f50402001c1ae8ced29be305428b85111a762bc45728aeb00fa2b7a0e1d19d000e0d740e1843083b310e421d83130a224b7a062c219018a22fa0e2c75f02820a1a0e1cf7d03d103163c483e10bba3ebc8c48297100a4522003c689000e1b640e281c2800f3ebc0ec86df000e46f414b83e103d242dc0058627046e3af2003c1d90dbe1b2c3448faf2a722ae43d08aad13122a9410c835d043a07d45508189080a22fc558857b018a001c3be868b09be254c55741d983861a240e2c5171556160426d953915721e8455685cf0bf1070e7d7835d0eba0bfc0e1814b029a02bc71141c3843a3d4a062c7a1080a1b6436f86cb0432001c26d84f1018a597c4dc917d0e1a1fcc2d992df0aca1ed2062c3131b12015e8be9246800f149c2e785e10bea060448189050b5216ac0e181c520ca448c47588cd096a07644018453086a12c406280df00ae1bcc33184bf087e24bc4df80068d13158c8d78c830b063ebc10c835d0fe21dbc7a984db0a2e144409d8689062633b484a875b0cf64a9c3e587f50b9617742fa89050d0e4adcb49966d25e610fc95a8b60a5e754f45a052b796c6408c3518b1ea56b5a4c03e953d167d4a9e3f882190d1542563f8877d0fe2196484a4f538fe23ebc10c835d08221d743b08f530d860bfc9aa92010292537c676811b135a49063c18630a4031b0c10c8a410d1546be64191bc8d132cb45978689117e2cca8b6cc8b2041320e7d783e103d2189c64145639f5e56d405a801f0016004c85c86d90dbe08641ae917d224e158c3a886a3013a05222b1c7b90f6615842b187e10fce50aa898c75d05fe50f40a54d4b8ba6352a84ac2191b213ebe1f186e30fe208641ae842905fa0a443ae875b0a220c4c3454f538eba19a43b047c9827604e4334875c8f0717743e487830fe53d06776829b1de536be21c8faf0625364638a83130e1d363e007802102f655b269dcb8316f62c2c5c781c725c61f1442b8b7119f7178caeb49538a22254a629c68f2459311e6238251049e314a623cc4704d233ea68acc4b19f2095c68d4d039ec236bc1ba8f52982b052417f875c981f0a7469e470d8b861c349164be3982a303c14e8be2986334546188d03053a34ea681cf4118630aac14f8d02980b006c6184c019b1e30046028d909bf70e0c6fd5021962638f4708902104a2461c73e5021ac9a38f27e7d089045e01040a34fb19d46366475a4faf8a22134a7bed539199a2e3c585894315653046007802102fd28c66088a309ea316646aa90d92cee4872664c7ed0fd24c7a0f4ccc903d20f847d74cc9aa7233227a6c015001205fa79bccf1015e322a75bcf511d6e0aa47d34ea781fe46ba518ca311d4d3c6e8488ab29de3163474f4ec99a4a5bda6aec22f23d24d4a5f4cbe90b9133c60008d5d19e238da711c03d01b535760008e2299e30a6c6fb4c8b99e2322c6fb82a719bd33c66f49647199d121e17287f683d3121c10e83e11d9205f4678842126d20b840f44cf1843a5b7a243c21d07c2101c2434ce799e2339a243d0e3184200fc0c693df03d635740bf805d02524b343c487b304fe121ca614edb880e4cca764c3e102c53b0e02094df274a1eca74fc5dd24c22efc900454b8bba152a6d4c2ab1e2936966d48da51e6a0df47934da99d3e36a41ba8f2c9d3f0e0c1bb8da29d2b3c8c68682ab1e9932f665e829d054a36d265eccbd053e330a6f1cef11d3d370e96a87e91081366614d829f1dcd343e14d82a71a1d34766f18eb499cf347467382ad1d29339e67382a319f9304698e8c109863003406d4c119d320a7c7644c059b1e0a7c6cc4be1980a30445f04c2585525204acc916c979b370c5e68d9c98270aa469383731a61304660882a9184a0dcc6184c1198260dcc6084c05a9ca3b0c60282ab17e93b0e1b982ad18493af64ba817d100a1774ada86c50fdd3aae3e281c708064f8497146758cea19b45714dad9d563af46d683791ea13af61bf83731b553aae75394831b21378e79282a11a41371e7ce8db1855a3482692c00b1d79345e05790c497ef0ddc5fb4cf599ea3ad414e8ea299df1f94a154c99835a00fc0bc4c0185160a6c692468b8d1643625ecc2ab1d9112e66f184b907020e0c6ce44b99b9e0e14766421d98020874212842307c60f84b6d90b10de20d9c313801b001a4bbc5ec91490b2216543d084b919320eec1dc8aa315622acc55587c508024b542e69469156912e6208811b154e2d145a38401030e12e43808cef15fd32662008c9899df07d40694c999f9e371c1c28ec2980308742008edb0fd21f8c3f5821d0f8a109421183e307c23f447d890211efe305c60c8c01242e3bd46778eab05460ab478d8f551a2e41b457f80af0b9207c40fa8f37154e034c6d88199007a)))) (q (q (ReplayFast.packedGroup 6 0x7ec6ae842f036a0c0c09b8ce71f0d04e61ae800703f646841f18065230e178428883130cba07a4378813912ea1e1410c865d03d207ec8d083e300ca461c3f187eb036a4c8c5f09039052a5ddc8df478583f604dc0da413986ba001c0fd91a107c601948c3865d02721bc631380b719cd19760fd91a107c601948c385b88bc3001c032835d03f61d8489891a107c6461c97785b9027307a409c8dc08b73158c589406583f64c3a01dc0070a2e3792003c35d00760f8c00393a3042a1b8c16d80d10fe2019409d87c902421d7419985b92b161c243ca45b980760d741f180070dc60b6c032813b20cd0c1e8548fac80cb548401dc03b07c2087403281e9060e114e6fe8e4d2db642c474383851b190c1e10e943084a33ba4766837b1fc907160e28251054233d2128ccf506f60a6c68f41c599ea0dec68682a706f63c8a0a7d41f283904e651883751801049e18983330bd603d444b40c59d2e3cb41c28da2816f30141b34065807608741f0800706ba1044392810524c21bc403280b719c2461c117941b1f9e47a4020875b060a40840f48139018a3a540a781271e2a0df46d0414f988e33f209cccbd0272053c14f8c4b19f2346468d8d15116d053e6a7837d1a4d04e614e82a51eb20df47cd40c5818a3c7401a81271e423c7c6478eeb0c7e11b4282412785563d2c7778453192503166858d09189233dc45b8d06816f00ec1f0926100ca0874003835d085e02dc020804b029e051c062875106020a1a062c21d027236347418ce318f2396c73884af03322b3a05bc03b07c249849d88065043a001c1ae8105046e5634327875b0ec202dc717812b043a1c940628139024e39f209cc21d1ed9049e6b0907f1c21031610e9719085d02de0a383052c81019601d83e1043a0d7402390890d2a4e4c327875b0ec204dc21783032c8100ee1ae80c5016e00ec023812726f208cc218813b02660192093d58d274a1fc2032c35d0ebe53ac875403b86ba00ec03280c5016e049c09c82510ebe07142f0891e84a30d7409d8de882730d7405b813906ba019401d80c5016e049c128830718fa001c3b286df0d963b5405f875f0b7219741008a4128b61c54387878329e212445d38bad17524e6c5d5465d86ba37a2183c35d038b04cc6f4406586ba001c06280b7024e094476a87650dbe00ec18384110e4a04140e28c8104d2114c7468065027637ba032c06706ba1d7c1818c9b219a019476784910cb9114e1349099121907161ae8ed508221c940828133026e047c216875f1ac60c0c746944b03890c1e23292e11da211a42368ed3026e320201dc00706ba031405b812704a21d9436f8ed5060e0a6c01d846525c23cec234846d1e7a04dc648403b818a02dc0938251060e0a6c1ae80071daa1d94392803b0a2e1d7c2298f4100ce0c0c21681330e1b326c248445384ba18ec0828f0b122a421ca528d67023e32440168504807703141ae8007016e049c1288ed5060e097414d863b0eca1b7c392810525c23cec01d84530ebe1c347a085051e16324448a811f210e52946b3470d860643340328f390cbb2ebc2028b9888a704ec70c430786ba02dc09c835d000e031405b812704a2114c64b802d1daa0c1c31d87650dbe1c94082875f0b7214147a085e18ce60904009c0090026036a2dcc46508de11b49708f848a0b014c33093da88a7001c1ae8ed5060e1d9436f8725026604dc08f842d0ebe0c0c7a08e130c7635a4229816708ca11a49708f70860f0d741258263060e3d02128c35d162609442828f970496098c77d8307860e3272282c35d04ba096c1228cb1060e3c3a128c35d1dc63ad41348251190a3a4c183c133026e10b4181875e838b4264a524127818a0d7421881c5085102de062800706ba02dc9d481270f121eca0e2c28305120c0ca5f41278822046c21840b7818a001c1ae8411042a197432c80b718621d6c093870d0235049e1ae80c5016e19743ad8659024e08dc020842d060e051a05bc35d08620d74062865d0cb2049c11b800b00821b6405b87e70fc2003400381f5039e071205bc5b9094a14443af80b70291071632c8237002208542088505177e046c0e2852f17c617220e2cd550c61049e32e8659024e0854062800706ba104487587970f0a10c408d8c310db217846c881c48bc31784ad8470d8f06364232ec0c50f65178621c843b062614449ce4333887636ba093c86f26f208cc0258041001241cc1ae80c5000e10443928105024e090432e85e106660d747bc43338e1a0a7479f8c9106663cea386cc4d1a6e34e4199c46d0c7209a4341909d06651786208843124da046a093c35d018a21bc9bc8233008241cc0938c891625049e1ae8007020a12fc6908f71192e3bcc7ba846d0ced03162f0835d024e10c49aa8007018a2fc4023812114821a3c13880db01621c343f8874506191c3610a922d0f2a1e1436c8d910d9103161ae80c5000e198e25f8f788bc30d7409380c526aa001c4ca86951ef2303c3788f311dda0ea479444bf981e3d0a062c35d024e10c410a93550822046c2ee8783135a12fc11880c50d1e489c3fa44bf842a4d548d2926d02ee48b43478232824f001c1ae85e12752104408284310852046c4d685dd0f06158c58984bf024e533420891210e4a0cd444090791ada3d0c8348e3f12523c4c3a28f108ac7198c2b194cd0d12) (ReplayFast.packedGroup 6 0x1e84af4889b12d2200c1ee8b790de60a2c24fc49f0d9127f600384c7288a2e0c5b789fd14d24bd489792b093fb2e1460a84c7000e07445b78c0113fa54845a292ef261a395c5998363243e1b447df4c15800e07ec60e8a68898f2e1c2638a69182a307463289bf171130769ac8c1c898f2e1c60a89bf098e2e2260ec00716de07fc9588b82982b2e1c5b78b850d9a175c60a81a9171130564c88006981f030c6a04c0183f61664a9e92332a5a484c30a9733117a4bea5f1c22720a6503c16b4a23831e06f24afd15f256124360b89352898f001c0fd8c64838b4cec95d8a22833b101c9b14007838a001c9e4840703f253547364007961230040ce800714d22dbc0e2922916c613d41a3895e833b2e14600890d1612071c5f18a69038a30042ed8ab1030a27144e387c508064b8c42b8859098e226c8bf8b792bde2d8c2c2806f033a505c5a24be3838a2f8c600495f94d22ac45b1806f0b22257c5bc850d259659ec6574c01970e30041a28c0e98032e1c6008c0f94d22dbc58481c70f82175c558855316f25a9c4fe4c01838a263c0e2820127862e145b181c5040230045bc850f24ed30062178b6f07e210249728b888c13141c3044bf183f2101c08093ae97c7176c82b4ad383f23332563c7a5143b51dca81430f81ee41b41874957aae214824a9c23f0dc107165c18ab10b062dbc2e78953170e07145688b890f8a535456387a1168a222c9228be2838b254c5c38b831562160c5b785cf1612071434f890317124194569495397062ac42c18b6f12a6255c5c29415143a240c90c8b8892a72e0c4a98ab097c713e45344baf880e10a25d6c4d9175716cc2e187f2975348545c44ad395a22b4a5ccd5eb2a192bc620393ae92bf06142c285e708aa385c070895f0cf61ee43ce9405255a23b20c9c58508aa1be43d0819295d7560c8654ae58b2254043d290cf002e189410b800f042a1ee4354809905012b7e1dd8dce95a74bd45844acf87fe5622498c55d12612b1e8488ab095373f1c6e8830707060db47fa4a31a6b22f0250ecad1170e174420589c5138e1e949ab93c717762d8c27e9407120a4414b348b331456408c58f4a07a35a240c5e085510a9e472a4fecb09267e2e224dfc1c722f526464e289c715ad255e4e289c712ae102c92b935692af160c5c494d527c5254e6dd8b08921b54e45c448f18856477a45ec091271522de1a9952a90df29a4400c3292abe4dfa3f2c21d085d1f56215930a8f93158c57147858c9e3cca378c2091cc91b5626c83128d33334c3d9468b87925752344c3df2afd19d614882da8b8b1e94545880b0e3e1c643e685c48bf30efc1fd8583083217e4b9b465d8806071c85f45f98b3a58f22e2d13f24fd170635192848b471a9c11380950511165e35080910b2d16861fc93a089ab44741df922e88bf255c2e0444585be0b54b1595a48787080488a43338bae06de36681a98f7e276488c4193a5ba168445e41798df21efc2eb86cd09361564465894f0fa9049e2018800816f16140398a1c8113164c0f9818d036d01a69a48444808b1444022835b0d4647b2022c1a90112483c05b81270e2a144407a8349008a07d428880f5066624bc03380690ae615943da836d08be37141e18192808b05e464c80450291117e58a83bd1ec23b041228efe80d30854ad3941b008201a2093c08903520d240fa80f50a22049c5958715125e1d7c230845f048203d458b830d0572158a093c0b7241e02240d482990e2a506c1a481f501ea0ccc28884d5125e1d7c24f85650ae6192437787b50f121a2c0be8b3d0436049c6e241a9869206a219ac0472dc906a638a81a8852b3e8c5544251994a3b641318fee849b43643f8414b829a00f40a541c5adea17da0c9c3b707762b1a068cd591b3d01a607a814901a2033c0c980688363010416c40b7816e0f9c1f487150dc60d540d4c5110eb9049e50383bb132102de0fa80898e2a03d428884d5125e17142d14075980a506201dc00718ce02dc1f1803b06ba001c0fd91a10fa6049c044807519e2345c645414f829e17841548eca829f0dcc1bb8cf281130d7400381fb085e049c05b83e323423c5c6ae875b06064c5a03ac35d03f610bc0cb84110e4a04140448243011e4c5c144869921e2053c76f8ee71d6a321431f8335005e2214441882711e201d481b80511d460bec6b2414f829e0cd44428865044232b44939004829f3e7464e8641124e1b544358f9f103e0be481b8f2481130d740fd842f07e22c4c2d5808900fe06a40d896e1029e0714ba28c1d0d1219d412041c5829e16ac12c824504ba3c14a668fdc829f16ac7668eb504ce09342fc8ee2827307140a741278db20f8c85b800706ba07ec8d080b72b8207a485880c584a23eac75f83811f8102de09c86d907c642dc00387e50fda049c032835d03f64684a0d865d217a02dc0628975052903161f1806503f64684a0d81e915360194a0d81fb018a1bc414d8dab070a3d72378d41b1bd5197609c86d907c642dc003806506ba07ec8d0941b03d225d432e813907c6001c032835d03f64684a0d86270c6d197609c87ed0fca049c1f1800700ca0d740fd91a128361b6485b84b9052b0f8c4fe8cc88273001c03283e306ba07ec8d081390eb60a54a1e8ca705f245b22f0cce91d4a0aac75d429586ba04e43ad85e1000e0f8c0fd91a100ca)) (q (ReplayFast.packedGroup 6 0x13bc7f64f7d8dda3dcc7f84c479cca311c7a982071d832c345828ffd161d311e7328faf1f0e3d4c1038c371fa63b0455b8ab5038e54342eb89c3129e2abc62393389d833b045c8915710ae3df4a9d4ec187ea28747f48ec11fe13ff63668a1d1fe13f96a86936f22ad3f4e8a88aac9f5f2c047c38b57186e2d445ad8b590bae071ca8689c3129e2d4c99c850f0932412c8f28fae9f9f2a2428f8fec943b1e942c88a1c9f834f0c88a8faf96a22d6c5ac8711169e1b3421f8ff12bf63faa760c6cb1ee60cec7bc87370e563fb47f9813b1d813eae5808b5116b62d641998b5c9f0f080c7324f818bae59fa7bed1050ede57d27a9cf811efa2dcc5868b911ea62e4a7becf871efa175c7d18b9916213e8e9c1967e9f3f35b48b58d3c9f033e047cdcb0d1f2f4cfc5c94f819f023e1e5ca8f85a67e2c3a7c0c6cd1efb2ddc7bad33f16093dce7b88b3716e61b4c5c84f719ec2213c3688b749ec31b3c9a74f5d86662e3a7a9c5d703513d2e17697669e832e34b008b709c5b0e5c1ca96509bdf07f404885152c3d1566270855899ab38b466a82a71bdd36e666382ab1b712f661538bd89e7f0a640f483ec95d3407c117804b03692b9e5748af70da62b9a574c6cf0da22ba279ec3731a213a7e2cc87891d3e4bbc0624f3b8da6354279cc21d21c90ece1be838307653cce20295a09e631bb48024f29880e4f42792c3bb1f8d35661dd8e5a8327139c0c9417989c205e22a7c54f1ab2253a502c43b0626314c5024f2386820822790c219274539d6181828281134a742258088810f021cbd242858b0e17648b0927920f619341424c6d98da39d26bcc5870bb24fe406a88051af133461fa8cd08ff7137c3fd474987fe1d22332c6650df93c7e3c794649e3b18d491e410f805e043a672c2ab19c932d68f48cb490ab04c442a4f178e5a531278ac2572da9345e17d93b68e3b10e438e42bb8576345a72ec38f26e9331601691f0997312bc91b411f823e331215ec2bd197139260178e5c96ab18ec7244711800e2d52385c04924d51c1638587050e220c4c3184d3ba61a1c1438596c70626436207dcd3b01f53c4e3c497688ab717942ad4f0fade65a1a383c7a70e0d1d263e0874894ef1e9453b454d89c6153277fd3bd0fe1385e1fa976489d313a470b4efb8bb2161c16f82d7015e4532779c4bb1ded316e0848c5a9ddf3de47f887351fdd3bb620680f0988b0fcc62241bf87160e3485640e981e6358c0744127837e049a0d8d41103611c7630d862d0e393bae206871301e62032774d16f10213b7e194973c977f10e421d86d492930fec4a440f181e246ca4a4c7c512911ec63d287b10f221dfc5df4ed5abba5562769c3fb19d13b461fc91c68e1f4c643518df90f1a1dfc825850d062617648d58de9222a16441a1948f1c2a1c3c2274bbf8f4a10ac89b470f8e1e06b43ad82890dc22efa622c32918893b3e7c096f91ff93b2e95d931a9d830bf416d4c69a59a10dc6344ebd86ea393275dc4f713d53a962ce8da29b8b16643c88175258206d49888dc48f63162c3c686970f6134de04886a1260a34da6f4c7911bd13a8e48788ad2e2908b670a8d91060608b274ac7130fa93a3620791029cdb09c41844de9a1aa37a2717d13f25a9388e390831289ab0fec26a4e098bb24a443c890ad1c1254ca70cc50d02023f4c945416f8b161e440b74e1380da0f240d14de98f2205d496092ff28c21eca3b6c76d18a537962c5879102ea518c9604dc5a8c21eda6d7c3fb25c936ae3538e0a9b47444c20c855d0a9e478a301c1ef0c05367e295962b210935a627890229acf162c3c491f69acb134c1894d63842e08641844d5da1061ba2261c57d09ba130a6acd1232501353e3df92da829b4c3c0b58349011e5854b79954f029a350618980ea9a77023c97b45e38bc64c9269cd707008934de04885172ee934be8be94a28dc31e9c3d186e09a3f1a8c66d4d1b887e34ba38ecd9108761c741894d1987f644aa68ac2f505b134363c591909a171a8492385172c0a1d7c3d186df0e1d3426350859520d501fe0c7807f037912861f284a0982b0fec60a4d07a6be079267ed0472bdd33ee19b95ae99f30fec4624cf786525ac2679c2e51e8533a6b9a91fc9997486c8134cc98f6a41543dc453ba71a14ea64cc76f2211104e7f484131f8d325e0b8978499271a1c9c74c91881a32449ef83131d4d32462068c77020215dc0f5480f881a2042406c80f101a15dcb8b4c8f807a5c9c06a4c8384a22c4a19ac2d7066a0b6a00ac01503164d12640c2d72ba20b6a63ec209266131e61fc83bd2255008610d800f004208540bd83a298cb4baca9d4c538e420c4c8a049398f4a16643dc90cf2a7607f4b8793c30b6a438445e86a9036a06f41cd948506820a02444d1410aa345bc985438786c624e41c388890aa231362a78cca83ab06241fc81d4989708fc8b74c4999f6215a623c4990e42461260ec78b2a7530561df97a6946b1c848c285c3261527f630285b7212d271e0c383bf07f647824c8c7a12865075619481d48103089c0fe8a35011e0204b0a816b1043033cb0d44c7914e157491840b7816e01cc1eec8211191001e00389c7138a0f7476d8b0887bb2dbc00384c7288a2e0c4fe803b14d213e42e789c5138e071c7a887cb0db254f45a2899129aa062497a8363171251bc42b885f0f8a) (q (ReplayFast.packedGroup 6 0x3bbe32992e09dd711bc2358fef1d8f009c7f54e8d9ada0484732413f827e399272ec4ad09563fc48318fea9c831d4c7f7413382663992683c4ad0e6e2dca679c6eb0d7a10d2641c13b1cc92ebe0a28e64973b030c5b94a73901a12ac7f88f191fd5294e05f8ff105be12bc0ea4a1d99e635b243cced9055a320a406c4ad095e3fb42418fea8ccf35b42ffc2eb1e0d177e1758ff31d523c1a2afca5b154601bc58c423b895a08ea252c2ff1ad909fe7f88f430d5e090c14c827f04f209cc7f782dd1e0e504433089411ad9115e5368b6700de2ad21d8c0a5020e031a11dc11514c907860558d6c83ab41ec7f541199ada24a478340f99fe63c1c3568ef680b7199c02d823a81cf15f42af404385ca35b2015c119005603e40738e6503f207cc0218f7903c207540f18fe912ba20e20eacd6d03aa298452583b122f229c21d8c40d0e2620320f0c0431ef239940f981f92356144c2da8fed2412044453881dd14c1075608681091a0d010e73281f303f20c5419e834301b234f40ea8d6d03c60bcc17282eb1c823fcc7a18f070086027c6528ea91db241cc1c88e5d1fd6177c7fa8dd10a6a294a021c1e31fd2036469e81f303f246ac28985b51fda48240218ca5022a29841fb8a7080873d9402080431db23fac15084ab165d07560f0809f194a041c0ea41e1a356144c82485b51fda48240858a611496296c5388a6707920fdc3e284bb1d8d07565258a6300e6296a07cc0f90056046473281f503de2d5c5598eeb173903e608c80f903aa39940f18fe908520fcc5ab41d581f23de45398a6b023235b408681091cca329469e803d01aa006c5d78b57041a0c8c0d68b211f8e0edcaa18b4681f329cc19e802b8232075401580e783ee3992015c0e71ef239940f981f901f220e47f481df03c2078c1d8802b065229c40eed179149500ae6b68c39187a2d445308b5d09f6043408492151fda329469e89610bfe17f4bcc803d220a33f423e80d52a1a20ec2bc80b116b63fcc338802a81f339940fc840d1fd203e41f98b5881f310347f483f3081a039c7bc8e6503f230e461e8b51136626d453084fb01e20c9c7f686170c322c5c2fe887903ba03e408084a51f9e172422b87c7143a3bba43ccfed081a3de46b69033101a0434084836f0e42329469e8e411f9e122c85c8eee81cf39940f981f901ce0ec65ac8ab507e63fa420691791725039e73281f901ce078c17983b0907759645ae43b19fd22a2c41c40e79cca07cc0fc8d6d03a20ec40738fe910730fcc74640e785e20b8c1748ff31e863c1c05480551072039c37c8b5d15720efc7e348398d6220ec41c881710f2529c1468243188f0a641af43b1881a3fa4819880d05da1c847838313188e18641b783b09d1b10045ae46098b1e1822683cca52f3234f25e5c18d1a0d075608c81d51cca07d40f78b571566445c5ced179171d07565c5811914d629cc0ea8e65173a2d5c10683291ef2317419b8b8f1da62c825ceca73080e55ba37fd47f179613cc5e8454d89e62a4a0eac5211fda2a647c3411983aa046437f854c9273561407b8715125e16cc2b2920292575cf45c046ff8dfe417c189859124423a542da92032d56253410b82152ece269a2a6c92b03aa04644e489cb16ae153474a894d22a22aca495c1d502322c2c4d189a50dfe16449108e950b6a2534901454d9d1a3d045ce41b1929e55f208cc1d5125639942a6898f03fe06c41a38f79267e29c40888fed0a26143408c41b183fe263c5888b05154229647fe8347161e3de42eb81111fda144c581806f194a5e6469e810901863e8c6b68afd0d964b0c8d481b08a9b24ac7ae411995722ddc5c08b6b08aa1532088c117022204647cf492baaf207560ea8939125643bc8108f251d19408e5828b03087e2c22792c5db0f8e5aec3fa865121ca4a54866930d0efa080c09d8f25243d40865808f412d7630743c48b3d02fa0a546e84fab8afe4e7a792cc5305e256ca495c93903aa24ac7d58ffd1f5e4cfc4eb89d5282e3c945a64ffd9542268c4d28b11282e3f4e8488afe9f832ddc21f8b6a9f5f4cfc55c4fab92563d765c78f53a67e2c2a567c2ed1e0d24e649c8acf0dff1bfc7a0cf531d830fd42018b5c959f075461e87c7159e5aec2ed88972a1231943c496db135e08546089700988f03c410d82191c812e6653080e116a52b3e49c81d5219a54241f88b0b16ae2d1c4c5c1c70312262a539cb3516e229ac06c80c31a7924e649c892b03aa51144e1d33f171d24e60ea9445161524aea9c81d59d8207545678b9903fe39920eac1d5188e075437fcb0116220fdc7a941d5959e075437f8f411fe2166456346ff959e07545c68b711eba2e2a0eac5931f560754b8781fd2786176437f8b73170a2d9c21f87a508923faa37fc1d52e1e17640fe93c31f561bfc7d78b748dff0754b8785d90b9607f49e18fc11f563ebc37f48ef838e270a37fcb6f038e0fd449c8a73168107567d587f91efa0a6461b8c3b03aa2d645368b731722071c1fa87c10aaa175c5be87211fe61bfc97a8f551256215c358887911de127414641d59fa629bc0ea8b5a9fa73f4c7fe8faa9fa72d4453281d5838e07527d5cfab07ea3d4e2078fe8959f2b3c760cf53188f3b045854acf988e2b3c7a94faf8f4a164450e84491fe23fac366961697332e345b88b9917153e1e549852117a2) (ReplayFast.packedGroup 6 0x3d0c139834f1e0e035c4a081e08ccb1d5c245887882cf090c01e81372bfa3d0c0b38fef0427099c7e341678d5e04dc2458bc90a4a1474aa5805f0e4a1d2c25b8d6d1e0e3fcc71f91ef0cc903e67f88f790be203e47f68737007a57f47a1863d0d5e059c23282131fde1d8431a8a8f14f209bc78342139fda3fc4a30827d1fd629e4254875d14ea13b438a8bb082cf17c407c8fed152a1d84763827d174e13fc53a40f99ef200f47f88137291a3fac31f95fd1e8618f407c84650916084c7f78d6d0e6a38fc0b3887b20f23c1c48c8881295e0cb47f98303082503e609b8ff10a4a147425b8ffd1ada581c392827d17921d2c02f80f8979300f409b94d2952b3b5c52ac4f9179100be83d8eeb1fd600bca448e48856f295454a42139fe23fbc31a8f790e6a011c055812501ae0adc7a186af151e3c1c1828ff30eb652bc32f8521122a12dc1094a8f8cc21a0c47d971e950f58c4b1f8664924b58c440fc2f71e0d0486b188f071e82043419740279ef23fc47f68eeb1c923be47f58d6d004e39947f7876102422a3a2efced90bbe329236bc7272959199ea598d6c84933b6465282491fd6177c0248641194a00b4493886910d620a440f88fb0dae199c3268fef08de1ccc78a86831e0e197c5434667994a4b84232807700a2014c33346d7820a13e428184851f461b5a124ced90c82329423584a91c92328445c8249124a3c1cb918a8785da3fca307c32f110a220448c9079051a183430786828197031c27c80ca91bb00a4419882911ba031a450c0290762578477c48179db234f465280290ca611943198817022a3fb423384810c763fba319ced9194a0a6415080311e863fcc35e82e5292e18cc6b687251fde094431d865f2dae4f6434148179a7a287476c8029018e20c44168865104e41e46628fef102e35b417591dd1e0d205e3a994971e863b6469e96d720d209245678ff2894f329401484651db20ab42538f790226096c493886910661ace41480c7000a01da253ced9055a32940148465005617c42538fed09023fbc1288cc510d220cc1d88d6d10aa3fcc39393ee894f3b641568641194a00a408a84ad150e03347f9883110ca3d2c80d43d39e86029c1e98d6d025641247f9872f0cbe52c443d89190cfd0f4e31c80a70882129c2e78035186e30ec84f8831105a205c45a90791f66110c14694b11e0e2ee43598ff312060c0c45083d31fd1415e7bc8d3d1fda045c82b82990cc6537c73f8fef0ebe1de417f80a51ad9415e2558117006a411c066860d0c7220b47f790792e4a521c7a149ff88ca203431f8cb9055622ec45c9047088204244928fed014e35b44ff8f42a0ab195416292689e3b32e445c89250c7e00ac2f884411e3a02947f988551ad912962528299054a537c7a18fef05ca35b40529038894b32e445c89250c7e1104b9180a7014a3fcc2528f42a0a72d5412e886910d620cc47d909f295e35b47f9812b20931d1c9eb5047806a045c255934d019940e60858778a05b40b412585fea05b1ac48538220925321541768d6d1e0e092c49488610441110601a93ad088127fe24582ff1fde3c747f9479584d2246441394af00ee3be47f980530d1b40b46b6464388ca329408988bb1fe2195410a8035087a3fb424884ab019a20c441688b520f2110430686431fea521c7a186bd1cfe0ae4377868d0d4a27fc3ca945c917700d415584af197241d406648739a7a3de408980351db2515c12d822129ba21a400294ba906b0b1450e8ca5087a11947f6849101921d4cbaf86431fbe1e2c7fa4467943a00ac2f884671fde3314430886920f220cc1d88d6d10aa0b947f994b11e85119e3aa8a1d005617c432494971e86119c063883110ca52542efc25f1f8d119e08281070a4235b426685de8193045425580c884233b646528035095e32e41568ca11176092441a8f07076205961758d6c80ab02947d9805510e5054610884330b02119c21f88eb00b205440b2502f806a39748178831105a22d483c90391fde18e42348440a0731d14b928ff31e86029ca584f259db208845aa8f24a06f3f3c2924c63814e00d408b902f0ef220b47f7907918c640cea588ff2a04334f401a8f79005617c476c9457204221a4419909f1ada40bca3d8feca05f045c72e80cca04308845aa8243048a3fbc783864923313f367f8863f1ef20aac01a802b0be214747fe8d6d213e20d440f8fcd0e2a3fca7fec04100ba503413e809a9f9f05047324c638cd209f491d48379fda00a4089802b0be20aac31f84af019a20c44168835116a20dc40f8c631f9a3fbc7f9874b0a3612dc2668d6d00a2029407248dd800a23727d1c6af1e853e7e134811329263d0c014846d0c7252bc282891d1e0e20a4b6b8f4185ee35b276bcf4109ee55aa3bcc4690ef12a1e06690772e4521e60a185248ef312ac31c80c882631c94652802b0be21d347f687570e9e3fbc7f98779096e1474082835506b604c46b680a5150e3fac83d8878950f18d42578ed68ef31ab47f7865f194a1de47f5907b1db209441568927042621823bcc65f0c6a11b43bc96b68e9b0454256874d06922a1a3a6c4ad022a1c94014846f08d63fbc7f5874d20f63fcc76c86ad055a19048174a1d814e029450e4f878be214947f68115095a3d0654a84fd150d3c961228fef1e3353347834ec79fda3fc43b084a91d8d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24749348f430cb20b843f88f0716ea19847b0867e80bf026c02f8f0704aa3f1a029c02b0be200bc02786651fde000c69e8ff1055a014c232880d09063c747f540538be219947f788790e4a1d3c7f984850cbe18d49f69194809f00bc5d7810f000634f4652802f1fe204c4232804f1ada041c53284af1fd612047f7805304d63f1a029c635020e00a4b6b8a5b104a09b44178f0707621b44282404f994a00bc0908fef009e095c2ff404f805e00ac2f888551fe604847f78ff10c6a04c4232810f194a000c69e86d7122e2474459882919723fac32d804f026a0a6411b823304da3c1c7e3805300f20ea46e8838f1f5904d609884651fe204847f78635005e00ac2f888551fe61b5c48a88f90cbe1c9c35681350a4212dc37e4135805e04d41a18b12826b0cf40174131805e000c69e8ff1005617c409885248243043c652802f000634f47f8802b04f61d5c1758f871e0e12047f584af1636094c7e3410f800634f4652802f1fe200ac07c8131175e3e1a07cc02f000634f47f88465094e08447f5402f800634f47f8802b1ef20aac07c8fed095a341c3ae8761005e51847f5863f208e139438a8b6c805f000c69e8ff11ef20aac07c8fed095a2cbc16f8d070ec2193c3ae802f020a32940a48029060a03347838831049e22d458d8e4904521a942268fea81f300bc07c8fcf194903e626d802f020a000c69e8ff11ef20aac07c810f08ca22ec7f584811fde09a4071c0e3114235b2087c0031a7a3fc441b81d481f334f40148ff11ef20aac76c825b232a03964348833076235b4071c12f1cc900be7bc80031a7a3fc40178fed022212b4532402f805e32947bc80031a7a3fc401585f101c60b7ca468feb13fe3f3429240e3805e32940018d3d1fe23de4155802b0be229745978109095e20346b68feb0a4a1474a30940c805f000c69e8ff11ef20aac01481130476299452e8fed095e294c16d8feb08ca12047f787350c6a09a42828a6d1e0e0be43ad40039fe200ac001802f027a048c09a8fed1ada3294071945f058638047a18fef0c6a1ccc23786131e0e09b48398feb092212a45af40e3994a3b64124829905463d0c05782e701b63fcc024810f1fd500be0018ff1005617c406c82b105863d0c76c802f282200f413f80d5191e02c40718fed01ca03e47f7824b159e09ca07ccfed0056518423f8feb09a612a45b684ed14c9039652d84f91635038e32081e0805f03641618ed905623d0c14c85f1194a09247f685df124e218483c866701b20a641618ed9124e218483c908705623d0c42a8ff32e3a17fa001c003026600ba055c4f116cd00be0019411007a3de47f8802b0be2036406a80af01620b5c07c81671fda044439b8a6514da137c9458a6680073de46528003004f09947e340039fe23de4652802728be3d0c31e80470156320c7f68737020a46dc6b680e3060a3c1c029802f065e11944428881104e41e403b80032991038e7f88f791fda1cdc015875d16e6137c07b8b7c815700ac2f880d5014602ac6b6810d00a238fc532887d20f220f444080e501c612dc26f81d11fda1484392833108221bc2013cca51ef23fc476c802d04b60aa44938869117220a40908c831ef2009c232828d9df23a32090cca51fe23de476c82a904b6249c43588fb10d220a445c802d005617c406c82d7015e03540248feb1c923fb40908ff3051a3fbc39a96ff1e163be4346428d8e963c242928d6d08ca3be2090cca50552096c493886311062184843872b024109ce31d8fed1ada3fcc39684bb0d6240d44968919090a197c77b86831e0e11941399726848b0afc7a1829928c23fac1228ff30e8a0a3412c8fc6851b2a5423294611fd6328427b86b4848b1cc414684650d6a091478c46b5a732328443184f929690a3601e828d0486091404d805f1e0d0a369cc8861210e41e4b8e90691e0e35b413b954a81af3b647bc803d0d9602fc2f884db026e2e9c7f7825d0d6a430c06b8f43086a028c5288ff30e8e487c29286ed2846119414646b58be204dc5d38fef04ba136c36580bf05320afc7a18a511fe61d1c9eb85251ada119424180a9051b3fac9cc8e79194221842e68bb920f2241414688cd0d6a12d2528cba71fde18ec12e8a5108ca120ca578feb122e218c9cc4a51974e3fbc397825d0a3a418c25b8feb206a29449cc4ba78ea235fa547c747243d29e612d94dd00a23a3253aced90c7632940288f7904b600b47f596ff1df25374411882b086a421c47d8fb3295e250678382f91fe5249676c8f790c921d4438586eb243e3fac35e8ff30c8e3d0c21a94cf27550016232825b005a1c943a286a51fe62c4c15f8f4329160cbc00294a0903f18ec12d802d10d221ac41488fb1df252bc6b690491fe51abe76c863b194a3de412d802d0a4a1d1c7f98eef1fd65bfca578915122e247484388631052088477c8435124a35b224eced91ef219243a8849d053233ca24ec70b1fd6191c2f887510a4a119426d825b005a1b2c05f94951cf2328443088690b9a2ee484390791052241477c88cd1ada12d4824849d1fe652c4b18881f1e8519063328fef090b09847e341e1807a04d42428f430546190435786651fde078423284831fd624a41108ff310d623ec36b41e18cca3fbc01e8135090a3d0c43c874f1fe6197c0f0954b013635b402f89411e0d078601e8135090a) (ReplayFast.packedGroup 6 0x3b640148fed005a34f450e80271fde012423288171fd6191c0644027994a00a47f6802d1a7a04540028003143a3b642378779004e3fac329863280931d4c3248275292e2a547838f431d523fcc8ae834d112900b60148fed194a3b64016800500060b2c06c8105024635b4028805f08ca01e47f78251092201dc02486531046036c01888f9015e3fcc78b8f4280f335b47f6800300561d4c8ae8ff320b612ec5b684f716f9017e0018005059603640148fed194a00ac7758b5f09ee2d9c3a9835b04a22c62014cca51db200b400280030eaa004c69e802908ca205c7f5864708ce0a641508633277a3d0c328864905ca3fd47f782511ada5b5c41288632e42088c1b89397203a3742014c00500061d5401585f1175e1492013c02d276a3312009c13d05960362002cca5000600ac7bc8005002634f40528fed018e009c7f7849104d21ce421b95cb0b12441c24a845b005201e402986bd097d00a6063846502260a6446e805e804f329400280131a7a02940018f79004e052401480e3097e02d4ada40e3814a3fb47bc8003005245747f98731194a00140098d3d018e190c59b96611fd500a66528005002634f40528fed018e3de408980290006195410a82990572013c3218f43105a3fac0539079086e572ca588ff30e8a19a4a3e87832061009e7f680c71ef2044c0158a6509ee29b4352802714b5031e83d8feb095611ac5af40a5994a3de40098d3d022600a4002800301f211940638fef04d2029428b8e7f0cc6038a052cca51ef200140098d3d0052044c07c80c71fde09a423280030caa25bc52d810f14ba2a3c25f8ff30d7a02947f595cb2d0601e2087c1130052000c01585f105320ae402788a11e8620b46b680a720f2412481940c788ca136c69e80030caa08547bc86cb005619ec3a884811cfe3fac7a18663014e031c418882d106622d483c8887290e52c4355860d1fe6110c3348bb9121224dc39d8a6d139e142c3918eed0662280458640f9994a3de40098d3d022600a400180050caa41ec7f5802f1fde5bfc31c87951062013c5478ff3014b1cbc7cf404f85320ae406380a71e8500be69e8003005617c43a88e7f0a363d0c33180a7018e20b483c94b11fe62254266824304e20462009c0051ef23294001945f05a2011c9c98a3b1e86290494b8d6d002600bc7f6804f0922326cae5845b00f21adc35c875f234a567203cc655042a49043774053965e137c598404fa2ba09c47f98f070e621ac425d8a86805f001400182d119060362009c00500060b4402380db01620364652802b19063fb47758b5f09ee3624ac28b66800b3de46528ed904b60014082802f08ca013c7f680131a7a515c43988dd1fd621a4a4880a52935004e6528005005e013c2328ed91ef2004c7f784910092014c14c92650869014e12d802d00f23312009c04f1fda3de476c825b000600ac3248053053210d4a2d8c050026290405786bd004a1bac02493b12cbe039658d84df1639014e2328ed904b600b40298feb00f2525410f80a58c8a3fd43dd8dd106fe3f1a03cc86910520a32029c10514f1013e23281051ef23b6412d802d0006013c69e945710e63fac2408fef0c762d543ca886910621aca027cf791db2096c01681251ada3be441188251056421c43188fb009e3fbc31d8cc51f6652bc4a08434809f3de476c825b0e1624947f58299044100be0028105194a3de476c825b005e3fb40278d3d28ae014c7f7846f16aa23744344053a8ae34f40828f791db2096c015805316be237427b805f910e0cba029c25b005613c427e8b1b0d462dca027c02f1fda32940158eeb16be13dc6c48b6723da00bc7f68ca51dd600ac5af84f716ce3de476c825b00871a8c58c402f800a32947bc8ed9005a000c01585f1005e34f4a2b80431fde03945aa4043805617c40018005005e515c69e8ca51ef23b6412d802d0c920394a488221043e19147f583711fea57ec83090f10efe0034523402f820a329477781251ada00bc53a8fee805f01447778feb1ef23b6412d8751124a146c14c82bf096e08847a1886101525362002cca51ef23b6412d8003005617c40028d3d28ae044c52e8a6514b600bc23288731fd6010c7f688dd09ee21a45368b550d4a3fba021c4650902010a017c02b14ca173c00186cb0be2298c27885811fda17d429289050ea21b8c46691051fde29bc23690f6800b3b647bc8ca5000600ac06c8299005e11940278fed0222299426f84f714ce29b422c80050e19013e76c8f790be21274021cfef103e3312017cf79194a000c015802f1fda04447758a62805f32942f8849d0d5e3fba001c02f00a604fc7f880031a7a013c7f684ad005e014c0218279008200ac53284ff021612946b68e651fd63d94ae58de910e1010e029802f027e000c7f88d3d009e3fb42568ed9055a2cbc16e802f14ca042c02140539fe2000c69e804f1fda12b40178ca50476014c07c805f1fde12443998b7306b60d54839405f994a014c07c8465009e3fb40018d3d1fe208ec256802f005609ec02f8feb2b9641cc438835116a237a4a9b8aad2e722dd202fc63f019202946b6812d1cc9014e7f880031a7a013c7f684ad005e00ac3a68b5f09fa2dca027c02f000634f47f8802b0be2013c0a186651fde18d40298ed904f20104a468feb095e2c6c02f846519723c7445c8299054a)) (q (ReplayFast.packedGroup 6 0x43da09ac6cd1f0104ce22a85270afa4cda079c0f32c4904c62779674825b06146a9410b83e6042a094c5d3159104962be8a168247239c6a5412188aa04662f287a1257e447a08ad1cf2c1904462eb8b6e821f175429d410b8b264bda081c407040903e698c80e58aee4bfa071c56722e9037615b8a9c800b19cc10b87210009036e86c927e81af43643d940518e420c4c10c8050819b056c1b340cb978a1bfa064c1912e0d031e21c843b1ac9030615c86490d4640a2054c7812439029e35186a1013502963be8efe80f3194456e407785320a5a013c72b004d0186020958a80bf1e94470930a80b70bb41748a8a80b3193c84740138c5a10ec629801280ab14045e3405185fa03c2027c9230a120c4c8be4049957201bc5b54047836606ac2bc403d8efe21b201cc6690ce21ee201ac6210f6500ce3b5836e8057040c01590928063260450d402f8aca159c33c935c805b07cc5e5402b80c2040a014c1e30415009e8409630802710e436a400586064712001c003000a004c82a8013000600140138d3d143a3b640148fed005a00cc01a8fef00560a847a182e51ada042c81c8feb0ca600c47f9905b097604fc533402b806600a47f6802d08ca3b640098003000a009c69e8a1d0056014c597802f08b213e453984f71fd629742238b37025200c4497403580523fb401684651db2004c0018005004e34f450e87530c925184a4b8feb1e860a84017403380523fb401684651db2000c0028013004e34f40198a1d00560a6415980cb1e8620c4416886511f200bc7f594611fde18eca48824b1e0e0bb47f98f1702c900be32384ab088100b600180050026009c69e802b20c639747f58b5f09fa11a47208b7280533b6400180050026009c69e8315005617c426d8755028621e4290847d00521bb40168a6d14ca29741508f4305ca525c32891db14d22ee448489372aa21bcc5d6402d8026000c3aa8ed900521bb4002802b0be221e42418feb004e34f401682a101863d0ca4b865123b63fd45b78e650a6a374401f81ad1d3900b60148005005617c400980030eaa21e42418feb08fa19947f781430a42136c0138d3d143a0c543658b37165e00b4379873f12be24ea016c6ed1fe600b426c96fb0b66170c06e86ea805b0b948168f428053001401585f10026000c3aa887909063fac21986651fde18ec0a18521096e119426d80271a7a00cc1078a1d05320acc7a189291fe6197c358902d1ada41a443d887f10ca22d448988fd2c1e110c381877117721f0c3cf893d12060de4294402785961842009c005000600ac7bc80130caa01040138fef005a3fb40888739005e00a4119809314ca29b426f875f0e2a299a014c013005200b4001802f08ca34f47bc80271fde3fb439c811105320ae47a180a70426183a017c0291a7a00b47f680271fde004c002907b1cba3fac2348b5e805300b40138013000a000c1688a3b0052024c06c402d804e3fbc00280130082000c32a8f79005630dc61d84db291a3fac31c802d1a7a00d4017846500722a3c1198ff3048609bc397865f0d063c1c7e38915122e421c45994a700b6110c02c83af0af6594c5dc4039805e11940028013291a3fac001802d1a7a009c7f7863909b63de401585f105320ae41e9402f800a3f3c00180130caa00bc5478ff31ef20014020823304de3c1c0138fef0e5e090c0168d3d005617c428e84b70072524c02a8f431ada46a417d841314c100e601585f10a3a0014009804100061954017823304de3c1c0168d3d291a3fac0138fef1ef230e461b8c3b187a04247328d6d09964b0c0cb81b3035a06ac6e885790f3a00e425f80c3063a46a45a84039806a2cb4597947101820544481402f800a00ac2f8903700060014009802d1a7a0ae47a180a7053252347f58035004e3fbc01585f10e4a1d1c7f994b110fa21fc41988fd009e40d408284b70a3900b616888b0804f004c7bc800500065c94a6f94611e860a641688feb1a7a009c7f6905708ca40bc63140278006004c00294df05a234f4a308feb006a00ac2f88ba70916041401740139ef200140018ed900263fb40138d3d28ae00cc0168feb28c2418c7f784650e722d5412e93ef10d221ac7f9883311f6427c785868c805b3b640198111000a12ac066883110ca3c92013cf7900263fb40888ed9000a000c0159411007a35b40138fef0c761ce412e802908ca00b406c80db012655cc072402d85320afc7a180a9065e2214440891920f23ddc34140299ef23fb47f78739000a000c01590631fd611a45af8b6723da3622013c00500263fb476c8f79000600ac099824501b1004e76c8f79000a000c01585f101ae34f4a2b8033002611942458fef0c76414a009ced90056001400180d71a7a00cca2b8f790be2418c7f58f25204221a443187250ea21d1c41988831fde3fcc84f825d1ada04ac5288f4305f6104c1964005800632940028027058a004c69e80291fda04540638465106a3fac839827b04da3fbc33b8f068053000c00280270caa0b143aa8fdf0dd61ae40168baf005100b6ae591a524c100a600280030eaa009c32a82c5005617c47ef86152dfa1f4c13d91c92ebe08cc839846506e21e2c0258feb1fea00e46e840138caa0b140188ff328be011c51d8e0100263d0c85d824304da3fbc7f686b11ada3c1c3968ef2804f001465280030056) (q (ReplayFast.packedGroup 6 0x29a4293812514c500e609e80fb00722aa45ae80430a1a195c8258b4f0e2213d421f900302174cd484587b280872d6c5a980430a262d3c23f8b01267623644b2919280872d6c3df9277044222ba01cc0fb0072143482580431712195c5b58fc109ea400c99a95cb21164a7496a8ee1201632bc1318b26808700e493780fb0902042c101850d2096195c24283fd022a29f402184f50905010e19e973d25960c8c02141158da60454134410b8b22386201cc0fb0902175c09e803915722e04271849b0216155458843d396d64cec46d885f2c71042ebac802d0c0a144c06f85d916d6042c94f8b89169a23547e0857d0ee64aaa01cc0fb0902175c09e80390cae12442338495092e0f4c64c8df887a70ff422f83d316f2048c5a14497ad1e2bfa091c5d7024512563df8e09267e408c19e83f7081e44441de8ff71b262bea233c0d908ce29f45524491890200e407d904b0cae12142aa8b7916c224ac21f84f5062a0c8c80195c91639121658184f507ee120e2078ffa88bf2cfc4f68b62807303ec09e84810072144c2eb83e90f7e042c8849111077a1dbc96a8aa280731efc18985912eb2261c55784e308be2a9419e8f9106462a8c351875f2d1e00e43848e2f154d120609e80fb0b222e5455b84810a1a412c30085b32a8e1c545b4961709a213d42b98449200512065bf84e309022c3c1fe80e124ea59d434388a308360c8c59286570e1e4b545b48b872c2e1dbc2be95fe89035d64289847f82160fa223ec5d72e9612c21eec58507ba11ca220c585088111be8ab81c7189111b65c4865716d6061c1df82df234e0c8c4258b270d0e4b543b78d4a887b04a487d8711087a4b5a235cc5b18ad119e061831d08661d54690443381863cea09ec43316ba29c45ca80fb08ce04f45c9446788662d745388187077e195c5b59041234d10ce8bc80fb16b610cc9a38b588867175c5308657169e161490a896112c644148bf913b12361dbc96a8b16857f065c036855e827f0fecafb40fb827e03ec5bb8aad240a3dd20b3c7c51b4504fe07d8a6516ee04fc5af806f16ee2d4441c87c5077e0afa09fca6516a24a54914850716e628f45b640fb81f62dbc2ec8b7502ce04fc5a84167a3a62d445bb973b155903ee07d8b750a6610cc5bb415b96ee353c5a040fb96ea119c235859116a229945bb89bb137a2dcc76f8b0502b62ab40b39759005a07cc07d970524b111ae5a88b770f7e5cdc5568f75021700b492c810b00ba0e6496a94c288cf195c2338b5114ca2ddc5b98aad1dbe2c14234d75924b2042c1cc848b0f65119e5ba865716a22ddc0ad8b7288b7422cafd8758889b13742f188cb0965111e368844388aa40aa220c5d302c210fc86d8e3888672dbc5a089ed16a1105e2a98b808827363440d8e8687b72da4b0b806f09ea04a4628850d16fd0f4e22a933b2bd223642ae8965250104c61fc813083af075c58743b19ee60ec2197d533215a10f40af832f08e50ec637695e285673b047cd82b302630ca4098914a83af2dfc0eb8b90805f312c01743af8f4a16443dc4379a28a13a2161c06f0585045e6a18ffb022e3e0a0c9c7bf03250d9e8858b4c86630eec712432fa3ce066a196ca6d16b22d9c5c98457063a0bf62c289c6824315fc2938b5916fa2d9c0908b9285db037c0fc8af085c319f462f42df877e061c1f98bbc85a320ec5ac41118baa0442136c6cd02c209b2165c1c71da10b163e283da85870f1415f41238ee6048c86542bfa4560afa049c5a500d60b0c55c8b8116ee1384a868839129e25644ad83bf11a6231c456841723fa2c9c0498b6b0b0a4c6c39791fe858716943df8151155a2db41fb8ce903262c6c0498b5e857f106426391128567299c194892a85632c145148b06851b1b342eb814884ff17648e942698f7e4ecc1344275a67e2c02139c083092d09b62eb938f1b0e238c2d389550fb509a6b3f85d516dd09760e3855284b71efc37c8efd0269095e3d0855a84ab353c0bc8a6884a30eec59e424b86423812124ca5f14e2197452c42458f0a1a5211dd16525363572111d091167908865cc9292843f1dcc5754213a1222ada108d3df1d4d049e09392e283c304d437c81e0841f2c045a88b5d0b4a1b347c087bf16a620ec0f0c559129d075618f8aa4836754345824165ae6e2a92079d33f154103beb478a5e81db0c7c1948a5c817f0c941948a5a810316f42c88165017e02044ea8b1116ee03cc55c81fd25f6596c6e281bd036a2e242ba818f02be05c41cc8def004a1edc5b5867b09e603bc0768b8081e73f945bb40818fa61efc0a889bb160a0ff4b9d8aad03fa37145b791190baa25844b49105115a59fc8fe8f7101022c6a05fc1650b4a07dc0d98b771702126c27086cd0bae1f4c20883eb2a1a256446884b5017e03ca0d9c10b02ca0544556816502a21f4c2088187077e447c1fd896312d22244456969923fa105c11c8b1b062a555c1f541658b222e4c5b987bf02ca2ad408581fd161a37140da8b8502be05c488c8def12c2324c5b3416782162ae455681519d5a04d20a1cb3b0dda0364bbc413d8d9a13ec1948151220a050c09e9559171214d4521415b99ee29940ad950c82cb5cec5c9415ba20a05464b088a5077e447c8d18a70828744140a1813509f629c20a4c1a914e1050e36691051daa04f209fcb772d1e2d0209ec8cd220a) (ReplayFast.packedGroup 6 0x5e54bcb923f0a0e067406d8a5f14de299c53682551495036e08480da822b2e4455a91bb16910426016840703f21d8a06dc02d03f248fc23280b70b225e5406c83b11cd502de2c8802d2f2a2dd43df8081168207e488a8007033a4b6c5564081805a07e488a80070b225e541ef80d9010202dc08580db01f31bb47b9934116d2298c2198b2c81b72b4c01640b78b2200b4bca87c507be07e482e85cb15a6024e5ba8f7313b24852040c02d07be1644bca81f9247e03ea01cd08b2bf61d82016c591005a00e42ed979117d6439494a97112406136c2878145028202045ae8b7715722c445b58b93170206142c28093169a036c1e28441016e067c5c48b2710921e2493c8285111a0fe432582390f3a0ed2040c02d00724a54287859117d65e442ed92032e2202045a88aa916022d3c1688b532636236c42f92e2810300e401692950a1e16445f597910bb6480cb888093017a0fec040910e817b0efc1db8aa681030fec05e91ad010102f68d68b04812700e4872802d252a051409d8beb07ca103c41c907d0bb617a46208d431f060aac14e8fff19de3d12040cb0d16064b94583403987d200b401c8b9516ee03e45c986cd13aa275c5ae8081012607f4b8788432ee209fc04891bf0b6616dc26d813702562e245b580bd257a0af487e409380722e545bb80f917261b342eb8b5d15720efc0c3809312a22c42049c0f9005a00e45ca8b5d0102024c5c940f9805a00e45bb89d513ae2d745628e470d0a2ae45888b89030a03e459383c90cae2dac7e0807307ba24e45c04039805a00e45a88b5b02122d64199820e821326cc4da8b51158a391c3428aa916021c440c28657169e10fc07c8b17078201cc1ee893916a503e628c86a306b64b546699042807300e407c802d03fa04fa07dc6ed1ee63a0a07cc02d241a5c3a01cc03922f22adc4df8aa081af048c5534039805a5c4c0fb8e47222a00e42d280d716fe2da46d78b9081af169408a815102422e12021cb7f16d22e44b0b86f9088500e601685a51c8e5c4c5ba8aad16da2d7c0c98b72805b00b494a87d301f600e406b8a7116ba2e4c1948043240a5e4c5888b8907f2103c0e392f51da241945a688a307ca484c20a80d9109e41641de80c3164e34fc3538fc08087035c5ae8ab9005a00e45c983bf030e29c41948043083e2d3406d88a3189a476206dc15f229258ba06bc0db005a035c902827481af036c55480d7044503be0af91490529035e07d802d0072036c53090e504062d644d989b5252a136c2ed87d30bd20f9441c80d9109e1e8406183210da24cb45f28d431aa21d0c0ef8615210619ec06b40db805a036c0ee920501dd036e06d8039005a03e411092050f8a5a34084412991be352a084cb491dbe2bfa07cc02d0fa60f9441c884f063a231206dc0f9005a065c01c92950086036c0b18b79168a141c1fb87c505862d8a06dc1090a0e036c5a48c45167d04265a180db87ee1f141e281611b45010e01690e5032e080c01c85db0fa603ec2f483e5008620e406c884f065a030c18e86d117ca34846a18d5106be077c0f182f10c2a4ef43159083177e036a07cc039005a4a5425b851f032e03ec0218163007203e451e8b8481f303ec0168039252a12dc28f804301f20f140b0883902cd03e64fb8b4880871f4c3c583e501b2213c061831d1cf6348201cc02d252a03ec286804314e22d745c080f91572481401c8b1081f300b494a850d00862e049148b6b16ba29c407d80f9169a382423640f980de16141e28e3b17121e241974043805a4a5428683130bb6164402180f914c2292c4b692051a1a29643ba8a5e81f3010c01692950a1a0c4c91490e50bb603ec2c880f9155226cc4578b4f16a65e4c686933b0e222cf446a88d70d0e22446a5938f0f4210140c483b281f300b407d8043027a5e4c9028131252a143418992290bb6164407c89c1160e24ac1918d77163903e6094845501f22c241fe80e1126257a207cc43f021201ac03883fb081e3fdc22593352b9603e46e990011dba0e1458a41098986038457f83f7021104a618992131a1a1d5c3a58e0e821315f421f8129098611cc08488c111921a1c4568d4b271e0e0c20a413d827a088655381d78f8a5a3209ec987252a143418985db26f504c694a850d062648a426d8aab16c2481458183fd2cea228c4db841b064635dc58c4043805a03ec8bc8a610086088a044c8d32c461d6a021c19724521f4c1f2932101b2213c04f82bf0186315a01cc0e10cae0f4a016c0fb007200b45378a6114e20544536402d807204f407d8043005a2d745ca8ab917260ca40448b1116ba3b049df4089972a2e4c36697590c0a141c2ec8b6b1712022421f90051f120b24376402d808600e409e80fb026200b40eb8b5906662c020ebc1511f3500b60168aa902a22ad2098cb5b17222adc194802d2e7a2c3a016c1010059010e01c813d00862d7455c8b931702075c0988b10808700e409e80fb008608841348b5905a22d4c580813525e2253a134c22101f604f401c80431f360acc158422181f604f401c8043022a075ebac851f08d20fa2092c9ed170904565578a291569010e5ad8b91156e2dfc0eb89fd005a0fc406f8990807304f401c8a4b14e2010c533926f03e603be99f8a58808729bc53080430a26298c23f8a59026629a470480ee8087412cbac8a590cae)))) (q (q (ReplayFast.packedGroup 6 0xe488a800721ca2dd407d83df02b504260168039222a001c2bf852724ee136c08280810bca01242c8926f022204240c28117028a2d84037843f231a2d0c1ef810b01b22cc40618cd8822f164401680490bca020401c927709b6445400385270afe49bc088819721ca0482084c591005a01242f28081007249dc26d9115000e149c2bf926f022241742e590e5161e2c0c583902300de11cc87d88c101861a1c57e92cf07be0422088cb5f160a2db40c280e1028500e6024802d03fe00e40888aa1155a04ac016811103fe0204555804915422ab40e28aaf2be200b40ff8111020a108c08b8aa7155a020455580390246001a08bc02d155a0124550808115560f7c70480d9154a001c085840326da380a088c039022e049c2eb86cd0352044408b812700721b3409b813512b221440408049160601bc2c292a115fd04de0168425043a07fc082841107be382406c86ed2b72046a093c039022200b421181ff020a02040248b5f160a01bc093815b000e31b42018ca8824f00b40248b05084608741ef86ed1ee604f208bc111007200b421181ff020a02040248b67161a115c0c28117169246340038c6d0291045e0168b7303fe04141ef8e0901b204da088c039005a108c0ff81050102044408b818502760514093904b18da14345b08b4300de052620194e11d56327c42c837514f5049e0828591000e042c0a4806f09ea10fc8c68b43135e26c428685c1024d05260828591137226dc5b08b3f0a1a46342e082be828b175c3df825c82870de422a879d254504ee08b8111007200b421181ff020a0204208859107be382406c811b000e042c061813b028614340a2806f09ea10fc6284145820a26e44db85c10806027c15f8c4e82872d8421f84031a7d04ee06186d30bae1efc271918b0aa5049e04f8caa822f012404081110072175c581806f0b0a3f4c0168049160613d40ff810508220f7c70480d90236408c061843d18a21434583411180720204024802d16be2c14037818502222d048c68007209614341988b6c822300b40408b5f0b0a01245828423084a04141ef80d9165e100c0e394e110ae216444d917f058a0a2c380839725aa246c58d4039805a109410e8105010201240938b75161e00e45c8811507be250c5a54039805a08745ba8b6909ea01245878127084a07fc0888b4b06622dfc286904b0072001cb0b817d02c23752088c02d16d216145ba810507be382406c884f000e030c1ed40818222020432b802d148a01245328a59149629b4a22954514de172c36681488223179402481170f7e04442eb813b24ee182426d8143026a253c89190a323262c1a0a1c02d222a001c29386090cae01245868b7d0283126c0708e1c827f5e2c1cc87b30f6a122c97d413b8222045c0408657009200b40ff8aa102570ccc55a4111822e020432b8049005a2ab45828b730f5207fc003811124ee182426d8b6d01c21be49768933129e1f7c8658b2f0ee60f7c5a041178102195c2f28049005a045c0939277222a4174872860909b6001c2e58b0f17222dfc293849b01c21be49e988d90f8a071c47b4127805a07fc10e8ab6822f2ab4a228b74822b036437695bb109d02060408657005a291408a927721ca182426d811714ce29bc12d8a6c822f045493b84db0c12439404086570092045c3df8127026a253c83290a325c62c1a093c0490cae020408a90e50c1249dc26d905d0b96045c3df8130822f2c3c5c88b7f030a045a08ac0810cae00b452280490846049c09595ef265e04ec08a8a5914da1b3409ec4031ffd045632b812b2bde4cbc09d8507024e020408a84fb24a104ee03c8eae822b00b409595ef0bb2001c2c88459148a33f42839413043a02040cb8657022a04de0168049161a108c10e841107be1bb47b9811b0806303a095c1270f7e020432b802d148a04ac53381e114d904ae09387bf0102175c024812b026e04d40bc894f235a2c1a09bc657009204c2095c1270f7e02042eb802d043a065c32b8a4500921044003812b07be04c409a8d4f129e46b457f4131961a09745be412b81b21bb4219811a824f00b410e8081032e195c5228049161e2e44537818509f6049c5bf95ef0a0e1764003812b02fa2d2c0b08dc8825700b410e8b9100922c3c21183df0dda3dc42018ff8824f13ec08bc49b0df2071cb1340818cae2dcc08b860901022db208bc02d0cae2dcc0248a4514ca2c142c88425084602045b68cfd08b2141ca098403022d02060248127160901260248081005a07e482e85b710b62ae2024c02d03f241742db93cf0091036e0618d46809300b404080db03f244540038049016f46ec5a64049805a020405b80db0b22065c538804917261b34bca81f907be050a024c1f9222a001c730923f17022dac02482ed0985036e2c89795172902de5bb8081805a07e482e85b7279e0202049c7c50125020601680db2f2e02045f8851e8103036c04085e5005a07e488a80070a4e1644bca8e61033a02dc52f8a6f14ce298c52592cf08aa1e840c3857d24e102de016808103f244542c88e61033a036c05b85e520ba16dc00385272f2a04840958aa7155e2aac3b984550f4215f46a5840711be079c0c188ea825746ec084c57f0bca149c59f8b43087e0422090c5e50a4e2adcb0b8b6916fe15fc084c18700de1e8472540db816e020401681f90b22) (ReplayFast.packedGroup 6 0x4f0c287808116122c3c5868b03207a2c1a044c591005a00e493b83af0f4a41742da88090e962b1c379911520b2172c0218081161e2c3452c86cd0112408c80240898d9a49dc26d867b0c12122c3538b0715f6126c193873d126624d446988cd27a612d40838c74810328fc0164039805a307401c81fd03ee2a844d189a504022c040168b0f0b2248e458686f7036500e601680390bb61f1c1f283af261a1e2c8ae87ee807300b40408039160226944d186be807300b41d787a50b224f244da89b3247200e406d860080731e9401c8c770a3d00e64d989b50071020601683af0cf616440218081161e26944d18a5924722c3427d8092810300b486483af008607cc040808901ae292c7628a6c81af1e9406b80db8b6a455206bc1f30cf6164430084db01ae024c55a40d78b22180426d81f3030e0efc33d80d7170a466c2bf88a722fe246c0d18b230d4e115a06bc3290d9a559c8d1409386521eaa044c95d0059020601690c9075e164453789d113a62e1c55b92390afe2e4419483bf07e60b7c20a8b69114e1a9c8bf891b1649010e021802d20ba0ebc2da90e1261626f44dd8719227e54ea021c02d008630745ba4043808600b48648b6f03fa2ab40fb8b0504022d448ab8857220a4bf4a9d4043805a010c21189bb137a5402021c04303a200b44dd89bd14ca2d4410187a5219230744a6921d16de2dd45b995010ede175419483f10fb101261cb8ce68087010c01689bb137a29945a88b0503e62ab42c89239188a2dca021c02d00860f7c1f08a6516be2cbc0248b730dda3dcc1254049a3be16d48d54043805a0ebc02181d10f4a26ec4de8b5f04065a6c34d921d26161e046294043805a0ebc58289bb137a2d7c01cc69b1dd900b601c8043005a2ddc5ca85d7010249dc88a84db000e02245a6877301262dac7e08d4b11ca233c0248a712d5a143c5c99249170101260168081222a001c01c8043172a02245a6877316ee024c5b58d4b11c6255446f88d30bae0124588859126762e0473091631725024e01c802d00862e540409115000e02245a687730a4e2ddc2eb80491622195c3048b9317021b3424d933c811300b40409115000e149c02480391622010c5ca8b770b220f7c59d87c1038e1b4c0448b6b02163f0404996ad1e61024e5ca8b7716761b4c2eb8a7101b2030c2268d47170239843764089805a012401c8b11038e010c5ca87c1010249dc5bb85d70b22291409f860914e2105c55c40818072010c5ca804916220d9c01c802d040229c40ff8ab916ee010c5ca85d700922c441ef8e091676036400387c1038e030c2a98b810102195c2868b6b02163f046a24081807200b40218b9516ee0f7c59d86d3040229c409b8b9280873ce401640398102012401680390112024c93b911521ca001c06b80f90086036c0168049010200e4044809324ee439406b80f9222a001c21f83df02161bb47b990048087035c82e85cb222a001c93b84db21ca29bc587850f16fe010c7b987a103120d4407340f989b6298c5b48b670a1e1efc09a8f0116c1036e06d850f02462d244c98b4281b7048c52f40d7a22a001c293927721ca2d7c5828b7514ca15f42878a1716d9024e0448039009200b410e820114de299452c828d14d9022601c80810bca0124016898f14c6299452c808914961ea40ff800724ee49bc293857d09b6299c3d0818921fa1154475876f0251022601680390092263c52c8a650112445482e90e524de001c2e58a6f14ce024c8dd8a5e8127126c29383df14ba4ce40d84089805a00e4024898f14b202244a18a5e811300b421184250072012452c8a650102298c1ef8e0901b22974003810b0806071c971843f10ae3dec69f889b053a0b1201cc081009200b401c9277222a417426d80070b960424044809301b61efc07c811101ae43f43b78d4b11be238c44c8955026a2c3409e8b4882232c0c0db8b6681f3024c04480f881b7024c0448109005a00e488a800724ee136c872808100922da455b8b0f2c2e388487e876f1a96237c44c80db07be1f14202813b1695036e08280d90dda213c7b980da812700b401c905d0b96445400390e500922c145ba8093043e2d02049c02d011200e482e85cb21ca0f7c0494089821200b401c9115000e49dc26d8081009249bc08881170f7e0224090812b024e43f43b78d4b11be2264469933b168604f6202813b838e43ca095c02d0092020401c927709b644540038111024210fc82e85cb025643f43b78399036a4c4403594990cf64a92095c02d00724454040804924ee136c00381090222048408b808924de049e0e28aae824300b402480810072042493b84db222a001c088811701121efc937852720ba172c2f2814116c102263df926f222a001c93b84db15422c0c5839023093643f43b78d4b00fa11f446f867b0d960d1c0444117a4de149c87285e516d22c3c5bf857d08aa4cec71888d6822349bc5af8b0516da15f407084550f42062420281db0b3616a494f4109805a00e488a800724ee136c04080490212044408b8121024e0614095806f231a0ccc5a4412b9a9e2cfa093cb0d160609b457f41218222042407cc02d0072445400390e5020a02041ef810b01b203e208bc111021200b401c905d0b96445400390e5010201245b48b0f00de061407d83df16963aac0b0894706ee499a088c109005a)) (q (ReplayFast.packedGroup 6 0x13aca8a408988121e949b380070f4a202c189857b022e0484044899b1776048a044c089155d048e0e38aed15c20ffc0c4963a82432b040448abc822f046c4fa8aba8223024c3d284091016171c42e87190e3e4d9c18990c907be0084002861f0212109408d80e719922934291856903da0c1468b8115072e44fc66e898c81c7024c3d2840910164d9c18990c9000e0f7c010811101c62c9408b89d11775045e2e68b911bae2da2071c0d701c64402088c0930f4a102440585c710ba1c6438f9367062643241ef80210c3e0424212811b01ce3324088856903da0c1468b8115072e44fc3d78ae313f1039e2e385bf0b6a1e942f68595177608ec10a821901cd044642e8109084a43240888006822b109442e83df0f66054c02c80d919cd044642e85cd0af6409cac089050ede44143d9966900b2158c5914109881239bc47f41078ba2437a049c00501262d5a074c5b70ad203a207cc423084233c2073d45919cd036e26d86cb2dd21f72010c02101ce00144e480da81e3001459a40ef800a2d5a073c00516ae008604990c9000e00843b780e701de4d6c58740efa192001c2e690f881cf024c010878f0ede432400387a5278e102c07389d313a203c2073c7bd1295008604990c90042036a071d10508ba36ec58640db8f4a4d9c20483130b89035e6dd8afc81270fac1ef8b5b1552160c6dd8b0112ba2d645078b508113174422e84eb1465020636985d70fb901f672d971b1abe099c73e40718ba24dac22e404983f625aa021c005171a55a45ba40398e26102462c871323be102495c80f10b6a038a01bcd351ede0aac7f1402d85320faa002c037000a49340164037806e0014016842b0086176cb87971126164a54379850f00722d4459e80ef169e2d4cbcd8d670e2100e601b8043252a143c26d8005005a10ac98586f30bb65c44b878d6700922ab45558ab1155e10fc98d857d0ba600e2024c0370086176cb87971117d60014016842b26161bcc94a850f1ace136c024807126ae0fc403e881916f22d8c76594e080fb20645b74071960a2a845818b070c162c22024cb41154e2cfc5a18b450ba6161421f931b007300e446a86cb0d0e4b443f74037805a00dc002924c806f0014016842b0bd2010c2ed927d112e00dc4b68c64806f00b4002842b008600dc3e9884f24fa01242f485db112e01c44d98c6480e317a42ed842b112e31944e689a3135e0ca416540498bb61b8c3f7930b252a34ec3a7801d001e085410c80d505b1010e00283e8806f001414c80371e720fb201bc29907ce001600290e5006d00e621f85d3088500de002802d2c5a10240218005222a00dc9e18049005a0ebc33d92770a1e41742da930b0de6020418984db21c21e942c88449158e00e41f5807100fa48748678cc90f020e5c19d8719117a3c3a03ec07d26861c447f28ab080fb2d3c7f28aaa80e32e145b38b7d16b201f45d9807081032e1c5c88b6916fe15f422a931b240e47d2024c005006e00b428c9602806f00dc02483df000a03ea024c037000a445401c8043005a01245ac871116b6298429385d309f6071c3e0905d0b6a4c2c37987210bce2e645a9849b2ba61312024c037000a00e4021802d0b2241741d79277158e16d49858049027e5822024d05d0b6a4c2c93b91150e42147c353804924960202024cb8714de2adc70b8b24806f0014016905d075e49dc2da874b261500160168c1d0072010c0168049000a08040fe83af21920fac2c88ac70bce0cec01b85d7146a02245a98aa90e22126c3e081c707fe16b4a704089946a175c3d285910112112403886cd200a024c555843f1561024e0c283bf12a1022628a84d70d4e01c4366900f1f3a13841928b1c80e32ad45c28b7d0f8211ba01bcb5b22a22ada002c049005a022400281ff084a108c5728e23151500160448049007207440218371005a080c0cb85930f4a0ebc8648449158e48743b78781071a0e5c1cc83eb0532035c01b930b0e42001201bc7cf00e21b346f08fbf1dce401401b97030c8e0892038c67b139a273c5c28b6714da4c0443a807116450016867851f0c0216d498590e10e32001404940d796d22d6c5c38d4b038e0fd48734089805a02248b3804300920f7c21280d70bae3dcc37680d9084607fc01c81d101b6039c2ec8e2d037e3efc7028fff1caa0f441e78a5d1662154c55240e78bae1044003811b0a4e56ec4778a6681b7175c55a8a6d0f8204c206bca6f022a2e42044c58f009200e40e88043005a080c3d283af2eae2b1c348869b243a1e041c68399010a022434d869129a2459c049c313012626cc444409381021b347df8fe307523c42044c02d0f4a48744e889d3227e1c642a8408196fa1554536404980720744021802d20be0c4c024820103fa146434280810b221e941d7923908921a8c00b800f136e27144e089a7130e027421f84dd00e632aa040d7110b6a48840164049805a417c189803903a21c4c2c883af244243742da8f031c1d00e6021802d0072445404087d30bb60f9454f93850c0e213c37984db00921464287808916122c345819023160e174c2234089805a00e49638080809300e404090d70ac200b43e383e50bd2176c54f942d0ace181c9c280d92c121f4c1f2884f005a1f1c2ed95c70e9e01243f7408180724454021802d0f4a41741d792770b6a2024379874b0112) (q (ReplayFast.packedGroup 6 0x16e2e8805b242a25844b38687220a457cb3f806321c637a40af80070af62ee429c84a916e5018e20091771569016e1ef805b1bd2001c2bd87c10ba21e8490a840111162584281910508ba29744d589ad2f19016e1ef87a1242a10044b0910508ba467c5524049802e012402d8ba3038e36ec1ff8af9226a37a4003405b87be016c6f4800701c62cea02dcb111b762ae2024c01717260f7c00b804903e23714003857b167627544eb80712f1a29c2024c0171572160c5078b768043008430f402b802e2d645ae883926062584882950d16a100861a0840718e1005e00b8021000a2e32010c049002e008400289c913962534559805b161600ac8e88b2080b72574024c05b002e00145858b8b000a4bd4024885680b7016c00b8021000a2acc5c583f301262c841de800513962724bc68a6b0f4a31dc206806316f613bc7e540938f4a166478f8005031a37945c185d513962724bc68a6b06520fcc3ec841b0ede22a485587b7126e2d9433d86930a021d048b786f3101d02363c791c080b7005c010800517160fcc00283bf08322294024d1052a1a2dc2017c3f5062e0f24868402b8f4a4b54351913d0f1e4c542678807005d005e3d280210822001400b802b0b320124b55808d243a37a4893839918fa11d44a689c5134631e44d34049804210441f580210056005c0248b0f172228048b48b8720ca474c4818b750b965d3a024c5d1000a0124668928f062a16848b483bd20ca227c481822729fa2dcc05596a480932c349958b048057008400b802b00922adc58781c7030a0fd44e989d10f4a432489e8b87177606045b484f116e90126864973915422804558402b8042005c0158b0f26fa2ada023d7391569005e010841107d6012401080170f4a06346f292d300b6011c5378b91170e0fcc044c5cd1001005e3d280170732487202dc7772f1a07bc4d38089042e08546ab404787e6278c2e887a5031a379402397410af621bc5c24047881a1e9463b89e3031a37942cc85ed062a016c53689cd16fa2e14191806309da15ec5918c3f1cce021411394fd008d016e18a840d0f4a31dc4f185d1031a379496985990bda200405f896d14d2299c11394fd192e018c2bd84eb042230fc04280479c16011c0d69556809300844ae87a518ee01245c88ab716fe13ac2c18ea30bf501264ae802bae722ad49958aac8043016c0109507071a395c8b895290f4a16642f69367081221741898ad91016014400e85bf009200ac6b184250fed016e010805b2d5600142cc87a5224e48741cc8017011a31f423a894d13e60e5c98a83490ac5023600780111299005e3d291272d5616640c692d3037206ec4a681ef002e003c04d405b800a2d5c4d98b5b0042016c04983eb011a0014104889f1b8a1e942cc80a90f6e1dbc3c0878f07320e341cb8c531aae5afc05182af05920ba41758d811be2386c73483cd1c8502a60028209113e541c1cc8397036a37f472d94cd048e3842049c02101262d6c2cc87a50f6e1e44042857b0e21028e1f888110f7a041c2bd83ff1611024e1f587a50042023402d8005067648741cb8b5b0ac6227a046c08d01dd0056ad68014811b016c3d280210b323c7c12185ed000a0dc41f58227066e53f4046820915065dc4b0a89b30152039c3db83992266024c05140e79506024c07340a98f4a02a462940e78d260cdc2cc8243014640fc0418277004a0a3c18680fd0a46118c5f6857881470a640cb8575031e0094051828f209a148c7398e531c3e52c443b83ca811b02341f58337044e1e9401085991e3e023c54082812de61a4c1818301177e1542046c05b00420fac113808d13661e942cc8f1f066e53f407387b705061e0411f8c5301263ba2073c08d00420fac113833729fa016c4d987a50b323c7c56c8093942a286c4bc89df0b0228c2046c7a50042166478f808f07d6089c1a6828905025bcc349808d1f8631cc8b7839907161db4408408d8aea02343168a04811b063c0c587a522de033c40882f918a6565416c40478d4e1a4c97f9133264e53342318047187e30341d68c2e81135e34506861d0c4a1aa2042c5990f6e1dbcac0405b800a016c5ab406393c6317420692d30f4a16640c680050a46018c3db8399071a4bfc0ae8085011a5e92031c7a50bda122453b869b0a5e314a02dc05b004206343d28de50e222d6c8138909126e15ec4f18c5d081a4b4c3d28599031a17b4ac0876f13662c5c5ac8a610f6e140c193867b0e821bcc4088a770b7e171c91a866d00c607b202dc00516ae0084969818d0f4a3794388857b13c63174206902716b6242449b89071186240c46985990f4a3c7cac0876f21561edc33d869313662d645a98b4f14c245bc22a8d0510221bcc9834021812655e4010405987fe3d52010c0890126008407387a50812202c3e6885d07be03c4002805913322bd45798acd157e314c1ff86cf06365ccc7bf84251cd101663d293670626217438f871907be001402d8b8d000a227c5c586cf0636016202dc0050221016642e91f70f6616540a980590212109402d8e5b1c1a091c6fb410987823da2073c09308162a2c3d293c70f9e171c04490c907be0084002936702124f3c38f8313084a046c0738cc90ad207b468b81150223272489f40e3a1ea1172044c0932192001c3d283df26ce038c088808915de2b0c57b83ff0312) (ReplayFast.packedGroup 6 0x2c84351833d29321b8408f405d868e166448681fb2ee201fc0888109299a1a5c02e405b80860f7c01580f900b20014038805b013a108c59a8401068e0f7c3df800516163d5414580d90e010276015804300b201c402d80e280e30d1c6f4800707be1664002890d03f602acb6c977100fe044408494cd0d2e01c4ac280f70e2a41b41864071862601744f38a27026628e202ec02501d634bc3848d5a80b707c40c6805d2789010e021805900e1010e3df8059005600141ef8b351566010c535840100b61dbc3c0878f0f220e5c00385d5013a2c2c10281c724be3d5442b828b220a00043ee409d800a10044e48b35080e0d1c6668d9101022c84351875b0ebe0af4169870081030f0418c8f6280b700145358ab307be2cd496a87b316421a841e0831900da027c64a8421193d010e02c800507be2cd401587bf00b62c2c0e380430ede1e4400385270baa2dc4040894f2672178c24c958516f5010e00280591566016c585802b06ba0f7c96a87b30d42028c02184230139028e3d08185000a100c3df81c725aa2c841e0888f06c21ecc3508b6500e6161433d83df16f6028c003858b196a0e8c0af8d951e8e2dc2051c4030f7e1754051409d8a224c4c07b954f0296118404e40a383121e8429385e5015249ea042d21d0f661a5c383405981b6029c051802b002e001402c81151622021450082091b8a2e22042cb1114022e240ba8d3716ee45a45b584f11441016605380db01460164015801707d604540428de9171102160c6859913ae27548ea8a7107e61f042e885270af6409c89597411206241448383bd062a44144618b270fb6089c3518c9729fa0a2404182830d9602145b5806b0ae61e7427f812717021c54826810127aa345449f412791a6226422a91ff23620eac1ec83d50b52072437d84c0822b036c08a411f8b3235543d9969d0eb5036e05380db07ee028c2e883eb21424b6418a92c50af616046f48b63077a168c58f40db8146174406d869f1601036e05380a3136a26cc2e8978d14c227ac27c8b50814f005c05380db014e045600b80a316b9036eb9c8ab8814f1f0405380db2e6e174452589eb09f22ab2053c0a700b21f042e8802b06aa036c1fb90a12e6e4f8c1de85811546582c55586a32ce5036e05180e71551029e1f580a380b2005c1ef80a701462cec2e8869f03e20f7c57e40a3814e109402c83df082200ac08d83df0145029e01580a701b6038e1a383df0229036e053805900565b640c683df0222017407c86a303d610842dc40a780b20f7c00b80a701b62b546dd8b9a81b7174434f8afc814f333401540a38f22162c96a87b3196a16e202cc29907d6029c21280a301c60a643e085d10056005c6f4800701f2016496a808d0d461dbc3c08e151b221d6c06d875e80b316646aa81f1084610943e08005113e047c14580591621047e2cc81f103f60a6409381ab162229c418c83ff0e02305c60c94f3023e401c184412785322c44538831907fe1c048eb94f3048104863e494cb0b5503e61cb83950f664354a6f92fe814f038c01580f90532042408886a30d42537cb9391b5068e0a6431b95b51915017661090e3022201740b880a681f3038c14c802b06ba10bc090930f262e023c0a6839505ea0a243a880f882430484015835d000a227c03ec42f07e201f2091c29929be18dc678811f02a60c32090d6d901c5028e071921b0145045ea1b8e551b62381208ac0050212044435194df299a1f2444f4111a9321ecc1cc93108213166497d94e3036903f672a8dc7286d03c668e8d0f19e9038e071801701e203f42c18adb1206241483291052afa4bd45d040fd802e038c55c40f1805a038c00b802b053200843e08ab90b062b6c08389070ede45fc07889211d7103c62c18adb120a4414abe8a9681df253c40e895881c7038c073c58326c1038e90a8961220a55f455640438e2a0c3cac2402b800a00ac5c68043000a005c0158b8e815707ecb6091c307324352054c1890a4e071c2be845511da23d442c84bd03a5010e021802b000a3d4a021c02b000a2e2c0548005008600ac05581ef01de33dc53540ab808602a40028599031a00acbb8913325ee05c405583f71392272c07f8ce903ca09cc59040ab800a4d1c5e140a9808600ac038c00516ae5cec5594043800a00ac5c583df0056001459a802b000a016c5358321080e010c2128d968087272c4e4804280b70f7c010404384220024005921512c24414b3485cb0baa05bc003402b802e00ac5ca804300563e12024c8a30ef64194891859f0b3a548a021c01700562e540158b91008600ac02485991bd22d6c4e889d3170e0fdc8ea85cd100229ba024c02b00862d6c023c5f9156d010e0158017172a010c023802b1bd2001c2e6869f161d011e0158017172a010c0158b91031a07c44808007031a07c420381eb0202037c84d8b7e808700ac5c8802b002e011c5ca8ab7161e4dc402140478056005c5ca802b07be2ce42038ccb000e1e4486a93cd218e1e8c023842514de10041908f82808f4f7c21781eb06de121a015c0170056012402d921512ce457c0238de9204e2e1202dc02b002e2524024cb930092168458840498ba20fcc4ea89d710025ce4538978d157100ae2e8802b0092016c0388092814737a4813800681271a7c586407180b60f7c90a8961220a1174031d33f15f9))))) (q (q (q (ReplayFast.packedGroup 6 0xc9c5c9421f968e3c6c5c74213972a084c5a54211954e010c5a6420f9572160c9c8892083db29c452f9091149507ae5378a591b76292a0f3c5031619078e5bb8b930d9a2e520f0cb95161e40ec55b41df831210148c1919283bb453422241d5aeda367a08fc1750b1a1e440c0811f2cca15dc855411f823e075409141db862603dc00941d5871e5e8a0e9cdeb06ea37b20e4c7bf0b06041a0e2c1c5042a3c820e2c6e30fe21e1c6c8875b0d460cd417d8291177e3d420dfd21d2f0e1fc20d9c78b249e1e8c0a187a721aa045409192ff06de537c011978e836314240d140138c36004a0d4c0172b51068e89386a10d31067eae18061036906761c08d72832707eca9041919996001a0c1cd1f2ead06060ba8791258241ec08f41158436085408a416f804610dc966817e82cf50bc726415b880e08420a9ce5b1c9a0ea470841518e4e3e3a0a7cc571a6a09ac6a6414da34248cca9e878b0f4641540a1410f8ede043a07ac7a724a9011607a8191008903d607a8d3881d303a4003414b802e39920a4c76f024505163c8803d0f66537c0a140e983ea101c9e680e9279d009e1278026806b1a4c01a40638556018a0a1c01728a5050600b9540827f56f4822413d800a3fc2082c01722e500e61a3803880ab041402a413b802e3cfa09bc0172b7d04ce00b8cfa8263005c6c7402f862a00ba096c017218104ae00b842882530014ad141278a8e3bc201ec7a30079048e00b83a0823f005c1d24115802e0e7a088c0170739042e00b83ec8213005c1f740ff802e0f9a07cc01707d103ae317871c81c7005cba840db802e4222055c01717c502a614c8cbe814f0d0c11640a386e22a6a040c37108a501c618a814e80cf15bc94640639976339202ec7a723f1016e0f7912c80af1024a7f404980763002017c23918fd0086080831301fd005e00b80212a12008402d80628043005c002805d005e151c5c1802100ce0f845ab8b8f07ee2dc49908b210092103c1de8b6502163f22017c05d002e00140108b0b00ce0f9459a83e116ae2acc01780708043019c002801700ba2dc41f28b35004229ac06c80c300ae005c002805d0a8e2e0c5b883e116ae4c845908049077a2d940858d1a80af001402e801716e20f9459a802114d6030c1f08b57063a03640338b8f07ee27244e58ab3041a333c66b878b05c6000466f82df0dbe1b6402b8b648043001402e89c913965e34002801700ba2acc1f08b8f00ce0f9459a8b571392272c3c5932100422c845b2831700e60bf2038d3211641018e00b83e1000a01745ab83e5166a2e2c18f8ab300c6005c93e8067802e0f84002805d16ae0f9459a8b8b063e33e45c74063825a2c2a02ec01700ba1f1c910806280bb005c1f0805d1072018c99083e500ce151c90980a301f2106c18a8563164e332c58f406780ce01c418b8aa50bf22cea038caa30bf22c9a033c0711146028c891914902be485403340638102005ca84854700ba0f941f088390146106c0548063013b332c5c24063802e0f84a84805d1072151c051841b07ca592407689ab135a5e340314081814e017400b83e5219a49f486483f101020272054cb3b063e2e4a053c05d002e0f941f08839013a228c05191232292057c90a8b3b17260c7c033409d883610641df809c8147228c455912322be409c5d4409d83aa2ad2040c8a3115641948af90271612455c558407188360fdc59d8ab90d162c9a033cab90b06213202ec01707c2019c530805d0a8e1c4403880811602071c04e8b5d22b60fc45a881891b09027600b83e101022c0402e854726e61c42040c071002e01742a387110b9a15ec1f09225010101c600b805d2a1201c2043c18d2cca05ac0b880ff010d01c600b805d0a8e1c442e6857b07c2019c5308b590a0617d44819123242a2d7202ec05d002e0f840338aa914c24c8458b8e8916a1019e00b80670a8e1c442e6857b07c217dc481906500e2019c4f1801707c2019c2a387110b9a15ec040c05916b901c697a8b0080cf017400b83e116a2173c55489b3136a1e2c9908b171ad200845a7405d802e0f845a885cf1552160c5ac84f70bea240c832806716ba0174580906f29c1019e2e78eba80bb49f400b405ba446005a024c6a12425011e2bd80588087160c02c40218692342a00bc043000a2e3400b804300422e52015c3fd0091008602187c500422c3c0e38f328043011c20883eb0056010c19e83f70f8a274c4e880212f1a29bc3d0911d2226259c1de915f164a51c411394fd16d1011e0218b5b0086011c02d80211bd2001c5378b0f0806071c0c4818109f22dd202dc02103f6010c1ef8b3900560d1c2cc81091aaa01fc02d8111011e0904189805d0432048a023c04316b600844d0802a8043008402180468043010c5ad80670b0600ac02183470f8a1e840c3840100422c3c0e3902510b2217c8bf889112d2200c3798071164a4b5435187910ebe5b340034071830e0f040d1969900d601cc11c8b690d423222010c04313a6274401583df16720d1c0108407199a29bc0408b2525aa1a8c0468781072e0a0c6c8823f0ebe1d6c89f82d30d7a1c02033c043156d016689292148087010c00b800500b22e3a02dd54f2b0a4c4c07b8715011e41b4033830c8087001402c8f5300b6010c2cc8059005600141f589cb139247542008a6b16ae447c4b488ad23e6) (ReplayFast.packedGroup 6 0x5b3c587403d806a007401e804f000a2274109404f869607fc13b403d806a00f49268212807b493401a801d069627444e98b95171a1f1476d84010f4229bc4e989d1161e281c97a8b9110be4c6435189690dc223a201ac04f003a0d2c01a8227007a01f4825808d02ee03bc82585d9044e00141a591ab1df61d446cd408d8bb2161c1138141089e1e64006926b027e542a03ec587000a07fc03e403d803a00d40278005069654ac21481ff0262023400d944d289e00f4954803f0cae02ac80c86e70d7a04ca01ec22706960a0417a90190265006e2c88107011a089c088814106ca006c00680230c620a4406a8132806b013c002801d069610c421481ff02ea4c2401a8093208500d6027801d0696001421881f9048e065c027801d0696001421881f902ea00f40ff93090bb214ac2c88183006a17a40809657100a5bdc0d881d50f1a18c414890831af20b6a0eac5d9231d06c600e834b000a10c40ff93090bb216442f489232592367c80c867522f905d60278591030600741a58005086207e40ff817d02ea04040cbcaff137e2d320c1c3692db61da43da4175848e013a077c5d90b0e0014077800b03b9041e349968882030c1c7e340ef8bb200142f48efb03aa1112073c439086e1232041c0831445024e3d186a31c2a1b84ab0875b045639d2027c01d0696024c07380ef002e089c351868925aa023414187910f02001c18192d50ede0d2c3518283001e1d6c3af86cb0db6136c02781011396254a080c5d51772241434391052cda4a247e040ef803a024c96a80ef01ce5b6c0808b8f168e26841b1840115660eec2038fa48203007404992d50ede03bc07389a102024e0cb3841019572160cac040ef81ce096c00e809301ce0d2c12480ef07e24b543b786a31c2a443408040ef803a024c96a876f06961a8c70a80e7085e08140c181010f7e59c408380ef0b021014581410183622c42073c23b0127024c203801d145605d4049801d0696040410f8175003a0d2c049810103da039c48291050ba20a343e082112122078c3ed4101880e07c40804175803a024c20381ea8127088c00e834b04aa089c04981751eba0884073409384aa065ca7e8181000e3d742ea81e70126140c5dc82219206448c12e92151621079e11081e7085d095612a825b96162e3c32e8b4684ab09242e880930a0609744f58b108447007420481ea8127024c5c941eb94564d5a0bac1eb14d501f60ba9380803b0074592801d00fa088c0ff81f91546091c59387a104b5088e00e807d164217441118b2726ca07c40218aa2844701f4111889c848f001444e423ba65223c2111c01708464d5a00ec01d000a01f41118423084a005c9ab824700da065c1098255171e08ec5a342558f82065c2c185d1020e08443b783c70f66328c9578562848f065c0f6422380fa0074211801726ae088c12381f1154e08ec55c4247a6ae2c4457f823b88020ee47e8422380fa00740028423002e4d5c110842503a208142cc82231aaa048410a827484474d5c1118b8f1716100c11d4223a6ae0972110c25503e2292a107c7a70b2a5a02079c2471909039eb528adb0a06160c55a401d913a007419c807d03f207fc073820f0f42088421487c507e21ff44b1917f01e601b41e0891b194615fc04f8681000d088603e889d003a07fc0fc833901ce083c11083c11ede4cfc111422180fa227400e81ff03f20ce407380f3041f2ae403683c1041e328c32b809e841f0f041108f6e81cf296499f8a70803b227403e8273040a0ce4203801d14d62e3c55983c101ce0c9cabf8b8a81cf10047b1401d80fa09cc102801d080e55fa00ec273113a039c537801d156d039e14680e714e22e542e8820e84e7227403e81f1067209cc007828516162c444d28b0f0ba201644f5858109b6068c581428580fa22740f8827304aa0ce4007827593864cfc0d8c9d725ea0ffc83296a312062e04a3881b116d509ce03e81f1113a09cc13a8b0b16222c3c1458b0c84eb227413989c304bb09743e2869f0b3e3cca12ecb9504ba2e4a139c07d03e20952134cee31fba097c658401d803a2e4212aca5914de29aca5e8a7080fb09d403e8b2104d201f41398aa304aa2c92134c07d26ca102c6fa407d80fa1f441398ab3171e0f0413488b7168e3a446668b0a84d329ac5c5833904d101f63e88273050a0d4c03e4285850a0a341e08339080e38ac728840104410a365258ab715722ad4145c50311250a1619c8285078238ac110903b04450a167d78aa084e70ce41398277800a10c2139c27326ca438c610803f134e26a40ad4275800a5d1a139c33900f909b6090826b8b32067c3d987b5255e4bea080d0e318425b749ef803f020254fc01041e78af617441f887c104d61e84981888b12ce457c136869f03cd09b6536941514c909ae5388b1114622e4a134c3271c55099e36e903122fa5a8212ed37725e9092e0fa83512dbd089611282398472174434f824a84b7559457d425581ce2c9a07ac52b0b1617743c492cd22921e0c2a280f4849f0f8c3e98007277214ac2c585dd0f124b348a4878301eb1fcc3f893fd2cae013481885bb20c2055407a401d8b0624848c08bc0801f007400780d52b65089655c8aa1044a2a9a125c367162108ee1938f8284733f4c588422d95722a8432e8aa6844b1e843a4422394b20c9c586422194e2)) (q (ReplayFast.packedGroup 6 0x114021800f009e00ec00b8c6703c1029e021800f06a2145c0d1404f8ba2010c0228017001e0d4409583f118ce028c08080a70b06013a022c04500fe2d1c007804311e6011403f80ab016e250c58540b78146011403f8b8e815702dc022807f156501160078043007602ac5a585d10156028c5a687bf015602dc55385830086003c81d87a115fe07d40228b430802222c26f8b408157003c021803b0156028c05b8212815702ac0078043016e23cc11c8aa10cba040a055c0ab001e0d4402186a31c2a4b5405b89ef08ea1ec400380e923762a82074c04301564b549ab83f10ede174454240b7801e010c4cf80ab80fe02ac5a3804301ee003c055807f00762e348858b0a80e701cc4a240ab801e010c01d924d01d203dc0558b4b172a2c3c4a18ab6815703dc074924d0156044405b8b4c82230ee411240f7808623cc00740e9801e010c01d807f2db2044a055caa302222c9a051c23b008501fe021800f040204a2021c07f0156010c1f1800f06a203a43c5953d242649140518193085204545b886e50dba19ec585800715662e2c4e583f129c245f442b885924661a1c461917f0b2a2d946a584f3271e11dc0af80732caa2c82074c07f0156010c0078193049e058c5a38ab302c205f456f40ab801e0804a9040a38f2e04542ee83e32a7a4b342c586e5086e19aa021c0e9014604c403f800f015649145828aa10b9e010a055d33f01d1028e03f800f014607d4a9040a3815603a405180b681d3028c03f800f01ee04cc0749245162104ce5a68ad115fd03de03f80f7026203a455c813307e2538483289032ad22dda099c3e32add04c603f800f06a207ec8d040f7814601fc05580f707e22a9ca709065120655a45a040f7a19a2d3207ac5f3282a2d7a074d53900fd02de57f903b154d028e1b8807f07c602ac12780f502fa003ca9081f50b9a15ec1f185f71ba2240c0b09065014502ae007819300ff02dc002807f01562e3203fc07f026202dc00b800f01562e545c88b4b04261f1420097490f4228342cf946916d102ae05b8131002e02ac5a68b49242a25848828135168102ae07b80b70262003c03f801706a24f3c0e0974913ae02ac07440f7801e5b6403fc07f026202dc00b800504b501fe09880b7002e01fc5ca8b0f0cba2d2a03fc0b70262005c07b807f169a2bfc5a4919312c24414a868b4081ef08e4116407f816e04c40028017001e0d440fd859900fe1f0407b8113801e07ec1a8936504d6044c3cd87c881ef019404797a902be5bcc0c590ff000e05cc07b8820826302dc00b924c8227003c0fd835104da4d9205bc00f1e5202da088d09116290436871816d2f0502de0079747040202dc585889d138502de007974703f6227405b8b0f172a539c5ba40b78ba204042c180b70ba204042c18adb120646b42c18adb120a44145bb950d172502de05b8b0c82070ffc053410195421a7c55c40f793ae269432e89b081df03dc6a040b7941e2c12055c0b71571029e55c977d1621028e97a8aa0813f18bc0ed405580aa2a54546854d1539024e3499682806b52e411396550942050c0d781a72cd642d200dc5db25324e1428f400f8036003c01a953d0dca1e2c08a92132e860f8c2ed9417014e188c18982272bde1aa201ac00f00361e2c08a921307c60ce4214840707e254e40498205249e06cc2a381bf0f3a06b4003801f2032027c01a80df13ae1f143fe896722be409c94989e8813f29c499f8970801f006c1f183390852101ca9c810d0efa1e243c396db004e003c2f494450bb616440be8101169a26bc05587a7041e041c3dc809f0cde028c3e4958b001200340ca805d17b6306c1328c3481474cfc5cb4027804600440b780a2801f006c1f18339085204343be8093080e08140e285992db61e1c14c841101de16bc2d885b30b6a1f9c00781030202297c01394990aee45f40dd86ab05220b6c16b86c919025044137871b048602542908a8920163c347a48e4f1add009e3f385b50b66166414c87ad02220934107879b20e219a4292805503563c348078caf1f22009c808411185221b2419a871b2eae14848ac4103801e16643c481a71a4a406402e82db05224362077c01b07c60ce4214810d0efa024c2038205038a5b6c3c387892a7203bc52f81030156083c3cd852500aa3ed478683a91fad03be00d83e3067210a4086877d0126101c10281c50f12001cb6d87870ede04040af8c11127a02ac535820f01dd043600d83e3067210a4203953901261ecc9aa800f021a51142ed859101ea19ac0be80230147028c4ee933f142504363f890d517561ecc1028599243a06fc2b98011062605bc9ce8ba70375040e5088a0b14124dcc4ed40ef8a4a01547f640d583160db2055d22d2801029e8cb81428127006c1f1974680ab295402a8bcf09ea2f52046c1350a9e283a03ec35325aa1a8c1138781014e3854141875b060208fc36d8bbf1c5d013ea7a957e807b1a9c82894fd012a572c9f340359ad611ac0868113196d00767828c8d04be3a4a00dc03d006a00744e8804f00fa057c00d407d803a0d2c0278277006a07fc55b81f9161e00f451583f129c221648bf88570d0e061453782271c522da432b86a716ea03bc3d980070ede3eaa027c035171a29bc01e801d0696013ca9581031455013e113834b29fa06045b4800709fe54ac51581f107e2) (q (ReplayFast.packedGroup 6 0x9a063ca37002218b401182d5018e089c1b5816f00b6340c4d840c78022188c30d968b0d52484a05bc61b062628dc055850d0c521b9c37585070022188c00c833701361aa4909816f00671664859949880270c4c51b80ab0a0e143400285990022008c00f86230032004c0228057239200cc05b96110f721ecc2bb839b037502de008861b066e1ecca4c823707360392019c011003209e404d4013862628dc055850d000a008c05080132b0e1fd40198b9f081e031c5df82f7016d031e17c80b780b63bd490b8f628027001405080ab0c5e02dc00983130bd6402205bc3130bd6008c00f84cd05f62a2c0e78aca8157001418986290c36031c0e192950e2a0bfc17986e7014330c416d8038806300c4190831f12f1021e1b78122810b25f4534897f250625ea02dc9b512de0ca44e7405785ba510401c40538d4e124a01cc03916560fcc029403980722cec2008052807300e402b8afd03ea014c1f8861f025a4d5a02bc3ff00a726b44d5805300ae2b5c0298057010a2cd40438aa500b62ce4085977d24c62bf202dc05300ae021459a8ad115fa071c89a8d671665015e0428b35010e00e459d8057165a016c42980aa80b7021459a8b3b0ba24c0c4b3915f00b64fcc552405b810a2cd42e880a116662cec029805b166e00e44d689ab021a2bf40db8b2e8143015c5968085166a2cec3d0857b014202ae57e903b154a021c029803901224bec0da91c32eae083c86a8b13274e0d14090405780a6021459a8b3b0f42016c59b80390b0213f4050805715fa2ce481d8aa500922ca474f8b330b9a4fa2042c08700b62cdc0298039078639ac87292771666291459786ed1ee6143c21f900516624cd482c80851c662cea053d6ed27d1028602d8b370142021c01c8b3b00ae214a043c03900a607ec5528201166a07d457e903b1676104408d8d672efa2ce202dc053007200ec59c805b166a021c0fd81f501ae2a92043c053007200ec1ae810b0861016e4c7803880a7014c59a884f0fa6001401c805b0a323df2042c84f02f21be4042405b80a62cd402d80051fd9021681e8b3280b7014c59a803900b62bf40fb85a51cd62cc427396ad166d016e595803900b62cdc56291511549016e4278039165e13cc7f28aa503fa39aa029cb2b010e03fc055805b15fa014c26d89ad135602dc0538b392efa5604552876f0109029e4d580a7117e2cecb7a869e80b7014c4d580a1166e02dc02d8b39014e22fc59d96f500b1016e05b8039135a26ac2e88adb2e82243c18a88ad00b610641df8aa4816f00e42c18581154a165c59640ab81422cda053c0392416014a050c4f7165d021e04385830bf6243c456914f1655021e0438b3b1656028459480a71672359c1db912b1665029e59580871676028459496a5121e22b4b4b40a1954a028457e811f14022cca050c9e30071021e5958039135a26ac04380a115fa17e4bc68aa48143028481d8aa48143021c05094fb167102862a380a0810f2ca45959129154a2cbc2e787f900725a3ca7c8afd03de214a02bc5d12ae900e602b8b3514ba021c57e8039167646b448180b681434dcc5994039810e2bf402b8b3500722974b53872116564c3459c83f519a25df4b3380ed154a5aac59b40878072028490d8057166a02dc52e405780ae2cac42787d30072297405381ff010e2a942ec904b2bde143459686ed1ee601bc659814518d9029e01c8591109e1f4c73080fa810f5b4459540578072015c57e80870143318459d4087909e1efc53e816480af297401c805716760ff404387150a1a4cbc8258b2f165a2ccc27a843f08b6400a043c0571676104459b80ed166e213c3e986ed1ee63e747ff835f05d20bc417182ef04863c4480b8f4f0dea35c202bc84f0fa600e482f86ed1ee604f201cc0a71676021c57e8057165600e45988a5d0b2229f43d280a0814f29740438afd1662038401c8a25109d0286552820306f239aa043c039109e015c595808703e62a94050973b1675028602b8b2b0072001488b4087966200e4735845500ae2cac51f911516762ccc293857d109e29f408c8aa480af00e402b81f91cd611945698e6280af00e45988a5d15fa015c6ff8e6b08aa2bf40708b3b1cd62bf42089115014e3f542be818904ad015e5988a5d01c2104401c884f135a26ac0ff811b0b0e015c5128b3a80732cc452e8b35010e2cac01c8afd09925a8c379885d1fa900e659a8087165629744d689ab080e00e459b80a1167602ac0748ad7154903a6a9c8b390ba24d2c58981a926ad02ae59581f10155028652e8b31166a021c01c8b370df21f143fd8b2e80732cd44d680e9165600e405081f10235021e52e8b35010e03a659d921b016f4ac4597408794ba2cc459a80b715fa25742088b3114ba2cd427680b715fa0fcc07f840d135a26ac59b80ed01d20efc1de83b7154a2c4c59480870a463f9a074c41d1156457c93e96a5167102de1fc96a281572cac205811b21924d5a053c007165501f618a807d00fd028e0518f8b1f261ca47ca40a381461ccc3968f98814705447c6407f9b9a1cc439b901280fb1cbc39c900c80e706746be404f8e365bea022c2e705ca2efa021cdfd1d060ab4671400f801e092c027807f1392272c02280170086003c1a88b0b031204ac63380a715662d942c2957900fa2e3c59083c100e5013e007824b0146) (ReplayFast.packedGroup 6 0xa0201ac011002e003c3c592132a7a045405286491e26050c01a927f04f61af40218045180a3a3c0434045801e198c01c40438022484c3c5800f002e02940a1953d0c9200d413d811524fe1af401c804901b2198a01ac143020a5d8411940318022273400b878b0fe201e47898b850afe00a45c585cd00b100a600887f100f2176c2c8866a804740ec5c9401f83e200442cc90e3184245c40af801f1b8a0534003857b1db6275408a810f13a1007e00880231842438c01f801f004f5d240e0885a804700448b889d51db5007e4d7815a8033003c01c8023084a010a009c33b00710046008800f003e0064314861b0dd6290400982970069008e00781170071004e0088345002500461898027139600a44da89bd2d5200644e784f70fa64ee45dc89032246004c4eb8313002210ec011862f087203bc26c86f32e1100a64da8027003200a430d86290dce272c4cb80130626273c4de89d713a613dc92987bf0a1626e42c092e68053027c00940278b7a004a00cc1d90027004c4e5896f004e015c189850d137226f427a899c8027009c018809b0052004c4bc804501d625c2009c09b136a00a404d85f10026004400c802700ae0264018804501d6082cae289e08053026c0148985004e015c51780310be2004c0088019013201b4ae2402980a617c400980110032009c02b80990062026c316862f0c361c145df8a8b005201acb9c897880a7009c189805300b62614b63898280b7014c2f880270026004400c8057013200c4189843700b64b34b6395051d3628ba02dc013002200640138057013200c404d862d0c5e186c5248a2d0e0a57145df80291515014e02985332771014e2f88013002200640138057013200c421b805312f6260c4be8a69010a10fc0b08cad12ee123c990897280a726f4029802700b603ac4f2405b806217c400980110032009c02b8099013610dc02d806f087e31bc036c0eb0415016e01389b900af0c4c21b8d0880a700c404d89b5008b160c1fe967d29ee259c3ff86f303862efc26d80df0aae17ea018c0131311009e0098989013625bc018815f139e014ca8789b100460064008801f08e215fc4da80270026015c02d89cb041a0114483917f00da26940c28e13026e26a2036c0110c5e17e464889d680b7015c04d896f0062057c4e780532a1e26c400b80230032004400f8471136a016c0098097040601b42ed92b30fe6275c3de84d480db26f44e786290c3601b44e94097937a273c21b86290c3643944e986e70d9a2054740405792de00c40af89cf00a6543c4d886290c361e2c4e98057137a01b637386cd0279015e4b78031139e057c029950f13621e2c02b406bab8a26e202bc09b002608344e789d30c52186c02b89bc80a725bc00984370a66162c9848549277201144de876f120a1b343eb40318136004c18984370022008c311861b003200c404b89b5139e26a41e4806d033645fc48380452612579c0bd89b90d520b82022c9cb132e160c28185f48063004c1898011003200c403580990b2a1a9c07384db0a0e272c4cb90ae8063026c0098313086e0044011801f003226d4018820d2612579c23889b900de0efc0c381a1137900c60098313086e0044011801f003200c498495e702f611c44de8d83137100c604d89b5139e272c4cb85830a7a4dfa013c09b00260044011804502f62624013820d00a626244b780390062004400c809706be573c4d44053802626240118011008a25bc04d817b004e265c4e789cb26fe243c41f8503007200c4029811d018626f2029c0131312008c008804512de05ec013843700d601bc4dc859500a5009e4e7896f0022007c06980390c52186c00286eb137a028401386d1018649a46618d3103323152022c6290c3610dc96686e9013600e401880130022007c0699309021208345018e37008a2112050c96f139e56ec4de409b801e004400f80d30072186c05580a1006a0cfc04d40a18142003c314861b0dd502ae00c8023001e007c00894e88143003c00f803900260c4c31483470e2a03ac0e1850d040a0a5c228409b8466009c044c425239900d600780390022186c0508ce7002e08da009c013029600d400980110c5a008c1b5816f262206d4a4c94cd02a500d60098e65006a011e007810a806b18b4317861b008e00d41b889b512de274c1db8089132e272c485968f139e275c38287d4811300d44da804706260edc0098a37086e18a430d800524de26f43738d2c806b26d40238013062618a430d89d3136200d493789bd139e015e373924a806b008c00c8011003e10dc9608471139600d450089a4808f004c872804713961f4c189896f136a26949dc83f926e6275c3d2925d0112273a023c01321ca272c4cb87d325a6011c4eb401380264b4c0f981f1132e272c4da89d7006a011e02393b8806b004400f801900464b4c4eb83fb086e4f8cb47857b13f626c2009c3130026015cb53803480af004c0ff89cb086e4b3400389a52de24e1a01ac01303fe28dc01a8997086e4b0400389d7139615ec5db89a4806b186c00786290dde00e40088237004e109408b401380260822013c03900ae01146764013946e001418985eb002218a431680230c46186c00c80ab0a1a141c2fe80130dce1bac05b80c705720dbc44b87c70fc24e5c013824101361aa448f921313e1009e0028439006a)))) (q (q (ReplayFast.packedGroup 6 0x325c0dc808302d60084bb18024812f4ac45b94081800e000a00cd57112ae025c72f4007802e0874003801903d208741b180808033003c01c941b287e329c7b6400781b2001c04d81e90032031206cc007043a07a400b80a90ece42c403940a9802e0da2003c09b002e003c118822f2c9e001a04dc00f000200ec06c407180e23a5c75083771d31001e10e800f007207a400b90732422026ca0d9187203e219c574854b1b4a02a400382a5190e05840a78aa281f70d1c00040118022099a07bc011037d03d60088f5081e7004442040ef802245f2076c0111b85019e008806681d700446bb40e780225e32067c011019d034e0089300814f00447e2408d80224baa03dc0110e2d0196008922c8093004486c4047802218c2012c0110049010e1a2820104ed00f60fd80d3011e4bec98c80d303f60d5c13b80d303f60d5c021800f007204ec2138409008e00f45c78b71171a4854876957c807b034c0fd83570086003c01c813b084e102402383f1007a01ec5a58b49169a02345a0403d81a6023c0fd903f03160d5c0078039008e01940af8007007a5bd42bd804901ea241434391050a721174b0b40498022001c2bd80d303f60d5c021800f007204ec21384092db2023cb798b4917262c3448687a1014d011e024804381a6023c0fd92fb26320004069808f06ae01940078371008607ec21382f5060239dc06981fb06ae011c1b8808f25f6003c01c8599048a1bb43b2404786e2034c047835700ca003c02181fb25f6166481f8a190f7248740c589950f12506417a804681a707ec73280e701a500663f4801881d3151c0078e9e81cf00ec007810b18cd03962b0856d0379038613480e104c2098c65140e1a3d63b3203ac00f00e9037e292805528f101ce03980df06fe37ea06fce59070a37b206ec0dd143e074a06ecd7b1afa0dcc6b9407380e6362a06dd01d0189035e1db83b9162d031e75a8f6f06e63d7a061c25904ca31ea05bc0b717f630cc1bd8c1e816f02dc5fb8c06816f0dcc1c08c2681430284699837b1a4502861b983811a510216212800f010a00e203ac637007101c60388f3506e63cb2038c38106f63c9a00ec01d1982094c0794047801e00e49d484230c6d000602380a1001e00e405b801700e201d4061804b2aaa000203ac00f002e01c493080c700ea001c05b841280eb031c05080b700ea003c00b807124c200e46ac854b0a92163457340d3801e02dc00b8071045e002c1188617014200e414b80008137003c04d40c780e2003c670833f002202dc038800f274e5ebc0058ce1002e014c00692e9007202840638ae70fc61fac0208dbd000a034c83682970d8610bc20382fb039e051c4ab8a4f17dd034e05b800f00720004050406381a6035c1ba80631b41035e6d48cfe81a732f414f82a506ea3442063c0b700e202840078ce1002e36f49d397af0082003c01c8e5b067e36e40cc8c5705563272061cd25024e2012055cde301860dd405540a98152031c7d3837d1fc1031e054838306ea3ef2061cf591a4e0a7479540a1816e028474140b7843a011a055ccbd1b4d02a66ef8dbf06ee372a03ac0a9001e005c01c81e916922ed403880a100ea02dc67097af0082030c6a88fe3053a3d3c0559015050e0be4b7c40c3801e005c0f48bb51c0902de0508071002e2d24054800f002e00e40f48bb500ea3e746a8829d1e9e3f8c3d980ab802e193c4ca82371e220e241d48fbe8153004403880db001e005c6de86950c2e1864029927e814b17847ac82a71a4d01c60388089801e07a40854075862a3812038c08900e2028400b800f021630141b5836d0ed61fbc2ee807509710226050801880e30284007803900e202940448ce6814b0284038800f28aa003c01c8dc12a3e3ec2038c00f0072028403880b705ce0b94212906d000a02a2038c00f00e20b9c172842520da0d14052407180e2003c3f2810a80e301c4007906d014200e4210842302161fac3f180b7018e02ac0618c05015e101c0e78be717d1030e0078039016b178405a8d9c8157003c01c8421016e41b415d8be10156030a063c00f20da2fcc5fa8dad0187172405c84072ded02de05b82bb0186031c1568f3d1a25031e7ac83731ed1030e1538c12816f30946d640b586ea0caa055cbf318062f7a052c0052ae2255c04b8df280e3003c83680a1000a042c10e80710bba1fbc36280b5014a0b9c054407192ea0aec050800f007202ac75980711d6e2f64699837b19d502ae0078975002e349408582970d860874836800505ca02a61a2957112ae025c72240a5801e3cdc01c40a1801e1bb49de801706d207a41b1821d1c99027e5ce8a6c81370cfc65340978132025c04d84e309da2f5204dc0dd01332a6404c84eb09de2a4a04cca991522140c5e8409797ae0adc27c8bd280af00148a9405380a6015a043c583078a51aa042ce271bfa0a84671406d83825d22029c053135e01b410d80f9228501be6fe8e4d06f63a1a036c9af00da075c4ea406da19a0fc493e89af1316268a035c3370071016e2f785c880af26cc029c05300ae003c01c81e90432085410d80c50fd2016c18a8421209e01ac75f8f2f05463efa035c217074e509a02dc05700a6003c01c81e9042a086c06287e9043202a47d08dc106e636647724057808e014e4d782150436451a024c1fb03d254d2021c2872d0a) (ReplayFast.packedGroup 6 0x1fac00b85990052014c00981110216570c030823500f600cc004800b001a15b4a6881cf011a103c5cf80910615004e0078029010e005cb6d802b0026011c2bb81ab034e063ca4c8dad29a200ba009c00f000a004c1044047802e5b6c00780f900a600ac046840f173e025caf9800f002e014c07c808d081e1e1c3f587890b3200a47648f4d008e52642b780ef00ce401c084830a812f308c616837317fd011e00780f90f12005c7a6802929a23b24029808d173e103c3c387eb0efa1664048830b0212011c621866c812319a40248c430d8101eeae18061037500a600b8091014600a4059809e80531dbc0078029017a025a014c00f1602028c5ac800516ae2aa404e80910ede01f400b8053005639f4741911b0e6a1c9c3888e3d1d0a1dfc3c4878d00520bcc061807b17323582061c00515522d5c5ae81c916b5028e081807d002e014c00780f301f1027e04e809100fa005c007809f02221964051881301860c443ea80108187005c029800f01f21e243f58ec900ce5262051c0c30056028c6c640c3802e05f405ec78901f1027e04880bd00550276048800f013e030c48880f90ede00ac00b81630139030e00b80b387260354899409f813e024400b802b018601b43c480b2818700ac00b81b5255e2f32059c0b3017b059c72d40b382264abc0bf8155207d027e3538017001e027c0be83d7259a03e204fc09100560374138809f01473af472d409f9af6211c6be409d812e0a546c640978056001401c8b0b1542446c58440938126025c7b48f5906ea36d204bc097013a0dd46db87271b6502767b387271ed5025e7ad87271ead024e049872b0e6a376c7dc83751fb5024e7ec809306ea37643978ddc81273edc3978fba812302440078005041200a4103808f002e014c049806d011a1e243f587e30092103c5cf80110212027404b8ec925fd025e0078005041200a4103808f0b3201f42bb818b0f72025c0e78057016639b204ec07d005231046218109011e166404f86c10316027404b8056813f310c3608ecf093e0c2c3d68daa813b3b3c138830a812f00a400b8053021e08f40674091801e0014104802900da005c02980ec81132f34015402f805e030c068408795f600e458b407f973e103c7d4407d80da04543f48017005601f485884b880fb0314015406d801e03e202cc017026d00e601583b721a500ae0158005002e2d1a01ac13305ea002c0938282805702240158017167900ae015841101f100ae00b806d002e00ac0e88039169a00d41fb80591692200452f8163002e1ddc7698b1480b3005c01581d1006a014c6344039805607446b380348057005c2088053005603e401c8b4900b22d343d2806d251e023490e80bc80db173c5a040599d1613dc5a04039882203e400b802b00a63a545a6869f0b9a31a45a240358056005c0448b3d002e00d45a6841124fa03e201ac01719962d12015c01715fd008e0f792f6804302f41288aa8803f028c03e873500fd0046008801f1726064404f401f8022027c0118b0d003e2ad40108b4921222e4a011c011013e00845a48b9300462ad407494bd1721008e0088023013d00865c98011013e003c0108b0d01ee40ec55a40219726004404f801f156a160c01093611721008601a801196b22e4c4e6801114da02441fd802100562ad42c180590b0617342e88b85172245240af8c148057039c586869f0b9617348e98b8480432d245c980212d1e2e42010cb930022024401c8b49225610645c2802b22922c340af8021156a3a94043402180222d245c9806d14d90046010801100730edc5a44011804200445c983bf156a37a404e4021972600840eb8b4880432e4c00885f9156a0fec4e6802117224f8c6f4857b170900862fc8ab5002e0fec04b878b121e22b420e831d007100465c98b8b004200445c887bf22222e4c5c5802100222e442ec968f077e2d248e98ab48023273400840f78532047a01cc0f70071003e0078038827b0a646de413b85323b0a09bc2990c4d04d614c81a482670a64ada413185325eba096c29919c104ae14c86c482530a649d2412785325632067c0cf0071049614c8fa082470a64a0d412185324e9a08ec2992189046e14c906c82330a641c84115859e00e2089c229007104461608038821f0b3401c410d858e00e2085c2b5007104261488038820b0a4c01c4103869e00e2080c33d007103fe14c86ec81b30a64377405785b200e2026c299021500c614c80fe80530d3401c4021813e2e2c0108b9116b22e4c01880290eea2d22014c9cd000a00a2018c0d9156a00c406c8ab5170a00145a4817d02c23742010cb8b01222e4c7cb8101161a5cec55a81f30b260082014c78b005100462ec8587000a45243c492cd0f06040c02b87f1009a1f2c83080110a85040e00294230f2654ca048cb8b14da02440808a6d156a2e4c081973b1721040e5f5933f1619040604f8b5881232e2c04f8b592f222e440fe8b9301222d2488a812481235e445c88b7303fa164413f8b850122057c0b88def16ce4e3cb9f88de812327340738b0d0bae4c3c0da8b230122447c1de8b6712c2077c21f857d0d0e0d840a4853681b34814586409f801e00e45c58043013e003c002940a81070cfc040406d80da180a010c005031a27343fc841110724c0c4b488ad23e62c8c01081b9169242c453f4021831a)) (q (ReplayFast.packedGroup 6 0xa2009c02b1d0e0ddc72d4011800a002410380270b16002401580170f12177496693ff10e201ba006c5410a7e4ffc03740098026002400b96da8013003401e8599002e014c0048603014e055c0ae400d802a16640088d5500261dbc0068017000a009c00380090f123ac40288f4d02be090400e8032802b00340038013004e1fa40048019002e018404440118002009c009800d000a166400a8eb12b86057c3b787890fc600242f7818d0062006c086805f0022007c01180e10065008e2cc805d00261fa43c4876f001a00143d68579009a332423d92431a9202645b7927316e1007e0158c0b18560dcc61a401b801a00142cc80151d62004cae1801700a6023401580110b56031c05f8b168013004c0188008802b004c006802b002e018400a807d004e00245e68019831a17bc00987e30fd61e2400b800d00c2166402981ad007e5b840bf805d02ae032402485c90d8e31ac00d8040802b00340158001003204d40924013801a166400b802b243a1ecc86a87a30026381c06d40138056005c0dd92af06d225d2006c5990056003400987b321aa06ec13e84b88027009c006801f002a008c047803b005201f40459327006a166400b80530fd601243f187870efa02a40ae8025039a128c08286c90112019c009403b802e00b409d87e92f6603f2011c015001a00ac00b92ff031a062c014836d005e2f3200ac01f001a0014011801525fe06347914015801a0054047809501c600ac00280de803f003400f842500472e94409401f807a003c00a800d0b3200ac00b802f003e1fa410e80472f66010a00fc03b001d0056013801700a603aa006c00d067e0034018806a801b00d42cc8015004e011400687ad0512012c03180290046336c00f400d804e00543d18017203a00d4029802b0f661a9c34e80d300ca295c00685b702ae1fbca0c807d23721af409c400d802e1ecc3538053002a1e8c01a80270d3a019452b8d2501a61e9496a804525f608742b9856f0ad60014006877700ae0154097804f0a3501563f785b30022001402a952f0195015e3f6908280ab2e7c241400d800a4064006852500aa2f72022c027002a1e8c00b901d006a00ac04780950116007c3d9827d0189007e3d2856f0ad6005c02980050f5a1e243f580490fd205fc0ab86c10eb6149400f4015802a009a01bc02d00510056bab85990f6a0f5c00b92cd1a4a005480c8777023a00a200ac5990f6a1f8c3f48035002e014c02487eb2eae0f5c9669319000a0054047808b00261494b70817f0082000402a815702b21b1c02d8044802b005cbab85990f6a0f5c96687e3006a014c02487eb29321a7498c800500ae087401880090bde008c2928055195e00dc025853102fe072c00a40378b321ed43f187e9008200dc9f8800c80af005c69287e90fd6166481f80e525ee15c4014806300823b2408d807e80730a5401c8aa102c22c22028c599031a01ea003c007004d01363268478808f03340dc4043808636b2022c02b000a08247224043816a0a9c1548d3106e6029201dc0010059007e00f8010806f01444044033805600145908b17163e173401940198032311a01ac599020d009e026806c803706340f282ef24b5006600c8fc7068e0d0c06b8056803304041a38030801b00345384013a55e1ee2006c02b001a29648488a4b004e075c530400d8cba00aa005c00b001e0244041800b8016004c006800f00320874023401980260034043800f01fe01c40788123005e4b52009c087001a005c022400d8d7a003c00c800b001a0874203803726a20202006c6bd001e00d40068012803301e406c400d800a021c007800d0b221af410c8655018203bc3dc40138d7a002c043800f0026087421280d90caa0062009c013006e1af4007865501b2002c00d8205043203d2009c013006f1af4007803580f2423200dc6bd00f2003c846803b01b1006602694568017003c005804d00ea1af4007800b01b219540438cd5001e0244005c07500160004043800f1cfe00d4216801b05ca01dc17383450031006e1728001001e01dc86b80430036159417384d8806b003c17194568027021c007800d868e515a005c0750d7a00dc05c80bb0016003cac8801700560af400396b306b21f9401a80590d1e14b40068013250d01d603a8431068e024a03ac075012e021c0424075812e021c03a4097802e024c007812306b2114401d804c8127003c00080870cc6003c07f808701020d5c0b48ce2810f021c0014091868e03fa043c09b009a01f203fc12b0b9101de07f86bb175619448464071801e011e023843480af00ac00140478c7a4e4c331404199ce015a01bc077001d00ce1db8386805f018c0168001002e04840178047006e04c4020813d025a00ac3518287023202ac13882f900661d6c04983bb1569018e3f4812d042a00c40798000808f011c3658037002e04f401581210cb2046403140478262002c71a8037002e04f4090802b00e20aac0234071824a00aa023cd2b06ea331a01bc017027a00dc017c7e90099004e009838106e630a2009cc0906ee2fe2006d39700fa3acc00980af001a02ec05b8de717fa4a1c026939680273acc9cb807d016e25d41b880711a020a6c05680b117fa2014943802d007a5eca006c2a70141002601480170012067c00780f92db6014c015808d00fd002600780f90f0e) (q (ReplayFast.packedGroup 3 0x40078009081a0012003c001001e0032000c03101f600c40058011000200bc08b4001800e4b5400040118136009a004c01726ae00160138005002e00240b140058012005c0be80050042373a002c02b00120a5400b800500222acc5588ab900423462008c017005600140b0962f0bf22e0a006c0090056005c0028207001a05f401c8d8c801b00440028009040e00ac00680132292363401680291d0e0e0c72d400d800a0024103802b001a452401b8072801b001400482071bfa090c2c585330056005c0068e71259a00b403e802900d23a0c03784af214a338a009c0050012081c00b8d750096056472680130252) (ReplayFast.packedGroup 0 0x3000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35555 : (runProg 6 (evenMask 217) (s35555,get4 s35555 0) p35555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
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
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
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
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h27 h29 h30 h64 h78 h87 h91 h92 h93 h102 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35555 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3236 u64 64),(R (R Z7817 u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z823,Z4352,Z823,Z823⟩,⟨(R u29 (R u27 Z1585 27) 29),Z6320,(R u29 (R u27 Z1585 27) 29),(R u29 (R u27 Z1585 27) 29)⟩,⟨(R Z2482 u128 128),(R Z7308 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z173,Z3545,Z173,Z173⟩,⟨(R Z1036 u92 92),Z4812,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1875,(R Z6784 u30 30),Z1875,Z1875⟩,⟨(R Z2650 u60 60),(R Z7393 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u87 Z346 87),Z3756,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1191 87),(R (R Z5063 u14 14) u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2068,(R Z6961 u92 92),Z2068,Z2068⟩,⟨(R Z2812 u23 23),(R Z7525 u92 92),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R Z511 u78 78),Z4036,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1322,(R (R Z5177 u14 14) u78 78),Z1322,Z1322⟩,⟨(R u43 Z2247 43),(R Z7180 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z2976 124),Z7664,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3339,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z906,(R Z4592 u102 102),Z906,Z906⟩,⟨Z1653,Z6501,Z1653,Z1653⟩,⟨(R u113 Z2512 113),(R Z7327 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z193,Z3613,Z193,Z193⟩,⟨Z1101,(R (R Z4904 u14 14) u78 78),Z1101,Z1101⟩,⟨(R u109 Z1931 109),(R Z6843 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2671 124),Z7421,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z381,Z3811,Z381,Z381⟩,⟨Z1217,(R (R Z5083 u14 14) u78 78),Z1217,Z1217⟩,⟨(R Z2099 u102 102),(R (R Z6981 u64 64) u128 128),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R u87 Z2833 87),Z7574,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z589,Z4120,Z589,Z589⟩,⟨(R Z1356 u92 92),(R Z5291 u102 102),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2306 45),Z7215,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7687 u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3412,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z986 u91 91),Z4696,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1754,(R (R Z6626 u64 64) u128 128),Z1754,Z1754⟩,⟨(R u49 Z2529 49),(R (R Z7344 u16 16) u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z251,Z3653,Z251,Z251⟩,⟨Z1132,Z4933,Z1132,Z1132⟩,⟨Z2017,(R Z6907 u92 92),Z2017,Z2017⟩,⟨(R u113 Z2719 113),(R (R Z7444 u30 30) u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z397,Z3845,Z397,Z397⟩,⟨(R u87 Z1233 87),(R (R (R Z5119 u14 14) u78 78) u102 102),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2201,Z7012,Z2201,Z2201⟩,⟨(R Z2865 u64 64),(R Z7601 u30 30),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z618,(R (R Z4162 u14 14) u78 78),Z618,Z618⟩,⟨(R u27 Z1421 27),Z5757,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u109 Z2324 109),Z7246,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7732 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3488,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1004,(R (R Z4758 u14 14) u78 78),Z1004,Z1004⟩,⟨(R u107 Z1828 107),(R Z6764 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2579 49),(R (R Z7365 u16 16) u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z309,Z3708,Z309,Z309⟩,⟨(R u87 Z1175 87),Z5025,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2052,(R Z6930 u16 16),Z2052,Z2052⟩,⟨Z2773,(R (R Z7478 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨Z475,Z3882,Z475,Z475⟩,⟨Z1254,(R (R Z5158 u14 14) u78 78),Z1254,Z1254⟩,⟨(R u107 Z2226 107),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2892 u128 128),(R (R Z7643 u30 30) u92 92),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z756,Z4220,Z756,Z756⟩,⟨Z1558,Z6044,Z1558,Z1558⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7289 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3189,(R Z7764 u92 92),Z3189,Z3189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3258 u128 128),Z7834,(R u65 Z19 65)⟩,⟨(R Z827 u78 78),Z4446,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u87 Z1607 87),Z6344,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R Z2486 u128 128),(R Z7314 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z178,Z3563,Z178,Z178⟩,⟨(R Z1041 u92 92),Z4869,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1880,(R Z6796 u92 92),Z1880,Z1880⟩,⟨(R Z2654 u60 60),Z7399,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z356,Z3761,Z356,Z356⟩,⟨(R u87 Z1195 87),(R (R Z5067 u14 14) u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2081,Z6966,Z2081,Z2081⟩,⟨(R u87 Z2817 87),Z7542,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z4052 u14 14) u78 78),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1338,(R (R Z5182 u14 14) u78 78),Z1338,Z1338⟩,⟨(R u107 Z2270 107),(R Z7185 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z2984 124),(R (R Z7672 u64 64) u128 128),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3357,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z921,Z4604,Z921,Z921⟩,⟨(R (R Z1673 u92 92) u128 128),Z6528,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2516 113),(R Z7332 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3617,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1108,(R (R Z4911 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1955,(R (R Z6862 u64 64) u128 128),Z1955,Z1955⟩,⟨Z2677,(R Z7425 u30 30),Z2677,Z2677⟩⟩,⟨⟨Z385,Z3818,Z385,Z385⟩,⟨Z1221,(R (R Z5089 u14 14) u78 78),Z1221,Z1221⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6990,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2843,(R Z7579 u30 30),Z2843,Z2843⟩⟩,⟨⟨Z593,(R (R Z4128 u14 14) u78 78),Z593,Z593⟩,⟨(R u27 Z1362 27),Z5383,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u45 Z2310 45),Z7225,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3037 107),(R Z7695 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3432,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z992,Z4732,Z992,Z992⟩,⟨(R Z1778 u102 102),Z6718,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2549 113),(R Z7349 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3660,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1136,Z4943,Z1136,Z1136⟩,⟨Z2022,(R Z6917 u16 16),Z2022,Z2022⟩,⟨Z2731,(R Z7449 u92 92),Z2731,Z2731⟩⟩,⟨⟨Z402,Z3861,Z402,Z402⟩,⟨(R u87 Z1237 87),(R (R Z5123 u14 14) u78 78),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2205,(R (R Z7021 u64 64) u128 128),Z2205,Z2205⟩,⟨Z2870,(R (R Z7622 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4170 u14 14) u78 78),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1430,(R Z5792 u102 102),Z1430,Z1430⟩,⟨(R u109 Z2328 109),(R Z7251 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3137 109),(R Z7741 u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨Z139,Z3495,Z139,Z139⟩,⟨Z1008,(R (R Z4762 u14 14) u78 78),Z1008,Z1008⟩,⟨Z1849,(R Z6768 u16 16),Z1849,Z1849⟩,⟨(R u113 Z2602 113),(R Z7373 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z328,Z3715,Z328,Z328⟩,⟨(R u87 Z1179 87),(R Z5034 u102 102),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2056,Z6935,Z2056,Z2056⟩,⟨Z2782,(R (R Z7488 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R Z484 u14 14),Z3886,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R (R Z1302 u91 91) u93 93),(R (R Z5163 u14 14) u78 78),(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨(R u107 Z2230 107),(R Z7109 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2934 113),(R Z7648 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z774,Z4236,Z774,Z774⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z6236 u16 16),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7295 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3202,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3263,(R (R Z7841 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4466,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1625,Z6452,Z1625,Z1625⟩,⟨(R u49 Z2496 49),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z185,Z3575,Z185,Z185⟩,⟨(R u87 Z1072 87),(R Z4876 u102 102),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1886,(R Z6809 u30 30),Z1886,Z1886⟩,⟨(R u124 Z2662 124),Z7406,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z363,Z3767,Z363,Z363⟩,⟨(R u87 Z1199 87),(R (R Z5072 u14 14) u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2085,Z6971,Z2085,Z2085⟩,⟨Z2821,(R (R Z7563 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R u107 Z551 107),Z4082,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1342,(R (R Z5188 u14 14) u78 78),Z1342,Z1342⟩,⟨(R u124 (R u107 Z2274 107) 124),Z7190,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z2988 124),(R (R Z7677 u64 64) u128 128),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3375,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z931,(R Z4624 u102 102),Z931,Z931⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z6556 u92 92),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2521 113),(R Z7336 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3632,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1124,(R (R Z4915 u14 14) u78 78),Z1124,Z1124⟩,⟨Z1964,(R (R Z6877 u64 64) u128 128),Z1964,Z1964⟩,⟨(R u49 Z2694 49),Z7430,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z389,Z3825,Z389,Z389⟩,⟨(R Z1225 u23 23),(R (R Z5095 u14 14) u78 78),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6997 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2850,(R (R Z7588 u30 30) u92 92),Z2850,Z2850⟩⟩,⟨⟨Z606,(R (R Z4140 u14 14) u78 78),Z606,Z606⟩,⟨(R u27 Z1371 27),(R Z5390 u102 102),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u109 Z2314 109),Z7230,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7711 u64 64) u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3437,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z996,Z4744,Z996,Z996⟩,⟨(R Z1782 u102 102),Z6725,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2553 113),(R (R Z7354 u16 16) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z285,Z3677,Z285,Z285⟩,⟨Z1140,Z4960,Z1140,Z1140⟩,⟨Z2043,(R Z6921 u16 16),Z2043,Z2043⟩,⟨Z2750,(R Z7454 u30 30),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z408 1),Z3874,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1241,(R (R (R Z5149 u14 14) u78 78) u102 102),Z1241,Z1241⟩,⟨(R u43 Z2214 43),(R (R Z7033 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2878,(R Z7633 u92 92),Z2878,Z2878⟩⟩,⟨⟨Z724,(R (R Z4182 u14 14) u78 78),Z724,Z724⟩,⟨(R u29 Z1479 29),(R Z5818 u102 102),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2332 45),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3153 u93 93),(R (R (R Z7747 u64 64) u92 92) u128 128),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩⟩,⟨⟨⟨Z160,Z3501,Z160,Z160⟩,⟨Z1019,(R (R Z4767 u14 14) u78 78),Z1019,Z1019⟩,⟨Z1858,(R Z6773 u16 16),Z1858,Z1858⟩,⟨(R u113 Z2612 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3721,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1183 87),Z5042,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2060,Z6942,Z2060,Z2060⟩,⟨(R Z2786 u102 102),(R Z7502 u92 92),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z499,Z3984,Z499,Z499⟩,⟨Z1307,(R (R (R Z5167 u14 14) u78 78) u102 102),Z1307,Z1307⟩,⟨(R u107 Z2237 107),(R (R Z7169 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2956,(R Z7653 u30 30),Z2956,Z2956⟩⟩,⟨⟨Z809,Z4264,Z809,Z809⟩,⟨Z1572,(R Z6280 u16 16),Z1572,Z1572⟩,⟨Z2435,(R Z7299 u16 16),Z2435,Z2435⟩,⟨(R Z3206 u128 128),(R (R (R Z7793 u30 30) u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3324,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4572,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6464,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2508 113),(R (R Z7323 u16 16) u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z189,Z3589,Z189,Z189⟩,⟨Z1095,Z4884,Z1095,Z1095⟩,⟨Z1890,Z6821,Z1890,Z1890⟩,⟨Z2667,(R Z7413 u92 92),Z2667,Z2667⟩⟩,⟨⟨Z372,Z3795,Z372,Z372⟩,⟨Z1213,(R (R Z5079 u14 14) u78 78),Z1213,Z1213⟩,⟨Z2095,Z6975,Z2095,Z2095⟩,⟨(R u87 Z2828 87),(R Z7569 u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z579,Z4102,Z579,Z579⟩,⟨Z1352,Z5199,Z1352,Z1352⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7198,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z2992,Z7682,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3384,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z936,Z4654,Z936,Z936⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2525 49),(R Z7340 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3639,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1128,(R (R Z4920 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1997,(R Z6901 u16 16),Z1997,Z1997⟩,⟨(R u113 Z2712 113),Z7436,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z393,Z3830,Z393,Z393⟩,⟨(R u87 Z1229 87),(R (R Z5100 u14 14) u78 78),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2177,(R Z7004 u30 30),Z2177,Z2177⟩,⟨Z2859,(R Z7597 u30 30),Z2859,Z2859⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4156 u14 14) u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u27 Z1415 27),Z5494,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u109 Z2319 109),(R (R Z7237 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u124 (R Z3103 u92 92) 124) u128 128),Z7724,(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3463,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1000,(R (R Z4751 u14 14) u78 78),Z1000,Z1000⟩,⟨(R u107 Z1815 107),(R Z6732 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2557 113),(R (R Z7360 u16 16) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3684,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1144,Z4985,Z1144,Z1144⟩,⟨Z2048,(R Z6925 u16 16),Z2048,Z2048⟩,⟨Z2762,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z440 65),Z3878,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1245,(R (R Z5153 u14 14) u78 78),Z1245,Z1245⟩,⟨(R u43 Z2222 43),(R Z7055 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2887 u128 128),Z7639,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z749 u16 16),Z4196,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R u29 Z1489 29) u30 30),Z5956,(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u109 Z2356 109),Z7283,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7759 u92 92),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z165,Z3519,Z165,Z165⟩,⟨Z1027,Z4795,Z1027,Z1027⟩,⟨Z1866,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1866,Z1866⟩,⟨Z2626,(R Z7389 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R u87 Z340 87),Z3737,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1187 87),Z5053,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2064,Z6947,Z2064,Z2064⟩,⟨Z2795,Z7507,Z2795,Z2795⟩⟩,⟨⟨(R Z506 u78 78),Z4012,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1315,(R (R Z5172 u14 14) u78 78),Z1315,Z1315⟩,⟨(R u107 Z2241 107),(R Z7176 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2971,(R (R (R Z7659 u30 30) u64 64) u128 128),Z2971,Z2971⟩⟩,⟨⟨Z813,Z4306,Z813,Z813⟩,⟨(R u27 Z1578 27),Z6308,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7304 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3211,Z7804,Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3237,(R (R Z7822 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R Z824 u78 78),Z4356,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u29 Z1588 29),Z6334,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨Z2483,(R Z7309 u16 16),Z2483,Z2483⟩⟩,⟨⟨Z175,Z3546,Z175,Z175⟩,⟨(R Z1037 u92 92),Z4859,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1876,Z6788,Z1876,Z1876⟩,⟨Z2651,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2651,Z2651⟩⟩,⟨⟨Z348,Z3758,Z348,Z348⟩,⟨(R u87 Z1192 87),(R (R Z5064 u14 14) u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2069,(R Z6962 u30 30),Z2069,Z2069⟩,⟨(R Z2813 u23 23),(R Z7526 u92 92),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z512,Z4044,Z512,Z512⟩,⟨Z1323,(R (R Z5178 u14 14) u78 78),Z1323,Z1323⟩,⟨(R u43 Z2249 43),(R Z7181 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2978,(R (R Z7666 u64 64) u128 128),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,Z4596,Z907,Z907⟩,⟨Z1654,Z6502,Z1654,Z1654⟩,⟨(R u113 Z2513 113),(R Z7328 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z194,Z3614,Z194,Z194⟩,⟨Z1102,(R (R Z4905 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u109 Z1936 109),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u124 Z2672 124),(R (R Z7422 u64 64) u128 128),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z382,Z3813,Z382,Z382⟩,⟨Z1218,(R (R Z5084 u14 14) u78 78),Z1218,Z1218⟩,⟨Z2100,(R Z6982 u92 92),Z2100,Z2100⟩,⟨Z2834,Z7576,Z2834,Z2834⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4122 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1357 u92 92),Z5309,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2307 45),Z7216,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7688 u30 30) u92 92),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3413,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,Z4708,Z989,Z989⟩,⟨Z1755,(R (R Z6628 u64 64) u128 128),Z1755,Z1755⟩,⟨(R u49 Z2530 49),(R Z7345 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z263,Z3654,Z263,Z263⟩,⟨Z1133,Z4935,Z1133,Z1133⟩,⟨Z2018,Z6913,Z2018,Z2018⟩,⟨(R u113 Z2720 113),(R Z7445 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z398,Z3847,Z398,Z398⟩,⟨(R u87 Z1234 87),(R (R Z5120 u14 14) u78 78),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2202,(R (R Z7015 u64 64) u128 128),Z2202,Z2202⟩,⟨(R Z2866 u64 64),(R (R (R Z7604 u30 30) u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4164 u14 14) u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1424,(R Z5763 u102 102),Z1424,Z1424⟩,⟨(R u109 Z2325 109),(R (R Z7247 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3117 45),(R (R Z7734 u30 30) u92 92),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3489,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1005,(R (R Z4759 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1833,(R Z6765 u16 16),Z1833,Z1833⟩,⟨(R u49 Z2587 49),(R (R Z7366 u16 16) u30 30),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3710,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1176 87),(R Z5030 u102 102),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2053,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2053,Z2053⟩,⟨Z2775,(R (R Z7482 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R Z480 u14 14),Z3883,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u29 (R u27 Z1255 27) 29),(R (R Z5159 u14 14) u78 78),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R u107 Z2227 107),(R Z7073 u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u49 Z2902 49),(R Z7644 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z758,(R Z4224 u102 102),Z758,Z758⟩,⟨Z1560,(R Z6068 u30 30),Z1560,Z1560⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7292 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3191,(R (R (R Z7765 u64 64) u92 92) u128 128),Z3191,Z3191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3260 u128 128),(R (R Z7836 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z828,Z4450,Z828,Z828⟩,⟨Z1608,(R (R Z6346 u64 64) u128 128),Z1608,Z1608⟩,⟨(R u49 Z2490 49),(R Z7315 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z181,Z3570,Z181,Z181⟩,⟨Z1042,Z4870,Z1042,Z1042⟩,⟨Z1882,Z6801,Z1882,Z1882⟩,⟨(R u124 Z2659 124),(R Z7401 u92 92),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z357,Z3762,Z357,Z357⟩,⟨(R u87 Z1196 87),(R (R Z5068 u14 14) u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2082,Z6967,Z2082,Z2082⟩,⟨Z2818,(R (R Z7545 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u107 Z542 107),Z4056,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1339,(R (R Z5183 u14 14) u78 78),Z1339,Z1339⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7186 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z2985 124),Z7673,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3359,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z922,Z4608,Z922,Z922⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z6530 u64 64) u128 128),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2517 113),(R (R Z7333 u16 16) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3618,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1111,(R (R Z4912 u14 14) u78 78),Z1111,Z1111⟩,⟨Z1956,Z6863,Z1956,Z1956⟩,⟨Z2681,Z7426,Z2681,Z2681⟩⟩,⟨⟨Z386,Z3820,Z386,Z386⟩,⟨(R Z1222 u23 23),(R (R Z5092 u14 14) u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6991 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2844,Z7584,Z2844,Z2844⟩⟩,⟨⟨Z596,(R (R Z4130 u14 14) u78 78),Z596,Z596⟩,⟨(R u27 Z1363 27),Z5384,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u45 Z2311 45),Z7227,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3042 107),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3433,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z993,(R (R Z4733 u14 14) u78 78),Z993,Z993⟩,⟨(R Z1779 u102 102),Z6719,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2550 113),(R Z7351 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3671,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1137,Z4946,Z1137,Z1137⟩,⟨Z2029,(R Z6918 u16 16),Z2029,Z2029⟩,⟨Z2734,(R Z7451 u92 92),Z2734,Z2734⟩⟩,⟨⟨Z403,Z3866,Z403,Z403⟩,⟨Z1238,(R (R Z5125 u14 14) u78 78),Z1238,Z1238⟩,⟨Z2206,(R (R Z7026 u64 64) u128 128),Z2206,Z2206⟩,⟨Z2872,Z7623,Z2872,Z2872⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4172 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1439 u60 60),Z5797,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2329,(R Z7253 u92 92),Z2329,Z2329⟩,⟨(R u109 Z3139 109),(R Z7742 u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z141,Z3496,Z141,Z141⟩,⟨Z1009,(R (R Z4763 u14 14) u78 78),Z1009,Z1009⟩,⟨Z1850,(R (R Z6769 u16 16) u92 92),Z1850,Z1850⟩,⟨(R u113 Z2603 113),(R Z7375 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3716,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1180 87),Z5037,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2057,(R Z6936 u92 92),Z2057,Z2057⟩,⟨(R Z2783 u102 102),Z7489,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z488,Z3976,Z488,Z488⟩,⟨(R Z1304 u91 91),(R (R Z5164 u14 14) u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2233 107),(R (R Z7117 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2937 113),(R Z7649 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z775,Z4240,Z775,Z775⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z6248 u16 16),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7296 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3203,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3317,Z7843,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4468,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1630,(R Z6456 u92 92),Z1630,Z1630⟩,⟨(R u49 Z2505 49),(R Z7320 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z186,Z3579,Z186,Z186⟩,⟨Z1078,(R Z4878 u102 102),Z1078,Z1078⟩,⟨Z1887,Z6814,Z1887,Z1887⟩,⟨(R u124 Z2663 124),(R (R Z7410 u64 64) u128 128),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z365,Z3769,Z365,Z365⟩,⟨(R u87 Z1200 87),(R (R Z5073 u14 14) u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2092,(R Z6972 u92 92),Z2092,Z2092⟩,⟨(R u87 Z2822 87),(R (R Z7565 u64 64) u128 128),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u107 Z556 107),Z4084,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1343,(R (R Z5189 u14 14) u78 78),Z1343,Z1343⟩,⟨(R u107 Z2275 107),Z7191,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2989,Z7678,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3378,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z932,(R Z4636 u102 102),Z932,Z932⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6562 u92 92),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2522,(R Z7337 u16 16),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z231 65),Z3633,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1125,(R (R Z4916 u14 14) u78 78),Z1125,Z1125⟩,⟨Z1965,(R (R Z6880 u64 64) u128 128),Z1965,Z1965⟩,⟨(R u49 Z2699 49),Z7432,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z390,Z3826,Z390,Z390⟩,⟨(R Z1226 u23 23),(R (R Z5096 u14 14) u78 78),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2155,(R Z6999 u92 92),Z2155,Z2155⟩,⟨Z2852,(R Z7593 u92 92),Z2852,Z2852⟩⟩,⟨⟨Z609,(R (R Z4150 u14 14) u78 78),Z609,Z609⟩,⟨(R u27 Z1383 27),(R Z5393 u102 102),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u109 Z2315 109),Z7233,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),Z7719,(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3439,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z997,Z4745,Z997,Z997⟩,⟨Z1784,Z6726,Z1784,Z1784⟩,⟨(R u113 Z2554 113),(R (R Z7356 u16 16) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3680,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1141,Z4961,Z1141,Z1141⟩,⟨Z2044,(R (R Z6922 u16 16) u92 92),Z2044,Z2044⟩,⟨Z2754,(R Z7455 u30 30),Z2754,Z2754⟩⟩,⟨⟨(R u1 Z414 1),Z3875,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1242,(R (R Z5150 u14 14) u78 78),Z1242,Z1242⟩,⟨(R u43 Z2216 43),(R Z7037 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2879,(R Z7634 u30 30),Z2879,Z2879⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4184 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1480 29),(R Z5819 u102 102),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2334 45),(R (R Z7271 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3158,(R (R (R Z7753 u64 64) u92 92) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z161,Z3505,Z161,Z161⟩,⟨Z1021,Z4789,Z1021,Z1021⟩,⟨Z1859,(R Z6774 u16 16),Z1859,Z1859⟩,⟨(R u113 Z2614 113),(R Z7385 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3722,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1184 87),Z5047,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2061,Z6944,Z2061,Z2061⟩,⟨Z2787,(R Z7503 u30 30),Z2787,Z2787⟩⟩,⟨⟨Z500,Z3988,Z500,Z500⟩,⟨Z1309,(R (R (R Z5168 u14 14) u78 78) u102 102),Z1309,Z1309⟩,⟨(R u107 Z2238 107),(R Z7173 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2965,(R Z7654 u30 30),Z2965,Z2965⟩⟩,⟨⟨Z810,Z4274,Z810,Z810⟩,⟨(R u29 (R u27 Z1573 27) 29),Z6302,(R u29 (R u27 Z1573 27) 29),(R u29 (R u27 Z1573 27) 29)⟩,⟨(R Z2456 u64 64),(R Z7301 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3207 u128 128),(R (R (R Z7795 u30 30) u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3326,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4576,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z6490 u64 64) u128 128),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2509 113),(R Z7324 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z190,Z3591,Z190,Z190⟩,⟨Z1096,Z4885,Z1096,Z1096⟩,⟨(R u45 Z1892 45),Z6824,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2668 124),(R Z7414 u30 30),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z378 u16 16),Z3797,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1214,(R (R (R Z5080 u14 14) u78 78) u102 102),Z1214,Z1214⟩,⟨(R Z2096 u102 102),Z6977,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R u87 Z2829 87),Z7570,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z586 u16 16),Z4106,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1353,Z5221,Z1353,Z1353⟩,⟨(R u45 Z2299 45),Z7200,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2997,Z7683,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3385,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z959 u23 23),Z4656,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2526 49),(R Z7341 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3641,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1129,Z4922,Z1129,Z1129⟩,⟨Z2006,Z6904,Z2006,Z2006⟩,⟨(R u113 Z2713 113),Z7440,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z394,Z3831,Z394,Z394⟩,⟨(R u87 Z1230 87),(R (R Z5101 u14 14) u78 78),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2178,(R Z7005 u30 30),Z2178,Z2178⟩,⟨(R Z2861 u64 64),(R Z7598 u30 30),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z615 u92 92),(R (R (R Z4158 u14 14) u78 78) u102 102),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u27 Z1416 27),(R Z5617 u102 102),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u109 Z2320 109),(R Z7238 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u124 (R Z3104 u92 92) 124) u128 128),Z7727,(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3464,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1001,(R (R Z4752 u14 14) u78 78),Z1001,Z1001⟩,⟨(R u107 Z1818 107),(R (R Z6747 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2558 113),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3688,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1145,Z5022,Z1145,Z1145⟩,⟨Z2049,(R Z6926 u16 16),Z2049,Z2049⟩,⟨Z2764,Z7464,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z446 65),Z3879,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1246,(R (R Z5155 u14 14) u78 78),Z1246,Z1246⟩,⟨(R u43 Z2223 43),(R Z7056 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2888 u128 128),Z7640,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z750,Z4202,Z750,Z750⟩,⟨(R (R u29 Z1490 29) u30 30),(R (R Z6026 u64 64) u128 128),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u109 Z2358 109),Z7284,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7760 u92 92),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z166,Z3521,Z166,Z166⟩,⟨Z1028,Z4804,Z1028,Z1028⟩,⟨Z1869,Z6779,Z1869,Z1869⟩,⟨Z2628,(R Z7390 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z341,Z3738,Z341,Z341⟩,⟨(R u87 Z1188 87),(R (R Z5057 u14 14) u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2065,Z6954,Z2065,Z2065⟩,⟨(R Z2809 u23 23),(R (R Z7511 u64 64) u128 128),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z507 u78 78),Z4016,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1316,(R (R Z5173 u14 14) u78 78),Z1316,Z1316⟩,⟨(R u43 Z2243 43),(R Z7177 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2972 u60 60),Z7660,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z820,Z4312,Z820,Z820⟩,⟨(R u27 Z1579 27),(R Z6310 u92 92),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7305 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3232 u64 64),(R (R Z7807 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3250,(R (R Z7829 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R Z825 u78 78),Z4364,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u27 Z1591 27),Z6336,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R Z2484 u128 128),(R (R Z7310 u16 16) u92 92),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z176,Z3547,Z176,Z176⟩,⟨Z1038,Z4864,Z1038,Z1038⟩,⟨Z1877,(R (R Z6792 u64 64) u128 128),Z1877,Z1877⟩,⟨(R Z2652 u60 60),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z353,Z3759,Z353,Z353⟩,⟨(R u87 Z1193 87),(R (R (R Z5065 u14 14) u78 78) u102 102),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2072,Z6963,Z2072,Z2072⟩,⟨Z2815,(R (R (R Z7530 u64 64) u92 92) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u43 Z519 43),Z4048,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1327,(R (R Z5179 u14 14) u78 78),Z1327,Z1327⟩,⟨(R u43 Z2251 43),(R Z7183 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2979,Z7667,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3352,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z908,Z4600,Z908,Z908⟩,⟨Z1665,Z6520,Z1665,Z1665⟩,⟨(R u113 Z2514 113),(R Z7330 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3615,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1105,(R (R Z4906 u14 14) u78 78),Z1105,Z1105⟩,⟨(R Z1939 u102 102),(R (R (R Z6855 u30 30) u64 64) u128 128),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2673,Z7423,Z2673,Z2673⟩⟩,⟨⟨Z383,Z3816,Z383,Z383⟩,⟨Z1219,(R (R Z5086 u14 14) u78 78),Z1219,Z1219⟩,⟨(R Z2101 u102 102),Z6984,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2840,(R (R Z7577 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4124 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1359 u92 92),Z5378,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2308 45),(R Z7217 u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7689 u92 92),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3417,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z990,Z4716,Z990,Z990⟩,⟨Z1756,(R Z6715 u16 16),Z1756,Z1756⟩,⟨(R u49 Z2531 49),(R Z7347 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z266,Z3656,Z266,Z266⟩,⟨Z1134,Z4939,Z1134,Z1134⟩,⟨Z2020,Z6915,Z2020,Z2020⟩,⟨(R u113 Z2725 113),(R Z7447 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z399,Z3848,Z399,Z399⟩,⟨(R u87 Z1235 87),(R (R Z5121 u14 14) u78 78),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2203,Z7016,Z2203,Z2203⟩,⟨Z2867,(R (R Z7611 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4166 u14 14) u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1425,(R Z5789 u102 102),Z1425,Z1425⟩,⟨(R u109 Z2326 109),(R (R Z7248 u30 30) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7737 u30 30) u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3491,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1006,(R (R (R Z4760 u14 14) u78 78) u102 102),Z1006,Z1006⟩,⟨Z1837,(R Z6766 u16 16),Z1837,Z1837⟩,⟨(R u49 Z2588 49),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3712,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1177 87),(R Z5031 u102 102),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2054,Z6933,Z2054,Z2054⟩,⟨Z2778,Z7484,Z2778,Z2778⟩⟩,⟨⟨(R Z481 u14 14),Z3884,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1290,(R (R Z5160 u14 14) u78 78),Z1290,Z1290⟩,⟨(R u107 Z2228 107),(R (R Z7081 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2916,(R Z7646 u92 92),Z2916,Z2916⟩⟩,⟨⟨Z772,Z4232,Z772,Z772⟩,⟨Z1563,(R (R Z6098 u64 64) u128 128),Z1563,Z1563⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7293 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3193,(R (R (R Z7768 u64 64) u92 92) u128 128),Z3193,Z3193⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3261 u128 128),Z7837,(R u65 Z21 65)⟩,⟨(R Z829 u78 78),Z4452,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u87 Z1618 87),Z6378,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2491 49),(R Z7316 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z182,Z3572,Z182,Z182⟩,⟨(R Z1065 u23 23),Z4871,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1884,(R (R Z6805 u64 64) u128 128),Z1884,Z1884⟩,⟨Z2660,(R Z7402 u30 30),Z2660,Z2660⟩⟩,⟨⟨Z359,Z3763,Z359,Z359⟩,⟨(R u87 Z1197 87),(R (R Z5069 u14 14) u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2083,Z6969,Z2083,Z2083⟩,⟨Z2819,(R (R Z7556 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u107 Z545 107),Z4058,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1340,(R (R Z5185 u14 14) u78 78),Z1340,Z1340⟩,⟨(R u107 Z2272 107),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 Z2986 124),Z7674,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3372,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z924,Z4616,Z924,Z924⟩,⟨(R Z1675 u128 128),(R Z6538 u92 92),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2518 113),(R (R Z7334 u16 16) u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3619,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1114,(R (R (R Z4913 u14 14) u78 78) u102 102),Z1114,Z1114⟩,⟨Z1959,(R (R Z6868 u64 64) u128 128),Z1959,Z1959⟩,⟨(R u49 Z2682 49),Z7428,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z387,Z3821,Z387,Z387⟩,⟨(R Z1223 u23 23),(R (R Z5093 u14 14) u78 78),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6992 u30 30) u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2846,Z7586,Z2846,Z2846⟩⟩,⟨⟨Z602,(R (R Z4132 u14 14) u78 78),Z602,Z602⟩,⟨(R u27 Z1365 27),Z5385,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u45 Z2312 45),(R Z7228 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3080 124),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3434,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z994,Z4742,Z994,Z994⟩,⟨(R Z1780 u102 102),(R Z6722 u30 30),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2551 113),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3672,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1138,Z4947,Z1138,Z1138⟩,⟨Z2032,(R Z6919 u16 16),Z2032,Z2032⟩,⟨Z2748,(R (R (R Z7452 u64 64) u92 92) u128 128),Z2748,Z2748⟩⟩,⟨⟨Z404,Z3868,Z404,Z404⟩,⟨Z1239,(R (R Z5126 u14 14) u78 78),Z1239,Z1239⟩,⟨(R u43 Z2212 43),(R (R Z7030 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2873,Z7628,Z2873,Z2873⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4174 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u29 Z1477 29),Z5798,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2330 45),(R Z7255 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3143 109),(R Z7744 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z158,Z3498,Z158,Z158⟩,⟨Z1016,(R (R Z4764 u14 14) u78 78),Z1016,Z1016⟩,⟨Z1853,(R (R Z6770 u16 16) u30 30),Z1853,Z1853⟩,⟨(R u113 Z2604 113),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z330,Z3718,Z330,Z330⟩,⟨(R u87 Z1181 87),Z5038,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2058,(R Z6937 u30 30),Z2058,Z2058⟩,⟨(R Z2784 u102 102),(R Z7492 u30 30),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z489,(R (R Z3978 u14 14) u78 78),Z489,Z489⟩,⟨(R Z1305 u93 93),(R (R (R Z5165 u14 14) u78 78) u102 102),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u107 Z2234 107),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2942,(R Z7650 u92 92),Z2942,Z2942⟩⟩,⟨⟨Z776,Z4248,Z776,Z776⟩,⟨(R (R Z1570 u78 78) u93 93),(R Z6270 u16 16),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7297 u16 16) u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3204,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3320,(R (R Z7845 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4556,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z6460 u30 30),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2506 113),(R Z7321 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z187,Z3581,Z187,Z187⟩,⟨(R u87 Z1084 87),(R Z4879 u102 102),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1888,(R Z6819 u92 92),Z1888,Z1888⟩,⟨Z2664,Z7411,Z2664,Z2664⟩⟩,⟨⟨Z366,Z3793,Z366,Z366⟩,⟨Z1201,(R (R Z5075 u14 14) u78 78),Z1201,Z1201⟩,⟨Z2093,(R Z6973 u30 30),Z2093,Z2093⟩,⟨(R u87 Z2823 87),Z7567,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z559 u91 91),Z4088,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1350,(R (R Z5192 u14 14) u78 78),Z1350,Z1350⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7192 u92 92),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z2990,Z7679,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3380,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z933,(R Z4644 u102 102),Z933,Z933⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2523 49),(R Z7338 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3635,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1126,(R (R Z4917 u14 14) u78 78),Z1126,Z1126⟩,⟨Z1967,(R (R Z6883 u64 64) u128 128),Z1967,Z1967⟩,⟨(R u49 Z2700 49),(R (R Z7433 u64 64) u128 128),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z391,Z3827,Z391,Z391⟩,⟨Z1227,(R (R Z5097 u14 14) u78 78),Z1227,Z1227⟩,⟨Z2175,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2175,Z2175⟩,⟨Z2853,(R Z7595 u92 92),Z2853,Z2853⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4152 u14 14) u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u27 Z1385 27),(R Z5435 u102 102),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u109 Z2316 109),Z7234,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R Z7722 u64 64) u128 128),(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3460,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z998,Z4746,Z998,Z998⟩,⟨(R u43 Z1789 43),Z6727,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2555 113),(R (R Z7357 u16 16) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3682,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1142,Z4965,Z1142,Z1142⟩,⟨Z2046,(R (R Z6923 u16 16) u30 30),Z2046,Z2046⟩,⟨Z2756,(R Z7456 u30 30),Z2756,Z2756⟩⟩,⟨⟨(R u65 Z434 65),Z3876,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1243,(R (R Z5151 u14 14) u78 78),Z1243,Z1243⟩,⟨(R u43 Z2218 43),(R Z7053 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2882,Z7635,Z2882,Z2882⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4186 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R u29 Z1487 29) u30 30),(R Z5828 u102 102),(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R u45 Z2335 45),Z7272,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3179 u64 64),(R Z7755 u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z162,Z3506,Z162,Z162⟩,⟨Z1022,(R Z4791 u102 102),Z1022,Z1022⟩,⟨Z1862,(R Z6775 u16 16),Z1862,Z1862⟩,⟨(R u113 Z2616 113),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z335,Z3733,Z335,Z335⟩,⟨(R u87 Z1185 87),Z5049,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2062,(R (R Z6945 u64 64) u128 128),Z2062,Z2062⟩,⟨Z2789,Z7504,Z2789,Z2789⟩⟩,⟨⟨Z501,Z3992,Z501,Z501⟩,⟨Z1310,(R (R (R Z5170 u14 14) u78 78) u102 102),Z1310,Z1310⟩,⟨(R u107 Z2239 107),(R Z7174 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2968 u60 60),(R Z7655 u30 30),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z811,Z4280,Z811,Z811⟩,⟨(R u29 Z1575 29),Z6304,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R Z2457 u16 16),(R Z7302 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3208 u128 128),(R (R (R Z7796 u30 30) u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3327,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z883,Z4584,Z883,Z883⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z6492 u64 64) u128 128),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),(R Z7325 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z191,Z3595,Z191,Z191⟩,⟨Z1098,Z4894,Z1098,Z1098⟩,⟨(R u45 Z1899 45),(R (R Z6828 u64 64) u128 128),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u124 Z2669 124),Z7415,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z379 u16 16),Z3799,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1215,(R (R Z5081 u14 14) u78 78),Z1215,Z1215⟩,⟨(R Z2097 u102 102),Z6978,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2830,Z7571,Z2830,Z2830⟩⟩,⟨⟨(R Z587 u16 16),Z4108,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1354 u92 92),Z5272,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2300 45),(R (R Z7201 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2999,(R (R Z7684 u64 64) u128 128),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3388,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z968 87),Z4680,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1731,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1731,Z1731⟩,⟨(R u49 Z2527 49),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z244,Z3651,Z244,Z244⟩,⟨Z1130,Z4930,Z1130,Z1130⟩,⟨Z2012,Z6905,Z2012,Z2012⟩,⟨(R u113 Z2714 113),Z7442,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z395,Z3833,Z395,Z395⟩,⟨(R u87 Z1231 87),(R (R Z5117 u14 14) u78 78),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2195,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2195,Z2195⟩,⟨Z2863,(R Z7599 u30 30),Z2863,Z2863⟩⟩,⟨⟨(R Z616 u92 92),(R (R (R Z4160 u14 14) u78 78) u102 102),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u27 Z1418 27),(R Z5626 u102 102),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2322 109),Z7240,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3105,Z7728,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3465,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1002,(R (R Z4753 u14 14) u78 78),Z1002,Z1002⟩,⟨(R u107 Z1819 107),(R Z6748 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2575,(R (R Z7363 u16 16) u30 30),Z2575,Z2575⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3691,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1146,Z5023,Z1146,Z1146⟩,⟨Z2050,(R Z6927 u16 16),Z2050,Z2050⟩,⟨Z2769,(R (R Z7467 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨Z455,Z3880,Z455,Z455⟩,⟨Z1247,(R (R Z5156 u14 14) u78 78),Z1247,Z1247⟩,⟨(R u43 Z2224 43),(R (R Z7058 u16 16) u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2890 u128 128),Z7641,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z752,Z4204,Z752,Z752⟩,⟨(R u29 Z1492 29),Z6032,(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u109 Z2361 109),Z7287,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3183 u30 30),(R (R (R Z7762 u64 64) u92 92) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨Z167,Z3524,Z167,Z167⟩,⟨Z1031,(R Z4805 u102 102),Z1031,Z1031⟩,⟨Z1870,Z6781,Z1870,Z1870⟩,⟨Z2647,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨(R u87 Z342 87),Z3739,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1189 87),(R (R Z5058 u14 14) u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2066,Z6959,Z2066,Z2066⟩,⟨(R Z2810 u23 23),(R Z7512 u92 92),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4020 u102 102),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1317,(R (R Z5174 u14 14) u78 78),Z1317,Z1317⟩,⟨(R u43 Z2244 43),(R (R Z7178 u16 16) u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z2973 124),Z7662,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z821,Z4318,Z821,Z821⟩,⟨Z1582,(R Z6312 u92 92),Z1582,Z1582⟩,⟨Z2476,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2476,Z2476⟩,⟨(R Z3234 u64 64),(R (R Z7811 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3252,Z7833,(R u1 Z18 1)⟩,⟨(R Z826 u78 78),Z4430,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u87 Z1606 87),Z6342,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R Z2485 u128 128),(R (R Z7311 u16 16) u30 30),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z177,Z3550,Z177,Z177⟩,⟨(R Z1040 u92 92),(R Z4868 u102 102),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1879,Z6794,Z1879,Z1879⟩,⟨(R Z2653 u60 60),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z354,Z3760,Z354,Z354⟩,⟨(R u87 Z1194 87),(R (R Z5066 u14 14) u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2080,Z6964,Z2080,Z2080⟩,⟨Z2816,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R Z4050 u14 14) u78 78),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R Z1330 u30 30),(R (R Z5181 u14 14) u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2269 107),(R Z7184 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z2983 124),Z7669,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨Z35,Z3353,Z35,Z35⟩,⟨Z920,Z4602,Z920,Z920⟩,⟨(R Z1672 u92 92),Z6526,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2515 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3616,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1107,(R (R Z4908 u14 14) u78 78),Z1107,Z1107⟩,⟨Z1950,Z6856,Z1950,Z1950⟩,⟨(R u124 Z2674 124),(R Z7424 u92 92),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z384,Z3817,Z384,Z384⟩,⟨Z1220,(R (R Z5087 u14 14) u78 78),Z1220,Z1220⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6988,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2841,(R Z7578 u92 92),Z2841,Z2841⟩⟩,⟨⟨Z592,(R (R Z4126 u14 14) u78 78),Z592,Z592⟩,⟨(R u27 Z1361 27),(R Z5382 u102 102),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u45 Z2309 45),Z7223,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7693 u92 92),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3418,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z991,Z4720,Z991,Z991⟩,⟨Z1771,Z6717,Z1771,Z1771⟩,⟨(R u49 Z2532 49),(R Z7348 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z268 u14 14),Z3658,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1135,Z4942,Z1135,Z1135⟩,⟨Z2021,(R (R Z6916 u64 64) u128 128),Z2021,Z2021⟩,⟨(R u113 Z2726 113),(R Z7448 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z400,Z3854,Z400,Z400⟩,⟨(R u87 Z1236 87),(R (R Z5122 u14 14) u78 78),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2204,Z7018,Z2204,Z2204⟩,⟨Z2869,Z7614,Z2869,Z2869⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4168 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1427,(R Z5791 u102 102),Z1427,Z1427⟩,⟨(R u109 Z2327 109),(R Z7249 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3134 109),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3493,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1007,(R (R Z4761 u14 14) u78 78),Z1007,Z1007⟩,⟨Z1840,(R Z6767 u16 16),Z1840,Z1840⟩,⟨(R u49 Z2591 49),(R Z7371 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z326 u23 23),Z3713,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u87 Z1178 87),(R Z5032 u102 102),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2055,Z6934,Z2055,Z2055⟩,⟨(R Z2781 u102 102),(R (R Z7485 u64 64) u128 128),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z483,Z3885,Z483,Z483⟩,⟨(R (R Z1301 u91 91) u93 93),(R (R Z5161 u14 14) u78 78),(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨(R u107 Z2229 107),(R Z7098 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2928 113),(R Z7647 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z773,Z4234,Z773,Z773⟩,⟨(R (R Z1566 u78 78) u93 93),(R Z6234 u16 16),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7294 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3201,(R Z7770 u30 30),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3262 u128 128),(R (R Z7839 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4464,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1621 u91 91) u93 93),(R Z6416 u30 30),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u49 Z2495 49),(R Z7318 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z184,Z3574,Z184,Z184⟩,⟨(R u87 Z1071 87),Z4872,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1885,Z6806,Z1885,Z1885⟩,⟨Z2661,Z7405,Z2661,Z2661⟩⟩,⟨⟨Z360,Z3764,Z360,Z360⟩,⟨(R u87 Z1198 87),(R (R Z5071 u14 14) u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2084,(R (R Z6970 u64 64) u128 128),Z2084,Z2084⟩,⟨(R u87 Z2820 87),(R (R Z7560 u64 64) u128 128),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u107 Z547 107),Z4060,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1341,(R (R Z5186 u14 14) u78 78),Z1341,Z1341⟩,⟨(R u107 Z2273 107),Z7189,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z2987 124),Z7675,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3373,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z930,Z4620,Z930,Z930⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z6546 u92 92),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2520 113),(R Z7335 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3620,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1123,(R (R Z4914 u14 14) u78 78),Z1123,Z1123⟩,⟨Z1962,(R (R Z6873 u64 64) u128 128),Z1962,Z1962⟩,⟨(R u49 Z2688 49),Z7429,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z388,Z3823,Z388,Z388⟩,⟨(R Z1224 u23 23),(R (R (R Z5094 u14 14) u78 78) u102 102),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6994 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2847,(R (R Z7587 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z604,(R (R Z4138 u14 14) u78 78),Z604,Z604⟩,⟨(R u27 Z1369 27),Z5389,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u109 Z2313 109),(R Z7229 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3092 124),Z7708,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3436,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z995,(R Z4743 u102 102),Z995,Z995⟩,⟨Z1781,Z6723,Z1781,Z1781⟩,⟨(R u113 Z2552 113),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z276,Z3675,Z276,Z276⟩,⟨Z1139,(R Z4958 u102 102),Z1139,Z1139⟩,⟨Z2038,(R Z6920 u16 16),Z2038,Z2038⟩,⟨Z2749,(R Z7453 u30 30),Z2749,Z2749⟩⟩,⟨⟨Z405,Z3873,Z405,Z405⟩,⟨Z1240,(R (R Z5148 u14 14) u78 78),Z1240,Z1240⟩,⟨(R u43 Z2213 43),Z7032,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2876,(R (R Z7629 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4176 u14 14) u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u29 Z1478 29),Z5807,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2331 45),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3145 109),(R Z7746 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z159,Z3500,Z159,Z159⟩,⟨Z1018,(R (R Z4766 u14 14) u78 78),Z1018,Z1018⟩,⟨Z1856,(R Z6772 u16 16),Z1856,Z1856⟩,⟨(R u113 Z2605 113),(R Z7379 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z331,Z3719,Z331,Z331⟩,⟨(R u87 Z1182 87),Z5040,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2059,Z6938,Z2059,Z2059⟩,⟨(R Z2785 u102 102),Z7497,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z495,(R (R Z3980 u14 14) u78 78),Z495,Z495⟩,⟨(R (R Z1306 u91 91) u93 93),(R (R (R Z5166 u14 14) u78 78) u102 102),(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u107 Z2236 107),(R (R Z7162 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2946,(R (R (R Z7651 u64 64) u92 92) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z808,Z4252,Z808,Z808⟩,⟨(R Z1571 u78 78),(R Z6272 u16 16),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7298 u16 16) u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3205 u128 128),(R (R (R Z7790 u30 30) u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3322,(R (R Z7850 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4568,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1647 u30 30) u64 64),Z6462,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2507 113),(R (R Z7322 u16 16) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z188,Z3585,Z188,Z188⟩,⟨(R Z1093 u93 93),(R Z4882 u102 102),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1889,(R Z6820 u30 30),Z1889,Z1889⟩,⟨(R u124 Z2665 124),Z7412,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z369,Z3794,Z369,Z369⟩,⟨Z1212,(R (R Z5078 u14 14) u78 78),Z1212,Z1212⟩,⟨Z2094,Z6974,Z2094,Z2094⟩,⟨Z2827,(R Z7568 u92 92),Z2827,Z2827⟩⟩,⟨⟨Z565,Z4100,Z565,Z565⟩,⟨Z1351,Z5195,Z1351,Z1351⟩,⟨(R u107 Z2277 107),Z7194,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2991,(R (R Z7681 u64 64) u128 128),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3382,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z934,(R Z4648 u102 102),Z934,Z934⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2524 49),(R Z7339 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3637,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1127,(R (R Z4919 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1996,(R (R Z6900 u64 64) u128 128),Z1996,Z1996⟩,⟨(R u113 Z2708 113),(R Z7434 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z392,Z3829,Z392,Z392⟩,⟨(R u87 Z1228 87),(R (R Z5098 u14 14) u78 78),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2176,(R Z7002 u30 30),Z2176,Z2176⟩,⟨Z2856,(R (R (R Z7596 u64 64) u92 92) u128 128),Z2856,Z2856⟩⟩,⟨⟨Z613,(R (R Z4154 u14 14) u78 78),Z613,Z613⟩,⟨(R u27 Z1414 27),Z5441,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 Z2317 109),Z7235,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R Z3102 u92 92) 124),Z7723,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3462,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z999,Z4747,Z999,Z999⟩,⟨Z1807,(R (R Z6730 u64 64) u128 128),Z1807,Z1807⟩,⟨(R u113 Z2556 113),(R (R Z7358 u16 16) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3683,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1143,Z4982,Z1143,Z1143⟩,⟨Z2047,(R Z6924 u16 16),Z2047,Z2047⟩,⟨Z2757,(R Z7457 u30 30),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z437 65),Z3877,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1244,(R (R Z5152 u14 14) u78 78),Z1244,Z1244⟩,⟨(R u43 Z2221 43),(R Z7054 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2885,Z7638,Z2885,Z2885⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4188 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R u29 Z1488 29) u30 30),Z5843,(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R u45 Z2337 45),(R (R Z7282 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R (R Z7758 u64 64) u92 92) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z164,Z3517,Z164,Z164⟩,⟨Z1025,Z4793,Z1025,Z1025⟩,⟨Z1863,(R Z6777 u16 16),Z1863,Z1863⟩,⟨(R u113 Z2617 113),(R Z7388 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3735,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1186 87),Z5052,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2063,Z6946,Z2063,Z2063⟩,⟨Z2792,Z7506,Z2792,Z2792⟩⟩,⟨⟨Z505,Z4000,Z505,Z505⟩,⟨Z1311,(R (R (R Z5171 u14 14) u78 78) u102 102),Z1311,Z1311⟩,⟨(R u107 Z2240 107),(R Z7175 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2970 u60 60),(R Z7656 u30 30),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z812,Z4296,Z812,Z812⟩,⟨(R u29 Z1576 29),Z6306,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7303 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3210 u128 128),(R (R Z7802 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3328,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z904,Z4588,Z904,Z904⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z6494 u92 92),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2511 113),(R Z7326 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z192,Z3596,Z192,Z192⟩,⟨Z1099,Z4899,Z1099,Z1099⟩,⟨(R u109 Z1930 109),(R Z6840 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2670,Z7419,Z2670,Z2670⟩⟩,⟨⟨Z380,Z3800,Z380,Z380⟩,⟨Z1216,(R (R Z5082 u14 14) u78 78),Z1216,Z1216⟩,⟨(R Z2098 u102 102),Z6980,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨(R u87 Z2831 87),Z7573,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z588 u16 16),Z4116,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1355 u92 92),Z5276,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2301 45),(R Z7205 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3011 43),(R (R Z7686 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3399,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z969 87),Z4692,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1742,Z6606,Z1742,Z1742⟩,⟨(R u49 Z2528 49),(R (R Z7343 u16 16) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z247,Z3652,Z247,Z247⟩,⟨Z1131,Z4932,Z1131,Z1131⟩,⟨Z2015,Z6906,Z2015,Z2015⟩,⟨(R u113 Z2718 113),(R (R Z7443 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z396,Z3843,Z396,Z396⟩,⟨(R u87 Z1232 87),(R (R Z5118 u14 14) u78 78),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2199,Z7009,Z2199,Z2199⟩,⟨(R Z2864 u64 64),(R Z7600 u30 30),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4161 u14 14) u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u27 Z1419 27),(R Z5630 u102 102),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 Z2323 109),Z7244,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3108 45),(R (R Z7729 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3467,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1003,(R (R Z4755 u14 14) u78 78),Z1003,Z1003⟩,⟨(R u107 Z1827 107),Z6759,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2576 49),(R (R Z7364 u16 16) u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z300,Z3707,Z300,Z300⟩,⟨Z1147,Z5024,Z1147,Z1147⟩,⟨Z2051,(R Z6928 u16 16),Z2051,Z2051⟩,⟨Z2771,(R (R Z7473 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,⟨Z1253,(R (R (R Z5157 u14 14) u78 78) u102 102),Z1253,Z1253⟩,⟨(R u43 Z2225 43),(R Z7060 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2891 u128 128),(R (R Z7642 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z753,Z4216,Z753,Z753⟩,⟨Z1556,Z6042,Z1556,Z1556⟩,⟨(R (R Z2381 u78 78) u102 102),Z7288,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7763 u92 92),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z172,Z3525,Z172,Z172⟩,⟨Z1034,Z4809,Z1034,Z1034⟩,⟨Z1873,(R Z6783 u92 92),Z1873,Z1873⟩,⟨(R Z2649 u60 60),(R Z7392 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u87 Z343 87),Z3741,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1190 87),(R (R Z5060 u14 14) u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2067,Z6960,Z2067,Z2067⟩,⟨(R Z2811 u23 23),(R (R Z7522 u30 30) u92 92),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R Z510 u78 78),Z4032,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1321,(R (R Z5176 u14 14) u78 78),Z1321,Z1321⟩,⟨(R u43 Z2246 43),(R (R Z7179 u16 16) u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z2975 124),Z7663,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z822,(R Z4340 u102 102),Z822,Z822⟩,⟨(R u29 (R u27 Z1584 27) 29),Z6318,(R u29 (R u27 Z1584 27) 29),(R u29 (R u27 Z1584 27) 29)⟩,⟨Z2479,(R Z7307 u16 16),Z2479,Z2479⟩,⟨(R Z3235 u64 64),(R (R Z7814 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35555 ok35555)
