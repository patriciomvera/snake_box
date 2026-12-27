import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s28928 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162419) (lf 90117) (lf 90117)) (node (lf 31339370061863) (lf 1135019269370642508) (lf 31339370061863) (lf 31339370061863)) (node (lf 581699) (lf 837769597792239670) (lf 581699) (lf 581699)) (node (lf 66528037642313) (lf 1071979318270083114) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 110511187435657) (lf 3375473) (lf 110511187435657) (lf 110511187435657)) (node (lf 1062944631225090188) (lf 1080973871396290632) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 136351656640566) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211051) (lf 8560036922513145774088) (lf 7584211051) (lf 7584211051))) (node (node (lf 114908697059469) (lf 837759151089598488) (lf 114908697059469) (lf 114908697059469)) (node (lf 133603213631667) (lf 9150449835259330035736) (lf 133603213631667) (lf 133603213631667)) (node (lf 581655) (lf 138551887888456) (lf 581655) (lf 581655)) (node (lf 16980582645) (lf 130855843250256) (lf 16980582645) (lf 16980582645))) (node (node (lf 1302683) (lf 131952939393136) (lf 1302683) (lf 1302683)) (node (lf 136902151184537) (lf 8265006123018195828766) (lf 136902151184537) (lf 136902151184537)) (node (lf 1153045214564909264) (lf 1004417075643023374) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 141304224751857) (lf 1153052359242137662) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1089541) (lf 3277117) (lf 1089541) (lf 1089541)) (node (lf 101716168335525) (lf 94568201715736) (lf 101716168335525) (lf 101716168335525)) (node (lf 13893181639) (lf 12886310976) (lf 13893181639) (lf 13893181639)) (node (lf 132506789159081) (lf 1004407182454145074) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13624254603) (lf 3506553) (lf 13624254603) (lf 13624254603)) (node (lf 16040583339) (lf 6862900447727854010392) (lf 16040583339) (lf 16040583339)) (node (lf 8191291231262545068174) (lf 9150485882748046737466) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856913457) (lf 17181032462) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3422724115) (lf 878294296917508126) (lf 3422724115) (lf 3422724115)) (node (lf 134152767963284) (lf 123155503644696) (lf 134152767963284) (lf 134152767963284)) (node (lf 1777753) (lf 138554572243056) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 7010555471708161441828) (lf 2039929) (lf 2039929))) (node (node (lf 1288063580369010702) (lf 1008913531129298998) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 68723839311931) (lf 123155906297886) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990887) (lf 14966734898) (lf 1990887) (lf 1990887)) (lf 3162371))) (node (node (node (lf 11074117765) (lf 3391821) (lf 11074117765) (lf 11074117765)) (node (lf 128105521225897) (lf 837761899331797032) (lf 128105521225897) (lf 128105521225897)) (node (lf 128106595147913) (lf 1135020367338766414) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 129757338239036) (lf 15906726059) (lf 15906726059))) (node (node (lf 11611021453) (lf 3506559) (lf 11611021453) (lf 11611021453)) (node (lf 167133284016168) (lf 8264898033328603856920) (lf 167133284016168) (lf 167133284016168)) (node (lf 123709085573325) (lf 9298276008120105762874) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303419363537) (lf 11811651632) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3691241495) (lf 1080950779504255006) (lf 3691241495) (lf 3691241495)) (node (lf 9076626847213796245654) (lf 8855193846986918133790) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007709) (lf 1004407179635572744) (lf 1007709) (lf 1007709)) (node (lf 9187586568371679461560) (lf 8707908131370195288106) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1466531) (lf 1135014320964337722) (lf 1466531) (lf 1466531)) (node (lf 106115691405495) (lf 7527091329569755938856) (lf 106115691405495) (lf 106115691405495)) (node (lf 7852564549) (lf 1004400584444756004) (lf 7852564549) (lf 7852564549)) (lf 3244303))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12550758539) (lf 837769595913191478) (lf 12550758539) (lf 12550758539)) (node (lf 5167996939) (lf 9297996782744185028662) (lf 5167996939) (lf 5167996939)) (node (lf 139104396091621) (lf 140753058463827) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 87420906365063) (lf 107215269789760) (lf 87420906365063) (lf 87420906365063)) (node (lf 132503030833297) (lf 7379517368183718068248) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178546321) (lf 138551351017536) (lf 132505178546321) (lf 132505178546321)) (node (lf 7852679219) (lf 12751192124) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330573028832560988168) (lf 107214598930486) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12416639129) (lf 100066161770526) (lf 12416639129) (lf 12416639129)) (node (lf 1663131) (lf 950363984375562252) (lf 1663131) (lf 1663131)) (node (lf 68727329366077) (lf 8560145035292481929272) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10847144904496058220550) (lf 1008916280780783688) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 11806208975238779568176) (lf 7527172394363048755240) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047274535) (lf 1004410480183771174) (lf 7047274535) (lf 7047274535)) (lf 3227941)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309875) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 15033983072) (lf 57728185999399) (lf 57728185999399)) (node (lf 1613893) (lf 12215222326) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487820840) (lf 122607358148656) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 7379382255801213173892) (lf 3178869) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879669903) (lf 13825605710) (lf 11879669903) (lf 11879669903)) (node (lf 1062962225558880396) (lf 9298167919530025418806) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13503521126143666995278) (lf 1153025967338799112) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 97316510998665) (lf 900827138058944536) (lf 97316510998665) (lf 97316510998665)) (node (lf 16443187379) (lf 109961363914776) (lf 16443187379) (lf 16443187379)) (node (lf 1827033) (lf 123158993305676) (lf 1827033) (lf 1827033)) (node (lf 2023543) (lf 130857453863016) (lf 2023543) (lf 2023543))) (node (node (lf 10671579283) (lf 138551552737404) (lf 10671579283) (lf 10671579283)) (node (lf 34638710399027) (lf 109961766567966) (lf 34638710399027) (lf 34638710399027)) (node (lf 1153045214564909264) (lf 14966489108) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 141304224686273) (lf 8781695128555888640080) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 4630585349) (lf 3440961) (lf 4630585349) (lf 4630585349)) (node (lf 97318121824393) (lf 1008889889079164952) (lf 97318121824393) (lf 97318121824393)) (node (lf 15503777927) (lf 1008916279237279816) (lf 15503777927) (lf 15503777927)) (node (lf 8855486620552901755048) (lf 122607895019576) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13624500363) (lf 3375485) (lf 13624500363) (lf 13624500363)) (node (lf 16040386703) (lf 86871619387416) (lf 16040386703) (lf 16040386703)) (node (lf 1712209) (lf 8855355991966666555450) (lf 1712209) (lf 1712209)) (node (lf 62129722499121) (lf 129752305074196) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7748434236364146507923) (lf 878304192522305566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930791) (lf 8855446045267516456984) (lf 34638441930791) (lf 34638441930791)) (node (lf 8120901705) (lf 9298276037806919712880) (lf 8120901705) (lf 8120901705)) (node (lf 13872496543863466164280) (lf 8707691955289546227748) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 999886538786652302) (lf 864793393975787578) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 173731159187514) (lf 8855446048566051340318) (lf 173731159187514) (lf 173731159187514)) (node (lf 1925315) (lf 12751364158) (lf 1925315) (lf 1925315)) (lf 3293443))) (node (node (node (lf 13221798021) (lf 3440975) (lf 13221798021) (lf 13221798021)) (node (lf 8560081976655523119240) (lf 1008898685172187176) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 119310502109321) (lf 16912842876) (lf 119310502109321) (lf 119310502109321)) (node (lf 9224444023324234301610) (lf 1004410481794383934) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13758472325) (lf 107214597963811) (lf 13758472325) (lf 13758472325)) (node (lf 11879686289) (lf 819749700382408728) (lf 11879686289) (lf 11879686289)) (node (lf 114912858284177) (lf 8855337980866691924032) (lf 114912858284177) (lf 114912858284177)) (node (lf 141303419347153) (lf 129754184122416) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12282175639) (lf 1135014319085289502) (lf 12282175639) (lf 12282175639)) (node (lf 35737953558569) (lf 837764099294576670) (lf 35737953558569) (lf 35737953558569)) (node (lf 679963) (lf 1071979315988381704) (lf 679963) (lf 679963)) (node (lf 1024123) (lf 8560226095687728234544) (lf 1024123) (lf 1024123))) (node (node (lf 10773348921001831055364) (lf 13087801408) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 106115691372703) (lf 9150404808059149271080) (lf 106115691372703) (lf 106115691372703)) (node (lf 16443580645) (lf 1004410480049553444) (lf 16443580645) (lf 16443580645)) (lf 3375385))) (node (node (node (lf 9740205152082650513412) (lf 3195235) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 97318390292621) (lf 1080963975791640630) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921925) (lf 105565330604086) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057627309) (lf 140753327874156) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113810124972175) (lf 1335440) (lf 113810124972175) (lf 113810124972175)) (node (lf 132504104607889) (lf 8264961083723387158552) (lf 132504104607889) (lf 132504104607889)) (node (lf 8855446076609906966672) (lf 9150666030031676768320) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 9224480056519836713138) (lf 15972810812) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101715094446217) (lf 109964250415176) (lf 101715094446217) (lf 101715094446217)) (node (lf 136902151184567) (lf 9297978755151535980574) (lf 136902151184567) (lf 136902151184567)) (node (lf 8389402717) (lf 1071979316256817164) (lf 8389402717) (lf 8389402717)) (node (lf 141304224768237) (lf 1153029269094957112) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 100616656707719) (lf 1117002669690388552) (lf 100616656707719) (lf 100616656707719)) (node (lf 1441187618913452080) (lf 8855355982071061905448) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16577798375) (lf 1071979318001647654) (lf 16577798375) (lf 16577798375)) (lf 3162407)))) (node (node (node (node (lf 1138823) (lf 3522871) (lf 1138823) (lf 1138823)) (node (lf 57727649128485) (lf 16913031292) (lf 57727649128485) (lf 57727649128485)) (node (lf 1026932878649893058) (lf 1135007173199233078) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 132506789404841) (lf 1004417077924724784) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7379454317793767399556) (lf 3309941) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16040468647) (lf 16912613500) (lf 16040468647) (lf 16040468647)) (node (lf 61028197556239) (lf 105565599039546) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175194319) (lf 104463000387596) (lf 16175194319) (lf 16175194319))) (node (node (lf 792713258540826760) (lf 1008895936929988632) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12416491669) (lf 9298059816646293913624) (lf 12416491669) (lf 12416491669)) (node (lf 1728663) (lf 9298167931624653324364) (lf 1728663) (lf 1728663)) (node (lf 974951) (lf 17181802604) (lf 974951) (lf 974951))) (node (node (lf 10335977612) (lf 878307492667850806) (lf 10335977612) (lf 10335977612)) (node (lf 94905178124558541550600218) (lf 9298059819944828796958) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876647) (lf 1004399483859370004) (lf 876647) (lf 876647)) (node (lf 141303956119745) (lf 1153052362060709992) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 2483200005) (lf 3227973) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402121) (lf 837756401773658142) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874309) (lf 927853684967718988) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 1062972119954849848) (lf 1925227) (lf 1925227))) (node (node (lf 1207006482449645572) (lf 3473789) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1071953479747289230) (lf 9297870665461944008728) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 53331750412361) (lf 123157785346106) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488242360368) (lf 17181212708) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1220755) (lf 900827138461597726) (lf 1220755) (lf 1220755)) (node (lf 135802505339063) (lf 9298275989428408090648) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711950553) (lf 14966390792) (lf 16711950553) (lf 16711950553)) (node (lf 141303956300009) (lf 6789194543922755797030) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8191210140077751713934) (lf 918841538850160698) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592315) (lf 9298239963929923944478) (lf 4362592315) (lf 4362592315)) (node (lf 8929278100447367282850) (lf 15839518828) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3514795))) (node (node (node (lf 2617368583) (lf 3490135) (lf 2617368583) (lf 2617368583)) (node (lf 1342104577679573002) (lf 102266125287482) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 128107132035209) (lf 1135043457082949752) (lf 128107132035209) (lf 128107132035209)) (node (lf 68727060930637) (lf 1071979319612260414) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1171471) (lf 107212988088350) (lf 1171471) (lf 1171471)) (node (lf 16174686377) (lf 927836091439497240) (lf 16174686377) (lf 16174686377)) (node (lf 123709085556937) (lf 9150503900445091135552) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419314353) (lf 114361155321906) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12282224791) (lf 900827139132686376) (lf 12282224791) (lf 12282224791)) (node (lf 66524279136297) (lf 11544018974) (lf 66524279136297) (lf 66524279136297)) (node (lf 12765696388744587329562) (lf 14966423564) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 1007675) (lf 8781695110963702595632) (lf 1007675) (lf 1007675))) (node (node (lf 11342749829) (lf 1116999922857476160) (lf 11342749829) (lf 11342749829)) (node (lf 12819325087) (lf 102265856147496) (lf 12819325087) (lf 12819325087)) (node (lf 15906676933) (lf 1099000915631702052) (lf 15906676933) (lf 15906676933)) (lf 3522841))) (node (node (node (lf 92919001325703) (lf 3178857) (lf 92919001325703) (lf 92919001325703)) (node (lf 130303739125901) (lf 12483428410) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551661581) (lf 109963377180726) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 114358336749576) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13892706443) (lf 136352529252472) (lf 13892706443) (lf 13892706443)) (node (lf 11289920813158002606098) (lf 7379535382582227583000) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1990867) (lf 112163608428616) (lf 1990867) (lf 1990867)) (node (lf 13724936103172250681444) (lf 129755123646526) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 972878684850667668) (lf 113262785298510) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953526441) (lf 102265185058846) (lf 12953526441) (lf 12953526441)) (node (lf 1826975) (lf 1004392886386851854) (lf 1826975) (lf 1826975)) (node (lf 140754468946156) (lf 140751447654460) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 15503515783) (lf 927853686511222860) (lf 15503515783) (lf 15503515783)) (node (lf 106115624272048) (lf 123156577386536) (lf 106115624272048) (lf 106115624272048)) (node (lf 16040911015) (lf 1004400584847409194) (lf 16040911015) (lf 16040911015)) (lf 3162411)))) (node (node (node (node (lf 1335435) (lf 3506491) (lf 1335435) (lf 1335435)) (node (lf 31339370061833) (lf 1135030264486920288) (lf 31339370061833) (lf 31339370061833)) (node (lf 1026932878448541828) (lf 12483657786) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136904835899593) (lf 1099000916437008432) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 2885804043) (lf 3408249) (lf 2885804043) (lf 2885804043)) (node (lf 12819194023) (lf 1135043455203901560) (lf 12819194023) (lf 12819194023)) (node (lf 12322920481182758551566) (lf 9298023806540972556346) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 62129856946281) (lf 1153049057351761932) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 936845489248256136) (lf 1134990677302861848) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 101167016476820) (lf 9150503878454858579992) (lf 101167016476820) (lf 101167016476820)) (node (lf 2023623) (lf 9298276019115222040654) (lf 2023623) (lf 2023623)) (node (lf 16712130743) (lf 6789149506826970382372) (lf 16712130743) (lf 16712130743))) (node (node (lf 1212556) (lf 12215148598) (lf 1212556) (lf 1212556)) (node (lf 1126004372998078634) (lf 9298077834343338311710) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990885) (lf 14966620196) (lf 1990885) (lf 1990885)) (lf 1157563659344150720))) (node (node (node (lf 10000343173) (lf 3457353) (lf 10000343173) (lf 10000343173)) (node (lf 101716168319113) (lf 1008893187614048286) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135164195684672269221896) (lf 1117004869317623884) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449960491) (lf 122608700391484) (lf 7449960491) (lf 7449960491))) (node (node (lf 11610988683) (lf 3383707) (lf 11610988683) (lf 11610988683)) (node (lf 1450033) (lf 7379454317788934766616) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 8855446063959214129210) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192107217) (lf 17181229094) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1237015) (lf 1008895937332641822) (lf 1237015) (lf 1237015)) (node (lf 135802505322675) (lf 7379454321087469649950) (lf 135802505322675) (lf 135802505322675)) (node (lf 16711884953) (lf 1004399483054063624) (lf 16711884953) (lf 16711884953)) (node (lf 141303956185273) (lf 8560118003799113007142) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 417827) (lf 1008908582051905594) (lf 417827) (lf 417827)) (node (lf 34638576148511) (lf 1116987276863143976) (lf 34638576148511) (lf 34638576148511)) (node (lf 7047258181) (lf 2097363) (lf 7047258181) (lf 7047258181)) (lf 3195149))) (node (node (node (lf 11208302727) (lf 3375457) (lf 11208302727) (lf 11208302727)) (node (lf 12550774955) (lf 1409168) (lf 12550774955) (lf 12550774955)) (node (lf 8560262138234951729288) (lf 102266795671606) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104396091627) (lf 1062972121565462608) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1216014781350232070) (lf 11543904323) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 106114751766697) (lf 1116987275789402136) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709085556881) (lf 9298086860234290741312) (lf 123709085556881) (lf 123709085556881)) (node (lf 8892402629997261095088) (lf 114361557975096) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 31337759285257) (lf 1008913530189774888) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023577) (lf 6863008537417445982238) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728715) (lf 1004399483322499084) (lf 1728715) (lf 1728715)) (node (lf 16846315707) (lf 8707691962986127622194) (lf 16846315707) (lf 16846315707))) (node (node (lf 8412490009117514285188) (lf 13422362659) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356260921) (lf 105564391079976) (lf 35738356260921) (lf 35738356260921)) (node (lf 15369543845) (lf 1004400584578973734) (lf 15369543845) (lf 15369543845)) (lf 3490079))) (node (node (node (lf 92918464454789) (lf 3195245) (lf 92918464454789) (lf 92918464454789)) (node (lf 130303739076749) (lf 1135009370343440442) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 9298077847537477845046) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368015970476) (lf 6493992579054663139336) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13892837519) (lf 94568939978776) (lf 13892837519) (lf 13892837519)) (node (lf 16308953267) (lf 8855274908481676066840) (lf 16308953267) (lf 16308953267)) (node (lf 729111) (lf 113263120072776) (lf 729111) (lf 729111)) (node (lf 139104933028083) (lf 129755526299716) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269787) (lf 1597612) (lf 1269787) (lf 1269787)) (node (lf 16711622825) (lf 9297996769550045495326) (lf 16711622825) (lf 16711622825)) (node (lf 193520556802136) (lf 1004403881503293454) (lf 193520556802136) (lf 193520556802136)) (node (lf 210014909153342) (lf 1153029269497610302) (lf 210014909153342) (lf 210014909153342))) (node (node (lf 26940786663461) (lf 13691805772) (lf 26940786663461) (lf 26940786663461)) (node (lf 1153027620231119024) (lf 9150593959243499175976) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1908841) (lf 1004410480452206634) (lf 1908841) (lf 1908841)) (lf 3309867))))) (node (node (node (node (node (lf 155653) (lf 3195187) (lf 155653) (lf 155653)) (node (lf 26940786663433) (lf 13826023502) (lf 26940786663433) (lf 26940786663433)) (node (lf 1614019) (lf 900819992575541302) (lf 1614019) (lf 1614019)) (node (lf 66528037642281) (lf 140752455024682) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 110512261177481) (lf 3441009) (lf 110512261177481) (lf 110512261177481)) (node (lf 1062946280693858444) (lf 1117002668415320136) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1062963875027697860) (lf 138550679928886) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7584211023) (lf 7010555456314998652936) (lf 7584211023) (lf 7584211023))) (node (node (lf 97316511015049) (lf 878304192119652376) (lf 97316511015049) (lf 97316511015049)) (node (lf 8929061901273685835922) (lf 9298023787849274884120) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 974871) (lf 9298239987019668127816) (lf 974871) (lf 974871)) (node (lf 16712114405) (lf 134154378182736) (lf 16712114405) (lf 16712114405))) (node (node (lf 1269907) (lf 131954482970736) (lf 1269907) (lf 1269907)) (node (lf 136901614182553) (lf 8855301933377975222302) (lf 136901614182553) (lf 136901614182553)) (node (lf 123709958062288) (lf 1044957718626762766) (lf 123709958062288) (lf 123709958062288)) (node (lf 141304224751841) (lf 1153049061109858372) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 872488965) (lf 3326269) (lf 872488965) (lf 872488965)) (node (lf 92919941079177) (lf 837753103238774808) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512007) (lf 918844286689706056) (lf 13490512007) (lf 13490512007)) (node (lf 136904835670185) (lf 1004410480989077554) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10403045515) (lf 3539321) (lf 10403045515) (lf 10403045515)) (node (lf 16040419471) (lf 7084261376612771282968) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092566125297806) (lf 9298059835337991585850) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856716849) (lf 1153012773601722382) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10134659219) (lf 107213927727134) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 131951596797976) (lf 1499191) (lf 1499191)) (node (lf 6510288969) (lf 138555109113976) (lf 6510288969) (lf 6510288969)) (node (lf 66528306077753) (lf 8560081973902582349860) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1288063580368977934) (lf 1116999922186387510) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 173727132655674) (lf 131951999451166) (lf 173727132655674) (lf 173727132655674)) (node (lf 1892547) (lf 14966784056) (lf 1892547) (lf 1892547)) (lf 3187075))) (node (node (node (lf 13221601413) (lf 3490125) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160329) (lf 918826692624613416) (lf 128105521160329) (lf 128105521160329)) (node (lf 119311039013061) (lf 15033794656) (lf 119311039013061) (lf 119311039013061)) (node (lf 16846282987) (lf 130856849883196) (lf 16846282987) (lf 16846282987))) (node (node (lf 13758505101) (lf 3539327) (lf 13758505101) (lf 13758505101)) (node (lf 167133284139057) (lf 8855193843688383250456) (lf 167133284139057) (lf 167133284139057)) (node (lf 132505178595533) (lf 7600959383852160712768) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419347177) (lf 104465416306736) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10268893331) (lf 1080971123556745246) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361651826838) (lf 9150341752166807830558) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761883) (lf 1004417075240370184) (lf 761883) (lf 761883)) (node (lf 9445854497302006923448) (lf 1153049059365027882) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1351717) (lf 900827140743299136) (lf 1351717) (lf 1351717)) (node (lf 12953575611) (lf 7600878305864728363048) (lf 12953575611) (lf 12953575611)) (node (lf 7852564517) (lf 1004403882979688484) (lf 7852564517) (lf 7852564517)) (lf 3293455))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 15772115115) (lf 900819990696493110) (lf 15772115115) (lf 15772115115)) (node (lf 13893214411) (lf 7379562420672666271798) (lf 13893214411) (lf 13893214411)) (node (lf 132507057823917) (lf 140753059438696) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9731956871) (lf 109962102702152) (lf 9731956871) (lf 9731956871)) (node (lf 106114751733905) (lf 7527091320773662916632) (lf 106114751733905) (lf 106114751733905)) (node (lf 132506252353681) (lf 8855446067257749012544) (lf 132506252353681) (lf 132506252353681)) (node (lf 16443662515) (lf 13153894460) (lf 16443662515) (lf 16443662515))) (node (node (lf 84122774184073) (lf 102266125443130) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622839) (lf 8264961087021922041886) (lf 16711622839) (lf 16711622839)) (node (lf 2056347) (lf 1004407179904008204) (lf 2056347) (lf 2056347)) (node (lf 14020088513050675347548) (lf 8707718987882426777656) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12282306727) (lf 1080973869248479267) (lf 12282306727) (lf 12282306727)) (node (lf 1441187619047702584) (lf 109962437656616) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449927719) (lf 1004417077253636134) (lf 7449927719) (lf 7449927719)) (lf 3260709)))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 1106053) (lf 1106053)) (node (lf 57727112241161) (lf 16107462768) (lf 57727112241161) (lf 57727112241161)) (node (lf 55530505183301) (lf 1008906383632629814) (lf 55530505183301) (lf 55530505183301)) (node (lf 108807456308923179341512744) (lf 1004407182319927344) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7379454313395251101828) (lf 3195253) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040468651) (lf 15033565280) (lf 16040468651) (lf 16040468651)) (node (lf 1062963875027648652) (lf 9298239977124063477814) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16175194347) (lf 1153035862943596552) (lf 16175194347) (lf 16175194347))) (node (node (lf 114908697043081) (lf 918841536568459288) (lf 114908697043081) (lf 114908697043081)) (node (lf 12013838485) (lf 8265042148516679974936) (lf 12013838485) (lf 12013838485)) (node (lf 1777863) (lf 131955086458956) (lf 1777863) (lf 1777863)) (node (lf 991351) (lf 17181769832) (lf 991351) (lf 991351))) (node (node (lf 10671579275) (lf 837769597188259894) (lf 10671579275) (lf 10671579275)) (node (lf 34638710399019) (lf 8265042151815214858270) (lf 34638710399019) (lf 34638710399019)) (node (lf 843877) (lf 1004392886789505044) (lf 843877) (lf 843877)) (node (lf 141304224555201) (lf 8781713142954398154832) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1409392645) (lf 3506497) (lf 1409392645) (lf 1409392645)) (node (lf 128104984289447) (lf 1134990678645768216) (lf 128104984289447) (lf 128104984289447)) (node (lf 1646665) (lf 1080973873275338824) (lf 1646665) (lf 1646665)) (node (lf 9150634525732254580904) (lf 1004407182856798264) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040583311) (lf 8264852997332330070040) (lf 16040583311) (lf 16040583311)) (node (lf 44535523156041) (lf 9298077849736501100602) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129454063665) (lf 8707691946493453205524) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220629) (lf 864780749256523806) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 9150593950447406153752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973286937) (lf 1004379691844468744) (lf 5973286937) (lf 5973286937)) (node (lf 13872496543863466033208) (lf 8707908128071660404772) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 999903581552459926) (lf 878307492936286266) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564735) (lf 9150593953745941037086) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 14966833214) (lf 1925283) (lf 1925283)) (lf 3318163))) (node (node (node (lf 1105927) (lf 3457359) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034123400) (lf 1080956279210246184) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595131529) (lf 1135030262943416416) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 1004417078864248894) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835717) (lf 107214866432035) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686381) (lf 837764098891923480) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353743) (lf 112163071557696) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419347121) (lf 130853695766576) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10671546515) (lf 878301994170105896) (lf 10671546515) (lf 10671546515)) (node (lf 35737953558553) (lf 900814494077878302) (lf 35737953558553) (lf 35737953558553)) (node (lf 1007691) (lf 1099000913752653832) (lf 1007691) (lf 1007691)) (node (lf 8389615675) (lf 8707800048277673082928) (lf 8389615675) (lf 8389615675))) (node (node (lf 1315106069256880132) (lf 1008911880586788928) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12953575583) (lf 9297978760649094119464) (lf 12953575583) (lf 12953575583)) (node (lf 15638241477) (lf 1044957720103157796) (lf 15638241477) (lf 15638241477)) (lf 3424537))) (node (node (node (lf 84122371432583) (lf 3228003) (lf 84122371432583) (lf 84122371432583)) (node (lf 130304007577771) (lf 1116992772810670134) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551710789) (lf 8265006136212335362102) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590605) (lf 140753462091886) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13892722831) (lf 1597584) (lf 13892722831) (lf 13892722831)) (node (lf 8855301943827363070096) (lf 8855256894083166552088) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8855446076609906933904) (lf 9298239982621621616704) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2007157) (lf 2097212) (lf 2007157) (lf 2007157))) (node (node (lf 119309428007061) (lf 112161730093132) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717107875993) (lf 7084387480700872769566) (lf 101717107875993) (lf 101717107875993)) (node (lf 8389369933) (lf 1099000914021089292) (lf 8389369933) (lf 8389369933)) (node (lf 141304224719085) (lf 8707800052675719594040) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 127005875314855) (lf 1117002671837872200) (lf 127005875314855) (lf 127005875314855)) (node (lf 141300197744825) (lf 113260972589096) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638257863) (lf 1099000915765919782) (lf 15638257863) (lf 15638257863)) (lf 3211559)))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 1204359) (lf 1204359)) (node (lf 31338833158153) (lf 1080987066810892384) (lf 31338833158153) (lf 31338833158153)) (node (lf 918844288368394372) (lf 900822191598796858) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136904835915945) (lf 1044957720908464176) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1138699) (lf 3342709) (lf 1138699) (lf 1138699)) (node (lf 12819243151) (lf 1080987065535823968) (lf 12819243151) (lf 12819243151)) (node (lf 61028197523471) (lf 8265006138411358617658) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040911055) (lf 114358605185036) (lf 16040911055) (lf 16040911055))) (node (node (lf 936828446616682632) (lf 1008913529116033048) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16443187365) (lf 112160387203096) (lf 16443187365) (lf 16443187365)) (node (lf 1827015) (lf 123159127523406) (lf 1827015) (lf 1827015)) (node (lf 974903) (lf 17181818990) (lf 974903) (lf 974903))) (node (node (lf 1261716) (lf 900819991971561526) (lf 1261716) (lf 1261716)) (node (lf 94905178124557991190806554) (lf 7600977379558972555294) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 106994141370981130044981282) (lf 122605479100436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141303419248833))) (node (node (node (lf 4630683653) (lf 3293509) (lf 4630683653) (lf 4630683653)) (node (lf 101716705222821) (lf 900806796556959774) (lf 101716705222821) (lf 101716705222821)) (node (lf 44535120437257) (lf 13691617356) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 1071979319209607224) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731940491) (lf 3506557) (lf 9731940491) (lf 9731940491)) (node (lf 1071961176731369614) (lf 6715371531134182948888) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62127843434569) (lf 131953878499386) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312604388730732592) (lf 101166210285606) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10268876933) (lf 918841536971112478) (lf 10268876933) (lf 10268876933)) (node (lf 135802102669479) (lf 6715371534432717832222) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272217) (lf 1004392885984198664) (lf 15101272217) (lf 15101272217)) (node (lf 141303956299961) (lf 7010555472807673069606) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 303139) (lf 12482723875) (lf 303139) (lf 303139)) (node (lf 35738356211743) (lf 9298275992726942973982) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876069) (lf 15973736558) (lf 1876069) (lf 1876069)) (lf 3547567))) (node (node (node (lf 4765048839) (lf 3359067) (lf 4765048839) (lf 4765048839)) (node (lf 1342130966965346338) (lf 109962706681928) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 8560262142083443769540) (lf 7084387493895012302902) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68726792429645) (lf 1099000917376532542) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 43432789794827) (lf 107213659177000) (lf 43432789794827) (lf 43432789794827)) (node (lf 12953460881) (lf 11543969816) (lf 12953460881) (lf 12953460881)) (node (lf 132505178579145) (lf 113262583201856) (lf 132505178579145) (lf 132505178579145)) (node (lf 132506789224625) (lf 17181327410) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12282159239) (lf 918841537642201128) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136281) (lf 1008900885134966814) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827019) (lf 1004392886252634124) (lf 1827019) (lf 1827019)) (node (lf 16980599027) (lf 1153049059767681072) (lf 16980599027) (lf 16980599027))) (node (node (lf 15369314469) (lf 1135012670153392192) (lf 15369314469) (lf 15369314469)) (node (lf 12819292319) (lf 8264979106917989695528) (lf 12819292319) (lf 12819292319)) (node (lf 15906676901) (lf 140752454975524) (lf 15906676901) (lf 15906676901)) (lf 3359007))) (node (node (node (lf 110511187370119) (lf 3211625) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318390243469) (lf 1008908580776837178) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947140) (lf 9298059833138968330294) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298240007368016167116) (lf 129751499767816) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10671480967) (lf 138551552508028) (lf 10671480967) (lf 10671480967)) (node (lf 11289920815357025861650) (lf 7527109335172172431384) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1728659) (lf 8265060189303468556360) (lf 1728659) (lf 1728659)) (node (lf 1675405039932162148) (lf 130854635290686) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 7969822186296669536392) (lf 1409059) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953526425) (lf 8264979101420431556638) (lf 12953526425) (lf 12953526425)) (node (lf 1843297) (lf 1004393985898496014) (lf 1843297) (lf 1843297)) (node (lf 139105000128748) (lf 1062977062656868412) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 127005875298439) (lf 13690830883) (lf 127005875298439) (lf 127005875298439)) (node (lf 1153027620231119024) (lf 131952670539816) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16577781927) (lf 1004403883382341674) (lf 16577781927) (lf 16577781927)) (lf 3195179)))) (node (node (node (node (lf 1597579) (lf 3178813) (lf 1597579) (lf 1597579)) (node (lf 57728186064937) (lf 1117024662070427760) (lf 57728186064937) (lf 57728186064937)) (node (lf 1630279) (lf 1008908582655885370) (lf 1630279) (lf 1630279)) (node (lf 136904835899561) (lf 140752455073840) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9597722763) (lf 3424633) (lf 9597722763) (lf 9597722763)) (node (lf 11476983951) (lf 6198817661073102192664) (lf 11476983951) (lf 11476983951)) (node (lf 12322920481182758518798) (lf 109963645616186) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 62129856946257) (lf 1153052355886694412) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 936845489248239752) (lf 1134996726496591896) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 134152768077988) (lf 9298077831044803428376) (lf 134152768077988) (lf 134152768077988)) (node (lf 1630359) (lf 131956428636256) (lf 1630359) (lf 1630359)) (node (lf 16577880247) (lf 8560036937906308562980) (lf 16577880247) (lf 16577880247))) (node (node (lf 1302559) (lf 13087719478) (lf 1302559) (lf 1302559)) (node (lf 1126004372998078618) (lf 113260301500446) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876163) (lf 14966636582) (lf 1876163) (lf 1876163)) (lf 1157563658807279808))) (node (node (node (lf 11074084997) (lf 3490121) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160357) (lf 1080950781652107294) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527527676485877768) (lf 13825835086) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 109412288176133265261412394) (lf 114354779979836) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13758472331) (lf 3408255) (lf 13758472331) (lf 13758472331)) (node (lf 62126769446953) (lf 7527028270378879615000) (lf 62126769446953) (lf 62126769446953)) (node (lf 62128917192781) (lf 9150593969139103825978) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363561) (lf 114360618450986) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2080579607) (lf 1008913529518686238) (lf 2080579607) (lf 2080579607)) (node (lf 7010591510958326464662) (lf 7600815249972386922526) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1117015867454455960) (lf 1004400582565707784) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 9445854497302812360920) (lf 1153049059096592422) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1351843) (lf 1008913531397734458) (lf 1351843) (lf 1351843)) (node (lf 4228341815) (lf 6863008542915004121128) (lf 4228341815) (lf 4228341815)) (node (lf 7047258149) (lf 2097375) (lf 7047258149) (lf 7047258149)) (lf 3244301))) (node (node (node (lf 13355786375) (lf 3408225) (lf 13355786375) (lf 13355786375)) (node (lf 11611234443) (lf 131952939237488) (lf 11611234443) (lf 11611234443)) (node (lf 8560262142083443769480) (lf 8264979114614571089974) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507057873069) (lf 1062977070374420584) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 87420906365067) (lf 13087637648) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318390276241) (lf 1135001674298916888) (lf 97318390276241) (lf 97318390276241)) (node (lf 132505178579089) (lf 123158187999296) (lf 132505178579089) (lf 132505178579089)) (node (lf 9445818464106941382832) (lf 127555697705016) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10330573011789929414664) (lf 1080971124227833896) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 66524279021593) (lf 7084369466302363254814) (lf 66524279021593) (lf 66524279021593)) (node (lf 2056403) (lf 1004400582834143244) (lf 2056403) (lf 2056403)) (node (lf 16846250171) (lf 1153035865762168882) (lf 16846250171) (lf 16846250171))) (node (node (lf 1368103) (lf 13423108168) (lf 1368103) (lf 1368103)) (node (lf 35738356260913) (lf 8265006128515753967656) (lf 35738356260913) (lf 35738356260913)) (node (lf 1892455) (lf 1004403883113906214) (lf 1892455) (lf 1892455)) (lf 3522847))) (node (node (node (lf 110510650499205) (lf 3342701) (lf 110510650499205) (lf 110510650499205)) (node (lf 792728653582860428) (lf 12886081600) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130306155323589) (lf 113261912113206) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298226494919463764140) (lf 8560027915313891016712) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7600770206283894702214) (lf 107213927677976) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12550824083) (lf 9150422813661565763608) (lf 12550824083) (lf 12550824083)) (node (lf 974931) (lf 123158724870216) (lf 974931) (lf 974931)) (node (lf 16712114419) (lf 17181474884) (lf 16712114419) (lf 16712114419))) (node (node (lf 2080595987) (lf 123156845821987) (lf 2080595987) (lf 2080595987)) (node (lf 16711622809) (lf 7527136360068471586846) (lf 16711622809) (lf 16711622809)) (node (lf 193520556802128) (lf 122605076447246) (lf 193520556802128) (lf 193520556802128)) (node (lf 210014909087806) (lf 8707908142365311565886) (lf 210014909087806) (lf 210014909087806))) (node (node (lf 31338833174565) (lf 1008918479804039244) (lf 31338833174565) (lf 31338833174565)) (node (lf 140750441873584) (lf 9298167911833444024360) (lf 140750441873584) (lf 140750441873584)) (node (lf 66528037642343) (lf 1004417077522071594) (lf 66528037642343) (lf 66528037642343)) (lf 3178801))))) (node (node (node (node (node (lf 90119) (lf 3227955) (lf 90119) (lf 90119)) (node (lf 57727649128487) (lf 1008919579315667022) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630403) (lf 918834391085056054) (lf 1630403) (lf 1630403)) (node (lf 62129453998121) (lf 1004400585250062384) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 110512261243017) (lf 3457393) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879669927) (lf 1135017066924834888) (lf 11879669927) (lf 11879669927)) (node (lf 936861435992506508) (lf 8855446061760190873654) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7449960527) (lf 8560081958509419560968) (lf 7449960527) (lf 7449960527))) (node (node (lf 114908697059465) (lf 878307490654584856) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416606373) (lf 7527172385566955733016) (lf 12416606373) (lf 12416606373)) (node (lf 12618104419557378146326) (lf 9298276015816687157320) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 16980549861) (lf 17181573200) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269899) (lf 136352529481848) (lf 1269899) (lf 1269899)) (node (lf 9150449853405433495704) (lf 9150449838557864919070) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 140752589668568) (lf 1062972117136277518) (lf 140752589668568) (lf 140752589668568)) (node (lf 141304224751809) (lf 1153055658179723332) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402149) (lf 900803498022076440) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503843527) (lf 927851485944463432) (lf 15503843527) (lf 15503843527)) (node (lf 9150666052579048063176) (lf 1044957721042681906) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 12819161231) (lf 7379409281792660979736) (lf 12819161231) (lf 12819161231)) (node (lf 8781650092566125265038) (lf 112162668904506) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722695761) (lf 1153052356020912142) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10403094675) (lf 819744752982736926) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930803) (lf 136349643374616) (lf 34638441930803) (lf 34638441930803)) (node (lf 8120967257) (lf 9298240000213807661152) (lf 8120967257) (lf 8120967257)) (node (lf 66528305946681) (lf 1153018272636338212) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10551816850382935736334) (lf 1135007172595253302) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1423205656265465914) (lf 136350046027806) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1892515) (lf 679996) (lf 1892515) (lf 1892515)) (lf 3252619))) (node (node (node (lf 11074183301) (lf 3359055) (lf 11074183301) (lf 11074183301)) (node (lf 6789194545579406164104) (lf 927833891879370792) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035269) (lf 16107536496) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943787) (lf 134155384815676) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552868493) (lf 107212987195422) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686313) (lf 9150341748868272947224) (lf 11879686313) (lf 11879686313)) (node (lf 114912858316945) (lf 109964048269376) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507057856721) (lf 114361021104176) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10671562903) (lf 1116999920575774750) (lf 10671562903) (lf 10671562903)) (node (lf 9076653868811560468630) (lf 9297915704756752678942) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 1044957718224109576) (lf 680011) (lf 680011)) (node (lf 9445854496202495295672) (lf 7010591507102250238000) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1315073083908046852) (lf 918841539252813888) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 106115691405471) (lf 100066832859176) (lf 106115691405471) (lf 106115691405471)) (node (lf 6778560549) (lf 122606552842276) (lf 6778560549) (lf 6778560549)) (lf 3178773))) (node (node (node (lf 40133852209157) (lf 3539297) (lf 40133852209157) (lf 40133852209157)) (node (lf 8633913990596238000266) (lf 12214992950) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893197963) (lf 7527136373262611120182) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091597) (lf 1071986468652433516) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 113809185431687) (lf 109964250185800) (lf 113809185431687) (lf 113809185431687)) (node (lf 132504104607913) (lf 7600878297068635340824) (lf 132504104607913) (lf 132504104607913)) (node (lf 8855446076609906966728) (lf 9150593972437638709312) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16577880243) (lf 13959299132) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715094462613) (lf 107214867365946) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719529) (lf 8855256897381701435422) (lf 106115288719529) (lf 106115288719529)) (node (lf 1126021966727823514) (lf 1004410478438940684) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 14020088513050675216444) (lf 1153025970560024632) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11342766215) (lf 1080973869248479299) (lf 11342766215) (lf 11342766215)) (node (lf 1441187619047702576) (lf 112161460944936) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6912794663) (lf 1044957720237375526) (lf 6912794663) (lf 6912794663)) (lf 3309861)))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 1335429) (lf 1335429)) (node (lf 31339370061861) (lf 16107724912) (lf 31339370061861) (lf 31339370061861)) (node (lf 97926681079912863791333380) (lf 1080963977670688822) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136905372803303) (lf 950367285326413872) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7379454317793297612932) (lf 3228021) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12819243175) (lf 16107307120) (lf 12819243175) (lf 12819243175)) (node (lf 1695823) (lf 9298276005921082507318) (lf 1695823) (lf 1695823)) (node (lf 132507192058063) (lf 8707908112678497615880) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 114910844559501) (lf 10939990040) (lf 114910844559501) (lf 114910844559501)) (node (lf 16443138213) (lf 8855337958876459368472) (lf 16443138213) (lf 16443138213)) (node (lf 2023641) (lf 136353133035596) (lf 2023641) (lf 2023641)) (node (lf 8121147447) (lf 130857722298476) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550660251) (lf 878304194132918326) (lf 12550660251) (lf 12550660251)) (node (lf 33539064487979) (lf 8855337962174994251806) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 1004393986301149204) (lf 876645) (lf 876645)) (node (lf 141303956250849) (lf 8781713156148537688168) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 2483134469) (lf 2483134469)) (node (lf 101716168335497) (lf 94568604368926) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874311) (lf 1117002670294368328) (lf 57729796874311) (lf 57729796874311)) (node (lf 9150666052579047833768) (lf 1004410481391730744) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 855780697633505422) (lf 8855148807692109463576) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 53331750412365) (lf 113262180548666) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510992464) (lf 114360215797796) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 151734014066692) (lf 878307491057238046) (lf 151734014066692) (lf 151734014066692)) (node (lf 93696104730989123407757334) (lf 9298167903037351002136) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901657) (lf 1004380791356112904) (lf 8120901657) (lf 8120901657)) (node (lf 13872496543862660726840) (lf 1153049058962374692) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 999903581552459918) (lf 900822190994817082) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35738356244535) (lf 9298167906335885885470) (lf 35738356244535) (lf 35738356244535)) (node (lf 1990851) (lf 14966980688) (lf 1990851) (lf 1990851)) (lf 3350935))) (node (node (node (lf 1006706695) (lf 3359063) (lf 1006706695) (lf 1006706695)) (node (lf 8560118009301034107016) (lf 1134999474738790440) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107668971721) (lf 1117024660526923888) (lf 128107668971721) (lf 128107668971721)) (node (lf 62129722712141) (lf 1044957721847988286) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13758734477) (lf 107212585435160) (lf 13758734477) (lf 13758734477)) (node (lf 12953460905) (lf 900814493675225112) (lf 12953460905) (lf 12953460905)) (node (lf 123709085573265) (lf 8265060184905422045248) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507057660081) (lf 17181311024) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12282159251) (lf 878304193193394216) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023607) (lf 918828892587393054) (lf 66524816023607) (lf 66524816023607)) (node (lf 614427) (lf 140752454746120) (lf 614427) (lf 614427)) (node (lf 1007731) (lf 8781587024572645507120) (lf 1007731) (lf 1007731))) (node (node (lf 11611218085) (lf 1008913531800387648) (lf 11611218085) (lf 11611218085)) (node (lf 12819325111) (lf 7084387486198430908456) (lf 12819325111) (lf 12819325111)) (node (lf 15638241445) (lf 1062972118612672548) (lf 15638241445) (lf 15638241445)) (lf 3473689))) (node (node (node (lf 92918464454791) (lf 3260771) (lf 92918464454791) (lf 92918464454791)) (node (lf 95119232770189) (lf 1135007171320184886) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 9150449851752004452406) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127590573) (lf 140753864745076) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671480971) (lf 123158389719136) (lf 10671480971) (lf 10671480971)) (node (lf 1466419) (lf 9150404799263056248856) (lf 1466419) (lf 1466419)) (node (lf 8855446076609772716176) (lf 9298276011418640646208) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 68727597867123) (lf 107764890763326) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 828746454143238280) (lf 112163273670732) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 136901614297257) (lf 7379535385880762466334) (lf 136901614297257) (lf 136901614297257)) (node (lf 1843423) (lf 140752454778892) (lf 1843423) (lf 1843423)) (node (lf 1153060609606975724) (lf 8707908139066776682552) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12282290311) (lf 1135017068199903304) (lf 12282290311) (lf 12282290311)) (node (lf 141300197744817) (lf 8265069178910537269288) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638257831) (lf 140752454991910) (lf 15638257831) (lf 15638257831)) (lf 3227943)))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 1335431) (lf 1335431)) (node (lf 57728185999397) (lf 1080987068958376032) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412634141899923931268) (lf 918836590108311610) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905372803301) (lf 1062972119417978928) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1006739467) (lf 3252619) (lf 1006739467) (lf 1006739467)) (node (lf 16040583345) (lf 1135030261064368224) (lf 16040583345) (lf 16040583345)) (node (lf 12322920481182758551622) (lf 8855301948771138011194) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1080995317913796814) (lf 17181016076) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 7674638247921714299016) (lf 1080971123154092056) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16443187349) (lf 8265060162915189489688) (lf 16443187349) (lf 16443187349)) (node (lf 2023647) (lf 131955220676686) (lf 2023647) (lf 2023647)) (node (lf 16712130803) (lf 17181868148) (lf 16712130803) (lf 16712130803))) (node (node (lf 1261708) (lf 900827140072210486) (lf 1261708) (lf 1261708)) (node (lf 105015911276715) (lf 112160789856286) (lf 105015911276715) (lf 105015911276715)) (node (lf 1892581) (lf 1004410478975811604) (lf 1892581) (lf 1892581)) (lf 1157563659344281824))) (node (node (node (lf 4630814725) (lf 3375433) (lf 4630814725) (lf 4630814725)) (node (lf 97318121808009) (lf 927828394321231902) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259970569) (lf 1008918478260535372) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742795) (lf 1099000916973879352) (lf 7315742795) (lf 7315742795))) (node (node (lf 95117487743115) (lf 3539325) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176731336846) (lf 6862945483724127797272) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62128917192783) (lf 136351925076026) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192107241) (lf 104464745218086) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1253525) (lf 10940039198) (lf 1253525) (lf 1253525)) (node (lf 105015642841255) (lf 6862945487022662680606) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885001) (lf 1004393985495842824) (lf 16711885001) (lf 16711885001)) (node (lf 141303956283625) (lf 8560081975002093977638) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 319523) (lf 13087752250) (lf 319523) (lf 319523)) (node (lf 4362592311) (lf 864785697729937448) (lf 4362592311) (lf 4362592311)) (node (lf 7315726437) (lf 16376389748) (lf 7315726437) (lf 7315726437)) (lf 3293449))) (node (node (node (lf 9597689991) (lf 3391835) (lf 9597689991) (lf 9597689991)) (node (lf 1342130965958639626) (lf 112161729937484) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 7969930299079227113608) (lf 7527109351664846848054) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13429788193594314408036) (lf 1062972120760156228) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 43432789794823) (lf 11543904291) (lf 43432789794823) (lf 43432789794823)) (node (lf 16174817457) (lf 1008900884732313624) (lf 16174817457) (lf 16174817457)) (node (lf 114912724066449) (lf 8265069192104676802624) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303419117745) (lf 12348522552) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 6715326495144419672198) (lf 13087604776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953443865) (lf 1080958479173025822) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056415) (lf 1004393985764278284) (lf 2056415) (lf 2056415)) (node (lf 16980599019) (lf 8781713125362212110384) (lf 16980599019) (lf 16980599019))) (node (node (lf 11611185285) (lf 918844288233209928) (lf 11611185285) (lf 11611185285)) (node (lf 864796144299327646) (lf 9297996775047603634216) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16443547845) (lf 1004396186532397094) (lf 16443547845) (lf 16443547845)) (lf 3408159))) (node (node (node (lf 110512261111943) (lf 3342697) (lf 110512261111943) (lf 110512261111943)) (node (lf 130304007577765) (lf 1080966174814896186) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947084) (lf 112162400469046) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368016167084) (lf 17180983304) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 113810124955783) (lf 878288798956634136) (lf 113810124955783) (lf 113810124955783)) (node (lf 12550856883) (lf 102264782405656) (lf 12550856883) (lf 12550856883)) (node (lf 729159) (lf 8855355999663247949896) (lf 729159) (lf 729159)) (node (lf 1675407238955417700) (lf 17181425726) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 972878684850667656) (lf 1409187) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 16711688377) (lf 8855274911780210950174) (lf 16711688377) (lf 16711688377)) (node (lf 1585320401323098192) (lf 1004396184921784334) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 140754468897004) (lf 140753058463804) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 8486322021408760414342) (lf 13691543628) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140750441922744) (lf 136350717116456) (lf 140750441922744) (lf 140750441922744)) (node (lf 15503777959) (lf 122606955495466) (lf 15503777959) (lf 15503777959)) (lf 3244331)))) (node (node (node (node (lf 1597587) (lf 3195197) (lf 1597587) (lf 1597587)) (node (lf 57727649128457) (lf 1135039060579942512) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302198343) (lf 1080966176693944378) (lf 5302198343) (lf 5302198343)) (node (lf 136905372803273) (lf 1004403883919212594) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10403029131) (lf 3449251) (lf 10403029131) (lf 10403029131)) (node (lf 16040419495) (lf 774706007527112728) (lf 16040419495) (lf 16040419495)) (node (lf 131405666967695) (lf 8265042167208377647162) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856946225) (lf 114358739402766) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1204243) (lf 1134990677303123992) (lf 1204243) (lf 1204243)) (node (lf 134152768077972) (lf 113259898847256) (lf 134152768077972) (lf 134152768077972)) (node (lf 2023575) (lf 136354475212896) (lf 2023575) (lf 2023575)) (node (lf 16577781943) (lf 1153012775078117412) (lf 16577781943) (lf 16577781943))) (node (node (lf 1288046537603203086) (lf 1008906378532012067) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1126004372998013082) (lf 8265069173412979130398) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876131) (lf 14966669354) (lf 1876131) (lf 1876131)) (lf 1157561459784024256))) (node (node (node (lf 13221568645) (lf 3539273) (lf 13221568645) (lf 13221568645)) (node (lf 128104447385737) (lf 1116979578671136798) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035271) (lf 1008919577772163150) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960235) (lf 122609505796156) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731940485) (lf 3441023) (lf 9731940485) (lf 9731940485)) (node (lf 167130062790696) (lf 7600815246673852039192) (lf 167130062790696) (lf 167130062790696)) (node (lf 62128917192777) (lf 9298167921729048674362) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074449) (lf 17181261866) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3691192343) (lf 1080950779503992862) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651925158) (lf 92369580261406) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 1004403881100640264) (lf 761939) (lf 761939)) (node (lf 9445854497302812360888) (lf 8707691958588081111082) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1368227) (lf 1080971125435793466) (lf 1368227) (lf 1368227)) (node (lf 4228341791) (lf 7084369471799921393704) (lf 4228341791) (lf 4228341791)) (node (lf 7852630117) (lf 1004393987374891044) (lf 7852630117) (lf 7852630117)) (lf 3293453))) (node (node (node (lf 10134610055) (lf 3440993) (lf 10134610055) (lf 10134610055)) (node (lf 15772000427) (lf 136350985748600) (lf 15772000427) (lf 15772000427)) (node (lf 8560262142083443753096) (lf 8855274924974350483510) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 139104127639725) (lf 1071984269629177960) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9731956875) (lf 107214598701110) (lf 9731956875) (lf 9731956875)) (node (lf 106114751766673) (lf 6863008534118911098904) (lf 106114751766673) (lf 106114751766673)) (node (lf 132506252353737) (lf 131954281152576) (lf 132506252353737) (lf 132506252353737)) (node (lf 1990771) (lf 129754720993336) (lf 1990771) (lf 1990771))) (node (node (lf 10330573028832560988180) (lf 1135014319756378152) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953526455) (lf 7379517371482252951582) (lf 12953526455) (lf 12953526455)) (node (lf 1728667) (lf 1004403881369075724) (lf 1728667) (lf 1728667)) (node (lf 1135045111048913082) (lf 8707908135768241799218) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 10846928731713944436742) (lf 13422362691) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 35738356228145) (lf 9150449844055423057960) (lf 35738356228145) (lf 35738356228145)) (node (lf 7449944167) (lf 122606687060006) (lf 7449944167) (lf 7449944167)) (lf 3178789))) (node (node (node (lf 92919001325701) (lf 3211631) (lf 92919001325701) (lf 92919001325701)) (node (lf 1062946280693907620) (lf 918844284810657864) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912724033677) (lf 123157516910646) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007367613317292) (lf 1153011673687425032) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 79724190736521) (lf 819744752580083736) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308986035) (lf 9297996766251510611992) (lf 16308986035) (lf 16308986035)) (node (lf 679959) (lf 131954818023496) (lf 679959) (lf 679959)) (node (lf 16980549875) (lf 127557308317776) (lf 16980549875) (lf 16980549875))) (node (node (lf 2080595979) (lf 123156846370912) (lf 2080595979) (lf 2080595979)) (node (lf 106115288604825) (lf 7600923336363444011038) (lf 106115288604825) (lf 106115288604825)) (node (lf 193520556769360) (lf 1004407180038225934) (lf 193520556769360) (lf 193520556769360)) (node (lf 210014640652350) (lf 1153049060707205182) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 22542605918217) (lf 1080976073842098252) (lf 22542605918217) (lf 22542605918217)) (node (lf 1597507) (lf 9298239969427482083368) (lf 1597507) (lf 1597507)) (node (lf 66527500755017) (lf 1044957720505810986) (lf 66527500755017) (lf 66527500755017)) (lf 3211569))))) (node (node (node (node (node (lf 286727) (lf 3277107) (lf 286727) (lf 286727)) (node (lf 31338833174537) (lf 15033720928) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663171) (lf 927841590339813430) (lf 1663171) (lf 1663171)) (node (lf 66527500509225) (lf 1004403883784994864) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 6198790635083801870468) (lf 3482023) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12819243179) (lf 13691387980) (lf 12819243179) (lf 12819243179)) (node (lf 1062963875027697804) (lf 9150593966940080570422) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7449927759) (lf 1153018270757289992) (lf 7449927759) (lf 7449927759))) (node (node (lf 114910844559503) (lf 900809545872900120) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416606357) (lf 7600959361861928157208) (lf 12416606357) (lf 12416606357)) (node (lf 1777875) (lf 113263388508236) (lf 1777875) (lf 1777875)) (node (lf 1135043461982863588) (lf 129757942218856) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1532059) (lf 138550009159804) (lf 1532059) (lf 1532059)) (node (lf 1531963) (lf 9298023791147809767454) (lf 1531963) (lf 1531963)) (node (lf 140752589668560) (lf 1071979316391034894) (lf 140752589668560) (lf 140752589668560)) (node (lf 141304224686305) (lf 8707908152260916215888) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 2483101701) (lf 2483101701)) (node (lf 101716705222823) (lf 10201727000) (lf 101716705222823) (lf 101716705222823)) (node (lf 13893165191) (lf 13423181896) (lf 13893165191) (lf 13893165191)) (node (lf 9150666052579048063144) (lf 1071979318806954034) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11476885643) (lf 3219847) (lf 11476885643) (lf 11476885643)) (node (lf 16040583335) (lf 7600770210677578252312) (lf 16040583335) (lf 16040583335)) (node (lf 8781650092016033906830) (lf 8265060181606887161914) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695729) (lf 114359142055956) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12013707411) (lf 878301993499017246) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 138548666662936) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288921) (lf 9298276029010826690656) (lf 6510288921) (lf 6510288921)) (node (lf 13872496543863466164312) (lf 8560118002699601379364) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 105014031999119) (lf 1135014320695902262) (lf 105014031999119) (lf 105014031999119)) (node (lf 1423205656265465914) (lf 138549069316126) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1990891) (lf 1826876) (lf 1990891) (lf 1990891)) (lf 3285391))) (node (node (node (lf 13221666949) (lf 3408207) (lf 13221666949) (lf 13221666949)) (node (lf 8560118009301034123428) (lf 11275468840) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912455598217) (lf 16644407416) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846250155) (lf 17181696060) (lf 16846250155) (lf 16846250155))) (node (node (lf 11610988677) (lf 107213658325027) (lf 11610988677) (lf 11610988677)) (node (lf 12953460909) (lf 9297915701458217795608) (lf 12953460909) (lf 12953460909)) (node (lf 123709085573321) (lf 8265042170506912530496) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057856689) (lf 127555160834096) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10268893319) (lf 1134996726899245086) (lf 10268893319) (lf 10268893319)) (node (lf 1515577) (lf 819749700785061918) (lf 1515577) (lf 1515577)) (node (lf 1007699) (lf 1062972116733624328) (lf 1007699) (lf 1007699)) (node (lf 2056315) (lf 8560118009296671146032) (lf 2056315) (lf 2056315))) (node (node (lf 1315106069458231330) (lf 12886237248) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 12953575607) (lf 8264961092519480180776) (lf 12953575607) (lf 12953575607)) (node (lf 15906709733) (lf 1004407181514620964) (lf 15906709733) (lf 15906709733)) (lf 3293461))) (node (node (node (lf 40134926082057) (lf 3162467) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318390292645) (lf 1008906381753581622) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 7600923349557583544374) (lf 1679437) (lf 1679437)) (node (lf 139104396091565) (lf 1099008066416705644) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671497359) (lf 112163273441356) (lf 10671497359) (lf 10671497359)) (node (lf 132503030800529) (lf 100065759117336) (lf 132503030800529) (lf 132503030800529)) (node (lf 8855378520966094717072) (lf 9298167925027583557696) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16846315699) (lf 15838576700) (lf 16846315699) (lf 16846315699))) (node (node (lf 101715094462601) (lf 109962706837576) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719513) (lf 9150404802561591132190) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321741) (lf 1044957718492545036) (lf 6510321741) (lf 6510321741)) (node (lf 14020088513050138345532) (lf 8707746009480191049784) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 15503532199) (lf 1080973874818842696) (lf 15503532199) (lf 15503532199)) (node (lf 1441187619047669808) (lf 8265060171711282511912) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16040927463) (lf 1062972118746890278) (lf 16040927463) (lf 16040927463)) (lf 3326245)))) (node (node (node (node (lf 1597573) (lf 3506487) (lf 1597573) (lf 1597573)) (node (lf 26940786647049) (lf 16644595832) (lf 26940786647049) (lf 26940786647049)) (node (lf 11953940559313576148996) (lf 1116992774689718326) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132506789404873) (lf 1004410480854859824) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7379454317793767399558) (lf 3277173) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879637135) (lf 16644178040) (lf 11879637135) (lf 11879637135)) (node (lf 61028331806735) (lf 7527136375461634375738) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175194343) (lf 1153049057083326472) (lf 16175194343) (lf 16175194343))) (node (node (lf 114910844559497) (lf 13087473688) (lf 114910844559497) (lf 114910844559497)) (node (lf 16443138197) (lf 9150485864056349065240) (lf 16443138197) (lf 16443138197)) (node (lf 1777815) (lf 138552156323916) (lf 1777815) (lf 1777815)) (node (lf 974963) (lf 134156257230956) (lf 974963) (lf 974963))) (node (node (lf 10403094669) (lf 864791194952532022) (lf 10403094669) (lf 10403094669)) (node (lf 94905178124558541550665754) (lf 9150485867354883948574) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942181) (lf 1004396185324437524) (lf 942181) (lf 942181)) (node (lf 141303956250817) (lf 1153051262549065832) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 4630618117) (lf 4630618117)) (node (lf 128105521160359) (lf 819742003264143390) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259986953) (lf 1135017068803883080) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052578913616040) (lf 1044957721445335096) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 147335430619140) (lf 3441021) (lf 147335430619140) (lf 147335430619140)) (node (lf 1071961176731369638) (lf 9150296712871999160344) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 62127843434573) (lf 8855364999165921312826) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510795824) (lf 129753378816036) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10268876947) (lf 900809546275553310) (lf 10268876947) (lf 10268876947)) (node (lf 105015777091751) (lf 9298239960631389061144) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272265) (lf 1004384089891045384) (lf 15101272265) (lf 15101272265)) (node (lf 13872496542763149099064) (lf 1153052357497307172) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 999903581552427150) (lf 900827140340645946) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 35738356244511) (lf 9150666011339979096094) (lf 35738356244511) (lf 35738356244511)) (node (lf 1597603) (lf 15571083368) (lf 1597603) (lf 1597603)) (lf 3482023))) (node (node (node (lf 2617319431) (lf 3424599) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 100067102031926) (lf 1400875) (lf 1400875)) (node (lf 119311039013001) (lf 1135039059036438640) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129722662989) (lf 1062972120357503038) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 7527046280383705464964) (lf 89620802043934) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879653521) (lf 918828892184739864) (lf 11879653521) (lf 11879653521)) (node (lf 132505178595473) (lf 8855355995265201438784) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419314385) (lf 104465550524466) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10671546503) (lf 878307491728326696) (lf 10671546503) (lf 10671546503)) (node (lf 31339772715033) (lf 927836091842150430) (lf 31339772715033) (lf 31339772715033)) (node (lf 1007643) (lf 1004380791624548364) (lf 1007643) (lf 1007643)) (node (lf 1007723) (lf 8707908134668730171440) (lf 1007723) (lf 1007723))) (node (node (lf 95119098552453) (lf 1080971125838446656) (lf 95119098552453) (lf 95119098552453)) (node (lf 105015911309471) (lf 7379535391378320605224) (lf 105015911309471) (lf 105015911309471)) (node (lf 16443613413) (lf 1071979317867429924) (lf 16443613413) (lf 16443613413)) (lf 3490073))) (node (node (node (lf 110510650499207) (lf 3309923) (lf 110510650499207) (lf 110510650499207)) (node (lf 130303739125925) (lf 900822189719748666) (lf 130303739125925) (lf 130303739125925)) (node (lf 51132458639373) (lf 9298023804341949300790) (lf 51132458639373) (lf 51132458639373)) (node (lf 130307497500845) (lf 101164197019656) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 113810124955787) (lf 131954482741360) (lf 113810124955787) (lf 113810124955787)) (node (lf 11289668611578869858322) (lf 9297978751853001097240) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1728707) (lf 7600977402648716738632) (lf 1728707) (lf 1728707)) (node (lf 68727597867109) (lf 114361960628286) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 972861642219094152) (lf 113261241720910) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 136901614297241) (lf 7527109338470707314718) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827023) (lf 14966439950) (lf 1827023) (lf 1827023)) (node (lf 140754468946164) (lf 140750239547452) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 15503646887) (lf 1135017070347386952) (lf 15503646887) (lf 15503646887)) (node (lf 141300197695665) (lf 9298086847040151207976) (lf 141300197695665) (lf 141300197695665)) (node (lf 16577847527) (lf 1004399485335765034) (lf 16577847527) (lf 16577847527)) (lf 3309863)))) (node (node (node (node (lf 1597575) (lf 3440955) (lf 1597575) (lf 1597575)) (node (lf 57727112224777) (lf 1117015865977405536) (lf 57727112224777) (lf 57727112224777)) (node (lf 1026930679425286276) (lf 927843789363068986) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789388457) (lf 1071979318672736304) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2885787659) (lf 3375481) (lf 2885787659) (lf 2885787659)) (node (lf 16040468623) (lf 1135039057157390448) (lf 16040468623) (lf 16040468623)) (node (lf 12322785372643846045710) (lf 9150449853951027707962) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1974385) (lf 1153012773467504652) (lf 1974385) (lf 1974385))) (node (node (lf 936845489248256140) (lf 1116999920173121560) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 16443023509) (lf 8855355973274968883224) (lf 16443023509) (lf 16443023509)) (node (lf 1826967) (lf 136353267253326) (lf 1826967) (lf 1826967)) (node (lf 16712130791) (lf 6494001601647080685604) (lf 16712130791) (lf 16712130791))) (node (node (lf 10335977612) (lf 918841538581725238) (lf 10335977612) (lf 10335977612)) (node (lf 855786745484361882) (lf 8855355976573503766558) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925349) (lf 1044957719029415956) (lf 1925349) (lf 1925349)) (lf 1157563659344281792))) (node (node (node (lf 9463472261) (lf 3424585) (lf 9463472261) (lf 9463472261)) (node (lf 128104984289445) (lf 10604380190) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135754527527676485877828) (lf 1080976072298594380) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315742763) (lf 140752455139384) (lf 7315742763) (lf 7315742763))) (node (node (lf 112709673787531) (lf 3359103) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071961176328683662) (lf 7084306412609045069848) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 53331750395977) (lf 138550948364346) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419363565) (lf 114360350015526) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1220741) (lf 13087522846) (lf 1220741) (lf 1220741)) (node (lf 105015642841239) (lf 7084306415907579953182) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564270233) (lf 1004396184519131144) (lf 14564270233) (lf 14564270233)) (node (lf 136905641238713) (lf 1153018272770555942) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 352291) (lf 1008908577555300387) (lf 352291) (lf 352291)) (node (lf 4362592287) (lf 11544100904) (lf 4362592287) (lf 4362592287)) (node (lf 7852597349) (lf 2097235) (lf 7852597349) (lf 7852597349)) (lf 3178765))) (node (node (node (lf 10134560903) (lf 3318163) (lf 10134560903) (lf 10134560903)) (node (lf 10994736881380117200906) (lf 113261241565262) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8560226109437932765320) (lf 7600896327959819272246) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429788191944845590604) (lf 1099000917779185732) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1215988393071165446) (lf 11544060048) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 16174686353) (lf 1080958478770372632) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353741) (lf 8855365002464456196160) (lf 132506252353741) (lf 132506252353741)) (node (lf 9445818464107210014896) (lf 104465953177656) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1253401) (lf 1008898681950502947) (lf 1253401) (lf 1253401)) (node (lf 66524816023593) (lf 1116987276192055326) (lf 66524816023593) (lf 66524816023593)) (node (lf 1826971) (lf 1004396184787566604) (lf 1826971) (lf 1826971)) (node (lf 16980598971) (lf 1153051258790969392) (lf 16980598971) (lf 16980598971))) (node (node (lf 15369347237) (lf 927851487487967304) (lf 15369347237) (lf 15369347237)) (node (lf 1581121) (lf 7527136365566029725736) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 1004399485067329574) (lf 16443547813) (lf 16443547813)) (lf 3440927))) (node (node (node (lf 84122371432581) (lf 3457387) (lf 84122371432581) (lf 84122371432581)) (node (lf 130304007577741) (lf 1116994971833925690) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114897932) (lf 8265060179407863906358) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8855504637150434525356) (lf 6125057697579801018376) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13892706439) (lf 878294296514854936) (lf 13892706439) (lf 13892706439)) (node (lf 12282388627) (lf 8264979098121896673304) (lf 12282388627) (lf 12282388627)) (node (lf 974937) (lf 9298077857433082495048) (lf 974937) (lf 974937)) (node (lf 1675407239156768868) (lf 114362363281476) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 972878684850651272) (lf 1409091) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12416524441) (lf 9150422816960100646942) (lf 12416524441) (lf 12416524441)) (node (lf 1585320401323098192) (lf 1004399483456716814) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 210014909153390) (lf 140753326932028) (lf 210014909153390) (lf 210014909153390))) (node (node (lf 1384489) (lf 13690830915) (lf 1384489) (lf 1384489)) (node (lf 140750441922736) (lf 138549740404776) (lf 140750441922736) (lf 140750441922736)) (node (lf 9076870068535266164902) (lf 1004407181917274154) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260715)))) (node (node (node (node (lf 7158066364012550996100) (lf 3244349) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 711652313672171544) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302181895) (lf 1135009372222488634) (lf 5302181895) (lf 5302181895)) (node (lf 136905372803241) (lf 122607492366386) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11476770955) (lf 3473785) (lf 11476770955) (lf 11476770955)) (node (lf 12819193999) (lf 6715326495137909162008) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092566125297862) (lf 8855337977568157040698) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856913489) (lf 130851414065166) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1543675923) (lf 1135014318682636312) (lf 1543675923) (lf 1543675923)) (node (lf 134152365310100) (lf 9298086838244058185752) (lf 134152365310100) (lf 134152365310100)) (node (lf 9076798002143725928598) (lf 136355548954736) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1117028513516142774) (lf 6789194542823244169252) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1288063580369010710) (lf 1008906383028650038) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1126002723126591642) (lf 9298086841542593069086) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1925351) (lf 14966718512) (lf 1925351) (lf 1925351)) (lf 9482761497348356702400))) (node (node (node (lf 10000375941) (lf 3375437) (lf 10000375941) (lf 10000375941)) (node (lf 101716705222793) (lf 1134993977180651550) (lf 101716705222793) (lf 101716705222793)) (node (lf 114912455614601) (lf 1117005968829251662) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726091) (lf 127558314950716) (lf 15906726091) (lf 15906726091))) (node (node (lf 95117487743109) (lf 3473791) (lf 95117487743109) (lf 95117487743109)) (node (lf 1369155863667154984) (lf 92369177608216) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 114912858317001) (lf 9298239979323086733370) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192074417) (lf 101166881374256) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2080563219) (lf 1080953531370700830) (lf 2080563219) (lf 2080563219)) (node (lf 9076653869361651925142) (lf 8264898036627138740254) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 122604673794056) (lf 761931) (lf 761931)) (node (lf 9445854497302812229816) (lf 1153035865225297962) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1400995) (lf 1116999922454822970) (lf 1400995) (lf 1400995)) (node (lf 4228309023) (lf 7379517376979811090472) (lf 4228309023) (lf 4228309023)) (node (lf 7315693605) (lf 1004399484933111844) (lf 7315693605) (lf 7315693605)) (lf 3162383))) (node (node (node (lf 11208351879) (lf 3473761) (lf 11208351879) (lf 11208351879)) (node (lf 129205167038635) (lf 138550009004156) (lf 129205167038635) (lf 129205167038635)) (node (lf 5302231115) (lf 9150422830154240180278) (lf 5302231115) (lf 5302231115)) (node (lf 130307900154029) (lf 1099005867393450088) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 113809185431691) (lf 107214867136570) (lf 113809185431691) (lf 113809185431691)) (node (lf 132504104607917) (lf 7084369463003828371480) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709085524113) (lf 136352327729216) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986913395) (lf 17181376568) (lf 7986913395) (lf 7986913395))) (node (node (lf 84628054252196339615170568) (lf 100067102187574) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12416639145) (lf 7600878300367170224158) (lf 12416639145) (lf 12416639145)) (node (lf 2056395) (lf 122604942229516) (lf 2056395) (lf 2056395)) (node (lf 2072701) (lf 1062950674377441336) (lf 2072701) (lf 2072701))) (node (node (lf 10847144912192706764834) (lf 13423370312) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 35738222010417) (lf 9298023796645367906344) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047274567) (lf 1004407181648838694) (lf 7047274567) (lf 7047274567)) (lf 3195173))) (node (node (node (lf 92919001391241) (lf 3285391) (lf 92919001391241) (lf 92919001391241)) (node (lf 1062946280693907596) (lf 13422952520) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130306155323533) (lf 131953610063926) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 6494001586253917896712) (lf 1957999) (lf 1957999))) (node (node (lf 97316511015053) (lf 878301993096364056) (lf 97316511015053) (lf 97316511015053)) (node (lf 102816619585683) (lf 105563317338136) (lf 102816619585683) (lf 102816619585683)) (node (lf 974919) (lf 136352864600136) (lf 974919) (lf 974919)) (node (lf 139104933028069) (lf 129756331606096) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3959676955) (lf 123158389948512) (lf 3959676955) (lf 3959676955)) (node (lf 136902151184553) (lf 105563719991326) (lf 136902151184553) (lf 136902151184553)) (node (lf 141302345441489) (lf 1004410478573158414) (lf 141302345441489) (lf 141302345441489)) (node (lf 1720442135784570942) (lf 8781713133058793504830) (lf 1720442135784570942) (lf 1720442135784570942))) (node (node (lf 57727112241189) (lf 1117004870861127756) (lf 57727112241189) (lf 57727112241189)) (node (lf 565315) (lf 9298275998224501112872) (lf 565315) (lf 565315)) (node (lf 66528037642341) (lf 1062972119015325738) (lf 66528037642341) (lf 66528037642341)) (lf 3244337))))))
set_option maxRecDepth 524288 in
private def p28928 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22fc425c8871095437e3418494a16b0efc85a50dd86e605b286dc37307f5436638687510776435e3bc90d5a0ce15e2869c4e30b0d434607381aca19f1e2c2c250cd8a52432e300872ca19315b486050c787820fc283cc18120f115d629184bd0ae9416e7e383cd07360e74180905aa18b17b4314409d813a007a861c03900d63f0c82880b3032943060a883d31f3142fe1e383f4a17b183430a87530edd42762b6909ca177133c25250b9826a05c285bc74920b91db626b85808c2b18542d886590eaa1db285ac749214b42947cb5087904e20ac45c88630fa62184843819ea167415c09d8865033e1f6e41787daa1630bd438c83cd067d42be26c8582a15b158c3b7480d913a2032855c85d215322743e550a78e2e1c542d850a582ee417281ad035033d428e3ab876ea143209c41588b910c61f4c430819f213f150c2bc509d8a621612829c3b520a6418a818d031116d223644a888c9f4315c47d0509ba0c622dc45c90609f430f447d0502b8ae20f448155099827a0ee484b507da0fa1f4a84bc52702fe41ae7d6819e8fb31f6483583e4a12b03a42505093818613142318484a1230504825508f8ad2209c42c88a907ca15ec35487669d873b5c1ef8ec2a11b218c430508b86c61cfa837d06f0af13eb67d6815ca11304ec82540918846147a047c08f00160242449c5e70b8e224a843c4f90af11bee37d87030b61421617a83968ecb1d2c1d08764a1070bd41cd50818a7205c283fc17501360154828507d9172216283dc13b11721f4c0cf50798ae20f240a881aaa0ef15e442c907591721f4c45b9042a0e701ac03b8fc29683053c5a050718316036c0d450618f9241840ae4811905e2042837c3e320db2184835c863105541a629a861d0e8541262b685312091419e42c9065917222da831c713076a1de2830c12b0325417e09a8192a0bb1c4c1df8778a0b7098c2d85059879e05447d050578a4e15e282ac77920a722dc823c8b9104e0f8a816c569205a411c45584f7115a216c2bc5051826604bc00f50398ada40e2827c56d0b09413645688aaa0970ebc0bf819ea0931e442c250478e9240b43bc88ab208b22b445d50439f76067a81cc531207141060a48170a07f0bd419f503d8df21bfc2d8503b90c61f6281cc7830b0940de4308863114140d61f190338fa640c645c8826a05f0ecc1a68ed6a05b1d243b2502b828a3e820e4c035039117d61ac852d02c117ce2fa85f30a3d40a612e85b0a04f22843e7c8630f9d40962e3862681af026406b50238b92189a800c03f003d21fe320809f04e209923f9c2bd20021f7a3f4c6392045162e02881b30fd207842c58591038e407481147e983661fa43f588a5114e1f743f981c70b1a408a410c87f1041408e04c8254a0431c6480fc5350c461d0280ec7f10fb920ce42b8832a0373ffc3ee41cb8366072a80cc26904c9405e3b08654a02b108c00f47e18366026412887f5112a1f840e54fc581323f127cac6391f29404e0d985c3038d404604a80aea01f1f8444a881f07453f160d9825091271ad431447ad808e3f123a2c7ad11251cf639e850d0e893fce0db838b07b63fca806c3df057d1ee645387b88f431e84004500b8bba1a84304488b9116229c43944198806120420c47d182c21ece3d987d0a013157c24348918dea04b43d58890a00f201444a87f4a00b00ac057500388061062447c87f111d3fc67f883a4a003229c3fe487b8f5a21ea7ffc8a50fd11fb62f387350c4d1e963d287ec9ffb18dc1294ffb8fd222943fd41f38b62007c0f985b1003e1c747fcc15306853fde3fd82c0900f1fac400c8a70fe51e8e40087a310360e8a3d3c7a7100d3fd60c3839a9fe7025c1d182511fe31fc440d4bb585a20b545da4fef8fe21eda7f6c4030092176420a47c7880601242ec841683bf06d40ef47ab8f561f1a3f8c8a50fe1200e3f588a710053fae38c83410a1e1d027f4cfc3032d1ef642b87bc906322544184fe7812e02c27f2c8950fc121ae2df8031039519f63d2886b0b2519e633c85970cf93f8e45c87d295670d5c1a6835915653f861a8835b15bd3f7e25c86011f0d3f7602785e103c13f6e09b819897732ee43028c2c9fb3092c12285cd0c493f5e0ea8137064102a60c280a90ac93f5637185c90e0d3f4e1b883fa96731c2c396883987ce226c44e88288f630b8406081168c5f18bc59c8b8f0c062e323d7c89f11421ebc3d888390f9e10ec280815e9fa3221c41c4fcf8ada14bc26f8582968303847e5462f8c5e2d0c3008b408c5f18143038bae8c5b18bc2ca862c9cf708140fc8e7a9f9b15b4298878d0b093f2e0c081a89f6315bc7d84e0d9c1e383428f4d619ac2358c28f4fc9873e3f1e3ad87590b6111760c5801e88af117428584569f8b100c2ea84189f87060c0c2801e9f8314dc0ba4fbf831602aa7dec465094d3eee28187789f7315bc2108463097e12827dbc7571f6b09641ce4fb38ada131c7d8c42109493ebe3ab87729f5b1f4c45c87c89f5705fc3a881a107331de40bbc7d910c623020b6c1770a1e05b21cbc3990ac60e5a7d4c6370ca93e9e2e486249f4b030c06086769f47197433685b09f4306340d54f9f8a5a0d4c3954f9d87663e5a7cdc51d0a1a021409a837702e53e660c081aa9f2f05040cf40a18a4e15d204ec09d014215927cac1b70716094a7c9c1b30391) (q (ReplayFast.packedGroup 6 0x3ac08c51b18e921d8a8d3cb41020202cc05e91a6a35f43843bd51ad817a06628d5c5a10e0d46a60858fe8a34f3ef48d2c14b003d468e38591a18e921de28cfc5270af946762878fbca33702f47e1519985ee04a28cbc5310b0546563a883b9073145460c0819290ab16ec7c940098012215286cc0eb09493fe60f183428f8b07a47fc47a18f421f1285ed0370af942ee7f188590af9406622f84949ffb0c2c11283409fc3078c7eec2f506753eae42284949cf7118c25041d383c60cea0e8c1d303a2400a45cc05b0a3d22b60a6801e9157211441f46158c1a1852453c78121791ebe29587ae914b05fc455489d82fe454244dc52521b1221e1de8faa90f315bc85d41c98b8a072243bc1bf203121d61ab8fe090df080c73d486d84163f72435c1b71ff9218e0d9886a83bb06d40ee42f183720bc2179c1b905e50bbe0dc82ee83c306d40f04255836e0952128c1b704a1094e0db825284af06dc12b440d87fe1032207c3ff081d071e0d981c6838b06cc0e2485190c6214241dc8631075214e4538852903b229c40e47df914e1f7a434c8a710f118ee443863a8a0b22742824857913a226a427c8ad109d210645688408aa322e42a848139172204a412c82510e91f0e42b87c28f6b215c3da4867914a219a3d0c8a50f411efe45287be8c7721dc31d459390da164a433c8670b252156437859290a721a42c9455190a61542427c8550aa11416427850490a3214428251938e16449e3a8817f224d06ae0c0814503553e7e3868f9ea15f15b4857515b8f0e434a867c53722b540862b690ce8fd306dc3f44fcb86da40825a0c57116813ef62b88fca90c315bc7de44118806104220bc403082d1ba627886e8825313cc09441d9837607620fac1bd03e9161e2b685868b0715b42c144138806104a20ac403082912862b784a08b1315b42c44265837e0992251c56f0945127e2b7849e894b15bc25244a78ade129a181c1c1060506be2b881ae835315c40d441ab8ae206aa1e7c52f10c106c61e781b090ff06fc43f5191817a02cc8c7c01f20a2050c0b7518d8186065285ec701217a1cf2860c57121813e662b88f988c3314d4380873f0e7a1dbc38b861922c1462e0bf83ab22d54626341877aa30f19e48c2c6511db9460e2b88b41016603f400f814b1f9546060618190a2ff06742a68496a1a315c4868517d8a4e058485580a0a12f04ec84b517b81ce06341e881ad8ae206b2897c7810e0244bc3b7917122c145e601b8086a2ef018c0af51758b921c1c2d08626a2e704f419651718cc21c143ba516f832606540988137228f02cc00f50b1a1ea1f52838c57120e11106220851e90c315b426885829087218c421476d8ada1db23e5c37b029242c2070d05710c22174431889d11421f2c8a340db81b6038400f51478a5a0d6c0338607228d22ae09d88aaa2db14b41ad80670c0e409e0b090270e5945ae09d819ea2d312c48a151678e021cfa8b2d03107cd1f4e27c87d2a2c7209c1f251618eaa1d4c2d8515f8ac61dca41bc89d106d45762958160a28f451c0b0515b828a02040b75159895630d2885c751221516162b687870b0922de3968897112b22e445b8778900b22544025157a06e1cb2845c7190e02422a822c75107761c4c3bc4815a08a205283bd07722ab13e427b8398a2a71c041bd873ca1a715b486951518a4a1d441de9076a12b15c421084c92129453e1a8914d8e1a1cb28a5c0ad08e9439e873889aa29315c429985848fa70f9c4138829117222743e9889b033e451e281872ca28b180c3038c2aa287107421d48839136227444151418fa622e444b872ca2530d2488fc2bb07cd1ea61db870b06ae04ec2969129223d002600488570f5144fe09d815ca27b0b5c2708118a2670efc7cb5113879a444a7e8c51b02dd1f367e887cc913f1cb43419133113d44ee3168f0a908b22e442251398eae1c043b751378576296a89ac7870b0144ce3588885910e2212898c50f0a3a1cfa897c7170c1a1cea896c7050ee53cce7418f3303fa3c82895c5a3003d44a645c8827112e1f241f3872d043a0582455c74b0e16449a44cc899115540ce1d7813b07c640cc8255127877a0e6288cc52d2231449609b801e836315c40a8818d0361448e3c482d507e544860c39112a1af15a43a490d6a23f1f4c45b819f223b153c3bc511b86ba0fd288cc15d204e1caa774c6831dd122664568898a22f0bd419ec397050a0cee19d851d06790e661cc819ea22b0f04889c757210541662b89058a2230e841f1510f8a6642e2886c12b21c942e60a483612171442e38583b120a944260cf903307cd441e38587510ef14416385872aa2070bd41b0831ca20302047e050ff8ada1e4c86950fd8186046a87dc07700d6007a87cc78921ef0ba41fd41058ae206040d48b4101b60414828816ea1eb22b440a480b9172202a83fc1810ae205142998f991f9616141f5819520fe064a877c15d21de1f22879c187214643c618a8192a1b704d41b990db02da04240cc5073a0e605b2848d065112d213645c884d0a09411e1d99047212141b683683e6a1df22e43e988b71f2e43b62a7905ca1cf227487345818ada13742978580a1d7061c1ea50e98d421cb2873c85d0af1411e3e983a1208d43960c38192a137061c82f482f8e92426a416c82f1059438e0c0905ea0df15a41d0906ea1c3) (ReplayFast.packedGroup 6 0x8546df531b841a086c6e5416382c64a2298cc02d1f2520064008254a62f01442f082c11ff6078298ac3cb21a14c4e29990aea62310742588496a61f27e44fa801ea61b14cc0b8530b81f206c2984c2d307e133be25d8ceea60f12bc2598cf299df12d425e8ceea60b18f4339468d80ae058c97844258d1a109424f53038896172c01e8416a603148c258857681470494051801ea5ff148c2be52fd819a065a97dc4b50d064bec3bb84f709fe15dc8f48494a5f722fc460884b211a125427a8576a3bf1a0c86f871323bd4be629184bd24994bde01e85cb0896105297acf0d1d961a9c78452c98e164b22979c303063d4b860618676a28b0ba41fb4e7f8ba217543ba4e779cfe0844102821d1ced39fe8a2821703fe39fa8a2d2e11cf12ee65db914517723132978c03901194bbe1908127824e0c0a976c0ff021a1282975ca170c022782974c60112a14b9e2e981d8a5cb281497289e709762752972c4bd096e27f2502ca1513c212cc5025243a486189a81bd0370e594b8e03e8071003d4b861058f16a2af149430191570af14a0e3859282a5bf14942bc52dd8a1e0f2c7cc52db8ace15da96cc567097615da931c1410e1a14941df9263247b48f42bc47a1830e065a200c02522d6068c2a4817d02f60134282812d08021e8285ec525097a42f486552d78fe2094a96ac52d02b94b4e0c38194a5a3152c24a52cf90ae4332966c7c920ca1dda910c45f0d0611d49108776a597096413e52c98e5642443bb451b8a36053c2508465003d4b1e03680e302214b160c0819481b74abc06d52c38b8e092206dc0db08bb4abc0d781ad029e1172960c0dd01c6007a87ec4d521f9460e08b8119017a460a95fcf930c1620943f352bd896a493295dc75124994ae60368fc2a56f143c28d8458a56b109c07284a0a56703040cc50b1a1620e3a8a3c0bd228d4ac61e281aca55f052c7cc52ad8ce21dc224ec49d09d14aae22f8498a55309641cb5267827a499a8d2c14f2349437e25c845f083a437a953c4cd0b0d4a962948b08a5470f0c1fb52a18796039c0d7485190a21cb294fc52f09be162294ec4d90b0d4a6e328874b0ecd4a6607c81aca52f107465652958e264652949c0c105053eb60a08fad1f2d4a467f287baa51f143c827528d8cce0a0a945c3bb077e2dda944c12302a91136292844ca50f199c13e506b827641aa942c04720054a0e3898aeca50315042bc527f8efa419c2bb527d828204f4557477f89261dfa226c52d164110f6226843d0a3d17ae2f585e90a3d49ee34a82b0a4eb49d42505279a4ee14942968529161549de59285271a3949d6155849ea4e70a8425352438b92490a938c4bf090949be3328667019d49b6389924da49a15da935c13d02b949a673487611cd940de81b8576a4cf04ec5b352658996161a931c5430a820e62930c3c31f69497e12c827aa4bb09641cf425f84be16c292dc4d70b0d4966297904ea4af42448225255886a3bea400c8010ff9494e1d9814121420f8a928c33b06160912927cc33096e309a926c89510b1492e3328482a49314d430e8452a48f41343ea40a5814a007a922c075003d490e2e38774a07f03e4253404587820112112c3890749011638c8369207e0bd43a0833b063a0c6c02285cd044a076291fc35d247d4906854815aa47f0f1c891523da38a21628bcc05922f148ee1e1839aa473101c2b243f386ca0b941f9523785aa0f0c1f947c58c26458217fc1e30f8a0cec17f801ea46b0984919c1ed003d0cf61ae833ca07f143c28683c1207d48c67cf905d112e153c7f19132a45f203c406903b21db22f4876522d82fe0ef43a89076a457078c1235115830e4452914c1e504890cf61e082f5067a0fca913c6230e854896131839ca3b705fc8ed522395a6149c621418b86e22eda077c18b01de06a28e5c141239522ae4558474a443210c460521590ae20dc282872d087604e41a3921490a32144450521f8e26487628288bca4373f0c00f80bb032148668468578a42f0ddc0b6521580c605d2909c421093d4846459908d0af5483e040816ca3ff136c8ff520d8e2a1ba2905c0430825482628e8170a40f15842435205883a4062901c0e5003d4806061909308c603ce20b85d1090d03b607680f3003d47fe0618486a3fb1c8c76e51fb8c0e453a8fccfc3032521e634888789cf7034473d51f783ca01828fac38323e701fc0b651f1828a41c45a09050a3df1c4c8d0461b8c3616c28f6c5d9200547ae77e8eb703fe3ab27eac3191faa0c828f4c84b10bd479e2569018a3c704d48f151e5877205fc7cb518f828e463a082c1450209478e1bd816ca3c3016412351df909622fc3be51dd8cfe1dda8edc3bd22d5476609e871310a223043bb51d78d22127a8eac49521c21dda8e9c09b019d474626e852f0b05473e0a88fbca39b018c22c463f830e1d5c31f51cb82fe4652048c7490e16472a02ec05d012118fe3b8876f0aca173c31f8676a3971a0c3bb4835a0ca20d28e4c71b05f21ba28e3c54b0eed47167f1906521db43b48995113830e444a8ccc70b0eed417682e90911f3d05360a69198a36f0efc8db905ca3871c2c3bc514d86a645328e0c421094146fe8b0876ea37b1c2c86b51bb883a125a304c60910a621ca8dcc5310f1a1622456c153115946de460903b034546d629887830b11128e07584a2a367))) (q (q (ReplayFast.packedGroup 6 0x361499e8de68063379499e8d828007195c997856f0ae20894412800304e2027c018840d00d20afc3da80fb053e01546a083db1a7d1ed69978657044a209400182710062103403482bf04b21ed444783db1b4d01a634e80691a8d1ed63da901b0729103620682c10d3a351a447cdab0532366a3dac67f057215c40ed85e31caa077c15a8d8506461a741ea83d7057d0e560d981c9038e16ec2df8394881b042c20640698ade15b434b869d0d4201a427584511cb5163e1ed83dd1c5110ce0988192806309c44128031081b0b04034c6a30d3a3962018c027038a1f943da8271104a00c421580cd081a040416080690d3a01346c2440d8ade15b469584e8806303346974003a65e195c1128825057221a413e80030fba1f947ff87f110661ed42c680310b8a00d42c7888f081a10cc6ad847f1a5d356e6fd8e3d0c721fa47ca82551b02392c0029339054a378a206c40d08ce34bc16080690d4600146fd8d438c720952697c56f0ada1394695c6970581223e031856f0a2615b4284842b08aa116423f86c509d20404034804d1add163e01880350b8a20942c782c10d46223c23f80c50ade15c46fd8d430c721fa412a8d8101264c9a447c56f0ada15c434b86a309ca37ec6a186390fd209546c080930d7f03f4993458f806210ac2074031806218e46fc4003838a000c0e3458d8ba2112e0218418806337e471c87e904aa3e546bf80051c924ce41528de08007170c2dd85c50b1e16342d980210002000c01380310d7e09543fa8805089638e46ca8e57061e388c1c682f28897120420a844b0f5a397c97b8d4a889734bc2258d96904b06cc3ff87fb1fca1fc40e481c5038e000401380310b6616342dd85bf072a09c412a86bf9bf2363c2409284872b35d472d42258cae0ae49978869050609ec112869705821ffc7f281c50d7e071a112cd5f0a2614542b685170ae2142441281c7044a1f7c3fe8d6d057a0f5c1ed83df0f3a35846ae8363072a0f52412c56d0b76170c6b38d6b1ada1cd43b587948d7f16ec6b385c51aca009c6954225838e1f8c3f38821111e20946b68d5b1abe15b435f8d6b06361b846ab875f0de21c843ce83d707d608946b14d578ada1e541ba879a8d7f15b43b587950e421cd48058d668caf144c28a85170a121afc6ab865704d20a1c6b04657a65e355c6bd87dd0fe21afc32b90171ae6162c7328d7d052e3942732c2950526361a6b9ce651ae5405e6fb82951c01399604c82550c6e4c8c13b90168caf35ec3ee87f11ffe195c31c87e904aa001499c8d739cca0a4c1468d729ccb35f41478dde9aaf1afc99788691ab2382c732827d1bde355c3ee8fff0fe24b5c70b82a70556375c2c58d76a5af18e43f482551aee001415293391bad399635f8e0b1ab24cbc1388e150b7e071c3ee8fff053e0a641508d771bae385c72ac0512671390602c801e948b12b492646bf8aae15541d58fb5265e1afc6cf82691af61f747ff8a45050a0a246aa8d4f00a20772522c323058a0eec5224e03877e29826ffc3bb077a2cca522c571148a2cd235fd32f10d21afc6ac8e0904fa37bc1c58d570fba3ffc3f88f951c2e094c1288591000a02640f08d770552375a6abc1b30a26145428b8509039207148098e0d0062386424087ad1b211afe9978d570d7d35ee0d981c9038a071c01385bb0b7e4cfc6ba82771aca34ae9818d2a9aaf15c416282c70cae355c3ee81c70b7e39041c59333179935d66a393031ca9355e31c8fff0fe21fa47ca82551af6001414793391bb9195e16582c7059215bc2b68d5704ee37fc2df8633038e1f9c43d8d750cae1954233869b09d237ea6bac56d0ebe1e6c70146bfa65e1afc73292d71bfa16ec0e387dd1ffe0a5c6ba82911496375299ec05103c14b5e96b80d10b160a4499e82771aa94cf699e86371bcd4b5e96b9341052e36129a0c277052e353a99fce5b04ee359a720ce4104ee357a96bc64b0c6e0a4414b933c9ccb35a47008e5d1c8609dc2dd838b1cca071c31b92d68d7f4cbc35f8d691c02390c13b838b1cca18dc2df933ea5af4b5c3ee46bf8ade179c35a86bf0d2a0b1414882970b2e18c4313933d1bfe37546ba85bf00a2071c3ee8fff03ba0ca46f987391c054cf699e8d851af616fc1c5933f84a640740e3533d8132162c12a8de70fea16fc7f281c68d6b179c2b7863d0d6a1a5299dc7a503c14ce62f181e0900318e4400481d903a1ff299bc13526494cd6333879ca4570d7c9155333876e2cd2998c8070fd14cbe4348d98949701442f081e094930d741a14a45877e2eea521c56f0ada29145248a43096a19a4525532d8622065a995c557032d4ca62ab855505ea0e7a80bd0171c9d4c9e02a80fa948715bc2b68a49148a12b452153258aae064a991c5130a2a145c2848d591ad20a546b050179cca0a9c6f348018132200415e4db1826a4aca434c1cd03ae15546a8826d04f209cc6ce8db11b4e367c9918da307be21a46d990170d2e1a9c6d78dbb0bce189c39a8db50ee61d845fb50179b3e369c6d183df0c6e4c92434c6370d3a0afc3fd87fd0fe221a4129838d1b420c346da85bd202d4c9615f87fb0fe209541298099071635bc1558daaa647369c6d88d9d0aae155418283131b420e7c6da8773071a1d845ea5321805a071298dd31b1c5e381c1088dc2a63f14cc827531d8a721d0a98dd31b1c26) (ReplayFast.packedGroup 6 0x35e60fb8e091c52086c10c82011c7e34fc6f08ddc9ae70d143f0c3c707e11cde2aa85530d1619222e4cd951bdd10667f8886a868b000c2b883451c921cdc20c8e0b07aa0c8c3f08e110b9239ac186831705320a9c6c445c99c2215c41ea81f7263637ac2e481ef0532189c6b9827c8fc339242b883450832382c1ea8737000635e498d8deb066a0c6c39a8e1a88331cdc72483450006378c3f08d7908311f867ca8003068a392439b8de303ee380498d8deb03de0a64152833504fa0c6418d90250cd21eb46e487e11b3138067ca8003068a392439b8de3064639ac14c82a7066a362418b8e009b13369c6c48da11b3a36cc090838d0c72396c1294f95868a36aa6f1c57107aa378c7284d798e6e0e541a28e6b1af236aa735c7371c5735ec0014d7983ae06ec2aa85150a1207bc0f68299054a0a9c6bc873f239227242aa85530ada16c4324865b1f461e6a6bcc1d50376155c2aa8553062e05344e486fb003e192413c80aa88331cdc724834500064c6c6f58de31c560a64152833504f609f418d85cf0e6a374c18c803f083237243f0c20d0b8a00d47148df31af238741c687e09c5738ac1068dc68e6f39241a287371cd638067008d8f8ada363a735c57106c63e5239bcd9f1c920d140018571062639ac1b1873707aa39341088dc69cd70c4c6cf8e49068a000c2b88e6b06c23e561ea8daa9cd707dc1c28e6b065e36aa735cd9b03f23662708ce011c213996016809509d2072a72fc26d0561378e0fb857107aa382c71582010432378a72dd00705dd396672c8ddb040a38ba72cc20104363792728ce2b04363932724c5550aae09641cf8e490616064a6bdcd7b1b3d392672885550aae09641cf82fd03824ca41c3800303ee4c6c13d827d1bd6171c72485ed03ea002c00b85b10c6210646e48d990b8a00d40e587dd0fe2094c6f7820f1a6d39462aa855704b20e7c18393249c9734c41078d989c9319147134e478b4607c400f4e2d9b7e34e410b8e12816b00dc02c808703ea02d48954e278d6a163c15885ed03e9388e28985090bda1b1422a862a9c2315b43cc8e1a8b1f016402a82b0868b155c2aa83ab1f6a176c708858f075615c41a283b7076224a2708c5db0756145428b8df5068a0d0c19f81bd03da0bdc2ab9325032a04dc05c801e868b155c28a8517264a06541838137026202e41a281bd2465383612e827c9c0315542b68dfb8ede4cd43b94df9a05209f26fac57113560ef44964dc98a26145428b85091b9238341068e2c8bb715c42ed81c50bb615c45ad8c53877a314a431cfe510c537ae6f58e071b7e07ec6eb4deb9bd636f41068dda9bd708040fc8dc29bc7377c6a08de18bda01640fa4dad8c6e09526cac26d032d363e3cc8dba9b0f04ec8134d85843a34ca6c1c02d0395360669982071b7935fe06081949afb0fb46dd4d7b9b3608046d14a498a2a145c5244d759c6a08046f54d738d86386a6b2cd731aca35126b9c21d043238ba6b6cd6b1bae34e40fe8dbe9ad735ac0fc82031a6535ae69a820f1b7935a63418db29acb086c10e8d3c9ac7155c2aa90829ac3358410f82131b9535866a282151a65357e6f387611bd5356e72d87611cbd353e9348e469a5f34bc6a78dbd042237926a7c20503f2372a697cdbf1c2607fc6eb4d2d9c221b2470d4d2b8aae4cb2677c09714870e3412883a38fee20841d1488f87d636ea434c7132395163e2c78e0907b2381a412c3d91b451fce3418e6a8f6b1fcc99046bf8aae065232bc5692459176e2b88591876e0ed41d88b5889d34a44057449d8ada1dac3cd40038006155c206c0ad03290e566d38d9f07be368a112c0170b6107161df83bb16d5013e027933880d30f54146834080630ca40ef4003a65e21a432b82b90006089401381c50fba1f7c7ff87f10ffa00c403482831ad21ad41ca8d6680d321a499786570006089401381c50fba3ffc3f887df0ffa00c41388068857b15542b6840c80d315542b682bd05820f5c34b80691cd610363cd879d0e021dca018c063057206cc13e827b09d210342c886b50492127431e86b50ade0b0434b86950bb600c44368d9a893b1ad4031856f0a2615b428482c10d2e1274062810108b636b4677930717d9127652185710ade026c07d804b0c7a15b434a85db03c2378c23f849c8b2315c47218de9009e07740f083230b22094c1c3838b1ca20f541eb82bc881b103415482a5057a390c1ed8e50881b15c42068e431b0e3f1415e8387071a0e2c1eb8e271ca20cd41ea44e99bea380435a8dfd10da37541538df707b60af2112c0030cae0ae49978869044a09f413d84e91b6519162b785710d7d13a62b785710d6a13a46fe8d450c8a1afc6c146458d6a38fc2c58de5054e103472687fb07161fc47e244e98b76071c3ee87df0fe21ff42748d371a7e1914696858b1f8a34d41c582a71a8119162b686450d2e1aac738847f02021272322c2bf07b60aac6a044e98b76071c3ef87fd0ade15c420684e90c8a1afe04d86be89d315bc2b6847f0d72042c27446458b76071c3ef87fd05821aac6fd8d810b16378a206c63d0ade17c46958694844b000c997822504e235a435a8d670b76071c3ee8fff072b0e5414e8d54872b17840f080510546353a112c0030cae4cbc1ca87df0ffa0b041ca87dd1ffe36cc034c6970ade191414e86950546176c2f380310d4e)) (q (ReplayFast.packedGroup 6 0x7bc0de8dbb057a1e6c7d18df51b460f646d3402b8aae15547da40239b76000c16382cb0aae15b43ce8d5706c63edc2ed8daa8007000c011802b01260c4c05ace4b1b3d024e6cf802b068a008c1ba835d000607dc04980b5043e0a0a05ac55701264cb40114093816a00ac1a2802306ba15542ab926107ae000c161811d037607540eb8305062209b4192821d0126080c6ec8ddd1baa379c1c68d5f0831024e28a85550dd20d14011837506ba000c0fb80931c7e17b40fa8627002e1cdc2d840938a2a155437480b5068a008c1ae800303ee024c6a78d5b1aae17b439b822503e9024e28b8557025202d41a2802306ea0d742aa9261000607dc6c48d9d0712024c72983eb1cd90e2672783eb1cd1024e2de83d701260e941c68da0812718dc40d88230fe221ec43582551f520e3404986971c4a391c31343259a7e352c69b8d471a761d841c68418823b35ac13e8299023a083c69f8d411a9635cc6a3411d9b8a04746e342c380560d14011837506ba000c0fb8279043f35ac0e185ed0b8e07d4313800b1c4619a480141c3838635141078dca838708446c240b580460d142aa876f07d61dcc0158375000607dc6cf80b50386087c10e8d30843f00ac00185c9041e35120e1c5ed148502d601183450aaa1dbc1f587730056000c6b581c30d6a1724102821d1a6900ae6cf8dbb016a1d7c00181f7068a008c1ae802b07d6355c1928311264902d600181f7068a008c1ae802b1bc2087c05a85551b760fac16187730d6a3662161c34500460d742aa855724c236246d5402b8056008c44783448057087c05a834500460dcc1ae800303ee155c28b85c9040a0e240158dc70586377a1c4c34500460dcc1ae800303ee155c28b8dc51bba0b0e0dd81d5060a0c4402c812903ea179c12d8e468057087c05a834500460d742aa855724c2000c0fb802b0c8a047415682b300b217c40fa411d8aaa09b41388dd10ee635cc6e6402b800602d410f85c9040a0d14011835d07ae07dc32481bf04b61aec6978d5300b20a6c14e81f51ae2373c2d186a105861ffc3fe88050f72047418383a30056404208ecdd1063e370401c86e10712007c08e82f28d7734ac0114649868a008c1b9835d000607dc2ab851704f606ec0ea8305062204a42f38d551fe637522f3c05903ea021c2f88e4701ba0aca2e4c34500460d742aa855724c2372c71f8e4d0b9209bc13c85e68b9315546ad87731b11087e001834500460d740e18552816b02d40118313068a0d74001821f1b3d154e0fb8d9903f208446cd8de11b5d0e8e0fb8d8b03f208446c68de11b2d02d60118313068a0dd41ae800303ee0fac05a8789064a34bc02c81f50b2a46aa192cde10d861aec1418645056902d6011834507d60c5428b8557061204a4189837306ba000c0fb8d570e0a1dac13e8283037e191405a8d2f0fda0ad210fc1f71ba607e41088ded1bc2398a011c5550aae0d14930800303ee15bc28a85170a120e8c2e481bb03aa008c3a08743061a0c5c3c781290c9238247038e131c0a082410f8dd71a7201642a9833f1c1607d41c483250be2315c62e86831c2d192628b8557025214541eb81f71cb2359402c85531ca20cfc0fa85f11c8e096c15986451af2192410d85e78bce37f2324c6491ab9154e02c85570aa6145c1e38299054a07d48408e47016a02aa011c0231c56000c0fb83451a660f1c2f68dc903e9192670e8cef1be5008e715800303ee0d1469983c70bda07d402c8017054a0a9c14c8d790b92075c0dd83a31a7237bc70b8d7701321fa43fa87f9111a1ef432482791ab2008c05746498e4215542a98e150c921bec2d88e190dba1d842de86f08d6b09bc35a82ae9ae71d846c44d6788be1d2497d4d3387e20d122e4c345000607dc2e443a3868a000c0fb83a30b934c6c6f585ed0b9201643f081f494871b0c81245c98b92290c6df82131a71290e10c820d1a6517267038dc3041e34f21d1cda3074609e42e4932a8bcf3fcc6b345c980061724100821904360e8c1378d731af215542ab834524c20c2c6ba835b06a2179c1d58a4307160e246f84a43a61229822f3c5550aae0d14930800303ee290c2f3838d266e2b726bac30b00061724100821904360e8c1378d731af215542ab834524c207dc2b88d7518be2d9c1de8a43071a179a6bac30b00061724100821904360e8c1378d731af215542ab834524c215c49458003069e15542ab834524c207dc52185e7071a4cdc57d45e79c4234ec71285e71bb1290e6fb8d371baa37f42f3c2a51c4d17261d1827904de000c6b98d79068a0f5c6f78d59012e17241858a431c0917261d1827926550e8e0018d731af2155c1a283d71aea0c3418b85e71c2a38142e48637071a0e8c12945e79aea179c18b81d703aa155c97e90028bcf000c1a281bb03ae35cc6ba8317061a145c2ab81290bce07dc28985170a120fc41fd8171053209fc05a8d650bda189c31586cf08a9179e6ba8557062e000c0eb81971af639640fb826d0c8a0ac42f386270d76378a6bdcd7b0402080c69e4d7b9bb6086469a4d75800635cc2aa87731af2367c6bd8d751906368c1a88d229af707dc6e481f51af5378e71b82011bd937266d18d7b043201646984d759aea1d84718821b0402356c2f68de69aeb38d46ba821b0bda356a6c4c5711b1231841df8b789b1315c41de83bb16d1) (ReplayFast.packedGroup 6 0x13bc20287190292147a15ec09f10ed0a961ac92d48517073418d424181be1194250423984b2075c13d42338c26186a05ad0672089024e0e880b50126008c6a88d990f6a367a0e8c1d100062962115c5410a9e42ca113c7db11861dea0e8c09303a2089c00180b5176e008c115823305320a9c6cf8d6f1b3a20046d942338126074400180b5176e089c11580690786091401b806d0466027c2c542378a5a495c8a64233816a000c2ab858b08660e22115c6450549089e0e8806901260fc2110c3c310fd074600180b5031601a205ac069012602d46f58d6d06ba1ee205ac09303a202d2103cc1124c6312a0e8c06903a20d7404987b883a301a4049931b0fc2087a0e1c68f0d1616c2094c1e3068104760f183d48127024c6be8068812736ac01180031842024c1d582d3023a070c5248129077a380a094c3ab0386292416a82cd000615bc2b88d9d051604a45998b5f16ca081c34183ef1bd2074471942078ade15c45af87f316c9070e1428d9c823b155c2aa83ab073a0a141458d6305aa0b3416980030ade070c1df811d1b6608845e18da31b36081c0fd82091a6236641618dae84431a0c53441d1840e07ec1048d491b9e0b0c72e41c38ade15c40e1812916bd070e2b881291ad22d92094c11d1b460ca46cd411d87de36ea049c5570aaa0eac127839d00d20b4c6d3838b00062942034c02300063082015c417090900a6098801e80470f5c01483951b76008c03480290252047401181f71b760e541eb809300560c9411582870526162a094c6b51b4d047601180291b760e541eb8237023a024c192802a823b008c01483951b760f5c034c2d10939008e0148dbb072a01a435f83d700061924011809303a20f5c01483951b76000c35f80690c92008c20c80930a2e142408e8737038605c418781288047155c2aa86cb00460bac19285e7057a17220e8c0410de102de0e081bf073d00a605b837900d21afc1eb85570aaa15b401490f1032636ec01f83070f3a1e641cf8773013e49ba014cdbb0d7e030c05b837907ae15b43cc875f0442089c1828311062608ec11c81d11c3e364c7228e3f1a7e38e437081210b6e00a4448422784420f5c05b83790ada1e643ce86970d7e02f406181f71b8a089c35b86c30ed61b243308e431c7e112c71e90030bba38e42188035257d089e1eb80b706f215b43cc85570aaa1452110c3d7016e0de42b687990ebe1e7435f80bd018601a411383870aaa08cc11087731c2a0c4c18a83a91b7e3644431881e84431a5c0fb86b70d861dac3308d2d1c2e384c70c90030bba16dc70784310c1621c44398fff0fbe08846df80351f25088611082391bae34e40dac1b510d908ce1eb80b706f215b43cc875f0f3a1a5c03481f7070e0b0440e83a8844f02dc0fb8241047e089c1198d9b1b3234c46d781b5004e16ec436901b1f2504a62ab8555025102de03480b70aae15540c98307025304a41cd42bd851a0a141ce41c3821245e205bc003176e0af4368855306120d8c1bd80690d7e0e9417d80b703861ce470d40b7837a144c2848037043e0164046808703ea042c2ca8e4708a602dc801455386120d8c15e86d11b32083c2a981c30e723532184c2bd0da2192403483a506120bd43a287b98aa6367a3a2c3d7038617b46dd85550ada1e6452187728387070c71643a58aae15541d246d180d2155c2aa8305074b0e6c14c839e857b1afc00182bd006e01046b68bb6857b000c32483a5057a19242ab87391a5e0c440c945f1a1420f9a15ec003176e01a41eb85550ada17c43ce8799057a34bc3618773062a439215ec30506220c4c15e45f180062edc1d2cded1c3607e410182051ba635341618e62871306fc13285a9003d0af600185550ee60c7c33081d880d30af42b883d7074a0f54034836306be0cbc00185570aaa15b46dd87990be2064c878831107121dca2f8c3d70ae20e941ea806906c615b46dd8799057a155c2aa86cb0a2b43c43b942bd8ae20f5c1d283d500d215b41b1879d1b7501a62b883d7074a0f542b6806903ee078c28a839505260b446dd82bd0f360c9411b858b9ade366c6ce858b1b31127624e82bc8a2b0e94143839480d3000c0348bb688331b4415e43258a2a15b428486cb0ed60c92034c3d7074a1afc00185550a2a14241ca8069051a106439b804103b20c342e987730e8217c220cc3a507ae0e5403483ab0d7e000c2f384188b9317240848ddb1b8607f469e47378e6e1d146e581fb1bc91d1610482151b791cde6ed8e2f03fe370a378c5d703b10e961d28daa8d77010497343a580060e9235ac8251b5519260018bb6889716cc2e285c30b7e395c2258e668be30f5c6c745e78b9a176e02081d88b9337ac0848d81042607ec69a44198ae236ac6cc8da307aa07ec19a8d9a854b0a9412243a58ae20edc1d88b48874715e42b389f887131b0c6978bb6868b1d143f3433f82fe45aa161c5cd05850c963a0879c858708f4112c03b03b1087e1188de082530a1c1cf40698a2a145c2b88068823b35846e18d3d042e38ba049c5550ee600ae28a856d0a121e643cd86d10e81008e2b686cb0f35000e0018023052635bc0018023052a0a1c6ce8db30fd2000c16382cb1b760af413b82750ada1e6c3ce87010fea3f946a88db51b32170c6c140239b5600ac0118003058e0b2c28a856d0a2e176c1a1833f05f2)))) (q (q (q (ReplayFast.packedGroup 6 0x449a6e3d20b1fb6104a6e2c3a120652ce61db8db509f22ce23e9c17f075e1f4c6de4dc3a26e2eda43ec85310f936ce7f190651b6537060c3875724b935260e6813d0e1a215c4068d491f3e0cac09586eb05da0c7a6dfc13d21dd36f60bf83af221136d638583b707ce4424413854f112936ce1db864fa386153c8b5464d8c9e19344294daf876245946964dab9fc641940d0854f2385369e1e68fdc9b4714b41ac872c9b0f14b46c3489991321d8a6acc45f083a3562265c4cb0d22160c28584a49b433d7c79e838d1eb1359609a8d649b3f031c7ed4d9d8b4a06fc2d5927a9b37061405c81949b330d7c0e682449b2f1014277851e9b27143c8c7489181c607b44484d918a0e14440b84d8f8a1a48226c6c14700c1108e071842323ed362e2b181908c93192429b8081017a46442ce85a52006189c95b40ab830a11940554d89838206f41a04d858ac606526c1c50b1fa1224621180608c93020444886489b03116c22a85cb200535f602a8037011535d60c28183026a0ddc0b680371ae9227e79f8f5b071a3dc2397c18303820c0c2d68fc289eb1a0c39786b109ea3eac440472f8e16227a394c72909ee1cba6bdc70b0d061df487092aa9af3052403f836b02e935de1bb91f29aeb033c0e686e386420c64371830290c303c44304d7385762eda6b8c925124e007a6b7c14700e605ba6b6c26104b2033a6b5c5330b0601dc03591a89acb021490b4d63826a0ddc0b84d61a51e06ba6afc193026240040ca4d5d81d613248e04aa7896e2a9425484bb095a2ab455380eb1ab71a447d84d598e161d4434191d49aaf42b46bf4d53a1ca4b4c01f8d529aab14bc26385829aa71d5c7db839d04c2033a6a8c683095e1aba6a7d065109a35362a391c29a9713342c1850b0a1e12842b081a88247053c091801e9a9304f4386852d10ae42a44068d3502be0cb42fc806303b607341244d47818235fc9598d41026e3f0a6a2c6030c022ae26a0c2cf258d34fe10293169a7b148c8654d3b828246da69cc1bd1c8d07161da81c49a6f113493b4d358a5a4532699c5d5082d34c63a4906282c7015c0b141c98a5a4a920d9c1b3039134be29990209a5b1d441d891c291471f2485487b320ca20a4451877d21d20f9a40cc749076e41da322c38f103243d481d88bb0c8915d62ba84bd10be221435944958962107424a45519fc61d2c825817f09fa1542695c32106321b8c3834cef88be4c4233dc2dd0cf5315e1d0929a900b3b0c1ec83db1d7d20060c090d08d6b060498a467b818209fa0e8c2eb21f21fb40e88195258a05e42b1880519de1e1462b8cef0f0a07440ca8563100a05e496282eb0806101c4009093090a19c426a893724f243e4506859b0b46189425482d307e20eac69586b50cf61a3a695c5a30b521a544128f0899df07440ca856321f2100c20385a90b46166c2a983fb0ede1dc417187010cee490c24284d517723c2a402d0f90b52166c3c58553253a19dc3b8467ba17645aa1d1c0eb09c907460e8878b0b0e04341fd41d1a1f21bc467781d10e8e030c06087ed05d6100c2d1859b0cf6066c40284a91a564b944b2817f07460fc417181090c4e115a695c407080a4bb424f84a105560fc2402c19b21f21cdc5998407080a34ac97683f107560e8c2a1817f137e20144dd4d2b833643e4695810d07e20e8c0bf89649a57168c2d48695104a3c02677c7850f6b1c043ba467b8cf607442b190f9018603043f682eb19de0fc41d593150f6933be1f680ff035a248a0e8d0f90de2030c3f682eb0ee61dc4380878b03a205e40c08c57a6120e8e1d587b50e6e45ac7f18b3310b20f1c1d189bb178721a44d04b338a4e28223dac9331286251449d892911ea159c25d852d0f69074620384ef032607442b247ed85a627c20e8c31703a119ee16983fa85d719ec87c85a90b3604d486d81990f161e1417587ec8cf7003c20385a90b5a10142d1859b026a06640b6920f23e64acc061810901fa042c0ec867b07f61284190870720921e3c972869513ae20947c54a4985ba4a4a521c2e313e30f0c1f849d7911a2622448c5a30b3618ac3458626911f100c20380c309b612122a5c56b0ec6152c23a80ad033122364b68651130521de257922090df0eac1f8486d880e101426680eb0941218e20184050b46166c29784df08a611540418626904b25c4341898290471364242481d8eba1592402c70b24991cde48187510e6d20062018407018612223f9c56f08951fb63fa87ed0fe51fd609a81988fe703044bf47ed880e16a420285a30b3604d41b98199241e05b48f980c30c4a042c07e810909421a5450783a5141a1ee430192e88f733e1c7a4869d1f111ed638592ba8e8b13542424737922e244c48a8903121614942b384bb0e160ef492646f18b52166c7d246d18a2a1dba35fc5630ee11ad648b860112111a3e9758a148d1713841c443139cee0c4c4378f1b041e3a02324c403080a14dc22c464582fe186e1de90428b93140c0cf458b8c3e092a2a9c2dd07f514562b181928a2743e40cc849d832a0c54856444b880e13bc0c384338eae1592218c4c3072910662548309072a0e961d284ad096e275a1d2c9f1096227521cac403080e492a1c4c403080a020429b8454864b199c3ba43139cee3a1479181fd1e690c26201840524910bee29c908a85d74acc97042c18a72) (ReplayFast.packedGroup 6 0x4dc18a876f0e8e383c926418f831e144c51f9115145d144e1748e231c122da20c7c18f147e28bc292856706ba15e442c906522460eac8e1875116e1063e09b813105d22e9c3c490f922e2144c1ae8315031e02cc49289270ede1dd46af875322c221fc07181c31a720ac2120c2411552257438685250ace04ac1a9813d0e9204c409b8a3705d2383c2bb924d10b221741d5906510ae42a44308d3502be0c1c188837110de018c1cb8b3d09c2046414d8e769c1f24dc49a84a9096e12b45c48e0f173525765548a370e1a04ac1a9813d0e9214942b382e916e20eec822924d117a12a4854815f16a2018c4ae424196c228dc3a4870b0a4a159c098813706ba21841d5924d095212dc2568935126e2e245cd842116a21ec412092029c5345dc08d4de58c0e1eba4aac9551bca38a2716c4ad25b5383e21082411c1e007a715c1411bb20d4c85592d49c532c844aa83530a5a0fcc0958df29c0734d40af820b065937ce1df8dbe92ab0fcc19e8df31c062552711c7891bf925564aa8ae69c070cf41f98df312aa380c1ae8e22913322643954e23878204c409b82f5072e0cec0df890f2469385604f80ce9c1f039403781189c07255470a4c8581be480a4aec0c102352556292812b1bb2216442e9065215244fc1a38c8512aa25743858ddb07562184701495d8a4a04ac6ec885d215244fc1ad8347078204c409b82f5222a0e5c19d8fe1037e257491a4955990a14940958dd910ba42a489f834712aa1c2c86b83ab261229924aacdd90a4a04ac42e90a9227e0d6c1a383c1026204dc17a839706763f840df8955246932162b38e0f1bb21494095813b10ba42a40ad8063227e0d6c1a3885920ca1c2c6ed919307562f4416a8c849be72c841f9833d026e04c47118df318fa0bd41e08397067606fc50492349bdf44643758dee9c4f42a40af4e239c46386c62d923f197938961e387892289388e4528cb09be70d7463e4a298d92045a307c7cf227d0fce6f9860f07e637cc8728a289bfb0f0c8a24df98b9e1c1a549c7d721d9299e1a9870d10ae20347cf832b0dd60bb418e4a39884e129a514c86919610fce6f983f30c1f28e49598b528567096415943f39be60fcc307486185d20fc2307cad5256628a2251c4cf0d22128a1f9cdf3067a183c1f98c7d06ba2bac09d84671bfa464c09d8cbd193a1e24385916d15262f4a1f9c86106ba2bac45284671bfa04ec64e83f30e1645b21f9c35d08ce37f44dd89b917a60b941e381e307e60cec17c8c1b039a48ac30b86110d8637e2430ca672566302a307cdf3067a2184307835d15d6119c6fe8e2194e6386e09d919295270f1c1f9460f9342267c644878922e2299c27085151c36144c0c987710dfa02f47e1865900de16c43078a9290c337cc43092b318ba302a430cdf310c22294539486188ce37f453340f790c2129407b801e90df2e2430391ef10de2cf26f9cdf324c63882553c751154e4932710ca3725662d4270fc56721cd38762b385789c371e243684e1990b2385e83290b69c2338441264e158ace227457a4df39be60cf2709c1d50505196e32d85b09c234784044414d83060532707c89d18b1382e07b84a69c130d748634e03a24629b26f9ce031be5381e38591c32346376c3a88afc9c070d747014e05877a441a701c3c705aa0fc2700c4ad151137f61ae83c11b2a0d741e08df49bef07349154d95830e0bd41cb8d95063137d60c382f5072e0c640cb809f0082033a6f9ca65256630226f8c2d507ed21be1b8886e9bdf1e248514deda3e2433a6f3d2b318410cf66f3833c9bd701040e680ce9bcf06045058a0d1bce2a326f4c1811f3206b404d81229bcf2d048b74de58a4a159c91e4a938b1a115a19eccdd067a2a4c5d14de38102378609a90dc9baf14dc1144d6f8ba24a12692c421048132e63858b64845300dc1f88343021208a402c808a867b0cf45d1493f87560fd219ec33d1a35226e83291a2867b24fc19e889a990b078c928433d867a31761ae8aea96530d6c76e433d8ad61d7c3908795067a48b453a493f913615ac292857910ba42a45948ba9025624fa5d4d2b3188924fe5918c7f06a644fa44dc89b176234949318c8b06ba2bac54b489b927e226a5b2c4b72499192629b80811ade19240b74a3b830a060c09a806b21f61cbc509c1bb063124fe5098a9306ce250c49f81351476417a549d09b1a36159c9168cb29427284c4a1893f026a417c1b98a3b82da060c0c290fb1475284e5b28a13142a04d482f837302da060c0c290fb15252d962b3909b18b92bae1e39308955b3f0c8b7489b95d62ab45d485670a5a15e442e90a9190a2dd444d8b650e16216483287510ef20eac1ae930914753216642911516c9321609e835315f3443496a4aeb95f22bac57c8cb90eae061c09d870b1bae32141a9922f077e0cac176923a9baf1c2c6ec926310b241946ed83ab030e1d5c1ce825918192be688a8af90276375c2b38dd910b241941ae870b113a376c1d5930914e9377e29681610e5a018c2fc824a95f3445457c4ddd80de116a65ccddd197221a46424ddd8ace317644e926318b9376e11587789bb3159c82b4b29a4c629a2575cb2924c62baa6ebd193197137561de92ba86cb0d9417190c69ba744fc6e8d0ab20ad2be65948af90ace22726e7c2bb149937366cf91f89b97061c6bf4dc98276)) (q (ReplayFast.packedGroup 6 0x19e46cd81271f9e0b740608393068e0c4413d81bf0c8219cc2ca859b003e038c08b8111099a01640e486970d2a0ad43d6c3ab05311c966f290cc872703040ca817905ba3f3c1f883ab07261c94575862a8e4b468c460903b1f9e04ec1ad81a517a22f8c06884b91ab2045c2668bea8727072414cc70b234622f442b90cd0e5a180c5f141278dd60564328812b06e2049c3d682d9039a0fc418d827d07560bb41278299048a018c76e872515ea0e4c40a91a28e4b1c941d58353102e0e4c1e38c58872705fc3a58392902f04ec92088169067424486647ad95a6229460c47299f9e1ca4569835315d63022394c651184e12e47b584cd183212e46ac8c3a824f0dc437581590d2e1d7c23387210cf2169c16c8d9b024e0fc2307c03302b21a5c3af8721089a183c5f88a8b0c061ca41ae8c7d10de453a394c2d30b3d183e019815906e21a5c3af872118860b642cfc79507f5144e301872d0c1e228219ac03302b219442b5846710660cd4289859f1e1e061c0ca83470d2e1d7c33c82710f5a1d1c3b188af0e16215c44c87290a5a180c55f47ad860e0e7a2cfc56b02b2194428983470e161d244ae83bd113214b457a4513866a05643288f0f02b21a5c233875f0cf219442b58a1f119d0cd641981590d2e1d7c23387210f5a28bc8ba83170ca23be47578f070c02180c2894127826204dc0e6831b0382049c19a8245048e171c339859f0b524914312483382b220cc1d5856b0ca22572419c3710b411b761de8a508b430b341f84513806a171420788330fca3e4a15ec6410ce5063e2cf867282b304ac0ac834706e2063c15e8bf306ba2c8c63f870d027642dc1df88bd0a26215c4068e02831f05641a383d70336063c095879323a243fc2d082df07ee0d741d583c30392289c09d91931b7e31622d0c3d70336063c87f8a5882b30f5c0cd818f02b229a415e812b0dba16844928b231be631fa2d0c6dd07ae066c0c7815914d224942d046dd87ae066c0c781590dba29a63c982df07f505660ac8c44924b0f0488b90c68c572afc1a88ae68b432c8c1a98c7e8b330b1c3f0451391361f220acc3d70336063c3c98512806710940198a6908ce1d7c31590e50332064c0c1815906ba15ac32885990b420dc41a38179015a1c8438589250bf218b42978d550b0612a45588b1d0e924882558c70b0ca215ac296872d0e92488444b8e1718f524961ae837121ca3c441f5892515ce2afc1df86031ef5249645290b518b116862d3827925e516663af867906ba0dc40c98185030605e40cc90e50e422ac4067800b008200dc18f83030b32168431381f51e220fbc189892517892ac61ae837121ca3f3c7888aa787d61c8419c8aa1877e0ef462c43398c5a2ee47bd433780aa021a0acc1990ca20c8402084670ebe18ac19c831d032615748728aa1256609cc0e683f1144e15b476e815906b6023c043805b156214bc19b4aa1864219445508edd0e462b4c0ac82c31e0d2a863288f0e94d318ac87286dd96462294659433984f219e2019c62b0ad61d7c23387210dd628bc019834706e20d748ba83390ca21b743d1c6031e0d1b763858749113214b455f43398e9231fc82e8b22857b14b45914033884a1c843af81930306119c0cc8a690c5628bc8728339059a45d42ed8d2b06321b742cb85990b660c0c3288aeb00660fb478840338332439415e8651032606141eb846700660b1c0678037176e180c79582131d1900ce7b18eab1ebe3d9c7b68f3d1e5200cc301838b201e3e4a2edc5d704e6176a36ed0e5067218ac16386dc82b33aa40ac8e728dbb30744528ad686731c843af819303060664233862b145e43941eb83f1067219445509175154e0c342eb804103b21c1c13686dd0f460f1c5d4860306b60d447ae8f731e820e3456e4ba9957e2ac61a988a517751e8e7558f5f1eb2368409087a305e52a9e3af8721178d2a860c2818315622ea40208fcf15410ce631586eb154e1d241f883c706722c8a5e3cd2b063216641e38302975337ac558cd2b1faa0c641238599066a0c0a553c62b17512a8655081bb0bae1c1c2d085ad1f4e3f0c03681e504952a866958fd5049a166c2ce92b8884b10945454a9f84d23852534c5d5146b010c8014a2f8b4e37e219cd05d14d10cde19c83370a3d287e1d5895d913622a48d8492784ee19e22d3c5990b4e19ca467c2c707e119861a9835b178d18ae1eb819b0d2e063c3c991d121fe07242898371011e1984513879306e2064c0bc90e523a218ac16f83f7075641ec44b8d35124a181c4348c9a8c5706642338193030a43fc067804100160dc41ae8347030605e487291d10e42233c375831f060616642d0862b03ea249416a8312924b0504386919517a1233e386872b10df385c44b466187ae066c34b818f0f26144c1ae8ae707ae066c34b818f0f26439487f851306ba2294530451385aa0fea212d2b318850fce2948cfa8483362487d418f867a0fcc4aa8ba10482063c5588789084a1d5c3b886671539109650f8aa115621e242928567228a0eac212870d154d10965588789228a0f1c54f418f848204ac0c7870d06a604f421285131bde28fa289ce23174d1096292870d0ace144c5188a3f119e23443c48e1f1f3e1bac3ba876f0cc21d1c2af91610776493425484ad084a28d2289c70d0a4a159c1748ba70f1243e48a283ab0262) (ReplayFast.packedGroup 6 0xa942fa832b065a1b8409081b492f7255c54f829906b204ec4bd82b91b6925ee2f983591c36316c3d48a931a922f4a2f9c3af0be5255e0ac8a9f22260a648898359027636d409d82b923260d6438587a911322f4a0dbc1e31b31056654f8159076e06dc4ab838719121c341ac813b0a5a0ce43278927245e36fc44b87c90dc204841968d350bea06d617988030369255e0ac81b719122a7c1ac83b7027600cc3908aa7156232f46de904b05721f5c56a838514cd06de54f80330e42255c4bd82590f323af40db840092af2a7c1ac8dc502b20edc0198aa7156229cc1ac8dc518b604ec39082c901822ea41c28a6712ad2ea61ac8dc518b635244abc7d71f3a05e40cb4159953e0d640198721175205641e6879912ae0d7c7b2415982b22a7c5df82f5079a0e5c12c897b92f610025dfca9f06b237144db840097530edc54f4b2985ea4aa256ac359027637148258c891a921f5a558cc4b1b8a306a4abc7a917f6255c2004aa7827604ac96a87c91fc60cfc6584a9f8066336a526d0a925a910061ac813b0a5a1c2c1db87490ef2193c45e88c10f9240ec2fa840102b928ee1e682b48c9f3f8c832864e943f0ef41db8c928be70ecc62d42e586b23712019c72100660b946978533221e04d41b98de1213605c40c98199006e051c397831d063206ec2eb8fc30b5a1c1a2a5c6510a9516562f981f4831f16540c7481d8b4616b438f8d968e5306f46ce46618b5a16a4203881c8bb7166c2d1862488cb101c2329050856f2a7c16391d3056d169609a81991bc200dc1b982eb1475109609a8d771ae910462ce85a5037a06ec3128246846b08d42ed42e580660b3609a8424806700cc33082e508221ca43c590210a5e1a5c39082cd1a8a44ea166c371059a287a3d6c37105b20fea394c0330cc22c9c208c2e508221eb4810852f149a0d1c394852d1445293634b90210a5e1e2c09d8721143e0b343168f0b0c02180c76f8353177e44548c98bce944729fc53888518c0227c23d6c41115211b3602491ec88230b4c7e782e508221e2c50f92a7068e0dc439487210d2e18b429686cd19362f8c30189f08d9b1804730813b0a5a1c2c4f8929710a110467e786cd08220d1c2968bf71a02180c03384b90e1627c43968de5221a32da208cfcf08223402366cfcf1a020dc420845cb9a823f0a208c3f108220f0c65b44118c0214b44f8835315d6320a1c9c41308223fb401e85cb04990b961c987ad144628ac591878b204214bc2c3852105ca1b343ba87710dd61d1c2b181930e160c541fa83ab157e470c45e88570e4e181c5844a2385d22c8a3d6c3930f5a40843c5852f059a0b4c54685870a5a1b343b887570e162b541ad8b288f5b0e4c3d68a23152e1e4c8e88587011e1b4c5268aa71509288e1748d208f5b0b341c9c3930f5a28ac8108a1f0a4214bc1a383710e522afc5118aa114491eb687f8b2287270e4c3d68ab120421ca42978371068e1c2c2968ad5165329c45508a7e95ab04ec8938bd095631eb454b879325461c2c09d9127196d2a9e30380671d1d1eb61c98371068e14b487f8fcf0f5a1ca45f98cb319fa2a8630389f0948739fc20847ada1fe34821c9c52d143e1eb486390e507e20fec09583ab0f260e4c64547ad943e1eb43c983fa943f1e2c1fd49f18e161d441de88b68cc319840198a1f13e21ca454a4a1f806619844f887291b96312a394c18721ca4b4c183872893e319841b88347089a0f5c0cd89550e1627c45e986030e5a0d7442b8a9318b527c63858371068e1d441de91c3117a215c396860317e1205618a8d56802300440c2916e8cc327c4330881508ce0b1c14c81870786354a4f8c2d30cc125764348ae88cc319845904927a45e0efc19548af8e56225c7f19065223a45aa330c9f10cc2388244cc1e3039a366491580630bf2361a228c4510c5919861f883c3102a0fc41d581d1089a22649598d7f025605e457586611c363eb462d466186a619844cf8d469133386c60d481587ae066c4aa8033102a2a52437c1cd0641205e977831a902b0b4c34b87210b3d1c6e38e871b1f4501d6708807504991eb65978e1b197d1ca63ab839f073608841f587708e4b14b409d815e83d301b40f482448c1f06ec0df827a86732cb49188c88866b073413d42999836386c56a41599c3632f2093c50d0a1e0d02019c033066a183c3928339024e061c0ca803f02b2119c18382991ada0e5a14cc371068e0eac1f5904f24b2148414c4725824e05643948725124a4614315c62b06b60d4c5e24729824e0f0c2d04725824e061c0ca81590d2e1d7c233892713e10e4e1a98dbe8673049c0ac812b1f9e372c1c987ad06ba0d1c34b84670ebe19e40e486510e421ca43858339077e2f145738c710972019c39247ad8e423f3c34b83930c5a119c3af8dcb0cf2061c0ca865113e204347ef8be316522c221c9c3711485049e0ac812b024e20541c988170ca221bc76e82c715a60d6c4528bd08727205409381590ca21a5c3908fcf0c5a0e4c188835d14922a9c44c8f8e8e530d1c3d6439387261ca244cc601184d205609588151132205e1a3835d144e2a8440b4899902a0564093812b0d2e119c3af8679058e21ba40bd1a3117a42a440b486f87e20eac43791a3118240ec513835b23b62f42437d1a3117a42a451388178a5a44fa40ac1370262056434b84670ebe))) (q (q (ReplayFast.packedGroup 6 0x2fec6f78ac68ddb1ea46e7460b879e030c26c918d0236158403c80f381e61212179c2f30dda2b1c3058ad48ddb0aec5978a970c1714b4835840182564aca17bc86711110bce6b98c4e837301f41eb8c6115fa2264655807d071e1f5c7ce8179032a033460f41298dea222c305407d87ae1c840cd8129076e20ec3cc8ef5118242346f2807d07aa0e1c0dc909b164106e641d88c1211a379445e83b70e1604ec20081b5133901f60dc8135213620ec460908d1bca06e41b08edf06ae2fc40f181491b1e05b46c4807d00e20d0417b8eeb074213d417941b9907623048468de50dda0bd476981b908022c82376c83b118242346f28551136e100457b42f39376486c6534121824214946ba8865105a217442b885910163f8c386834d0766050440789571f3a0cb439683e703461bb40bd80510bc20814179880303c104866d081208ecb4acc61a438f8276324a090c5251aea216c826885910263f8c2b4817f075e0e841c7411f823e04846fb46b388c613142434635819a29622a8c3a11dd504a609485330aa22be488785730066426c63a8869194915467048129221e154431a8da114c918d60948e09221e29c42a8c5330b064c4c2b985511b4213d46524551a6261acc2b58c74871f1d2c3b2855120960e440d0838f0ece1bb431a813f0132352417846b389be133462c8c7518fe31c43598c7a9c13426c0944af989ae160a4d9c361208104a657c89b315f21d241db870b1c1e384457a8e0909ae05fc1d0910b224e19142c1834706ae04e4176850d02522afa57cc83b117a42a470a835902762be270ace0f030e06540668ad29c231c841eb8797253a289a707c57309ea2c4a704cae71b422bd2701c5c503951f663ec819e9bf312ac9024df7a162412a6f7c525076e1c2c09d8db3045637ae42c909f073137962928d749b9f0f3457e4be9a63e160c26b879697c32f8467a860717d12f86301860117c136fe06681989b430d348234d8784863bf2407c70d02820cac407908d2076361a6cec1872319255e4ab889711423f8c8468d87a13e3e726c0c0cd032935d62b485789a93401c12a4d3f8e1a0d341d98141065a1cb41f38d3f0345351e7668e75041e3ac2695c3cd1de90fa615d83e899271c341d981b497730d341ac8aee94470eac1f341598a4a0d349294033806613d40ac81351bce29ea27ac159059a426c88781350a66160c39084f509be138c9598d771a56309c2948c19177227c227ac159059a426c88781350a66160c25484671926064c2c28199084a13d42638a231a570d5c1a68bc49447288c54644f594ca0d345468a8909ea291a649c159059a443c84d8c93069a2992649ca651522411c53846b38ca214a430086b2991704347634a2394fe14a451146b38d66315a629c3bf18a513d622f82bb0c0613d2458c8b10ee520e61db883899130ddc4374bcf979e180c64f4c4b879a078c16882b490731c2c6da84f91071306e09a910297c704d48f94bd1884213246c046498c9213846c04b07876e0f5477a42cd859a0562421c14906c205ca252c7050dfa16c20acc03302b22f4444c84a5144e3f3c265889917c6210c583870b076e12bc341877d117e212c80c850123262bc46e58acc908722642658be310862bd425c8d5916392ff60f18248894b22645138c1b09492fce8898ae6894b22642658be3099a160c287850d0a1621b47e7819b15ea0ebc5fe834717e63bbc1ea92751b1203ac2b084a51afe0a5476291b31ae601b48b74c1b9b9622645694bfd9132132c5f18fcf16123f3c0e4885097e712e45844be3a2b62c8a5e8c03317a20562458c64b2295132e2658899164d20e641c872a8997132c7e78899144d20ee1db91a285170bd414544cb97a2226441d8a2709962c240e488b110862bd2458c6010ca215ac62b86b31639132e26587210f2e4a9a41dc4cb11322c8a265cbd11132132c51384e31076210e6e58ad290772bd42b5817f07421d2c6968b09163a22ec22f84ab1c76213a265c8990996289a359c41d08be12e445488b311622114421883b110a125c23a91430d6603440568063057204425e8c89915fd2f1e3288a5e96530f345944bbf880a4052451c42f0a0922664518899030e0d6409d8ba98a5a36cc8304a6186a6444c63448a391462262521cbd914830d7c0f18da6914729ec6e58c20913329e454f8e1b14862ea47e78359027614b438583b70f5236d445788a314820ae437592d514a204ac0e68899063e298417689269753290c1ac8ba90e160edc3278897219a29ba5d4ca4306b204ec296870b076e228c32792d5112e04ac86692b3182529d644b90cc9487290c7e7913514e9290e5df83590276066c233870b076e1ea432788970f92368c2fa8a7514de29043c3843514863da45d48f78977f456c6594ba986be0f5256acdcf17f929e656a8a9f06b204ec70d83b70c9e1f2496a812b14f24acc60f4ad593662a7a414c82907cd26ce1ac8dc513661002457c3590a5a1c2c1db88ae899703ac26540f7884203da558c2c51bed2a9e16281b6953f04ec8c98c9094e7213c3ea4a67899a4ad24bdc6671f5d255e386834d0e551f4e15d86030fa507a61af81cd05b607a20accb2100661c840ac897b12ae3704872830f1f5e4cd48514957953e25ec1c38957076e1c2c09d8c0b054b2a4c0dac35910ae42a44068d351f3e) (ReplayFast.packedGroup 6 0x2f042b4905705c621641f883ab0c9d01766ce807d00ba3192168c04d004a0d1c03e872103360b444aa819d0d2e167c171862a85a30d6c1a9807d18d2017603e8a42809b00941a9804d14f2017463e81b9868e2baa02ec353068e15a482b88591fc62bac02e918d02f203841d581b90c55017602e833f18a906e617183f081c315a4859405d87564c22026c02506b60d4c1a3807d0e42066c1668dd910b23f8c02e89550d2e038402683f123163162070c2dd05c62eda02ec2cd1bb221647f1807d23b63242012c02500ba3674589805d089a009403e87210ad62bfc0ce844880bb01f4168802501c22bfc2268b13231a060c0c285610aae15740618fdb15ea243c4868fc31a8224340618721157e2a8458484d5177e01bc243845b21fa044c174805d0bd24092070c02500fa1c840cd856b059a149457f89550d2e12ec2bb885910ba3f8c42b8af515a605fc16e80c1009a2b9c386814107721cb469e81a50c062c240688abf01060442026c35d0b3d00960268d9d004a0384684419d87820d74430879507e90386296910d065d0136168807d004a0134070819d0e9e04ac09881371a12030c8c68185196205fc09d8c7d077206e444b88a11fc61f3c0d2872501a2018c169811083732824503801f18fa34d42fc8d4117e206e426a8bbf1bb90676296833881c30094026852d0dd9013603e804d18ba336a026c52d00fa0cbc0958c5d1bcd0096296813b00fa066c233856b059a3764197885910b621740958fe31082413485492b302c200941778c2112aa066434b84bb0ca202b433c854b08ee11d476e86ef0a9a118422f8371033a013406c87c11062103c07090bd0e1a2f12177c52d05dd0b4603e838f05a210f46ce8b13071e0b44290856b08930b3403e872103362bfc57389550e1a1a5c25d857710ba215c3968603157e0dc4171859e887b1c8429d843d08922bfa143d2b3050d1126589890f121a030c8c68fdb1f8601bc247443d8e4214ec290819b0ad60b3457f8955097615dc42c8af515ce3f8c0bf814107722b4c0d282dd0182034408b844f02210b461c784491b3a0b446848d9d24c631d2168c4491b3a1c8429d85210a1e1434284850700fa066c2b582cd1bb20cbc42d812b10824acc0cc80ad05a2255434b84bb0ca219e423a8edd1dfe117c1b8843d09921e8c5f54449871e1c8429d852100fa177419c86ed1a12030c26a918d0ac2121422482d321f91d3e95981990e9b030c61a46ed8ad2415c197885902563f8c9598199018632948f28c048bbb0e3c390853b0a4201f40cd84670ad60b346ec832f10b2216c0958fe310824acc610895503321a5c25d8651015a19e423a8eff0a9a117c264916b18f60ee4656438f871e01f42ee87210a762bfc58980c309aa46342b084850892123e24790fc8bbb0e3c390807d03362bfc1ae84cb92aa1a5c2cf848f85ba2b4a1c7c52100fa317419ccde70256336c197c5691ba50bbe03e819b08ce0b346ec885d215244fc09592b318420d744aa8697230d0b4603e8c20850f06640618ace840f0aec61b41e98a5247ea0dcc3f318fa47ec67d413f8182367c0ca8561090e1214337841680fb04fc84d807d03d2094c5dc813f040e0f5c2658187032a2ea458d80cd15b504fe103857303d204fc03e83d70e42066c1ea81b906ee0b44817848e837307a403e8207037221a470d8aee840f07a409f807d07ae1c843cc82071d9a0b3c17742078e420f5c3cc813f040e0ddc37a8ede84a704ec0a08aee840f01f40f4828707ae066c1db87210f323bd41ea8387027e07dc10381cd04b23ac475e9013203a094a143c8af0672498c577425384a63f1431c8ea105563c4a0f4c1e9221e0a1a168c53317d10a1e1db872107ae1e6477a813f03ee078c75c82d11d9a0a1c14a82931d7a3c4c75093311ca90b4639083d70f321bd416841e9865e0b441ac807d1236247c09f83d715b6132c6cf8d9b163636fc098801f03d228aa197c2d106b204fc03e83d70e421e641978ecd058a2b6a197c07d05a20d64596813f076e290415c85250e16381c57e88c1110e227484680d10ace15f458d84a914560bce061811685a304fc1af83d70e423b7c3cb832f05e60b4475f432f8e420f5c09f835f065d0bce15c813f06be01f40f18b270e1604ec6d988970f92377a09fc13f00fa0bcc5e5886917aa426c03e813f17962a4c434838f158d0bce3d4807d164e426c17983d700fa0edc09f87a9164e14cc2b9872103360f5477a879715f232dc434848f89ea31e2179c13f00fa123c1ab82f28b274a048e1448f9796498c5fd42f3827e0f5c39087991dbe0e1403e82ef00fa36c410342ef952a498c536413f80fa04fc1ab8bf6827f0bcc1db870b00fa0f5c39083e71b5e36d441c8b39104e20ac27c813b027e16dc8328dab211a470c3be85410e9e1d342bc82ef06c20cbe76f910f0f310bbe2ee867f01a20c8c5968ac715fa246448e86030c0e0bd42c98b2f16221e9c26e8fb305de3b442478b1e85e701f419782f306ae0d648878ac685e70cbc887832f076e01f4376817f232613e409d82f313e22b1c8e8860716211bb603e86ed0a5a1ea46d98bd50f92443489f46ed958e2bf437682f525522b6a197c3d70e421e6419786f587be3baa197c3b70e420f5c3cc8ef500fa3b7c1b0832f1d721bd43d482050dda2cb429289f08deb)) (q (ReplayFast.packedGroup 6 0x47466543df9f9e0f7a173c2e709aa132a305ceb103f23ae22fac5bf1f25164e1668ede89eb133486c442f83c628ea208c5bf038d081e031824a80c3081c230806087bf030c26c918d0ac203ca173c0c31afe4acc33885610ee61224122c0471a65054e3ce8eea823b37640194061804a018408e834d06b22fca08ec061048a054c6e58d9d0c7e2c8c08e8033159d047638590bc80c309141738359076e0d341a3820702a610ac390819b07be1e742b9803308460b3c305841109b6242c571811d00221424456806d01c63f64214806085cf09141038153004a1c84173879d0ae610ac21180330c7e10bc06184d9231a158424384850cd6105a217c52915e6214458b42e783363b7c1af8b06853312f42be4245840e0a641a38be3040e0b9c14c834d06b20d1c1ec82cd004a2fcc10382e709b6066c1ea824500da24344878508848b1c2c12242cd8dea3b32122c2e703c6092c12286cf0376046406880e3110e240c28442998532426c1664401912e164c45042cd840e0a6403f82e703360ddc6bb8ebf0c563b5c1ea81491af2078c286824b1ffa091214cc02522b6054c29482990dda0edc200870b027636cc2a588970f9215242a78da30bea470c217921c85330a64012915b02a614a40cd83b707aa3bd437686ef027636cc8c987c909ea0b3465346ef92ba2bda31fc13b0c7d1bb614c8def24c62b9a14cc20714820a622fed06b227e150c6e8429982a60a642fe820705ce1a5c19181f706be3afc0f18eb303be3ffc7fb462b87b63b5214cc02522b6054c294862b1bde287c14c43dd82920f52103c3dd040e36c45db46b3883a4bfc42c884523cd19260198be685670f3415942078d66054c21587210c9218b430383dd1e161e7498985330b0615cc6e592d30066081c64546b382a610ac39086490c5a0f740a986070a521c84785879d0ae64c4c0198357167227c415d8ca88c9300940a983dd076e1acc1ab86070a521922359d15b006604d43fa92b30e991ac690c882a8c931c2c2f4872d0a82439a2f4c70b116d031606286710d650f760a9802507ba19242f4870b0856456c5618d450e4218b42b98033157642bc06184d90a164b4c77e8ab50966221c73d8abc8bd31c840a9842b004a0f748ad862d06ae181c76d83850c92444c1ab915b0bd119261ac813b02a618fe2948db30a9605e4830454b86b204ec294870b1b660edc1cc88970f9245ac2a3872d0bea228c3eb43dd87ba0d5c1ac8abe87bb054c012854b157e14a4303862b0802372c88983dc8c5727c457a454b82761ea42a5813b1bde464c5e945f3898a48022f4caf50fa62c8a120d07d067d054e12081531f9e4c4c2b9803319e10f7e77583df059e3b322eec7090a3d172e164925e8b27419484685928997030c6bf8671240d09063908153048211de29b8081026a108c3fa8d651b06030c324424182a604d49598199018611dc12092631805090682f8183030a04d49598969048111de0198cf282a7132c0a984770049167e0198b0488ef3f3c2b984770066367458244779f9e2bc47e78907121215cc019915b0a122c1458681c90186350423b8d4513e1152e0c38ba88997054c1db83590a5a132c061918d0b3e0662265c3590a5a3f3c2b980330b96308a200c03325a6030c58a41538802152c0a984010996244448980330a122c5403780e309aa030c08944cb86b214b426582998532172e9598d7f0b3f04ac0bc906a89970ebc2f989bb1372132c28443dda4c62b220a9c1530a9610021ecc3d907ba3b022a5c02500461c842258757030e02dc8b7806f1b3a372c071913d0f3a36e431f4153880237bc0a94509955a108e05e8fda85e7180c15d86b082a714940a9835705e621642bc8abf0ace020c16790fd16250bce1db90650a1204e4696890312022ad46d580d10845054e29281530af215f457a856709521c2c4438daf1626034415c82f282a721648328d2d02a514268328fe3076e470c2a7819e89b72014770442381060b3c2118111233645ba0a9c8591fc6240c480801109b604c409b801f00de054c56e8f9d02f235fc56544db920624040088193033205e40c180bd1f3a007c56e84cb80de054e0a98890891f07040df83968803123c26d8b0b06b210042658c9c89b737bc58444cb80663674679440182fe0ebc83584011851123e292852d161511de1ab83591571009603e802519c1118609a8d76889b03ac43c402580fa113401284d9079e04fc610444d80fa1134665445b8a66138c2c1444d804a11262b98032887b057c3e6914285b703040e682db0505103e0e692ca859b136c061815d02c204ac031918102361584365848682130ee40704025804a0e3c08482cd004a04d43b24109804a04241c7c0c30fe90bbe17784bd09623452177ccfd096a33e2015c0c3230205b4177856100ee167401542efa0e64602084c025026a0bbc0128de305de04240124339829a0902084d2b306e637840cc810907e20eac2b48525249e15dc44d885884830d840a4816d1b1e0902177c02500fa04d46f342d1a11a3792143c56123fd06e62b08194833b018c02ed2c1022101360378110804b0094026805d033a0a1c09b8b13121e4634061890d0b9618aa0cec07d004a01340dc8afe80bb0134012834700fa1c840cd84cb15fd013601283470e420d4c1ad804d1b3a0b4402e819d18ee) (ReplayFast.packedGroup 6 0x1ac45614bb9951629941a38955105642346ba8de50a4e2a3c1bd8a26967314cc2c14895828a06c609a837b210106be54881af14ca0ed444a41af952206c453883b1035d06c65458a910ad20f5c59c83b7146e06c498580d115121d9434184b5093221625d4c07d151d225654585690e9229948f787131182419484690d7211e15ec29383a1097629645138a71112a2a1a59cc6970f3634aa0d7ca8b0ad21d2491683a1146e06bc8474b2f95162cbc547875108862c6c5438b39151a12ec2bd81af10b12ce647588e9114f0d8c4534b2f8a4a43546964b2da2262c6a444c8271112421c83284f722392c7e3c0913896372a2c2218a870ace29943898b1f144e149c09e834b0e4a15e451b88590302202c832832b208a1de41768a710e8e2c6a58fc443150e159c84d8a71245a438c51b44438886296258dc3d107352c362988b0b8f06422a0d7d065035e1dea583c3cb035501ce0a380731f812bde83c8a3695e704f41a9815c95b7419430d9045146e41e45324ad58696414a269d031208912fe385835920a9110e33880cd088606640ca85610ac612242438129048b134c1224443951a2b5454780cd0ce223ac4748199032a4b4c2b08563030229c42448487025228dc3a8824509a21bac1de8e05088e110c25f8a8b11822a2429288310d064b2451383470a212b5656a870102512b560668d84835f1a0c1e981af1511246648c861b10b120164348a3689b71c0c2e3873c87b3136c40283d91da909961e182649597289c523806714fd18de31b82568d8f1b1c8124ac784ca0ac2002c1e1000a0952561c34b12a92af61a5926a8147046c08b8195033201ec03780a295770f2c94c4ab9877e477a2c4c4e30f2616220c4c189035106be0a880f9035d2ab63c3926495430f4c0d549278e26249a067c01b001e033a54fc4af1af52a5e0c79024952b0f0c4674a938a4a40da323c3cb07f1126e870849a834b05fc0a083b9034913e627c8501087500c610080308b6f191c132451182da05d409985110a2e051c2db4a798ae206042f04a6d826646b251dca3b14c3419c6964a438a06222a51dc5250af912664229065093128ae1db87490ef605dc8b54a1f8a5a0d6439543c98792446a39fc5390e7d284e78f8f27040a3c620d6c1810359271e389832c937306046bf46d78596070c36b49b787ae009224cc49b093213fc8e3499d81d2352a4aec367220106d642c90651a5a2174385813d076a06d24abc381263925561d69110923b138c8dc45a5a0be426c2d24901a3aa1514480491b876e0682154cfb908c60aa41558342923305fc3a891550af906868328fe3034124463c09068921b42ec19f472f830e1cba1f9c52507e503f607e8d7c920314a490a42ff879a0bfa30ac7810c2920662b488188a37052c28d48b78ad6315a457c41b09fe4774253461b82fe41947f187510c35228e1db86830b911d963b2857a84974714125489d8cd2122244ac1351129226e1db9074834306840d1854f1f7522560c392fc912303343348259059609fa349c693094d1d0e30f87429117225441345c99fc641943bd877d0a9e1722444c3b7104e20ac8509065211a4a047dd424b90b215ea0f3c1e70495221e855815a90f30964164827e90cf101c20184888ecf1d243b348518e4a3232407c363101d20ee8468d749027056c335c7c921523f8c42e881288c319ac2308cc88cd712f433548398ad2348a418d08d2076204e82b854322d51c96293813b077e1c4c91e822b0e49203e38c831b0e7a1cfc2e6850f0a6a0d047fe90c49007149c19747d78f1e0da491b47d38276068a3e7c5271ae909061208dd88803149420046f5879a1bd482d464f845604ec292870b0c9d1f3609b81968f83132469247a381821e822efc5250bbe35d23b2c4b515111d3e33882808bc313bc91c45df90b2419441d45b79f86159229ec6010d5910b60f68da682b3070450941298ce21dca090c129069a14940a083b321420f9c0ac81210e1a0aec21685790afa150c35591411f3910b6386814110b221747f1880b10ae47940d1832d0e5a0ea402885e12676207a094c52512ae0d341d9880f0dc2050485083e702421c343a785790afa150c29e8f9d0fae215c40685050e5a0cb421685b70bbe0814094474f90b221747f1880b10ae34fa279c4f309e20c0a0f2c1e51b190a1e33482868c4336546fa44538c42114a3a6c261224911e623f8479093d193e3278dea8e4b150c1cc46f583de0ad2377c8ad06851bb61ad9156829b04c40a6462b819a19bc14185d90911118e23184bf24251086210844c86730d9c17587f5026a02cc19c45138a4a0d6c2894461897a18aa1c7d1e926010096012838f08c119ae25a8cc288c301842308cca813b14440a3809c88c31184019447785920aca230c477004a1184030806b1392271c28444618a52009403084610cd631941df81351aee05b484d8bd7068e323c30387510bd11186294802500c212dc2b3857710ba215c376870d03d211846ea909b17991bb6012806118d219ae1b0813502d918fe301914e88ef0184390802508ee3312173c4b921be1a0c22f841d109247542a38504823b108c1ef4025823a009403082e6823b018457f80610a5a009454f90e50256298408e462b8962335a265c5d1200502de0c380b685cf46342b182e71841047689f90a910ba))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44845a483b118420d743c583f48f5b0ed41d58c210f160fd41dd90f3169102c60588fef04a91eae09a816e8f4f05147de4765830e36023acc181125a24ac7e146f3828e22e2321c1bd037e0ac204ec143013918d62998d788a1b05241b990b91bc21fd42868dd68b03050c18144ff826a1fd46f082350631126e28e81b0847f14e41c19226820705a401c823f02060cda048c68309360242221cb410a110f164229065203213fc3bb42f78a4e435a042c03b010a29ec1e1808514f60b4417b83f685a300ec84d82d9151e1604532870d144e14b41a9844315220f14396864311420b4454543c585b22a3c0428a7b078a2a2c3c98a8d0c0229fc2218a91010a29ec3c98a8d0c6a0b64547858114ca289c1a9813d1aaa2a240488a4d11790f1601d808514f6110c548863505b22a3c2c08a65144e0d4c29688eb11d20cbc1e24645831a04dc6f48194888718d416c8a8f0b022994513803b010a29ec47588e90f162a2c2218a871c560f1651b820b878a082c8a84643810a29ec3a48793151a0b64547858114ca0d4c296870d00761cb42f48897077e419451b8091031a2aec5444635a21a00ea2c0c95500750b660428a7b06ea00ec54a8a5880eb12ec2bd403b85b22a3c2c08635117a215c3858a59010a29ec47588e900761cb42968529144e29fc1b9813500e6373201dc075148e00ec545835106b629948878a268b0301d4523803b1516021453d86070c0629fc54687930b0118d616c8a8f0e1629c43a8808514f62964822877914ca0eac1ae88ce85b3021453d8a5900762a2c1ba8791023d01d603a8a6514b2021453d82d906e21f8203aca71010a29ec52c87ad208a22f442b803b15161e44547837114d22a343898075146e00cc5438dbf079e04d453f8a2706a6433203ac03b1516021453d8a591b36367c53887ad208a22f442b8791151e073416c837111d623a40c0907f0326289c0988d35003e17e403a44d3879637c2224c79324b50bde1638a588453064c105d2c5036f04dc6f4403b80762a3453881b714ca4114460908d100a082c54392d90a4a149c5478895144d082e31a92c4807729c40db8a65208a22f440688570e260eec2b9808514f60bdc1a3837106e60dd45238a27151e34dc8a7813d04520cb451b820b03fe08141e582d51e423a0c0d6803b066d0bde0428a7b05aa29c40db8a65100a0aa61e583f0845305fc1de922d01c2159c2698a90836f06dc0a4808514f60d7409a87f51bc242e46c78537078e08a20dbca71010a29ec1548a910ad206da154ca71144e021453d844315b62a1c42c8dd8836f48b457b411f858e0fea042c1b7010a047c53283b51635053e0c6814e836f0aa442c8085036e0eac1d8912114e10bc633387810f6906de0db8085023e2cb4538861b165e28da154c1b7010a047c545857b0af214942938523151e289c53f871906de05244888a8d0eca12ec1548a86836f021408f8a8b0ace134a0d7c525237904b627b921882470bdc3794085823e06bc5468a910e922a2c2b48085146e48b4538895514b2299444891c51a7648f4543885901a2148c2bd8a7f0952356c7004085823e2a2c5488569010a289c293857910ca20b40968347024504b6548811f151615a40428a270a4e15e442c90651a6229940968a8f1a5a2ab2096ca91023e2a2c2b48085144e149c2bc885920ca34c4532815107a6219441687190686078c52383550247048c53883a107620f8a091c085144e2a4408f8a8b0ad2149c2bc885920ca34c44aa8a64810b2a440d590c107a20214538411f823e2a442248123146e15cc4348a6508862a1c0198b0d151d047e22483a1024628dc1d7861b104e0f8c1f282b90f9202143a5817f221e289c09d83550732291c27b811f02b6018c0db8a58823f048c51b8449075e1d2c0428323221e289c19f83a102fe1f5487a83911456191431c813b07321c3c08f82f110121e9c3d587f7025a000412a4449824628dc5388449175229c42248a91024628dc5568a65216e230c41688bd101a42a43898141030e1d241db88eb11d234ec068909b144e0d2c1f389c706560ae40ed82ed14b209641cf82b10c861d645618a472252080c54681610f1a16042958a7e95870de40e68233048d2ab6538895596522962224c449151e1e0c89c44498892134e2218a868893048c2248a36829f0f447db41238246255453f412382462a3c2698a8d0302432453288eb11d20f3c6aa8a8715120ed454f80d10352053c52c8d9b1abd25560918a8f09a62a348648a650e1a0d34866889720ca06041da91ef1a5a2a4453883d10886354a269c181219223ac47484d31522021453890e5026e06541e88de889a7048c54791d114fe14a48648a650e1a110c2c28aad150e143c2998a8909563e647de8a27083a117c1d580d1027a125c424884b0a0a22fc6a6412389a629c4091905914c9048e29889550e2640e4548874909a629c40c688eb11d229640c98d9b032a367c09880ad019a007c0918a871f7a15ac32880f510ee2a22269c53109a62a443c1904e92ab2a34311c78d209d134e864808594ca0eb48f788c3105a0214532895515860d245138a470a6621a451b824d828a358a042ca65075a0e8454585690d62289c5dc84d312aa0f941a68349151e291c0428a7f0a4602d42bc40858572188c042824d039a2962358c5690a4e) (ReplayFast.packedGroup 6 0x4934256842112dd13d60c5870d22f614a427a8679088513d64bf8a7912ca25b43a384f48cf325f44b1896b0ea213d61dd856716c9062e624818b09ea02148ad86791302260c22146798cf228dc8574679a0721c4c03f899d22b61d0c3c58c210dba0ed433c46dd869a45ec40083ab0db91d0e51b904e8dbb14a48668601112e17a442290650ea21b8460b4679989a30fc8ef8c388bf718042f444f583161b7462484f5184240e4607807f149e456c4ce8c0d180e12cc341917b18020ec46ac86af180a4c4c56444f583161b746248a4f17524082152c70d0766050443482a4883720a40b0418b8dba312403f90390bf6456c0c58b57168e2d54294870d09ea2d343a1878b18420d3420d90cd153a19e444b474380fe4c7c2c38a9d099a04f41738b4e89eb456c5aa903916ae01fc94e93130f162a7420d8c2083171f0c8ad807f0ae614a4012878b1a5e4a9c94e84f502821c340c58ad715a20b9c567418b8e1a0d4c8b6818b1dbd13d60198c04883704f4386834d219a225c83288450a520ed435786e11a9e19fc5a7841b09e919e6832884522b62d5481c8b5700fe14cc2c186e1099a2d3a2fdcc490dba17ec29985851a5e308481c807f14ba28b4527870b14b60d3433c45fb98921b7481c807f0ae629745168a210bf6293c29483530e86161c3c587871842296c2a583b70c021f823a1d03914ba0d4c386807f09ae19e452d46dd8dba3122370c41d09661a0c96891988dbb443c3a186dd0dc230843c58acd253a2882370d10f0dba1d0c5109039136e2b6236ec7ad023a1d0c36e8c21076e1b8403f852b2072297452d86010a960d643f0c54f0bd11b763d687430f160f1c94e91150dba3bd23e1d039188d1eb681c8743027615cc88987ad188d1b8681c819b0dc11eb6019919318291d0e86090390e861b8634b878722b61b823a1d0c1221e444c5a4875120722d5c54e807f0a5610ac2b98b530f5a17a41a383590fc2308239dc1fb1e8d1bf637e8a708dc315cc51685fb24b6296a280c71906da1402357c70b06b220cc4044679a38a29d2326c0e91f791406298878d0e85107e1b48aea865729045db407f81ae01fc3268c21213635547e791d1079e107c280832b189a22545aa45019f9e474498f85010f2e2254516441f94aa296c2b98a51083e186c81c88a9116e297a326cfcf079e18ee824857311b6235c2fd907f145917fe25786510e921d9c34183c5115117ee5dc8a548a0315cc1e78c212072355420fca5514a2297452b803307622a7c51680d10f4d0cae03f83cf01ae0cac8e88573186e313c01990e3165d0cae390875f020b4744488407f80fe30b44b3896901ae15cc0828c2120fe2d2c0198c232626294a082c0d7020a438c5a5410587ae01fc616806114a501fe52980d7263e1e346159039185e1d2459c84a9209230844b389690a664c4c08284cd18462d2c612856b0ca20edc22f86830ef60f1445f883f1102212c23a86af255602b415c8d7301a201fa06bc0d7184d0bce1d0910a835b04f441740d781ae3f3c51040d7914a0f3c297873b0ae63f3c6aa8583095219e481c8a5514ae2974019870b0d0628b406b906509321df406883ab0359035e3858c2106b2117c44b883f1102368c50f86eb01ae15043a3875114a222c496940d78bfe17ec610868305e628b4385845f11b223548cc91d5117a22fc280841f101a212c95580d11f7a06b40a883ab149e0cb419586e101ae19343f581e081af1a0c22f933d0fd61fbc42987c301ae18ea33cc52f0b0612a46aa92591f9e1a5c1e7867914aa295c5e386971842261c6e18bbf2182293c1a58edd06f21e5a5dfc45f14be15ac5e38a2d0d06228c515883f02f2103423a4987978e308476486831aa23c344408297052a228c0d68a2c914b47447e78a5a8e7722941e78c33177e14bc810904923a23f3c83c8d551796261c4c48c51189e3104105873b153e03445e9c3cb03592f2e0c08bcb1302260c1144bcba092297461d8bc18e161d24328856b10ee02b49624bbf96a20f3c5df8fcf14a92efe2b990491f9e2ee60198a5c959b15cc567904900662b62492c35d124922964528acc9753143c95048a58ae641246168a530d6a2d2c0198c23253a36743c58c13114a30ba5a9cb5516ae18045a54b2f96aa44d45a5464785aa191a596c017003a05546cb4b1b9e7208447984b0d826a056257bc06722b91cee60883bb183d16562ca84b122b1165661484ad18450cce28f83330b29059e02b8167010d146628c873a95b73c3c8fe8f068e473c5478587231dbd2aee5a09146955b1c647fc4a918f2e413a51bc50f146d17261db85c889fb13f427d8398917722ec3ea87511f76412a547c0e7239d2a361db861b0742458a3ecc17f07421f62545c2e300ff01fc0884a898ea21dea543c713257529fe0a28a3694f715c4860881c94e31d4c8e44a6585ba0fc252ccfa30f6905ce29c837b02e5293633f877a948f17ac3144a3781ce3ef23e2c7010eea1dbc26d87c50e79289e2988796905342a4414495587562002488c797263d23ae16983f691d305fc0704229879608a20a1c539016602f4474806b21f641440a1908091d3364c0ba48cf818606048f88190891306e42444891838206f419d40058bc618e400248098e161df2402c5c70ce51fde076829f255d1f863c590be8f5b0eac5a987ad168e)) (q (ReplayFast.packedGroup 6 0x43044c8871307762734501800f002e1d648c689c50ace4af44e78779074a106224dc8591c590f960498155046a241410c83e5139908d6007801d0036005c11a849b09fe1ad420f8d7089ff237483c88d0893708d424d88d109fe1e3c1ba864689ff08d424d88d107960eec50185a90b461a54477868305a23e0224dc6b5126d10662b3924c846b08d40bf813b08324a5410c83e5134110661b4823504320f9457588ec87cb0ef40bf852701c245ac7f187db10b2230c5018853116108d648780938832024c1f2813507020e1c00e85ad06460c0c0cc816d06320c7411a873507f50f9620c8381070e00742d6809306460c0c1f28539001e16a400d85a30b36005c24d8695036214740a2874101f6378409a87f5063213fc30f81f51cbe076230fc5a9003607341118ac689371e3c24d895688330f940aa88e081270f940aa88e107ca1064049461d940a12c425a8a808127024c1f288dd07020524556409387ca2374007859b0582000c0ec809288330f1c46e43e582aa1f0c4e443098c3a265a10cc155209227220aac155061214c410c83e50832247c58588fe88330f9410c83090ada0b0481c89a687cb0f94434841884330c241f2841902fe0554501861f043242d447f42198a62086448590af119908661d0856b043217fc48a4219919a0ebc0bf882f02720e8400780170f1a0c7c28084e3121223dc04684ab0fb240d410c8e8a8c3f0c2430f856d0582266a30fc3e5083205fc85a43098612055448983e50832008c5e145038ae213bc0c090390cc1106650183091276055447a84191286005c00d800f003a15b41608d71075a0f5c1c385a90b461a541ea84fd8d063bca20cc78d263d0c261f28309126d0e261d8885286130ebc50183e506120e2448c84b511490e263a5856907120ebc0bf90768713003c00e801b002e0e2442c9065208a008c6b843898ad24c042bd893109520e24468430987ca055447a817f103205541f288f5075e0c2448c43e582aa22544874309940612d448a8a03096212a420c830913dd0c7e26e830882ab280c18f866307620e843a58ad502aa13f41f2817f01c228221f2c7b306aa0d1c3a583a115aa05541d8872107fa231449d89210a4e35d486b902d10b2217443285030e221c3c3759065106e42a44168fcb0ef6214c1f289310d0a250c15c843903c6187c10347b387620e843a58dc507c6415449d882b09ee20ea27ec4ef063e1d7c1c3856d140619840bc85310cc60e843a587b308be15ac2ff84fd0c46250a27ec3b1117613f442747b389de0c7c3af83870ada280c33081790cc60e842d485a30f6624cc3b686951dd2250a3d9cdc514560d543418a0d0a021db44a94155801e007400d801702aa35c43848dc88edb14c43c6876c8cc716b41c385a9063e1d7c331477989c20c2218fc3870b5216b43f5831f1292198e3ae8a78863f1fac49b83b1140640e4599831f1186219482288530cc61de44d089e10a6a1f823bcc8970af9198e81c8b331406198c258857c8cc740e4408431f8f660c7c46b89df140643043314439883a12c421c466387621d4481c8b33096215f442c90650ef21c3c3bd86850d0e3eec429904510ba20dc20e872107fa2354464878111f210e63318161087216e41aa860891f3100c033894b0c3e236692a8f0a91af40e45044811a182268230ec13d243e411218fc8110f6620b481c8b3307620e1c2d6801d0a6a1f84181861d134204f41a58abd07ce05844e3812b04061c0418f897f039a256230ec3b10ea2280c30e88d5118242342be84b514192356822885318fd187629a8403080a1e0420c861d0afa116442c806320ca1de47dd870902c20d1c83447eb94060ebc84487db11861fac429c75123111fae8448fe310b21fac5998853116315f4452ca11112f1064506485394322854178897e8fd7280c298856d21121f6c46183af0336055c3a8877b0fd61a0c5968b0b0a62188c50e47eb8e120ec43bc415582ae003c00e801b002e05543f588531ae21ac449d485387420ebc0bf903301c20d2c4d048338806101c24143e986aa0fa2417c7190fd517863ab85e0872b135c1ca4829835620261d581ae8047008c16045e18ae206342f047ef8ada112a3f5c56d0a62365a3f0c7190ae205446cb47c387020baa331c52322d1196e331865a8f5b1c643ce46dda11a4b7a33ccd7509ee4682326c6831e2513d630184f48a370b4c0df81bd01ce0f2c15644f5896a2a4a0c8c955032245ec210864d14fe2a3c28d875109ea159c25d86790316488c93643c58d060f12326c18b0f8506460c88421830246320c8c4210dba0644326818b0f861eb43f587e114fe2b3a3f5ca7f15a11f862b3904511824234256857a8f5b4114460908d0a4e1eb471684f48f5b25bc4b884428c9b45ec28dc96512c6110a0c8c6dd22f62d040c0864d01d2052c3d6896512c630748a384cf0322044c01c851a8f5b062c62487ad0f8725f44bf84428f5b1eb42b38c328f5b4114460908d0c9a0514287905715b223ec47c912f15ad1b76547867992c2257c2214421884245ec33c8a8f180119e64aa818b0cf22a3c60546798ea2470c460908d0a4a387427ac96b12da110a210c70d031645ec27a84210886101c4bf8a7912ca25a44b690950a4a1d1c1dd8567148a25c2210c70d12fa26044b3896312d614943a883bb0ace) (ReplayFast.packedGroup 6 0x12442a1817b0e1e126c4a98951118e114c21c80650012102c21b449b86aa05841f3806705720acc4b442d78276149c0ab800f0b36005c4e189c5083a159c716885910ba3f8c422883705ae45fc0688c4b0566253c04681d900ce450c8be821b042a39e20d0c1a10f9624120d0c7790046242497f83b710b2068416b80d1056623ea24ac779136226bc4d585670a4638b442c885d20ca20dc85482d70d0e1a1491e898d092a008c4814495876e148c465869707fa04ec6ed870f0872018c033894d03c60db42c5437f8f1e1de41bf8dfd135d0dfe3c7841d0a46126c4d88e2d10b23f8c3e18903027645141d583c722d626342a4871310990c263bc849509ba12c4174878f09a6107429186b307860c24485837f1aea388c500437f82760f0c42c8fe3108a0dfc8bf44d38f1e0ba43bc89d50ace0f0c18489090142216442292ab06ff03441bf44b189a627544e18567096215ea269c6b309a6271226ec77909b908663bc83a50076280c33f84950432137649986b3126108663bc821913aa19fc1d284d309362712269d2ff0963172442c42198432280a24dc78f1bf9086634b849b108a216471685230431126e33f86971bf2086224ac9b1135e148c6fc884509350b6616c82e488a718242dc85b508e50dfe15a81f58f1e168c00b92370fae0dfc0fa44198ace359a1f2c2e505b236741cac03b13690c4e302914286130e041fc42e5807626fc17288f085d701a422542e59b96261201dc03b05c90b468698084810f0dc404386010c0e256a043c9e70c06254201dc08700761c2c6e4890e856f16b42cd8707001e005c92c85db0e463c2c1b8808d17c239d494e8aca807700ec0d3808700760f9411ac3c70a19069e1b982ea810f24dc04382b700761e24269408780760e1c27780870ada24dc0c080938cc24b7481040879406021c49d8943096a14943a88683233222fc460884b211a38b42bb89330a7e23440aa84951261021e11a82d1070e00742d6803b20f20c0c0c085710126280c2d485a30b36005c34a881d0612189c0fa81a7056e1d7c8a88a7921e24b1418883950ed20fbc04389b90321021e0078017010e0c4c4ad868325e90e56049859b0b46189c1c38a030806003c00b87750de221fc04392b709d6187444f42b7870e06042b884ef0cc1069e2d183090126166c31385ad034e1e543838722834f00ec83c80930ae20b4440e82b707e2069c5e942b7807607442019079012615c4168881d0b36168c1848627002e003c04392b709d64b1453c81f50b521a542038395034e0fd415b876909050e565e9803a861300ec1b89079012615c4168881d17a6069c2d042d1a5ba00ea11acb07007501868e6815e80770b4411a803b05ca01840498a030b52168c184839508321a543ce864c8833218c86488d0872b00cc1ca8863079e239a168c23500760b94030809305a200cc1ca886307cb21a446e439591da05544fd42d18126018401d823505a224ec43188d0861323bc4318a1485a30c24476852f05a2413a184c18110c635fc4bf4235846a0b944e48a03007628ec25a88ee846b0b944e4806114060c240aac0c302a900ee030803b046a474434588ec846b28247e7823480770b944e48a030076223c184c525001e007400d801714c238b4987403b870e00ea11ac403001e101400b852f046a137420c42e58126283a030c9c90126280c03082e507ca0e5450b89eb0a460c2414c4395939201841728453012601842ed82e50d1e0e5224bc93b08ab00cc4fd44539406024c1f28525096a29842be43e593ce286c50a84b114750e562d485a3142a280c34a879d0d063e42184c85920ca0e22172c56d00c227241c384ef06120604506839505ca19821cac1810126280c4f58389117e212c86f89ff231a23c2172ca0d0126280c19282e50762233434186af11c90c963af89b903150b9629982e4861315cc03089c901260c244a18a1b1a5a00cc46089fd2076476c48a931311dd0c264e4809314060c244f58945071222fc460884b2076437c8ed89ff122e4c4c47843098b5201842d186950126176c5018309126212cc30086831ab23e2449984d911a10c264e485a900c2168c34a80930bb60c2450186010d063c22184c5730066275469688c12076476c484931311c9035e20184070b52166c33986f1104501864e4809307ca035c030809306121e1c47885ad070e16a43ae8a7900fa24da184d25b06124c7c466430981260c2447888e70ae600cc46843098126280c860904f0b0e143c2548fbd01a223c4295841d08a6125c2a2845f061101862b6838709de456c3308181141e018449b42e5828a29ea06bc3e51392024c4f5857301ae24c401989d5072a135c4f78b3905ca242206bc09313d643044ca834d030215b41c384ef0cc21e1c8a48edf01ae43c419243e59392024c501845513d627842928d2d1182423471689d507ca25a222aca0908aa280c2918e2d10b2211467780d120ca159c4e480930a3a187c82289a28c3f48b48e789448a3b148c5308e2c88ab280c50489c9012611544738a0301262724504845507ca236a27fc6d50d9620ca22ac4b1111e28ec4ff4453909622fc6964419810e11521f2c403080e033444e42358806101429784dd08a50866506877913bd055620184070e89024e049821902aa1d4411a89cd120a238429383e5125a))) (q (q (ReplayFast.packedGroup 6 0x83410a8f3481133c6478b821b1e35021e0fc81ff0e75018615f8ffb03bd00ee162840e804707347ea400980c200ec1ca80230012021c04480911b3a23b46ce88f3121e379442e90a921ca04ac2928721065e2bcc1a3899b218e0f041fa84ff0f290246004802301220e54492926313350246043802308aa0022044c1a70109021e1ca909b007616b400487210b361c1c1ca856d0046066c2d189250e3e2cb4297808921fe372c6ce80d70bb6275c783808715b5022601180090ae600cc0118009072a00ec473819b0e4216b42d1859b124a1c7c2b68b2d0806101c2d484490eca19d4241857f056d0186011800900c2009447040618076008c03e800880770e5401d8061011230846e588e081131e246dd844a80c30f5c1758394807700ec01180090e42280c2d485a30d2a01841eb879d004a19344774061807601840448009072a0cf46ce89fc811323bc030c5a90b461a541ca8a031ad2112a01dc7ef0729008e004808900760244481809313560d6449b8023137629e43a381810a5a15c4501840309de101433080a10a1e04e40a88585131a14544de83b520c604ac34185e9117a1abc2fc90a900c226ba050c03b0122024c4d580090e1613bc49b85710302008c4dd86610112240c1ac8a790e8e280c7cc81a9075603448e188bd10ae02843c389bd219a2a7c4d783cf1361028649b81810076008c04889bb09de15c433080090112240c04989ab06b229e43a38f990756470c45e88570a5a1c2c39586eb032a17a40d4800f003649642c38775135e0404937860111dd024e49b803b004602444dd81810ae213bc04940918046282449b9059126e063407d80090e42280c050850f019e413c2c184a90f2e4ac40688a11141a02445e0841d13f20f3c4ef40cf819e0284287904f0f262722067c009126e0224050850f031a1c8406a8af9209e160c27186d50d92065406783d707a20f64207838481ab002449b818d01f60f5c050850f0e422a42050cfa1126d022649b902b126e008c01d89bb0b46002439081450ae214cc6cb85ad15421c7a032c849117a1b82011c93700460e540c693150109008e49b83950bc2008c03283d1100223ca032c009035e0ed44cd8b2912f1008e1e8880111c10026011803b001224a416c8dcb1245002603289c905ca4124004406585ca00242b680d50076019404480a11f9a112c50e40a18a622c2c4e0408980ca002417280d50ada0b0401d8a03001e005c0448903137a1db418f8501136226bc4a6808d0956019c46f84e31ce10226172800901aa02241db83cd0a62188c3af853101ae42bc6e5888d1de10226032800905ca03541db856d0582003c00b88ef119a1e3418f8501011223944698067079a3a22032c0d50076019446f8b2911b501962d485a30d2e1a54501868300120b94298803b2072035c85780651382372c050406580120b94501803b01aa15b4160868300ca28ac4818dcb11f5019600482e5207215b4277817900ca198207dc56d080e13bc21940d5807603544c688dd1b96258206ac3d70012008c172803b076603541ea80fb138246d40bd84e311bd05ee01d8a030b52168c4de869509f903ee1d9856d09de1d7c69888c1207619840bc8f9681ab002401182e501aa426c298856d165a1fbc48f834b11e6372c857904f123a035c4eb87331db9035604280658ebe0b9400485310b52168c2cd8dcb0b0642bc271867513ae1a544128f0c80130024011893b007626ec17285a90036168c2cd801701aa27340bd875f034607d450a86950432019474f80fb1b3a4c244fd867306d219444d083bf1efd019650a875f0b52166c0d088ed134236741df89fb0ce6019210cc00901aa273401d83c3137507d600480d5139a00ec4dd83c305ca002406a89cd0f1e451447641a3801203544e6803b1376008c1728a030036005c33f8683142a1e3c1e181f505aa451407d82b48343034447682d3056625fa0bdc00901aa2734172800914321e1401d9139137503560048023007626ec06a8b2912fd035649d89a1238a1f24476897f0f4636c4095891316662af2011c00901aa008c47640d580460b9481c85310fc200ec50188df11ba23cc0c680d51f9a23ba06ac0d511ce1d9446d40d58ca215ac3898749081a21da050c9d71e1901963288f7e80470b94011917b0a05008e01d800922f626ea004c39505b245ec1f289f905ca0b640048a03126e00ec2d485a30d2a01944de8023139e02843e189148143008c4e784ad0ace149c09d80a110b23f8c832841f18fe0efc8998713034615242a7877f1099008e2568567076e15ec4448859123647140688c7f0046245406a895b059e10ba06ac35507ce0ae4159898280cb16a42d18695140624dc01d806501aa12b42b3857b10b2228c25685670af6216442292ab01a226ac8e2899108ee308206ac6831405034e060887880cb16a42d18695126e280c25685670076106434180650af621641698499238a03444d389c105662622032c7851e25002649b8a0300760b941f282d90ef20e9410c830906fe125400483e505ca0b643bc83a500ca27544ca8567049501963bc83a525fe21648e2899a80131de434b81a10a4e0b5c004857d10b2246c0688c4a801304ec29383fd0d0e1a141db822b0afa4284418866b10b2216c42e88c11236226c42088371bb6034406a80d30926) (ReplayFast.packedGroup 6 0x32942968353027a41141dd8237117a17e430190a9101a2f941968371258a064c0ed812b036e057c1f6820680cb019468781ab1a1a06b41fa8b12835b08ec3c680f7172a01941578d0e8357019468780f7172a06ac63a8d31117a215c1eb823b0e420d343cb91d119e214a40f48be5035a2c4c299824c835b03dc5ca818100ca343c0d581ad18e908ee0328d0f05a2342c98f8b130476332c84e8d0d0a5a0d643a481ab18ea49641da85fb19e108ee2c382d101ee2e541e58d6101ce03e492c84e681ef03dc1e98ccb04762c4c4fc89f506e604d498681471b9903de1e98ccb01ee08ec31d8b1281ef0f4c665823b162614cc2c48d0b01ee343411d8b130a66019468787490e163f3c59c8cf10952133430082a71a0d08ee1e98ccb05620f4c665808521fe0214152929f19e208ec5f286070e4244ea152c23b17ca0f4c66580651a1e1e443c98d0d1a161d24296835b0c0617a44f883bf194a249463a423b810a0f4c66582e306e208ec1fc83d319963b7c158813b06a631d41e09193194908ee09d83d319961e446869193194a14b4042836521ca31d409583531be503de1e99049199501961528b9507a6332c0328d0b00820212032c2a5172a0f4c665878b01ee2c4c09d8085254e412494f8d07209e3434678868309661074290870b00ca14142a3823a8563412468642a585620ba41528d0b22b60212174c0f716260d641a98ccb18ea1e2c1e442a58e160a9404240f7810a34bc66583f718ea03dc5ca91490f0634341a687871a161c4c152c99d1f9e341c67892cf00c908fe04280f705d22e5207bc0f7162630cc115cdb1010903de1c18d0f081e342c11f8c7507a634241db89f913ea0a94418822b1a1a23043bd867f0d06341c2178ca500e230cc25484bd029a0d8c3808cf11fae03da217c3831a1e08fc8898c74881f08fc63a89f913ea0e0c68788a7081e34321c1c23f035631d211fc3d31a120edc4fc89f50e4a498c3898b131a1a14e411f912f026a0dec68790d70a4633c49078084847f0f4c68491c510b2209c9318d0d0e4a2c4c1db83d71a1644a40508be519e20e0c7cd901f047e1c043cd43d387a631d44348ca5083f30cc6e5808487a70fdc0d58d0e854b0f4c1528c74881f0f5c012808487ef443c58982b1010a0f4c5478b9487a71ea409d8be52326290465242b1a07234320d5c3d707ee32941d882b103562c4c0428b95151a0f4c6848635004a2f9468682bb123a342a1e9c569081e2e5491683d2881f06ac1e9c3f7194906ae1e983b1056206ac58942b1810a27dc4f983a1024634243a884bf1a1a2a3c5ca8a8d206622ec0bf82b906aa43d4515839117ca19fc127850103c60ac468580eb0d06341a19dc3cd06c6053419d86210e9a42121fbcb2918650fd67e68d0b0a62160c2548749010a0fd47e784cd18ea33c468390630e2604f42958683083a22f411d850487eb14c448e85831a1613346838c330d062a3c6e58b95194a05fc51541238e9212fc2b48527205a35d486b885910b61c3c3889065209a1dec3b385bd0c66048a189d06306964592174c181032a030461942af87ae1d7c44a8910854f0194341841d120108ee2a291d4843b47542a291d8842f0ef442942118a56019c189420f823200dc08b42058c0e07fe3868a92813f0df48f94041881e0ba43c4823b013e01048b88fd303b1027e3c4809f04760abc1748bb7040a083c7a981ff042e3cdc1538e86841f0ba4108820f03f23a3c1538f3a840b0ba47968f25043a081473e8f1d054f042c1fb82a70db50abe3c4837121ed08ee0cc8789093a43e210fc757073d027e3c482e9013e087c16183fb0476046a132c1c3055d087e87c87891c4a0ba41b88bb707ca087c6a3422f880a101c24f8008813f0ba43c4826502160fec11d83f504ca0ba43c483fb02021af404f822f056108ee11d85e684cb1b143c486bf0329029e20284070012133c8eb409f881e1e2471180a70d7e1dc404f81948443142c28c40a78f120ba41fb840f0cb2088413280a70329103e3c48667081b1afc6bf440b8b2a30f461884b718490ff6200910483871a4400481c287eb351c5db43e58c163b32076c0ed08b90f8e292857687a330641de8b50868b0d1437b409f813e16da1e7c60d20790e961938ece873b061c1ce4395915e10ea1bfc3190dc6064c009872e86d336041a4c563255901de03b816c86770bd40f6833a8687160c5138586865f15a445b84bb24210c7e1be92e302d90c261da926c85d74194846867885cb1a6c3518ec885b30acc55982d786aa0d2457642d582fe0ebc84383e2859f12948df42b78a720dec8b342b385662adc5598ac485670acc5de835317b90ace1a58ab31791013e04b81fd009d0a6637c86e8843312d4782410982fe042210ac14912b9035630280d4841b174c96142098fe60022096c75107620f8c82a812d105508066228683187507d62e181ca816318e4058403d807a132a0f9c3e720621dea027c639009e201c12a41e5876e22220efc3390b4901c61d78918803701c40f24011803600420d3c373161901f63af807c834721b400441a184f21aea0c6c431001105ee32186f481f722440f940d58a5610f2067c5270bf900660a089268023006400840a18a460a62049c527227d02461db8c52811307bc1a140878112021c509820104123c8a044c0891636)) (q (ReplayFast.packedGroup 6 0x32f43928c60834b0d7404292b30256030406b90ff05be0c1c1a383730a1a34dc24a81a516e22e845548b610e9604f41dd871323de493445e84a9215238a20d2c0d7010a0dcc95982df0a1a125487f8d3702560c1c1a38505034a128468e41a587a60ee438991ef1baa2304254903b0f6203440d245058a0a07fa286c0cd1b7e19a427ac311050507fe65d81ff16e5035e1ba80d709971ad404240d786ba035a181cbad006634420ffc033194d067619e8ca881af0dcc1a38371033a07fc04282dd2566108c1888a49164a0c0c93380d7190d0c0e592927d1a3a035e098812b0182183c7e780d71b360654014856114ce4b04088811700c612a45fa80d59a3e33fc06a8d168147135405141ff810a108c0ce81ff18fa0f7c032803316c107fe0428373256604ac211819d06e20d1c18181ff167a14b45d08ba31f9e0f7c301863f1712019403384b90f5d07fe1b8819d010a108c265803303fe2fc2265c373033a02142118303060e00cc03283df1962132c68d430395522c8401981ff87be01920cec373060e0d1c0ff84f505ba4acc211812b033a2bb4646880316cd0676095850d026213d4060860f107215cc69b927d0a1e2514557830310ba42a40ce815e860725142bb84a901460c0a287c12b21322c92286cafb1982200c5bb44f5907215cc69b857910b23f8c53b8a6b23ca28f20ffc37306e20c1c1a3808505ba030495984230c1e04ac09881ff16c2320c1e9c80315cd07fe286850f21322e9c386856917462cf449b860309ea07fc1e98b9a8a1f2c9c386856916462afc487860309ea07fc58e83d389520f4a286cb710e1a14145ea8cbf0a262bf2282c80315e9140e5bb8afb0e4a317a15bc1f7056d0f0e9318c7e872f220c39640e188f60382183c3c304b20c1c1cb4501975a34440198d26886f10dc59f4307860e439227fcdd10125110619e8b1686072ebc25e8b8e84c7061c13142fb90a22cc2161c5270276221c82b42b78c0e2f3a14ec63d0d29098e3ab926083df0a0c13f81d7205105ce17d8701056e1c5440b871722620f2c18e817306060b0c00e8a58808b0f0c1ba8fdd165242140f7829d008a0a6c13181ab0df5006e213801a879707040dd831a864f1cc422040ed879603b2107cedf1da60c9c75c41df8d323d3205fc51b02ea0f2c16f84ff01da039c05f81d503be083a27fc3cb11d50f1625783c482cf08b40b342af855e460a0a8c35302a112c61aa84b082eb16bc0ba42998ea60a6227ec30703310dfe872837e840f14ac103417b835605ea015d20f005513be3ad9224841f0abc10780da899f1d4426741e5876e079226ecb691c363232269c3bb077a2d8a175c8a905d622ca0f2c82703ca3f8c83285430a82410a267c4a92499132e301823681231644048444b9b12390422544bf9e8a3d8c3538f6087231d441c840ab84b602aa1b5c14906d605c2258c15710ea0d3c63644ab97ba009459b44a59546009458044a18066019224fcb37077a2f320e2c10d0e51024604881c4893b14a42fd40eda55e03b20bbc17723b507160e28b5a82a31c348b940ef82a2362407781a8893703443e94499946e160a24ac56b00c9124e43a82b2892346742c144838f9a03ca23fc47f09d906260ac86fa8297052c0c4447d830243aa157c405080e0aba23bc05b094d0cce15f87ff0ff63f943f8833288bb015c45c4455862e1cf2229d1a51f79112e45683408877051c3798172800b1fc400241ed83da10ea0b3c059006e042c0b344158856105221fc43d25224c6221ec02d1fcd02c604b80b082d305a497843339a8600047c9416782ce022c21f844f066510ee0a6801e88730ed463f41e188722a92029c5e500a6078210ec751043900a621180288873167c58744378c922fe2219cc770066321a218c8b7248e422220fc3b7083d10be2b58766884b11ac427441f876228c2207c40f17060ec45ba440f876e0ef464a43f9876e0ef464743f782fe29ca1facb15155600cc59543ed99da00945c340898e3a02221e9cc85022d0f261df90a4878f0f2c532421d896614ac3898683083a08721e0c76b1c1a12921c9c3931ed10e3e2e9930486af15ac2ff42d786ae0b5a16cc3d705b105d6202817485331c5414c4383891e19121b2c3790f89027628b809c866b061c212432d877a22ea189c1bf0fed05de0bb821685fb0e3c22f82fc82eb166c2d681748357101420381aa85fb12ac8dd42e980ce0d54737405da1f60172171c3b506250ac638c83630e810abe2508008854f0024960428b86be0a2a152c5631bf5099638b87150cb509361da83b118b505d60e18407207e0022035c14700d605d2123c7570e2a0bf414c423f83aa0c8211dc2c5066908a641a9142842307ac12340f589660842077c0ef01ea007a0e9c1e305960d7c55881d30c22185c17c85b104ba0992103c21100ce1f4441e40818a6e02045e841e98d4e3bf20efc6c9050506362af876e82470ec41d0812281ef0d8c38c818d0f02422c37e87010a1e362407b40cb8196384a0d6c5cd0bae1d020d5c4a7001103de3c086150e79038623e828280cb019411f8cca80cb01945ca818113f227d41144065810a077c58980651a12107c65283bd0c9e34340bf80e11a1e1e143928ef5078e31d2032c23b01ee2e544fc89f500ca332c3c887931a1a342c385818120fe41e41058b1318ea) (ReplayFast.packedGroup 6 0x3022039c073241e1f0482840dfa3ea2a2c06f9050805713142f99093008e00aa076c0ed16a21c9462e8c0881db108c4bc897501d9013615c804d00b9058e066874e827f06fc12f40d59e5a3d4c0fc8f3a817f02fc7a48f4f0d363d4205fc0bf0d4a1a7c7aa40bf83be3d2a02ec7b90d461aa47c6404d8d421aac7c54003809a021457580d5010a000c051804d05ba0fec3c7805d008202fc6938203060502fe06a8003010a013443083ab1b62017416e83fb0f1e4acc69b812b0182183c0518131084601041f78b27039202fc3f6811f033a2de43d8870b099d0356042804d15d6000c042804d00ba0b741fd878f0146035405f81259a3a12845d040d5810a000c05192b3092a013443083ab1b62017416e83fb0f1e34dc09580c10c1e04c421180bf023e1ec4254857710b2419409281c901aa47bc5b34125a506468206ac4950e921c2c9268065126e12a425687b1190a2e6a051c0c1050e0652049c5690e920bac3b1405d8006013453440038126021402680a301aa024c0d2808505ba01340e880c1256601746cd84230262183c0148d3715d6021404989b9034a000c02e804d05ba0adc1fa81ff256604ac060860f03a20f4c9608d41208a04f40888437117a018c1a78e2681471e142a9400382ca028c06a85730126021416e804d000601740e883fb01824acc4dc8d9b032a108c098878507e2183c28180290aba34dc96083ab056e045c08883ef0952058c037805b257614ec2ee40a3810a0134575805d0006149439085730126021416e804d03a2030495989b926120adc0518d9b032a183c1d583ef0cfe0aac014855d022e044402d84a902c601bc2bb853b10b2147c83287090ef90356131809280bb021404980c1032a060c16e860f1b3601340e88a6d00b9024e042804d078e03548248093024a028e04280c103720b7430792b3084604c408f81170222366c0d580a3005211dc27241258126021416e804d07e20304150867b071e09ea051c4c900de002401440938126087404282dd009a0fc41d592b30182183c06a904901460654193813f1b3615742ab8561024a108c25484c5005218ac20b84890cbe429c575811f1a820444031816300b6147c2908cb11a362fc467d8d130c0a08a4429421d843a024c11582a7010a0b7402683f107564acc09580c107de2bac593852703922e645bc8bb116d212ec543421d812608ac153808505ba01341f883ab256604ac060860f01aa028c0ca8327027e366c2ae85570ac2049421184c5005218ac20b84890cbe429c575811f0222018c0b1805b0a3e1484593825316f22ec45b48b91043a2e7a129c25310250a9e04282dd009a0fc41d592b30256030430780d50ad208ac2118131054e2bac08f811709520cfc29381c90aee216483291ef16c10cfe08b806516461d242b48419163a2b9c264871325f22c22153c085256604c421180030ad20b7402683f1075604ac060860f01460654193813f0be6366c2ae8561003e12a431584170912197c8538aeb023e3504088868d00b6147c290857710b2419415381c90e9247bc3bd8c7f0d062d7a153c74923de1dec63f868315c90726293866b20ae04ec0ad885900c63f8c24d811082ab12bc1e2868311021ab208fc0eb054d035604282dd009a0304959860f02aa047c7e781a31b3606546d88423026200a40bc856114ce2bac0d1812b25823504088811700c612a45928c8124ce03545ff90b5168503561a780d482ab021416e80c10c1e4acc08f81a31b3600a46a08085023e108c06081950ac2013416e81a32566183c2b1815507e22bac7e783df039215cc1d5806500662d8459e862f06a217a43a48ba682ab14cc86185108147055405143278806424c00441e78c26079a183c34925f90bee3ba90ad04ee065216fc55b0aaa17ac8b042c78a820f2215bc0cd0ce236140cc82df0ee506963c581a48553224415440ab817202aa154c1ed0ddd080e02682c70551047e0268795023d0696026811e833b0bec5d9416b87ee0cfa07ec0fd05690596026859881af0c9c5234093952a01361ba8371010a035c9598815010a4acc06b804d0ed60c5c524404d81ae1e2c1f58085077235fc0c18557256604ac16e80c10c1e366c4dc83070622059402681ff06ba0fd421b834707a604f469b84d3208a22f4854880d02be271c03181db04063cca026c08505ba030495980d71b36183c6bf855703061574183915f02ca192c1dc856113720d743c583eb00820d1c1eb842302d6024c29d8d5d00121424960804c8127024c00b92891039024e69b812b0a124b04088811700c6058c037805900b612a415a851f0cfe1c240ce8093034a37fc3a8864f0c5e17a20d2c1a51669067628192670ea24b340af40939a6e06743a88777117a215c854872d012618ba0cec19d056e144c549856716dd05ae1cb92c102d6044408b844f0a750e5e39b88f482d734dc28492c10222045c0b1806f00b2016c25482b50a3e19fc3848397088205ac6a28ab513e22a6a1cbcaaf0a062c642b38dd482d7110430183970d5905961b38a6d02d6059440e805c87df159c03243b981ae19c406683691b0206641f783b887a710cc5b143b9a2be0b7e18b828281af132c06b41a597761c9455a40d786ba035c042837306ea0694959812b05be0c1c1a3850d174e43fc1dc8501164e426426e43b995fa)))) (q (q (q (ReplayFast.packedGroup 6 0x2438d41b7801206da112c0091b25088e0048dcc843b00244564215801208ca06dc00901b5082e00482fe841300248d3420580124582101c0090df503ee00480fa840300247f441ff80123f0a0ecc0091f8d07260048fc8838b00247d141ad801216c200fc009003d06ae12c801a834f10ac31441a388c2331c66a84b319c5067614d8110831b199c00d417b8a4a0edc1fe4175a50e006a07fc765003503de96280ff021a1242060c5ab001a167406083df0ced03ce307801a81a709f400d40a78eae02da052cd9b00350206060801a807700240df80a4802f4acc00d400f8a4e04ec1d9834b0cd60582001c00906e6000c3fa905f1bc204d40d38563030a060c01b837f063e07640d0912c801300240078017254e021200bc1c507ae020400b81ad0f2d003e0b289c91412029c00781750076177c49b403b80121014226819c801f2834066801b002e0594040879f0b36003c2d48673014e01943288f571eee0aec1d080d305b600ec46f40d391a6034c4a640cd80360b2404240b1858a006a053c0811421003e07b85a90b3602040c686750c96119c0048403001e101c84980cd02f603cc254859b0b46005c312816501021e7c50481a3080628340ce8525014e277c7ba8f831d3200bc2bb857510be221429e867f016206ac7a1829f1efa0f6c4e441a3810215a4508419d802e23c20c6c18d0035029e30089de81030674053857302ca082400b8009010227444d5870b006637244e2890509822ce2040c0810412237c0ce80a7010215cc00b800911e2381401988c111ce40ec2609089167223320cec08103f22342053c1f9126e029c0fc81c907de082491689b4814f067400d408182ca0c9c10481f9002e002400781ff0102029c98f81c907de068c012922d137d068e1f781f9002e25144968929126624c41f98751076232e2053c017014e068c3ce41ff8012101c2518327041207e400b85a90b36068c1cb879d03fe19dc9598d57062a3b7c5078359139107fe206801a83f302140e8c9b90035072600b8497142d005e0428017003b0b2400d40178b5e003c042801d023e101c0048d5d039207140d686f1002e066408881f903a20f641bc816883f302140d681c90de216bc007801d023e04440cc8407001235740e283270b52166c33b8673137208240b2856f002e09ec18883d907aa0b0411d808c83bf1d4452641c9810a006c060827f039207141ec81d18012003c203801d0b5e101408f92728393021400d80c109ea06620e2c165139106b60538084834b0bc400d419d8ce206320c8c749044d0636066886683172ca400d417b8012100c20380cd24e10596001801a82bf09fc00d4133819a006a097c37b026a1c0418e40f78012130c348822e81db1584268848481d30a0400d40df823e0442061c703035a0c8204fc3cd21090226061848880ff1e6c7754077879a022482d4073830206544ce80e701660024248845309c60712035c3ef245901163c086650f6900ae2b483a105a9006e042802b07ae006c621818b0ebe01145a8807d188e3f341a1807f076e1d2408e84cd00ca30ec10091af1bf101160c0819312f225d40ca813115760212015c01b1886062c3a4897912ea3084824807f188e10ac294802b16a2082c83f818120f230645698193181241141dd812b027a0d4c11b88bd0bf6181c8548c45176e057c3c98449176a0dc421a83928057006c0398084803700ac00d8b51008345ec042402b9832006c5a8808500822b4c4b98977032200ac0918c20805702140158041810a006c5a887a701a225e44ba8ded119e03a4613806507de0bf461d401b803630243928ad310d2426c60c401b8036312488980408037010400d8c4712ea01ac0228c2080d701ac56985271aea216409d80410036311c1db8819123617240bc80d10cfe0d8c19582f510ca20b442e90a906aa05741f3812b05720c6418e85d702f501ae020801b188e1c6429c814906de0bd409a8c1b0682210c18c870304460892020c01b188e1c64020836f00d61cfc03b8701189101de32b8c1880d7006c623804106de052460c806b0cae3122035c01b188e1e143c08c21188a01c425e80852202309a020cc190ea2066c1e8801b188e2b4c91688e91062186c1f78c49118221643bd867f00821e0462282010142118c613404195a6149c30d88590afa12a433f922d07de006c623897912ea1c0407b836321161864856818d0eea080428584790905006e042819b004a006c1df83d1124a302200dc0250c9e2b4c00d8c0900d61fd200dc64f15a61c2c292857300ee085400d83ef0816010203bcd9d0186306470d87f515a501ce6219049023a1284623401b86ce006a035c6b516a2030c1f7806512f225d439283bf0e262b4c0358c3b095a01042928c470702050a020d24d24fe1d241008041189101ae06183ef00ca02f400d8081068e0e041be8c27188e2edc25b8204805703b4569401b92f225d400d8c470a72050c035802b00ee3fa2015c97512f201cc613801b188e412462185230056019425b92db10ba20dc42c9065028614e403580df176e04cc0978465190a4124621852305a61fb425181111832311403186050ea20e5200dc97912ea05945db809f026604bc6428a8b0036451a0b2c13512ea25e40398c270c0e14a4015806502da35ac62184b725b6217442b914f0672) (ReplayFast.packedGroup 6 0x5141ee41058f5a0d02060c7490ca20552045c45f0d0612bc4559018803b007406f40118fea14cc042808b0022161459c810b017a043406082250f55030606080fc8117027498f8b3912220b6436480fd011604d4299856d0332064c6c88d8f02da00dc15940fd837606fc069408b81fa2ce404e891109c60414299856d026a417c04587f481fb02744888215020a2ce498f86c105b214cc2b6813520be1fd40b8855d028e05bc0b380fc828f04d40a38222813b04d482f87f506f606c40ac8563006e02720b8d05f0fea443c19a40c986f20cea05dc0c9017605c216ccb390daa4c7a168cd8b1fe906de0c092c5036e064a160c0b1047d026e1b0809b006e05b402a801e856711740ff425f8e020f2c12f421b843640320f8c1f10bed0a96037853b08b90a1e19483a484f306640ca803903fd00de01b803f02d9098e36986c5050508ae3c0818d0eea1dc437f86f90eaa0a1c115425986aa2bda127c6510c66194c43e868880eb159c03a405d87960172102c613040903c601a8e02815703c40554207879a123c0ec839b09de0c040d641ef83fe15920f6c165054905fe259820682e306f40f6407385a200a6042831f00e605c4014817e834304ac00b40298ae6096401984e3126a005c18181a1014a0154014417f8f1a2e943c3878d1a461e3412c817109c63f3c10a8dc7196a0e842b5817f0ea20cb47718da51dca11a4427417182e209643c3878d03de29dc13182150f0e09640b8841f03de1d4430d832d02fe22a487a82790ad60e84546842f07220ae4325824f01a61b347718da5084909e63c3878d1531098e3c6878704b205c451e81ef8ae600cc554857300660d640f782f3147d07be2b9803316e105c622d80848293098c16581ee8117157423e814906d605bc0b8803701160cc43794073a58a01cc0424259842a019211fc1cd050508d624982d9056612c4580421589ae2be429782150f8e04cc17e848a842b04cc17e82cb050500ee02a803a839f031c0e78282842304dc098801e840b0db410841c189d23e4a0d4c3a309d9068604082e10235065e293890c82f71d5c1ce40bf84b206a202ec50709e20852026c0bf009a1a9c02e401980320bb41924173801231fa06bc1810691030e3808fae8013067c06b8b2300122a845d140099a4215cc00487951a3e177c66e8367127e06ba004cd210ad21c641b785390292282c09a80c3245a0024659412f82ca009206bc0031645006e09583388007006c00182350037006c03bc573033d006e03b879d00360704097401b82e601dc3ce853900d204bc09a870106f6006c190823f03ae035c279817b0e82065c3b981a1087608020cbc6e70b020b020bdc7150e2e08140e2877281af1c0409a837b064214e40a4884305620b0406b87730aba06840cb4173826a01dc3ce837b030e065c3808faf04f20c8203bd31f00ee346c0b98307067a428c68f911318fe0d34292902b0dd605ec8828b971142159c36e433da1c6103c77a83d50fea417c1b086bf1dbe09dc1664307999e0cf46744173826a0c1a03bd139026a454c1bd8172803701dc00d40ab8156006a183c30700350bee17d801a8147028c00d413f827e006a065c0cb00350386070801a854f0a9c00d42a5854a006a1a7c97b003508ee11d801a84cb099400d428b8516006a11fc23f0035074e0e9801a8693360400d433f86d2006a062c0c500350cee437801a8047008c00d426384c6006a119c233003508ae115801a86731e8c00d432b8b96006a193caa70035089e113801a864b370400d431f9b96006a18ecd9900350c666cf801a8447088c00d42398472006a189d28d00350c0e3d8801a838b071400d42ff8cba006a13cc279003509d613a801a839f073c00d41d583aa006a136c26d003509ce139801a84ef09dc00d427184e2006a063c0c7003509be137801a84cf099c00d426b84d6006a134c2690035097612e801a84b7096c00d40b98172006a0e6c1cd00350b86170801a85970b2c00d42fd8cd2006a141c28300350bc6337801a85ab19b400d41d783ae006a13dc27b003504a6094801a859319c400d419f82ca346c16a82c919ba2c8c042819f01024b145d1419f8a62160c26690391f9e047421184131a420b7c24a874902760edc0bc8187033e0e643ea84fb209a213c17883a11dc61d9c235806485e332bc22f8ca885d71d440b542df81020652164cd1b02ca40e416482db838206ec09a837b06310b26164931e85ab021416a8d1b02ca0b6a0f7c1ef00350b6e16d8d1e85bb444c63f42db864a0b6a039c0bd00e50b6e0128ba285ab059468d8797010a347c0128ba31416161c104c2092589053e0a7801a8013061c00441438fea0dec0a1416382c6006a169c16517050b3e6d8801a85931fd409a879b1222064c0d891e30ac600dc04e4215842a09f43a04077826a1c0464440059ffe0012004c00900ed0b160048aba8583002416f413f801204fa154c009055107be00481ee856f002422540ef801203ba0c4c009031107b600481ec8053002401442ab8012114a153c00907810996004826483a700240e9428780120f3a140c009067509fe00482ce84fb002485342638012196a12fc00906c9096600491a484a7002418941438012050a04ec009013908de004844284670024561422f80120e0a115c0090dad08a60048508844f)) (q (ReplayFast.packedGroup 6 0x7c03f8573013634145c8803319ed026e0b2801f006e1e5c046cb8901ee01f405d8eea803f059401b807f068603dc298801f011a02f406b80e709ce123407789e313ca327c5c68cf50c360e8404d8dc911521c44387824f085d03be29880bd01ae039c51980f714de10c453e40e78ae603dc073819f19f22e243418a2b02f20b7a06bc165002203dc0968af1160a0e841ab8cf9099a289205ec11d010902360b2803700fe0d0c046803f80fe4b1401b813302ca238c01f8342811b4b140468421021a03f200fcca300fe00dc05e801f18e502f64f6886917220234542401f82ca0d8c0a6871901ee0ec40088b1113da340c29883430ada0c64052821d003e02f45c8908902ee1f6c67c88c3084e2a2428f867f0ab2382a05ec7190302023407780d680ff340407b807f0742326a05dc0f71a0a0e84650407f82ca01fc01bc0bb02ca03dc03980370f3234142a88ca0817703dc0398cfb193627744ec8d010ad2048c9168b09112a2e2204fc3cd091e027c05e83631b4e02ec14040c59a0203141f74141837e06b209cc0f7006e33fa096c16500e6085207fc18b18fd03de0b28cc4817b1c641e6908506c6027c13080bd0551039e26685828137476c1de8190807f03e4273403781ce00dc4db8a7f171100de67d80ff1466177c54281650e4200dc34b879d01fe28cc07b83b71dea039c84d81350fea417c1ea89b30ac21afc285847f24e900de67d8037150a177c04d403781fe2e240738003007e03fc67d83b70802498c38585250fea417c0c28139006e49bc8af86eb0e4e17e40b2905f22be1c140c28183026a05643fa8037003e363c0b682cb025a0f640a283d5056e1bf418681c300560a9a09cc36114c504b60c686be81ff438c07340f78d2e33ec67c84eb0431039e0428165004a039c48382371549039e67d8def01024b145c4409b81ce33ec2928141193604e44ed83b1013603da073c03f171a00fc8bd8a80807f039c390814f007d039e07f80e70e42050c54240ff8e4203fa01fc143025a33ec07f8141007e2e4207fc165028604b467d85df24c60edc01f87991a5631ca01fc0ff25a6439401f81871ada087c187834e828704b48bd8165004a2e22096c31f1505026e0a687a70fea04d404d409f85ea0d8c1e6809f085a0b44130821081af035c27340e781ce04b45c58141835e0ec41da8b6d03162d72096c0e719f6039c0968139961227744ec870b0f9e048c17b81b519360eac63881ab210904b64148cfa81ef31c464d834d20dd039e5c481650e421d7c03987970e860212014c0290f2d036e104849881670504293834b0be10116101873c802f02e400b402b885207c200dc5bb201621c443987f10fbe350c0008854802f096c13d401584b63efa009cb27174e422465b400d8036320c0b28bc500360b3c00683850026005c1a3802b002a0684401401582ca31ac1a38dc5002a316a015c3471f9a465c63f84cd18f605947e7802b18c60aec3a483b70d0607ca015c13b02fd005e577801715d23f3c08e8fcd232e2b845718c7f099a18143a4865102aa2b9200bc16515de2b7c1a3802b15ba0056040801480270b3c57381650036004c022801716b601cc5b1401782ca0b3c0068385123a108c4cf8016808b01145b0408d8412465a022c2370842267c07b80fc8027003400d80131789005e5a080e70596052c15782c501be13840b48198802705942938347002631fc5b0842107de15e442e8865215220b400b89a518de036c15d8a22802f023415d83e907ce005c1d083ab01b608bc4c540138a4e0d1c009842107de15e442e90a908462d04040801705c204ac09880f302ba011400f408d82ca2d044c78017025608440ae8045827241c2009c34716d202040098b59002b0cac18887a0802705942b48b5b074204b2006c16518d2003402282cf00362f145b08c7d19062b9c2b48355034213fa006c045001a09140098b61136e3202009c165232e043c08583d908fa0652006c0150026002c1678fcf001a020400e4015859e3f3c0068015084607fa00acfcf059e00340ca819301660842006c165178a0054006898f11fa264c04682e8808b266411b401b803607445b0401b82ca006c0228c6b2072097a022c165063e006c0a18c5b178a0094643804506aa04ec6de81a50576346a0a1c165063e066c04883d5178a004481c82d7070a3b5a022c14315d1006e5e2801b048a01140a1822b050a0edc0f283e706aa2b9a142c2bb163e31fa115c1650336262c56e809106aa149c09d90a104560f9a00dc1650036097e0128c6c803701145e28165076e009462f818720be05940128aed05ae006c067404582ca00946408165070e066c048824503ca48b40a18bc507de2b9c0228355223e31fa122c16518d108ae15d822b18fd03e605592c501f2031c15541ed82ca04cc1a4833f0592066424481ed240e09143ce41a989ca15840d484a684970de412f42258bde1a520d1cbcd166e2adc5ed81a3032d059e24f83b702cd088e0b28796842b004459141c199a200945bd414385b6050a084cc9119b631a46708aff02122dfa04ac095005a07020dfc36304060be418d40fd8b3a16ac33980fc8377106c52183e681b7108c06d41b196062e1c637872519cd067655b8b3717b61c945de41719a8208a20b7c2850339059e1d88b34828f092c2a182c6828b) (ReplayFast.packedGroup 6 0x28c1198205037d028e12e8086811b09ec182839e8113236473a401b9d8a3c0477e8ebb00363ab2043c02b04f5016e2f681bd04f60a0c32085c70281016677f8f010d3a3b12025c1cd0019011610882008077116400f402b8102021200ac2830b9e0a12006c19902de00e40798131026a003408f8336801b021400a803b033205bc01c8057009603cc0dc8117032a07fc015800d032e164c02284c500b6097a022c195002a012c02b802b001a065c01d816f033200e407981ff00b2045c228811d00de1f1c09a855d00d20a940c384e5011209bc15680ef0b1e1c7414e400d805605bc0cc803901e606540ff8059022e005401d8045010e0c5c185880f041e0032043c03b0b2605bc0cc803901e607fc0378059030e04d402b804b0506136c14284c507ca059c0d140458056015c025814c805705bc0cc803901e606540ff8059030e045c00a803b014600ac04686cf062e0c2c7f5822f001a024406a402b833200ec08b80a3010e06540b7803901e607fc07b828304c61ae4320826500560112051c0a302de066400a81350076018c02b804b025604442c98229092a0412088c04b00ae053a082c237027204bc16180d681ef066401d8d8501e60c5c185873d241a18340a4405b832e164c11481650ca2093c228805900b601bc08e801f09ca075c30284a7260a3e3a00ac19902de00e407981b9002a0aaa076c117010900ee0cc831104f605bc01c8131007603dc18a8105010a05bc0cc803902620c4413d803b0506015c02580ed022d04167508e95010a01bc7588e650b66170c2e284171f0903de0cc831104f603cc12d821081c7038c04240ed8d92053206fc29f04f502ee08d8084810f057c13d86c90d8a115202bc1950306021c0ea809500964b4c0cc80870616065407981d503fe01642b183170ede1dcc0c6831100ae041402a826f258a02ea06aced7050e3ad205dc0ef0559021e02581950306061496280f303720664141827b06260a9c32082d50632084409a809500b2015402d8085022e01bc0d484e511260a8434981c504fe052c14c86fd09fa0f64043819c812b03cc06f8084811f0444042404b81ee0654112828302de00440798199007207fc02a812701da089c02c827b0c82063c402804b24b2131c29782230d2a02ec11782b4809706e40ca80f3033205bc01c81ff0022023c533801f044a0a0c02a8127044e03b414285cf0b6609ec3208805031e01640258187258a15cc0cf8695056a03bc04a904f0562088a04ac57f012a181406a4095846a3ac40e387dd1ffe025499c8ea2812b395404a8e96846b3a6c75280951e5d04760438593049d03b6008847b01da0474047422780224744271808e81ef00440b7819501e6066401c81ff00aa03dc093c1170b0614bc04740f7a07206541128313033205bc079803903fe0164141855d030e158c008845101ee1dac18a830f209e021c093822f07b205c207bc56d0ede15fc22e822701ee0c6c372881682df06540c280f30332002c108401d82de0212005c195030603cc005801c844b0abc0cc8195062e075c18880f303aa07fc0c3830b00224b142b9805900aa0894298852f024e08d4047811d022e138c2bf862d215a09f4137819f01de024425f427d82be4c142c74225832a066418b81d701e607540ff855d0ada06e4827845d0b06021453384e304fa163c0af863d044909f6137915f04ba09f411142af83aa06540798183003b007404242358a62049c11a42a9886a007a153c13305920a0a142c283057a09ea140d06d233d0986297801e83830a8c14b827a82cb05940e0410982ca04220d1c165034504160b28104836305940d8419d82ca0672008c165002108d60b2823484bf0594183424f82ca12aa11bc165094902460b2809082cf05940b3422f82ca11f2115c165081d08a60b283ec843f05941fc421d82ca0d0a0a9c16502a508660b28898842b05944e9420982ca24aa101c165139507c60b28c6e83cf059466641e582ca334a0f0c16516f907460b28c668387059466a41b582ca32420d6c16515fd06960b28cda8343059466f419782ca1e7a0c9c16519b106460b28cea83130594670417f82ca33b20b8c16517b105b60b28bde82d3059464b415d82ca2f320acc165191d05560b289a8829f05943cc414d82ca1e6a0a5c1650f3905160b28b84828705945c0413982ca2dfa096c16516d504360b28b8681ef05941c240ef82ca0f52073c16518d9036e0b28ce881af059467240c582ca337205ec165193101a60b280688177080c158402982ca00a2046ca29050501fe0af827b0ba619ca01fc379039a08ec0f3832104ba062201bc6511dcd00961d78196803f0594042803f003e33ec81c803700fe26b46508025046e2db203fc165007e33ec042811d002203dc00f915b207201fc38580251a5a22f442b81f903c224bc6d1862f010205c203fc03f19f6021400f903913d201fc06d8b8e80ff059400f803f19f640e40088b0f13d202148ad819f02ee08a467c80bb14cd00fe046807f007e2e2205dc56105bd01fe4ed807e813712d41c49067233d023604685730271023667e81a5003d01fe11b8084807f03dc34b8037003e1d7c64d922d00e20bbc0628084803f007c01bc31f0109007e0b28037003e01fc3cb808d0e8600fa046c165006e007c3cb807f013604740468a848137))) (q (q (ReplayFast.packedGroup 6 0xc47568efd0b76008475d8ee5059600040748e930ba2025c016804303961f743f187f1104201841c58eef007a01641498e9c80c3095c1d486310ebe19ca021c03100423bf416580030086058c08a814d1e09000677e82cb0006010c01080311e0a00040b181150299000616582771dfe000c77e86991e0228d401080311d5a3aec77285d51e061d8414a8eef07160ea440f881b1fca1fc40fa80010c6d010e0188ead0b763b94302860100c2010c13b8eff026610542ea8f030ec20d148094061804200c47568ebb01d23a4c2e893190fca1ef40308467087d01860108ebb012e105402390051d4d00c6018827300c101ae14a8eee80c300847728199061601ac028d2d3002500fe77e8e71020a3bda018c1cd01790086010803100a2000c16580ed017602f4151803e806303340108ead1d263b940268ec501da02ec06f80bd03820a6c77793211e023adc1ed87dd0fbe178c7ff87fd00620afc76c86a11b0d0166068808480a30084133826f1d8a02ec77f80bd047a038a01fc26f047a00fa010c0f71d8a01341388eff04da3ab403080210bea1f7c3fe805105460164072406181ee3b14138826d009a01440d582a305360a7c1298f0100b23adc77785e300fa0184191809081ef0a24028c2691d3a01347628111017a09b41388ead1dfe10443ee87df1ffe1ff407b8eb700a2395452581dd1e023bf41218ed906520a8477740f79dca08b41188ed91dfa038c10d40e5809a06ac03e82be81c71aa40f4407d8026034c0268ee51d5a3bfc1ed83a10b7e3bbc20887e710f6195431982a11e0101e6130858280d73aec1c68ed080b301641728ecb0d523c32029c18b002501360fb80bc807f013436c8002802702ac009813301c601b405880f304f1004e015803f1962042c1f781990256004c161806301c500fe01f8fcd232e40e408780ff00f201b407280eb032a03f40ff403f83f2014c001803f196201f40b4810b025a193c04882cb00d602f6015800c80d7042c32783ab02aa074a029c03f196201ac03e80bd02d21c2c085852d0d2e052c0fc812d0276193c0f681531b6e024410f83a71bb2159c40f88590dda1e94426815d00a6078c75c403f80fa05a42b981f9005604b40cc81b9006600fc0ac407d80fa32c465a802b032a05e403b81f90216152c5b8407d821607e465a8def16e101ce066802b039a0c9c00b811280d707e403581b5196a32c42ef8b7080d706d40358073000501ae3af86970446042c0da806b00fa317c01580cd01ee003203ec1f900fa2dc208ac261023a160a050c067014212f4302885d106e42a427c825880ef098403b410b82362bd2080c02b050503fe07f80cd0056023a07fc5310b0603fc080816e81c700ac04ac199026e04c406680948017033400540cf819a015a065c2cb000502d60dd83e709ee222a055c02b019a003202dc0b1039a2ff402d831c80d70d2c00983b300d602ac059c12b00560662055c0ab20d605e40158194815714842958077823e160a035c00f19610116108806d245100fe0878583090e121413082f1008e0312007c00f0e4a004e0fc8b70801f00ac0098527075a000c1a5813d007e003c20d816105720aec854885d233e02840fc84b501e602cc037806b00ee2cec0558044816712a408a80dd016500fe009800300c61c940fc803f0166467c42c906507122e6a059c1f9019a03cc25484b5097604545c980cf01c60b2410880cb040100fe066806301ba045425480b5233d004e1d686b100060d2c0158013001e425c0598121004a018c09582b9057612a425a811501ba346401f8bee8027000c358802b03f2251c00982bb168a08ec12d810b022701e403680448217000c358802b03f2004c15c852705762d140e68283075a0c8c0858b99002a0a142d392d9041a205c42c81db06f2202c0a88bb282171ac401581f90006042c04d8b9e8217042c06e811480271ac41d6834b02ae0f9c4138fe30025000e0fc8002810b044c042411182320212040c081010901ee03d808480ef01dc042406f80de0212035c06b0109043e26c8084821713140424107899a0212080c101010903fe083808481d7043c04240e58216021203cc07901090376075808480db01b404240db81ca0212067c0dd0109004e0098188807f02c401f40b3876602ca014c029029d03162158416813f10ac316401f888a007a041c447003d020626a801e80f7132400f407780f6007a037c083003d01ae037801e803314d400f4009877a0baa001c0771a36000c00485271aea216483280c5003224f44a081231a6203fc5ba4019818a000c68d80190101002600180191a3601ac04f8baf001210e40d7409f9a3602062ef8d1e80d7006468d82d301b600241e140038032000c68d81911a522ec49318def02e500665d18d1b013a2c8c00c872518fd006604e8b231a36000c04f822b1a4223a46594003818a01ac00180cf1746020468d8783022231fc08b80188223062c035408180062c8c5d1872505b901ae5d180031646033c0428081033e15cc0a587011966009403584a9022204a2067c19f024e000c59190a304562e8c36882fb02560b340674127810a2e8c09787011a3d047e00f84df01090476268801e82370b3c0424115822a021208bcc7f16460d2c1a980da82231da4804410588ae0aa207bc35f0b2503560f180b1039a) (ReplayFast.packedGroup 6 0x21c04185c7009e025c05e8055011a0c2c05880e28043001c083809e800f001c010802b258a00b2017c107000100b602681a10047086409c4021809a001c052802101da080c06b8181258a06dc06383ab017e034407c80ff03850086015804d0ace4b14028922d0271001e0ab903903f20084003804d040608241de8240800f1c040fc8157004200ac0ca915f05aa066408482ff0306029418c80230dfa0d8c07d8007019d008e0268751045e02446d48eed1d2211bc236816b0271008681c80a500a2018405380c7018602ac03e813105fe09dc0e28d39046600b200dc751023100560958084802703340108043017601fa003c0d5007d000e3af814f00063b7c00d8013000e1d7c0fc8bab0236048408b834b06aa321c5fc80b1039a0054062401b8026001c1ac803303f200ac3fa8aaa8027004c003c007003615ac916400780061d7c0a78007005e017c3af8edf1e22008c0d6808106a60d6c12280c502e1008e0408723012a04d4011402f800e00bc02980e6805f006c0248146800f006c1db807510b6210442c9065009215ac02f810f1032246c8d085c9012615340be87110dbe03cc239847507fe00bc2e080af0f761edc33e87bf000e036200dc1f90ad6012400d83e310b6413402080fd02710106015804f00361d7c01080cd00fe202405d401b80921d7c2b581f902360514557811100420334293802b009e028403f87490612021c2cb80d316cd000e3af80030036010407681a1009215ac09c807900a6091203cce1907c5006e3af80030ad606840d2804907c6149442e885700360ddc1b081710206091200dc75f000607e4070835f003605c202cc091007e3bd2009c1f901d9000e02380130e960e8400180fd022222a445a9065105a016405b80e91edd0166023834706c60d7c04a8f7507621dec07883e0802700ac02780cd0042037c05080790026021c02c401d8506007413d401580560052050c23f001900c6000802b01d603bc018800c805300ac02840038052000a01ac035000502360468002806f0284001400f801e000a00ac003006e0052071c003006e038a03fc03700fe000a04dc09b0005037e001803701bd030606080028117022c0014123806e049203ac0750005048601b83f4823f05dc001411d878a000a08cc49d0005045e218800281eb03d40014115842e000a089cab90005027e04f800282230cbc001410f8832000a085c3890005042601b8d6e813300dc04c8002812b000c01b8094820b0b9c00141038c7e000a043c003006e021a041c0370106000a040c0370102000a07fca9f000503f645b800281ef437c00140f38d02000a078c6a10005032e15d800280cb1a0c001405f8ca2000a026c03700c9012e25c8002809312ec00140478092000a01ec047000500b6026819c802f48b40294003819603bc01581990096000c00b82108007032c141800d005a01b4001803d00be023a025c02b0196012a076c0ed028503be01580f281db00dc0f3803301ad03a60fc803e81cb07e4048408d8d2e069a007c3870d2e003a009c08d0025005634b801481c71a5c142407f8d2e01fa020c041002503861c3810881bf1a5c07e40d3840e004a062c28b0025030e0618012814f029c00940bd827e004a05dc4ef002502461c38090816f0e1c12640ab848e004a04fc6970439026634b8804812f02dc00940958d2e2a5a043c697031d02163d0801281071a5c2d340818d2e28ba03ed113002501e611c801280d7082c0094061a1ca004a02cc1d9002501560e4801280071b14001404f830e004a024c6970299011e34b814a80870f34009403f870e03ba01bc133019a0034079803102660252018c06d04f10076135801d007900a61d08036803f00c404180290056007c05580b1003a09ea00fc0290062020c00f802b019a00f6124800c806b2b045f68177167d00c6066802b0052038414185d1082a011c0cc402d80da02ea014c6cd0266073402485d9001a0d2413a80c50102481a013c04b04f500860d58012803703340264005819a00ac07980bb01da015413c40019e0a00840188ebb000a013401380010fba1fc40148ed9003647ac148802b1e0206643f481031d39006e0148ed9000a07dc00d8739013e01e40a5402980021f743f88005009a00840188ead1d7607ec75b82911e020a3c3f48e9c800300c4756800101e23bda013c005009a07dc00d80311d5a000477b80351ce200fc0fe82131d6e3b642f687390d8e408c77f8f03008607d2002c01b00423aec772800507560e2c009817b043a0532002c0271d8a3bbc00282951e0100160188ead00023bdc01081b30fba3aec002828d1d6d009e01880210572021a00dc0311d5a000477b85c500423aec34b82cb009a3b140698175004e3c1435b8f0100360ccc3908028804f00c401082cb01a61b0c782400180620084000802701a6120413d4027800204cc01387f90f7a000423380311d5a008475d843d1d25009e00080211d763b9401384811d26025c12a82510c720e2c0358f00804f00f477f4001800200840188ead25ee39c4013802d01a63bfc2df81cb00871f743f8803d80423aec7728dad10d602641c58e9d05263bba016c00125ee39c401080311d5a3aec01682771d26016474e828f1d6e013c14b8f00805b0084018802c80030084018800101a600b62c6827a8003)) (q (ReplayFast.packedGroup 5 0x47c68b4003801a000403b80290006008c004801a8007002c000903917490006001800103f200140148751000e003c43480111789003e006800116c62cfc010804c800b003401580050a4e21748548013001e005402340138052000c00080e500262f14003c379001602c4077802b00d21c0412581cd01920b0413d82d505fe1da402e80a90089000e01e81f900020164014400183f2046c0298003002200040038035016203bc0394011801a04ec0084007801a014c00191db0fb6230c00c800103be281c0034003801a000402980090ea2000c59f8021005a00745ce801f00ce015200ec00d0002000c59f802d0042014c3a8800900ca012a001c053000200ac49c8003173a012445f884b00720072001c0b101ba000a00ec06f001602c437e82c1063a07ac0e24013801a004c010802d00a10006059800d000a2174854885920ca004c02980250a4e00ac027803b00121d445cd8ba51f76007c0ad800100c6016c59e4007805602940cc81b9000e0842008c021005a00fa006c1f9001a046c554400d801a004c02180288007002c01581950aae15740dc8d85033203bc02b8003011d00360068b2103360274091400d801640e42b9803300222c92005c02b032a009c06680df001a002c0ff81d5039e028c04c801c804f009c00b8030804f033401b802b004d00de01b826f04da028201bc1010c8209c404c800d00de09c400e4001806e0002007c00f0001015605a800080a30a040004025804a0002027c09b000101361718000809707cc000404982160002023cabd0001010e03880008083086402640338066013201fcdbd000100ee6968000807303dc026402d86aa0002011c35900010086065800080330ebc000401780960132009c049009900261d88000800f036c51c400580ea0132001c06d007207ba000c02b0fea06b40fc804d000e055c0008721000a000c076810d0362159c00b400580460132000c02100ee0084000800702ae0024002810d032606c408f802b009e004a002c04d000a07840878142800b01342b58007008e0014254802d00620062016c007038648b4392802b009e004c0e84019809a1d242b5805f0032117c060811d0bf220fc45484730ec61024375822100750086026852b0002001c0d08021021a08540c9813b022603dc08281f11092212c3848837117e03d408a816d00a20db406380b900d50086026852b00be15ac3a4813902760794026845f083a03dc082808b108e13ec056884f02f20652000c1390002007e03d800480130134001817e80030084026804b000e011c01880011b6e00ac6c281991d2a007c77d808908e211bc2368f110012) (ReplayFast.packedGroup 0 0xfc80010016003401480772072005c0018041005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28928 : (runProg 6 (evenMask 217) (s28928,get4 s28928 0) p28928).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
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
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h42 h63 h64 h78 h80 h87 h90 h94 h106 h110 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28928 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3553,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z994,Z4644,Z994,Z994⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5443 u22 22),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2645,Z6440,Z2645,Z2645⟩⟩,⟨⟨Z185,Z3826,Z185,Z185⟩,⟨(R Z1146 u94 94),(R Z4872 u8 8),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1988,(R (R Z5695 u42 42) u106 106),Z1988,Z1988⟩,⟨(R u63 Z2789 63),Z6801,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z383,Z4078,Z383,Z383⟩,⟨Z1293,Z5018,Z1293,Z1293⟩,⟨(R u43 Z2223 43),(R (R Z5805 u42 42) u106 106),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u90 Z2985 90),(R (R Z7385 u16 16) u80 80),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4354 u22 22),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1458,Z5272,Z1458,Z1458⟩,⟨(R Z2482 u110 110),Z6148,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3301,(R Z7816 u64 64),Z3301,Z3301⟩⟩⟩,⟨⟨⟨Z35,Z3602,Z35,Z35⟩,⟨Z1017,(R (R Z4736 u8 8) u22 22),Z1017,Z1017⟩,⟨(R u107 Z1815 107),(R (R (R Z5467 u22 22) u42 42) u106 106),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2673,Z6504,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z227 65),Z3863,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1189 87),Z4926,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2044,Z5722,Z2044,Z2044⟩,⟨Z2847,(R (R (R Z7067 u16 16) u64 64) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R u1 Z414 1),Z4192,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z5042 u42 42) u106 106),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2242,(R (R Z5858 u42 42) u106 106),Z2242,Z2242⟩,⟨Z3052,Z7426,Z3052,Z3052⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4496,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1523,(R (R Z5298 u42 42) u106 106),Z1523,Z1523⟩,⟨(R u113 Z2512 113),(R (R Z6252 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1033,(R Z4788 u8 8),Z1033,Z1033⟩,⟨Z1873,(R Z5492 u22 22),Z1873,Z1873⟩,⟨(R u113 Z2714 113),(R Z6588 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z287 78),Z3885,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),Z4947,(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨Z2077,Z5750,Z2077,Z2077⟩,⟨Z2874,(R (R (R Z7334 u16 16) u80 80) u94 94),Z2874,Z2874⟩⟩,⟨⟨(R u43 Z531 43),Z4239,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1410,Z5204,Z1410,Z1410⟩,⟨(R u45 Z2300 45),Z6000,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3102,Z7623,Z3102,Z3102⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4548,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1599,Z5355,Z1599,Z1599⟩,⟨(R u49 Z2530 49),Z6308,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3385⟩⟩,⟨⟨⟨Z139,Z3762,Z139,Z139⟩,⟨(R u87 Z1082 87),(R Z4838 u8 8),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u45 Z1899 45),Z5661,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2771,(R Z6685 u64 64),Z2771,Z2771⟩⟩,⟨⟨Z331,(R Z4012 u8 8),Z331,Z331⟩,⟨Z1243,Z4993,Z1243,Z1243⟩,⟨Z2094,(R (R Z5777 u42 42) u106 106),Z2094,Z2094⟩,⟨(R u49 Z2902 49),(R (R (R Z7362 u16 16) u80 80) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4324 u22 22),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u90 Z1442 90),(R (R Z5252 u42 42) u106 106),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u109 Z2326 109),Z6070,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3176,Z7743,Z3176,Z3176⟩⟩,⟨⟨(R Z959 u23 23),Z4604,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1647 u64 64),Z5382,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2579 49),Z6376,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3560,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z998,(R (R Z4676 u42 42) u106 106),Z998,Z998⟩,⟨Z1731,(R (R (R Z5448 u22 22) u42 42) u106 106),Z1731,Z1731⟩,⟨Z2650,(R Z6460 u94 94),Z2650,Z2650⟩⟩,⟨⟨Z189,Z3842,Z189,Z189⟩,⟨(R u87 Z1177 87),(R (R (R Z4883 u8 8) u42 42) u106 106),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z1994 u110 110),Z5700,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R Z2810 u23 23),(R Z6862 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z391,Z4088,Z391,Z391⟩,⟨(R u90 Z1337 90),(R (R Z5023 u42 42) u106 106),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2227 107),(R (R Z5823 u42 42) u106 106),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2999,(R (R Z7389 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u109 Z657 109),(R Z4364 u22 22),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1467,(R (R Z5279 u42 42) u106 106),Z1467,Z1467⟩,⟨(R Z2486 u80 80),(R (R Z6172 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3305,Z7834,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1021,(R Z4746 u8 8),Z1021,Z1021⟩,⟨(R u107 Z1830 107),(R Z5476 u22 22),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2677,(R Z6536 u94 94),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z239 65),Z3873,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1193 87),(R (R Z4931 u42 42) u106 106),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2049,Z5728,Z2049,Z2049⟩,⟨Z2856,(R (R Z7184 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨Z455,Z4212,Z455,Z455⟩,⟨Z1365,Z5047,Z1365,Z1365⟩,⟨(R u43 Z2250 43),Z5869,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3074 u64 64),Z7449,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z772 u80 80),Z4514,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z5303,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u113 Z2516 113),(R (R Z6261 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3683,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1038,(R Z4794 u8 8),Z1038,Z1038⟩,⟨Z1878,(R (R (R Z5497 u22 22) u42 42) u106 106),Z1878,Z1878⟩,⟨Z2731,Z6604,Z2731,Z2731⟩⟩,⟨⟨(R u78 Z291 78),Z3926,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u87 Z1230 87),(R Z4954 u22 22),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2082,Z5757,Z2082,Z2082⟩,⟨Z2880,(R (R Z7339 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨(R u107 Z548 107),Z4248,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1418,(R Z5211 u22 22),Z1418,Z1418⟩,⟨(R u45 Z2308 45),Z6020,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u63 (R u45 Z3108 45) 63),Z7673,(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨(R Z906 u22 22),(R (R Z4568 u42 42) u106 106),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1604,Z5360,Z1604,Z1604⟩,⟨(R u113 Z2550 113),Z6324,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3432⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3767,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1124,(R Z4845 u8 8),Z1124,Z1124⟩,⟨Z1944,(R (R Z5666 u42 42) u106 106),Z1944,Z1944⟩,⟨Z2776,(R Z6700 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z335,(R (R (R Z4026 u8 8) u42 42) u106 106),Z335,Z335⟩,⟨Z1247,Z4997,Z1247,Z1247⟩,⟨Z2099,Z5783,Z2099,Z2099⟩,⟨Z2942,(R (R (R Z7367 u16 16) u80 80) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z605,(R Z4336 u22 22),Z605,Z605⟩,⟨Z1446,Z5256,Z1446,Z1446⟩,⟨(R u45 Z2332 45),Z6092,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3186,(R Z7753 u64 64),Z3186,Z3186⟩⟩,⟨⟨Z970,Z4610,Z970,Z970⟩,⟨(R (R Z1651 u16 16) u64 64),Z5393,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2603 113),Z6392,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3579,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1002,(R (R Z4688 u42 42) u106 106),Z1002,Z1002⟩,⟨(R Z1778 u106 106),(R Z5452 u22 22),(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨Z2661,Z6472,Z2661,Z2661⟩⟩,⟨⟨Z193,Z3848,Z193,Z193⟩,⟨(R u87 Z1181 87),(R (R (R Z4892 u8 8) u42 42) u106 106),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2012,(R (R Z5711 u42 42) u106 106),Z2012,Z2012⟩,⟨(R u87 Z2823 87),(R (R Z6924 u16 16) u80 80),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z400 u80 80),Z4102,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u90 Z1347 90),Z5027,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2234 107),Z5830,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨(R (R (R u78 Z719 78) u80 80) u110 110),Z4476,(R (R (R u78 Z719 78) u80 80) u110 110),(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨Z1490,Z5283,Z1490,Z1490⟩,⟨(R u49 Z2495 49),Z6188,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3309,(R Z7847 u64 64),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1025,(R Z4773 u8 8),Z1025,Z1025⟩,⟨Z1849,(R Z5481 u22 22),Z1849,Z1849⟩,⟨Z2681,Z6556,Z2681,Z2681⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3877,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u87 Z1197 87),Z4935,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2054,(R (R Z5738 u42 42) u106 106),Z2054,Z2054⟩,⟨(R Z2865 u64 64),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4220,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1393,Z5054,Z1393,Z1393⟩,⟨(R u107 Z2274 107),(R (R Z5968 u16 16) u80 80),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3083,Z7502,Z3083,Z3083⟩⟩,⟨⟨Z776,Z4524,Z776,Z776⟩,⟨(R u63 Z1576 63),Z5308,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u113 Z2521 113),(R (R Z6280 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3722,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R Z4802 u8 8) u22 22),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1882,(R Z5506 u22 22),Z1882,Z1882⟩,⟨Z2748,Z6620,Z2748,Z2748⟩⟩,⟨⟨Z300,(R Z3984 u8 8),Z300,Z300⟩,⟨(R u87 Z1234 87),(R Z4959 u22 22),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2086,Z5765,Z2086,Z2086⟩,⟨Z2884,(R (R Z7347 u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨(R u107 Z557 107),Z4280,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1422,(R (R (R Z5216 u22 22) u42 42) u106 106),Z1422,Z1422⟩,⟨(R (R u45 Z2312 45) u47 47),(R (R Z6040 u16 16) u80 80),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R u63 (R u45 Z3121 45) 63),Z7679,(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R u90 Z923 90),Z4580,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u87 Z1612 87),(R (R Z5367 u42 42) u106 106),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2554 113),Z6344,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3439⟩⟩,⟨⟨⟨Z175,Z3793,Z175,Z175⟩,⟨Z1131,(R (R (R Z4853 u8 8) u42 42) u106 106),Z1131,Z1131⟩,⟨Z1962,(R (R Z5674 u42 42) u106 106),Z1962,Z1962⟩,⟨Z2780,(R (R Z6773 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨(R u87 Z342 87),(R Z4040 u8 8),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1278 u26 26),Z5003,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5790 u42 42) u106 106),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2968 u26 26),(R (R Z7373 u16 16) u80 80),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4344 u22 22),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u90 Z1450 90),(R (R Z5262 u42 42) u106 106),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6112,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R (R Z3208 u94 94) u110 110),(R (R Z7786 u64 64) u94 94),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨(R u87 Z981 87),Z4624,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R (R Z1672 u80 80) u94 94),(R (R Z5403 u42 42) u106 106),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2614 113),Z6408,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3595,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1006,Z4704,Z1006,Z1006⟩,⟨(R Z1782 u106 106),(R (R (R Z5458 u22 22) u42 42) u106 106),(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨Z2668,Z6488,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z206 1),Z3859,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1185 87),(R Z4901 u8 8),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z2020 u47 47),Z5715,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2841,(R Z7030 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R Z404 u80 80),Z4113,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5033,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u107 Z2238 107),Z5850,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3035 107),Z7401,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110),(R (R Z4490 u42 42) u106 106),(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110)⟩,⟨(R Z1514 u94 94),Z5290,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2508 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3656,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1029,(R Z4779 u8 8),Z1029,Z1029⟩,⟨Z1859,(R Z5485 u22 22),Z1859,Z1859⟩,⟨(R u49 Z2694 49),(R Z6576 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 Z281 78),Z3881,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1201,Z4943,Z1201,Z1201⟩,⟨Z2061,Z5743,Z2061,Z2061⟩,⟨Z2869,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2869,Z2869⟩⟩,⟨⟨Z512,Z4234,Z512,Z512⟩,⟨Z1399,Z5199,Z1399,Z1399⟩,⟨(R u107 Z2278 107),Z5984,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3096,Z7526,Z3096,Z3096⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4534,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1584,(R Z5324 u22 22),Z1584,Z1584⟩,⟨(R u49 Z2525 49),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1070 87),(R (R (R (R Z4807 u8 8) u22 22) u42 42) u106 106),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1887,(R (R Z5657 u42 42) u106 106),Z1887,Z1887⟩,⟨Z2762,Z6660,Z2762,Z2762⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R Z3991 u8 8) u22 22),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1238,(R Z4963 u22 22),Z1238,Z1238⟩,⟨Z2090,Z5772,Z2090,Z2090⟩,⟨Z2889,(R (R Z7356 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨Z579,Z4296,Z579,Z579⟩,⟨Z1432,Z5247,Z1432,Z1432⟩,⟨(R u109 Z2322 109),Z6056,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3150 109),Z7693,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z932,(R (R Z4597 u42 42) u106 106),Z932,Z932⟩,⟨Z1626,(R (R Z5376 u42 42) u106 106),Z1626,Z1626⟩,⟨(R u113 Z2558 113),Z6360,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3465⟩⟩,⟨⟨⟨Z179,Z3811,Z179,Z179⟩,⟨Z1140,(R Z4857 u8 8),Z1140,Z1140⟩,⟨Z1979,Z5685,Z1979,Z1979⟩,⟨Z2784,Z6781,Z2784,Z2784⟩⟩,⟨⟨(R u87 Z346 87),(R Z4062 u22 22),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1284 90),Z5008,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2214 43),(R (R Z5796 u42 42) u106 106),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2973,(R (R Z7379 u16 16) u80 80),Z2973,Z2973⟩⟩,⟨⟨Z618,(R (R (R Z4348 u22 22) u42 42) u106 106),Z618,Z618⟩,⟨(R u90 Z1454 90),Z5266,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6132,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),(R Z7802 u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩,⟨⟨Z990,(R (R Z4628 u42 42) u106 106),Z990,Z990⟩,⟨(R Z1676 u80 80),Z5409,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨Z2628,Z6424,Z2628,Z2628⟩,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3555,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z995,(R (R Z4652 u42 42) u106 106),Z995,Z995⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5445 u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2646,(R Z6448 u64 64),Z2646,Z2646⟩⟩,⟨⟨Z186,Z3828,Z186,Z186⟩,⟨(R Z1147 u94 94),(R Z4873 u8 8),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z1990 u110 110),(R (R Z5696 u42 42) u106 106),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u63 Z2795 63),Z6821,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z385,Z4080,Z385,Z385⟩,⟨Z1306,Z5019,Z1306,Z1306⟩,⟨(R u43 Z2224 43),Z5812,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u90 Z2987 90),(R (R Z7386 u16 16) u80 80),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4356 u22 22),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1459,Z5273,Z1459,Z1459⟩,⟨(R (R Z2483 u80 80) u110 110),Z6152,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3302,(R Z7826 u64 64),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3604,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1018,(R Z4740 u8 8),Z1018,Z1018⟩,⟨(R u107 Z1819 107),(R Z5473 u22 22),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2674,Z6508,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z231 65),Z3864,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1190 87),Z4927,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2046,Z5723,Z2046,Z2046⟩,⟨Z2850,(R Z7094 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z434 65),(R Z4196 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,(R (R Z5043 u42 42) u106 106),Z1360,Z1360⟩,⟨(R u43 Z2247 43),(R (R Z5860 u42 42) u106 106),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3067,Z7429,Z3067,Z3067⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4504,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R Z5299 u42 42) u106 106),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u113 Z2513 113),(R (R Z6256 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3677,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1035,(R Z4791 u8 8),Z1035,Z1035⟩,⟨Z1874,(R (R (R Z5494 u22 22) u42 42) u106 106),Z1874,Z1874⟩,⟨(R u113 Z2718 113),(R Z6592 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z288 78),Z3886,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u23 23),Z4948,(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,⟨Z2078,Z5754,Z2078,Z2078⟩,⟨Z2877,(R (R Z7335 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u107 Z542 107),Z4240,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1411,Z5205,Z1411,Z1411⟩,⟨(R u45 Z2301 45),Z6008,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3103,(R Z7626 u64 64),Z3103,Z3103⟩⟩,⟨⟨Z883,Z4556,Z883,Z883⟩,⟨(R u87 Z1600 87),Z5356,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u49 Z2531 49),Z6312,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3388⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨(R u87 Z1083 87),(R Z4840 u8 8),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u109 Z1918 109),Z5663,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2773,(R Z6688 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R u87 Z332 87),(R Z4014 u8 8),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1244,Z4994,Z1244,Z1244⟩,⟨Z2095,Z5779,Z2095,Z2095⟩,⟨(R u113 Z2928 113),(R (R (R Z7363 u16 16) u80 80) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z593,(R Z4326 u22 22),Z593,Z593⟩,⟨(R u90 Z1443 90),Z5253,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 Z2327 109),Z6072,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3179 u64 64),Z7744,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u87 Z967 87),Z4605,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5384 u42 42) u106 106),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2588 49),Z6380,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z999,(R (R Z4678 u42 42) u106 106),Z999,Z999⟩,⟨Z1743,(R Z5449 u22 22),Z1743,Z1743⟩,⟨Z2651,Z6464,Z2651,Z2651⟩⟩,⟨⟨Z190,Z3843,Z190,Z190⟩,⟨(R u87 Z1178 87),(R (R (R Z4889 u8 8) u42 42) u106 106),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z1995 u110 110),Z5703,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨(R u87 Z2817 87),(R Z6873 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z392,Z4092,Z392,Z392⟩,⟨(R u90 Z1341 90),Z5024,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2228 107),(R (R Z5824 u42 42) u106 106),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R u109 Z659 109),Z4470,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1468,Z5280,Z1468,Z1468⟩,⟨(R u49 Z2490 49),Z6176,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3306,Z7837,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1022,(R Z4749 u8 8),Z1022,Z1022⟩,⟨Z1837,(R Z5477 u22 22),Z1837,Z1837⟩,⟨Z2678,Z6540,Z2678,Z2678⟩⟩,⟨⟨Z244,Z3874,Z244,Z244⟩,⟨(R u87 Z1194 87),Z4932,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2050,Z5730,Z2050,Z2050⟩,⟨Z2859,Z7253,Z2859,Z2859⟩⟩,⟨⟨Z459,Z4214,Z459,Z459⟩,⟨Z1383,Z5048,Z1383,Z1383⟩,⟨(R u43 Z2251 43),Z5956,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3075 u64 64),Z7479,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z773 u80 80),Z4516,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1572,Z5304,Z1572,Z1572⟩,⟨(R u113 Z2517 113),(R (R Z6264 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3326⟩⟩,⟨⟨⟨Z88,Z3684,Z88,Z88⟩,⟨Z1040,(R Z4795 u8 8),Z1040,Z1040⟩,⟨Z1879,(R Z5501 u22 22),Z1879,Z1879⟩,⟨Z2734,Z6608,Z2734,Z2734⟩⟩,⟨⟨Z292,Z3930,Z292,Z292⟩,⟨(R u87 Z1231 87),(R Z4955 u22 22),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2083,(R (R Z5762 u42 42) u106 106),Z2083,Z2083⟩,⟨Z2881,(R (R Z7340 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨(R u107 Z551 107),Z4268,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1419,(R Z5213 u22 22),Z1419,Z1419⟩,⟨(R u45 Z2309 45),Z6024,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3115 45),Z7674,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4570,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u87 Z1606 87),Z5361,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2551 113),Z6332,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3434⟩⟩,⟨⟨⟨Z172,Z3769,Z172,Z172⟩,⟨Z1125,(R Z4846 u8 8),Z1125,Z1125⟩,⟨Z1949,Z5667,Z1949,Z1949⟩,⟨Z2777,(R Z6708 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u87 Z336 87),(R (R (R Z4028 u8 8) u42 42) u106 106),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1253,Z4998,Z1253,Z1253⟩,⟨Z2100,Z5784,Z2100,Z2100⟩,⟨Z2946,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z607,(R Z4338 u22 22),Z607,Z607⟩,⟨Z1447,Z5258,Z1447,Z1447⟩,⟨(R u45 Z2337 45),Z6096,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3195,Z7755,Z3195,Z3195⟩⟩,⟨⟨Z971,Z4612,Z971,Z971⟩,⟨Z1658,(R (R Z5397 u42 42) u106 106),Z1658,Z1658⟩,⟨(R u113 Z2604 113),Z6396,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1003,Z4694,Z1003,Z1003⟩,⟨(R Z1779 u106 106),(R Z5455 u22 22),(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨Z2663,Z6476,Z2663,Z2663⟩⟩,⟨⟨Z194,Z3849,Z194,Z194⟩,⟨(R u87 Z1182 87),(R Z4894 u8 8),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2015,Z5712,Z2015,Z2015⟩,⟨(R u87 Z2832 87),(R (R Z6926 u16 16) u80 80),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z401 u80 80),Z4104,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u90 Z1348 90),(R (R Z5030 u42 42) u106 106),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2235 107),(R (R Z5838 u42 42) u106 106),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),Z4478,(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1492,Z5285,Z1492,Z1492⟩,⟨(R u49 Z2505 49),(R Z6200 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1026,(R Z4775 u8 8),Z1026,Z1026⟩,⟨Z1850,(R (R (R Z5482 u22 22) u42 42) u106 106),Z1850,Z1850⟩,⟨(R u49 Z2682 49),Z6560,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z275 78),Z3878,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u87 Z1198 87),Z4940,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2055,(R (R Z5739 u42 42) u106 106),Z2055,Z2055⟩,⟨(R Z2866 u64 64),(R (R Z7310 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u78 Z496 78),Z4224,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1395,Z5196,Z1395,Z1395⟩,⟨(R u107 Z2275 107),Z5972,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3085,Z7504,Z3085,Z3085⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4529 u42 42) u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1578,Z5310,Z1578,Z1578⟩,⟨Z2522,(R (R Z6284 u16 16) u80 80),Z2522,Z2522⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R Z4804 u8 8) u22 22),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1884,Z5653,Z1884,Z1884⟩,⟨Z2751,Z6624,Z2751,Z2751⟩⟩,⟨⟨Z315,(R Z3988 u8 8),Z315,Z315⟩,⟨(R u87 Z1235 87),(R (R (R Z4960 u22 22) u42 42) u106 106),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2087,(R (R Z5768 u42 42) u106 106),Z2087,Z2087⟩,⟨Z2885,(R (R (R Z7352 u16 16) u64 64) u80 80),Z2885,Z2885⟩⟩,⟨⟨(R u107 Z558 107),Z4284,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1423,(R Z5217 u22 22),Z1423,Z1423⟩,⟨(R u109 Z2319 109),Z6044,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3137 109),(R Z7681 u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u90 Z924 90),Z4582,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u87 Z1615 87),Z5368,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2555 113),(R Z6348 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3460⟩⟩,⟨⟨⟨Z176,Z3794,Z176,Z176⟩,⟨Z1133,(R Z4854 u8 8),Z1133,Z1133⟩,⟨Z1964,Z5678,Z1964,Z1964⟩,⟨Z2781,(R (R Z6775 u16 16) u80 80),Z2781,Z2781⟩⟩,⟨⟨(R u87 Z343 87),(R Z4044 u8 8),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1279 u26 26),Z5004,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5791,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2970 u26 26) u42 42),(R (R Z7374 u16 16) u80 80),(R (R Z2970 u26 26) u42 42),(R (R Z2970 u26 26) u42 42)⟩⟩,⟨⟨Z615,(R (R (R Z4345 u22 22) u42 42) u106 106),Z615,Z615⟩,⟨(R u90 Z1451 90),Z5263,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨Z2435,Z6116,Z2435,Z2435⟩,⟨(R (R Z3209 u94 94) u110 110),(R Z7787 u94 94),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z982,(R (R Z4625 u42 42) u106 106),Z982,Z982⟩,⟨(R Z1673 u94 94),(R (R Z5404 u42 42) u106 106),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2616 113),Z6412,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3598,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1007,Z4712,Z1007,Z1007⟩,⟨Z1784,(R Z5459 u22 22),Z1784,Z1784⟩,⟨Z2669,(R Z6492 u64 64),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z221 65),Z3860,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1186 87),Z4921,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z2021 u47 47),(R (R Z5719 u42 42) u106 106),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2843,(R Z7035 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R Z405 u80 80),Z4114,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5034,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u107 Z2239 107),(R (R Z5853 u42 42) u106 106),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3041 107),Z7406,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z724,(R (R Z4492 u42 42) u106 106),Z724,Z724⟩,⟨(R Z1515 u94 94),(R (R Z5292 u42 42) u106 106),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2509 113),(R (R Z6240 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3658,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1030,(R Z4780 u8 8),Z1030,Z1030⟩,⟨Z1862,(R (R (R Z5488 u22 22) u42 42) u106 106),Z1862,Z1862⟩,⟨Z2705,(R Z6577 u94 94),Z2705,Z2705⟩⟩,⟨⟨(R u78 Z282 78),Z3882,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1219,Z4944,Z1219,Z1219⟩,⟨Z2063,Z5744,Z2063,Z2063⟩,⟨Z2871,(R (R Z7326 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u43 Z519 43),Z4236,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1407,Z5201,Z1407,Z1407⟩,⟨(R Z2294 u106 106),Z5988,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3099,(R Z7560 u64 64),Z3099,Z3099⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4536,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u63 Z1585 63),Z5352,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u49 Z2526 49),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1071 87),(R (R Z4809 u8 8) u22 22),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1888,Z5658,Z1888,Z1888⟩,⟨Z2764,Z6676,Z2764,Z2764⟩⟩,⟨⟨Z328,(R (R Z3992 u8 8) u22 22),Z328,Z328⟩,⟨Z1239,(R Z4964 u22 22),Z1239,Z1239⟩,⟨Z2091,(R (R Z5774 u42 42) u106 106),Z2091,Z2091⟩,⟨Z2891,(R (R Z7357 u16 16) u80 80),Z2891,Z2891⟩⟩,⟨⟨(R Z587 u16 16),Z4300,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1433,Z5248,Z1433,Z1433⟩,⟨(R u109 Z2323 109),Z6060,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3151 109),(R Z7722 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z936,(R (R Z4598 u42 42) u106 106),Z936,Z936⟩,⟨Z1627,Z5377,Z1627,Z1627⟩,⟨Z2575,Z6364,Z2575,Z2575⟩,Z3467⟩⟩,⟨⟨⟨Z180,Z3817,Z180,Z180⟩,⟨(R Z1142 u94 94),(R (R (R Z4862 u8 8) u42 42) u106 106),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1981,(R (R Z5687 u42 42) u106 106),Z1981,Z1981⟩,⟨Z2785,Z6788,Z2785,Z2785⟩⟩,⟨⟨Z348,(R Z4064 u22 22),Z348,Z348⟩,⟨(R u90 Z1286 90),Z5009,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u43 Z2217 43),(R (R Z5802 u42 42) u106 106),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u90 Z2976 90),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4349 u22 22),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u90 Z1455 90),Z5269,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z6136 u94 94),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),Z7808,(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩,⟨⟨Z991,Z4632,Z991,Z991⟩,⟨(R (R Z1677 u80 80) u94 94),Z5410,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨Z2633,Z6428,Z2633,Z2633⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3557,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z996,Z4656,Z996,Z996⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5446 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2647,Z6452,Z2647,Z2647⟩⟩,⟨⟨Z187,Z3829,Z187,Z187⟩,⟨(R u87 Z1175 87),(R Z4874 u8 8),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z1991 u110 110),Z5698,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u63 Z2801 63),Z6824,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z386,Z4084,Z386,Z386⟩,⟨(R u90 Z1335 90),Z5021,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R (R u43 Z2225 43) u47 47),Z5814,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u90 Z2990 90),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4360 u22 22),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1464,Z5274,Z1464,Z1464⟩,⟨(R (R Z2484 u80 80) u110 110),Z6156,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3303,(R Z7832 u64 64),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1019,(R Z4742 u8 8),Z1019,Z1019⟩,⟨(R u107 Z1827 107),(R Z5474 u22 22),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2675,Z6516,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1191 87),Z4928,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2047,(R (R Z5726 u42 42) u106 106),Z2047,Z2047⟩,⟨Z2852,(R Z7171 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z437 65),Z4206,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1361,(R (R Z5044 u42 42) u106 106),Z1361,Z1361⟩,⟨(R u43 Z2248 43),Z5864,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3068,(R Z7433 u64 64),Z3068,Z3068⟩⟩,⟨⟨(R Z750 u47 47),Z4506,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R (R Z1541 u22 22) u26 26),(R (R Z5300 u42 42) u106 106),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u113 Z2514 113),(R (R (R Z6257 u16 16) u80 80) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3680,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1036,(R Z4792 u8 8),Z1036,Z1036⟩,⟨Z1875,(R (R (R Z5495 u22 22) u42 42) u106 106),Z1875,Z1875⟩,⟨(R u113 Z2720 113),(R Z6596 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z289,Z3906,Z289,Z289⟩,⟨(R u87 Z1228 87),Z4949,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2079,(R (R Z5755 u42 42) u106 106),Z2079,Z2079⟩,⟨Z2878,(R (R Z7337 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u107 Z545 107),Z4244,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1412,Z5206,Z1412,Z1412⟩,⟨(R u45 Z2306 45),Z6012,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3104,Z7644,Z3104,Z3104⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z4560,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1601,(R (R Z5357 u42 42) u106 106),Z1601,Z1601⟩,⟨(R u49 Z2532 49),(R Z6316 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3412⟩⟩,⟨⟨⟨Z156,Z3764,Z156,Z156⟩,⟨Z1093,(R (R (R Z4843 u8 8) u42 42) u106 106),Z1093,Z1093⟩,⟨(R u109 Z1931 109),Z5664,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2774,Z6692,Z2774,Z2774⟩⟩,⟨⟨Z333,(R Z4016 u8 8),Z333,Z333⟩,⟨Z1245,Z4995,Z1245,Z1245⟩,⟨Z2096,Z5780,Z2096,Z2096⟩,⟨(R u113 Z2934 113),(R (R (R Z7364 u16 16) u80 80) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z594,(R Z4328 u22 22),Z594,Z594⟩,⟨Z1444,Z5254,Z1444,Z1444⟩,⟨(R (R u109 Z2328 109) u110 110),Z6076,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R Z3181 u64 64),(R Z7747 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u87 Z968 87),Z4607,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5391 u42 42) u106 106),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2591 49),Z6384,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1000,(R (R Z4680 u42 42) u106 106),Z1000,Z1000⟩,⟨Z1754,(R Z5450 u22 22),Z1754,Z1754⟩,⟨Z2659,Z6466,Z2659,Z2659⟩⟩,⟨⟨Z191,Z3845,Z191,Z191⟩,⟨(R u87 Z1179 87),(R (R (R Z4890 u8 8) u42 42) u106 106),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1996,Z5705,Z1996,Z1996⟩,⟨Z2819,Z6874,Z2819,Z2819⟩⟩,⟨⟨Z395,(R (R Z4098 u42 42) u106 106),Z395,Z395⟩,⟨(R u90 Z1342 90),Z5025,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2229 107),(R (R Z5825 u42 42) u106 106),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3009 43),(R (R Z7392 u16 16) u80 80),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u109 Z660 109),Z4472,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1471,Z5281,Z1471,Z1471⟩,⟨(R u49 Z2491 49),Z6180,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3307,Z7843,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R (R Z4769 u8 8) u22 22),Z1023,Z1023⟩,⟨Z1843,(R Z5478 u22 22),Z1843,Z1843⟩,⟨Z2679,Z6544,Z2679,Z2679⟩⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,⟨(R u87 Z1195 87),Z4933,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2051,(R (R Z5732 u42 42) u106 106),Z2051,Z2051⟩,⟨(R Z2861 u64 64),(R (R Z7301 u16 16) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R (R Z484 u14 14) u26 26) u42 42),Z4216,(R (R (R Z484 u14 14) u26 26) u42 42),(R (R (R Z484 u14 14) u26 26) u42 42)⟩,⟨Z1385,Z5049,Z1385,Z1385⟩,⟨(R u43 Z2252 43),Z5960,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3077 u64 64),(R Z7482 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z774 u80 80),Z4518,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1573,Z5305,Z1573,Z1573⟩,⟨(R u113 Z2518 113),(R (R Z6272 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3716,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1041,(R Z4797 u8 8),Z1041,Z1041⟩,⟨Z1880,(R Z5503 u22 22),Z1880,Z1880⟩,⟨Z2737,Z6612,Z2737,Z2737⟩⟩,⟨⟨(R u78 Z293 78),(R Z3976 u8 8),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u87 Z1232 87),(R Z4957 u22 22),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2084,Z5763,Z2084,Z2084⟩,⟨Z2882,(R (R (R Z7342 u16 16) u64 64) u80 80),Z2882,Z2882⟩⟩,⟨⟨(R u107 Z554 107),Z4272,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1420,(R Z5214 u22 22),Z1420,Z1420⟩,⟨(R u45 Z2310 45),(R Z6028 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u63 (R u45 Z3117 45) 63),Z7675,(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨(R u90 Z920 90),Z4572,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u87 Z1609 87),Z5363,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2552 113),Z6336,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3436⟩⟩,⟨⟨⟨Z173,Z3771,Z173,Z173⟩,⟨Z1127,(R Z4847 u8 8),Z1127,Z1127⟩,⟨Z1950,Z5669,Z1950,Z1950⟩,⟨Z2778,(R Z6712 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u87 Z340 87),(R Z4032 u8 8),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1254,Z4999,Z1254,Z1254⟩,⟨Z2101,Z5786,Z2101,Z2101⟩,⟨Z2947,(R (R Z7370 u16 16) u80 80),Z2947,Z2947⟩⟩,⟨⟨(R Z612 u80 80),(R Z4340 u22 22),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1448,Z5259,Z1448,Z1448⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6100 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3205 u110 110),Z7759,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u87 Z979 87),Z4614,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1660,Z5398,Z1660,Z1660⟩,⟨(R u113 Z2605 113),(R Z6400 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1004,Z4696,Z1004,Z1004⟩,⟨Z1780,(R Z5456 u22 22),Z1780,Z1780⟩,⟨Z2665,Z6480,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z195 1),Z3854,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1183 87),(R Z4896 u8 8),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R Z2017 u47 47),Z5713,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R Z2834 u127 127),(R (R (R Z6931 u16 16) u64 64) u80 80),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z402,Z4108,Z402,Z402⟩,⟨(R u90 Z1349 90),Z5031,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2236 107),(R (R Z5839 u42 42) u106 106),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3028 107),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110),Z4480,(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110)⟩,⟨Z1503,(R (R Z5286 u42 42) u106 106),Z1503,Z1503⟩,⟨(R u113 Z2506 113),Z6208,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3311 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3652,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1027,(R Z4777 u8 8),Z1027,Z1027⟩,⟨Z1853,(R Z5483 u22 22),Z1853,Z1853⟩,⟨(R u49 Z2687 49),Z6564,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z276,Z3879,Z276,Z276⟩,⟨(R u87 Z1199 87),Z4941,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2057,(R (R Z5740 u42 42) u106 106),Z2057,Z2057⟩,⟨Z2867,(R (R Z7312 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R Z4230 u42 42) u106 106),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1397,Z5197,Z1397,Z1397⟩,⟨(R u107 Z2276 107),Z5976,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3089,Z7507,Z3089,Z3089⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4532 u42 42) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 Z1579 63),(R Z5317 u22 22),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u49 Z2523 49),(R (R Z6288 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z4805 u8 8) u22 22),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1885,Z5655,Z1885,Z1885⟩,⟨(R Z2756 u22 22),Z6640,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z318,(R (R Z3989 u8 8) u22 22),Z318,Z318⟩,⟨(R u87 Z1236 87),(R Z4961 u22 22),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2088,Z5769,Z2088,Z2088⟩,⟨Z2886,(R (R (R Z7353 u16 16) u80 80) u94 94),Z2886,Z2886⟩⟩,⟨⟨Z559,(R (R Z4292 u42 42) u106 106),Z559,Z559⟩,⟨Z1430,(R Z5218 u22 22),Z1430,Z1430⟩,⟨(R u109 Z2320 109),Z6048,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3139 109),Z7682,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u90 Z926 90),Z4592,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R Z1621 u127 127),Z5371,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2556 113),Z6352,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3462⟩⟩,⟨⟨⟨Z177,Z3800,Z177,Z177⟩,⟨Z1134,(R Z4855 u8 8),Z1134,Z1134⟩,⟨Z1967,(R (R Z5681 u42 42) u106 106),Z1967,Z1967⟩,⟨Z2782,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2782,Z2782⟩⟩,⟨⟨Z344,Z4056,Z344,Z344⟩,⟨(R u90 Z1281 90),(R (R Z5006 u42 42) u106 106),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u43 Z2212 43),Z5792,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2971 u26 26) u42 42),(R (R (R Z7376 u16 16) u64 64) u80 80),(R (R Z2971 u26 26) u42 42),(R (R Z2971 u26 26) u42 42)⟩⟩,⟨⟨(R Z616 u80 80),(R (R (R Z4346 u22 22) u42 42) u106 106),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u90 Z1452 90),Z5264,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6120,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨(R (R Z3210 u94 94) u110 110),(R (R Z7790 u64 64) u94 94),(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩,⟨⟨Z986,(R (R Z4626 u42 42) u106 106),Z986,Z986⟩,⟨(R (R Z1674 u80 80) u94 94),(R (R Z5405 u42 42) u106 106),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2617 113),(R Z6416 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3599,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1008,Z4716,Z1008,Z1008⟩,⟨(R u43 Z1789 43),(R Z5460 u22 22),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2671,Z6496,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z225 65),Z3861,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1187 87),(R Z4922 u22 22),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2032,Z5720,Z2032,Z2032⟩,⟨Z2844,(R (R Z7062 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z406,Z4115,Z406,Z406⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R Z5036 u42 42) u106 106),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u107 Z2240 107),(R (R Z5854 u42 42) u106 106),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3045 107),(R Z7410 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4493,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R Z1516 u94 94),Z5293,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2510 113),(R (R Z6244 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3315 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3660,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1031,(R Z4781 u8 8),Z1031,Z1031⟩,⟨Z1869,(R Z5489 u22 22),Z1869,Z1869⟩,⟨(R u113 Z2708 113),(R Z6580 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z284 78),Z3883,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),Z4945,(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨Z2066,Z5745,Z2066,Z2066⟩,⟨Z2872,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2872,Z2872⟩⟩,⟨⟨(R u43 Z522 43),Z4237,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1408,(R (R Z5202 u42 42) u106 106),Z1408,Z1408⟩,⟨(R u45 Z2298 45),Z5992,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3100,Z7593,Z3100,Z3100⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4540,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u63 Z1588 63),Z5353,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u49 Z2527 49),Z6296,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3760,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1072 87),(R (R Z4810 u8 8) u22 22),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1889,Z5659,Z1889,Z1889⟩,⟨Z2769,Z6680,Z2769,Z2769⟩⟩,⟨⟨(R u87 Z329 87),(R Z4004 u8 8),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1241,Z4991,Z1241,Z1241⟩,⟨Z2092,(R (R Z5775 u42 42) u106 106),Z2092,Z2092⟩,⟨Z2893,(R (R Z7358 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R Z588 u16 16),Z4308,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u90 Z1440 90),Z5249,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u109 Z2324 109),Z6064,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3153 u127 127),Z7723,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R Z957 u23 23),(R (R Z4599 u42 42) u106 106),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1630,Z5379,Z1630,Z1630⟩,⟨(R u49 Z2576 49),(R Z6368 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3488⟩⟩,⟨⟨⟨Z181,Z3820,Z181,Z181⟩,⟨(R Z1143 u94 94),(R Z4868 u8 8),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1982,(R (R Z5693 u42 42) u106 106),Z1982,Z1982⟩,⟨Z2786,(R Z6792 u64 64),Z2786,Z2786⟩⟩,⟨⟨Z380,Z4074,Z380,Z380⟩,⟨(R u90 Z1287 90),Z5010,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2218 43),(R (R Z5803 u42 42) u106 106),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u90 Z2979 90),(R (R Z7383 u16 16) u80 80),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4350 u22 22),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1456,Z5270,Z1456,Z1456⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6140,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R Z7811 u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩,⟨⟨Z992,Z4636,Z992,Z992⟩,⟨Z1678,Z5413,Z1678,Z1678⟩,⟨Z2636,Z6432,Z2636,Z2636⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3559,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z997,(R (R Z4674 u42 42) u106 106),Z997,Z997⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5447 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2648,Z6456,Z2648,Z2648⟩⟩,⟨⟨Z188,Z3830,Z188,Z188⟩,⟨(R u87 Z1176 87),(R (R (R Z4877 u8 8) u42 42) u106 106),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z1993 u110 110),Z5699,(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨(R u63 Z2804 63),(R Z6828 u64 64),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z389,Z4086,Z389,Z389⟩,⟨(R u90 Z1336 90),Z5022,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u107 Z2226 107),(R (R Z5817 u42 42) u106 106),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2993 u106 106),(R (R Z7388 u16 16) u80 80),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4362 u22 22),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1466,Z5275,Z1466,Z1466⟩,⟨(R (R Z2485 u80 80) u110 110),Z6160,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3304,Z7833,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1020,(R (R (R Z4745 u8 8) u42 42) u106 106),Z1020,Z1020⟩,⟨(R u107 Z1828 107),(R (R (R Z5475 u22 22) u42 42) u106 106),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2676,Z6524,Z2676,Z2676⟩⟩,⟨⟨(R u65 Z237 65),Z3868,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1192 87),Z4930,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2048,Z5727,Z2048,Z2048⟩,⟨Z2853,(R (R Z7182 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z440 65),Z4208,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,(R (R Z5045 u42 42) u106 106),Z1362,Z1362⟩,⟨(R u43 Z2249 43),Z5866,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3073 u64 64),Z7448,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z767,Z4508,Z767,Z767⟩,⟨(R (R Z1543 u14 14) u22 22),(R (R Z5301 u42 42) u106 106),(R (R Z1543 u14 14) u22 22),(R (R Z1543 u14 14) u22 22)⟩,⟨(R u113 Z2515 113),(R (R (R Z6260 u16 16) u80 80) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3682,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1037,(R (R (R Z4793 u8 8) u42 42) u106 106),Z1037,Z1037⟩,⟨Z1876,(R (R (R Z5496 u22 22) u42 42) u106 106),Z1876,Z1876⟩,⟨(R u113 Z2725 113),(R (R Z6600 u64 64) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3910,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u87 Z1229 87),Z4950,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2080,Z5756,Z2080,Z2080⟩,⟨Z2879,(R (R Z7338 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R u107 Z547 107),Z4246,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1413,(R Z5210 u22 22),Z1413,Z1413⟩,⟨(R u45 Z2307 45),Z6016,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3105,Z7647,Z3105,Z3105⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (R Z4566 u42 42) u106 106),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R u87 Z1603 87),Z5358,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2549 113),Z6320,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3418⟩⟩,⟨⟨⟨Z161,Z3765,Z161,Z161⟩,⟨Z1122,(R Z4844 u8 8),Z1122,Z1122⟩,⟨Z1943,Z5665,Z1943,Z1943⟩,⟨Z2775,Z6696,Z2775,Z2775⟩⟩,⟨⟨(R u87 Z334 87),(R Z4020 u8 8),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1246,(R (R Z4996 u42 42) u106 106),Z1246,Z1246⟩,⟨Z2098,Z5781,Z2098,Z2098⟩,⟨(R u113 Z2937 113),(R (R (R Z7366 u16 16) u80 80) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z599,(R Z4334 u22 22),Z599,Z599⟩,⟨Z1445,Z5255,Z1445,Z1445⟩,⟨(R u45 Z2331 45),Z6084,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3182 u64 64),Z7750,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u87 Z969 87),Z4608,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5392,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2602 113),Z6388,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3578,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1001,(R (R Z4684 u42 42) u106 106),Z1001,Z1001⟩,⟨(R Z1755 u42 42),(R Z5451 u22 22),(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨Z2660,Z6468,Z2660,Z2660⟩⟩,⟨⟨Z192,Z3847,Z192,Z192⟩,⟨(R u87 Z1180 87),(R (R (R Z4891 u8 8) u42 42) u106 106),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2006,Z5709,Z2006,Z2006⟩,⟨(R u87 Z2820 87),(R Z6877 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z398,(R (R Z4100 u42 42) u106 106),Z398,Z398⟩,⟨(R u90 Z1343 90),Z5026,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2230 107),(R (R Z5826 u42 42) u106 106),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R (R Z7393 u16 16) u80 80),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R u78 Z702 78),Z4474,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1489,Z5282,Z1489,Z1489⟩,⟨(R u49 Z2492 49),Z6184,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3308,(R Z7845 u64 64),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1024,(R Z4772 u8 8),Z1024,Z1024⟩,⟨Z1847,(R Z5479 u22 22),Z1847,Z1847⟩,⟨Z2680,Z6552,Z2680,Z2680⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z3876,(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨(R u87 Z1196 87),Z4934,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2052,Z5734,Z2052,Z2052⟩,⟨(R Z2864 u64 64),(R (R Z7303 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u78 Z486 78),Z4218,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1391,Z5052,Z1391,Z1391⟩,⟨(R u107 Z2273 107),Z5964,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3078 u64 64),(R Z7487 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z775 u80 80),Z4520,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1575,Z5307,Z1575,Z1575⟩,⟨(R u113 Z2520 113),(R (R Z6276 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1042,(R (R Z4801 u8 8) u22 22),Z1042,Z1042⟩,⟨Z1881,(R Z5504 u22 22),Z1881,Z1881⟩,⟨Z2746,Z6616,Z2746,Z2746⟩⟩,⟨⟨Z296,(R Z3982 u8 8),Z296,Z296⟩,⟨(R u87 Z1233 87),(R Z4958 u22 22),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2085,Z5764,Z2085,Z2085⟩,⟨Z2883,(R (R Z7345 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨(R u107 Z556 107),Z4276,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1421,(R Z5215 u22 22),Z1421,Z1421⟩,⟨(R u45 Z2311 45),Z6032,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u63 (R u45 Z3119 45) 63),Z7678,(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨Z921,Z4576,Z921,Z921⟩,⟨Z1610,Z5364,Z1610,Z1610⟩,⟨(R u113 Z2553 113),Z6340,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3437⟩⟩,⟨⟨⟨Z174,Z3773,Z174,Z174⟩,⟨Z1128,(R Z4850 u8 8),Z1128,Z1128⟩,⟨Z1961,Z5670,Z1961,Z1961⟩,⟨Z2779,(R (R Z6769 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z341,(R Z4036 u8 8),Z341,Z341⟩,⟨(R Z1275 u26 26),Z5000,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5789,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2957,(R (R Z7371 u16 16) u80 80),Z2957,Z2957⟩⟩,⟨⟨(R Z613 u80 80),(R Z4342 u22 22),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1449,Z5260,Z1449,Z1449⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6108 u16 16) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R Z3207 u94 94) u110 110),(R (R Z7775 u64 64) u94 94),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨(R u87 Z980 87),Z4616,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1669,Z5401,Z1669,Z1669⟩,⟨(R u113 Z2612 113),Z6404,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3593,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1005,Z4700,Z1005,Z1005⟩,⟨(R Z1781 u106 106),(R Z5457 u22 22),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨Z2667,Z6484,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z200 1),Z3858,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1184 87),(R Z4899 u8 8),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z2018 u47 47),Z5714,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2840,(R Z6958 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R Z403 u80 80),Z4112,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u90 Z1353 90),Z5032,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2237 107),(R (R Z5840 u42 42) u106 106),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3033 107),Z7399,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),Z4484,(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨(R Z1513 u94 94),Z5288,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2507 113),Z6216,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3654,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1028,(R (R (R Z4778 u8 8) u42 42) u106 106),Z1028,Z1028⟩,⟨Z1858,(R Z5484 u22 22),Z1858,Z1858⟩,⟨(R u49 Z2688 49),(R Z6568 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z277,Z3880,Z277,Z277⟩,⟨(R u87 Z1200 87),Z4942,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2060,(R (R Z5741 u42 42) u106 106),Z2060,Z2060⟩,⟨Z2868,(R (R Z7314 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4232 u42 42) u106 106),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1398,Z5198,Z1398,Z1398⟩,⟨(R u107 Z2277 107),Z5980,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3093,(R Z7511 u64 64),Z3093,Z3093⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4533,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u63 Z1582 63),(R (R (R Z5321 u22 22) u42 42) u106 106),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u49 Z2524 49),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1068 u23 23),(R (R Z4806 u8 8) u22 22),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1886,Z5656,Z1886,Z1886⟩,⟨(R Z2759 u22 22),Z6648,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R (R Z3990 u8 8) u22 22),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u87 Z1237 87),(R Z4962 u22 22),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2089,Z5770,Z2089,Z2089⟩,⟨Z2888,(R (R Z7354 u16 16) u80 80),Z2888,Z2888⟩⟩,⟨⟨Z565,Z4293,Z565,Z565⟩,⟨Z1431,(R Z5219 u22 22),Z1431,Z1431⟩,⟨(R u109 Z2321 109),Z6052,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3141 109),(R Z7684 u64 64),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u90 Z927 90),Z4596,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1625,Z5374,Z1625,Z1625⟩,⟨(R u113 Z2557 113),Z6356,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3463⟩⟩,⟨⟨⟨Z178,Z3806,Z178,Z178⟩,⟨Z1137,(R Z4856 u8 8),Z1137,Z1137⟩,⟨Z1969,Z5682,Z1969,Z1969⟩,⟨Z2783,Z6779,Z2783,Z2783⟩⟩,⟨⟨(R u87 Z345 87),Z4060,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u90 Z1283 90),Z5007,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2213 43),Z5794,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2972 u26 26) u42 42),(R (R Z7377 u16 16) u80 80),(R (R Z2972 u26 26) u42 42),(R (R Z2972 u26 26) u42 42)⟩⟩,⟨⟨(R Z617 u80 80),(R (R (R Z4347 u22 22) u42 42) u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u90 Z1453 90),Z5265,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R (R Z2457 u16 16) u47 47),Z6124,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R Z7793 u64 64) u94 94),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩,⟨⟨Z989,(R (R Z4627 u42 42) u106 106),Z989,Z989⟩,⟨(R (R Z1675 u80 80) u94 94),(R (R Z5406 u42 42) u106 106),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2626,Z6420,Z2626,Z2626⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3601,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1009,(R Z4734 u8 8),Z1009,Z1009⟩,⟨(R u43 Z1802 43),(R Z5462 u22 22),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2672,(R Z6500 u94 94),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z226 65),Z3862,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1188 87),Z4925,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2043,Z5721,Z2043,Z2043⟩,⟨Z2846,(R (R Z7065 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u1 Z408 1),Z4116,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5040,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2241 107),(R (R Z5857 u42 42) u106 106),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3047 u127 127),Z7424,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4494,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R Z1517 u94 94),Z5296,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2511 113),(R (R Z6248 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3316⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3671,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,(R Z4782 u8 8),Z1032,Z1032⟩,⟨Z1870,(R Z5491 u22 22),Z1870,Z1870⟩,⟨(R u113 Z2713 113),(R Z6584 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z285,Z3884,Z285,Z285⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R Z4946 u42 42) u106 106),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2076,Z5748,Z2076,Z2076⟩,⟨Z2873,(R (R Z7333 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨(R u43 Z525 43),Z4238,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1409,Z5203,Z1409,Z1409⟩,⟨(R u45 Z2299 45),(R Z5996 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3101,(R Z7622 u64 64),Z3101,Z3101⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4544,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u63 Z1591 63),Z5354,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u49 Z2529 49),Z6304,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1077,(R (R Z4811 u8 8) u22 22),Z1077,Z1077⟩,⟨(R u45 Z1892 45),Z5660,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2770,Z6684,Z2770,Z2770⟩⟩,⟨⟨Z330,(R Z4008 u8 8),Z330,Z330⟩,⟨Z1242,Z4992,Z1242,Z1242⟩,⟨Z2093,(R (R Z5776 u42 42) u106 106),Z2093,Z2093⟩,⟨(R u49 Z2895 49),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z589,(R Z4322 u22 22),Z589,Z589⟩,⟨(R u90 Z1441 90),Z5251,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u109 Z2325 109),(R Z6068 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3158,(R Z7737 u94 94),Z3158,Z3158⟩⟩,⟨⟨(R Z958 u23 23),(R (R Z4600 u42 42) u106 106),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1636,Z5380,Z1636,Z1636⟩,⟨(R u49 Z2578 49),Z6372,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3489⟩⟩,⟨⟨⟨Z184,Z3823,Z184,Z184⟩,⟨(R Z1145 u94 94),(R (R (R Z4870 u8 8) u42 42) u106 106),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1985,(R (R Z5694 u42 42) u106 106),Z1985,Z1985⟩,⟨Z2787,Z6794,Z2787,Z2787⟩⟩,⟨⟨Z382,Z4076,Z382,Z382⟩,⟨Z1292,(R (R Z5015 u42 42) u106 106),Z1292,Z1292⟩,⟨(R u43 Z2222 43),(R (R Z5804 u42 42) u106 106),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2983,(R (R Z7384 u16 16) u80 80),Z2983,Z2983⟩⟩,⟨⟨(R u45 Z634 45),(R Z4352 u22 22),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1457,(R (R Z5271 u42 42) u106 106),Z1457,Z1457⟩,⟨Z2478,Z6144,Z2478,Z2478⟩,⟨(R u63 (R Z3237 u47 47) 63),Z7812,(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨Z993,Z4640,Z993,Z993⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5415,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2639,Z6436,Z2639,Z2639⟩,Z3547⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28928 ok28928)
