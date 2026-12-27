import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s37641 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178801) (lf 57349) (lf 57349)) (node (lf 127005338443943) (lf 11543511084) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107668906181) (lf 8707908112678497615880) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257865) (lf 1071954575231434800) (lf 15638257865) (lf 15638257865))) (node (node (lf 92919001325701) (lf 3228009) (lf 92919001325701) (lf 92919001325701)) (node (lf 34637904994347) (lf 116561923440716) (lf 34637904994347) (lf 34637904994347)) (node (lf 1712209) (lf 882809985133166604) (lf 1712209) (lf 1712209)) (node (lf 132507192090831) (lf 8781695112063214223410) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 26939175854093) (lf 7379382255796850196496) (lf 26939175854093) (lf 26939175854093)) (node (lf 1387172460931514418) (lf 950357389050527782) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 1777875) (lf 1062930883168043028) (lf 1777875) (lf 1777875)) (node (lf 16846315699) (lf 9003056047545201262654) (lf 16846315699) (lf 16846315699))) (node (node (lf 101715094462613) (lf 6715398552731947221016) (lf 101715094462613) (lf 101715094462613)) (node (lf 34638307647519) (lf 6936642379230459625480) (lf 34638307647519) (lf 34638307647519)) (node (lf 1827023) (lf 7231970444888118886438) (lf 1827023) (lf 1827023)) (lf 115457138711704186097745982))) (node (node (node (lf 1089541) (lf 3359035) (lf 1089541) (lf 1089541)) (node (lf 31339370061833) (lf 11677728814) (lf 31339370061833) (lf 31339370061833)) (node (lf 15772262603) (lf 936830091722391564) (lf 15772262603) (lf 15772262603)) (node (lf 8255283307) (lf 1071960072789655600) (lf 8255283307) (lf 8255283307))) (node (node (lf 2885804043) (lf 3449251) (lf 2885804043) (lf 2885804043)) (node (lf 105015105904807) (lf 17046683744) (lf 105015105904807) (lf 105015105904807)) (node (lf 62127843418129) (lf 1153051255569743884) (lf 62127843418129) (lf 62127843418129)) (node (lf 9372026984762365821102) (lf 8707718987882426777656) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5436219409) (lf 756683910557270032) (lf 5436219409) (lf 5436219409)) (node (lf 135802505339063) (lf 140751649374256) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288981) (lf 9445579723841686962196) (lf 6510288981) (lf 6510288981)) (node (lf 2023655) (lf 8707908152260916215888) (lf 2023655) (lf 2023655))) (node (node (lf 1269907) (lf 8855355973274968883224) (lf 1269907) (lf 1269907)) (node (lf 1663171) (lf 765686706665242632) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 9445777892120896274470) (lf 1990887) (lf 1990887)) (lf 70927023841377))) (node (node (node (lf 2617368583) (lf 3490125) (lf 2617368583) (lf 2617368583)) (node (lf 32438747488267) (lf 109963377180726) (lf 32438747488267) (lf 32438747488267)) (node (lf 100344827939109294114897932) (lf 1098971775351734284) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930637) (lf 1071971067906097200) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 43432789811215) (lf 9664225296) (lf 43432789811215) (lf 43432789811215)) (node (lf 26941189333009) (lf 112158508318796) (lf 26941189333009) (lf 26941189333009)) (node (lf 941365585509941392) (lf 7674674275065304383502) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 70926084186193) (lf 9445804923614265196600) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 5704425491) (lf 109960827043856) (lf 5704425491) (lf 5704425491)) (node (lf 3825655833) (lf 1153044112905076798) (lf 3825655833) (lf 3825655833)) (node (lf 614427) (lf 9445804903823055896596) (lf 614427) (lf 614427)) (lf 16443580601)) (node (node (lf 105014032031887) (lf 10604216350) (lf 105014032031887) (lf 105014032031887)) (node (lf 8412634141899923931268) (lf 7674647250169005228040) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908965) (lf 7231952432688632627242) (lf 1908965) (lf 1908965)) (lf 3178761))) (node (node (node (lf 40134926016521) (lf 3391835) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941055131661) (lf 786490) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364644900102929465414) (lf 1098976173398310924) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307497500845) (lf 9445561725935851864114) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96217938911371) (lf 14227767363) (lf 96217938911371) (lf 96217938911371)) (node (lf 133602945163411) (lf 1153044109281198088) (lf 133602945163411) (lf 133602945163411)) (node (lf 119311307415701) (lf 6936723450620822208532) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507057856721) (lf 9002947960054632546364) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10671562903) (lf 8855355968876922372112) (lf 10671562903) (lf 10671562903)) (node (lf 94905178124558541550665770) (lf 74770012012552) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2056347) (lf 1098969576328527910) (lf 2056347) (lf 2056347)) (lf 17114816755)) (node (node (lf 15369314437) (lf 11275305000) (lf 15369314437) (lf 15369314437)) (node (lf 44535120437257) (lf 8707709954294892953608) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 9445588743135569625130) (lf 16040911047) (lf 16040911047)) (lf 3424537)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326257) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 819750800968704134) (lf 7527172396562072010796) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 119311039013001) (lf 9445804897225986129928) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789388489) (lf 855785088431358000) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 110511187435657) (lf 3195245) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941189316623) (lf 139651667968076) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523155985) (lf 1071961172301299724) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507192058031) (lf 9445795913116475555890) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 44531361898505) (lf 684626316519211024) (lf 44531361898505) (lf 44531361898505)) (node (lf 1499191) (lf 950360687853895722) (lf 1499191) (lf 1499191)) (node (lf 1777815) (lf 7674647256766074994708) (lf 1777815) (lf 1777815)) (node (lf 8389566579) (lf 9445795919713545322558) (lf 8389566579) (lf 8389566579))) (node (node (lf 119309428007061) (lf 10201022488) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015642808479) (lf 8707529810309797806088) (lf 105015642808479) (lf 105015642808479)) (node (lf 6510288977) (lf 8781496947082539794470) (lf 6510288977) (lf 6510288977)) (lf 141304358985919))) (node (node (node (lf 1409392645) (lf 3350935) (lf 1409392645) (lf 1409392645)) (node (lf 12416524455) (lf 918829989817319470) (lf 12416524455) (lf 12416524455)) (node (lf 15772246155) (lf 91262686642188) (lf 15772246155) (lf 15772246155)) (node (lf 16040960235) (lf 1044939574134423600) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476885643) (lf 3391869) (lf 11476885643) (lf 11476885643)) (node (lf 131404458746027) (lf 7600977402648716738632) (lf 131404458746027) (lf 131404458746027)) (node (lf 62128917192721) (lf 6936723447322287325198) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946281) (lf 9445615772429915291704) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13959831694) (lf 7600833256674315042832) (lf 13959831694) (lf 13959831694)) (node (lf 105015642841239) (lf 1153037515030003762) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288921) (lf 8781505944386189901844) (lf 6510288921) (lf 6510288921)) (node (lf 17114783975) (lf 9445795929609149972560) (lf 17114783975) (lf 17114783975))) (node (node (lf 12684845205) (lf 94568603549726) (lf 12684845205) (lf 12684845205)) (node (lf 97926681079912863791333380) (lf 7674611221371986198536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 9445831935316424818726) (lf 1990851) (lf 1990851)) (lf 17249059056))) (node (node (node (lf 13355786375) (lf 3457359) (lf 13355786375) (lf 13355786375)) (node (lf 90068884478223274941366282) (lf 12214599734) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510062301381) (lf 103358119936012) (lf 121510062301381) (lf 121510062301381)) (node (lf 68726792233005) (lf 1071984262045827120) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 81604190059559036492267526) (lf 13087637548) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 62125695639569) (lf 1080977167783559246) (lf 62125695639569) (lf 62125695639569)) (node (lf 696403) (lf 8560136005003482988558) (lf 696403) (lf 696403)) (node (lf 70926084153393) (lf 8560145037491505184828) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 14295408787) (lf 9664462864) (lf 14295408787) (lf 14295408787)) (node (lf 101717107875993) (lf 1153037517043269712) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810643) (lf 7010528451209908797478) (lf 1810643) (lf 1810643)) (lf 17248755897)) (node (node (lf 999903581552459918) (lf 7527046293573482151976) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 5302198343) (lf 7010591485112017682440) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 9445561721537805353002) (lf 16443547845) (lf 16443547845)) (lf 3293449))) (node (node (node (lf 79791760605869319544422404) (lf 3375457) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926403964941) (lf 113256140750906) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644899552838074382) (lf 936849882931986444) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1080994218401956012) (lf 7231979458684443410482) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 113810124955783) (lf 1597536) (lf 113810124955783) (lf 113810124955783)) (node (lf 16241811602) (lf 116010825220108) (lf 16241811602) (lf 16241811602)) (node (lf 8117540287063797563540) (lf 6567806583544469602324) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1153054011731837160) (lf 9445777904215524180028) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12282159251) (lf 927820696397660176) (lf 12282159251) (lf 12282159251)) (node (lf 4094124077) (lf 936823494652559368) (lf 4094124077) (lf 4094124077)) (node (lf 6510321741) (lf 7674647266661679644710) (lf 6510321741) (lf 6510321741)) (lf 70926889558077)) (node (node (lf 125355869667460) (lf 7822338313941447966760) (lf 125355869667460) (lf 125355869667460)) (node (lf 99135754527527676485877828) (lf 7674701293364533772296) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870068535266164902) (lf 9445777894319919530026) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408159)))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652230) (lf 819750793585803310) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8560226109437932765320) (lf 855761998686830604) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108474212521) (lf 1062950674377408560) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7379382255801213173892) (lf 3162479) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 61026184060943) (lf 13825441870) (lf 61026184060943) (lf 61026184060943)) (node (lf 62128917192783) (lf 1153029265336860684) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203773485263) (lf 7231970454783723536440) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 26939175837705) (lf 6420223621556246741008) (lf 26939175837705) (lf 26939175837705)) (node (lf 93694038668630720082395158) (lf 1098994318964588586) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827015) (lf 7231952420594004721684) (lf 1827015) (lf 1827015)) (node (lf 16443662549) (lf 8781587035567761784900) (lf 16443662549) (lf 16443662549))) (node (node (lf 972878684850667668) (lf 113259898847256) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105015575691422) (lf 747672308155727880) (lf 105015575691422) (lf 105015575691422)) (node (lf 876645) (lf 8560145025396877279270) (lf 876645) (lf 876645)) (lf 140204310388927))) (node (node (node (lf 1122437) (lf 3293509) (lf 1122437) (lf 1122437)) (node (lf 128105521160359) (lf 8855392014166615818286) (lf 128105521160359) (lf 128105521160359)) (node (lf 42336231399437) (lf 1044926379994693644) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846282987) (lf 1153025966801928240) (lf 16846282987) (lf 16846282987))) (node (node (lf 9887652990688889487364) (lf 3506557) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403384938639) (lf 8855365006862502707272) (lf 131403384938639) (lf 131403384938639)) (node (lf 132505178595529) (lf 7010528438015769264142) (lf 132505178595529) (lf 132505178595529)) (node (lf 70926084202601) (lf 9445669815625443835960) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 3422724115) (lf 783705508321542160) (lf 3422724115) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 1062972120223285308) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368537) (lf 9002947938064399990804) (lf 14564368537) (lf 14564368537)) (node (lf 16577896681) (lf 9445795942803289505896) (lf 16577896681) (lf 16577896681))) (node (node (lf 120958896783508) (lf 10603675678) (lf 120958896783508) (lf 120958896783508)) (node (lf 125907840344261) (lf 855758700152225800) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852597349) (lf 936842186350526506) (lf 7852597349) (lf 7852597349)) (lf 3219847))) (node (node (node (lf 11208417415) (lf 3424597) (lf 11208417415) (lf 11208417415)) (node (lf 129204227498123) (lf 900819989354315830) (lf 129204227498123) (lf 129204227498123)) (node (lf 990906280989769924) (lf 127550328537100) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 110016824868412175078228012) (lf 1153051255569743920) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 96216999387275) (lf 475171) (lf 96216999387275) (lf 96216999387275)) (node (lf 11216124826914795126800) (lf 1144027563506499662) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1990867) (lf 7231979438893234110478) (lf 1990867) (lf 1990867)) (node (lf 111225898279995991998988336) (lf 9445588753031174275132) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14295408773) (lf 7527172381168909221904) (lf 14295408773) (lf 14295408773)) (node (lf 101717040758936) (lf 1153051261139943532) (lf 101717040758936) (lf 101717040758936)) (node (lf 1827019) (lf 801731996492890150) (lf 1827019) (lf 1827019)) (lf 1153056760913395896)) (node (node (lf 6509813785) (lf 100066832859176) (lf 6509813785) (lf 6509813785)) (node (lf 13490512007) (lf 8707691939896383438856) (lf 13490512007) (lf 13490512007)) (node (lf 7449944167) (lf 8560136020396645777450) (lf 7449944167) (lf 7449944167)) (lf 3244301))) (node (node (node (lf 92918464454791) (lf 3490145) (lf 92918464454791) (lf 92918464454791)) (node (lf 59927477723149) (lf 112163608428616) (lf 59927477723149) (lf 59927477723149)) (node (lf 131405666967695) (lf 855787287454646284) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574799) (lf 9002866889763781591090) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7600770206283894702214) (lf 918844288233209928) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4094058517) (lf 140751649374220) (lf 4094058517) (lf 4094058517)) (node (lf 729159) (lf 9445498659048394145812) (lf 729159) (lf 729159)) (node (lf 1153054011597586640) (lf 9445804925813288452156) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 6715326495144419672198) (lf 1143993478646038544) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548460) (lf 639585917098639368) (lf 1548460) (lf 1548460)) (node (lf 8389369933) (lf 7010591501604692099110) (lf 8389369933) (lf 8389369933)) (lf 114852675792889672658419772)) (node (node (lf 30239724216359) (lf 95669054717996) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147973) (lf 8560172030501967134728) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282160193960349040680) (lf 9445804915917683802154) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3227943)))) (node (node (node (node (lf 1204363) (lf 3408183) (lf 1204363) (lf 1204363)) (node (lf 57727649128487) (lf 109962840309806) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663051) (lf 801722100888010764) (lf 1663051) (lf 1663051)) (node (lf 15638012073) (lf 882808885621522480) (lf 15638012073) (lf 15638012073))) (node (node (lf 7379454317793767399556) (lf 3482023) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 61027123585067) (lf 14228095060) (lf 61027123585067) (lf 61027123585067)) (node (lf 62127843418185) (lf 1062977062656868364) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773255855) (lf 9445579743632896262200) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 44533509398541) (lf 7527028265980833103888) (lf 44533509398541) (lf 44533509398541)) (node (lf 105015777091763) (lf 116012436029488) (lf 105015777091763) (lf 105015777091763)) (node (lf 1630359) (lf 9445561709443177447444) (lf 1630359) (lf 1630359)) (node (lf 8523800631) (lf 9445777908613570691140) (lf 8523800631) (lf 8523800631))) (node (node (lf 2080595987) (lf 10201563160) (lf 2080595987) (lf 2080595987)) (node (lf 1144019320927797406) (lf 7674593206973476683784) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1925349) (lf 9002893904764476096550) (lf 1925349) (lf 1925349)) (lf 9445881518900173848766))) (node (node (node (lf 1613957) (lf 3424585) (lf 1613957) (lf 1613957)) (node (lf 15637749897) (lf 1080959576402952238) (lf 15637749897) (lf 15637749897)) (node (lf 59928551661581) (lf 846770192460890124) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 1098986069003108400) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887797121270128132100) (lf 3408255) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1071952929991475342) (lf 927853679867445324) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912724066449) (lf 855761998687109134) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856716849) (lf 9445777902016500924472) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013723795) (lf 819734305340571664) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 1153044112770859068) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761931) (lf 9445777882225291624468) (lf 761931) (lf 761931)) (node (lf 16577798329) (lf 9445831973799331790956) (lf 16577798329) (lf 16577798329))) (node (node (lf 1302559) (lf 113260301500446) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 1062924286098276360) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 6789203553321033809962) (lf 7852564549) (lf 7852564549)) (lf 3318163))) (node (node (node (lf 40134925950983) (lf 3359063) (lf 40134925950983) (lf 40134925950983)) (node (lf 128654404575370) (lf 13422362682) (lf 128654404575370) (lf 128654404575370)) (node (lf 1062970472298815684) (lf 828760191729549324) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 130307900154029) (lf 7231952437086679138354) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 113809185431687) (lf 13690830883) (lf 113809185431687) (lf 113809185431687)) (node (lf 3959873587) (lf 1144046255204171888) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632900) (lf 9445669792535699652622) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363561) (lf 8781532987974186729532) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3691192343) (lf 900799098633388048) (lf 3691192343) (lf 3691192343)) (node (lf 34638576115755) (lf 1153055659186454644) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056403) (lf 936839987327270950) (lf 2056403) (lf 2056403)) (lf 2056315)) (node (node (lf 352291) (lf 112161460944936) (lf 352291) (lf 352291)) (node (lf 8486430125394151096454) (lf 7010609499510527197192) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577798375) (lf 7231979454286396899370) (lf 16577798375) (lf 16577798375)) (lf 3211535))) (node (node (node (lf 110512261111943) (lf 3309923) (lf 110512261111943) (lf 110512261111943)) (node (lf 15906349229) (lf 131954818023496) (lf 15906349229) (lf 15906349229)) (node (lf 8191291231262545068174) (lf 1062952873400696844) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438291535) (lf 8707800049377184710706) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7600842271574514024582) (lf 5829855753602429288464) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7852236857) (lf 950367283447365652) (lf 7852236857) (lf 7852236857)) (node (lf 974919) (lf 855765297221992468) (lf 974919) (lf 974919)) (node (lf 16577896691) (lf 9002893917958615629886) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759285257) (lf 7379454317788934766616) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823216705591) (lf 9445372551661757775880) (lf 69823216705591) (lf 69823216705591)) (node (lf 794719) (lf 8707691956389057855526) (lf 794719) (lf 794719)) (lf 114852675792886373586534460)) (node (node (lf 88859811084653856798556166) (lf 109962706092076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595147913) (lf 8707800026287440527368) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282160193960214593576) (lf 855781789896425520) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3195179))))) (node (node (node (node (node (lf 90117) (lf 3211569) (lf 90117) (lf 90117)) (node (lf 100616656707719) (lf 131952938975276) (lf 100616656707719) (lf 100616656707719)) (node (lf 119310502109321) (lf 8781695088973470040072) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257833) (lf 1098976173398310960) (lf 15638257833) (lf 15638257833))) (node (node (lf 110511187370117) (lf 3309929) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941189349391) (lf 13690994764) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523156041) (lf 936853181466918924) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192090799) (lf 9445777898717966041138) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 44531361898509) (lf 7526956208386795044880) (lf 44531361898509) (lf 44531361898509)) (node (lf 11363716799950966112276) (lf 1153044111294464038) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1827033) (lf 1071938082557001748) (lf 1827033) (lf 1827033)) (node (lf 9224480056519836713138) (lf 9445777905315035807806) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101715094462601) (lf 95667712540696) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823216672815) (lf 7010429355525432049672) (lf 69823216672815) (lf 69823216672815)) (node (lf 2089183) (lf 7674692302657953431590) (lf 2089183) (lf 2089183)) (lf 115457138711701987074490430))) (node (node (node (lf 872488965) (lf 3391803) (lf 872488965) (lf 872488965)) (node (lf 57728186064937) (lf 131953073193006) (lf 57728186064937) (lf 57728186064937)) (node (lf 13758980235) (lf 1062930883167813644) (lf 13758980235) (lf 13758980235)) (node (lf 7315742763) (lf 1098981670956531760) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403045515) (lf 3187075) (lf 10403045515) (lf 10403045515)) (node (lf 96218744414351) (lf 16107143280) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192777) (lf 1153052355081388044) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762097385646) (lf 9002866893062316474424) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 114908697059465) (lf 9371702673355143708688) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107859607) (lf 140752454680624) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385289) (lf 7231979442191768993812) (lf 5973385289) (lf 5973385289)) (node (lf 2023607) (lf 8781695128555888640080) (lf 2023607) (lf 2023607))) (node (node (lf 1269899) (lf 927825092565123096) (lf 1269899) (lf 1269899)) (node (lf 1613893) (lf 6789167505832317108232) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 9445795906519405789222) (lf 1892547) (lf 1892547)) (lf 70927023743073))) (node (node (node (lf 9597689991) (lf 3359055) (lf 9597689991) (lf 9597689991)) (node (lf 58827831894059) (lf 112162400469046) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724082885) (lf 1153014971685486604) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930605) (lf 1098992666072973360) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 43433863553039) (lf 13087408144) (lf 43433863553039) (lf 43433863553039)) (node (lf 62125695688745) (lf 954876377143345230) (lf 62125695688745) (lf 62125695688745)) (node (lf 1080978823360118928) (lf 9445561706144642564110) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 70926084186161) (lf 9445831945212029468728) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 5704458261) (lf 112159850332176) (lf 5704458261) (lf 5704458261)) (node (lf 31339772715033) (lf 1098994320709419076) (lf 31339772715033) (lf 31339772715033)) (node (lf 1007643) (lf 9445831925420820168724) (lf 1007643) (lf 1007643)) (lf 16443449529)) (node (node (lf 105014031999119) (lf 139648580960286) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412670170696942895236) (lf 9002812823478508863496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 7674674290458467172394) (lf 16443613413) (lf 16443613413)) (lf 3211529))) (node (node (node (lf 40134926082057) (lf 3473755) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926672416811) (lf 16107044922) (lf 59926672416811) (lf 59926672416811)) (node (lf 100948774286038799349235726) (lf 1153019369732063244) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080994218402152652) (lf 7674692309255023198258) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 113810124955787) (lf 14228676692) (lf 113810124955787) (lf 113810124955787)) (node (lf 12215279762) (lf 116008409006092) (lf 12215279762) (lf 12215279762)) (node (lf 134704738771093) (lf 7010510426915794632724) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419347153) (lf 9445669817824467091516) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10268893319) (lf 9371864802941729341456) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550665754) (lf 828737101985054728) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956932425629850) (lf 1153012772662280230) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17114816747)) (node (node (lf 15369347205) (lf 139649252048936) (lf 15369347205) (lf 15369347205)) (node (lf 48933166948361) (lf 8781496930589865377800) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911015) (lf 9445615764733333897258) (lf 16040911015) (lf 16040911015)) (lf 3490073)))) (node (node (node (node (lf 1106053) (lf 3227955) (lf 1106053) (lf 1106053)) (node (lf 1035927981531660455) (lf 918828888426643500) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 128107132035209) (lf 9445831918823750402056) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789388457) (lf 882806686598234160) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 110512261177481) (lf 3244397) (lf 110512261177481) (lf 110512261177481)) (node (lf 61026184060967) (lf 116562057658446) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750412361) (lf 1098982770468175884) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735759) (lf 9445804920315730313266) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3288473615) (lf 9371630615761105649680) (lf 3288473615) (lf 3288473615)) (node (lf 31339772796967) (lf 950367284923760682) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728711) (lf 8707664924895688933396) (lf 1728711) (lf 1728711)) (node (lf 68727329300565) (lf 9003083069142965534782) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 119309428007049) (lf 900803493190123544) (lf 119309428007049) (lf 119309428007049)) (node (lf 140200551833775) (lf 9002677715489687502856) (lf 140200551833775) (lf 140200551833775)) (node (lf 8657838161) (lf 9002857875967457067046) (lf 8657838161) (lf 8657838161)) (lf 141304358953199))) (node (node (node (lf 4630618117) (lf 3547567) (lf 4630618117) (lf 4630618117)) (node (lf 11342766217) (lf 7822347324439237607470) (lf 11342766217) (lf 11342766217)) (node (lf 8634004080183119200394) (lf 846767993437601804) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846266603) (lf 1062953972912341040) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624500363) (lf 3416479) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971407) (lf 918844281589432392) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912858317001) (lf 7010510423617259749390) (lf 114912858317001) (lf 114912858317001)) (node (lf 70926084202605) (lf 8560226100085774745656) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 114358941237384) (lf 95667175669776) (lf 114358941237384) (lf 114358941237384)) (node (lf 100617327796375) (lf 950363987328352312) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973286937) (lf 9445588731040941719572) (lf 5973286937) (lf 5973286937)) (node (lf 17114783927) (lf 9445804936808404729936) (lf 17114783927) (lf 17114783927))) (node (node (lf 14832607381) (lf 95668115193886) (lf 14832607381) (lf 14832607381)) (node (lf 97926681115941660810297348) (lf 9445498652451324379144) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1089999768121016514) (lf 828755793683021866) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3162371))) (node (node (node (lf 10134610055) (lf 3490127) (lf 10134610055) (lf 10134610055)) (node (lf 90068884532266470469812234) (lf 131953610063926) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130306155323589) (lf 104457765781516) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016824881924623630630956) (lf 1153049056546455600) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 81605370651179753903570950) (lf 918828887084204067) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11215841098488869093392) (lf 113258019946574) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 942163) (lf 8707709957593427836942) (lf 942163) (lf 942163)) (node (lf 62129454063665) (lf 8707718990081450033212) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268876933) (lf 131951059927056) (lf 10268876933) (lf 10268876933)) (node (lf 12416639145) (lf 1153044114113036368) (lf 12416639145) (lf 12416639145)) (node (lf 1810635) (lf 7231889380094826070054) (lf 1810635) (lf 1810635)) (lf 15638143161)) (node (node (lf 999903581552427150) (lf 95668786282536) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 5302181895) (lf 7231952413996934955016) (lf 5302181895) (lf 5302181895)) (node (lf 2007269) (lf 7010609518202224869418) (lf 2007269) (lf 2007269)) (lf 3326217))) (node (node (node (lf 79791760605869320014209030) (lf 3408225) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 33538393350157) (lf 8322285626) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912858300559) (lf 1062950674377408524) (lf 114912858300559) (lf 114912858300559)) (node (lf 1067481769849749676) (lf 7674701316454277955634) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 113811198697607) (lf 16107724912) (lf 113811198697607) (lf 113811198697607)) (node (lf 4094107699) (lf 116011227922444) (lf 4094107699) (lf 4094107699)) (node (lf 9003002018649834406036) (lf 6789167512429386874900) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085498367919587536) (lf 8781713131959281877052) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10671546503) (lf 1080943082923098128) (lf 10671546503) (lf 10671546503)) (node (lf 8389107771) (lf 1044909887320064008) (lf 8389107771) (lf 8389107771)) (node (lf 8389402717) (lf 9002812839971183280166) (lf 8389402717) (lf 8389402717)) (lf 70926889492541)) (node (node (lf 15302197380) (lf 9371864816135868874792) (lf 15302197380) (lf 15302197380)) (node (lf 99135164195684672269221896) (lf 9002866866674037407752) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 9003074050948594499626) (lf 1908841) (lf 1908841)) (lf 3473695)))) (node (node (node (node (lf 1138823) (lf 3506485) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 100067235512366) (lf 1384489) (lf 1384489)) (node (lf 8560262138234951729288) (lf 936826793187459084) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175145161) (lf 1071957873766367280) (lf 16175145161) (lf 16175145161))) (node (node (lf 7379454313395251101828) (lf 3285391) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 34637770743847) (lf 139651802185806) (lf 34637770743847) (lf 34637770743847)) (node (lf 53331750412305) (lf 1062963868517138444) (lf 53331750412305) (lf 53331750412305)) (node (lf 140203773485231) (lf 7674692312553558081592) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 44531361882121) (lf 756683906128085008) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407855654) (lf 116010825220144) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2023647) (lf 7674674278363839266836) (lf 2023647) (lf 2023647)) (node (lf 16443547861) (lf 9445669822222513602628) (lf 16443547861) (lf 16443547861))) (node (node (lf 7969822186296669536392) (lf 116558433779736) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 139650796011694) (lf 6789149491433807593480) (lf 139650796011694) (lf 139650796011694)) (node (lf 876647) (lf 8707718977986822127654) (lf 876647) (lf 876647)) (lf 9445881521099734106334))) (node (node (node (lf 13221568645) (lf 3342661) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402121) (lf 9371900848231422787630) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162629) (lf 1153012772662198284) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 936856480001851440) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887797105876965343236) (lf 3539325) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131404458745999) (lf 927851482723237960) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858284177) (lf 8560054940210190172174) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856913489) (lf 8707908139066776682552) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10134659219) (lf 9371729694952907980816) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 1153024867290472508) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777865) (lf 9445669795834234535956) (lf 1777865) (lf 1777865)) (node (lf 16577896633) (lf 9445804950002544263272) (lf 16577896633) (lf 16577896633))) (node (node (lf 14765490330) (lf 86867861520414) (lf 14765490330) (lf 14765490330)) (node (lf 112713432342661) (lf 882780298319101960) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 1062942977795948586) (lf 7047258181) (lf 7047258181)) (lf 3227907))) (node (node (node (lf 13356032135) (lf 3473749) (lf 13356032135) (lf 13356032135)) (node (lf 95669055742090) (lf 918834387863830582) (lf 95669055742090) (lf 95669055742090)) (node (lf 1062963875027697860) (lf 129749620228108) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 110016824881924623227781164) (lf 1099009158747635760) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 113809185431691) (lf 548922) (lf 113809185431691) (lf 113809185431691)) (node (lf 11216124826914795094032) (lf 9372026969911710318676) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1728659) (lf 8560145012202737745934) (lf 1728659) (lf 1728659)) (node (lf 111225898279994892218925104) (lf 7674728343549600366652) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 954846693886673028) (lf 7600959357463881646096) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638710399027) (lf 1153051261945249900) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056415) (lf 828753594659766310) (lf 2056415) (lf 2056415)) (lf 1108019664322756792)) (node (node (lf 6509813777) (lf 11274764328) (lf 6509813777) (lf 6509813777)) (node (lf 15503843527) (lf 8781478916191355863048) (lf 15503843527) (lf 15503843527)) (node (lf 7047274535) (lf 8707709972986590625834) (lf 7047274535) (lf 7047274535)) (lf 3293453))) (node (node (node (lf 110510650499207) (lf 3514795) (lf 110510650499207) (lf 110510650499207)) (node (lf 12684992683) (lf 113263120072776) (lf 12684992683) (lf 12684992683)) (node (lf 113813078204559) (lf 882808885621522444) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826572574767) (lf 9445588747533616136242) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7600842263877932630150) (lf 927851487487967304) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7852236851) (lf 140752454680588) (lf 7852236851) (lf 7852236851)) (node (lf 974937) (lf 801722100888240148) (lf 974937) (lf 974937)) (node (lf 1990771) (lf 9445831947411052724284) (lf 1990771) (lf 1990771))) (node (node (lf 1253401) (lf 86871619387416) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 6789041405042750504968) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 7231952430489609371686) (lf 14832804045) (lf 14832804045)) (lf 114852675792889672658288700)) (node (node (lf 56628540203047) (lf 7527055302971760164908) (lf 56628540203047) (lf 56628540203047)) (node (lf 110514274869385) (lf 9002893888271801679880) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807456308923179341512744) (lf 9445831937515448074282) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3309863)))) (node (node (node (node (lf 1597579) (lf 3424567) (lf 1597579) (lf 1597579)) (node (lf 31338833174537) (lf 112161863598126) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302231115) (lf 828743699054886924) (lf 5302231115) (lf 5302231115)) (node (lf 8855486620552901755048) (lf 936852081955274800) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1138699) (lf 3506545) (lf 1138699) (lf 1138699)) (node (lf 61026049810447) (lf 139652204838996) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535388905489) (lf 1099005860212703244) (lf 44535388905489) (lf 44535388905489)) (node (lf 9372026984762366017742) (lf 7231979461982978293816) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3288473609) (lf 7600815242275805528080) (lf 3288473609) (lf 3288473609)) (node (lf 101717107957927) (lf 122609505796144) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023575) (lf 7231970434992514236436) (lf 2023575) (lf 2023575)) (node (lf 7986798647) (lf 9445795923012080205892) (lf 7986798647) (lf 7986798647))) (node (node (lf 2080595979) (lf 139648178307096) (lf 2080595979) (lf 2080595979)) (node (lf 565315) (lf 8560036922513145774088) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 9445615762534310641702) (lf 1990885) (lf 1990885)) (lf 9408965512754617893054))) (node (node (node (lf 1105927) (lf 3375437) (lf 1105927) (lf 1105927)) (node (lf 1044936279962468488) (lf 1144009971320455214) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100344827939109294114947140) (lf 855777391849848844) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023324234301610) (lf 1153029265336860720) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887797121270329483268) (lf 3441023) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1071961176664260750) (lf 8855365009061525962828) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 132505178579089) (lf 936826793187737614) (lf 132505178579089) (lf 132505178579089)) (node (lf 70926084186217) (lf 8781713129760258621496) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12013756563) (lf 9664151568) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 950367286265937982) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007709) (lf 8781713109969049321492) (lf 1007709) (lf 1007709)) (node (lf 17248985321) (lf 9445831974898843418734) (lf 17248985321) (lf 17248985321))) (node (node (lf 4228112399) (lf 116558836432926) (lf 4228112399) (lf 4228112399)) (node (lf 117111747289221) (lf 1152996279987863560) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 9002812842170206535722) (lf 15906709733) (lf 15906709733)) (lf 3350935))) (node (node (node (lf 40134925950981) (lf 3424599) (lf 40134925950981) (lf 40134925950981)) (node (lf 128654538793098) (lf 13690830906) (lf 128654538793098) (lf 128654538793098)) (node (lf 1695823) (lf 855781789896425484) (lf 1695823) (lf 1695823)) (node (lf 132507057823949) (lf 7674674294856513683506) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 96217938927759) (lf 13691805772) (lf 96217938927759) (lf 96217938927759)) (node (lf 7717969971) (lf 950352988990685192) (lf 7717969971) (lf 7717969971)) (node (lf 102762089264516544363790356) (lf 9445795893325266255886) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192074449) (lf 9445615774628938547260) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3691241495) (lf 9371846788543219826704) (lf 3691241495) (lf 3691241495)) (node (lf 34638576050203) (lf 639585914816921608) (lf 34638576050203) (lf 34638576050203)) (node (lf 1728667) (lf 1044926379994775590) (lf 1728667) (lf 1728667)) (lf 8523849851)) (node (node (lf 417827) (lf 116559507521576) (lf 417827) (lf 417827)) (node (lf 1646665) (lf 7231970428395444469768) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 8560145027595900534826) (lf 15638257863) (lf 15638257863)) (lf 3293455))) (node (node (node (lf 84122371432581) (lf 3342691) (lf 84122371432581) (lf 84122371432581)) (node (lf 129754989961386) (lf 13422788680) (lf 129754989961386) (lf 129754989961386)) (node (lf 8781650092566125297806) (lf 1071960072789655564) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438094895) (lf 9002947954557074407474) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1187857) (lf 6715299469142098378768) (lf 1187857) (lf 1187857)) (node (lf 7852204053) (lf 1062965520469164052) (lf 7852204053) (lf 7852204053)) (node (lf 581655) (lf 882786895388868628) (lf 581655) (lf 581655)) (node (lf 16846332147) (lf 9445615775728450175038) (lf 16846332147) (lf 16846332147))) (node (node (lf 3825410057) (lf 7527028270378879615000) (lf 3825410057) (lf 3825410057)) (node (lf 34638576082975) (lf 6272559592575707807752) (lf 34638576082975) (lf 34638576082975)) (node (lf 778319) (lf 9002839861568947552294) (lf 778319) (lf 778319)) (lf 2089087)) (node (node (lf 88859811120682653817520134) (lf 112161729380396) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119311039013061) (lf 8781587002582412951560) (lf 119311039013061) (lf 119311039013061)) (node (lf 16175145191) (lf 936846584397054000) (lf 16175145191) (lf 16175145191)) (lf 3244331))))) (node (node (node (node (node (lf 90119) (lf 3244337) (lf 90119) (lf 90119)) (node (lf 127005875314855) (lf 11543740460) (lf 127005875314855) (lf 127005875314855)) (node (lf 128106595131529) (lf 9445777875628221857800) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608430249) (lf 1153019369732063280) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 110512261111941) (lf 3342697) (lf 110512261111941) (lf 110512261111941)) (node (lf 61026184060971) (lf 131955086458956) (lf 61026184060971) (lf 61026184060971)) (node (lf 53331750412365) (lf 1044939574134423564) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735783) (lf 8781713126461723738162) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1140973577) (lf 684626314640162832) (lf 1140973577) (lf 1140973577)) (node (lf 1387172460931465236) (lf 116009885630506) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 1777863) (lf 1098959680723877908) (lf 1777863) (lf 1777863)) (node (lf 2007157) (lf 8781713133058793504830) (lf 2007157) (lf 2007157))) (node (node (lf 101715094446217) (lf 783709904489005080) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823216672799) (lf 7231790284410349322248) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826975) (lf 8560136018197622521894) (lf 1826975) (lf 1826975)) (lf 141304358985975))) (node (node (node (lf 1409359877) (lf 3440955) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128457) (lf 11677958190) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772278987) (lf 1098959680723648524) (lf 15772278987) (lf 15772278987)) (node (lf 7449960491) (lf 1153024867290284080) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476787339) (lf 3219847) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971431) (lf 139654083887216) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750363153) (lf 1153055653616320524) (lf 53331750363153) (lf 53331750363153)) (node (lf 9372022478413690945710) (lf 9445588750832151019576) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 9731948680) (lf 94567664025616) (lf 9731948680) (lf 9731948680)) (node (lf 135802102669479) (lf 950367285460631602) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385241) (lf 8560145015501272629268) (lf 5973385241) (lf 5973385241)) (node (lf 17114783987) (lf 9445777915210640457808) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671579283) (lf 8855364980474223640600) (lf 10671579283) (lf 10671579283)) (node (lf 46734412161093) (lf 6936741458422261956616) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 9003083055948826001446) (lf 1990891) (lf 1990891)) (lf 70926889525345))) (node (node (node (lf 10134560903) (lf 3408207) (lf 10134560903) (lf 10134560903)) (node (lf 90067113590792198824411146) (lf 113261912113206) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323595) (lf 97859890708492) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129722466349) (lf 1153035862406725680) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 43432789794827) (lf 13087473688) (lf 43432789794827) (lf 43432789794827)) (node (lf 62125695688721) (lf 8855392031758801862734) (lf 62125695688721) (lf 62125695688721)) (node (lf 1080978823360086160) (lf 7231970431693979353102) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 62129722499121) (lf 7231979464182001549372) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10268876947) (lf 113259361976336) (lf 10268876947) (lf 10268876947)) (node (lf 3825541145) (lf 1153037516237963332) (lf 3825541145) (lf 3825541145)) (node (lf 104576584825608356753915930) (lf 6567806593440074252326) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17248887001)) (node (node (lf 999886538786652302) (lf 1144001175227203614) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8412670172895966150788) (lf 9445534681248343408648) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 8707691958588081111082) (lf 15906676933) (lf 15906676933)) (lf 3227913))) (node (node (node (lf 79790579942186610048679940) (lf 3490139) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 33538124898317) (lf 1015866) (lf 33538124898317) (lf 33538124898317)) (node (lf 100949364644900102929465358) (lf 846777889042399244) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080994218402152620) (lf 8707709977384637136946) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 113811198697611) (lf 786467) (lf 113811198697611) (lf 113811198697611)) (node (lf 16241836211) (lf 116009885581324) (lf 16241836211) (lf 16241836211)) (node (lf 134704470204565) (lf 9445480644649884631060) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419314385) (lf 8707908141265799938108) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12282175639) (lf 927820694518611984) (lf 12282175639) (lf 12282175639)) (node (lf 94905178124558541550600218) (lf 846751500762972168) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810525) (lf 6789203551122010554406) (lf 1810525) (lf 1810525)) (lf 139654823035114)) (node (node (lf 11544100996) (lf 7527172394363048755240) (lf 11544100996) (lf 11544100996)) (node (lf 57729259970569) (lf 9002857859474782650376) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 9445669807928862441514) (lf 16577781927) (lf 16577781927)) (lf 3522841)))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 1138821) (lf 1138821)) (node (lf 1035923583082487942) (lf 8855355984270085161004) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8560262142083443769540) (lf 78068546912268) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241481) (lf 936849882931986480) (lf 15638241481) (lf 15638241481))) (node (node (lf 110512261243017) (lf 3309933) (lf 110512261243017) (lf 110512261243017)) (node (lf 34637904994319) (lf 13825212494) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843434569) (lf 1153025966801928204) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735727) (lf 9445831941913494585394) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 44533509398543) (lf 86871082516496) (lf 44533509398543) (lf 44533509398543)) (node (lf 34638441930791) (lf 1044951123436044330) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023635) (lf 9445534687845413175316) (lf 2023635) (lf 2023635)) (node (lf 8389566565) (lf 9445804926912800079934) (lf 8389566565) (lf 8389566565))) (node (node (lf 828746454143238280) (lf 109961363914776) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140200551833759) (lf 9445399573259522048008) (lf 140200551833759) (lf 140200551833759)) (node (lf 106390194929471084095537232) (lf 9445579733737291612198) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 141304358887615))) (node (node (node (lf 4630683653) (lf 3195205) (lf 4630683653) (lf 4630683653)) (node (lf 15637749927) (lf 927837187193028654) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 855775192826560524) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 1071961172301299760) (lf 15906726091) (lf 15906726091))) (node (node (lf 909820593553129611) (lf 3441021) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 105015105872015) (lf 8855355999663247949896) (lf 105015105872015) (lf 105015105872015)) (node (lf 132505178595533) (lf 9445480641351349747726) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856946257) (lf 8707800052675719594040) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13959831688) (lf 783705506442493968) (lf 13959831688) (lf 13959831688)) (node (lf 105015642742935) (lf 1062965522885083192) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368585) (lf 9002893894868871446548) (lf 14564368585) (lf 14564368585)) (node (lf 16577781943) (lf 9445831958406169002064) (lf 16577781943) (lf 16577781943))) (node (node (lf 12617728148) (lf 783713203023888414) (lf 12617728148) (lf 12617728148)) (node (lf 97926681115943859833552900) (lf 828737101985349640) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 846770192460939306) (lf 1876069) (lf 1876069)) (lf 3187075))) (node (node (node (lf 11208351879) (lf 3375445) (lf 11208351879) (lf 11208351879)) (node (lf 96218878664843) (lf 12214829110) (lf 96218878664843) (lf 96218878664843)) (node (lf 130306960662733) (lf 107756703318028) (lf 130306960662733) (lf 130306960662733)) (node (lf 110016382146554406048989228) (lf 1071986461069115440) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 81605370723237347941498886) (lf 13087653934) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11216124826914795126824) (lf 1144027563506270286) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1745107) (lf 8781496933888400261134) (lf 1745107) (lf 1745107)) (node (lf 70926083956785) (lf 8781505966376422457404) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 14295441557) (lf 9664692240) (lf 14295441557) (lf 14295441557)) (node (lf 12416639129) (lf 1153049062921994344) (lf 12416639129) (lf 12416639129)) (node (lf 2056413) (lf 9002776811174164250662) (lf 2056413) (lf 2056413)) (lf 1153056760913527000)) (node (node (lf 8191210140077751713934) (lf 7600842277067709333544) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893181639) (lf 7674674271766769500168) (lf 13893181639) (lf 13893181639)) (node (lf 1876165) (lf 7231970447087142141994) (lf 1876165) (lf 1876165)) (lf 3178765))) (node (node (node (lf 79791760605869320014209028) (lf 3440993) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 59927477755949) (lf 139646433230906) (lf 59927477755949) (lf 59927477755949)) (node (lf 131405666967751) (lf 1098979471933243404) (lf 131405666967751) (lf 131405666967751)) (node (lf 1080994217999302828) (lf 8560145031993947045938) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 113811198828687) (lf 1597564) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825623061) (lf 122608297689100) (lf 3825623061) (lf 3825623061)) (node (lf 9002984002601856041108) (lf 7010528441314304147476) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153054011731837136) (lf 9003074060844199149628) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12282224791) (lf 1143993478645809168) (lf 12282224791) (lf 12282224791)) (node (lf 68723570860077) (lf 1062924286097981448) (lf 68723570860077) (lf 68723570860077)) (node (lf 6241820749) (lf 9445534697741017825318) (lf 6241820749) (lf 6241820749)) (lf 68727329366077)) (node (node (lf 15302230148) (lf 9372026945722454507560) (lf 15302230148) (lf 15302230148)) (node (lf 99135754527527676485877768) (lf 9445588724443871952904) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129453998121) (lf 9445795908718429044778) (lf 62129453998121) (lf 62129453998121)) (lf 3162407)))) (node (node (node (node (lf 1204359) (lf 3522869) (lf 1204359) (lf 1204359)) (node (lf 31339370061863) (lf 11677417518) (lf 31339370061863) (lf 31339370061863)) (node (lf 8560262142083443769480) (lf 1152999578522468364) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175145129) (lf 1098979471933243440) (lf 16175145129) (lf 16175145129))) (node (node (lf 7379454317793297612932) (lf 3375473) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 25841409253391) (lf 14227865684) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434513) (lf 1098992666072973324) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203773452495) (lf 8560136028093227171896) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3288473613) (lf 92368640737296) (lf 3288473613) (lf 3288473613)) (node (lf 93696104730989123407855638) (lf 116011093688368) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826967) (lf 8707691946493453205524) (lf 1826967) (lf 1826967)) (node (lf 134706416615636) (lf 8707908145663846449220) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 972878684850667656) (lf 10201333784) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 139650796011678) (lf 6936723444023752441864) (lf 139650796011678) (lf 139650796011678)) (node (lf 106994141370981130044981282) (lf 9002866883166711824422) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9445881521099733975230))) (node (node (node (lf 1220741) (lf 3375433) (lf 1220741) (lf 1220741)) (node (lf 12416524425) (lf 1080959575597514798) (lf 12416524425) (lf 12416524425)) (node (lf 44535388872717) (lf 93461709930508) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 1044942872669356080) (lf 16040943787) (lf 16040943787))) (node (node (lf 81000834017446539126980612) (lf 3359103) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 855780147877691534) (lf 8855392028460266979400) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 132505178595473) (lf 828740400520232974) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856913457) (lf 8781695115361749106744) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10403094675) (lf 100065222246416) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 1153037515701092412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564270233) (lf 8707908119275567382548) (lf 14564270233) (lf 14564270233)) (node (lf 17249001705) (lf 9445831971600308535400) (lf 17249001705) (lf 17249001705))) (node (node (lf 120958896783508) (lf 109961766567966) (lf 120958896783508) (lf 120958896783508)) (node (lf 125908377215173) (lf 936823494652854280) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852630117) (lf 1098971775351783466) (lf 7852630117) (lf 7852630117)) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 3490133) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128654538801323) (lf 927841587118587958) (lf 128654538801323) (lf 128654538801323)) (node (lf 1062970472298815690) (lf 134148203610124) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 132507057873101) (lf 1153052355081388080) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 87420906365063) (lf 1597498) (lf 87420906365063) (lf 87420906365063)) (node (lf 11216124826914660876304) (lf 131949717749856) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1744981) (lf 9002893891570336563214) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 8560172059089269456956) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237015) (lf 900799096754339856) (lf 1237015) (lf 1237015)) (node (lf 34638710399019) (lf 1153052360651571310) (lf 34638710399019) (lf 34638710399019)) (node (lf 1826971) (lf 846767993437683750) (lf 1826971) (lf 1826971)) (lf 1153056760108089528)) (node (node (lf 6509764625) (lf 900812289283145768) (lf 6509764625) (lf 6509764625)) (node (lf 13893165191) (lf 9002839845076273135624) (lf 13893165191) (lf 13893165191)) (node (lf 7449927719) (lf 8781496949281563050026) (lf 7449927719) (lf 7449927719)) (lf 3326221))) (node (node (node (lf 92919001325703) (lf 3195235) (lf 92919001325703) (lf 92919001325703)) (node (lf 15906218155) (lf 116561655005256) (lf 15906218155) (lf 15906218155)) (node (lf 131405532684431) (lf 936852081955274764) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856700463) (lf 9002893911361545863218) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7600842271574581174410) (lf 927853686511222860) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 7852154901) (lf 950352989795991572) (lf 7852154901) (lf 7852154901)) (node (lf 729111) (lf 828743699055116308) (lf 729111) (lf 729111)) (node (lf 7852679219) (lf 7674728344649111994430) (lf 7852679219) (lf 7852679219))) (node (node (lf 1677893641) (lf 756688304174596120) (lf 1677893641) (lf 1677893641)) (node (lf 34638576148527) (lf 6936615357632695353352) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810645) (lf 7674674288259443916838) (lf 1810645) (lf 1810645)) (lf 114852675792889672121417788)) (node (node (lf 88858040197222780681601030) (lf 100067101294636) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107132035271) (lf 9445615746041636225032) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282128667113555558440) (lf 828760191729549360) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3326247)))) (node (node (node (node (lf 1597587) (lf 3227961) (lf 1597587) (lf 1597587)) (node (lf 57728185999399) (lf 113261375242286) (lf 57728185999399) (lf 57728185999399)) (node (lf 7181279307) (lf 846758097832804364) (lf 7181279307) (lf 7181279307)) (node (lf 1925227) (lf 1044938474622779440) (lf 1925227) (lf 1925227))) (node (node (lf 1006739467) (lf 3424627) (lf 1006739467) (lf 1006739467)) (node (lf 61027123585063) (lf 16107044960) (lf 61027123585063) (lf 61027123585063)) (node (lf 62128917192781) (lf 1153049056546455564) (lf 62128917192781) (lf 62128917192781)) (node (lf 9372026984762366017710) (lf 7674701319752812838968) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5435957257) (lf 756683908678221840) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091751) (lf 129756532932656) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002143725928598) (lf 8560136008302017871892) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2023667) (lf 9445804930211334963268) (lf 2023667) (lf 2023667))) (node (node (lf 3959676955) (lf 900803494800850968) (lf 3959676955) (lf 3959676955)) (node (lf 1614019) (lf 8707610875103090622472) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 9445669805729839185958) (lf 1876163) (lf 1876163)) (lf 2105473))) (node (node (node (lf 1006706695) (lf 3391821) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 12214288438) (lf 1400875) (lf 1400875)) (node (lf 100344237589254090412032012) (lf 936842186350477324) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 1044949469739221040) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 3473791) (lf 1171471) (lf 1171471)) (node (lf 26941189365777) (lf 927853681746493516) (lf 26941189365777) (lf 26941189365777)) (node (lf 132505178546321) (lf 1152999578522746894) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129722695761) (lf 9003074058645175894072) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7748434236364146507923) (lf 900799095143612432) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 1004410481794383934) (lf 1515577) (lf 1515577)) (node (lf 761883) (lf 9003074038853966594068) (lf 761883) (lf 761883)) (lf 17248985305)) (node (node (lf 86441664369572064459407374) (lf 10603986974) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412670172896167502018) (lf 6789203534629336137736) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 9445534699940041080874) (lf 16443580645) (lf 16443580645)) (lf 3514795))) (node (node (node (lf 22541666230281) (lf 3473751) (lf 22541666230281) (lf 22541666230281)) (node (lf 1417261) (lf 13825065018) (lf 1417261) (lf 1417261)) (node (lf 61028331806791) (lf 936846584397053964) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507057823917) (lf 8560118010396182773810) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 113810124972175) (lf 13826023502) (lf 113810124972175) (lf 113810124972175)) (node (lf 7718002739) (lf 950373879711924232) (lf 7718002739) (lf 7718002739)) (node (lf 102762974726248130400632852) (lf 9445831922122285285390) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363537) (lf 8560226102284798001212) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3691175943) (lf 7600977371862391160848) (lf 3691175943) (lf 3691175943)) (node (lf 67623924949035) (lf 666607512983797768) (lf 67623924949035) (lf 67623924949035)) (node (lf 2056395) (lf 1062940778772693030) (lf 2056395) (lf 2056395)) (lf 8389615675)) (node (node (lf 11611218053) (lf 11275075624) (lf 11611218053) (lf 11611218053)) (node (lf 44535120453701) (lf 7674692286165279014920) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 8707718980185845383210) (lf 15638257831) (lf 15638257831)) (lf 3375385))) (node (node (node (lf 92918464454789) (lf 3178857) (lf 92918464454789) (lf 92918464454789)) (node (lf 1433647) (lf 139651399532616) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125265038) (lf 1098981670956531724) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110621361578709332567834670) (lf 9445669812326908952626) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 9346855575561) (lf 684626312090026000) (lf 9346855575561) (lf 9346855575561)) (node (lf 7852236821) (lf 1153037513016737812) (lf 7852236821) (lf 7852236821)) (node (lf 974871) (lf 936830091722620948) (lf 974871) (lf 974871)) (node (lf 16443662515) (lf 8707908142365311565886) (lf 16443662515) (lf 16443662515))) (node (node (lf 84628054252196339615170568) (lf 7822176175558769311768) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 69823216705583) (lf 6567707497755597504520) (lf 69823216705583) (lf 69823216705583)) (node (lf 1040479) (lf 9445561719338782097446) (lf 1040479) (lf 1040479)) (lf 115457138711704186634747998)) (node (node (lf 100617059377319) (lf 113261241024556) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107132035269) (lf 9002947931467330224136) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404873) (lf 1044932977064558640) (lf 132506789404873) (lf 132506789404873)) (lf 3309867))))) (node (node (node (node (node (lf 548871) (lf 3309873) (lf 548871) (lf 548871)) (node (lf 127005338427527) (lf 139649520484396) (lf 127005338427527) (lf 127005338427527)) (node (lf 128107668971721) (lf 9445795890026731372552) (lf 128107668971721) (lf 128107668971721)) (node (lf 16175145189) (lf 846777889042399280) (lf 16175145189) (lf 16175145189))) (node (node (lf 92919001391241) (lf 3178861) (lf 92919001391241) (lf 92919001391241)) (node (lf 34637904994343) (lf 13691224140) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843434573) (lf 1062953972912341004) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192058063) (lf 9003074055346641010738) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 26939175854089) (lf 8855121781696298680336) (lf 26939175854089) (lf 26939175854089)) (node (lf 1387172460931514388) (lf 950357389318963242) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 2023641) (lf 1153002877057630228) (lf 2023641) (lf 2023641)) (node (lf 68727329415253) (lf 9003074061943710777406) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 119307280490633) (lf 100065759117336) (lf 119307280490633) (lf 119307280490633)) (node (lf 69823216607263) (lf 7674512142180183867400) (lf 69823216607263) (lf 69823216607263)) (node (lf 8657838173) (lf 8707709970787567370278) (lf 8657838173) (lf 8657838173)) (lf 141304358985967))) (node (node (node (lf 4630585349) (lf 3522875) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999369) (lf 139649654702126) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893197963) (lf 1153002877057400844) (lf 13893197963) (lf 13893197963)) (node (lf 8255266859) (lf 882809985133166640) (lf 8255266859) (lf 8255266859))) (node (node (lf 13624270987) (lf 3375485) (lf 13624270987) (lf 13624270987)) (node (lf 105015105904783) (lf 17046683772) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843385361) (lf 9445399576558056931342) (lf 62127843385361) (lf 62127843385361)) (node (lf 1974385) (lf 9002893914660080746552) (lf 1974385) (lf 1974385))) (node (node (lf 114358941237384) (lf 7527046280379342618640) (lf 114358941237384) (lf 114358941237384)) (node (lf 105015642841255) (lf 1062965522482430002) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288969) (lf 8707718968091217477652) (lf 6510288969) (lf 6510288969)) (node (lf 16577880247) (lf 8781713142954398154832) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671579275) (lf 92369580261406) (lf 10671579275) (lf 10671579275)) (node (lf 46734412128261) (lf 7010528434717234380808) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925315) (lf 9445804913718660546598) (lf 1925315) (lf 1925315)) (lf 17249067249))) (node (node (node (lf 11208302727) (lf 3440975) (lf 11208302727) (lf 11208302727)) (node (lf 90068884532267570048622626) (lf 116560447045686) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 130305886871749) (lf 101158828245004) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792429645) (lf 1062977062656868400) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 43433863667727) (lf 13087522846) (lf 43433863667727) (lf 43433863667727)) (node (lf 62125695672337) (lf 9371900865823608832078) (lf 62125695672337) (lf 62125695672337)) (node (lf 1080978823225868432) (lf 7674692289463813898254) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 70926084153425) (lf 7674701321951836094524) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 117108257235091) (lf 116557896908816) (lf 117108257235091) (lf 117108257235091)) (node (lf 1405154423445192728) (lf 1153044113307729988) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1827037) (lf 6936741474914936373286) (lf 1827037) (lf 1827037)) (lf 17248886969)) (node (node (lf 999903581552459926) (lf 94569274638376) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630279) (lf 6936804508817045258248) (lf 1630279) (lf 1630279)) (node (lf 1941733) (lf 9002839863767970807850) (lf 1941733) (lf 1941733)) (lf 3260681))) (node (node (node (lf 79791760605864921497911300) (lf 3318163) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59927477723179) (lf 17046683706) (lf 59927477723179) (lf 59927477723179)) (node (lf 100949364644900102929432590) (lf 855785088431357964) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8855504637150434525356) (lf 9445579740334361378866) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 96217938911367) (lf 786499) (lf 96217938911367) (lf 96217938911367)) (node (lf 133053122240658) (lf 116010422517772) (lf 133053122240658) (lf 133053122240658)) (node (lf 9003002018649834406084) (lf 765693303735009300) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445818464107210014928) (lf 8781695117560772362300) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10671546515) (lf 8855364976076177129488) (lf 10671546515) (lf 10671546515)) (node (lf 1548349) (lf 855758700151930888) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 7010564480006927826982) (lf 6510321749) (lf 6510321749)) (lf 70926889558125)) (node (node (lf 15302230184) (lf 900812290893873192) (lf 15302230184) (lf 15302230184)) (node (lf 57729796874249) (lf 9445579717244617195528) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 8781695107665167712298) (lf 15503777959) (lf 15503777959)) (lf 3359007)))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 1035927981128999046) (lf 1080958476085887020) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7969930299079227113608) (lf 846754799297871884) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241449) (lf 1044936275599491120) (lf 15638241449) (lf 15638241449))) (node (node (lf 6198790635083801870468) (lf 3342701) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 61027123601455) (lf 131955220676686) (lf 61027123601455) (lf 61027123601455)) (node (lf 44535523123217) (lf 1062957271447273484) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507191861423) (lf 7010609525898806263864) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1140957193) (lf 711647914283483152) (lf 1140957193) (lf 1140957193)) (node (lf 34638307680295) (lf 1062965521945559082) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728663) (lf 7010591491709087449108) (lf 1728663) (lf 1728663)) (node (lf 8389566549) (lf 9445831948510564352062) (lf 8389566549) (lf 8389566549))) (node (node (lf 972861642219094152) (lf 112160387203096) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 140200551768223) (lf 6272640657369000624136) (lf 140200551768223) (lf 140200551768223)) (node (lf 843877) (lf 7231979452087373643814) (lf 843877) (lf 843877)) (lf 140204578824383))) (node (node (node (lf 10000343173) (lf 3227973) (lf 10000343173) (lf 10000343173)) (node (lf 101716168335497) (lf 927837189072076846) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551710789) (lf 936839987327189004) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 1098982770468175920) (lf 15906726059) (lf 15906726059))) (node (node (lf 42334217707533) (lf 3473789) (lf 42334217707533) (lf 42334217707533)) (node (lf 131404458746023) (lf 927851480844189768) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912858316945) (lf 6936741461720796839950) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856946225) (lf 9002947957855609290808) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1204243) (lf 8855220860888101011472) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 1062965523153518652) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777877) (lf 9445615752638705991700) (lf 1777877) (lf 1777877)) (node (lf 17249001717) (lf 8781713156148537688168) (lf 17249001717) (lf 17249001717))) (node (node (lf 14765211796) (lf 100066161770526) (lf 14765211796) (lf 14765211796)) (node (lf 117111747322053) (lf 846751500763267080) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315726437) (lf 855777391849898026) (lf 7315726437) (lf 7315726437)) (lf 3195139))) (node (node (node (lf 13355835527) (lf 3391829) (lf 13355835527) (lf 13355835527)) (node (lf 129204361732267) (lf 139650191573046) (lf 129204361732267) (lf 129204361732267)) (node (lf 8707854109071898132676) (lf 114354578391052) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016824881924623630434348) (lf 1099008059235991600) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 87420906365067) (lf 13087719478) (lf 87420906365067) (lf 87420906365067)) (node (lf 91882494582086001678942224) (lf 1080977168588996686) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728707) (lf 9445579720543152078862) (lf 1728707) (lf 1728707)) (node (lf 111225898279995991999184976) (lf 9002866895261339729980) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 117108257235077) (lf 139647641436176) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416524441) (lf 1099008065611399276) (lf 12416524441) (lf 12416524441)) (node (lf 1810587) (lf 9445498668943998795814) (lf 1810587) (lf 1810587)) (lf 1153056760913526968)) (node (node (lf 2080579601) (lf 8855220874082240544808) (lf 2080579601) (lf 2080579601)) (node (lf 15503794375) (lf 8560117987306438590472) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 7674692304856976687146) (lf 1892455) (lf 1892455)) (lf 3195149))) (node (node (node (lf 84122371432583) (lf 3473761) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926672416781) (lf 1144046255204073530) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912858267791) (lf 1153022668266995724) (lf 114912858267791) (lf 114912858267791)) (node (lf 1957999) (lf 8707718984583891894322) (lf 1957999) (lf 1957999))) (node (node (lf 6420178585566483398790) (lf 17047249022) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7852204083) (lf 134154579509260) (lf 7852204083) (lf 7852204083)) (node (lf 9003002017000365523092) (lf 9002776801278559600660) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153054011731804368) (lf 9445795918614033694780) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12282159239) (lf 1080943083728535568) (lf 12282159239) (lf 12282159239)) (node (lf 8389107757) (lf 1152996279987568648) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 6936804525309719674918) (lf 8389369941) (lf 8389369941)) (lf 114852675792889672658419804)) (node (node (lf 1368103) (lf 1144006672785571880) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485861384) (lf 7674728314962298044424) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282160193960349040712) (lf 9003083058147849257002) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3211559)))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 95663954542638) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262142083443753096) (lf 81367081844748) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789159081) (lf 1153022668266995760) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7379454317793767399558) (lf 3457393) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 61026049810471) (lf 131955623329876) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750395977) (lf 1153035862406725644) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773452463) (lf 8707709980683172020280) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5435957261) (lf 7379454313390888255504) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407757334) (lf 122608163455024) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023623) (lf 9002839851673342902292) (lf 2023623) (lf 2023623)) (node (lf 2023543) (lf 9003056050843736145988) (lf 2023543) (lf 2023543))) (node (node (lf 972878684850651272) (lf 131951596797976) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 139650795946142) (lf 7010510420318724866056) (lf 139650795946142) (lf 139650795946142)) (node (lf 1892581) (lf 9445588740936546369574) (lf 1892581) (lf 1892581)) (lf 9445881521099197104318))) (node (node (node (lf 13221666949) (lf 3408201) (lf 13221666949) (lf 13221666949)) (node (lf 15637881001) (lf 1144009971320225838) (lf 15637881001) (lf 15637881001)) (node (lf 59928820162573) (lf 828755793682972684) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846250155) (lf 1062957271447273520) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887797121270329483274) (lf 3383707) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1071961176664260774) (lf 1080973869248675912) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 132505178579145) (lf 846754799298150414) (lf 132505178579145) (lf 132505178579145)) (node (lf 70926084202545) (lf 9003056044246666379320) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 12013707411) (lf 7600878292670588829712) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 1153024867290570812) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777817) (lf 8781695095570539806740) (lf 1777817) (lf 1777817)) (node (lf 17249001657) (lf 9445804952201567518828) (lf 17249001657) (lf 17249001657))) (node (node (lf 14765490324) (lf 112160789856286) (lf 14765490324) (lf 14765490324)) (node (lf 117111478853765) (lf 1044909887320358920) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 1153014971685535786) (lf 7315693637) (lf 7315693637)) (lf 3293443))) (node (node (node (lf 1122313) (lf 3539285) (lf 1122313) (lf 1122313)) (node (lf 1053937981860438154) (lf 1144014369366736950) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1062970472097464516) (lf 140746078683148) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057873069) (lf 1153055653616320560) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 96216999387271) (lf 13423370312) (lf 96216999387271) (lf 96216999387271)) (node (lf 1466419) (lf 1144046255204073568) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 9445615749340171108366) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107217) (lf 8707746011679214305340) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2080579607) (lf 8855337954478412857360) (lf 2080579607) (lf 2080579607)) (node (lf 33539064487979) (lf 1153052361456877678) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728715) (lf 855775192826642470) (lf 1728715) (lf 1728715)) (lf 1153055660596461752)) (node (node (lf 319523) (lf 109962437656616) (lf 319523) (lf 319523)) (node (lf 15503777927) (lf 9445561702846107680776) (lf 15503777927) (lf 15503777927)) (node (lf 16040927463) (lf 9445579735936314867754) (lf 16040927463) (lf 16040927463)) (lf 3162383))) (node (node (node (lf 110511187370119) (lf 3228003) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304812884139) (lf 13422559304) (lf 130304812884139) (lf 130304812884139)) (node (lf 8781650092566125297862) (lf 1044938474622779404) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438324303) (lf 9445615769131380408370) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7600842271574581174406) (lf 13087244384) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 4094107669) (lf 116008409235476) (lf 4094107669) (lf 4094107669)) (node (lf 974931) (lf 846758097833033748) (lf 974931) (lf 974931)) (node (lf 111830139851395719213236274) (lf 8560172060188781084734) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3825410069) (lf 92369177608216) (lf 3825410069) (lf 3825410069)) (node (lf 34638576148511) (lf 7674485120582419595272) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810637) (lf 8560118003799113007142) (lf 1810637) (lf 1810637)) (lf 114852565098911132447113276)) (node (node (lf 88859811120685952419553314) (lf 11543199788) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 114912455614601) (lf 8560226073697495678984) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282160193960348811304) (lf 846774590507466800) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3162411)))) (node (node (node (node (lf 873778601320824964) (lf 3277113) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 57727112241161) (lf 116559910174766) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893214411) (lf 855765297221763084) (lf 13893214411) (lf 13893214411)) (node (lf 7449976939) (lf 1062952873400696880) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885787659) (lf 3252619) (lf 2885787659) (lf 2885787659)) (node (lf 61026049777679) (lf 1015904) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750395921) (lf 1099008059235991564) (lf 53331750395921) (lf 53331750395921)) (node (lf 8855513644349823500462) (lf 8560145035292481929272) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 44533509398537) (lf 8855193839290336739344) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015777091735) (lf 134154579509296) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 8707709960891962720276) (lf 1777753) (lf 1777753)) (node (lf 2089207) (lf 9445831951809099235396) (lf 2089207) (lf 2089207))) (node (node (lf 1302683) (lf 7600977376260437671960) (lf 1302683) (lf 1302683)) (node (lf 1630403) (lf 9445480638052814864392) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 8707908129171172032550) (lf 1925351) (lf 1925351)) (lf 70927023841393))) (node (node (node (lf 2617319431) (lf 3457357) (lf 2617319431) (lf 2617319431)) (node (lf 32438747504683) (lf 100062001053750) (lf 32438747504683) (lf 32438747504683)) (node (lf 100344827885064449117683724) (lf 1062942977795899404) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727060930667) (lf 1062963868517138480) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 25840603766799) (lf 3506559) (lf 25840603766799) (lf 25840603766799)) (node (lf 62125695688749) (lf 1080976068271931468) (lf 62125695688749) (lf 62125695688749)) (node (lf 1080978823360118984) (lf 9445534684546878291982) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129722695729) (lf 9445795916415010439224) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1220629) (lf 1143993478645497872) (lf 1220629) (lf 1220629)) (node (lf 3825655849) (lf 1062972120357503038) (lf 3825655849) (lf 3825655849)) (node (lf 1007691) (lf 9445795896623801139220) (lf 1007691) (lf 1007691)) (lf 17248985273)) (node (node (lf 87421577519247) (lf 131951999451166) (lf 87421577519247) (lf 87421577519247)) (node (lf 7822338331541218279556) (lf 7010564463514253410312) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 7010591503803715354666) (lf 15638241477) (lf 15638241477)) (lf 3547567))) (node (node (node (lf 40133852274697) (lf 3359067) (lf 40133852274697) (lf 40133852274697)) (node (lf 33538393350187) (lf 14227767354) (lf 33538393350187) (lf 33538393350187)) (node (lf 61028331806735) (lf 1062947375842476044) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057627309) (lf 8707691962986127622194) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113811198713999) (lf 14227767331) (lf 113811198713999) (lf 113811198713999)) (node (lf 92487031319406406267060242) (lf 1004417075240370184) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 102762974726246480931749908) (lf 747678905225494548) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303419347177) (lf 8707800054874742849596) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10268893331) (lf 918813495263854608) (lf 10268893331) (lf 10268893331)) (node (lf 94902964506261946789871642) (lf 747672307484426248) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1663131) (lf 1071947978161651750) (lf 1663131) (lf 1663131)) (lf 8523833403)) (node (node (lf 15369347241) (lf 131952670539816) (lf 15369347241) (lf 15369347241)) (node (lf 57729796874309) (lf 8560136001704948105224) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 9002866885365735079978) (lf 16577847527) (lf 16577847527)) (lf 3408153))) (node (node (node (lf 110510650499205) (lf 3211625) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941189349415) (lf 113263388508236) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092016033906830) (lf 1153024867290284044) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735787) (lf 8707908135768241799218) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1140973581) (lf 83572547584016) (lf 1140973581) (lf 1140973581)) (node (lf 1387141674337452052) (lf 950352991003951142) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 103367511432038938879508502) (lf 1044916484390125588) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577880243) (lf 8781695118660283990078) (lf 16577880243) (lf 16577880243))) (node (node (lf 84122774184073) (lf 94568200896536) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823216705567) (lf 6789068426640514777096) (lf 69823216705567) (lf 69823216705567)) (node (lf 778271) (lf 7010609516003201613862) (lf 778271) (lf 778271)) (lf 115457138711704186634616894)) (node (node (lf 96218610196615) (lf 116559775957036) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912455598217) (lf 9445669789237164769288) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404841) (lf 1062947375842476080) (lf 132506789404841) (lf 132506789404841)) (lf 3326251))))))
set_option maxRecDepth 524288 in
private def p37641 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fbc5fe839b0dea21ec4e48ba89ffb20140fb87f18f6a1fc24e4c1ed0b9a2fbc2e38bf9176a2da42298439139219b243dcffd0c461ffc2ca87bb10f53f2e5da901b1f962ea280dc25d2032406c0f6859904b1406e80d825d046e3dfc5e08bb503c200d45b48b8704de0bd45fc8bfd0c5e199439f86eea037406412e822917323e047bf8bc1042618d412b82ab05522ddc5f48041061e07d43f687ef0f5a1ec443e87af203607b40108039006a2da45f78b87013a0e6c0988008a03708dc5fb82291732174c1098bb50b5a171c5fc86bf0be1406612e8bb5001a07b480acb690b8e09bc5fc4f819efe2f045da827d202a097480b8bcd04523e045cc501785da0bbc5c3900717f940567bf8bc1176a40445d48f79045208b45e68bf705d60bb41778bdd170e2ff401a85cb03da09e45b48bf9013e16bc35f862304961fdc3d688870c9a404e21684391ed62fba808c27d176a402c5e6822917320a2c1448bfb16ee18d4807c0a504b540365fb8bb517f21afc5fc8bdd0e7e2ffc378876b1545402e17582ed05de2f745c38bfd201309cc803c035200b172c0f6500389c6139428e84111fd70e7c02784750bc20f627bfcf7f170e00d409b8feb200307b47ffc59b05d13ff631182469ff7198c7fcc62b0c5a158a7fbc6bf0d862fdc39d8bfe9f933f245da4ff597523fd45da4feb9fd62ea412e8f7f170e04dc5da8f8d05c62ff41848fcd179a0be45ee827916d22fe404f862304961fdc3fc87ad0f6220043f78ff11feb3de4140832717d13fc609b82e90e0216a4171803504262ed47f88ff3845a2fdc35f82cc9fe30c2456e8adf173207d401d8041003e2ddc7f7c0a701463fb60d585629f9b3f345d44feb9efe2e1c09b827304ea2f745fc8f8d17fa1db45324fe9859a3f9e3f688a310013f860b783389eff3dfc5d48fdb04e62f7417b82fd179a3f845fe4fe5900a3f8e3da88810be13f8637e834b05c93f6e7ed8fdf8b32166c174801904b13f6e0f6800d001e3f5617485a504b13f465b4800d176a09bc7dc8bf89eff2ed47bf8fcb84c22da27bfcfcb06123f447ea8bfd05f62f3411b8bf7047a08a47bc8b9904262ed47ed85c70b9a3dfc5fc8bef08722da27eec801059d3f6e2e981ed001e008401c82e716d22fbc2d28f89085a10e43358bf89fab172c37e81ed001e0b9a7e8c23d04262ed412e8fd5179a08a411b8b991ef22fdc2e98fd117f2188c2d786bf048e3f663fb8fd78f5a21f42f84fd184ba2ed413c8bdd16d20bf47e38bfd0fee1eb4400873f17fe1b241664fcb847a084c5da8fd11faa3f2c5e64fd584ba08f41098bb505ee0bec5ee8bfd04f22da45fc809f0c46092c3fb87ad100221f44438fd3045a2fdc2d786bf0c9a10b421c8bef1f7a0f6c2fb4fd3867a084c5da8f7904761cec5ff86c305993f467e78bcd05f627cc5fe4fcf847a3f361098bb51f9708a411b8b991ef22fdc2e981f70fde1ec43fc8fc996d23f1e04f826104893f160fb85cf0baa3e1c2d58bfb087218a45fc4fc38fde3f0645287f89f7f3ed43e64fbd873a00e42e683c09f770e7401c85cd07853ee631782589f6f17040f34fb591461fda7d9c53103293ec639183370a121d4a22cc01304ad114e22c854b08a53ebe21184549f5b00541e881530a6a10527d5cf6303693ea63288fa781723e964468fa390ce1f4a7d0c52d1f3f15d42754f9d84963e5e7cb87f69f371f447ccc89f105d3e5e3d68f869f2b027c13480b89f2700e42e681e89f230bb45e681ed03ce2ed411b822911962fda7c7c1371f1b1bf417449f38b961bf4174800f03d9272605285eb03da16642e3825717f20aac35f86eb1419232e4f98b990bd608644e485d304fa232c007802103c22da43368f8917520aac5fd86b5141a1bac7c5c62f0cd53e2604f8f870f5a1fb43fb81f7048a0c2416c82e317813e1e3e680b89f0b1ed443b859493e72e644f98f819ef20a241458b7717f6029431a82569eff16b42e38bf90c461afc12389278c9a1fdc45188868cdb2da45bb81270202249a334c6690b3219b23f3c1d900820a540fc40f7916e1f9a07ac0f5002603da4a9c9531f023dfc24c848312cd254e7c28f7f12ae121c4a94f859f0a2ab42448ab09f0b128424a8aa89f0706841744f81894e126c2478aba97e32fc4600843916d53dfe4ae8961091a25425d0c03f0ba607e25c8cf63003e04dc0d74b8f97222e3c5d08287174d2e467bf8b9705022e427bfc29304fe2ec27bec0a51ef718bc12d4f7997322ed413f8ba89eef03547b84f75802a002c7b9c153035d3dc60cf81c49eaf16047ab4401854a2bb21f8c40107e21472576c6350d3d2bae5758aed0a393dbe7b786cb0d8a3aca7b7ce0f0d7a38427b6cf4d039a105e0d3801e8823105c28284109ed70e7427285c907893da62e681ec9ecf18cc31885629ecb14d40c94f638342068c00f4f618a6a06527afc86b0bf322ac42745f78bf2163c2fb4f5d834e02b27adc8ab10d510f620d843c9097109c23f47bd8f7a212a7acc581079a107c25584789eaf0f3423e4f558e020ba27a9cb91175a08745db46a38c6a096a350c6a30b3e1a827a8c72b072d3d3e1a681978a6e06520c6c1970a120632325c6230c953d360b381a503993d2e15882109e9305640a1817c9e8f145c2838f45811a104a7a1c19f038d3d062cc8f3f806a07b279ec13705cd) (ReplayFast.packedGroup 6 0x220644f888097330f6c2168fbc8f9f22943e74b778ff61fc43f34b698b4a1a723d5c7ab00112b7e08082ca8f6b175c36c87b495bb1fb4451880105951ebe3d78008941b171c33249f38d6a17c24e4cfe705a51f961cd85b909ae0eb23dfc7bf0fc9223e2ae84549017202c44f87fa90f717040f547f780521fda417c5c703d51fe62ee820f00a2014c3a287350a391fde08a80b0878b0e741e247d380a614723dac78d0d391ec62eb861a85b7188c0ec809f08720b6a3d6c04d04191876168832f8f9e229440142fd8412082c009859f04b50b762e581e685b7249c12440078fa6001c16e832f04ba1eb40f5800f05fa2ff416d8f8d04ea09e45e08ba906ae2f7217ec2dd0f5a07ac01a8b8716d20084007832f04ba1ee45f787d305ea0bf45e08bdd05c609cc13c8ff517522fe430e809f08723e5c12447ad96d20cbc12e82dd0b8e1ed45d48bb50b822fdc5fc86bf0c3a16b43dc8bef0cdb00ac04f84391f4e1932197c2dd176a079c2e38bf9105e19b216ec32f05ba2f3480b8bc113e62ff417d887a85bb0cbc16e85cb03da003c01a8f8d170e2f04178837117b90b7611b8bf7065e1f4c0038bfd05ba2f043d68bdd0f620bf45d487f7170d0b7611b8bf70b6208a45cc85d3065e084c3e9800705ba0b6417a8b87006a07b42e385cd17f22fbc1cd87f717523de431181f70b2a1fbc45288748fef3d0401a8259203227223d6c371065f084c3e98007176a09744478ba9065e2f043d68bcd045208dc5cc8f7917ee174c3d88bdd04f22da45fc809f0c4616bc35f8fd904911ec61aa8be906320b9417186fd026e2ff417e8b868f5b0cbc5e087ad17f209e450647ad865e2f044478ba904ba1f4c3118f7f17ba2da404f8add17fa0bec5c3813705c63fd412487f70ff21eb43d888010fde3fc256ec88f175209741978bc116d2027c31182130fa62ed437e82e51fea09243fb87ad10023fcc7e9432f911e2ea412e87d3000e0b641ab8bdd04f22da45fc809f0c463e045e682ef17fa0bb45c387d304ba223c00382d917520d5c5ee8b69013e09e45fc86231f022f341ac8be903ba077c1098bb515ba2b7c8098f89045a2fdc2d786bf0c9a221c44487ad0f621fdc43f824904fa0a0c1428b7717f601342f18f4b065a0cbc801871517ee2ed456e8adf0b4a3e44378878d0d4a1cf423a851c9f2316a45fc86bf150a17dc22983db07853e265d486231ef209243fb87ad10023f4a7c0cba9042608a411b8b991ef22fdc2e981f71f860922447c1dd04ba084c3e98007176a09d41398bf917ba2da41b58f7f17820bc4805901105e60b645c38bcd17fa08a411b901317322fdc2e981f70b5e1afc3fa86530f771eec4474f7f8fa6084c5da8f81026e2e1c17e82f717fa2f3437e8229046e0b945cc8bf706120c647bf4f818fa6084c5da8f8d05c62ff418482f9179a08a411b831917322fdc7bfcbe90ba61afc1438ffd0599232e45187ec8fa7075c0ec81db17322ea45e087d304522f344658273141b2f7417b82f9170e3e3c5fe48cb83b62f040ec8fdb175121ee5c38035026e40023e9c1d917521f4c3da88778b8e09d40f347d383b22ea412e8fd103c91ed616d866d0f6a2ff2003cbb5000e1f4c12e901503cd20be1378b688fa7001c3dc8bef176a1f4c2e381e703d609e413a800f0022008401a8bdd16d22ea45c3809f05fa0bdc1788bfd179a2f0437e82e706123fd418d8fc917321fdc3fc87ad0f621fbc7e282190e822fda3e9c0070f722fbc5fc82db17fa187433687b517521f4c0f5802116d2027c21c8f9c8fa7001c16d8bfd0cda1ed45d4861d17f216d43dc8bef176a17045fb86bf16d2027c21c892704951ee601c85cd03d519462da839b005610e41d6870f0ca119b616d8bfd17f22ed47c981e703ca2fbc2cb85c1001600d45fb8b6908a62e1c35f8439141a19b417a82fb11961bac5e08bcd06363d2a30ec2db17fa2fe45da861d0c3e188c5fd8ba90f6a3e4c0f28bef001a095c5b48453055610e433647b584e62f7417982fd17822e1c37ac035026e3ffc0f542db97f2172c0f381eb001e008401c803516d22fbc2298b8705b61bd43118ba904e62f741788f8d17810b6e16d8bf88deb2fe42db843907361934445888d0f6a1ee441787d3075a050c05c809f175209cc5ee82f705e22f345e086fd05ce1d0439f834d0de22682003cbb504263dfc5e08f81000e2f3417582ef2016405c5ee8bfd1752097413c8fc917f21fdc3d68801059a0b6e7fb8bb4800f3dfc5e086f5000e09cc13a8bdd05e62ff411b900c800f3f2c11b8bf704522e642e98f811efe2f041098ba91f9a3f2416d87f90f621fbc0fc800710ee2fe42d7887a90ef08a45cc823717ee174c1098f810dea2ea47e487f90f621fbc0fc8007000a00043fd87b510ee1fdc3d687cd1efe2f047e682db03ba077c7e58bb504f22f745b482f105e62e1c5fe8f8917de3dac21680b89f1320043e685b30b2a18747c48f911f9f045405a4f91885a198a7c4c6a705991bd67e5823717ee08a45cc85d31f023dfc5e08213176a1bd4006800f004200e40f0803516d22fbc5c3839b0b663e445d48fcf1f8e3e2416d87fb085a10e43da8bf910ee165430e866a9f233ee47c84fd79fae1fb27c8cbef16d22fe422984391f211bd67e5823717ee08a45cc85d31f023dfc5e081ed0b5a171c2e685cb17f2)) (q (ReplayFast.packedGroup 6 0x7444d481d5124a1f844fa89c70ff207223f0ca030b0a271c865816d1e863dc41c480dd13e21a844fe82c30cea384a0e4ca0103a226a40ea892502b228145008a03212e067c2c285290af215ac3d4858d10da22843f0817d027e43944fd86690c823ab45e881231c220724161838f13e11fe650081d5124a07444d48a03212e14a42bc805721e627ec2b4858d10d621c44558873107a226c3fc8a049abf429c4fb47f99402015c87989fb0ad214cc5019097033e16144e386410f5219a459690cb1abe146486f85eb0ff235e2879c4b9025935e650189fb0cd2190436982171af143c60cf816d071207362c281cca1df1e7429986130eaa1c7c86dca070f422812821c5851e850fb6500897f140a0fb43d08a0703a226a48658350909f0f3c28e43ed940225fc0e881d51352249487389ff109e27e41f6849713f620e62bb90da87db271c4bf833d140a15ac0cf90e713fe0fb450180630a5215e42c6886d114220e482190ed896a12ec4fe89fb07920e941f543ed80c614a42bc84a30bda41bc43688a110721f841f783ed074a13ec875c9fb02fa43a609f90e4a1cf15d486d484f940225fc0ea892503a226a442784bd2086433486dc19f21130dc40d95043940a410c4fb837106d63b8a821ca050e7e27dc1b8870f06d63b8240bc8b5102e16140ac87190efe42241b990db13e1213e264897f140207444d481d5124a28142b585290af2280c84b858d10d622ac427870f208543962bb81aea1c7280c5028d33097227ec33486411a7d438624e86411e51437e85189fd082a104c25c83a321be27ea851c3cd0966105284bc4912146425a86fc64121bb106c21d50db81b6072286cc02f012a435e00a8152a1ab107c22a50d383a226a2868c6130e99433e2c281c8a197160c86550cd8a9615dc82989fb090a27f2865c16d071a3d0a864c57502a206ba863c51b032143162c083cd0a39430e3ce877b0eb61ea43b986130e0a1d4a860c52f11921e843d28a0714061c7c3a887550e22404a85fc191032a051c83f50358b0a40d285ec3f90a3942ee3d38a06908321cc420501d90aa22c221ec3c9087a0fac80e883ca173170430d50b783e236321f4d01f07d142d606780d5003d42ce25e8089031e146420a50b18916427a857c8a1107142b638e874ca1570584044818ea15322dc2be88b50efd2c6658c8d5917d21472853c75f0afa0de438c877ea14b1c8c1a68754a0a716141e684b320a5357e5018585138e071c0e2838d071e1e3406a80dd13ea27c410489fd058619d40f88d5ea14703744fe4ff38b0a0e347f950a1908620d226dc4c909b5427e1e483eca13b1d542ed851ca1371c7c3a8509993f60e944ff5097893a128c24889fb13f23d644fe50958e3e281a3dbc00910ce1eda42ac87310a9210e45b8842a1130e0c8445093a05a2252848c74d20ae404a273c4cd09cd3ff62668ffca11f0ec422948979132225a846c5090a361d42845c7210bf61d327a9c51d0e9a184c1ec4d5b9ab6089c7a9508983e20c5a199c41f0ac50cc6198851b0665421e0a681650a620642842c47101e9420e0448f60a1033d8c0d7507f80f601bc00f4819833a20627d0c4cd1f41206618a83631032208e4558822a0fb13241d284d8a0f71d6c8155079916e205a83bc69320e940e681c818c90b322dc42c84fea0eb1c9439485aa9f3f13347cf5073917a212644c8848a0e3145c209506f8a4e128c2c6506d8bba186a835c0e1003d41a625a847ca0cf0c5440dc8a110354196436906391421f82830c7210e3a16aa82fc149003d417627f87dd116e216282dc0db072541663b187610b55415e26887610e05415614d8e20a0a7037423c44eb899a15cc2755051899a13aa273c3af09cd413e2bb84af083e1142826c5bb0cc9412e26684e6a09321cc43850478b060e3c346879881330f4428e4097812e002c04c50138c0e404a5f7c5d70b762fba822c6930d2e16aa821c14309b9410633f86850b5540fe29b8190a07b0d0418a503b86d61dca81cc06f00f63d8a808c537202140de0cf81b29eef05ac7bb5035834e033c0e250338fbe1372818c5330c261d52817c869205b22dc45a502b8afa1c641c2877ea053184c37750278296051400f5025879a1052454c8ab115121464288773114222b2811c2d9060540861f7901f909e40764558836a0370b641b150199142214280bc8a9115622e23efc84f11561f7a80ac16103213d6e7ad88a8a0271c7c2c185fb0b561d8c33f8792a02305940c8500d899a1c4c7b385aaa0171d6c3b950038852158a800c52f0ea13ffe296857509d13ff62b983af09d13fde03387ed8fda228c3e04ff58c6a1a727f9c72b0f292fa62f38be8864b3fcc1928f9d8a3a179c7ce4ff384162f063908bc09fe316947c14fdb808e08323f1c8730fc53f4e2ee8fd29fb314cc28e44598bc618d422c82109fa701341084f4f82ca3d3a7e8c5370e3e1d4a7e6c625053602841244fcb81de3f26025851c9f8b04dc1714fc381420a541244fa78a6618643a94f9d80a608327cbc1531f2315d40d94f89873610e41d64f818dfa0b9a418c86710613dfe2dd86629ef3152c0d94f6b87a2007a7a0c09d020202c25fec6350556403a5fdc6a70cc52fe6296851c97ef16f430d4bef8daa186a5f4c053041d2f062f3851c8eaf00dc7b5474f8e9e141c3ab4ba9900a) (q (ReplayFast.packedGroup 6 0x120446490eb13f2122c4fe812d00e201f482f50eb839220e424090e7811604b2869cf5f09b1425e4bf8a011072280c84b90d2a0bf107c2bb904f1ec6115409481af0cb6034c82f83c2a10315dc84050b381ba434a82bc08b0a6618648515011874a136c21d883f10a520e64bf8a0103a226a482b90110392022c02b90b313f228042948a05107215ac4fd90e713fe43ec25f83a521d6407c26d50e388ce41cc3c05013a0f22084421831108c2119c2a0853f052a0d92808d0b312fe28040e889a9109614a482b81c91192281441c9011202627fc0a88149003e033c092501393f628042b590fb13fa106c87c89fb13fa106c500856b140612fc3d285330c321634434886b108620f486f8519078e404c40b501192fe415c50081d1135242cc41c89fb140a15ac29481c9214a27fc87d89fd21c605ec87e84bd21d627e441b83a5202143f64fd8a05140619a43208b88a1f715ac25984b513f2280c1d287a521ef43dc26d50e393f62804502856b08b6106c87190f98c2a12f44fc83a50792136c42688530bf2210c41f886b08c210ec2c6866f0c7a1e7437450e393f628145008a030cd212fc32087a521c6345439f870f1a7942ce4bf8a0103a226a409f90a5216543de2fc886b0b190fa62b683a507d2136a44dc19f035d1ef63de889aa1eb059c00f50ef8eb61dfa876c6410da13f0e7e18412a1d712f487689f8a1b717241e050cd883e11da860c3c908cd42fe33a8466a167050c4ff50ab8836118a82bca0112fe07444d4884b033e232482b89ff219242940a4801f019e04a2852c19f213315d40d7506982ce04f282bca01140a15ac4bf81d11352415c29481c920d204b404589f9025203744fe83c9107227ec1d284db203e0faa837c70f09b941a60a1897ea0af015c09650339ece1a7a809c0bd08c540462fc84da8f6f1edc2ca500d8b7e0f027f0c2031fc13da601c8f689fff106c2304fc7845a0cda7e1c5170ea53eb68258f89806e0f027b6c0090fa13d26391875297430f342064b1b805e00cc2744b1982de22de024851c87730ee482548ab8a2e1032452c169003d228e21d8461108620ea450cb1b1631227e388900c913b14c485f489980163eb2449c5851ed9224629a90b291131e9c80942db84d20b6a442c5251e9121e62c0906890eb075c7e148738b6e3e22433c21f174120ae0ec8fc683eb075c0fa42df83b60b7a0fcc1d703f107de0eb81f684930764124424583b20912125c1d90495091e0ec824687530e6c1d443ab87360eaa1d6c39b0759118e2bd846289bb132426e44d98992136226fc4c909bd16362bc858c8eff15f43bf41bd8afe06f23c0c57d0f011df62be877c88d315ec23444678af6119a230c57b08c111962bd8464904f20ac41348159056205242fc87310bd002644f80088f8b227c3e2481d913e2072430c8a510c11ebe45287ae905b22944164865914a222241fc899107d1bde45086f68f6722843d948119142204242dc8ab10b520f6455883c901f22ac407485d916e2172410c8b7104120a64148884906720a441947db90ce1f6a3e4c8670f91207e449881e8f57228c3d54863914622423ebc8a30fad1bde44e86f68b2b21e42ca486190ea16522a2c8630a89217e432854490bb217c2a2485b90c2151227fc85d09fd1ece42d84fe80131ecc00441fb83ae07ea7e6c57920dd139e296857309cd3dde0cf8f7182c2071a3c1c57d0f053d3629b90a49e8714d48554d79869a404245ac4cd1ffd1f9601687e490e307647e6484b8b0a3dda40bc5851ee110062f184008ff3160442543bd873a0ef21e1c39d07851c0e2688702827b134c09e44ef899a13ba274c4cd09d113b626684ec88570e8421543bf873a0efa1e0c39d078111e62c0847887b30e7c1ec447b8b0211ea23bc58108ed11f62c0847c88ff160423f479b8b061e6a3c9c5830f251e5e2c18796839716140e541c58b0a07120e3c585038d1e562c187948f33160c3cc47dd8e4a415a2c3c5851e990fb600f902702be063a1a1c089025907264bf89c714020fb40e881d5135224940e487dd0b16161c40b89f506861fe240bd0cb21b51fe64e390ef13f2018c2c28f7713ea1fe42848f7101b627c410481f11aea048c5c947f9940a1e7429487a12182281c4ff871f09921d443828f49028640ca3eec1c912fe28040e889a903aa24944e383450fb91f8629986130ea51f762c28f77033e25fc4e387dd0fc240c44fc806310e11f862c28f77138e146c39187211ee227d410780db1afa07c44f847dd833e161450085290af21e9c5028a070ad61d6c3ee89f50e4605b47a18f7106e60e2406e89f113fa19ec3c088b5116e21a4453858d091627e429990cd0fc11f763d38a07140a1d6c500856b033e14a42bc8159102e22dc3ee8869114e16343fc89f900c6125c87547f98f4e281c0cf8a010a52184c86687f900ae05f46afc13f035d1fe62998481140228142b584150a2e1f868618367036507265008a0303921e9450241c992fe271c1a28a0112fe075449281d1135216147bb819f138e1f844fa87f913f2018c0e4887197ae025401780332192439484c8ea88ff328040e889a903aa24943f089f51406425c2c28f770a5215e44e385330ff23ac425c89fb0ad216344348871116e21cc45a889b1abe281c38f87550bd61804205820f17ae35e450247f99402) (ReplayFast.packedGroup 6 0x28ca8d4c68d0dd1469e3ae86410ee946960d0842b0ac545ce8b981bca347217c45851a18ec61e6a833c4dd20ce0c0a8cfc6490ee946768339022a33712f42084171826605c286bc00b21ad4666006801902a540be01b83c4a02315b420d83e90d7640422edc783205e1632203c56d09b90fd620383f50a3917662ed85d90a39464e8c98478a32f159c26e51958a421494291899ca3270acc23b51918e3242a6854858c89b70e9426d518fa03a402a8c6c6fd1e79462e0508283048946262bb81b2a0cf2154409502386d6408a7e0c71920ce22ea45acfc110050ede1db81511169461e3dd864ca30b1a343cc50a9a15221a28c1c5330c2610328c0c4bb024d45fe0068090a2fb148c808517b814a007a8bcc471098945de30c84c6a2eb18bc50651738fd6119a8b8c2f905ee13728b7c68b08ed45b6387903aa2d70e9476951698bae41628b3c51b0399441e1be9106a2cb41643c946118c0a18442d551638b8618a42d5516183fa08ea81dc75d2075457e00685771f554576158869ea2b73e6c1d451598c321d528abce3b09ae341a8aac6150e9d454e34a86910b55447e2e283c0a177069c07181c4940f1cfc0c64a0587b21472501c75d10b928060ad907b0e321ecc45d49ff8b920ef24fec363104f209c459483d8846115a095c83d025605342ba911e93f70f3423b49f982ca06524fbc163031d27d61558aec938f01d40b189c693e302240c6483d907a28124d4c41b10b9249625d845491931c74381483d93f604fc85d879d140620f44fc8a0113fe159c29087a1140e1c7c38784dd109a215c421881511921e4c3458925091627f2464c12b119214dc3b089f711120dac7a6913d13ea0cf4811492582562324337868b0d1a27f44f883c908ce031c06189a9226a24928a8c5070a36063a8a7c55f08a944be2e483c293f742ec3ce8a03107a27e450089ff0ace148450287a1140e1c7c387912f13f6125c1d284d9109a210c8a787930a9a15841b881b0a29f19bc34589fd229b0f247ff51418a6e18541a78754a17720f450090bb228228128a5c5670a42125c1d290f6a293036400f51478c2a0d3c3a75141827e27e44ff85670a4204ac8a084dd0bf221ac2c68481094a122c24b892513fa27ec0a591458aee413c20f91438786171422a51418e1e27fa89fc0e101ce007a7a5c04d1e9542ee41e89f9140227fc2b38521140a44bc4fd8497074a163443585f9217544f63d3871f0ea944ee1ef83e5000d44e61a79137810e063289ac161206a212c813506f8e3e1e4a501ca01107a27e45018a050f4a27fc2b38fcd10d617e429090bb074a41bc4fd50bb8e1e1362837c9ff0ace1484502906f225d425638c90ee8c1f183c2d549c78a6e0d3c0c948a18b9a0f1244cc161102d20f6464812b140220f444c808300ee3d8c044892513fe159c2908a051142061483790270bf24064387886b115a28042b38521138e27ec24f858d0f3a1e8484a9030938f15dc25b8423036611541b3863d21761ddc28685130eb2158a450ca01107a04ac44c8089124a27fc89a89fb093e2814464808300ee3d8c04685350ace14843098d7913ea228425883f713fa106c0e989a90b0a05847bb8817032202f419e89c710d216343d08a070e3e14741b8905f8a9206c24e3c37320f2210c23184fb09f20c5416c89f6914304ac4fd853513fe22847c9840c914304ac6bc89f5124a127c4e385350ace148428c851703a626a47bb8817017a417c42188690b1a1e84503838f13e20b040f888a0a26b2324095808300ee420285dc12b0a6a42ea899c51b032944a6424886ea11305840ca4899825614d44ff85670a42281484489fb225241bc42685f9108621ac3098899090212f42c689250f3a1e840e98a0713521c7c0b088170e9a02f43ab905f082522664fd812b0a6a27fc2b385211192184c20a84111132146428b850b0a220f341e7875713fa3d4c242879d0b1944a60958535031e05844d49133097a44a2899c12b0a6a063c28c86130829422609588c9096e15dc8978613029622647b19088907b20f44ff51318e3a0b92894c1d3124920f65008a03107a249425485670a4228143d2858d10d617e4454906f225e27ec32091290ede1d744fb512f8aee447a896c16307d944ae1e684c2a2531c3c502483d8256022441e90df890204b241eca03140a1e9409580890a6a159c290858d10d620f42fc906f0686063c0c689fb0cd2146432090df0e821d1c3878f38a0df04fc837434389720d0a893c51708fd44961c681c6a043175c34f497f874a15b481084da825704ac492897f03aa2802891c159068205f2890c4d9218740743b750bba062430c85d511f86e206da88ec0e9102d446e38f9030a233146c0e35117806e06ba88ac56f028641ba889c55d08ad4446102872d0bd1443e3918754a21b14b438983b52095442e30c860f078144260218090914b13541d288a51e351fae42487ea8133012c04c51078ce61e02882c75b0ef9440e20991018a2e1d5287fc03308a543f621085aaa1f714fc3be50f98b5610943408476a1d700bc048501f87de407c26c505f878e0f3482f50b38846114284bc3c908c521862f8886110fd417e85589fc914b00cc1df48398b8619920e4c16f114904ae41c8481039225fc500905f13f6125c24289f913fa022c859812aa0bf072484b8a011072)))) (q (q (ReplayFast.packedGroup 6 0x469a4bfc52312fd0fa629183e8a50f0e1c943526fa52e49ba917c261245d2ac65548ab0a4531244914524582ce071237bc5771249132e26586f6910b0d0444252238b064c12876c56721d90d862e48360865b014419651dd808a4912892c427244542ce2bb90b2a22b05b489248738a4a4452437c02b10e51166152845888fb11f423d83d523b91e5e7e684a310de225c36947298e521c9482c90410f2d2fe62668bf89147106c4515305899e0e7c29b871f0a394c0e3af92189d233a5c63284391d212b1e0cf8ac6a60304a4092808b097d4bfe1ce83a10aee12ec22848518e1e214426e47798ae21de41b381aca5fb14bc8f552fb8aee3c8a907c575241d4be645c92f79152402a97ac4b925dd4bce3b285629e470e741d084569e433c8471e86af1e454bc625c84508d3b1a7423f52e1897a4bba47ac72b25c123ce70c8cc505063732478c8f1090a125c47948f191ea122c478520f8a62483a977c39d073e022429a840ea5db12d48b752eb890645aa61bcc4718d6098c61b516f87420e7c8b75183873a0e7c8c152dba5b61e9447685aaa5d314bc973c57509d14b9629784e8a5c714dc267839f0e464b860b2851ca5bf074c46152dd83a2231a96dc8e90b554b663918798a5af236c1d288e2a5ab034c2138478a5a71e9c83752d1a44e198c3158792a1db14842c650c38ade430c26e4ba1894243b23b8c4b11741150e33785eb0dd10d8627283c286bf0d842a1835e8c1f180c307453b8ee214ec3bc5237814a18d491b52cf893629da966c1d311fd4b2e34486830b554b261cb81fd066d4a9e95388c6a58f07444c852c583a22622961c00b001a03e2960ca9f257f27040e88998a57b07444bb52bb8c7616aa433c1d710cd4ae6023808ea56f1454281818ea56b0c74959c5dd04154ac62c192af8c2a1ea2956c5c1047200c40f4486390c621f291fc261247d282621c8a08a557178c10752a98816024a953c1d111894a96023804305714a8e4dd83a513694a7e2c18585253e49c4950d26b13854a7e2c18585135e293c94ec37f14790b6e2db82daa537011c10752998c46092294bc585252e0e1c1be89b0a52f160c2c289c306f6299a94aca25154e19ec5485293953e074c4e04a2f8ce228ba567c67b159d4a462f1820aa51f0134104528d870e299a945ca1d018224aa944c61f0c994a1e1c28a12a50b26ac51081d113054a0e51087a1144d4a0645a82d0a4ff177410649cd8ce619c44e6527d81fa00f4032527b87b612fa93cc52714e949de2c18585072949d67d180b0a4e70dfc4f15271870a0de44d8526f8b06161450a89ab06fe289a936c03f24b149ae1bb8a66a4d3178c1065267861a07da932c3e70be5498e02180f8a4c31894124525f8d6a17442f9525d80820a7c92c5233800a48ca92dc17b00c949662ea81f8a4af189491c52558d4e489a929c6590b5549462e981f8a49f17cc41487f4a49b010c078524b81420a0c91cd239059549262f187ac9e17013407c4e538a6e1d52189c3131c5e36d414c8e5286270c4c78582851bbd0c4e140828f1bdd0c4618984fd0621491e2998537012949160bf817098072edc60186af1801490e05282a304ad490601583a91f3602ca91fc09f2475457631485e30dae11c48ae523d87fe3ef291dc625050a0b3c91cc8b5049148d60209234a46f0aac12b432f859e0cbc05a52358ba60a2416792339fce07e22c7c58f0b261932918c8330f9548be04f827f049148b633d8780a45707444c9432d8a361e4c3ca85e3055e0cb41084ab195622ab42458aba955312745545229890e12345554aa98922128c5544ab1890a125c55852278c52198a870c7a521c14896022817f2411488e0718f5ca44310142df803307853f0e2998fc2a43f16ec2e1874c826b149c245858c814704d4051801ea43b149c90dc56b0b19441e3af9106a433124433892170efa13cc27c858d2252118290bc8bd117e2124824846109e2163290ac53100f6053c0c75213829a4262908c0330b7e10141e04ead9d5a383435f8eaa8ccf18bc2e382750ccd483e0a684e8a41b225c437520b8d1613043785209805e02526eec26f1bb9481e1308c58a40b215c40a8306a40718d412a52018b8e079a7a5c5e31e95240e481849f09522682481c907093a240a8ffc037003d47f63cb87990e5241628fdc5690b1947e62b4849d0b1947de2b484970b1947d607480e3003d47ce37884710dd147c601a803909d147be2cc869ea3db01f409651eb8aea412a8f4c68b096a1bba8f3c2e50e021bfc3ca506ba37e4294821819f219e05440b5906aa3cb12f430b8414a3c708042f451e1897a3ef28efc3cd08e210527fec4c51ffa130a8eec427003d3ff62968ffc836f15d40a881b6a16b46fc85a44ff909213fa7c8cf631f2142d685a8417a37e072c867816b082d476e83a8798a3b3034406b801ea3af068c0d091d580fa01c400f41ad835a153c0db51d38eba1dca8e8d05920ef1e5483b8796a39f166c17251cd833e472e2bb81b0a393124485451c78072104a8e2c75f2151113e2ae844ea387142428c8412a3830bc418a51bf834a059c0e351bd85e60c52834c1a520d146ee0cf81b0a37317cc03391b78f92220a8dac1a50ac546ce23884c2a363106c23251af857a31228d6c2d91ce146ae2ae8796a1eb05ac87a4ac781b6433a519cac70cea) (q (ReplayFast.packedGroup 6 0x1e844cc5423883e4d2aa07d423281e29e2a11c4a32845516e257812689d714bc27554498c261042385c52128911c1e383870b0b29515675483e51d714b5625992d48c131824a2a54598a120ceaa2bc37b147951562fe85aaa8a712ec9ea5451884602b2a27c65f08aa10849bb827aa89b09946db544b8ad61dd2a24c705232d511e7b18562a88b2504a21c49314e550dea1b8941095229e2a20c5e10d3d50fe22b8453083e1312a1ec4a5091625129c3c6e3270d50ee0b28349259150e61b48a64a86f1294251894aa86b15ac805543389222972a18c41f08f550be7ad8774a85b159c26c43338b020cca1ddc3bb09d14d160729344a85720b443f54298aee19842e68456a84f107c25589faa7534ea4228540f8946503aa12d1d90249508e2488a72a843157c0d7541f87a61472a0ec037081d4d6e2b4935aa83705340c6533f893a4cfaa0cc7dd208144ce2839132a82f297c1bb8a46a82b3d2c11d5413811643ca394c7290f295046251849d14e14bfe97f88eaa81f122c547540d892e2862a05c1d1131949ae94e926b149d13be0f287b902a213baa04c55f22850d8601b836080ab080c02a4fe79fce07d2a03c1650729436e27490db20a1501601a81e4a28b12bc8a25403824a04b425980f8a803085c93653ff806a4d3a9fec31d0f2921e606f868f10f10fae1e4848307d54fee026820ea7f3121c54653f78b8a170c8255173891a0f240639172a7eb1e543c9868d07214e8e28b85070c2e4e8a9f9c37b144d4fc60e8898ea7df167c3324365833a1d741b25039a0724392413c56f10a10db62af81b286cb0dec11f836d0c860d944138774a2e70dec33a9172a7db1ee422b4825902220929f5c63d186e09a41378daaa17f0f2485f53b18ade4ec27e4c04f1f914fa62428a5ca7cf04a409680d10086007a9f2c4bb0259450e8a18450a7c712ec22953e19f4a1932964d2c906694f7e2ce801ea7bb12ec09453db883e12bc22a477991521de2077c04d01dd4536241914ca76f41149db53d9875e483a9ebd0d721d527de9098531029a483c0d181a10776007c83f89f6a7ab0dc49e9c65f08a94f4625e86f0a79f3fac28e50ab890a42aa9e6d20f26460534019818ca53b0e1494e53bb88364eea9e5cc57177603f465e53c98e5a213a9e3cb1b03254f0e2e283bca60f14d40a683b7260e483c1ce93c2a61b0f34259930ca78b3dac20953c39ec6484a9e0c0b103f24efe3f887d0a77b18e421553bb8912118a7b5c39f1ed51ef625082c50f794ee63e787c2a76f1cac1c5879aa76b1cac1c59184a7671cac3c953b1828621429d7c2bf12554eb63ad875d14cd01b620d806ca33f15c48cf53ab90ce00fc7fb53998a9a4e629d4c55f03694d063ae857126814e9e24380c726551fae24380c7037a1fac99553a58d464ddc0d18562a747022c20a53a19092214a2a2c8490a894e7e530837f15414e761b58a60a73704b42388124a73315840da539786f628824fec9fd20754e568e1818ea72708441e985e308fd4e465e0820ea6e3165c9b8538f8b52169c1d092f28d3b168c1cf85a707421a729c6c0df097d4e2e0b28338914300e44505389877e00dc0d653878dae1e4a9c2c03503d54e0e01a9354a70316642cd8764a6ff04dc174537d87aa14729bdc209041601445e053799d7a385435f8eb6a6ef02ac12d444187a22fe221fc43f0a7211029aed35d06fe0ddc52b535d94da0e1451f4ebb9d764d729bac5070a120cda806c3fd20194dce2e2862d0cc54dc62cf8662a6df00d40a9536d8eba21429b5c5070a120cd29b4c6fb0ec94d9e1e8807908254d960608462a6c7010c0474ebb82ee05ec5c44eb39c223acc35a8eba94df1d743ad8a6e930b24141628984a6c31d743ad8a6ca6bf166c2d28662a6bb34540ba8bd0940715fc501535b8836121433d92170f054d663178254a6af12148fd53558b8e07b28a4c0d322914d4e06f8128a6a3165c0f5534f8b9607aa50bd34f06fe0e1c50b534f94da0dec51b534d8aea4cc67d09330a6970f5423f53498aea158a9a3c581079a2fe29a2c0eb003d240624b849f12014d068cf836d047e4d028cfc75d233d4d0e32b85aaa417482c3745341904e0d928cfc36d233d3d0e89a8f42a67f1214547533d81ba205a895c4132256104299dc75b21514ce654e89bf266f07444cb502f8b8a40ba96ac3cd25a94cd60238092a1a7125c1d290d30b194cce23d847f079a131a8d0d2272342198a998cfbd09dd255e24b8956a65f1c14982c53126094cb658d818e8f7b19d499587bd0da14cae33a91b0a65305240a8801e8c1717fc3059058a64f068c0d95325873e133c28e51a58032134c8d24d259cda349417a8f00a647483c29890db260944b6284912ca6430f5425f531f9d523afc21c8c6ea63b1404287818ea40b4814203531b98aa135c60b531982be04f2863c507218d4c5e2a68561035d4c560d1842701594c4e17483369bbb09846ee53119a4e10e460f530f9c32388c26b8cf6a61b1054207930b8b7e0f124b2c4a1093a121c4b2485b9172208c1b1406d899215b442d406b80d6000403650738f0641cc8d84a03833a280a90ad20f260a485486d530982ca021c1a48194a60f058c03b818ea60b05347cf529782da0e2482144db8ada136a91ac0d700e2049290cc21924693dbe3d192189d5b3dbc75651a78ae2) (ReplayFast.packedGroup 6 0x10d44a8542ba85617daacdc3db0121566644087faab2f021cac85595a6460efa881c53322054566299872306964562875d0eb035d5626ac484daa1e3036c8785593a1ea14725fbc7230a6e3d345fb8750ab2314dcac8443f815e192421f50e38cf6438a911c1612445119623290ecab230d3c0ca50918e3e4242ac7c5370e3e1e9ca93874cab1b067c872558b8bf24dcaac4c84d108645328d5c74d0ea2183c1a85127a356449aac3c6192ad956163378780ab07129485455818bb2186aa7ac161206a53d483f557f8e221c4c822557d874a38ca428c56f0a462142215c633085555ee2998754aaf3165c2eb87150e9955de29990c4aa5715a4242952aaaeb057c81f5573a25a0652ab8c577033e44d40d7556f93ee4c1c991556d8a661052ab5c57706da115a1fcc51d07f20652a54c5b3295153ee08780b090eb1754312829729f51f9e4658fb50fce164c43a4fd79fae07e2ab4cc091e660f9478e46e7aa4e1b9aab3c38f01da1e6c2ae856108fe14640e652afa0024abc3a9556592921e844a755638e460d3429b8f4d0ea216f4a4255618a420f24808914aaabf488c477511d82c64472273c4c309ce1312aaec623013e02e47df8248aa4b0ddca92555b82c20712aacc2c51449555e09f8826aaab0ae43c682b4aaa7052c0d75551871e3ddaaa7c0a701e538b67148e2d0d5238aaaa6cf9b0171552e08280ff16c155261f2924091eb160c47a5547833e231c7b14cdf82c622da107cce719f233cc1878cde8307083c0c18bc0aa8b10e492053ef8b2e4fbaaa1c3f700920f62aa0cb71021e3032508ca1513560ddc509430f86b20a4c1878a10a88314747b39440aa7f54f440b8390aa7b05940b08390aa7752dc90187929fb3186c3918fd8aa7305340d655378bae18a496d46818d0227eaa9ac06f0112060c502447588ea03d2a99c537069e4562192c6db2a4d0c8e9bd832306491df6421902d1ffe13e43be55318b2e1774a97c7150ea554b67ad91fa866b0cd47c78d7890b70b6442d90a6aa5719ec20d9217245954a67f985612229549e444876125a527f63ae89fcaa4b1d7416c836b13f911962328868aa4705b48214f6182c601dc7b05167a2ce1e6a32dc65b0b55548658d90daaa3f16ec3a7551d8eb61e7c3be551b82da071a5bbcb7710e9546638f8798aa2f1e3415986a0aa2b0a8c2ee87aca577133c26885570ab24aeaa2fd45f153a2a843cf8a9eaa2716fc1e155118a120c8ca85550f813e092e311824aaa1b197c229550b97d2083c028851caa131adc36686c31e4d4b3e9678948891f29dc2478a8caa0f004c0068092aa0b09d49565503830a06b2a80c6af251153fe3569288a9fb1fd43ff94fb83f2001412454f98ac20732a7bc12d025206cc0d6807f00e6028a9b6c56f26d946463d091909abf17e46af54f5824653ce0d281c4a9e303b487852158a624c1c4fb9214a9df0c64171512ba256131a966c973259a2652a76cbe707ca3b6aa75c3cf082553a629984c6a9cf24ac1648a22a9cb005400c80f2a9c71ad435f8f36a9bf0034a6f54e185c63f1409c818ea9bf0294a3a54dd86d651c2918c5b307ca01ac91883a8a9b720bc13d81e4a9b322c482490eca7bf4f7c0f554d79c62365c10c82171e062fb4a6ac03110f5094e0528252a9a7534c72586b31c89534e35c86b51e494cb6298814f2659534637e82e49abf357c26d54cf833a056c1bb81bca7a715dc20f84ad27a5533601e802301fa019aa65c5b310ce0ea441687eea99300d441781eb04f61664a63c0a5054e096aa62c043012200340795267842a499aa23c18d032a052c287851502c6511aa61c14b03591196421902d08c9530629b8750a97f4b9438a54bd80820a240fc54bb808e08ac04a50cf833e433aa5ccbc1140952de31b8254a96b4b2c37454b38df64e0438a54b1899a134438a50fb8e561e6a232c46708ca13e487d54af8e56096c31b8792a94b0c74a524fd5801e00341398fd4a95b10e47c354ab804616bc21c94a987ca0ea2122c0a10489529e13a9354a94b0ab41148208a947012c027851d031214bc86b54a185c60b9400a85a10421527e07d943714ee129c54e549d8e3e1e9c8a046398c72095aa4dca250f4a288aa4cca4b0f4a2932a4bcf59284e0ac41598338a76f41649db54958c1a180482c549394ba0dfc549549195321e8454d548f94f61e8453e542d809605c21dcc7130a5e0ee2995c4872655465e2909196a6e71484a164447888e4dca26dc52309b549160d29244a6ef18e49bb501386ea404a7a9d08b1ea540462469010914b0f6c4524f8780563e1a7c8c1b71f2128062be8a00a03f148c80f443d890610f2981c7a32605449e8938798a91b0ddc80d548b87a611faa44c6ef08961ba2a43c4210c75521637e871493ab01744ea51018a0a4402a41c6070ea552069108033078617243a9547f8dca1b7c22953a38a66184c3a6874f27460d42a3ec341149951ee34692d2a8f3172c38a547786961d4a3cbc5ed0f2d51d6417827aa8e71c843aa54718ad6148442852f7a5ee21aaa37c13726dd51b62e08f3ea8d7170c38a54698ede0be43ba4cbb8eb61dd2609cc13022232ea847c4b9211d41b62e0822d20d9519e3d3871f21361d34a32c61506a1458630a9160a8c71d6c3c0546193321e944cb545fa8be2a9c3d28aa4a8bf1e8c3d08aa2a8bb))) (q (ReplayFast.packedGroup 6 0x543631495aca9770c641724681884a1a0295ac031297508c611892b4a9f30aa4351469d8d3a0a6a9dec0312c0102ae05593bc8c7302ac31c43b98ae60ee28b7d16f05354bb6976829aa86b0af40954f5385363d4a9d1c4bd27454e9631a93a4a023148c80848a5885a22923dec0c30f7945f62b6917ca76b1e84a1a516d8ade45b28f2c08b23c94e3ea6a812ca4931c842ee8e52a2af165c2d087210c063abeae687149aef15dc2ba83c49ab70ac492440a18506028494c413b82763e321ddc57307752e6e8ab8e5697273abc5c98d5b044608845cd4b939d5e2e4c6a982251aed3abe757938f042e08645e7538f9d5e2eb410f8e0e9d5f085410e821b176d39ee2c285630a1e071a4b3c48512cd34c62d285990e2930968df82e8971739ec69882ed1d5d26765ea8b8b05da2f0a480c901120a126c4ce4c19983630941778c18a64b14d4041818e9247046c0878c4e9243248c48e87a112413f9e7f382caa2cf0f6c1ec51278d32559a3c2c38f0d3203b489395670f0a459a96fc5172ad9422629b9088a2534b7c4744d419e763c7426b8d409fff12142b484f309f216348948ffea5ff14cc20952f18ad2106c3ad8f6ea30712dc8c1429b8536235284fc5ed213d472647687a111dd468e11b9384a3231d742bd841b234545ce6eb8e2504c63bba869c4bb2a19404e1b98f769cf306748b948dd83aa23a2459c16d039513a61c68ff302da53e214dd191053613a447448158f4e4ed2274c1d511890c0e29090d2853722cc8c888dd0022169c2d485a30b3a005c47488c5118623bc8e488d709160a6c97f92fb25b618f4476875d0ad6487443588a90eea0d9c0e8954723110a6e4749191118a4b7447688e911b615a446e91c911ae122c1e4871f2322231429480110b4e006c2d1859d002e432c0cf88cf02b239e43d39047119a096c108829b0c7a1924095827b06ce07ac30a82d906821ba43379013101a21a4180876726ad0a6e46d839d06060a6c47143038eba0e7429792fd0aea13a4382813f06d60b641a08303102a1dda73cc8cf003a16a417388ed11b6237447488d70916169c2ce88eb0cc612fc32082d91cf147268c888c511d214a446e85a70b52168c2ce961111d64b6c24888ed0ad6163443588a911e257f446d48f1873a0e842bb92f09167464446e875f11d223144618529271e231c99288cf0e320de446388e90ef6237400885a70b52168c2ce80172a8e22cc46d8569239223acb0888f10ad2557c85448b38b0a133c459555f8f4223b282dd04320b6205a992c58511d21d7c2d385a90b4616740b6960f264a14cc47188d70792122c821881721e20dcc05e88cd21c619ec96d92ff2b5e236a9c7d191118a074447451c9a5b6472247bc57111ed4b86088923e9fdb06a47f65191a5c223741ce88e91186124c9c788c7241e238c290919111d94e3e0e988e8a5c34b8446e52f58442086c6b152e191da23a41ce85a70b52168c2ce92e111b64bd446b848b241e4bfc47192db29b146462b5875d0a6e583c0b088cf2abe0de48c852e1883623a4242839d0b4e16a42d1859d241e238cb0a87a125b6557c475816125c2231c9c788d6ac2b0e7490788e3090a5362b09c71f27e94e3e2b884c9074a148c5018d5f9076213421d876709b122ce2bb938e902b20544594d4b81e6205a14dc41b0792120c1d295af0cde4b4c2a68d5f108a118c14d829f1a95584625e9182a2c30d2c8b053258a5e1c8c99254d584725352b07c7230b0a05b499250b18a4e42c2b06c07f0259582e3179242ac1347c443d53438cba4d0ab03cebf05d63a22b02c5cb2909580e362811905a9580611a934eabff188c91755cfab9e0a4c1408d52a9b315aca6c916cabfb0dac8d3470b827e1c2aafdd34f0e9942860858b7487d70f241d2841b07d6428423155f98e1e465a8e7d1cf03d557de0cf9188abeb00c404a477d8ce21df2af5c3792bd557ce30a86f0abd71c64af555f187064d6aaf7c8bd109245321d9c41508220ecc7b54b1996322c6c04755ed8e4618541a58754abd7429c45d881b207b056416c903cabd3053485255e78a5e3e7aaf2c08d2b21578e27d81bca347468c8d355e1871e2b1a669c38d25b132ce6598283051a376a659ccd3050232caaefd1f1200952e619687d38fa652e28dac4d323690cd639194c102ca0cd2ae4c56f2b9157767c78336abb7058c0ca55d98e4217ec3aa4f658e421c748b14f478a363d1c04687571ec9458e37891630ddd575e297910eabab04fc0d655d3813a53ea8ffc08921063d840c6815f23fd574639282e4a953009ca5455cf9c1209fc6b8519d8e1e050c4398341233957362978754ab971c7c29994950ea9572629184dca2d31c7ca8c91690f29571e38f95271ca557166aa8cb7052a36b2ae1c561038d10f61d2843cab83160c948937b2b7f156483755bd8ac256ee2a681b2ab730c7494855b7805e054aadac037077d56ce7e28d50ab6312c44fd47df8fbe05f2277c2dd09dd206616c8818ab5f050cac452eb87b64f0c97555ad8b761b543324069807a0f9403391b70bed00960bc802500d156ae298904aa49f087c92755a9802a0ba22fac8290be9493e2e983e5004e16dca6588670c8a493a0fdc03f0ba6087c0fd55a790661f2c03455a58ba63f5a7c1d37f1f0606baad1c033223d568628b874cab3f10d40898950ab3b) (q (ReplayFast.packedGroup 6 0x4b2a4d6c9b3142e26b41be89c480db15ec0364b5f96be086410b8b6a96bf2d7c1128c3098532d84614821f18a130d665a809d188d099e13396a3187e098461a4c3fad46374c1358c3ead4709b413782631871586e1448d4685c31c9c00f82e10e05577e25a84789bd700c49aa49b3942e26ca6ddd13f082d2dee5bd817502ee2e8a5bdcb7b02f633aa6dcc0a9038936d601892ad200a1d3a677c26119e634141778cf499d333a46758dc705ea36e2674cce919de0bb46dd4ce985f60bbc6744c419b6a31041378dea9fbf0bec7174fd59fbe3f540f64c37986e586a825d5df20955a867378ea105de3c1ab4fc26f16255a761168fb6ad3700c40f25699823e041c609557b8e3e55ea37cc7610df21e6a5b4cbc11fb51fe63d294d881c7038c3fc49efa7fe53543a749ed8b422da24f5c9eb13da19044f756978abe153c9f656958e3e1e524bed093174125ee4bd83a512f95a4e03d818cad2315743c7847ead1f030c87145738ae620f2851c53521455a1685a90c9833e4322ae7c161031d3a7e74d8e091b7e3a8474f8c672b9e1afc16d52cda59a5a14b46c1d528af073c4de4a119422515c1ba83811361515ea2b89aead1737ec70682ef1c854346299871f0f4e4342b44c6fd29755a1e2868f6720c15a16966894903a22432b41c2ab008611c4091967ea5131aa494456818b6e00ac1d4567f814a03ca936c35120611fb603287ed24d937166e287c2a77302d49dc95aeacfb160c2c086a0a757008c9d5567ba9621d32b3cd49b14410cce2b98332acef14bc28e5675a7fe06b2b39c31f0a3959c664b810f17fd474614d869f23a21a6ab37c22d1ab559b62e382791e7d59ae13181070506028445ac8b5059d54b63d2952cacd31d843b1904523b5599e76896671ccd41063b087632082476ab33c3591bad54b624e952d234d52fe9ff94beaccb190454e5663a7ee198ab30c2d9149116f629785bd0e261d32a17d42f0b19597e1a09022acbb3d6c3b756558a12595484645bd8b7e16f4825565b8ac2153429790010eaa175c44f565982662812b2bce791381218e00780928cfb16bc30f85f110c619f27ebc0410ba60a247eb56558b7a1d52b29c5cb20b1571e2c192e32b8d594683f818eac9f17841ec54bf8f72172ca5f564d806a21eaae3c7610ec615642c18165069a14dc7a695cb2b8e183c2ec8bf6ac972ebc10f8e1cac9305b406d81ccac8f0a9c12954c5a98a0712b22c2a304a52c1e1458b06ac87040414882ceac7316dcb14c6af0c3e10e4326561f8aae13342a488a11f760ff422a56178bc60a947ed5275843258ca933c2292a8d498610c93bf2c65495e14392669f9f004c3514b118b5e1932587c4710dba545a586c115247127ce2e885b1044627ca585c22b1fb52c262c9922e960f17540fb4b058ffa3e8ca7d4aff9f7e02d257ac9e915cb49d43fe4a09850a495a4f4c28524c11896142862504921ff47d18fce920f241ca6a890700622c142ab84d1099a134c2a48b0d14122c2c5728adb16222c24b14823515ea20bc26b8b0f08ae10e44f4821905ea2bfc583831b05cd2c26b0f8adb89a21334a3c4a09899a3eec48383ff114258742ab854908aa09e47b44907ac3a2c1456d96391612241c0b99617161a2824112827915ca2c3c088923116160d3c3dc5231887248c2b0bd61d2c722c2456d96171609241eb0e963916122b6c58289072c2f17043a082372c762c447db87b9270a0084572825d04f22c2c57a8111161e10e43f2883390661f5405d4907ac3a2b6c5828b0d044a2b940888a0904ba09e458785af0d7e241c58583e5295610e4418888d1106163c2f949078aae1334269854911423eec01c845502a612dc25c8af5120e050c4a34a09961a2b6c28585011ed22c2c20983e51412585c9c18b112c862bd2504cb0b15ca2c142ab8549161e115c1378a08ac872b6c7b48b0b07ca133426b8a74ac730cf4b1c8af527d60bb4583564191965002b1fd4010516085c56e563d8a1e14040ca563b846e21eab1cc4cd09a6143c2808035032a054ab1bc34f02a558d62e58752ac67174ca5e505f8ab6417ab18c3db012d58be00280b0ac5b16ec370861aa8030a2ca00562b8d960f9c2fb5629899a134cb13c1852b6d49f61f2927cac4b156c2a481aeac4700f40838066ac43163c2f8561f8a1a14043a9561d8ab615240d953eb89a2134c1744dc58f9e02ca6d9d25d18a71fcc3ed80cc92330f8421a89190c2e254261ac25f18f1099e6298db3186a099c6244db384e209a46d64c5398a636cc1328e1e986f4fac61b82611b89586e9f58e10ac333ef49ff904aac2f170ca584aad894a12a45565349899a4d2283ec52320f958562bb914295572aac250849d12a92aae4a884a915551e4628b879108ed5806b008c911e2610dc78d559f87c2567a239c5810a1611cc2b1560f9d623b8c17c8f2cac0358047948435194158062198439192d57f61c893b3072d56e6a1f84c6a23f0f6c88f4f519ea20e42ad7c0230226019aad6c327055a528298dd31b1899559eab38e490d763932ab3c6ab0d62391aaafc13f229542261a79088aa230f941d554cb8a36544293ec027299548c60139230a0230f248084923804649f208ec11d124554ee395953aa9c71b24a7143038ad20c0a8afc01b22bd028613180a0a2eb09d48ba48f78ad223daaa3c2af2b71) (ReplayFast.packedGroup 6 0x5ec10a966597ce36340239208a46b0c7491a8d8ca877288411f812aa4d71c7ca4e85372d5e05941a68d791f1e53ca91ac219042e5c2c774509d872a49ac7684bf7ada62a524d6c1430a4a101a334ca1107223b421fcc9bd07f219a44d64a0f8e1e3bca334ca0f0a6e5ad21fcc9ad273e3b441ca8165166a2ce429b87231af25abc7a6834d213a3e3c1fc943b17ed190e33486431ddd40be38f94e92d652b564af84c31572125477149ad937a26b45998a83153a2a7c5308a0b0ae2469c77788a70e3e280c96885c518fe10c476d4ac1936e19044e04a3186fe2992321c64315aa28c456049ada59a26b4507923501f631fc7129665205e3b6c0158af4accb389463f8d2100522bd6334825d0cce171c6eb9227013e2bd477853f79f7e27a291ad2cd0a5e15d40d981b727ee20bc33192350b4e3d8a507ceef153e282eb328a828c87190c5078641141526b61cb89ad1da14bce31b8764a5474a8c4db4b07960e18d405492f28c87190c3248abeae2f1d6c9d84a2d8ce228b2924d24917ed5c561c19094ae275c4c322c6430c8a2a1ab89caa30c922a12b88ca79074a2a12b87d70f122a018c4a0570f80be01744eb4a1d8ce619c450e4a3f86fa0e0c51f570d86fa57ba87cc4b121f24d1a839c67b0912030c839570ba9aa2f9a97cd2f921295c261f38e1aae0f2ebc70d83e11c31285e11686ea8d3b0a6c06e8a170d395c1605e90aaa643133422093210a39450e0069142ae0707c418857018dba049ab7fc4391ddd5bf62e39226a287108c8a156fb80be01844ba560384de580a373c7a70dcd216e3af885a88fb319423e52898b5e4a22a88c5b32a21532e28794caad0310e4b40564987125922b2ac51b2ca9529602694a4a2bf004c8af56e38a625b8a340c4b10d015be6342867f0d160a6c2d54335869a0cd240cc37710314bae21692ea87f314d41fc55318b4254c28ffc39d23fd1b9e63286e6a1231e9c84855378b7654da42dc37910b5535e10994d6a76314949d855438bc2550a87cc5170e4e43e25bcc10116f15bde3578f088e4b1c949fa56ed871e41da4d4d6ed13515bd683496509f5f12ec7d7541f8b021cb4a0f56f388de1472b72c41b2dc959460b090352ca15bc683a9386acd30e7c1d09468a0ef59a483b56ef875e114ab76c4f70efd5bae1f98092add305bc1018336adcf0a6c25a8c649f5b18eca43854b1f5a4142a41c52f0e26520ab72c483212d5b4630996d0a84b41fca1256e3829e0eea58cc2a50d492b3e2668b1894732b3c51c56e1a9ca161ab6fc4932d1d5b763ee9044adb71a2c96952af8e4614bc1a592aeabdf19ecaf7922cadb313349fb8ffaadaf00e420856d588f20a6a368c6410da10fae291848307d5476614d91d8ada70e9476d49a98af626a2b68c089097a55b28cdc6130112466ab67d34329693e7619b94b11f3958d6390871d26853d1e28b86152c6a3d1a4adc49712b5119633d8464ad9b1424b65c51b0e99354e1a59154962707c4589937b1aa553ce7ce8336a4a7058c0378194a1fb04947ae807d23aa43d4a7943b1a4a6114c22a83b121f95b26916806d1171546e1c4951aad8f185c9e843638a7e0d8a1f7c5ed07dd494e330925287d30f2424183e88cb7123432d512784ae00340f44dbb871e449c8df829b1b75449e1c7912701da146c0e555c38a0e1424ae156c5a0fa389282accb720aa36b26dcc6a317fa36e2b61c34d053614dc3d3871f0b06184c3a088892122134417196c1802a057c50255c3ab861e52b5fc6c11c355ade2d096b6a08b1a6414d9044ab8f571c83756bda0b241bab5dc55b038956066838fc51c0916fe2df83f12b015ae6299874cad6f169434f4a3b891a28ea368c49d0da14c3685d80e9003d2b4e212863a958b14d4044930c956b127424b8ab494670f3c3524a318c8a04aa515ca3314622b143398a2a946728cc5694a318cf619c451856b58e3e5ace90f92d0abe31c64af85333a666130ab58c74f0e3a1c52820c5d70ea91ca68208728a96f52dc8374e8f85da3a3aa17c56b0eba0daca1756af869a1c8ca6056ad801a096ab55c4bb0cbe434c91086f09fe70e348208ff28cb7031c85f46558caa196ab1ac4b7011a561ab0cc5c12c69583e31a85e10d49553e02780f8a8d311fc14d51bd8cbe1ba2871c71f0f35428e54c87a5152d427e1bf819d0ebe427a699d60f1dc63ac417b93ff1a65427e1b5885a92f70224851497992f625e2815c2ad0f591dd63ad871902b60e1481588b9117622a440d876f0eea51a48de4ad1870e031c8714a3b8a56018c84f4a2f945e2b4433a8a3a945f19cc5175331a3e258649a7933088e7013c285856308e6553ab54c031105d5a9e4e8834112ed51764cd945d13295246a488a9493c727844f187a113b95a9667a8e1505ea37d2a9ac0dd096a04a2a90c531030a54820c5c18b2a695a8e10c963385122724b1951b9807e174c8dc55df9baa0a446574069804e01a250bc3a1142d56862a5854f01592ea65d482d2a59750046a34dd3845a374a83ed07d1bae09ac621507d84c2097c63f4dd38bba4fea65accb51b2e0a046a74cb584fe0a1c6f04c6b8fb6201a632c39f074211dc14d4c3f987e3194623826d18d53196138826b1c2130fe7038c6504de3a5a618c5052b412dae2b6907c960f26cc3514a17873e577c14d49c593922c1a4d9c68f0536))))) (q (q (q (ReplayFast.packedGroup 6 0x9bc419883122b6437c080888d1dc6027c667909d1bad48ce36b91b2a2b700ac08c843522b602ea86fc02b2a9a0ea284ec40b2d063ba49448ef095eb0e8c06583db18fe2f9c712811110663bbc57a96c50cce1a9ca76909d08212bd663f80cb07b638945f3811110663bbc01590df15ea3ba411285b324521f447a080b1199e001404f80671bae1f2c13a92371052497c7785229844a22043e2925f00ce588c778803f199e45746c64af598fe032c71283db17ce437c08888331dde00ac3708af4a1bf0f6c5f3811110663bbc01583a31dc6104421a80bb0fa21f347cc8fb5075216445578dd70cce427630b8876955f027c91782491b1a09f414185dd045a1eb46674833805609bc21c88332d01188601a81ac819742740658e2518fe188486f8031155e42e612e935498a7027493a804118a52abe01886a721723b8c37086d71dd23bc491487cd1f463ed440381152466333c0218aaf29e3048c0494aaf842608ac55782cea467171c43882911bae0b3c13a821303d148a62e8803100563d0466780430246024c109822b1b1a0a2c08a80b124660b3a85cc02b245242e43e887cd1f323ed4a788ee90b660f7c1d454f18daa541477892419bae027c4f450df8c4231fc01580cb1c4a199c6eb907d21be3b8c26380fb15e9437e04f802b023242e49fc87cd1dd23ed44a889e91de142e608c92290175188663f802b0196389403f8eef04de16dc21c90b91dc6437c35394f101f6048c05d8ccf035a1f443ea809d027e3e643dd924110de194c32685270c4153c63538eef0b6e3894137802b098253c466781011e821f543dd96291de21b6c343868f1dd22c2c5fb54f18062010c8f98239012518863108826a1bf42e47718c7f1dde10e42db8e2504de00ac06584c701f6048c05d8ccf0f9a1f547da87bb014258a46eb8ef112a23ba435f92191b1a08acb0b49518bae254285ccc7f1dde10e4712826f0056032c08c80bb0fa23e64b4083df29aa3ba24a8c2392171032e84e89511dc62f9c7128c7f01963bbc86f86a729db1b8436b8ee924d63bc286fcc7f1c4a2f9c4a880cb1dde3b8c0118111097e116c3338dd720fa027c05887cd1f6a1f5c4f48ef108e2333c01e82830199032e7718023022201fc13785b7087202ec3e887cd0faa3e643e287d70f7652a4b148ee91de21b6c25f845b08e2333c01e809d0196033413e8289051a363476882311d3208840e8892292a3437c4a85235800a56ba4a8ce2518fe2f9c4a892351dc6131c37086d70d4e3ba4778909d24d70894088923f1bae18bc01183e50b66497c8dc88831b1a1f24a668ccf04ea490a91ace2518fe0444935909c92af48d424e8956a4d70f84ace495198fe2f9c7128eef29e23b8c84e807f17ce49ac137802302220e8c21c85b712a202eca7687d51dd21eec36d96291de153c663f8e251dde044421b895107c242721b6c54b06d94fe61ef93f8a87702ec7d294fea7f310d42d99240a51716bc21c9548a4d7131c7718113086e48d64b084a312a148a621b84351dde568c76d51e5886e10e477190e787fe3b6a39cc7392a1542de2ee90b8a13b3ef476d4fdd949228840f889dc9ef30f6c2604d218bf22daa4fac47113e92b564ee8a9d05862882536ca83152a0e9453b478592922a7416489dc87f3232c7ee407f87f201fc56a8a6d01b61e1265dc23502492fde90c8d8c8f0b212c3c284bd025129b61fc8ad500fe212c536816d2a524cf4821881714422a8454188e914c22a341b98f910ebe19ec9168a951de222e42b68bfd1152375ca1d827b153e18f465d4acd8b324e12536c84b159a1e145368b35897a439a566c84b102e142428c8a210f0a29248f28acd13b92b5e2d9925e95ab38944a4811518fd17be44085ee959b082485b4aaf85163632536ca4914424a3c85b89dc94af53b477446439db65bfc63f432d8c6e403a03fc32d00fe190a51bc0db0251190e54e86431dc528d69148aaf09322ae2321d3f9150501fe1fc819f065a295c03f9649222a28d203fc32d097e0fe452b884b0536067c51b905b146a059c06d81b3024a190c03f801f147f0934ad04a37865a12fc2998a9f14165ad4777432d87f2067c196933d01ba14647bc847907f20cb442584b30f0b2a0c4748a771f224e245fb432d953a0cb43c246698932257a196c32d0cd203b444c94f1127b298452489952bd62a82334c32d033e19a40b681c5144246cc7788673154119a61c98ed10cd228fc510432d953a0cb43c2ca831dc612844a4432d8e3e131c59a94e9218a067c3c28a21065a433c8d99518865b070c26383cd033e333c0e29691065a24f251aca350d423bc4516ca370ce628b251bcacd0cea28da52bc4c31dc6295c55f896b09122b2251acac915ae1a84778867b1469295e2618ee312ca2b5249ecd8d05123892334ca6d14ae0dd451b43f98cd20fe2489c93d00c6244a4bbc8ff131a01844bb40c381864a2c05f80c71289030e48689b9018626aa334c669213a49ac84e89bd273e3b4471287231a420d2caf691550a1214bcb0292c89a43265439189dd246a3a64818817704420854b328d20a4d71c8cb578d7922824ffa84ed09d137919a633495bd28f52ce6b308a608cd326f438f8b35167219a493581ad2d6645641a595ed22aa14bc3ab8a8317ee29dab59ce2514c228844ee899506f63b4491a8e992062) (ReplayFast.packedGroup 6 0x84c10c82231b1a3a6402392ab24ce0c6cb334b378b8e00c413a923703d2333c1158bf6911b1f5c1d4888d166709746f5488d8c4a3b8c7128ef100fe10b45998dd718fe046404f888d13d12cce3eb83a90062529a446cb330ff918961d487d7006242e43eb85c7075201fc63f844b1db600ac712842d0c4a3bc436b862912a23ba42d9888d1bae027c05c90df0fa20f6c3f88b371b1a49d4667812322f12cde01880470456178c7ed8093055e12bc8e8488d8752189477889511dd21f5c2e3803100fe31fc2258edb0056389413a968303d2333c1158f4124c23632312c7d700fe31fc2258edb0056389421686251bae20c613a812a8c4b027c31247d78752389403f842d1dde2abc77486bf0b5e20c47718c7f04de04644468ef10fae363410c85d32432249c6678bfd1bad22362d79289287622340018b339f4602da3ebceef1c4a08ac6ad85e3199e3f6c1528dd722e61f5a418ceef155e3ba42d78e250d7e0ea403f842d18fe09bc4188b331de22cdc6c682190ba6249c6eb9683199e2fbe0809218966f011c11592ab1e9a4ad2599ceef00fe0ea45578c7f106238941378ee90d7e10b4944888d0f763e8c4048b331b1a086414582cc966700c403f842d008e08ac4b38093199e03ec04e80b690630ea4712883121cd2c4610c8fd695eb172c4d941e584ba0792557d4d50751259e02194f092a3102c4a849278c4609fc8c394fc91173f8c44547d78c46249c050458f830a48221d4ce2500fe10b45f3858f075209743eb8ee3023e31fc83e862f12ce3ba411283e7155e333c91b92431de2363414593aa955f008c04e8dc52999259e5f38e250b1e0ea412e87d71dc65a746c68967042e047c35c8961a8020a2c4e44877a85652a23ebc25d0b8e01fc216844b1db631fc83e8027022218bc43b8ef10dae48dc667803d013a02cc3e887cd1f321f5ca548ee915ea175c6c68289019a116c8e882a90d3d21de317807f18fe112c76d89611dd21b8482643a98b1e2f9c712807f085a0ea4771811f18fe008c05d87d1110221dc77482252c5524a61148d5a90ef01fc2c78e2517ce0ea463f8023085a3b8c08f80bb0fa21fc43e68fb510ee24a46eb8aaf0b262bd46c6803f042e09fc0fc4af58daa175c31485c72cde08b45f78f590d3e2ab615791d09253163c03f8e2517ce0ea463f8023085a3b8c08f80bb0fa21fc43e68fb510ee1b548ba487798fe2f9c7128ef1280236349208ef11c4a2f9c771811f04ea582c66781272862117c49443a980fe10b42258edb18fe009c08880bb0fa21f347d187f11f323ed440394a91dd20ea46c6803f042e50047788af51bae2abc13f859303f10ea663f844b1db610b42ee822d2c5a0f6c1d48591155e21dc6eb458f97ce389403f842d1dde31fc011826f022202ec3e887cd0faa3e8c44087f11f6a1eec4038b111bae2ab477184530d8a163c5998ee90b5e08949324b3398fe09bc011807f085a044405d87d50f761f343e888810fe23e8c4038fb51622375c5568ee31666363410b9602966708b43dc4b1184de188c5578ee90d7e2c42556c42d04de2ab47788af51dd21afc2d782252c412bd608886db0bae27d46678af51b1a085c14482ca95eb175c2e08401045a3d6430d4aadaa02500494485b70b6a36347748edb1de608b401c934e92cf543477849618d6a49aa4abc5b72a890ff61fe8fbc92a31b6c4a84667a41a47e2313c0270b66588c8db925e8bdf255c1d5c49f15590d6e4b38960819709fc2e985f3105253f203fcc7f01960f6c1ad8edb075601fc1ff803324223b8c77494a71bae027c71281190d96189cb62923b1de216c41678805100222047da82490b22164c2f945b1850609fc6678d8d0456356a03fc35b1db60eac01c8e25294e41f463f80cb07560d6c76d85c50072529c6eb809f17ce389431381111aee008c1ce83db00fe3b8c1fe8ee901621f443e2922900ce16c401d8ef30eae3eaa03fc3ab17ce0d6c76d80391c4a189c63f811101960f6c2f7807f11063ba436585f68c4f084c417407f97ce31fc712811106b63b6c01c80230756032c1ed807f0bde201c31387d10f8a56bc01f882f045a3632313c0bb0162127404d809f059e375c13e8f7a8bdf008c7d187c9246a02c21d5c35b1db6032c63f8eef07560ffc90891e51dc63ba435e8e250de204644b0808b0f710eae777835b1db60e7406583db18fe2f9c01180390b9a22846bb8e25022209bc1d58ccf0bde3b8c1fe8ee9044a1afc2d791b91b1a01347d59329014a09ec7b445ef97ce31fc065835b1db63bbc712826f0756333c08885cd007235dc4508023073a0f6c21b80bb0fa21f140f58f69042609ecad780a500764ca47d5443184ba3da21d5c35b1db6173401c8c7f0046032c1ed95d30fa21f14a66821303d50d6e0658c7f15ea00c471288311dde42e40658af507b631fc71288311dde199c2058ee90b66120403f909d1bae027c1ad8ccf024648cc77886b50ba227a42f787fa86b716cc04f90df086215a40158b33166e3d0414187d10f9a1fc47cc8fb524ea0eac12489e92316363487686271de208ac2f18fdb10d20abc42e835b1da142762e3862f04ea19aa333ce2518fe3b8c08c909d04ba5b1495686671dd21bbc9fc9237013a333a84ec435023200ac8ad80bb0b2216cc3e68ee91f6a54145578dd690630f6c8f285b72d02)) (q (ReplayFast.packedGroup 6 0x12cc81087549d232a149068fbd14f22a5c74883a50446088476b8767203d333e133807f01762424ace863524d60aa415586990d2e474426195051296333c5518e990ece172c770526b83c245de3c2949b22ee0b0c1628914a2ef277c4ffc2c112950786133871f0c6a27fc15486990d2e1e548e8854d03be17040f085cb0b7a09643a780192c6e4e624ffc9ff0d861b344bf8edf0bae08b44fa8d8719960a24b3c49ff93fe1c7c8bb8087047208d43aa850917fa205c99c5177acca27fe4ff8266a2e7373c13f8d8293ff45dc4a588eb0e3e58b44ff82a9055641dc778859b1f9f08d493549ffa2ee252c4ff823517fa3bc24ffd62d22ee1c7c3aa874f1ca614cc29794e913fe252c921917300623f3c048562da2ee186411c8fbd098e252c9219172a2ef1b0c366897f22ee3b7aad1d16b0f295676484945f00fd541636186cd1dbd25fe36186c91dc9242605d807f121225fc13394310c731a342bb95050c723da422b55058d160a6c342868d0b0615dca82497f92fe50c2a7cc6350d4a461e2cb938522bf457c12d497f8c2a1bc413384b70976461c155897f271f3da4ab5497f8c2a07740ef89b312fe08d43a78711078655aa8c3c4ad0c6a12ec30a86a517fa24cc11a897f9de25592499d1570e9d24b649989310f4224b2485d34f21a1242648480bb12fe1a34133863512161bc48c384bd271e00c40d693ff0e9e0614ace538f8176099c4bf8909121659948c3d20b2cea4342485c2670db64e3c48586131f7a2ff4a6a8ef1230d242e345829b0c0e1ca43a094f928320064a7749098176099c4bf86150de21a14345829b293a1a34353890901f612f47de8bfd121600c40388b0b046a36d40d68f9104ba4664b19961b14da4a8c0e8922b131a0e944c7490b8176099cb3289098176099c4bf8615293a1c7c5fe920b21a240c42e593bd2df21c4445091c3102e4b32482c90b12121e84482516b85524e92654c6150c0e462a4bfc07f04ce02ec8b586f112fe4f44ad187b909622c64299962d2aca32a44f1562d8c6a0aacb4194eb0d49568e29984b126ce56bc31a95651de208d46da903103be41829b3c635055659fcb1686a502d64d9c2c285df088222824bfc07f017645ac37882670d4e3ef44bf920d2b4603ec25a922916322ff4b408ed718e609bcb19569d9d8a3b2c21c8c70ad0348cc1d29490ac6758cc76a55a3a41a45acad1562d85564212ad1cfbd0de248a426091f32c5925fe03f8fbd017645ac37882670d4e19bcad184b524522c644bf82352ccb2ff40925661a4665244ac49649951a58a654987a1152125fead780fb090208ec02b807102463e440d69233292204fc1d2897f2c5258ce66292191b01568e8b586f1098247ccab2810b2b4558b691994912aca0e94b15cc73020233128b5c6db0c2a181c309920d077a48a49c7916aa927524c4dc516baaca5244919849b22d558a61d295891dae19245485623a77a1d32ac9c5852b2558860959565057a3d62b0dd0f5102d073687a81ccac2f27740e989a6aacb55944a655df8bbe1a92ad7d1c911d154160ef9504ab470454607559d812a004c12d54f98d160a6ca7c8728aa931a2c14d86850d1a160ca82d6f920b213449d24459aa761162a5cc68b05361a1433f85832df241d482c84d1297132a6a8281011951541663b8219185532a66648219195132bea828caf04fe32a2a82c2832c3553fe5ba82831749490e08f811118e9222e4458bdd021a2dd258cc6350bc62c62887c34b221d02ee03f80bb24854ae601892b8a9e3072419b47d7887210dc70c83fd1c3502ee374943b0fae02ec03f54c7801e3e3205dc6ed0dd20ff470c8e1f1892099c21c92292a4e54642d383a1298e2cda05bc8030f9e000e05b8003017553b63918350a91f41bc2b09188a8d33abca2f51db8ec641648ed820504020e42a1dc61528631ee4ab5481982b62062a15d0d7248d4eae86b808ea51341bc38f876124d5019e0118066a50731ec1458c2a8faf1f5c03f86e9248549ae3aa874f0a5e51e2932c38b25b14986282850724b317a48b240ef814a03ba921d45f248356f48375235a70a4e62919d48f14ed48a65438a890f422a0a906c52f23cb15d499847d78fae59340d647d780fe17043eb86150c0623ac8dbd6bd28bd462e9c281ac9b17362c6c084d719c1461e8c38b6517c22f6c21c8942a30f24544a182211d2145e65b28119000d45ce5b28be117b610e4542426784f6099c09550e7822231e2850c1a102a53abe3a7906f0e3e1d84757504d8126025c29b8cde9fc71fc45bb4fd7844a085c6c24fab823621d27bdc5af007e569243acba517c62e5413f82cd100a20043f88fb510e93d669418a249de73bcc5ef82211d293bce1128223178d3bc608d90a08e7317743a587389d33252c542849f1539375eaef8285050633326e2c2a10461333e76f810d19952fde0908ede96ef0a2c92c4b37873e51a2557c3db0781189e1f2862681df0a8c077488d88663862445c11f020e331a3ebc6c30d6e3baa312c107059d16c6311826916ed0ea6445864c819b00f408480cc80ff38941d487d70c4a3b8c44680310b8e2abc77486cb00fe09740f482130456363463f907d023248dcb198cce80ff38943128ee3155e3ba4365888d0fae0ea403f842d18fe046459b8dd70b62027c05b87cd1f463ed4403882b059e) (q (ReplayFast.packedGroup 6 0x272662489c918554ece08d8b64a2cb171c79f81ac8f2311dc3c883d322c94ebe53b84831519496683a9258a757170ca8f5367805e4eaa98cc043254a32bcb3c52b39aaa36b414b8e20a0ab25243d2894c9fb317047ec92b29baf375c82a4ef39de638747038227175d01a65d78cb71c3201a470e5179a9fe2eba445c88b22f22eba97dc22d081600c499a528386fa2a827ecc5dd24fe014c7ec526ba4fe4acc00994af28bd490e92395fa8ca71bc4b4186e88c9f193c2c8865293934a0c4e48b65280231ea8afd15f175d45e68bc8e1aa41b0f6c2634aed8bae11c457651c7820e492a04ac095116f011445b4fe985123fa493a4caf995e57128c3c031269d457e0878c4897bf592c10c821717bd086e98c907e820b041410b8215178d04165d7821b1c0d019e01f806681ff03fc607810516c9453e29785331f75223e2a6888ea227153488950d18bae2bb2812c54f229d242e2c18031121641327e7cfcf13bd28ce299956d204a28ca7ecc0511fb14006a4c8a489f9f27743d289e09f9715dc9ed4f23a7fe1d3a766c533012d3a662e087b09b9715dc6a3d3270d45333e97487149953564c7e54aab894e2aaa5bad1012b0d21de1f28876962f16149664b159b764b32583cee710e233221fdc3fb17c522364468ed507ce2f6a4bfc09f21bd22361ef83e117bd220e24d849f13cd1f5e2c5891c81ff03fc0878b748f571d3c80381ac8f3356f49d946918e3e41bc3a791010bd2594a31cc53706a10fee5d2887116e90a76266967683170a740c58d890526375214ecdcb1d9a0a5c6bf41e1ab7e160c96c87990a0e4dea0c5c29d0532351a097c47f25fe130205dc2a920ed0096097802500fe02ec0f08e1f0c72387435d945f0e3e1a5c34c86930316312413383fb055215dc3ca897f23a1062e70e8e1f0b5e1aec0c54685842638741ed85330bee1d5443e8229046a232c6aa8867175d18e6097802500fe02ec2e0945f2002099a097c025017601fc34681e11c3e04bc31c8c4928622c1a31cce1f1c3a16bc353818b84fa084c8e38266825f387c36d861525f6386c3dc888c804b009403f80bb03c2387ca2f871f025e062c70e86bb1892099c31a83fb0aee18e4299868527b6461c57646398e9a4ffc8af43fb87f62a120c5c07f01760784012945f0e3e062a12ac69122a64b6c475412f80fe02ec0f0802528be1c7c70f82131892099c31a818b1c3a1aec2d7812f085a15dc31c80fb27b60954576825d0b9e000c2f888810fa118e670e86351892084c38f86390d0b15dca1f8fbb0a5e1d34272915e825f38742d786bb042604bc07d8a85087210dc70c8e1b1f7a48f41ed9057175e100401191b91aa904be70e86bb0e3e04bc31cc3db0a6617dc3aa874d11064ef43e48baf299a2ff465b418b84ce312470f8b170bae1704576818b0fae12b65428a870f4a2a0a0c5c5771e46333a097c12f098e5afa097c4c71d32386a012c4ad286212b403f80bb03c232a41338c49004a1c7c342868b0de2387458a8e1f162e18e407d84bd17fa1ee49068cb71c3202741cd843900564a2c0598baf0f9a3f6c0188d55035a075c02093ff0f561d3c097818b02a518e605d81e11c3e38742d7920b17fa0f6c868890b196e0b7401c809d04ba386421c90de895b01fc05d81e11952099c0128639042601fc05d81e11952099c62480250d0a387c70e85af0d4e12b407d96c717fa3ef465b8e19013a10e4015806901662ebc3e88b0b1102355467bc5d30be112b603f80bb03c232a41338c49004a1c7c5fe920b196e4344818809d277a49ac921402584ce31243788e1f004a2c1c25694f8960f48a41fdc4390f723862012c2670c6a312470f8e1d0b5e1bc43538b15162e084c0128577095a1a942cb85a10b9e177c2f8887f105a0fec2218b0687f7312470e8e1f1c3252ac7e78bae804b084c70f8e1d0b5e1bc43539229087238647de923d07f60f6c9e884b1004a2ebc9b38d55004632dc07e91b8804b1a9c1098e1d07b617dc44187c922b2178c115822904222ebc7039155220600ec3ab802519ed4beea1d9228a4d703f45d74df79c0e35541858df6a487078470f8e1d0b5e02ec90583db2a8a38642e688a10aea55228e3c2a50556355465b80412b4945e60848cb6a2ef4d3cb56827aa0031a6414d82a922d13fd62eb8ff49d231c44800490987ca20ca163d24322f1078605d807f121207842bb92fb04ce517c38f82c705523a42163c577058e4f6c133863504aa2bb42cb915f270a0b1ca2f871f0b06099c97d81df03ba333c57685d7126608d48c481ad2c3a0494810d4a31ec53bc62d085df2af10b1e2bb82671e460b1c154945f0e3e3a4683b879512ff173488942c784ce59f431a85771e46517c8bb82c70e3e077c667869f17fa175c499823512fe3bc44a54ccf8aee1a548a9905909a2568a163c12b199e0b1c9d74ccf929650d451149ff93be27fca7341e1ab3a242405d807f199e3a440f082670d320a6c38f82a505521e5483b85c10b961d343a785090a6e4e6437a833b06a13a460f08ad5293640847488266a0431e9416189e09d23078456a949b0e3e277c5518e9117fa04a280fd34f0e9d3a4656a8a850ad218d4748901f0d3e12fc2eb85e10a661d349de91c7269d407e54284b308e248347de8a79152e0e94662828d05125a74aa38d809d23120431a8e910a66) (ReplayFast.packedGroup 6 0x1b5c8b786290b8e5be483a84d112160094082825504ae02dc36b916f0b8e0c2c0e082350c5241d436a8d888cc7122424f8a8c8617009408282550dae272418582568383009408282550daa2f7c36b82c7016e095c346866317fa24ac8b987d7004a041412a86d704ae1a3405b866317fa0b1c49591730382041412a80250dae02dc36a8f69082222342c5895483831b5c8b785c70e521a3434580f5038253940ee949d1f2e06b2331c257020a095401286d7058e0c2e05b868d061624ac6638cae861709d4657892a816f198c05b96a9004902de07d80250cc6022c03e823526aa041401282550daa171c32f8fbd04ea097412b96f90dae45bc314907504261a2c353913d22aa45942849605066e0c2c8b980b71bee331452140b7a7b602da185c025020a095412b868d0dae0c2c50d940d14410c2e6c18e931cc60c2c509466384aa009408286d70259113636b812884ab095463e4445a0aa252a12ac2570e3e11142268a0d0d8e09544a582c7046a362212ac44d141a00940828257088a1a5c31485c70cca198c0ee82550d3e303c49942558e3e1a5412a841f20ae4594b0a4a0d941a0414012950d04ba18a47bf842d0c32095c22286972cf211341099175047208dc1638fab1295283612b8025020a175c31484450d2e1a7c11c939a8d2f1a6434b444d888a095c01281050c5211c414d86970d3e165c2eb93710cca1134499871f0b060774b0e81ad204206ca34bc69705663b52222c025020a18a45068025231600940828629088a2724817894b0d8e3dfc12b8dd50b761864a9b871f04725bb411b81dd1d22544c9669591031a058c8599026a05f04a4222c025020a18a45068445004a095c817866122fe462eb3c8275195d45fe22282570e3e041434c80bb056a13141c795332599111601281050c5228340128105024a45fc330844d095e111414d918b2cf2372c657518b84ae160c0828697208a416426891d70ac545fe01296fd020902ee34c829b01752ac65588ab7157e120c5645173a2e6386a884c03102593eae12b871f020a0094a9b8fab1d2235546d68baf1892386c7dd809f004600fcb8393b89f571b348b94c398b061e3c9d240b7987202dc16a4f3f8b8e198a76ec71f2d713b5631485c723a13b4e1c984169bd704e41714d898eaa394c018853322112f760e592cc95533b745ee83e51da51b1e55486cd0d8e387263ecc7d00492aa670d86c91db928d65548a348067025c9b185330066103212bc25728bd303e11a812c9393303c4e48faa9a3b00c40f54d1b84c231d25c0cdd104c231da12bc025020a1b5c36a82571702347432f95af1eb248a468d804304ea1a14b1a823520621d547de852f198a5a046c0827f1b9902be05791ae987330ac13f8c389703095c05e8025020a1b5c36a82b30d1e0a6c68e865d0cbe48a46c48057008600c434289b32c6a08d48b2914120620f14a48923322122e041f580db292536260128d1d0cbe48a432e81050d1e0a6c36b86d50cde2f7c4f181dd04760d3c4d9963522ca0f14a48841128ba050cb304d1d804a37ac08280251a371b5c163812d2ac933862bb93a8998b36246244b819d8e31c421a8ec4920b2f6c76a83e71da5095e01281050dae1b543148dd50b8e095c13a865f195e48a48308f591366459445089050a6640c4b118410920b45fcb408cc484af00940828629120a3d646578257001a4d52482c0251bd6041401286d50c521b5c6ea85c720c226cc8b2949104fa19ac2168bdf13c645047b48f3f01fe4604482814319c234745c0927d1a3545fea4892332d024bac70c8c731b023b54b158c52a2cb14bc388874ca2bf067c1ca4dd5873e0e84b6a4c0f9baa303a7ebc6e102513eae65b81031c353756624810d18e9041608280251b1709d4663d4a7001a3ee2358d15f0d624eca63dc01322fd319600782e28b1f00bc2c7922521ae0054024829d0aaa3e5a4e4c1190202331a358c11522bd1a464e486b0820b00942e381050d22517c98c94d5166f1c7c3d582351d5d1eae01892428d23041401880250b8e1eac38f8b372dce549c9308691046a57ea59bd06f0aba1c7cadf8031121608e411a949d0d2255ec8848b368f5704140128d8b0f56048c43ad4d50ddd1eae02195af0062062c34282350f5658d4818914122111eae0188043031608d43d546858062171c0f492472c6a57ea0c5c6150c26024a082c025020a171ca2f906f0ac21c7c8c492d0820b49040c58d8b004a04145ef8c6518f6097411d834b0d0a03ec43a8f5901b60e520c5c2b703163d62342cc7b04ba04145ef86a70d0a3d646ea92b28d0b362c0128c7b020a2f7c632865f04760d2c377827d056e1a1426080ed07291a160128c7b2b5e58d412e810517be319435386851bab3eacab24d8b995e0ae47ac4c7ba2ca0092632c5c713c648d48374105804a171c30a86e10c2617ec63296bd13c648cc08293850e821d2c900865f24523ef4b8384ed29225a046c5821717b521d695989c910e92f7e5ef8c7b1aa9362670c84351c351ac671086b11c39272635b86c91dcd21d663d8875139131ee5ef8d8890e331ec61c8871181d36267eb8b9490eb0b5443a88050fe24b2c6c48dd51dce09fc4334c7d8b8e462a60ecc1d18e6135c63e52cba47e4b2a082c105172a35bc1108d54858f0b1c5d78c490226386a9edc58b275d)))) (q (q (ReplayFast.packedGroup 6 0x331e0e9893a998b1e9c90194b6995f14bc3a64c7d871a3dda52ac17d20ca1632529c1d5129929465288a552dca294a63dca9f1382074c4a64c4bab4206ba607c4a5093e29c2459c38d116530361c79119208d2fa69828a94914715c48c8483798ae228c728456d874a15b441b4bdf833a406a5c0c2c5143d2de61d2898c87f7148c1fd48358ae220d25bacb7916dd2d9e5fa8b6f0872301a451c4391c751dde3bb901d10e520de1e488a2906b0e94291870f231e136221fc43f116114e63918165069a0cda230c835106e210c2fc84610a72137256ec19f15ba205a59bc235256a0cda583c24d262924b64968a8095bb06bc0b395b6955b067c556801721d52ab60cf90eb18f6002c021961a955351f44cc4a31933628361a08a4e940f26248538986925b1d7cb864921a1ea410a48bc9172a96550248bc11b021604545ad490b86fe0df44d54905814a0a8c785488d911a045408d8b6691e7269c93989d2911b312c0878bb08d631ac408a811b16c5222e53295eb149921deaf58a46908326241bc89868d231a449508a4e8e731ce455343c5878a253a3ebc80705950f161e2890c8f3304545b1473994622702363d3ad27611a4694e86908d632eb40878c468d2349c44d7443f908210fa342d1a7150117c60b6930d0389179e0b683928bcb405c8b644e9914e45b222cd305029a281a226c0db02490c861909672876b0ed487c443d82322eb21fdc56d08790f161bf893a861704745da811716c10bf6086811916b508ce0898c0c84231d6c1c395ee840f26e44e1867b1355080624e894280ff009403f412f95ba07e205bc49f122d00960128c7c80d31cac9fe4025816e08ac05b8229040e1854012812f0d624a24ab24025825e081c30a8069016e00948ae8f4b058e2dd4af68941229e062e4468aa8825f009405b8069040e185413a93ab0d4e04bc109804d01f6080437796e7097612f47de818b04660bf4335852f0b3e57b4108427584ea582a17ed3ab046619ac2cf830b055b5a049144233a756185475786c6840302dc03482010049081e05b822b025e02dc034804d004a081c1a58f4b0422165c2f2945f291e4b42103c2070d621112103c0b7045a517c4998025016e01a4100869111d60c2a100d15d025904be05b822b016e01a415882ad2a3204bc3589564825f02dc03482ad0562546406f829b01f60a8c109804d025e1a44a2f86ef097612f49148fbd03163e44b40418b8fae3862097c1fd1ba501a605b8069031604bc7ed85e5008e49fc3d5412f80d208ac05b406981fe080405b802500d2062c09782071256375c3cc82fc840f03fc496844d1bad080605b818b025e4a440348025040e1b547a685f109d24b32097c2332cd203fc0c58069016e00941fd906f0aba18ac3b0860f088a24ac3778dd7296e096c32e865f04024d0c009800d19a6179c9c9812f09820f1476e84e527310fee11980ff031601a4012892d1bae09d49ac423381fe062c03480b7004a18a4222892b0d4e1b542f8823308b2171c7b4866b085a0fea119c0ff00d211142f8871f004a1b5c6ea86d5016e178c314934322ca009403484450cbe37540c5892b016e08a413a88a110e208cc479913b128117c601286d71baa1b5405b85e30c52062c0348a33246617c4b108baf2e1238722f8d233004a197cb1a934324524594b4093c312090fee8bc8233042621dc479423384663872100c65d0cae476cb78418b831601a405b802504020fec02385f12cd21a1439c4871a75641848184739816e062c10083fb28be011c38f87aa8be3011c9558f4d25710fee0c5820107f6081c3778069016e00942e385f1246a51ea2f8c0ff12423bcc90085c7270a197c13a87b905760c748af8be9036a152c0974201816e08ac07f8025016e08041fd96690b8e5af4034956487f7081c03480250dae1a344459564840f01a407f84448317081c05b806907f6011c018818a87f701a410380250dc2222c36a96692a4e559212bc35b12d5081e01280b70bba16ec1039669236d081e2dd862904ad07860e08a8280d301a40129201004a02dc03483fb2cd207847eb9635024a011c3d541e187f601a405b82072cf2375ca2f81e10be20c7417e45f1816e49ac01293ab28d1081e1fd8069016e0094a2f85f10b8e4994adf85832cd25af439c8207166e04922f8c025016e0feca2f966900d23f3c185871f040e17743d58ef28307011c29b8182889b18bc13a85c7224d0fee034802507f61b5cb54812687f702dc03480250c52171cb7e83fb04af095ca2f43fb8bc61a7c7ed945a83834ebc24b848514e501a605b822b004a070422683fb02561a9c10980fb024e460437084bd1f7a171c7c580691bae2e043eb8ba90b6617dc2f883e50ba22f8a3ebc7d718e50fee05b822b07f51b1e32f92292c6a5734b4043fb8382009422680b70cbe097413a86a7042603ec093822d097a3ef403482d5100a200444087c51f6a21c41fd86c70fae16cc1f2925f299a33323ebced9247e3732363cb071ba11a5e0139510889b07042268024846733241418dd0838302dc0e082332cd2517c05b802527560c2c2ee8eae86174eacb5e4233a8be02dc01281c10bc618a49d5922704ae1a7c257841f024e11e4119910084af178c34c8aac84ab141428b921e838308bc09241058456049205bc1c1016e095412b8025020a) (q (ReplayFast.packedGroup 6 0x95e12b88cf92ca233c248849512bd233e4b2895d09522ae21adcac906b6127c55d48cda0d228e2463c02f2839231688b845290f300448d547178e3e1c8c1c946d18022212c81a93288ccf4c5c9fa45a98e1e0c0a2d3d305128d168e38295e686e309741b8459d82c61cbc39f8cdf0329133e38c9288889f165c8f743a18022035485a801f063241a21cfc54d089d0e76008917a8537461c3a942999e163b4200ec6670da1006e6db8e55053238c200bc7172d8900462678955073e0a6c1ce80110b4e16a400e801b0b46167400b88eb11d2236c96d83a1118a483c56288e311ae452c09f913927bd0e861cf88eb0742133c4aa88db11d20d9c29488d52a5a23b234ec83717362a021d0c3a1099e25541cf88eb11b6190447643a1899e06b409f829b074223a434e88d709664bbc82992a68d3b133c4aa88db11ee168c2d4859d0b4e0e7c47592db11d23f348a5886b11c622a446e88ec873f231c1cf829b099e21e4976869d25ba23a2463c8e911de0e7c14d84cf10f22334976869d096a16041ce8955118a4b8c9078399119e236c96b84971dea0e0446348ef899e584446b48c38a4e47da267c8c3099e231246ec39d25fa1c143b7875d11a9230e46e88c28e2f41f4a268c56899f133c89488c6899f0e74907853705361604267839f02c2488c98c90430a3a23341b988c30e2e23bc47491c911c623b42b785211e5e176c252849f11d6235c8c188da84f709ec09553198022007451c88989aaf36bc6ab829519714a3652f8a59074a296a50aca15251a26c2986c13f2bcd4bae0db956e9f3f15d444f8f9ea46b14842b392348bcb179485351bba37e28e486750ffaaae46ea1b1c2d9068241e44108843207a0c441af84f9052e11a42a083629e0325ac0924d959b2a2fac10f8f009ed70674a924f2f8ad64cea1d9d0ff07652fe61db8f6b17f13c9e4258f9099ef3c9c790440387e6100c28e421d843a33da726ca61272e26f2724c14d23751cb639685a126fe0cda4d2cf310d5e3cca359c6b31c7a391c3568e488d67269435e86b31c9926964d28e3e9e433c8435c86c51e5d3c9e35a86cb1e4d415e35b86c31e5d078682b81e0a5a309c472852b98a624ae27b4cf6927c54b2e1348db6a0973da482552b9829e4f1a959ce9323114aae25a80d302513ade6bd8e15042e08645ea94d51d6d4926391816524925774b5752a18bc6356c7ed8124a3b314a490d4a3f947e4c9a367c4870efa19c444a86cea2bb003c00e813729e125ae06f91d891e323c48ae4955873a413c14d46698116500a2f7c3ab0bde2554334896aa0831c848204aab8a621ee48f8934f2b550eae1d58aaa956f025c5e64aab95562adc24d8abe92fb441c33982c512f94a763ae94dca523029c9a45289870641ca93ed5d509b549e616286730da149ce3fc89468bb712a42ed5271928e04fca38526ba1da490e43585f92bf12dd69e5810796ea041c0888c14a48307c43208d5ca46b1904b2e91f8a44b168430187212a5d480e17294d10dfe1d428e7c60328e546e6b588754a36f01d4aed51af8e1e57228c8ce910e265b3a731ce63114d463e252921ca31712dcb77517f8e9e461c5c946778a6619da8bcc53718521d3c3a89173a9aa44ca8b7c5050a3206528b2c5690ace2a0252ac56b0a522952733c2d906d6399a8afd5bd2d29451e3ae9146a2bb15dc25c94f6a28f0dac9d84c6598ca473a774cf0b1dd120663af8719103144fe09f965ea27739cc1ab8de0941f0dac50751279b3a087c79251199c622fb40888c8ca1f3149426e4fc1a39600d4a3a4f8d82b60e147e0907a83273e3c7c68863032542f61378e1a962718a434d4863802a218a160c2c1162542ce0c2812c98534ffc8c3818c8cf330a4106415d8cf205721f7c06107dd176e33985da96bf54cc5af91468a87125c90e43e9ab12150c1f45065897e04b282bd43d28894156543914b14f506960d29650840312a4100502f89262a3a7bfc73521793d7e8768f5f232d390601893de934b1aa472049a18b0a4a3cb5d937a834b05842c281a520d2071417280dd0b421bfc7bf484fa99204923dbd1bf14711ece9bb85628cef1c8442743cb868a01745bf4333899a0cca0aec6770f6e05741e587b2933f267c24e89a4933f2684248899ea043184c9e8501d8f42293a80dc49713191df6243877c9fb308b47ec4fe984323fa261cc2a9187124ce301893298a704046294f478a1a3d1a33ec5d10cf915b6241856c956328d45584aab81f62aaa576c2ab15d9189e01195d282df0894313405582de015280bc26f2c713f5e93294ae9f5b1c748b24fab84564ae2748c71d1d213e2e28a94ca9ecb17ecb6149198b323eb2089c1131231154e2a9965a8e631cc47b24f7f89a65b027a5c21f23713d1e280967a9c4b144cb43467d8d5219f2614c7212a612d7e1a78f4685c316a417044738a2211ca56ccb5f185128e6076829b227d269624289a48da31e943684025804a3892517ca2f14722b62785c79d00493bce28d953d0f293b5624b89408917122c53f4e938cbe12ec8124a53897a294c9f34e63a05a56126fbc4b526a537561b98ac69ba307444e14dcd85661baa6c4c49308c9294e25e960c93030de41be89808bcf205c2f390ce92d3294c4cc4931926203b44b44d8383aa24d2669c537202933366808e3709ae393a664c52124f1) (ReplayFast.packedGroup 6 0x33c06a84bb003e00e48698cfd08a520d676980dd01b6033c25d86152be61bac3d388350d4a178439089250aae41742188452a0bb434c0ee914f23ed20d606780d50c6618c441a4ed38cbe12ec88490b8906b16148da801f007211423c1c5b307ca3d2a37bc36715062a5454f8aa1106a29da305cc63184e0bd465245df9a0e381417a8e5681570dc40088575033e06bc36881c310963b44a9a84212192484c284851b02da177c05580ad0b0a4d2425e824d1da609dc09287890f1e482430586e8815712f405581252412326411c92b5227a1d541c986dd0571177e0088575033e06bc36881c3025110860cf884b097615dc87284211da2108c9ea4421833e439487a84bb2a6a16148cc93dd025a036c0178d3d02a6431c269878308a61bdc91084210dd61bc43c686a50b2e177c20183c2a09f1c640ac905d11092166548870f15151e0e1b8865e88bb2a1c54f845d0976450c95f445d950e413c54f92bf0aee12ec4fb845d027e06bc2af93d488bb27042bc8aa71522293454c8719070a056c2648521232e21342fc902d10b221ac3c1845d21d9450e4fb857702ca3d3c1a68d79210601bc8a18c5ea09f2a1c9568431209d3f5629796d8933f0a7486b4903920603744cf4f7189a6539423791f6960f067c7b88899072603840738c5f1135097612e8fd48ccb09743324ac584ba2b12095cb07025513be12e84ee947f28fc09552b3a56604aa8bbd17702550ec61d8812a9ed309747b4504b84ba412a8c8d19102553f067e0812a909f213c0954cc584ba3312749ce93025546f68de812aa35746ac095530f84ba5a6a977d6ab02554bb612e946c9b6b09746da52eb84ba591a971c25d2c893ee612e8fb8a2f745ec09552dd84ba50127dbc25d1f6d434e869812a85bb097416e52db84ba54ea956d3d302554926a6f812a84a709741295237a99204aa802c25d200920e612e8838a403513c09550ada85204aa839c25d2705413612e9358a00f09749564f9384ba48da67ec25d2401333612e9006997709747c946598cb204aa13cc279025507760ee812a83db09740f6427784ee04aa139c2730255093e127812a849b0934095425184a204aa0f3c25d03cd07a612e81e88caf195c095465f8cbe04aa335c25d0cd5096612e82588cc3198409541df83be04aa32ec65d0255078e0f1812a993f05b49e449a9a05a26a264cccbb06a12a3e0b29597069a35e4841924893ff0b94a6890ac93172a7429b897503a6252c4c58575216a2c6c22c498b8f3a25d454e8aa30ad62a5c38789ff1af2262a4ffc13f253a298a4c5ca4b1ed6298a199cb9b066525d64df853702c216144c589ff207e1cdc3d4955112e927fe54e89bf11321e7409f814b028a053467791f5152e252c547849321da21ac2fc95f91545262e86587a892eb22640b0819f202a06bc0c7873f069e15242bb851d12ea3d0c0d2497593fe25d4018904c92eb0f341fb94e504ae390c67e82e305ea37ea244c48920e613e4b4748fd84da3262030c8fd12ea01844c54c1d983a3334135826d191e327c26b8c22999b3334138931a983b4c3c60e826f1a3e3b5c26b8eeca5af3c2c77752bd8c6a16aa19cc72303920ce2953c75b0ebe29aa008c0112d094a2600892ea9f3f00447cf4f2780223c9a1d8c011076146460089190a4fb00449a2526180225bd28fac01123e9496600893b6834b00440d24a538022294a2f8c0110be10ed600883b4a447004492c4871802221c23c8c0110f2132a60088ca89da7004476951db8022476a90ac01124c147f600891fca40f0044a7851f78022564a8f7c0112c35073600881cca3af0044b5e51d580225bb28e4c011284946ae0089634a1fb004487e51838022506232ac0110ca93fce0088ff2a0c300448304e2580223892394c0110e5141de00890768aa700442a9473180221cc28bdc011268545a600891d4a2c70044ae55153802245a28a4c01122c544d60089572a25b00448a45129802255fa88bc01129e943d60089570a18f004487a50b5802255ba848c0112b1d42060089090a0ff0044a93432580220c9283ec01129693d0e0088f42a0eb0044a23460980221822835c011242941660089494a07300448405027802240e24fbc01113ed3e4600891d69ec70044896460b8022182a768c0112651072600881c88c1f004430740a38022028a743c0111f2134f600890b4882f004420b4d0b802241aa308c0110c2133be008913499bf00448a943ed80220fb244ec0111139333e008907e98bf0044813489f8022227a444c0111111314600890749737004482c4b9180222e42564c0111ec5224e00888928b5700442d5401f8022007a562c1ad27064e3a55fc5f924f92aee7238e1d04e2314210dc011030a086a55cd6a7067e0d144c349a787b6186a485c90b27e6270a4b2d2bd134d257ea078a77151a123454e495d97820cda4aac5c329092486a1b949f129123de9b58f4891df14dc3a9435b99d20d6c47448ed80222482475d0c729810d6e17d82f506b523a66778c188ccb00449f786650c525af2471c175183505de0bb817b16b923762d28cce91af235c46e8e5f05ea3af246ec8d705f60bb474348d591aa34fa46dc2ed18bd235e69e8d0b05de345246ac2ed1d110fce29792e921b60fcc14e48cf8a8e15540d7435ba40e37d212bc8cf06b6095c2448493157d))) (q (ReplayFast.packedGroup 6 0x1b6c5764839907209e29f9c07b00de4fc656481b29e871bf42d541a59e8633bc80a81612086498418c81a48b1f06142c7492784c6249a065c21901951e463c891fc830708bc0c147318e5e1cc21fdc11b07f51a1e34393f087f70fac08083fa9c87067caad919923dd3256539805f13210ece006800f076510f6003843d16c52dc6839826692ef3eec86948638cbe114a17ed70f12ed048617e8c550242325217ec117022a390a119c043073904267ab886308f903f607e800702120bf45b840fd81fa08ca9f8c3d30bfe44429f7cc6717923a74acf8e9aa7cf3ee441852bd992609b462748358b8e20d27fbc03f1fee5002918c4bf0d65308e67882ed1b79236e46d8c2296a70d9c5068aa91462264c4ca856725ee43b2506c34128fa2834b8b8a46969b318c1768c26965b4ba4a3c45078a0e5162574cae92d3e2cb2570cb53169a2bcc5709231168d0bf6b4c82fca31b04949664fd78bae4af275ac235261d3ace39188ee865b06a40b69297038a4ddc1968fec9d0b3e4c0944e81ab3208723e1c7c30f9e189a73fc4290b5538067c0918d2ae937f63d289c09a77160c7b3906e9a6f1a8c7eb4d039a061ae43628f369a073ca43578f2a99ff34dc67f8e111bfe0bb46804cff9a7637f41768d030d5233fa6fece0f0d52384a69dce010d5237f269bcd3b0d5e1afc69b8e8105da3ad269dceb31cfe0bb469a86b51a7539fe73f86b51d09379e35786bf1bcd4f7e7398d2b05da3a927efcfdf19f14f6e1a788eea7ab410c6f7c16d1bd518e63a786390e9935366a6828b1bdd4f4e19394a0a797274c4f0929d13b54f269238f48a78f251c4a083a5128548568c19214993f161464f53b98a6e054a8adc3df0b66456a4e5c27f1395407608880b086eb0dd4609ca4d203a29221bac3750706299a5efc9c1137a1e844e1410d86ce2f7a084c10d02062d8207ec10901f908ce609811f04654ede2a3851ca7670e4c7bb53af9276253c1be892a864758941914a15833e072c28e847326d22e6c2f091fc9217242c50a4c25a97630929d4c10f177549be25f912d02492d069378397168143ae8758049008a0a72977d32f26764bbc9d481d102862a529d4c993133226243fc8994a72f126453b53938d724d6237fc6ff26fd4e3e865938d825a4b323bbc3670e1e15bc3bb53838f4a29823f2c02b2a9a1f925abcb570d6a2d327c3cfb51f0d4dee98b8792a6db278c99f461d8fee045430e5359822a48fa9aac12925994d4e39f87432d694cbe997933aa68b53644cc533b93824cec4b95343863a0d4299fc9dd13c2276ca6c89d2a67726c48a389baa65f4cbc0e88a61152a2a7c2929108a65f26244cc8993253a2652395c72b06754ca69c684c6a59f4b3c54f4df1833e37c2967ca61132a29248ce8a94a05f28e48f74df19132039c0708df09dab4b3c24f8ed494d32b2c534892095972b2c4a484a115392b2e24f849d129529a65348ac3284e08061008a8495871254817894a94d32a7454194270929268e5658a691586451c4d14495a6522a3424a8948a65312a424889449abb4cfc2488a7e9ab32a7499f8a848d8335743608d58a637251c4dd81d315294c661b381d5128e5594b8b894ea5df4cdc54e52d5a7e22a0a921ced121b5489697793e4a4433eb4a5f4c998f4e32628ffc319210146d60888c1ea2d71b7c3d45143a04a4392884c36726d93fe67fc85c50cd543d638f93f50ec222242a685bd0e520e4413c907ca19306147804147828e007a828c0890a6e12cc1e6897b25aa103c3a391fe9e4305148e44ed38b925204a5884029a43165c912471b8ade402a18bc71b0ba60c5a3b3d14d0ada21143b38d209be3317c0d74c998d1641fc8f44c39883645f431e83e8945b05442668ed123de013c8fb4277a14a0544865852f0e3e212c00886d11da214640e18df104ee326451681250252586425f808b03d509de852801110963b443688519038637c41b890cb0a5e1c7c2ba84cd033e161413b937718721ecc128812502524d242de876110f213942b984bf20b2022c10492229be315d4266858501c64c54b48916a866714bc82887130e3e13348fb83cd07a60ccc86d4da78a36205c3e9ca39145d1cb63e9872d07b129be9978946945f146c38b9042877705441dd47b38f121eca07ed699182603f462742598c6a0962515cf2101aa517c07d8585085a15dc0cf884b036606bc01a966d1f9643241398a2d019e036c00f86a109a628ac5178e551e6e37c465180030f9a1f547da87bb2bfe193c6d394e31fb23cca515c84b0aee067c0d78035036643241398a2d019e3b4409f836701aa517c5158a9d14de51c454b4a2b909615dc0cf81af006a06cc8648273145a033c00f84d301aa59b47e580db0d423c84a2f80fb0b0a10b45158e551e6e37c465194e300063ccc3e68fd91f6a57fc6d34a2b8aee067c0d78035036643241398a2d01b659b47e58f2101aa517c5159108945b3b4c8f74a2b8aee067c0d7813f1096179c51680cf21ea3b445155109825a5354a6950f58a421204921921aa19315dc0cf837103653c8606a87a899ef508422b4c419882393c1348c548d671acc67b86bf1e414176830829c9da7069ca2840d58976035409449258c2a1baa41ac5c10dd503562bb883501aa1ee486940d5906a03540078925097632ec22949258b8e07a432f40d5906a) (q (ReplayFast.packedGroup 6 0x279e09e893b033e2524865929702da23ec4a79565275e24ac0e2875f13ce47d44a2952b2312250a4f3d0cb13ce23fc0a58d78827b2b3c00c89351276067c4a68ae9035e25342bb89430aea251c4a4893b0a9a1484577819f02ce24ec49a8ae9027a134c007894906d646741728f0b11fe1c7429b94d923ee121476a83cd12892bbe922800f06ce23eca968dbb12965b6ca724ae9802a317c0a488ff233a251a567c93b1292432c47d894f2aca1d7c4a6836b15de23fc9d88947029206b2273d2cd14de15dc47d819f035e24ec27e89350b0a23fc4a6871f06e2467413c8947099a052429784f7084615cc7f6845509ca1d8c3b0946710f2139c3c4940294df23fc96689e709fa24d44a6819f159e42645374acf82a229be4a3919d1275279e0cf89490a5223ec4a795652312250c0d6894d027e054401780370eb6251c439870f229617e4797894110d6252c8fd8481289127968e68942927304d44718971128e536449f491d81f624e2441c7470e924f3c37540b7910602dc24b891c93ab00c4b6b49a5a386141c838833a88fb49f423e40b793ce02dc4f241a7834e03840e2496f9e163bbc7748edb1b1a493c5f3496d96c609945d141bd837a25324acc9af03a6292249ccf4f259924de297930512631d34a76874e891f123c252944292273a2417a8d3e921f36f467882f51be523ee09a894e91f3270c29e89ba89df15d427748e3826a25b242ec94f154207540e9899b1eee270a3e9c82904391e062e5907682ef05dc4718b628e370dbca1c467da9aa4ef43aa45a78b4e538c82b89a48b4f559c72a8e510cfa392a2a0c76b17ad01862a080608b4729ec1b58a588a83244cb7d89d48a7b1c3c38d44fda1964b3227bc52f23de1f4c516447b8ab622dc56441bd8e0a1c3c2d3413592920d9c574857d159e24ec3af813506fe067442d89390ad6074447d8541114e22c407b902d209243bc3c084fd09e613dc33781bd2436217405e845f0902106423d8936826b04d45678934826b24ec1b38ae92bd6429c42d88b90a7a22a409a88f9121e15061b38a6f23a504d61b8893b15d2429c45f90491176206c45c88a906ce216c2a0853d06f20b6438c875f159e25243bd827915ee05847bb8899072609f407380e118be40fc19e831509ea42a424085a312623dbc09a896f12b2184c6e645a386ce474c8b685a295ef24ec57495eb11fd2b3e567893a8b47168c4a34acf92922bdc2948af9129a05b440b80bd252e2ba41b3875f15de067c2c2872306e209e43bd9319125614bc2ba829d078e11cc2ae8afb159e2c7c45c88bd117e22a44249049276a486c382848125fa579c01b8149111e47d44a190ab12892c7e8218373102e1d7c4a48ae90f02441c916866f12962514ad892ad08de250417e8943092e001a57dc94d0aea133457c819f0b0a0dc413c89490ad61d7c1b38ae90ef64abc38293690ee63d9c45388b1205a4124883921b129612044924af7929a2ba41b389490ebe2bda57cc94d12921d7c1b38ae9121a074457bc8ff15df0d346bc908724e12ba63bd956495cf15c46af4ae38c6a1ba2537d16d14dd2b6e09f929c920f05b488e8d792176317a308c4cd09a64dba280c94717022a5a083c107099a1844218854904f2587c3dc80390b9a156c26884d30a1a140438a8753069e3dca474c94d2ab22a8a308c107099a22842ad9188836b276c1648a96820f23a408380310c22401485c8eb515d22bdc0da8ae305f62bba308c8e907b613442698af915b609e4139890705d217f4573861112ff16dc21c897e815b02b400f4af991d2417a083c5010a16104c08386191f6d2bde5748afb05f62d3a0dac63d04de2ba457b82fb163d041e2a4855b11d206d4280850b082617041ed84d1099a134c13c827305d21c54483810701f617f430885b715ce027caa24ae795c62bbc17a8ae68c232bec5a782f5164d17f65a18af905ea2c92083c5010a16104c20785c10a92156c47481b504f209cc2fe89070c220f6c26884c30c024aec8d98cdf28be1ea45788b21168a2d44083809f12ad17f636d85fd257523a62ac8557099a134c28585490a0200d40a988e9082658ec83a48e989a6133401a81530a1a53540468185230e23ba308c6110aae142c2a4850108ae42e467e8031268d18462ad85570a92115c13c88310cb2472c01a855b2396134426684d30a1614047e081530c223d120ebc1d703b2076c6a2435b86b633a44748c2f04c2380c1768e14985f0d6c636835b18320bb4630430f987a320c617830f18b9346e6e78d1b1c35433615f894a9cf7410c28c819f0aee107c86687871cf5503645890492435501662f8537236d500e8df91f5082d4ff67b08c5ea68f186420952d187ca52a401395a6903f207c1a34f578902095c7ab85eea46b22dc04750dd835a46240178ac8a05315dc9f847918c5e171c3354727804a4b4462b46e7a0e606b2340c48521b90956b6d855d0f4e1a2c373847704aa1e42304c4bd20510ed634084cd0a5a4d1ca0f8727076a18243b8515da06a49148b44d3b8ec634ea462c57711893cbe3d29234803b1e9400e48dd8b3223723d0c7a11e5d42fe00c915c92fb1e7c4be43ef894e0fba0c1c34d0305340ea848d028f07009c3c1448d891a42fa629c28918a536d675a8db484bb0dc413c412b84ba09ca072c0e5025539262ba8e4895db) (ReplayFast.packedGroup 6 0xbd472c424b8c32183ca438ad3097d02d613c827329aa096446b8ce9013e188c12587fb0ffa1ffc7da8f990f8a3e8c3dd8bc3133a2dfc68b8cf50046044432880b51a2210b421b83fd1a25267613c88d704e633a412c809f29aa31844ce82ef16fa2e2e011901c933b26740118111016a10b421b843917160ff46964bc384e633a412c809f04f2235ca6a94ad0052306463082fb05da2f0c73a8221022205e43dc8065045a00fc6b54c1984b200a413c88d704e633a404f94d51832267470a8ea7022202d4216843707fa2e2a60cc029013e535417a8df5203a2ef23d8cc612d49096662c8c18832b1cec19e82590b821b643d885d70e8a1ceca6a833d25621ea43c387dd0b56337c3198d0f1fda143c0ca86109a1f09e4af38fbb06b612fc5588d09867a2e2c17d82ef1a110d6e2bb845684b3170497681ed06b6003412c4c35988e30d470a8cf51c161f947084d059a1e3a847518e9b18ce1f9621c87e4831300d4b1d8caf0e9a06240a94b258d7e2c9263fcc7f04de09ac1b88eee98ff3284136837118fd33ce29784cd25fa579c0a881491e0225ac45b81291da22b241ff824d01ca514425f44598aea27dc98393cd2a421162640c46f07ee13021f5c5371eee0dcc0b080bd0b0a159c29084d501da038407382b314ca2a4462f91c5031e1e7402b958d150e0fac53d93250c26007c37484d320d225548988f528d9f1d6c32086ce98c3318417d82ed1c05318668282ef19e5316662c8c6105da31b262cc2fb05ea31624d2ce4f1a020bd46ff437d930626241be899a8f6f0dc4133461d9b1a1d0439f86e9056626943db8705067a1cfc3a089a50dd24d3c1a5834f0b964ef48028af50e2218749664b27828623fa30ed1a929221ba415582b30de21a9c13e93d10976036c1e19233232a48a4156826706ce1a449028b271c4e320404f861c934b1cfc3a086e905620aac15986830cde1bc424091f30d1246a405e87330e0a002c00685cb277a00e457a8f430e22099ca48837103ba26946e78161238603c491993e524522dac4268843236259224d2c367067a0d4419d89a502da465407893e5245248146ecc14328b9373e3a1834f277a4ffc0c74d8d8e7e517c644854d0df6373c6c6834f297d373e89494789b1b1cfca2f877b04fa1d04932951906a20e3c10985a6940b528c5024d51a7fe0d3c6c684631aa256eca3d4d51a7fe0d3c6c684631aa1363639f8561034241bc894936e9aa306cc8c4854d26a635441334d5f83921caa6a8c73f2d2a0aa48374d459e1a5bdc7184d039f3221ba356cd031ca239543568e4488c7118c1a793fe88c74ef423145a78b4e4ce2231c37108c5320e092891711f5118e23189a384524ffa231c27908c61d0439f8367067a1c1409f89a327fe084c1a585cb20120c1c40680f71906517c83e87112332435c6a24c8384fa1dec3c091a92002320c15c85a7017a26fca678a6299071e3c1598c829a8b09e423187410e7e0d9c19e8705027e0d2c8049479060e1bec40688131086215464180bd1912517ca4886f10dd21a3c8cb84810cde03c45469021097646c48608a70991341bc159969499070ad40928917072a51ec22249a384f2118c3a0873f0b9600d48ea91bb28be1ba483e82b30e22390a231c1ab0e821cfc399874306ce0cf4382813f06e209e42e593bd270a00d4183834f101a204c421904918ba11348ea846309ca1c440a48a2d20fa28e42b98ba716ea580409a896288c700d48dd85cb23aa1614a5881a90356466472194b323ee02f407682b30ac60f1c374841914d224e423189a303aa43b44c94c5d827e4b347808149265d30be94b8df106a12e9e8958457287e108c9e24b8183920cea5a8c1c1169f4b544db4b458a6e0d3c8e74b4386e643ec5084b279bb22e9c1f28dda964b046c3c14b1f991232143548c8696031cdc8994acf959e317a57dca6103a626c257cc519102d2b3e0b180752b212046115929a8ccf15dc31e943e827b04f4966893b033e24d409e88ff129a25242b5919d06d6251c2ba8667102204f449a894d129223fc8ce894706d615d4537852f09b21c7c29494672bce252c516952d0026250c27393f090230dac38291d3115a4294408913e8ccf14bc26c871f0f3a111478586670b7a519c1b8827928ca1c444f2d6f90dd1199e29784cd09b21c7c3ce84450b7a34ec74895d90b5504f649a893b05b225341b5875d0a6e136438f81bd129215ac2c189e50f4e527448a833f15f23c2c567880d204604fc333890d2aa2058409e892b2b82063c17181f116024c5c2c5851d2db64b4caa18d688ccf13643d3871f0372199a567d07910422b3c486837702192b3e56784d895f30cfc16c836b09b2474c7b588a7121a41e4567cf772aa20dccb81892a93cb24d449d82d9129a0dac29b81bd129215ac26c894b088a474c7b588b1121a4124aa88161027a3f3449582e31282579448a89a1129f07c41618d5089b3253c4f384d8929f23ec966894f2a72251a4a7caf915f513664a484d9126a55944a78acf11fd13664a789350e32559447d8f771c920dcc4a385670a4225340de875b212a1e8445c85f9115257e426c876f027e10cc4f24afb926a55944a7890d129a427c49d4af9aaca279c4a692cd02ca0d3481f8949027e4a7449d4af7a4fa4d2c00f4aefa98640a2574c1ad264e3b42567d5eb1275)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd244e080b50f3a0fac3d3898b18f62a7c0a68a990a42052c0a2813f08ba2a1c8fc914b10d229ec421808912f62a449d38f01144911761a18a9f029a2a642b3814b028a04fc53d91451f9a2a44434886b108617e432d9197144a1c148648fd087d70d244e080b506ce1e743d48aa718f60fac526845d08522784385c33f1032299222ec14d15322a7c382845d085a0c0c3ab919b14f50fae0a68a9918f62a7c0b288e3069a1c14841845d060629ea1a4c5370f3a0694af4894d15320d246bc8c7d0e162a9a1a4d5e9153214dc0d2894d11323ddc54f8a4d06921ea45538719072603b41f5849315211c2e44c80bd153e06ac0a2814b1be247d45128d8915210d26af48a991eee0dcc29b81a502c22a7c05a879d0f4e1c7caa8878d144a299453482d921da21a443590790bf20d243a9870b207d0d2619e834f062207c44f0404982ca13340a68575241e421c298906b11ea4cb41a4818f00925baa48cc1d302790ece84784b9076607aa327cff104b502e605c864e828f31b46e381471d4d238e1a68eb290ef38bc17a8df890c7311462a82f5182d1ec624e93968e8b28849418a608e6b298caf58aa48c77297c54d88771325180e982931a8853021c58093da84b3043c08b800684971ad4782419592ca27720a7cd0119f6305c67381478c4604aa05bc14f028d02d639d874706e202d42e08279016e5354139812d0dca1ea42c187dd04b2186411681dd0c06183c5cd824b032a1e34b6e8633123a0cc469e8a110aee115c5958fbb1fda579a12cc371016a5354096848104e61cec3a3842901f609e405b879d0f7221ecb2692fd0016008446b87b104b233a404f80b10f9a3ed494c827d24fe18ec480933e8c77188c04f87fb005602c43e887cd0faa3e647da87bb2bfe19446bd44298e8e02d41d68745085206ac89b887a885302d492994d5016a0eb456481af016e04b4b1e86e50f5221ec39d87dd186d0eb60a5969284c715d485a85311636506a05ac73b016904e68fa91ee816b1d1c05a412b8b6e10e432680b99f4a000a05ac12b016a0f6c30c964d1f420dc413c80b711ae09cc1318ce904b225fc3fd40b5816a2f0c05a8c3b027102d605a81ab035204e439a80b70fba160c095837104f2535413980350c221ac443d822d0c1e1d8c7b3863b0852481c09e40b582560dc413c80b70f3a235c3d895e704e626747dd80b519d209643fd809f0c4600ac2db843901721f443e687d51f323ed43dd83ad253219348a3827d0d8a1fe44c2413982561ea430986150272025c3f0c6b111f504e63d486150272052c43d413986e21ea430a86130dca04ac66994d50f723d3c4318691072a4fba095c12b02721ea439a87e0827304aca6a861910f600d40c684fd157104ae1b880b704e609e462088e30b061f740958611006a21ec3a28735032a183c301876312322b4c86b965902a504ae4718371016e09e43d395e71f7604ac09c84c6825704ac68448e386e21e7405b87a90dca185443d87b9006a4bf44318c6104b2342408c88e298830dc43ce80b7260a3eec62087a90dca1854431887b11c600d4630825902323422620d4d5031a30ee05b87dd29aa06a40d580352c7a21ec61bc5830c1e50143b1900289af135c4a34bc3a9aa0632189cd4d050a09fc6d241398aee56e2095c4530bdd02de9f580b70e6a1d142c183130272176428e8c37025604e49f5858329aa3d3c8c6938d12c7013c1fa846f07b104ae61b93eb0e8a1cd405b8583062604e428e85d90e8e0b947e282e30e02258c00a8bc3072204ac632822d0c320ae41ec80df259930de05b819f222a3f14ac68313027207143a293eb0e6a160c28e804f0bb21e9ca6a8c650c320f6499e846f0bde307e687813c96fb298454f8329a28e2a5209cc1391bd60ca47aa90fa92c706440b28dea862702dc3c3878d27d61d1c39a85830e76535418981371f8a06ac37a80351fda3d3c7f0815317224bf4211910a86270dc413c873b2bce098c189895b8aee33da189c74729aa02dc3d3878d031a4f5418992cd123b4e6c83243138e8e535405b87a70f1a1cecaf3818d27aa1e7430c8c65062612049774901868a17ee4c48993268a2652189c18d271d098e5be87b882432b240d740b78f52185437a87a9016e04841ca873b0c2a184c37283710f3a579ca6a87b9123a098a090c12b0f521b6409082b70e7617ec30a82bb27f6184c3728371016e1e74a6a86f50f722474af3826390c604b447141218e8e1cec09081371f8a535401a86f51e9e4abc0a94121816e242c1cb812b22d6579c09087a90d4e1b64309861504c621ec7dd800b24fe0c4c48082fb1a0a319c04f8dbe920334a46718c1f1a4e348c676828b05b50c4e1898ef91e0e377c16d8c8a84c73f7c7044121986e048462082fb19f104866ee8c8704c630ea05bc7470e6a1d1439d85850f3a53549f58def0f52176428e86e50c2a184c3dc887b0dea4bf4a3f800b19a60f6499e88e30d62048468782fb016e2a041e5c70f150d02de48083cb016d238e09a88e312c6256c49c4d0f823a001a67ac473038930660b094068fcb027c3f24329865237aa5e1c79b21f657425bfc02300c9267612c827911ae09cc674809f0c461ffc4ce87fb16fb18647dd47ff80561ffa4cec27911ae09cc674862304b2027c3dc887b00421fec3ffc5b708723ea23fdcea71a22) (ReplayFast.packedGroup 6 0x15dc872855f28a501260a68575241e2aac01c89c7091d002605a879d0a6e03dc02481a508b200243d38059153626ec52f909f148e238c7a79309230d01669d68537034a0d9c387856f0ee601644de8a6100b63dac1a68a4880b322c48248537034a064487681a303421204667812c80130dc413c80490a6e069407b80b50f3a1ea44c582c10e1e15bc004873f24a60eb4564805b018a016404489f121060d0c0f7405980b2296443583030bf2296c8749196818b1fe494e813f204e27c4a08405b8ade1c3c1b389bd14c21d747b58a4902ca35e4841813f10a229da004c0f713160b042b7870f06e214dc02481a5016a1e74471842907d615bc38781a506ce0024044897b00b617e480c886b115a43b48e9943280b7465c9b9813f07464e52004c56f0e1e09e41b3805910d622a48e98009136101662908fcd21da47e45388fcb12bd00262b7870f01f61dcc29d91d30a7e190452c88d311a2274c52d84a31f9a17b47e5886910d621b464d8a5d108617e485780032162425c8cb87d100b60164062814100110b0602484590a6e069407b80b506ce1e7454a89bb14be15ac3ae82c114ea3f34434886b104222a43b9870511c6291ca0b810c858303dc024845914be1d7454a856b0a6e06944dd837104f202d41b3879d01123d3c52394171ed6043438288210852229c1d9868483df06048e187571fa106464588855114e40b4387919726e604fc6bc90e511224a8c0c8907b14fa0c0c544419194820c0c521404983de0b044de80f7069206443ce80b507de117454a80491492053426685830a6e29847b5857115061674b71848f9592426222ec0f703de0d240c887a70f3a02d416083ef0e7e2a7438f8583137a14dc1b384c909aa15bc698883908ba05947a78ed314c206748b688a71162280c42a841906b6282c54188a316d62a3453b808d218a1e1458e445d8f3a03dc0f782c1069215bc1f5c9bd07d629221f7c349137a238c9828a49152a15bc1f5cf6b14c10d26382870f17d1064607b81ef15420b044de879d03220594524909f14c106460f78aa1058226f407b853706ce1e741a48a4920f622e4454853d152a4c140a6873f03210d26550875b06ce0d346bc9087027e2a54413853d09e6229c816939f21dd0b060f780f7016a0d9c3ce819f1eee0584af48373152a1c3c2b783492bca0b04550900b114e40b484a8a492a3613d2160c1ef02c21e7407b83492bca2774af48a950e1e16144a485370f4e31f4aa88ad514923f7451089a1067e358439f82c0869357a454a870f14ee148c530916d221222c409f88552b1a2dac54141ef81ee02d41b3879d0ad60d240f78f772bd20dcc66483eb0f4e23ec22e83ef120e4eb4247940d0ee50fbe7bb83732bd215ac1f7849314fa4be45204493894a4874181886b0bf222a48cb93b5027e563454443ef999215ac1f7445d999215ac382870f11c60fbe54d8a4714ea1d6c38c958287d70d240f795e9199206e407b856b016a0d9c3ce87a9131650dc38f8c7d07d6486c09e8a5f14ea21ac436875d2a5a50bc45490af15021dcc333958d0e0a0e8c09f93db07de4f2a0f7c0f703de1c14387860283df1e7407b856b069207bc3d3898b286e1174280849310d514067e681d31281124e0f787a70f3a03dc1a4898b286e11742b583671152474c663445d8ad60d9c4da83eb1f9a26ec435930511521c148e989b083df0d2407b856b06ce1e7447d845d260a1c140f789b51386129497b921c88bb23ec0e98367136a23e42528f5b24390d2605a834908ba124c4d788e31e9e020c046934e892711741a480f71eee57a424987a718fa1e344ba8a47147a29a43fc449388ba03dc05a879d0f5223ec24981612bca57a47bb84f5252e291ca6c8a3c89eb14dc1c988e3069a35e47c78f610cf214e2249d5e9113205847bb85850a6e120424f849306e209e46e68393145e238c1a689071e9e35e49fe8a7f1da606ac41e445d869203dc2b58537016a0d9c3ce8309027a11743d485011eee0584af483732bca13d424f84930e161d6c84a88b911521dcc29e88590cb62a02385ca891526196e1b892ac89eb3ddc1b984f510d240b484a8a9b29b2299a27ac56b21da163454d89db09ea13cc84a833f1176206c18a82d914bd14062b583671386140498287052016229c81690a7136114064dd88f90e1e22c4824885521da4dcc24983a30ee226e222ec3490f4e1e7407b8975061204f425483eb08ba0dc413c850113762b04982814d0e7e53444d882d91cbe236c08a8dfe8a030c240b088992bd25544af2928f1502140450f924113b5117618493d91376058444c95512bca4a3c2808a1f14be56344ed81f105b256ca1f5c3670e1e1fe4876886b0bf222a48cb853b027e19044d8958d14b50d261a4830912310d2629b80b50692074c4a184d9126a15dc9ec85830f4e1c7c0b288e3069a3d3c6bc8d311da64ff441c883c869324640dc80f7016a0d9c3ce88e30e0a07bc3d3898b1596190429d88b1209243b4024931a83df074c47d40f7869231ec07b8aa707d60d244e08367227235e44f0870b149903de54f80b50f4e262c22e80f70922128c548897b14f503de1f5845d1af2293489c89e1067e116454c834913822a7c1b3879d21da21a407b9079104229941bb82d9299e0d7c18880bd052a08f40f79555144911761a48c7a87d7)) (q (ReplayFast.packedGroup 6 0x1b7407e425783ba46ea0f7c8ff128e04d48a3893e80c30d2c029c79d016a0024019806103de095c029834902da410c1b9820886930dc413c852f01564a5c7a488ff0e220fac38887230b0a05b414e85750a5e13340cf88171f06257444f83b480a7018412b81ef006602d41a483710a5e3d24388827907d605b43918585053a014c26683ef23161cb485243ef86e214bc7a4871104f24a5c1f5816d0e46161414e8053015615d4266819f07de327c44f840329e624941fb87e0880714bc7a485750e223e0a1f7c4cd0e5a0f6486d94c712b90fae39194830b0a05b414e85750a5e13340cf941f0b5610942b192f323e209621dac053099a53941ec82e9231653cc4928c810d61014e00a805326250d263ce8b7d04ae05b403080330f3a0d2487884212a6a410c1b9839f076629945128a91154e1d7ca958a8687670d9c363439f95022a6c54c8a1f275a54ac545434980c20024187d31912d1095e0308033001202d43ce8257061e2a9c527834915364674533434980c20c3c550879d016a0024019834904ad0c3e3ce80b5001200cc0308257061e02ac47d81d5073d0eb60d384f6873f1e74004803300c202d412b8a492bd62982187c88b06ce5c5c31d425786ce26644cd83ad133626644ca898706ce14bc05588fb061e425445c88bf115241249da918f0e0a2634af38753076e05246d341ef80c200cc00480b50f3a07bc1b38aa91462095c1cf83ad932614f4453902d140d0e7e5188aa904ae261c38c89950eb60d9c297839f0efe22e445493b50e0a1d4c8f595e70a3600dc0a49043102e28e41c9439f930e0c3e1b983831a16260a12bc367141a0d040558d83149107be0308033001202d41b3879d0e46548c1b9838903de095c1878aa713364eb49d8834915350c3e3ce80b5001200cc030952306e60e2439181ef06e2077412b827302da1614187839f1306038c29780ab053a23ec1e382592dbe26421cfc0612a461e7405a800900660dcc1c4872303de0c3c12b8367073e28949d88a1f069302ac1a4439f80c2548c3ce80b5001200cc1b983890e4607bc187825706ce0e7c05584212a6a2cd41d68143276241521d6ca5f14ea24b4545439f8f3a02d4004803300c2548c1b983890e4607bc12b834983aa23ea187d3ad0ebe299212cc57502da4ab41da912507aa490a12bc37103ba09e4391816d0b0a2a84953899516fa02ac14e92af11f60f1c2ba8a2102da067c40b909908e613940a491130be22a0c54686632d1d07be0f78209068a2df44ed814327950826071899a83df14bc2ba948323e207aa071c9890ebe26641b882790bf6264c240916d1cc61baa030c7a70067002405a879d0f5200cc03088b32bc209dc867878d0322038c1a881ee81c7205c0b38519024a45a40458add01c604a42bb84be83df0dc413c88171bde049456e81ab19fd03de8c3812480c31ea40198371033e1c7c00480b5102e445428480f715720d443a9881702d6067c88a90cf071e08240f7878d04f202d412b806127fe06ba12bcd75198231a47558e0d1d5a2fba0f7d0cf0f1a0e3c40b850f04f2067c2c284811eae15dc46287b328a2431a07bc7a9033e445400480f7132e2a740ea813c81ef1ea401990cf0f1a205c1b88279016a03dc0cf86b303ba431c98a9451098501862a5806081ef433c3c6838f102e143c13c819f0b0a02d43d993770d6601862bb9332806703dc0e1816d0a121ea438f8009016a00cc00895e101ba34f4030879b089e5adc38a875306a20dc40ee4061806a4c5a019c0f70386002405a80610aba0dc413c803303de131426394032b1a00dc1ad41ef8386059c0f791c3045e500c2619317075e054a117c037262d07be13c855d07fe0d6c2619403005e4c5a019c7a900c20dc413c87870a9a03dc0b385190a121c7c00480b503de2ab4019840d010a4c5c44781530eae44343a98b9b045e17a20f7c0f702da07bc60f41bf84b20c3a030c1ef01ee070c0df816d0a32143c3d4871f0b0a002405a879d0f360dc46f7825700c2431c09e80a7269217ec0ea92ce84af161423884c5236615dcac68563014e110c476802f25fd01863d4871f0f362ff400480b513aa0774018800715720d440308e5b1d3a0d646e141ef81ee070c0b685190a121ea438f8009016a0d241cf879b03de0dc412b41ef890202d473d94030bde07bc8ef425784f212040df82570aee231422a80a7218d0e7e24087a90aba1e1c1b8847704f2223c12b43498902037469e8349262e0dc4463803704f20e7c55843499a7a5784008871f0f365adc22787150ea647b41a841ef810a00ca07bc0bd0f521c7c2c280090f3a067c1b8827901ee0d240d59043222a0dcc1c7878d259e0eb42408a6903de435422a845312be155c20190f2832306444cb43ada59e0d9c2fd852903220eb454c8a5f143e291c8ec952d10d22a041b18a8b267a075427343ada1da21a443585f910e60eb21a4c0f70f5202f400483670f3a410c1b9838d071e1e34967958d22ca07bc2fd852903221634434886b0bf222a41608349075b0d0c99e896886930d9c43991a714bd0d0e5328a91144a0d8c52642c1950221cc54341ef94d2240c99e8d5d0323298c5519147152d05065618495153903de3d4819f0e3e16142ba829d01ee410c3c4838f08e503de2ba86d111350316546849508cd016e3c593ce80b3) (q (ReplayFast.packedGroup 6 0x1d3c38a85c906b6100a1ddc79d2d2a0eeca8c4403932a2a7c54a8a0b0eed0eee3b0863120b2183c74c43b99e160ede1d08a9e87671e74b4a85610a9a0d2413c81b287430dac9c1439f94c60dac551434986e21c6c78543238f4a298a125c031200907be31a87b4839309ac5b6416984da09c45b040b59c3e3b9435a8eea80c336c41328c4e80b307fc02c405b8aee06cc0d193e680b34a9411d40538d7a1b2c70f40339d0a1baa004c03300120dc4966827900b202d43ce81690f524ce438f805328263f2c4af80610a5e0eec1dc805b21ca13ac81c811f1f221cfc67f96e9282a049202dc79d001200cc1b88169259a0164029941304f23f2c4af80610f521c7c05a805b069607bc7c784e52dd215cc768405b806600243ce837102d24b3402c8053282609e47e5895f00c2052426685770f521c7c2c19339016a016c038916923ba108c41e829d1fda0d84b27878919e6284404cce2d01321afc3578efe80b7014c3ce800900660dc40b492cd00b2504c13c8fcb12be018429783bb099a10b43d4871f0b064ce407d80b5024a31741c88a11285a0a7402d804f163e38b400187cd1f6a02641ec86bf0b3e403c5e083491bcd02661258efc80a705a43d4871f0b0600240199339259a016405a879d00a613342ba852f0392022c1db910d024a026456490991da2029c7f68b9b0f0e19dc1e7911102e1014e029806083930024019816926721ea438f858306e24b3413c8059016a13342ba81c9035205440a48fbd25fa1cfc38987111f1e09cc1bf822b22d20c8c19b83310a321e343c485e91cfe3fb21bfd26f02590c8e38887130e3e160c03891dd053a0c8c2d5889f17362b4c1ec43238bc20f4c91841c98aea3ef497241698f3a00240198371016a01643d380e384f2077496092cd06ce4eb40718995137a2984550939f16fa0674af5857514920d2c39192af0e0a1c447c192c9039205a47d78b4f0ae21dcc4538323135212d454640e3a5824eb49668b3506ce15ac071933b1362270c4b989b50aea57ac4d7834b0e460e7c95740e3a58215ac9d692cd166a0d9c0e88989131a266c84f837f130e038c1a58723255e15d41cfc7050e221dcc7c188b1259241240e485431f5e2d3a1bed2c713710c8e4589049114e210c0968129011644b40e0837d064629da1bed1d90a862632191c0bd225a5b945464303abce095a14dca750286263212bd2c10e1e082610489ba823f047ca4241ef8a5e51da0a3c34b1f6104ee2c096f2823f04ec84c4059828e00cc004879d259a016409f81ab265e05240a8896b023e1ea452993dd0a5e4cc208fc03300124b3402c879d027e4cbc0a383710b061e9c38f93ff19e50166004811f0e7e00cc0a380b50f3a01643d4933906e207bc13c85750e2244a47c18cfe80b3047c397873d00121cfc01980b50f3a4b3402c8257090212f48f2806084af0a6c096411f80660024966879d2bce07bc02c811f00c34cec03085fa823f00240198b4f028e4b346fb80b50f3a2d4429987b9023d07be1b8827926724bbc240914300a5051e3ce80b5001200cc0f7837d0f720dc413c895b269a051c3a48b4f023f4cec030933b06ce26544cc8989132617ec2c4952d023e0c0c2429339131a1dc44c841478f720dc4139837d04f2256c9a6932f032a4b340a38ab912020d147a48b4f132a14cc80d41478f7203ec0a382f50646095c2cb85a103d6003c1748ce918b21fec3f288d686471ee45c9803103d6166c1cf93c906450e7e5c9801500860ba461a8e5d043235921bec7b9027e4bf499743238722284474f425796161eb4092420f919e0c8a104d22b152907be0048033032a02d439f9187172605ae3dc93ff269e2cb400585a10419051e9bc81471d79047e387899900c307445be4053969e1274212403386e2082407d81ef00a60024030873f00661e9c1a88257016a1e7413c8393073e07741c9819f038e05ac86782e301f60d440a99403073a563445082350452470c446820f09820df408f439f8e921cdc2c28019001e134c0b396e10b0e3dc48628882841f0e4c107887706fb0df40a1863a841300cc029800900c21e9c1a8825706e20e4c47d81dd1a7907be029800900c200cc12b87a7026b02ac1a8839311f608d4446874503aa0df2030c25700a600cc00480b50f3a05b403087a70e6e07bc2018135015610a209ac37102da04d421095352086179c1b980bd0742120425e86f704120e7c1d98a25154e119454843a182da40d44259535084209e42c2812d0dd600c4720842b0742134c7f6440383de1e74004803300a6095c3d3873702da03ec2018429084a110cac6830e8887435c8cc8d4a8853067c2c2857519ea0a72201c79d001200cc029873f0e6e1d241f5837104b2100c212cb7d132909660b685852bce054412c829c880700cc1b892ad0f3a00243d3830f861e0fbe2fd849f131d0c3e07d830e83df018401987a7033e15349c09385035d04d609a81ef12e10fae1b88272869357fc6c8411f823e2e1c08c8b5c823f047c0888c2084af0dc4029800904ae43c4226823506a1095e0cf80530012095ca8d835084af00cc0298009046a09cc11481dd00c21e9c39f88fb069228e412b83b5259e00cc36e82b706e61e7400487a7016a0c3c10443b58292579a12bc03300a608d413982290f4e23ec1a48279016a373412b43498572) (ReplayFast.packedGroup 6 0x113c3a08009230e063c096812502be120430e8f011e062fb47188039044a483c9b640f780121e543c98391056603da22ac07b014e4ffa227c393072a118c930442b8012029c8bc442999421afc64e44219bda1afc6f4437f9e361afc78c437b9ca2315c71d818d1b6d086e0048912831b00ac04f950f08722bfa0b1c0090de203ec26091f3122d01ee1b88279260a0024b5780a7084201ec0c281ab028a052cb2693850312165c2cc859b0a1a144c38f87651fda2c1c3488395031a23ec85981251e02120423593fb0d4a4db43748083a8be535a03dc37104e60024b5780a718ca14dc0419261262e01ec8a88125025a063c3a68dd302c621ec006821b06fe0dec19acc891de5086e84084b50db60e5415b80f880f71084041837104e60024b5780a718ca09e4a6a807b00de18e40f58ac90e3e0cd42cc81af04360dfc95595a10dd20344aef4421801253048b9874e81070024b5780a718ca14dc04183350e9a53542e095cf06f6454c3ee8391208a0eee98b906e866b0024b5780a718ca1c7c19a837b8d220e541bd43358a6e226451790692b9e039c0708e4081070dc400496af014e319413c853706fe420419a94d500621ba404183950726233444c433580125abc0538c650a6e4204ae78691072a0cd447d437f80125abc0538c650a6e0ad4a2f871f0fba1d34a6a85c12b9e0e44822937a86f700247878e7305ea34aa19ac33506f60dfc088887686ff2fac17a8bbe86f7322c17a8c5a866b2e0c8da8cf8831b061444640a780120d3c05388eb014e0d3c0c680a7138e0204564808d010e0d3c29b901500122d14a6a867d0b963d348dc85130e3e0e549748f9f2646522419a40a7869e14dc00481ab028a052c0a6940506f656448999655211a4504a9983c3001234c438a88390df620f483a837f098e17bc0538917088a4f1c789437b869e0534004853706f619f43a8437b8e3a51e41bd4335869e3ddc29b800906f6172c19a814d2372454c11c83b38d22223447d4335801214dc9018f7706690dee1a7800929821d3c11c9132866b002415a81830d221e04508418380124f7a041c18301050ad60f1945e83073ddc0f1879d066a1a42041c1e31eee23ec3ce888d03060dc413c945f04e653547a686f106f61a0c347868910220ad492680832282077c8304083a9aa1e748bc80832a0d0dee7ac9085017e0dde60881151971060e7bb81e317bd020e1a787b90a6e1e749078ef103c60d3c4f18f771e9a1a4413c945f0d4e020c2cc859b0d4a0b9413e85cb18621d34139810725fe144c0c281831a4a0ddc10c8daf1c56218c16d8e2686ef35246c78d9305b630b2041c5370f3a483c77881e3069e09e47a680831a621ccca5886a508c61874467950b04e60ad2041c34f18624bfc04181ea83c71e740df81e30e3e5a543948761111214dc2e5874c83c71e740df83770e520dc40ef81bf07661e74b4a876106ee22241b8837b0776153438f87290b7a54648c2947903c618e43b0854d262e3e0c95091991abd0eeeb4a854d0e3e1ca42de8761111215749058fbb06b50dee3ce81bf2d2a1ca43b088890b963b721bbc79d22bd06fe0df8a9d0f3a0dec20390a314c62a8c1dd96af23ce400416c8f770e1e39c41bb89be877706fc3ce837b153a101c85189971546298c54e919d2932074486589be877307544cb437b837e1e74b4a856108522a741bd89bf24264cda1bdca9d1eee00444cb822f83aa11120dfc79d22be1e740df87a507665a542ae871f06f60eec256835b111e0ee41178407258231ec29b84b92a261d32203d6950a9a1c7c2de9153195d0ee63ce837b07710eee3ce95190e3e5a542ac8761037e1e941bd849d14ca15842a686310b064c5c7c183b913824b0463d8a8f260a14dca609553028a06140c090011de23c0428e82d906ee1a7c2368e6a87735a543b095190c621c7c7bb95c32a5221e21bdc3b9095a06fc3d2879d2d2a54641dd813f06f61a6423191291522458c851956114f50dee1dc83bb0eae1e7409f81bf095a1c143d28a652d2a1d843ac95192cf2108485187150a42101c227884d104210ac63d92bf13822a3c1bd810d200110ae7bb90cf01ba25a2210d20f133207444e0801112d10eee3ce93172d290ee63ce81bf0f4a29941d996950ec2157438f95190b060d6c2e4888f20ee2e6c66f87152cf2178454884e5075e3ff414e8a7b00220554b2b41bf8e3e1e741dd81bf0e9a14dc1dc41bf87661e740df9695111e15741ad84210ec215842ac854d0e3e54642c187430b9241dc66f87152cf2510427283af1ffa0554008844c87730ecc3ce81bf2d2a223c240842107765464337871f195e3b743a685090a3e0ee47e58995151a2a7c9678a9514ee0f241a581430e1e118451d8fce877313142388bdc837f0ee41dd879d2d2a1d6438f842b037e32bc201442b87761e741d98f4d1eee479c8008a61153e26f459c8a0b06ee39ba0dfc79d2d2a06fc3ab9316837f10843a183b907761e74b4a87610ac215642a6871f2a32160c21485bd25ce054444f912919be4dfc2f185e12cf251040aa842b146a12fc2268277145a105ca94844521d602940df444d951a29844de8e7914ed10aeb3c94eb081a130c0918011011639345468ad5137a031c65c44298f3a5a543b0947888430ee41dd879d07665a543b0855d0eb21c7ca8c85531ca6)))) (q (q (ReplayFast.packedGroup 6 0x4bfa1bcc07b001224c2196c1ab035214cc00484cd014e3eb4886871f1a763b742d584e5079e19f497f41bf835e01ec58b81bf27ae029c38f90ea837f01ec0048b17035e02ac29981bf046a1d520dfc07b162e02ac017871f014e466411a871f014e145c28d800922b214cc03d82790e9e46e438285c9081a1204966819116a628bc40b88ed1d720acc12c40ab805e01ec047809726ce0114220871f014d0046053857504f200247d6871f0b7a00440f18273015606fa139c00913c90046053807b045200440558b15072200247d685750e3e16f4266819f1a7616ac139852f0e9a09e48528a2d09ca4494a7585730982482c4a98e45000e3c4c6ce8f25164a3ca20dfc4450aea0024053871f0b7a14bc3a68fad0b0613341398229037e0e440cf8d3b0b560cb466f94410386245a196c44500f609e40049223079e0f4c26286b304ef0ee454e41bf84f209da055c1df03ba08dc85a80ab037d09de894861d057102ae00480ab21e906fe004852f0e3e1d343bd821304f2038c13e91d52252169a071c2770721004611b8235014e077c114821304e609e4004872920ee06fc071801114223c247818e311b2e2fb435f8cb51ef5038e11b81dd046a077c09e80a7001241dc8fe87290b0615d413c84cd223228440cf8d3b0a5e1c7c2038a1507e2059c85284e5174e4bfca1f83ab2ce1029e07180a707260e541bc85750a5e00248f890a508c65b2c196437981c6029c1c98395001215d429787550a3647c4852832d82920eb2053c52f0012029a071c52f0012038c053c723221e1d543a680a70659038e004817104f20de47848f0301c61afc71840e380f605c407189970e6a292a1bcc3790d22004403d89871492075426c43798d22004403d84d910ba21041bc81d514c10cb6071852f00f605c413c8009065a0fd488780090d2204d67848f03026a38c21fac57500124882196c5750a5e00247d683950e461d541a594be826b1afc99c40e380123eb40b88279065a1c4c83e80e30b0a2d02071c0091f5a0cb42ba94bf00f605c409a819f01c504d60b8827900121ba41968fad0e2641f42ba852f2bda01ec44f9041026a038a196c27900121ba42ba852f0e9a24dcaf381a9065905c613c800928be14bc2ba81710e9a24dcaf381a90dd20cb60ef8e2482e309e4a2f80090e2615d4297807b0de21ba40b88e250352067c8f892cd0a5e408425d90da82e31c4c13c945f00123eb483e832d07263d641ba81710dd214bc03d84cd0eaa0d441fa85550346067c0d0851d17f208d47f5812507650fd62ba807b28be09e484c904309ca108c14e83f50aa24b34a299228884714441f843f58a5e0a745758b3f08722cf20b8c27928be00247d6871320fa15d426685150dd205c497993a482e3517c0048fad04f21c4c83e85150a3614bc3aa807b065a0d4437482350de2084c28c8f5906ea0e4c2ba84cd03ba08a41fa804b159205c47b38ca90eca4a421facb8f04f2002437886a707ea0f6c09283b3218e4c547ae842309810fd66ab8cb30bee21fc3e783bd04fe0a2465843bd985a189c65541718aea14bc03d82790012004481084bb02e2436a196d45f00123eb42ba852f2bda52fa053c32d014e0dc413c874102da1c8c0cf858500121ba41de8575053a0fc62f0889e877b1d0413c80090dd234c477883b58dd205b440b929723e61a92196c0a70e8205b4391807b00120dc413c945f0cfa1ee42e593ff165a4ba4a589043102e4a5c4ad831d13da064435982590276300c6d08f311e66392c10b89cd13d50c3e12c8c03193a04447254259a9c6394435486bf1ca9071e35f8e82814f05b4391819f00f600243a680a704b20dc419681c728be09e40b6858500120c641c482730f72182c48785df061e15dc22b8a2b08a6155c1fa943e861f2b5404f887b00421ee4a2f827900120c3c05887cd1f6a27a41da810707ea4314b0086a11a822a021dac5c10c363a645aa85d8865b0dc412c80a700121c8c3a686070c26548c18c832d0a92155c1da83bd0bfa0ab457e8b5905ea2ca21dac27927d90cb60b6819f038a1c8c2c2816d0a3a00243a68613211609e47f589630dd90966004872308b21d32053c0090e461d340b68585099a4bf41da95e7014e0a7419685d9006e0fc41b8825907b2004c27b4459806a58ea22acaa7133229ec5488a99149a15f402f852b0792132482743e986de2a4454383e914f510ae1b78a98880b2b8c13343358c2a46e42e5915484c706b485081b283273e4cb80418f98fe1c9a07bc59b0b42186a053c009099a14bc49b85bf25f9020e297942a80f7020c00480f72ac605941a68f4d00f6029c29b8f4f04c6483c202819281ef01eca68808380f6029c29b93ff230e573c07b807b014e020c2158733069a0024227818f088a4fd447d418f814e01ec215844f230e4ffc041834d0a6e00240c783b3066a245a07bc07b014e020c21587410e660d3429b80f6889f153437d94be81ef172c0f38279230e4ffc3dc8009031e4adc98e8161238603dc4ad9317165a1684a8583b327ea131c2f79127000d0ece1ca83b2841f15ec9dd841b0a8903deb0b8914810714dc22a926100f610ac399834d014e4c5c07b844f08b2083c8c3869100121ee49a7920f025a04949618481096a020c9b644598a6e1154930842b069a029c03d873306e209e498b80f70d22) (q (ReplayFast.packedGroup 6 0x92418cc11527510926007966d08b2086c04f80ab001209245dd8e512516392a124c00f2cda116410d809f005602c43e68fb50fa21f147cc85b9006a04fc38280ab001209244f48c071e623cdc1f28697044a01ac26a849502e6054c9979267237d086e05583eb001237b45d58db71886378c2108439021e123a007c33d0e0a02ac1f5800906e209e4181819f214a5634450821b184a37bc34e859b2086071423994ef063252940078c652c76084c24a8ded1756310c6f184e7921237a224ac2790e0a02ac004846b0b7212545b784e5986632742148782892b09e40558009013e00ac05887d10f8a09246038f311b460f94033446b97ea366c6488f1b00460ea6aff809f15c9086e1b88303214a5634450819f04f21c141f58009121e086c30585df0c46027c08a83a92c7608dc005802103ee02c4a8d87d10f9a1f5493f8f991f6a1eecaff86511b350c0e382807b06050ea613c821b0b6a002438285df0c160fac48784e509ce10e423582f51ced0d86055800917ae0bb45e242db80123ae41768e8285a34efc0fd42cb813e008c572950e84d331bc5eb81111c2d062605583eb00122eac1348c068157062405583eb0012310c637803129aa315c2498c9d04f232842148245186608ac80f42458b5e188c111827f0ba61f4ca7e4189831202ac00482350062535423693bd0b36182c1bc95a9248d06269de8185001208d41a8872329aa1eac00a8188837f06fc1b041f780f60d42055c00900625354249827903ee07ac9a787b90b5a0ea404f80ab01f609141658623043a04ac27296010246125466b42cb81f6027c7288f311e364fe40158f290162048c7d18cdb100e0a0c1684245815603ec1d4809f006207dc0f585ad0b2e1ee49a7849304f25354004825909ce39447988f1b0d9600ac79480b102461f443e68fa319b61fc47da88070506091493a8da310222c2c1578f0906b20b2c744822306360b6a273c09f04f20024311821d06fe092621c84e4843b002472b8e3b0ffe1c3c22041d980f63b341bc40ab8752027c01881f70f724d3c249827929aa00240558e511e623c6c273802b22b602c479487cd03b210241bc41d9a66a259c6d18cdb04321f9a055c3a9013e07dc3dc8031269e124c13c80090c4602ac72b88371c7600ac3ff821d1f2902ae1d4862300125354018849304f207dc3dc81eb0b5a027c2cb934f022a139421c837f0156192c4438fb5049257fc13e8fdb1b3502ae00481f70f7200c49a78f1f29aa3c645a3849304f20dfc0f585ad07520454460809f0b2e1c240ec87f7015611aa0ecc1d90fa21f347c28fb50ba609246cd827d1615139631182790012000c3e887d51f321eec32684e506fd139e08a8e5089cb002431186bf0ca23cd224ac0a105064a021d4c03103ee1ee49a7849304f253541f580091bd237b46db83a91be6378c35f848f07d6002408a8db6891f000c05c821d8fa21c3c68141f78062124c13c94d507d60024109822b03ee37a46f68db7043a353a1d4c3eb001200c424982791bda10b421b84391bca48f46f1421d8b5e1afc2e981151fca0b520fbc23505b608ac1098031092609e4a6a800903ee08747258d631ca2174c311848f0b5e12541d44493a172119210ec6a7045600240fb8d6329aa392c2e9809f042609e472882590b5e16c435e8cbd1c8a048c23891b3098a10b41ed83ff21be38ea0fbc21329aa00241308279092609fc10e84e50d7e174c3658f29022a0b2c40288010fe21f9c0fb8cdb0612048c09e44e584fe098413c809f00123cc43118b0c843b124c13f826104f2027c11a82db0426535400484e71e6213941248591059a087440244e7892609fc13082132bfe13967da88010599124e1308279046a0b6c115821329aa00246d08da30d7e16bc311848f092a19343dd8809092512563118269085a10dc7de923d07b63c946ce80cb1c89124e08a82d4891f5354004822b091e38ec78c8d9b0b5e3a04aff421d91020872247c2690c4616dc33642db87d6002470b8dc904c209e475f803129aa3ae435f848f03d61ee42cb8ea905b609fc13e8fdb1af9123e75f85af0d7e188c109822b1afa174c065892707b610b47de931e88ef002461382fb18dd11ce004811518de046c5b7846d846a3472233c27907d6002479c8df3194a119c78f446b84f20fac0048d3f184e34bc67884678c460454095446587d6002463f8e512596315a231cbfd03960aa46dc446180f6265222ed2cf26721e949604453aace1b2482b444382a2052427b425984b23ccc79886af1c951106015886f1f3602c2203c439169d02a6054864e87eb41fc37443f18c0e1d04a428f9c87a721cc96043ad9bb252421d5cc31065b26cc83091e30b550c3e00489fe837f06fcb2683ac837f002430c832d037e30c4187808b2826228497f430f8c3200240df85330e9a0c3c1d5403782a6589c01b92fe875701ec51792cc861f002430c8533037e1d3438e874f1dba0cb40d581a900f609e411a81df25be389483e819109020c3c49c41bf875a0cb40d581a90a6601ec13c80091a620eac017808b02a62c5c0df84d302661bc41fb84b1096e14748d2871f26d10eae1968d3100120eb403d90d7233206ac29983ab0eaa118c0ee94790c22054c37d8133218a0f4c33494130b0a46921e9c44325990eb629993ff06f10eae28b90610b92) (ReplayFast.packedGroup 6 0x5e61b88279023e05ac007801b00221ee401480a1269e008459686fd03061d040bc418387d6075c0048db71a0e20dc71d8d631c0a027c7ca839b007e04c47b64011814209e41f58009042608dc0088029004607d46db88371ac6060c7ca41f587d6002408881791a9e36846cd809f251505e613c83eb0012032c6f18b251bd1032e011827f02f100a613c80ab07d600245d58b8d17762e7c5b3827f00525572008c23703ba02842e580ab07d600240088bab171a2eec5cf8c050c4609fc01485af0d7e5574065842d155d0046050823704260fac0048023002236dc6b1809f29f6060e00483eb1b6e09e43e887cd0fe23ed40fa81fb2a1e0b64b448e04802308dc1f58009002236841248de88023044410980a107d600242d786bf0022353c10d8fa3100e0b52008c023046e07740558f4b07b63ef4008912e82d7047c1b88279003602ac1f5800916de310c6508c571866188c10b816b046e10a464e85af0ba62c940658927173232420b5c3710012315c0558b6f023e30cc13c8ca1001e006c05087b90e8232445928c9c823f003c00d8371014209e41f5800904521ee40fb816b165a0c2418d831d04fa1bcc08f8c431942309c6468c630c460d6409882df1016091a08fc01b045207dc0078371014205ac13e8009089e01a49a780210f7202ac08f81830562320a08fc27901560fac0048bab023e301a0c1c00f00360dc4050822902d609f49a780210f7209e41f58009030637b46db8de30e82044427341c787ca37a20c1c09f02f2394479b93f7043505e604f92992aba1ff441b8fa30435028613c80ab07d600246f98c0b194a395c79c809f04361f347da80a12bfe27a466e8da912523cea08fcb672ab900ee1f580091bd2027c64e401b86e209e400d800f07d6002401d811f169a071c1348285022205e40c182ed1b7a027c10d87cd1f6a57fc4f48d6d2cde3a2a0c1c28504f20fac0048cf11a1a0874165822d0bba0d64815818282f3088413c81c707d6002411382ed19e205e4653422787d600246de8cbf02f3188c8e3411f801e006c01d81790b82047a0bcc27901560fac0048d431be6302c72b8ca51e7205e404f821b04421f443e687c51f6a248caff89e919ba36a4b378f3a807709e405583eb001200ec6a18df31816395c6528f351e720bb404f821b044e1afc74687cd048a59ac7da8da919ba4a64ad682811e1d00ee004803b2c0a575ca68403b84f20fac0048b4d0076071c13482230d7e0a1408882d510061f3c10d8c22850b02ac0048361171909a60048d0705da38120e3c00911a900ee00482db1a71006e05583eb00122f5c6e4837104f23afc637809f1c2e09a410d87cd1f463ed440395ff014227a46be8cc31d82356cb3782131d721afc16a400f86e2003c05583eb0012006c5d58dc918860bec1778cf11b7a3f1409b86f506123d54109817b038e00ec40f87c6838f1bfc7e283eb00120c9c19581fd1bc2410c0e3401b801e09e4055800900362f5c5b78c0705f60bbc04f8623171a2f1437a82131776045491c827d050209fc5f693d3173d08766838d3f0492339200dc00f00360872124c62304363efc917421d84f2002410e8285013e008c08780b10fa21f343e28fb5049200ee08793eb00120bec97a817b16fe248c01d803f195a2c0c6728035035604dc5c88f551fdd0a1610e800918de11dc62b8c3325ea3f1408d803f04fe0c247f3421d8012087463782ef18c5087613c8009013e008c08780b10fa21f343e28fb5043a092670b8d7d2bfe3afa10ec10f00124bd4177817b1ada00fc5bf401b84f2003c004821d0c46006c637847718ae088417781ab0236492c6318f83182a3f1437a86ff0e0256b40fe87952a46242c646421d801e002475f82fb05de34fc7448fc5026e1bd437f83271eaa07f4a918f09038f1e54485401b8046027c00d8b052531006e311809f001e1c141f5800904fa071c5918b211c2e043c17d82ef043a341c702958100721ee409b937f0dfe4f4c10182051eaa007c2d2801b1fda1e5421386a4838f09f4007800904360a1414182810fa220740e394a127a60c24752822102f60d1a0e3c009038e330c1778cbe838f086c3e88f990c461f543dd86511f46201c0888023001209247308e8b044259bc0e382d48493002417782f51d823aa468c966f1ab6173475c82130d7e092210dc09f171507ee62b8e511c62027c149929883eb00fc0fa81fb04fe392a007c00f2cda119400784592cda00d41f58009043617343dc821304520b446218ca1193a315c2148c330c4616d406585d307b6249c2168f8885a302ac0048319027e02ac1f5800905a236dc5dd8e511c96358c04f82cb004602c43e887f103f60c2416c958085a3084c05583eb00120b445d58b9f180a301c13f95ff0d7e22d2168c21307d6002401182d11bda3cc46d1809f007e174c13f93c085a3008c1f5800905a237a41d48da085a316d4011821301560fac00486bf0492353c7a583db07863e24008c011085a0c241688002849316d404f862301621f443ea88810f76193421685f707b63e2210dc00f08b259b40558009043610841248bf51c760dfc78c8f1b021e0894235923f2cd608a478e8d5b19ad1086007966d08b2086c055800916de328464e8c570852089408d966b092a305411494a503ee356c646952325b223ca124c0ab0012))) (q (ReplayFast.packedGroup 6 0xc3c9e881230e9e147c19e80ab023e0bfc4068813108621548d88a8b240a136c3878ab2823f19bc08f8a1f05362a641b38a4711be238452f8a8b132605641b1914d101a05d4422884706022fc4411881b0e1a0c5c1af824310c1047e0a1829b1332003c3b3899081572a0453880ab0286263a055c36705fe419c406870f1086430455e40a18b0a00240d581531c86469491294e48107067c2c2806300120dc401681df01963d1c0ee86e900f6020c0d581531c863d9c8df91f307261a941a589328107003c03d945d2922050c0318f592b1a2284914808307260dd49888d22810700b406580090696354c49988dd0769018e1b8802d03ba002406586e9001e0fac8d4817100c6067c8dd82b31c86312c8f7406386e2032c0078009235205c437486890d0600b40ef86f100f6018c91284b71f76256c9eb91610765018e007807b28ba52440a1852500120d9c91480630e0a3d0c902833d002246e40fe937480c7003c914807b28ba52440a1852500120d9c3a7833d04ae4812016c00901961bc403d83710d4e1ee401691870062076497e837903d64f449128123248e01ac2cd92b5002a0ba400496cd102e1ee497e807b169e0c0c03180691b323c5c7f48cd480d34a8c53681d116f248aa031c9a510c610e471c402d8f72002406586e900f600b401a93ff035206ac37a81eb0e9e4bf41bc8f750b2e16640fb81532332140c03192690a0e01a434590cb0f1e46949f292cc80d300241da839680c700d40f585990356002437491a90d1e30bc9c091a519064f94078402d8f72032c03d800f00124ba4034802d23520eb2016c0690f724ba41b8895b0012032c37486f100f61a9c1f5811f005a053c51780a102c6018c04190cb254207dc8bf897902ee2dec0558eba829f047c03487b925d2256c00480cb0dd21bc403d819502d6053c950840715b1053e03d814e82d701ec00480cb032a047c03486e902d6391c5dc92cd02ea0f949e8898c82d705ac6008219259a4a845ce416b844a085c6cf92a12599047e08f80690f724ba44ad800901961ba4378807b07d628bc050816300c6020c86592a103ee2ae48bf8e0b1b82272c6b940a18f7201ec00491030142432c936411f80d21ee4974800901961ba4378807b023e053e0419085122d047e03d800901961bc40ca87b925d2049425a92c3269e047c1818e38823f095c78b822517e501a63dc92e906e24c5c4ad8009019601ec35383eb023e4d3c3a78c3103ee4bfc0b18063029e01a4865819515b22d3c0b5843904ae34b20b5cb89044a34d208fc7b925d20dc44ad800901961bc403d86a7001e0fac005800d0042047c9e88125096a018c8d481e301f20e340fb8ab91a2233ac60d80ab1a29047e006800b0f72256c065800f0012047c48b816323e614cc88180f30c3a0de208fc07b14dd032e03d94d50c2a184cb2687b910f6256c98b92e90016003403183252db651ec09680f301fa29ba031c7b9001e5174919949113c60ab40a18063170902ae21c8f950b6e188c9f040a1801e01eca2e94910a4a050c19e800906ce12dc29988a1245248143828c3106f208d497f4083964e251a035c02f0105019691589ba8077003c2228277001e4b3c3d2896880532f445e5843916c50046007945d0682304a007c009001e00440148ca5199a00440048029001e32941f58c4301562dbc0df807b1922009c050806b27fe00141098c57007631bc0bd806513121f2412087d6814302ac004802916de046c62b406b80520044004800f194a06fc648807b04ba32841f58c430c462bc457980ab16de06ac0d4813f27fe172c1098c57007631bc8ab817b11fe26244cc8995141248e4092812d253a328c13e827f08e2264c7b38c332066138c35296c7297100ee0078009002200a465280ab16de097422c89a309c900a6014825d002204fc00780ab07d600241b3803b1756302c0c4809f0c463e3c0df8bc517ea2d9c5dd85b70ffe045486f818d08820d74428403b821e00a41b8803b0022003c004964d27fe1ee479a8e570d7e119a01dc21306e200a412e8011027e003c1f5800906ce01ac7c781bf007636dc7028e3b06f6027c311811f12ad00ee1b88011001e00a4109806b037e008c12e83eb001200ec01f80cb1bc610e441983e5000637a43e884590f8a496c6e4403b86e200440078029042601ac0df83eb0012028404f8d4f1bc608b441983e5007502861b88011001e00a4109806b037e3e3c12e813f01560fac00483670142353c2358d6d0c460b2c419811f88821ffc1f1835d104d02860118371016200440078029042601ac0df8009134608b48ab80a128aa255c75440a19f46201c008807b037e00a412e81ab035202ac004817b15c20b54b0185fb113e0962035c3eb001237cc72b80a1013e086c76187d10f9a3e8c0bd87c51f6a201c49182d5141257fc66e86bf1e7636a4b378f34805309740558009180e3944008800f07d6002408880352cda124c6f68f39037e086c9ff8f1b0fa21f3410987f10f8a3ed400d8da3134608b475f8f3102f60f94035401b807e09fc00d401181560fac004837104f2047c0b58011180e37b47288da3043609fc10b803f0fa21f343f88fb500372c240fc401182d6047c007801b06e2028413c83eb001200443dc934f165a00a401086fd030604440bc8d4f1b361d0404f928b1b41) (q (ReplayFast.packedGroup 6 0x241339515024d02de0a7803103ca009c0a78047006202dc9a8820c816f0024013816b029e12f402395f5222e00c406a923d1dae048c665826705420934765801f0376057c951889d0a6202dc9de84ec82d705aca6a86ea82d700240138047029e49a41528266804f00240138ed70067053c3dc40278012361c0b580091dca009c5f08e1f02e2332c0918c7904ce00cc8ad8ede82e316cc3538b1082d700246c3802729aa2f820b1c28b065e0b3c0028fe31009009e0048027042e387a013c009029e009c0b183db02d63b5c06a8fbc82d7002435380fb0f060f84772816f1dbd009e004802702d5058e004814f0d4e03ec0b18ee50f0605ae3dc8ed682c7002407d92d700121b647758ff71c3d053e00486a701f6053c0b18be102ee3b940b5822902e2361a0bbc00902c62f840a7826718f2387c10980d501f6185c1168fbd1b0e3b5c0b78edf024e0f847c980671dd659043e0416f80121b9496b416b8012058c5f0814f04ce387c06a85eb04764b8c6658127097a4b5c7de819302d5058e004814f04ce387c35380fb045608e46c38ee52d46332c7c981230dd5053e004826718f2387c353814f17c208ac11c8d871dca2fbc66581630ca5053e00481df03ba387c10980d50d4e03ec16a8805110205bc772814f25ad05be0b785f682e30024772878308623b5a0b7c00907b60f941e08ed682d73b5c0b78eea82c7002470f86a701f6084c16a88051102035459a8fbd1dae058c37286dd02463b947758be107ca2b5a0b1c00918f23b7c0968435047229c41ef8ee482b70024afb40d580123da48698e93007217340f5857723963ebc06a808b00e23b444bb40d5801210b407d8f6918f2035470f80030fa21f147e590d3007217340f5821304ce12ec76f92d717c246040a789051dca361c1f3806682af002410b82251b0e5454772414f80121b641168eeb2c7e361a08fc215061a2712086c009047e0afc6d6904d1c3d038e36b948b0981032e53093e914b503160e08a7109162a0a055d0a31529029e00482668143502c4da408386de4b0203dc0090f4e06e41ca86910ad61e7403d8989147a299c944907b14be22e445f84c90a421c3c2fc88a92092280490d937320160f1c1ee96d10b4501ee004856b0f3a06741b5807b130e4a24523870f253a3b3c4fe873f1d1d01ee004909f1ed6266c3879289153501a600487a70d221e744e08aa7153e4b045268a6502b6429c38c819d117222ec63d85f910364a2416c885b15320c54290856722e1018e00481b0807725a454f402d80121882008c0090359003e0049491031d0026007801128be0044007807b03c60dcc01d8069137a2a7c530875d0142002422e900116720434412806280130284007801106e200ec0348a9f153a078c1b9871f005a160c004838b01062b54053831f015656fc229906f0b821d2c2ec8b9a8157004456a89dd0f72003cb3c89bd00f626540ab8a9f153a02ac74c8a77089a17b40e78e47088a3f2c50540ab8022003cb3c8a61033a2a740838533218a19dc546869f0fd618cc1ad84ac814f1ee4008800f07d6382c6238e111b5616dc04f86bb0d5619047078e1321be0f6c74c408386e2004400781e3071659e401d806914c22a7c3ae89bd00f626540ab8a9d005a00240ef834b22b224cc22691d7039e020a050c00f00220dc401d806914c22a7c3ae89bd00f626540ab8a9d03c600b4004833d068a0d047e7900103be4564499838b23ae59e40e7844d010711147e58cdf1d22100a034c03b00f602840e8800f002237f44df403b801e078c1b9807b00220d9c1c6838f200259e403480832146028405381430682467416c82ff101a204c83c88210fc60c441af8885052a00ec02b834301ba0492041c0690022003c0f1838d071e01ec071807b01060282053c011001e0c8c53240a1802251840074083802208bc00740698022003c0f1838f2cf20e34800819f06e601ec1f58367153a4b3c297857501c647c42308a6116720d04031880d20f22084421903d06220d7c27c8297052a031489284430665018e1b3830105fe1c14986402d8022002413c85c70cc9004612e8371001201ec06586f10dd200b40ef80630142020c034839704ae003ca48807b28ba0044409885507a50046007949100f651740a1800906ce0c1418382d7067a00449b591b880d319bc240807b001e00240f1871f0d160e446a995ed22b21c14b0285090a3e2cdc05380bd210a48941048b4f00d22a344ca91b1274226b2034cb4f001e4b041be8069083646c44218ae6814f01ec8c640a186e200240538fad04e5020e0cf806306e200b40ee800901961ba403d800f07d6020c0f1867f0d161e3c05081af015656848f740ab86e201ec01681dd00c6002406586e9010619fc345800f03c61e3c050958d219628bc0ef86f1090202f405582e323061c1408f8a81150e263c521919d14b5047e345866f00f6047c54591b1108a203c1b38a4714be264c1a0814e823f01ec08f8163132229748ce8a4482c701ec007800906ce1d9c8d88845101e17e44d6898d1312261c81882d9067a0c020a7c2d90601047e54891b1108a17e44d68998815702f40cf837100f600b40ee80630012032c37480830cfe1a2c00781e30f1e02840d785652b1a22840ef82730de6432c1b982130cde1bc424086a706ce41a4a7282d72c0a) (ReplayFast.packedGroup 6 0x332c26c878d1eee1e2c09e816500a60ac41a6938a80a71e2c23a85370a39011e26c84fd027900f60048e1f008e002401e8e1f00463bac053968321ce2f82023c10b199500f60048c79022e3b7a011c0b50012011c0138e1f0046433400480230126387a011c00900a6011c01e8edf004619bc01386eb0dda401c1168be1197631e4a3f81131dad024e004803d1dbe1ae40298023004e247c115822d17c2053c7724053801200f476f80231b0e387c35c80b500a625845f040538012361c05a80531c3e0a2c01e8edf0d72011c33780270062401c11a8ee50dd63a5c49780b71d9603240498cca819300241538266816f0a2c08f40b58012387c01e8bf680a7002470f803d1dbe014c08c8c7880a700240238cbb1dae00f476f8e1f0d72008c3378027123e1bac41a900703d22f8401083e11fed011e004803d1dbe31e408b800900a6011c6c34053801231e401e8edf0046387c35c828b059e201440187f10f9e2ddc000962e808f387c0048047007a3b7c011866f004e1ae413382a300a60a3c76580d50dd6252a029c911142e24ba023c00918f200f476f80230cde009c665809d08be040c0298d87008e2f8470f86b90522189463580cc808f00c411580b6807b002401e8be11c3e008c013811b122a0024011803d016a2f8470f811b008d02d60048be11c3e046c0138e9702f623fc7a7813c808f19bc11b82291dca02d46c3828b28021e0c4658ed7100200e42e681ed059d00f600482670012387c01180c918f2011c6c385d5020a03bc66594bd020202743f787cf007903be0048031046a4d3c776802712ce4d8c20483ff030a3b5c68f84ed022a135a023c00918f200c470f80230cde009c5978b310456011c7d5933525f614d41ed83ff1dca02d476b85b324be20a4404964319960e740af80ee820b00240648c791c3e04143f787cf0212332c080809d0079042600480c918f2041446588011c3e0a2c01880230cde009c02182cd016a08e495441058012387c14585d51d2e008c013925724ba3b2c66582a7022a24aa064c0090062387c8038ee50ba24c3c11a822b1d2e361c0498ccb04963bb44f9887d1196495c9758eca8127002493a87f5105227cc8028eec807b00240588003005610b491e8ed68047002470f802317c200f474b822302dd00f6004802317c211b400480931996387c63c810100462f8401e866f004e165c2e08ee5016a48646c38fab069a204201ec213261d008e00480931996387c63c810104ce0a44109803d0442089410b80231d2e3b946c385c10bba37148d181e70012347c76582131f16024c6658c79013a19bc0138105049e16ac064831b18c903260048ecb004e230473281db02621ebc3ec80c903720f1437c87dc820b00249cc81cb16860f12049c0090426024c5f08e1f02ae099a049c009004e084c01893630086024c29a8b2f1662387c133839d02be03bc6c3821902dd03be1518b6881ab0a8c01380ef1fa60e3426c40b78212246a029c041053e36ca019c0092ba9009e00480331b0e009c109805280670414013c00902d600cc6658e1f016e3bac148802701aa3b9405a89cf043208941118d8717c23a5c585859708d903560048e1f02e2361c029821501aa3a5a0b8c00902d6009c5978b311fb105ae0048e1f02d6361c029821704322f840b7d4d51dc9014e00480331996387c05b8eeb05224974465880102de02d463c8053200e2b7a0b7c0090066332c05b8eeb24ba232c4008e1f052203ec169416b804e05ac0b789df020b00cc082416f801231e40198ccb1c3e02dc77580270d7202d476f822d0b8242dc1ed840b17c2079c3e194cc82d7002405b8eeb1c3e009c109816b0d721adc05a8edf1dde42dc3a3840b1d2e08845f0416b8012084c70f802702d642dc772822504462f8474b9503256905ae00482670542387c96b816b17c208941108ee50e8e3a5a0b5c033004e00c404484172671053e1f38ba90bed02de00480b71b0e009c13385e3054a1004585939a825f0aa40f740b780660494a6a80b681ab1d1c96b40b78012099c0048ee50012387c0198ccb24ea1fcc3ed82890082009c07d8c79013a314c064845b03763b2c15486a10f1a4b5a029c1250067002401380fb1c3e014c0918be104ce00cc05b89f515da2c3c7c984710802173c7728ecb1b0e089401f8287025d02de004805302462f8463c802304ce387c01380fb165e2cc477580b7016a17040a78d8701aa05ec0ba8e972346347a0a7c2a31fb1035610b803f05161fb205bc00900a6099c052812317c2387c01381ad0c4202dc76588ed051e4ce47908a22816f002405282a714460a2c6c3804d294a317c74b817b132d014e0048edf004e014c05b895f0f623f2c0b540b7953a503c53c8fcb092e2a12029c00900a600cc76f8e1f004e23c405b8ee50d96035205bd2110259014e00480331dbe387c05b86b900a63bac772814f2ad618643a38d5b1d2e361c10a89d9093a27720a7c0091dbe02dc76b8027029d05aea088a82829f0024ab58ab101b23a1ca088a6c816f00240198edf004e02dc004956b01ab356406e9051267102de0048ed71dbe009cab58009153a2ac406e9339150a5c449448ab48067002496b4027816e00cc0938033016e009c0a78d5b01aa1baa019c00900663b5c05b8be1029e12f40b78ee507ca387c11289d681ab))))) (q (q (q (ReplayFast.packedGroup 6 0x61489e40b580f61e74055861518261c7c0f1810504fe02d465781859aa20e42082c07b0f3a02ac30a8c1323d2078c38f949d04ce04fc52380b3033e056c1638c0d04f62cd42a6856503be4654837867f2df23f148cc825b0e0643f438280bd09ba21344218a5106d628f2059c61500a6584c1c8876323521974a3583aa80f701ec1a880b2816b14bc3ce8c1301563a44444913c816702cc03d89af020a2922059c07b157202cc13d884b00f60044904905300ae04fc0ad819f149a29245218a45130e14a424280b526ae2954434815509f6210cb8281c4816b1e74609911b015502ce09289d10022036c947964d172501ee0598011029605140b989d100f6061443d87b9105e4e149a785970b363c0479e820b14220e446ca80b505e606a40f4821f03dd02d65df8e691cda316c6b38e6f087202d2098d6950d2101ee008814b02e621ec61491791fa21ea44d7806900f62922082c1d1130d02ce29b81a4804b041407d826f04e212f47de802503ae1b9436e839b00560a1c0d980110ba2187c666818f11b229c454383e502d6048c098809d01661f447d18f990e0e21ba082c42d086e062c8f08103820a040c01140b5807e02d20dbce2917620f9471340aba8be02ac3ce81b720de158406441b7846206dc05587a503e2056c4e041f1836e1e940dc945f056a1e3c0e98445258202ac2bb945f0a6e0afc0f8827b20e909a60ee8262801b004c0069199024103de016882e806f04cc01b40ab815609a4960826914ca02ac3ce945f05ca5ad415a838d20022aa416c80f72406397c1778df481ef517c13480f7153d0bbe36181b685cb14bc29985370a120bba161c54d0ac206aa055c1b704ce0e84a2f82b501561e7429b96b5036e12b454f8a65093a0b0c4e0838d071e069444c900111d207c416c91b3213638046fd42c3856a1e740dc8c7b151e0e4415480a68157517c3ce906f0ac2153416180ab036e12b4172806328be099c3ce813f07422a7c548901114f603dc8b142e5a8be1e74837855d2b8e0ad413383bb028a052c38d80e5072247d444c40e582960514072927d2696317a161c1b704ce0e84af4828518f506de1cf826681ef03dc3a087430586428c1728267060606dc2ba87130f3a133414982df05ea014638f858300a2475a17ac575099a1c7c960819f084647da172c2c30092428a161c2c301ee13546988743056a099c3ce946103a20e7c3d289c1071e056cb5a80112332096c05342c3a8be07c61a78fcf069a400407b874304ce1e74a68839f0742299416c81f12cf257044a741f19aa2004207bc26701ee0e841cf40f783e20bd407b8619056a0c0496041f185ea1d2c07b8619056a1e74306860123ae0d341348aa303e20e3cb6e8c7b011253820f8c34d20020ad4aa38fcf0f3a59e41c8953f03e20b0c0d2815b23665ad43604269860a08c6118826681ef099c07b8231876e2a7207bc26705fe0c142c5834d20020d3c17a82b514ca1c6c16c80f7071e31ec00882cd04d103de1a780f7069a0b947e790010e960ad4b3c8391046207c40d2815b098e35a2182c26706071e941cf42ff84ce0e7c17a8237056a0bfc3d292bf06030e341a842ff876e099a17dc7df21f10bd63ce871f0e9a14dc65796cd1dba0bbe13380ab073e0e844cc92c10286067c133839f0156032425685a30742404454f896925824cf4548418b887209c413781d6801300240c542ed8012338202dc00900b50ba6004864285c7002420242df80122ba2131c00904c506de00481b685b700244b742d78012346a169c00927e10b4600490dc859b0024a8142cb80122dc2163c009206d0afe00493f2854b002437342a180122b1214fc00925650a660048a56852f002460e4295801228fa149c009264d0a460049200851f002455f4289801243fa143c00915750a1600492888503002414c427f80123c9a13dc00906d909e60049176804b002401242778012283a139c0091ccd09a6004884e84cf002478542658012272212ec0091bad02be00480ae84b300242c742578012372a125c0091a8d092600482c681ff002407f40178012005a123c009187d09160048d3284870024a6d42418012599a11fc0092c3908be004956a844f00249244225801248da111c00927110886004827a843b0024743421580123e5a106c009185507ee0048c7683ef00246c241f580123b820f7c0091d9107b60048c7083d300246bf41e7801231ca0f2c0091d89076e0048eda83b300245ed41d7801238620dfc0091b0106ee0048ed88367002471041b180122f8a0d7c0091dcd06b60048ec6835700240d941a980122f620cac0091c39064e0048e94831f0024711418d80122f920c4c0091aa9060e0048e1a82f3002463a417780122d920bac0091add05c60048b9482df0024624416b80122eba0afc0091749055e0048e06829f00245e34131801232da08fc0091dc5045e0048be6822709ac137802282170dbc1b48a6a821305a45dc41058012041485e8c74820b09c495e41039c7e09ac64940ef88a6096206ac00918ee09bc55d40cd93624b1453040c98012462203fc00900fd02de0048aee80a30f5c28e80510bd102d610f92d0812732441328de280a71d8439240478012063a01ec0090f4e01fa013c68d0dd9008e00492d7007a008c7758027165e2cc426c878d1d96011c7bb890d0376) (ReplayFast.packedGroup 6 0x343098533230e24c2006c097053e48f4008918725fa4362002c001001a1b84002865d08d9003632e800110ea1b542368005a30e1d3a000c615001a1a2401d834f000200148bd8fad046a001441881dd016a00449668e43056646ea002c6d70d06171c218907305da19aa000c03b046a1854378800d0d060d2c3478001000a077c4d990610e9a14cc8a78041098200448898fc51191010611082ab0249001630a8001186200ec11482350de200341a7834b0d1e09f4013843125fa0b6c97f836f0856266422a814309b212ec1f44001807608a411a861504fa0004218871b05b5000605381dd001a2bd438886fb0b9600ec11482350c2a1bc41a7834b04261a9c155824d0552001496684bd07860002002c19f0399000613e80fb158e04c414085a3036e0b3c40288030fe21f3c02880530002001401f804101622d6a029c1f924a2164c77e8c8502563bda028c3bd172d00ee00686890c2a455401d805123220cd429b800d0d12455430a803b00a2464434180270b960cd4b0290610a1214cc05386f10d1e2c6411d805309760162029c091098101463478615004e1edc6da8b19047500ee00686890d06455430a80270dae4eac43880510e6245247a187550e2200ec666866b229e0bb201dc6d70a1200ec11d937500b228dc0294059a7ae004201dc1dd055e0ac495a81ff1126049c966400d8c2a1ba401d800d00a324cc9d586150a6e2d7c8a091b90e3a483c32a8fbc801b00ec30a9155126600342ba852f20964642006c6150dd21bbc01d91552756009ca358955237234c438e8509001a014402c809182464574964805280b3185401d86e92756455469891b9001a0144284802722c2416c029c691072a033414040518c2a46f4374910100a21bbc240863d004e077441884c100b202448b092cd01da11fc20c80e116ea04f2006c00d0cd501469d58533237100ee30a86e906960d3c029803b0e8614148f1852f00a245ec071854d11923f1400840e38c2a1ba41a78053007614bc028826881c35174a48814303150146028800d8aee00440068fb90595014e38e872123561954028c3490f22005a01dc34f0696185437480270e9a487c02980e31e8e5344028946b0b4206a401d80ed15f211fa01dc1a901c21ba44188585042609f435382350452077415c88cd218e036c50283db0366099ca2e813d007607549ce41b383662eac5b78bbb26b230220d9c1b31c9632746f492e11e6506ce2fb887d10fe232c3e788671a9e358c10d8c3281c303841268f5c8353152c163418ba45252448be923281c73334008405380a60d2c0138691072a1c6c140405383ba185437482290696009ca538395056d014630a86e90cae487c2ba8fad0b560cb41eb82de804f1c7c3d38027031618543a6875500a251ec6a8931680a3014434587a7004e1c7c0c586150eaa1d34887949d0b0606a40ef87291e8e5be41c887110366014c07181e10279038e0e1851d009e038c07941e1814e08d436b80fc8367009c3d3871f031618543a680510352077cb7c87110cfe5274071825a80a7009c3d3871f031618543a6910f00a506a63d381a880a3009c3d3871f03161854028874c83531c6c66281e28317009c3d3871f031606a41a881b30e9a0784028d2d32b7e1ba42a68761243e51ac02882de83c3009c3d3871f031606a41a881b30e9a205433f81e1243e062c0d48351102a1e9c013871f03661d3433f81e103d21b5c34585830e5252c47f9831f0a3a4d54113954e83d31c6c96d81e384ce005a0f0c2dd04f106ce3d387410c0e47fc8a941a98316009c3d3871f035242443a6868b1ec906a60c58741004e1e9c38f802d2bf5062e013913d018b593400840b5825a1b5c05340a1854a011a01ec0a114ed009e013871b007902ce14d8a7514b229ec94e8a76804f1e9c06280b50166197c2bb8027052102ce06280b504aa14cc0f080b2818b14bc2998c9912ee062c32e865703521b5c06280b283531e9c39485370a0a4b4c83f8eaf244615349a182c723b5062e3d3822107ea14bc29b868d0d46038e8cc8010816b0c943d380e30e8602d432e86d71d5d038e19285330a0a1e9c38f874f016a197432f93870dae195c3948b9b24461574a5280e2816b14cc3d391a92416453c1ad9377014d02ce29787a7016a062c0d4874312aa02cc08f8eb105d639f20d4c7a7031614cc29793c3016a02cc08f8f131e5a168c08283a50795062e05a85330a5e1e9c059920b0c2a1d2c12240b58a6614bc11187a7016a047c78985a3020a0e94946836b150d02d6299852f04aa14dc28f85090f4e1c7c13381e30b460414066838d058e205c00880b5025a1594112813f00ae077c0c595f30e0a18f40d483a5251a2a1c8ce898e819b4b041b580cc816714dc27e85330a6e078c12a81e104ce04142d185090f4e1c7c09e81b30c2a02cc90586ef033e411c31e866f03d2531400341e980be32542b6898e83670d4455c82fd156d06a6133810509ba214c42b883f0f7e448c4ca89910d02263a082ca5f06d62a62029c6151e8e47a438f949d00a609fcb098105262d014e38a85a100a6212c0088b35005a0f648cc91f683173f148a086150e9e32bc3a693a308da08a47dd9215274625dc30a96cd20b61a441ca828103160ab496087691df1062e7818efb17da0f942d14185a3560b8c83041058e52)) (q (ReplayFast.packedGroup 6 0x1a6087816e807f04c40b5811502ed001635380fb097612f47de803d036e06bc01f816b02ee0764002802b02c500fe01f8069032a1e0c0eb406985160fe45bb405180761b8c01186dd01aa014401e806b07ca01a425d80251f7a079a035c16b04de05da034c1310dc6008c06a83e5023610c40eb4051804603542d786a707b612f4098843100a2174c2f9887d10fe232c432882d00d2219c15e80af2952075a034c16b03b205dc80b81b080a305c40c48111041900ee09682490261003601b8011008200bc0a9803b047e01ac00687a90b061c7c23d8095042a4ffc0998f7f0ea5003600892dd0082004401d806b001a00dc14f805121b2184c25e93ff0f7222ac3a940518082004401d806b001a15d410e8073266100ee0068153007603dc01b8011008200bc09f806f057e0514677814d02fe061c1ce801f0a8e152409480970f4e1b9437193ff25ba238c126807b272228447e2809100d25a84062833f00a21db475b40c5a796277204bc153006e00443d4871f27fe0312006c181008200dc04b800d018b0314477418180820044017803b02a6025c0a2823302fe205c0a681310e5e1c7c391871d0f520b9c98d80690d220e544ac8afb0e1e46b204bc011005e4d9c04b8575221a07aa0a9c037002227bc02040c3849e030a07bc01100821e7401b89ee81d715240d5403780820b34008802f00760d4411f872300d6096407580f700e600dc1ce80a5026604dcabb9263120a0a9c5c040f7a46a155407b4037859a08fc008802f025201cc1fb840b043a00dc9db826281d700ec0089523252e432c0a985e6808300440c980eb008200ec0c0835102a63dda0c0c03b01d6064c00881532a4503ae0c08193002200ec05281cd01be03ac62f92cc830301040c982c30022070c0a2814b030200ec0528905039a0a9c15591c90262223437a81e11e9e1c7c34841e18f360cec34841cd8326004401d8acd201d070e0208193002200ec1a880a502a62414391802d0dea2e020dfc6e30f51065e0c98a39037901060208193002200ec0a9d2eb044903e687187a8808301040c980110076029407c8ed118be2ae401693ff10f651bc47b40f9801601340258339032e2ae2020c19300221ac4098812d02a6087407c8041005a34f207cc03b018a45d400881930d6204c4096827b048e00b49ff81eb0f723f0c2cc90ad2652403a020c4bd097612d40df80a5120a03e4000879d0dca2e4c62f8040837f029c37186e11e45054e35881310326004400580151096012c0a980d7032e090c054821482a7002c00881930096013c0268015066206fc098888d253e1a440cb871f053a054a0dfc193009a0cc40258015001625ac508819706622ae45e48e091ae2085c4b28fdc837b3c049664193824a245c0984175849e4182061c0fb1ea20cc40618a1106ed055e4c78641133101460c98157043205d2004c051001106ee5a78649258106be0d881bb07ca06ba0dbc171037e0f940fb41a9897a00f20d2c0332bf1050601380aa827b01e401e4131927606dc4a681a5026205044a58949002206a49664131827a24ec0d2894b09b202ac4a689490ad61c7c0988577036e24340e18165069a06f4a4b9577284e12ac49584d10d2a0d941d841bd9296252449080110353053493941a5804e1362098c4d91286069424089490262121412a8944834b25240db890d035206f40d28d79126906f60d2893509b2252409f80270156070c0a681bd1ebe251a0e1c4fd09b106de0d281b68383067c2ba81aa836f279c49a41b3879a00f20d4c1d111fd0696184813c8317120424c80e282632b2c1008a82820f13340838fba8257099c14c4089811200f208fc52121ed03de2a381aa81cf104401e408d811a00f2071c9fb0079002614c86e30011038679f80a6816b1a9c3d4807e812330641ca8393102e069c0738c5f002100f60488027016a290401e8a7714f615ac0488a7d24661d6c38c80e1128209fc0ad8cc914e254d453981c12be242a46ea8a1881c302d45208a7d0e3200f453d8a7703aa2634af48f7719920dcc3d0815b181d02d601e8a7b14ee432c0b692972a4629f49198a59275a28641b980b5128207544c695e91af22b6c53a40b594ee056c99e8a712a5629ca01eca7b012229dc4da803d03a6009c4a08a7d24660a1402c875b14ea33240598a71016a29046bc813f0b4651c205ac70f0ad641ec1c287190eea22e43d084332b1502ce2bb80c909765022048ca7b012226d40cf81ab14f202ac53b85750aee29d46648a7123f221ac454916d14b1024653b81b903a600f44a08091050a290453a80b31af221ac09f85f92bf229ea048ca7b015629dc29b80b5034a26d40488a58816b2504a1b81d3136a57a453a94d914b102ce53c80ab14ee29d4876895f1242504402c9144812315ac0e98941050a29d43878f6a80b3052c0084053857e3d3a028c6df0dc20142007c3e503f500160ec843902ed00060138001000a1ee496e82dd09de33f414b800e800b000407b800480a3076c08b83e1023d01064ee89e113b2276c4e980b3092e536201dc02d048500160008005001b00b49a7400580761ba4347800d000a00040208c3100a2130429987b9082501463dc822e80770004062400d80021bc4303938500210016002800d29aa1bc2006c00d00765354166874e807700048c3400d8002) (q (ReplayFast.packedGroup 6 0x7a6257813083cf12d40984123824604c203ec07d0261037e06f813080e301c409840d781ae04c206cc0d9026101be037813081a7034c09840d181a204c2004c0090261043613e810c826b0e3c09a41db8aaa11ea049c09303b5006e10b801a83c725b400741e1ac0e008a08fc567023d0766130821a83af1e7c36741cd87b613120e4c3db0785070e1ed83be807b105401e41b7881a00f20d8c40f007906be255803c832b12c401e419187fe00f20c4c3af0079060625c803c82ff12cc01e417787ee00f20b8c617007905be309803c8117022c01e4085810a00f20b5c605007905a6300803c80e701cc01e407780ee00f20b1c52d0079057e1e8803c82bb0f3c01e41538a6600f20a3c19f0429050638c815c826b160c3d9412b8f46176a093c285026104260848bfe824b186401e4087810e04c207ec0fd0227049c0984111814e0e740c9406185ae0184135825f1879043e0168af680d3104401e810f022201a45da411187be0f9c5d9410f882200f471e8bb707c238d206ec0dd001d042679283e51e25036e7988c0707ca3c6a067c0cf01b6044c0eb40f7850e044c47e81fa81bb04240b481c881b7033c08982711c6d033e6268c8f04da079a062cb43121502ce01b80ce801302cc01380088167004405980092bc2031412982ca818b003405980092bc2067c0d5857502b6077c062810f1a62403a062c011006a02cc0048cef033e06ac2ba815b1142037405e90cb2bc204fc01b80c52c7611b40968481097e14cc20983c701b615e40c880f7152229344cc8a99150e289433a932b0a5205642648fff09fd03de9358a8114be264c3208529285d036e01b842481ab26548a38a60818b0034008819f035615d4677946f006a34f4059800901ba02f4af0813f0aca056c07b8a2f0e9e3e9ca8b84bf025a08ac55884bf007a228406284bf14da035478840c5806e5a2c0c880371f9a1acc434886b22ea210c2fc80c5143e452c8d78a28818b0c4c2468858816702cc06240d5953a2a3433a8a20816709ec40b8519016611e2004c0d50011033e3c880468013004409f819f035615d42a480371096056c06d9535001a2cd4677803d2b6a033c38291991a62185401a85cb28f2390c83085a10d4a0f648fb851f0e7a1ba4377863d02460024ab48105252a4eb486140cf802200d469e839301b6033c0538011006a34f41b98cef033e06ac2ba800d166a00f4a9a813f0aca152401b884b02b605b48cc8e4308c6096c05e89250b3e12041ec8a2f23ee147c088858d10d221ac42185f91152049442c96e50582263a092c4dd153240ec52f4111806e2a8454f8a83151a4d84af78a20819f036c00880351a7a33bc0cf81ab0aea51bc00682c31096179c1c980cf1efa0b84165917b040a17fc0a340db802200d469e80db0f520e4c1a5815281b7056c008819f0f52179c06781ab0aea33bca378035218e34f42a4858501b60e4c087874f145e3f6419b410f9a62038206dc011033e179c06781ab0aea33bca378035218e34f400680db04b503de11c861920c9036e3d48d3107261d3c5178fc681ab036c09480b38166064a062c15b26020032059c19f035615d4008802f0246390a057c99303aa2a52055c0371279025e29793b880f714dc7b1937d07d901e629a803c806f050401b4053807a01e410e4037806e099c9ce8a9e806f025c055879d00a600f4309807b2042182425e8629146621c4045803680f704c40558053007a184c3ce80af18263d3403d40af82620754a2e809703a62f7c18493b280f70754a2e405380a6125c2529229007700ec098405381561e740298bdf00f654d40ad827f2c5248a4057949080f701ec0298bdf02620754a2e8097276501ee0298bdf0b0a025c055879d0e4605b40e0807b02620754a2e85372d5e3d348a083f080f7014c5ef81c1292202ac3ce953502b658a4057922880a7025c055879d03a2074ca2e81310a6e0a1403d96af1e9a014c39181652bda151c1f8407b83a251740e98131050a0f6c055805901660ab4aca9229292206e404b879d18260e6403d8ef5096a58a4057c0331871025e055879d0001025660083e11e2901ee1c09287144d016e29282fa8083067c008802f042900fe97f803c8077010401f84bb007600440648193001a00b42aa8ac9009e012c3d4871f2b2e267a020c03b0aee01ec020853702a60a4c01682372269010601d80410aee00fc03d80950896016c32c82690a5e4bf4b0487110c1d025601f84bb097201ec83685c100b602ac2bb815b014e025c99c80950a5e47c4b04963b1d22183c7eb8637049e0944afe83391422351204bc03f097227dc04acfbb045d01ee02d803f097602ac01d857702b601ec0a980c9005a02440ef8555009e035c025804d2b2e08ec131834b20ba0e445088659026902462bb802d05a501ee01d812480b700fc25d80ab008e016c00b406b84f61142034ce3307ca38f2028c52f1f923b4201fc12d007700c40648f91105e03247c89696804b104c01e400f80760a94011806b0862014401e803f04ce011c03493e3004a1b9400781e680d30a942188023045e5c4a028c03b025a0a94011803b097212f4b89403f825a00ee098803b023601a4098403b849205ac0bb806b04c2008c0af879122ea112c37086e3096e04ac01e400580761b8c01186dd00a20014098803f0236) (ReplayFast.packedGroup 6 0xdc0d58f8300de15540cf93211ea2026607c814680a7005404c8a3900a606f204cd22705720aec0ff81fd159249dc7fd4091809a195c00388a10b9a00e455781631aee1ee4083821d035604f42aa8091032501363dc80e9014e03bc01c85cd1aee001c4508015155e058c0838101073a035c06c815f0096013488580a7014a002412f823b035206e406181ab0132160c05483210e5504060778192818706e43d480c2802b00540a4812081d303bc00388a10b9a00e455781631aee02e43dc8107014e046400a815f029e04d42c080e9037a0b0c0c9824b023a3f22074c013218e067c0748100829f05c401e8195026b004407ac2150326067c07a4119800e087445040ef800e22842e68039155e014c3dc4007800e0042061c6a101dd02468308fc8800f030c0dc8091002a173401c80b90f72041c86b84e1031208540ad82c30aaa001c225811900e2032c0538193006e095c7e480c51ea203e46a24119802a085408c85550586056c00a80a703262ff47e48197023b3d44062888c8233010c0ed80a7039a508c0ba8256800f02e401c8091002a085486b818909c2030c0dc87b90b9a409432c8119094e0474003812fa0c2076a08cc0710259030e04880b90022435c0c485cd0072072404880150172030c32f80a704664ab410a815b204a07bc07ac19701e9030e270865f0f72029c9568091002a02e401c85cd042a064c0ad81db00e208ac23686ff01864182080c037208600245ba81350f5102e62e680391aee1ee41498acf002102c63a78fd10f5102760ca81b8805757f40a340299332073c4e04021975a1e640108ba3016200a44188bd080532eb401481b90d5e1afc5e9809d179d00a6080802b0d4e02c40148021174620c45e88b63029e02e43b68bd50ed61cec5eb4101829e00845d180b110622f443538b63005202e43b58bd702021b94116822301f904060588b630052000c7d188070faa1eec0a78021174620c45e886a701721dac5eb8bad179e16bca808bd30dba03f4111821305a900a60108ba3016220c45e88b63085a10dc0148bcd0b9a00e455781a881632d8c0a7826b1759008611e81e3004202c4037814f06aa0d5c5e48bbd055e4f4a058c021013a00ae11d800c804300ac5e68bd3047a2eb45b19393013e084c4f487fd1f4602c4010824280572f4c5d6823d16c6029c04f85c713d21ff47d180b100060084015842d17960ff45578bcf035209ca04ecbad029e2d8c135811917a2029c04e8bcd087a1b1421b81b901721b642a0409d8b82053c13585d70db627d40dc8b730d86040404e8bd7025e2f241468181048a0ff47d18bcb100e255c56f8213134d0606080842d0302000c4d38fa30426201c56f4119975a053c5b1826b0bae18a436a811904fe07a45b9847115da0a0434f8ba308960acc04f8bcb1f0e09d20f4c27f02321b5431485bb175a053c5b1826b0bae04040018fa3100e0a040c081e9134e1a7c109827d15bd09fe36a85bb04fd0a062dd86d5244d09160a7826b04823d045e580212019046636a85bb175a053c5b1826b179a0464122800304ff10b49134245975a2d8c5e6811902261b540dc86cd17ae18a412287cd1f6a09d65e48bad029e09acb37883117462e3c1aa882a848b0acc3da424180563d02111cd5b04ea5454111416b9b62060c1228dfa828f05ac1204133806a410c0998f77028d05ae0b5806e84f30b141b58a2482df05bc0ca8204800b1b8c00282778546029a0b5c16b227509ce35a81b882d70d541a98dbc80a3133438f805081330e4450886a3013105760ae816b004909c654990a7148909be7e480f084db01bc1b5899884cf03bc37481b884c3142428c81b684bf00f407381631141096e24d84a5150509662eb89a684ab022c096425381123d3a123c36b13c109161ab806e83cf079c0dc42238d661bac0dc41b1836605fc0d8406f80de298210bc16f037105a60b4821680df01bc0ea82228463075400442298f724b9c9ff91ea844f15bc890406f94c201bc4c44219837205bc10c406f80de2bec113815b14b5089e532803700de2becaf48a5f044b127c0d2d0ed10d617e40d24027804e06e2111c00903a226c2110c1a90371087e34781b88197035c0c9406f8022052c09f812714c200dc52f806f043e088452d80cb2296317c03c815f044607ea110c011027e01bc0938a5f04f6298401b8577019202dc1108223890249ac5324221a04a044c228865f01b20e8c0dc8a5d0922047a065c011027e298401b8a6524d6120406580d30225087e38d800e80df049c52f8a61006e01bc04480b72296296a10dc08d2b21013e07f8249009e11bc0784219832a06cc0db421782ba06da106c34b0a6e021c4fc420b899a0142102c153036600f2100d11d18bd07ee01e930b036106e6531820103f600dc54e81b9154a1d7c551839f040a2a5c29094d90512127c2bb8a84837306e454b8205953a08040fd95e9077106e601b8a6303f606e4102897518fa292c551827729a209ca102ca9d0772080600481fba672262c1cf807e81f703ecacd41f981f63de20fbc0fb2419073607d81cc811f03ec04741f181f6130a078c0fb01e103ce07d80f2826303ecb1840f581f603d2096c12d026104a6094813083030604098417f82fe04c20d4c1a90261022e045813080e701cc0984089811204c20f7c4bb0261)))) (q (q (ReplayFast.packedGroup 6 0x67c00980f30389014e01b80130002014a060c153027a00540af40bf800e01b401b83ef0025003e007836f1331020e003806d006e263c4cc85a90106264a05cc0b9004e266a05cc0b9004e2a9a05cc007006e00f4af48027153601b40098225151101b603689948107070401e4079831e046c0c6406d807a009c54f8aa10eb600440038a831eee0dcc44c80370026052c0a291f514722a342448a20807b020c0038037002602e44738a8311ca26f42bf8027153e2a842b8875b007a4d7452490950e3222e445d88bd117e17e4454884900922a5426480790eea1c3c29e806d0c8e2dac21983a7085e040c42f8a8d033606640609365236213c426e814105e2132a03cc007006e009c5508a9f212a22e44548049152a17e45418571074601b6387853d09be0bdc1788f8c807b001c0b2834d0e4600f42ba814d1f664ae446783f2807b001c05c802715422a7c3ad8a830ae226f40098a95099201bc0ce939f017e288403c803d151a0304036820f0fd2578a03cc00700de2a5454f8a830026096c1d280d1002a030c54681f900f1034601b8013087e467a061c4c90ae200dc274821f140610640728d78817f001c05c89bd004e01bc9cf819d152a1c8c0b28aa1153e1d6c29b8a83006e004c13e80bf26825b241cb8a8d007a096c1d280151dea334459d813a807b14dc04e803c8173001c06189b701a2270401389c3025202e44354129800e004c4db849f006e43b402489ba81a3030c4e080070186005490789bb006e004c11289b68187074c00940b9915200dc3ad864906de512a059c0070ad615a45434083932a004c0e9897280f30fecabe403d82ca06cc2c0821702060814391834d1e920a7476940138026002403792c1000e01e400a80370026002401e809b06d6020c0138691072a07b420381e48137009c05540838eba0dac004944b114e22c44109049010625cc4c3819d2919020e003800923b2074424089b71186047203cc079001e004c0048082802f001c01b80b3002d01e6003801300124b041b781bb00972ccc0114047800e447a009c013000e00dc093800d0022021c0a582cb025a02cc110807b0386011a009c00d0022012c0098ace80970034043812d002a08840c98011028a052c109803718be04441ce809b00f6012c03c80c32ad248ec05c40c78022032c0688c5e807b004401e8723001a04040178128807b031c01e80092509061e1b7800e807b001c004803d136e031c96a403d804e00f2094c011010e01c411a822b159242fc10a403d807a004208ec255001900f60cb812d007a065c391802f001a0d2c08e80710252034c5858186818f0834006403d806e002401e8a8d1372031c0e88991024e35e4aaf8a8a818f094c963403d832e00dc0048195042e054c01e80c71ba2094c4cd40c7890a15a420d867b1ffe485c882935b070e270201ec41b006e00244de8aa1153e0e1c063867b28c622f44248469078e00f4045800c832b00dc24183c9032a210c43488c3137a2a8454f875b15a1065e01b800903ce08840cb89bd15422a7c1088a8c832f08840f380370012230c4348843032a26e4006820d258d0656b72914d018e081a0c4c007131e07444db410382a60862030c00700c2427408140078542001a0c3d0bf003d06160e981d512e501ae0ea8998806b160c0224007806a001c035415f824a057c01241818d4e2c4a023c047037105d635390d082e31a9c12c40a98d4e02a2058c6a7016105be35381f682d31a9c93d416382de06e20adc6a703e1001600281b881c31a9c070414f830a06e2000c001037104d63538f3e825f1a9c0da41218d4e3fd208ec687037104663538fd4820f24940dc4101a2c206e207dd1ab037103e63538fd881ef1a9c50540f58d4e5b62077c6a723a103a63538ffa81bb1a9c9b840d78d4e4682067c6a7088d0336353935e81931a9c20040c58d4e1a8205bc657037101ee37181b880f31b5c0dc40778c2a06e202cc6a70d3d0146353869a80971b840dc40458d4e1ea201dc24d003d00d601d8045035e012c00880350192068400680f5027a0b42025c04500960a8403c8577002a016413d80b70586057c83a963b0049012e03b80b6808b15dc15080150076033c0e6841f08ae198432c8045019202dc008800b0096061c097404b808a15dc15080150076033c0e6841f08ae02dc00580c90342156c14982c302b61964330803700f606fc028847124fa0314025888c80f7002c0e6858118a201ea028cb750075011601d8051054215dc00a80cf039a107c22b86590cc21604008802f01f60f540229061053a098a028c05100fe056c01d806f06d64a4a028c2a10aee0a4c00880150076033c0e6841f08ae16040df80cd00a209a400640cd807603fc0ad80cc819f0a8400a865f045d030e6f181c71755011e06e80cf008e0f9437280f6817338ec5dd83e51c9502b6005820303d501ae2bb806a8153175c11c89a681330dac4e0409182a605a2015c02b00dd015645b80fa80a703cc5ba404d889215d40e1404b8ac2067cafe403986d64b0200ac039000e1ee48858037009a001c84e80390b9a35dc4508015155e058c05c87b9020e02449af92272cc6111c3158053009602a40af813d00aa11fc07e82e703e200240378391013102a656480ac8097014c0b196630c56489c9af821d02c6057c09e804b007a) (q (ReplayFast.packedGroup 6 0x3421c80a1002a58041748837014e01345b3801b01420054b008047009b1204021404788723cc42d982670142084c00a9601014e2d9c06d817f016e368c2e980670bea1f2a00dc5c1046e08b475f81e11b460be4b1f8f391e6e1bf47eb40038086044c64b80611c8a000c5ff80151b16379404f81d90fa21f343f88fb5003627a46ce8f2b2cde001608480e6800739140308b491696325c02181131e52029c0b3808f0556029400a8f2502423c4cb0085c101f23f5c69b839b0b6e01b40138003000a3674379807501063e8c0f985948087010c0048123001a0044109808b010e01f4038813f159206ac0268575008e024c0518065074a0622051c11f0411024e54a8063074a45f44528d8b1c76335c049841d2496378a023c14d022e074407b8a9e808701847228c970086059c7948015011e3c4c79288330b8202a2021cb4b001205d466c8043023a09ec00682c30022021c03e80a3029e011c9a480e31e2505d664b8e4500c200546c580311e26379412082831f46201c56f82130485038e1d2820881a3424c06840cf8b8a033c06280e2807f056c00a81b3007d00d60d9815a800300d40004171830200020b7c175000105a60b88000815302a400041678d5a0002058c0b10001059613c8000800f001c5574163800e05bc000415f8002001c0b4415b8002001c0ad4159800e07ea0abc18b0001053e0038b4e829b001c0ab800081c3001c0708000816b02d400041358002001c09a410d821a00020a3c37f000104be09780008283075c000413d86ca0002090c121000104ee5ab8000823300040038118803b0074000413192fa0002095c12b000104b693c800082531e5c000411b8efa000207cc0f90001045e0038ac1000103de00380f70001045600080070c89041e50e800081eb000400380f481df03bc0004103aa5a0002080d2f1000103a6000800701d103fe00388a081f7547400040dd8002001c06e40f38f7a000206bc001000e035a067c0cf0001033600380cd000103ae995800081cb4c0c00040d197420002064d0e100010316000800724a9030e8d380008183441c00040bf9f9a000205cc0070ead02de0648000815b0314000409d8592000204dc673000102463388000811f1afc000408d8d5e0002042c6410001020e31f80008103001c5fd800080f7001c5404077800e26da03ac007148501b600388d880c7001c541405f8d8a000202ec4870001016624c800080ab1b2c0004051893a0002025c4a1000101162548000807b0164000403b80a20002017c4a30001009e0038a868043001c4c74019858a000200bc0450001004e3698000800b001c50d4001802600140ea803d000e01540cf80270b020084000802f000a05cc2ba80630eae00640818077002d009e002801328ae067c013806f009600ec54a8133213100ee1b98389071a2a843af803a8097001401b9147153d009e0028173013500860038a83153e1924000836f0095000654f8187005e001402e802700021cfc0108341068a292408089dc804f00f42978a21004e292402f8228804f001c02e802f004e2a8454f8a83000a00dc009815906821c6426797150706008454688bb0e7e058c831881b022e14ac8e0817c80bf01dc017803d0e260d2c11d80ad0439017601e80050026017c02e89dd0182087201eca9f000a2a5401b806c805f00dc017803d152a2a7c002806da28e01ba02ac00528ae004a029c187002900f697e80070aea13340178a83153e001400981cf137a16140cf8015000e19241b78ff9004500ee0038037002628845418aa109122a32017c01303aa001200cc0130262054c017808f0452435a002c00d000a004c00c8249007a42241364019800a00f400980190076014c0b0834f19a6069c567405384da05e408a8182808322641a780750102334c0a2839c80770104002803b00ee00f40cf8585002a08d400b8053113214dc03a8cd3159e02940b080eb1a42003c053916701f61472029c08300830064002803b00ee02e43bd8153011a010400a81df046a08ac13081b70122145c3a98053014e583c083405381721dec05b8f4300de0cdc1368981072606b2020c01502050066003806d0032004a01dc00700da004c0308019893e1294046898e801f058485d8200800b003c002803d0032058404080112176051409c4019800a020c04e40178026133490785750a5e4bf458d80550e261cbc0a7400f800a027401e90890105001601e8005002e0584007803d002e05840b38040802f001c00981f90436001400780850322006400b8149017d005e80292e9002e01ec14b89928033003c020803c800b001c00981f902a601dc00a80190436001428584d3099a5894adb8024803300540a98077007a14640b3816100820092002c007000a004c0fc80c10032000403d81dd0076029a00cc007000a01dc00981f90182054c05c877b007a161401b801900a6029405380fb00f614748878c311f0201bc1c9814680a700f410d81530b0a004c02980a703be0944830826d0a3a05dc07f405382a601dc01b801301f601ec28e8c310cfa2dd200cc1dd003d0016003803d002607e410d80c102a6161400c8005016e029c127826d01e603fc0e581770e2e1472002c007003200f400981f9043601dc0608153042616140ef90610a3a05dc02980c304da001407f40c38032) (ReplayFast.packedGroup 6 0xdc00280038006007c5534005800e003403785830e3e00145108a9f010a0004007801503be0dac0618023114e22bc6c58135018a210c44b862d04ba02f40758a8d02ae009c004875325fa17ac1168a9500261c3c189402780de14dc29783291329003e085810c8013001c54f808500de005401f836b004500160038583001a00140cf8009010a000400780270a3e149c2908529024a264c13680330aea011c0114027800e01bc0288009010a50ba007c007010a014403781610436149ca174009800a0024006800f014e01ac0209088801f001c0028009144a003431e80f3152201ac29b834f001e4052002c00500430a9408a871b0045001600285370e3e0034008814b004e021c0ed8020804f001400881450296003438f834f0a6e009c1068391236e00940884027801a01bc013824902ca0c2a013c163024a00f2002c027000e01bc4e089730a520012013c00700de15a40e889991306053409e80270072008a013c007029a2664028871f0b0601bc00a94d9285e264c28f803f25f900962e380d68043001c01b81d32526018400d401d800e15a401b80bf051e21aa00dc185242626ea00cc01118be021c065401782c600d2001c00700de000c01b801d0096005c00c8993132a074c876897310d2067c81680c1140e546c4c140198006005c4ca8019002205240a88003002e007403781d3004225cc4c8816d217604e200cc003002e261c00c800700de000c00b877b006e281c45c88a9002205240a88133072628e48178295233e266200cc017003a00dc037800312e6427c014401780920074012877b006e01bc00b8019153e006c2f28a488037001c54f8001010a558cb57802b03c10066003801d009600dc03781d3004243b42908869205a030400c801b022e50bc4e0401b8ef600dc037819f1132546c07682708033001c00e804b0036006448389aa804b001c0378a9503a600844dd8a8b113203b450f81311531008600385690836039200ec77b003a007e037836b0169007600380090ef600dc037875f0006266439c8049002e2a7c54c856900a2148485480430e323d3c526401b8ef600dc00b801e8033006c01b801900422a7a00cc0070ad200645128a4d03a61c641c189c1025657a42908a988033001c2b480850eb60064509801d117222fc45490490ede43b43829305143d007638c907b21de404c4d540198032001a00dc007000626644c189950033026c00c812d003a2254279902d01f5000e00380030012006c012806f252e04c40ea8a20804b1dec0b980ab0462000a010c0071492288400c97150136034200fc00700961dec0ad8107015a3caa00dc0030012075454f4003806e007c00181732582001c00d8007010a1dec00b80210902056c01380430049009e0e88a8c804b001c3ad8571010a054c20d8141023617ac41d88a708761dbc1d1870500490086003877b002e0744546805d01223ca479580dd02e1007e003800302e61dec02c801f002e057c9608bff02f60004758401f800605cc960800700b21dec00f8017039e010a00fc007003726e408089bc80071dec00180071382005c4de80512d1a010c032800702a605fc0d880cf0191000e001968d02fe0472001c1cf000e1dec00b801b000e05cc96080590ef6005c02180030586064c000847127560204317802d003d001e0138011000e00ec0104007800204fc0038127029600dc031807b24d612040178153011245bc0ac403b800e00240b9814e800f00dc0318045009a01dc01d8006809b074c031403b80de57a4a6c807a80671d4c3a7871f002d001e0ea8020800b02640814001809a000400287470e921cdc003803300a62a5438780630ae203dc02f833d0076058c0ad803d00aa06cc02b8995047e14740a1815500b500ee3878063009600ec0fa40538066001407b805f00cd00ce002804d0f3a001c0ea8033010a017c0298067802a4bf2029c005009a1e7400381d50066014c030899280a701341a780050f3a1d1c00381d50066021402f80b300c2276c097812900aa03fc0294055859a00f2029c2cd01cd00ce0228021260a069403d4007801201343a3879d000a001c029806300ee07440108089030e0054004807725fa01ec0e88033004249ac044848101cd014e0038009000a019c02989bb152a074402a899280a74bf410e807300a5019e026879d00c2015406a40618e1e021402890ed24d621ac09f877880ab0d3c0064007809a1e74004800500c201540328a9525fa001c0a895e6800f1734003406580b20214293942f00dd0156002805480c31c3c0308063005e0692030c523010a0e94113875d00dd017e152836f00450096618802480ab01ec982814e809b01fc01dc36b00dd001601b87330e821cfc3a18005054a170c0628015007600fe2e18081019a51aca5888dd0aea054407481a303b6082c0c9403b82762c8a002c03700224ef42e5873f0e821d0c05c93ff007601a400280e700aa017c04a403b8076029a01ec163007d00ee133803b08e2064a01dc63502be057401d80bb0079011e07a802b819a51aa00fc0df01b2034c00f8011026e00aa00dc0a1014e005441b96010036051c78d808d1e3a2bb44a881928037028400a9601106e029c00d8ca1011e02340428c9d194617047eb804702fe0e940b482371d222a62023c5d70c6a05bc15480ee8037))) (q (ReplayFast.packedGroup 3 0x6ac00685751532007404592c1018e064a005c003000a00b46dd4009801206840cf81a30006001438f800d002200b400c809703b606f2004c5610abe000c00280090016005c0ad869908fe0a9c871400b8012153c00180050e3e002c15580fd0062007c0ed400b801200140cf856100061c7c03790e3054e03f413280390a6e00c40ed4009800e012c0d0819f0346157c2ad854f0006001438f858300de038405385990b3e16943498ff1054a009492c800902d60274007801301e209bc005801f8a6e14bc13140138572204407e400f88fa464c0ee8031048e013a004c0050006038434981a10346157c087815a800b) (q (ReplayFast.packedGroup 2 0x2c4a6a8078800b001c006800b0012000c002803700c2074c00d838f2aa2342c057400d80de002c3ae8009006e06ac0088575027e00340078a9506d62142007c00700de0074293810502050036010800d0006001400580010e3e160c0a98125011600540198193047600fc13b400b8012001454f800b2526) (ReplayFast.packedGroup 1 0x1c00580850012000c2c1803700de00141b58023000226548a38a950aea0462000c00700160214037800506d6008c066800d0002012454a946b0e1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37641 : (runProg 6 (evenMask 217) (s37641,get4 s37641 0) p37641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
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
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h32 h70 h78 h81 h82 h88 h90 h93 h96 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u18 := (R u82 Z883 82)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37641 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3545,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z969,(R (R (R Z5468 u32 32) u96 96) u112 112),Z969,Z969⟩,⟨Z1877,Z6874,Z1877,Z1877⟩,⟨(R u124 Z2662 124),(R Z7640 u88 88),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z181,Z3795,Z181,Z181⟩,⟨Z1150,(R (R Z5762 u32 32) u96 96),Z1150,Z1150⟩,⟨Z2049,(R Z7009 u70 70),Z2049,Z2049⟩,⟨Z2816,Z7724,Z2816,Z2816⟩⟩,⟨⟨Z356,Z4742,Z356,Z356⟩,⟨(R u26 (R Z1329 u18 18) 26),Z6358,(R u26 (R Z1329 u18 18) 26),(R u26 (R Z1329 u18 18) 26)⟩,⟨(R u107 Z2226 107),(R Z7234 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2937 113),Z7810,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z594,Z4967,Z594,Z594⟩,⟨Z1589,Z6755,Z1589,Z1589⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7532,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3235⟩⟩,⟨⟨⟨Z35,Z3589,Z35,Z35⟩,⟨Z1006,(R (R (R Z5546 u32 32) u96 96) u112 112),Z1006,Z1006⟩,⟨(R u109 Z1924 109),(R Z6911 u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2686 49),(R Z7657 u88 88),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3861,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1185,(R (R (R Z5782 u32 32) u96 96) u112 112),Z1185,Z1185⟩,⟨Z2065,(R Z7033 u70 70),Z2065,Z2065⟩,⟨Z2837,Z7744,Z2837,Z2837⟩⟩,⟨⟨(R u16 Z373 16),(R Z4797 u126 126),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1393,(R Z6490 u88 88),Z1393,Z1393⟩,⟨(R u43 Z2243 43),Z7264,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7833,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5032,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6806 u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2512 113),Z7560,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3267⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3677,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1056,(R (R Z5663 u32 32) u96 96),Z1056,Z1056⟩,⟨Z1969,(R Z6969 u70 70),Z1969,Z1969⟩,⟨Z2748,(R Z7675 u88 88),Z2748,Z2748⟩⟩,⟨⟨Z309,(R (R Z4011 u32 32) u96 96),Z309,Z309⟩,⟨Z1207,(R (R Z5830 u112 112) u126 126),Z1207,Z1207⟩,⟨(R Z2097 u112 112),Z7131,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2854,Z7767,Z2854,Z2854⟩⟩,⟨⟨(R u26 Z469 26),(R (R Z4859 u32 32) u96 96),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1416 26),Z6628,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u45 Z2310 45),Z7291,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u124 Z3093 124)⟩,⟨⟨Z764,(R (R (R Z5275 u32 32) u96 96) u126 126),Z764,Z764⟩,⟨Z1780,Z6833,Z1780,Z1780⟩,⟨(R u113 (R u82 Z2552 82) 113),Z7590,(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩,Z3351⟩⟩,⟨⟨⟨Z160,Z3735,Z160,Z160⟩,⟨Z1098,(R (R (R (R Z5712 u32 32) u93 93) u96 96) u112 112),Z1098,Z1098⟩,⟨Z2017,(R Z6990 u70 70),Z2017,Z2017⟩,⟨Z2779,Z7696,Z2779,Z2779⟩⟩,⟨⟨Z340,(R (R Z4567 u32 32) u96 96),Z340,Z340⟩,⟨Z1296,Z6028,Z1296,Z1296⟩,⟨Z2196,Z7206,Z2196,Z2196⟩,⟨Z2878,Z7785,Z2878,Z2878⟩⟩,⟨⟨(R u107 Z545 107),Z4879,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1488,(R (R Z6719 u70 70) u88 88),Z1488,Z1488⟩,⟨(R u109 Z2327 109),(R Z7510 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u82 Z925 82),(R (R (R Z5380 u32 32) u96 96) u126 126),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1850,Z6852,Z1850,Z1850⟩,⟨(R u113 Z2613 113),Z7611,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3551,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z983 u81 81),Z5473,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1881,Z6882,Z1881,Z1881⟩,⟨Z2666,(R Z7644 u88 88),Z2666,Z2666⟩⟩,⟨⟨Z185,Z3811,Z185,Z185⟩,⟨Z1154,(R (R Z5767 u32 32) u96 96),Z1154,Z1154⟩,⟨Z2053,(R Z7013 u70 70),Z2053,Z2053⟩,⟨Z2820,Z7729,Z2820,Z2820⟩⟩,⟨⟨Z360,(R Z4749 u126 126),Z360,Z360⟩,⟨Z1360,Z6410,Z1360,Z1360⟩,⟨(R u107 Z2230 107),Z7242,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u26 Z2953 26),Z7814,(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨Z607,(R (R (R Z5002 u32 32) u93 93) u96 96),Z607,Z607⟩,⟨Z1615,Z6760,Z1615,Z1615⟩,⟨(R u16 Z2453 16),Z7536,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3241⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z1017 82),(R Z5564 u126 126),(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R u109 Z1936 109),(R (R Z6947 u70 70) u88 88),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2708 113),(R Z7662 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3874,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1189,Z5789,Z1189,Z1189⟩,⟨Z2069,Z7086,Z2069,Z2069⟩,⟨Z2841,Z7753,Z2841,Z2841⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z4806,(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1398,Z6530,Z1398,Z1398⟩,⟨(R u43 Z2249 43),Z7269,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3042 107),Z7839,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z5212 u32 32) u96 96),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1754,Z6812,Z1754,Z1754⟩,⟨(R u113 Z2518 113),Z7566,(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R (R (R Z3314 u96 96) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1065,(R (R (R Z5667 u32 32) u96 96) u112 112),Z1065,Z1065⟩,⟨Z1980,(R (R Z6973 u70 70) u88 88),Z1980,Z1980⟩,⟨Z2754,(R Z7679 u88 88),Z2754,Z2754⟩⟩,⟨⟨Z321,(R (R Z4332 u32 32) u96 96),Z321,Z321⟩,⟨Z1220,(R Z5843 u112 112),Z1220,Z1220⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7140,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2858,Z7771,Z2858,Z2858⟩⟩,⟨⟨(R u78 Z492 78),(R (R (R Z4863 u32 32) u96 96) u112 112),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1447,Z6670,Z1447,Z1447⟩,⟨(R u109 Z2314 109),Z7493,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 Z3097 124)⟩,⟨⟨(R Z774 u80 80),Z5319,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u43 Z1789 43),Z6840,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),Z7596,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3357⟩⟩,⟨⟨⟨Z165,Z3758,Z165,Z165⟩,⟨Z1105,(R (R Z5733 u93 93) u112 112),Z1105,Z1105⟩,⟨Z2022,(R Z6995 u70 70),Z2022,Z2022⟩,⟨(R Z2784 u126 126),Z7705,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z344,(R (R (R Z4572 u32 32) u96 96) u112 112),Z344,Z344⟩,⟨(R (R (R Z1305 u81 81) u90 90) u93 93),(R Z6062 u70 70),(R (R (R Z1305 u81 81) u90 90) u93 93),(R (R (R Z1305 u81 81) u90 90) u93 93)⟩,⟨Z2203,Z7216,Z2203,Z2203⟩,⟨(R Z2888 u88 88),Z7790,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4887 u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 Z1524 26),(R Z6725 u70 70),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 Z2331 45),Z7516,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3171⟩,⟨⟨(R u82 (R Z932 u81 81) 82),Z5391,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨Z1858,Z6857,Z1858,Z1858⟩,⟨Z2626,Z7626,Z2626,Z2626⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z988 u81 81),(R Z5521 u93 93),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1886,(R Z6893 u70 70),Z1886,Z1886⟩,⟨Z2670,(R Z7648 u88 88),Z2670,Z2670⟩⟩,⟨⟨Z189,Z3818,Z189,Z189⟩,⟨Z1158,(R (R (R Z5772 u32 32) u96 96) u126 126),Z1158,Z1158⟩,⟨Z2057,(R Z7021 u70 70),Z2057,Z2057⟩,⟨Z2827,Z7734,Z2827,Z2827⟩⟩,⟨⟨Z365,Z4785,Z365,Z365⟩,⟨Z1381,Z6442,Z1381,Z1381⟩,⟨(R u107 Z2235 107),Z7250,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z2975 124),Z7820,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z5014 u32 32) u96 96),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1619 u93 93) u96 96),(R Z6794 u88 88),(R (R Z1619 u93 93) u96 96),(R (R Z1619 u93 93) u96 96)⟩,⟨(R u49 Z2491 49),Z7541,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3255⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3639,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1024,Z5573,Z1024,Z1024⟩,⟨Z1950,(R Z6954 u70 70),Z1950,Z1950⟩,⟨(R u113 Z2718 113),(R Z7666 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3878,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1193,Z5798,Z1193,Z1193⟩,⟨Z2081,Z7099,Z2081,Z2081⟩,⟨Z2845,Z7758,Z2845,Z2845⟩⟩,⟨⟨(R u1 Z414 1),(R Z4824 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1407,Z6588,Z1407,Z1407⟩,⟨(R u107 Z2272 107),Z7281,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 Z3080 124),Z7845,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R (R Z5258 u32 32) u93 93) u96 96),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1769,(R Z6821 u88 88),Z1769,Z1769⟩,⟨(R u49 Z2524 49),(R Z7572 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3710,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1078,(R Z5678 u126 126),Z1078,Z1078⟩,⟨(R Z1991 u70 70),(R (R Z6977 u70 70) u88 88),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2759,(R Z7684 u88 88),Z2759,Z2759⟩⟩,⟨⟨Z329,(R (R (R Z4513 u32 32) u93 93) u96 96),Z329,Z329⟩,⟨(R Z1225 u32 32),(R Z5852 u126 126),(R Z1225 u32 32),(R Z1225 u32 32)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7145,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2864,Z7775,Z2864,Z2864⟩⟩,⟨⟨(R u78 Z503 78),Z4868,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1460 u90 90) u96 96),Z6698,(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R u109 Z2319 109),(R Z7501 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u124 Z3101 124)⟩,⟨⟨(R u16 Z784 16),(R (R Z5353 u32 32) u96 96),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u107 Z1819 107),Z6844,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2576 49),Z7600,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3375⟩⟩,⟨⟨⟨Z173,Z3762,Z173,Z173⟩,⟨Z1115,(R (R Z5753 u32 32) u96 96),Z1115,Z1115⟩,⟨Z2032,(R Z7001 u70 70),Z2032,Z2032⟩,⟨Z2795,Z7710,Z2795,Z2795⟩⟩,⟨⟨Z348,Z4592,Z348,Z348⟩,⟨(R u26 Z1313 26),(R Z6098 u70 70),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2212 43),Z7226,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2892 u88 88),Z7795,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z559,(R Z4903 u126 126),Z559,Z559⟩,⟨(R (R (R (R Z1567 u90 90) u93 93) u96 96) u126 126),(R Z6736 u88 88),(R (R (R (R Z1567 u90 90) u93 93) u96 96) u126 126),(R (R (R (R Z1567 u90 90) u93 93) u96 96) u126 126)⟩,⟨(R u45 Z2337 45),Z7523,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3180⟩,⟨⟨Z941,(R (R Z5421 u32 32) u96 96),Z941,Z941⟩,⟨Z1866,Z6864,Z1866,Z1866⟩,⟨(R Z2650 u60 60),Z7631,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3574,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z996,(R (R Z5542 u32 32) u96 96),Z996,Z996⟩,⟨Z1890,(R Z6906 u70 70),Z1890,Z1890⟩,⟨(R u124 Z2674 124),(R Z7653 u88 88),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z193,Z3830,Z193,Z193⟩,⟨Z1163,(R (R (R Z5777 u32 32) u96 96) u126 126),Z1163,Z1163⟩,⟨Z2061,(R Z7027 u70 70),Z2061,Z2061⟩,⟨Z2833,Z7740,Z2833,Z2833⟩⟩,⟨⟨Z369,Z4791,Z369,Z369⟩,⟨Z1387,(R Z6470 u88 88),Z1387,Z1387⟩,⟨(R u107 Z2239 107),Z7256,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3018 43),Z7826,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u45 Z631 45),(R (R (R Z5019 u32 32) u96 96) u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1623 u96 96),Z6800,(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u113 Z2507 113),Z7550,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3262⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3654,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1031 82),(R Z5582 u126 126),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1962,(R Z6962 u70 70),Z1962,Z1962⟩,⟨(R u113 Z2726 113),(R Z7671 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3882,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1197 u88 88),(R Z5818 u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2088,(R Z7110 u88 88),Z2088,Z2088⟩,⟨Z2850,Z7762,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z446 65),(R Z4847 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1411,Z6600,Z1411,Z1411⟩,⟨(R u45 Z2299 45),Z7286,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3087 124),Z7851,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z724,(R (R Z5270 u32 32) u96 96),Z724,Z724⟩,⟨Z1774,(R Z6825 u88 88),Z1774,Z1774⟩,⟨(R u49 Z2530 49),Z7578,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3326⟩⟩,⟨⟨⟨Z151,Z3716,Z151,Z151⟩,⟨(R (R Z1093 u81 81) u93 93),(R (R (R Z5708 u32 32) u93 93) u96 96),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨(R Z1995 u70 70),(R Z6982 u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2770,Z7690,Z2770,Z2770⟩⟩,⟨⟨Z333,(R (R Z4557 u32 32) u96 96),Z333,Z333⟩,⟨(R u26 Z1255 26),(R Z5871 u126 126),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2176,Z7162,Z2176,Z2176⟩,⟨Z2871,Z7779,Z2871,Z2871⟩⟩,⟨⟨(R u43 Z522 43),(R Z4874 u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1477,Z6710,Z1477,Z1477⟩,⟨(R u109 Z2323 109),(R Z7506 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3105⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5374 u32 32) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1833,Z6848,Z1833,Z1833⟩,⟨(R u113 Z2603 113),Z7605,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3384⟩⟩,⟨⟨⟨Z177,Z3773,Z177,Z177⟩,⟨(R u82 Z1139 82),(R (R Z5757 u32 32) u96 96),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z2044,(R Z7005 u70 70),Z2044,Z2044⟩,⟨Z2804,Z7719,Z2804,Z2804⟩⟩,⟨⟨Z352,Z4734,Z352,Z352⟩,⟨(R u26 Z1320 26),Z6206,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u43 Z2222 43),(R Z7230 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2921 113),Z7801,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z579,Z4943,Z579,Z579⟩,⟨Z1585,Z6747,Z1585,Z1585⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7527,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3184⟩,⟨⟨Z959,(R (R Z5464 u32 32) u96 96),Z959,Z959⟩,⟨Z1873,Z6870,Z1873,Z1873⟩,⟨(R Z2654 u60 60),(R Z7635 u88 88),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3546,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z970,(R (R Z5469 u32 32) u96 96),Z970,Z970⟩,⟨Z1878,Z6875,Z1878,Z1878⟩,⟨(R u124 Z2663 124),(R Z7641 u88 88),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z182,Z3799,Z182,Z182⟩,⟨Z1151,(R (R (R Z5763 u32 32) u96 96) u112 112),Z1151,Z1151⟩,⟨Z2050,(R Z7010 u70 70),Z2050,Z2050⟩,⟨Z2817,Z7726,Z2817,Z2817⟩⟩,⟨⟨Z357,Z4743,Z357,Z357⟩,⟨(R u26 Z1330 26),Z6400,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u107 Z2227 107),(R Z7235 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2942,Z7811,Z2942,Z2942⟩⟩,⟨⟨Z599,(R (R Z4969 u32 32) u96 96),Z599,Z599⟩,⟨Z1590,Z6756,Z1590,Z1590⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7533,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3236⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1007,(R (R Z5547 u32 32) u96 96),Z1007,Z1007⟩,⟨(R u109 Z1925 109),(R Z6913 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2688 49),(R Z7658 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3866,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1186,(R (R (R Z5784 u32 32) u96 96) u126 126),Z1186,Z1186⟩,⟨Z2066,(R Z7035 u70 70),Z2066,Z2066⟩,⟨Z2838,Z7746,Z2838,Z2838⟩⟩,⟨⟨Z386,Z4798,Z386,Z386⟩,⟨Z1394,(R Z6492 u88 88),Z1394,Z1394⟩,⟨(R u43 Z2244 43),Z7265,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7834,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5037 u112 112),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1731,Z6808,Z1731,Z1731⟩,⟨(R u113 Z2513 113),Z7563,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3272⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1057,(R (R Z5664 u32 32) u96 96),Z1057,Z1057⟩,⟨Z1970,(R Z6970 u70 70),Z1970,Z1970⟩,⟨Z2749,(R Z7676 u88 88),Z2749,Z2749⟩⟩,⟨⟨Z310,(R (R Z4012 u32 32) u96 96),Z310,Z310⟩,⟨Z1208,(R Z5838 u112 112),Z1208,Z1208⟩,⟨(R Z2099 u112 112),Z7136,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2855,Z7768,Z2855,Z2855⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4860 u32 32) u96 96),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1421,Z6646,Z1421,Z1421⟩,⟨(R u45 Z2311 45),Z7292,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u124 Z3094 124)⟩,⟨⟨Z767,(R (R Z5276 u32 32) u96 96),Z767,Z767⟩,⟨Z1781,Z6837,Z1781,Z1781⟩,⟨(R u113 Z2553 113),Z7591,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3352⟩⟩,⟨⟨⟨Z161,Z3738,Z161,Z161⟩,⟨Z1099,(R (R (R Z5713 u32 32) u93 93) u96 96),Z1099,Z1099⟩,⟨Z2018,(R Z6991 u70 70),Z2018,Z2018⟩,⟨(R Z2781 u126 126),Z7699,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z341,(R (R Z4568 u32 32) u96 96),Z341,Z341⟩,⟨(R (R (R Z1301 u81 81) u90 90) u93 93),(R Z6034 u70 70),(R (R (R Z1301 u81 81) u90 90) u93 93),(R (R (R Z1301 u81 81) u90 90) u93 93)⟩,⟨Z2197,Z7207,Z2197,Z2197⟩,⟨Z2880,Z7786,Z2880,Z2880⟩⟩,⟨⟨(R u107 Z547 107),Z4882,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1489,(R Z6721 u70 70),Z1489,Z1489⟩,⟨(R u109 Z2328 109),(R Z7511 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u82 Z928 82),(R (R Z5381 u32 32) u96 96),(R u82 Z928 82),(R u82 Z928 82)⟩,⟨Z1852,Z6853,Z1852,Z1852⟩,⟨(R u113 Z2614 113),Z7617,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3557,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z984 u81 81),(R Z5483 u112 112),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1882,Z6883,Z1882,Z1882⟩,⟨Z2667,(R Z7645 u88 88),Z2667,Z2667⟩⟩,⟨⟨Z186,Z3813,Z186,Z186⟩,⟨Z1155,(R (R Z5768 u32 32) u96 96),Z1155,Z1155⟩,⟨Z2054,(R Z7014 u70 70),Z2054,Z2054⟩,⟨Z2821,Z7731,Z2821,Z2821⟩⟩,⟨⟨(R u16 Z361 16),Z4750,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1362,Z6422,Z1362,Z1362⟩,⟨(R u107 Z2232 107),Z7244,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2963,Z7815,Z2963,Z2963⟩⟩,⟨⟨Z611,(R Z5003 u93 93),Z611,Z611⟩,⟨Z1616,Z6762,Z1616,Z1616⟩,⟨(R u16 Z2455 16),Z7537,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3242⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z1018 82),Z5566,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1939,(R Z6950 u70 70),Z1939,Z1939⟩,⟨(R u113 Z2712 113),(R Z7663 u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3875,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1190,(R Z5791 u112 112),Z1190,Z1190⟩,⟨Z2076,Z7087,Z2076,Z2076⟩,⟨Z2842,Z7754,Z2842,Z2842⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4816 u32 32) u96 96),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1400,Z6538,Z1400,Z1400⟩,⟨(R u43 Z2251 43),Z7271,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3044 107),Z7841,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z5225 u32 32) u96 96),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1755,Z6817,Z1755,Z1755⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z7568 u88 88),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3686,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1067,(R (R Z5668 u32 32) u96 96),Z1067,Z1067⟩,⟨Z1981,(R (R Z6974 u70 70) u88 88),Z1981,Z1981⟩,⟨Z2756,(R Z7681 u88 88),Z2756,Z2756⟩⟩,⟨⟨Z322,Z4337,Z322,Z322⟩,⟨(R Z1222 u32 32),(R (R Z5845 u112 112) u126 126),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7141,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2859,Z7772,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4864 u32 32) u96 96),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u124 Z1448 124),Z6672,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2315 109),Z7494,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 Z3098 124)⟩,⟨⟨(R Z775 u80 80),(R (R Z5330 u32 32) u96 96),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u43 Z1802 43),Z6841,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 (R u82 Z2557 82) 113),Z7597,(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩,Z3359⟩⟩,⟨⟨⟨Z166,Z3759,Z166,Z166⟩,⟨Z1109,(R (R (R Z5745 u93 93) u112 112) u126 126),Z1109,Z1109⟩,⟨Z2026,(R Z6997 u70 70),Z2026,Z2026⟩,⟨(R Z2785 u126 126),Z7706,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z345,(R (R Z4576 u32 32) u96 96),Z345,Z345⟩,⟨(R u26 Z1308 26),(R Z6070 u70 70),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2204,Z7217,Z2204,Z2204⟩,⟨(R Z2889 u88 88),Z7791,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4894 u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1526 26),(R Z6726 u70 70),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u45 Z2332 45),Z7520,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3173⟩,⟨⟨(R (R u82 (R Z933 u81 81) 82) u90 90),Z5396,(R (R u82 (R Z933 u81 81) 82) u90 90),(R (R u82 (R Z933 u81 81) 82) u90 90)⟩,⟨Z1859,Z6861,Z1859,Z1859⟩,⟨Z2628,Z7628,Z2628,Z2628⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3569,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,(R (R Z5522 u32 32) u96 96),Z989,Z989⟩,⟨Z1887,(R Z6895 u70 70),Z1887,Z1887⟩,⟨(R u124 Z2671 124),(R Z7649 u88 88),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z190,Z3823,Z190,Z190⟩,⟨Z1159,(R (R Z5773 u32 32) u96 96),Z1159,Z1159⟩,⟨Z2058,(R Z7023 u70 70),Z2058,Z2058⟩,⟨Z2828,Z7735,Z2828,Z2828⟩⟩,⟨⟨Z366,(R Z4788 u93 93),Z366,Z366⟩,⟨Z1382,(R Z6454 u88 88),Z1382,Z1382⟩,⟨(R u107 Z2236 107),Z7251,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z2986 124),Z7822,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z615,(R (R Z5015 u32 32) u96 96),Z615,Z615⟩,⟨(R (R Z1620 u93 93) u96 96),Z6796,(R (R Z1620 u93 93) u96 96),(R (R Z1620 u93 93) u96 96)⟩,⟨(R u49 Z2495 49),Z7542,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1025,Z5576,Z1025,Z1025⟩,⟨Z1955,(R Z6958 u70 70),Z1955,Z1955⟩,⟨(R u113 Z2719 113),(R Z7667 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3879,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1194,(R Z5800 u126 126),Z1194,Z1194⟩,⟨Z2082,Z7102,Z2082,Z2082⟩,⟨Z2846,Z7759,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z434 65),Z4825,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1408,Z6597,Z1408,Z1408⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7282,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3082 124),Z7847,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R Z5263 u93 93) u112 112),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1770,(R Z6822 u88 88),Z1770,Z1770⟩,⟨(R u49 Z2525 49),(R Z7574 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3712,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1089 u81 81) u93 93),(R Z5685 u126 126),(R (R Z1089 u81 81) u93 93),(R (R Z1089 u81 81) u93 93)⟩,⟨(R Z1992 u70 70),(R (R Z6978 u70 70) u88 88),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2760,(R Z7685 u88 88),Z2760,Z2760⟩⟩,⟨⟨Z330,(R (R (R Z4515 u32 32) u93 93) u96 96),Z330,Z330⟩,⟨(R Z1226 u32 32),Z5859,(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7147,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2866,Z7776,Z2866,Z2866⟩⟩,⟨⟨(R Z509 u90 90),Z4869,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1467,Z6700,Z1467,Z1467⟩,⟨(R u109 Z2320 109),(R Z7502 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 Z3102 124)⟩,⟨⟨(R u16 Z786 16),(R (R (R Z5363 u32 32) u93 93) u96 96),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u107 Z1827 107),Z6845,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2579 49),Z7601,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3378⟩⟩,⟨⟨⟨Z174,Z3763,Z174,Z174⟩,⟨(R u82 Z1126 82),(R (R Z5754 u32 32) u96 96),(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨Z2035,(R Z7002 u70 70),Z2035,Z2035⟩,⟨Z2796,Z7711,Z2796,Z2796⟩⟩,⟨⟨Z349,Z4596,Z349,Z349⟩,⟨(R u26 Z1314 26),(R Z6100 u70 70),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2213 43),(R Z7227 u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2893,Z7796,Z2893,Z2893⟩⟩,⟨⟨Z565,(R (R Z4927 u32 32) u96 96),Z565,Z565⟩,⟨Z1572,Z6738,Z1572,Z1572⟩,⟨(R u109 Z2360 109),Z7524,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3181⟩,⟨⟨Z954,Z5423,Z954,Z954⟩,⟨Z1867,Z6867,Z1867,Z1867⟩,⟨Z2651,Z7632,Z2651,Z2651⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3575,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z997,(R (R Z5543 u32 32) u96 96),Z997,Z997⟩,⟨(R u45 Z1892 45),(R Z6907 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2677,(R Z7654 u88 88),Z2677,Z2677⟩⟩,⟨⟨Z194,Z3831,Z194,Z194⟩,⟨Z1164,(R (R Z5778 u32 32) u96 96),Z1164,Z1164⟩,⟨Z2062,(R Z7029 u70 70),Z2062,Z2062⟩,⟨Z2834,Z7741,Z2834,Z2834⟩⟩,⟨⟨(R u16 Z370 16),Z4792,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1388,(R Z6472 u88 88),Z1388,Z1388⟩,⟨(R u107 Z2240 107),Z7258,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3019 43),Z7829,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z5020 u32 32) u96 96),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6801,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2508 113),Z7551,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3263⟩⟩,⟨⟨⟨Z88,Z3671,Z88,Z88⟩,⟨(R Z1040 u88 88),(R Z5586 u126 126),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1964,(R Z6963 u70 70),Z1964,Z1964⟩,⟨Z2731,(R Z7672 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R Z273 u14 14),Z3883,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R Z1198 u88 88),Z5819,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2091,(R Z7112 u88 88),Z2091,Z2091⟩,⟨Z2851,Z7763,Z2851,Z2851⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4849 u32 32) u93 93) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1412,Z6602,Z1412,Z1412⟩,⟨(R u45 Z2300 45),Z7287,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3089 124),Z7852,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z5271 u32 32) u96 96),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1775,(R Z6828 u88 88),Z1775,Z1775⟩,⟨(R u113 Z2549 113),Z7586,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3328⟩⟩,⟨⟨⟨Z157,Z3719,Z157,Z157⟩,⟨(R (R Z1094 u81 81) u93 93),(R (R (R Z5709 u32 32) u93 93) u96 96),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z1996,(R Z6984 u70 70),Z1996,Z1996⟩,⟨Z2772,Z7691,Z2772,Z2772⟩⟩,⟨⟨Z334,(R (R Z4560 u32 32) u96 96),Z334,Z334⟩,⟨(R u26 Z1258 26),Z5978,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2177,Z7169,Z2177,Z2177⟩,⟨Z2872,Z7781,Z2872,Z2872⟩⟩,⟨⟨(R u43 Z531 43),Z4875,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1480,(R Z6713 u70 70),Z1480,Z1480⟩,⟨(R u109 Z2324 109),(R Z7507 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5376 u32 32) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1837,Z6849,Z1837,Z1837⟩,⟨(R u113 Z2604 113),Z7607,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3388⟩⟩,⟨⟨⟨Z178,Z3774,Z178,Z178⟩,⟨(R (R Z1145 u70 70) u88 88),(R (R (R Z5759 u32 32) u96 96) u126 126),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2046,(R Z7006 u70 70),Z2046,Z2046⟩,⟨Z2807,Z7721,Z2807,Z2807⟩⟩,⟨⟨Z353,Z4739,Z353,Z353⟩,⟨(R u26 Z1323 26),Z6218,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2223 43),(R Z7231 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2924 113),Z7802,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u16 Z582 16),Z4944,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1586,Z6751,Z1586,Z1586⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7529,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3211⟩,⟨⟨Z960,(R (R Z5465 u32 32) u96 96),Z960,Z960⟩,⟨Z1874,Z6871,Z1874,Z1874⟩,⟨(R u124 Z2659 124),(R Z7637 u88 88),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3547,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z971,(R (R (R Z5471 u32 32) u96 96) u126 126),Z971,Z971⟩,⟨Z1879,Z6877,Z1879,Z1879⟩,⟨Z2664,(R Z7642 u88 88),Z2664,Z2664⟩⟩,⟨⟨Z183,Z3800,Z183,Z183⟩,⟨Z1152,(R (R Z5764 u32 32) u96 96),Z1152,Z1152⟩,⟨Z2051,(R Z7011 u70 70),Z2051,Z2051⟩,⟨Z2818,Z7727,Z2818,Z2818⟩⟩,⟨⟨(R u16 Z358 16),(R Z4746 u112 112),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u26 (R Z1332 u18 18) 26),(R Z6402 u88 88),(R u26 (R Z1332 u18 18) 26),(R u26 (R Z1332 u18 18) 26)⟩,⟨(R u107 Z2228 107),(R Z7236 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2946,Z7812,Z2946,Z2946⟩⟩,⟨⟨Z605,(R Z4974 u112 112),Z605,Z605⟩,⟨Z1591,Z6757,Z1591,Z1591⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7534,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3238⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3593,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1008,(R (R (R Z5549 u32 32) u96 96) u126 126),Z1008,Z1008⟩,⟨(R u109 Z1930 109),(R Z6915 u70 70),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2694 49),(R Z7659 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1187,(R (R Z5785 u32 32) u96 96),Z1187,Z1187⟩,⟨Z2067,(R Z7036 u70 70),Z2067,Z2067⟩,⟨Z2839,Z7747,Z2839,Z2839⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R (R Z4803 u32 32) u96 96),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1395,Z6506,Z1395,Z1395⟩,⟨(R u43 Z2246 43),Z7267,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3037 107),Z7836,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 Z657 109),Z5038,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1742,Z6809,Z1742,Z1742⟩,⟨(R u113 Z2515 113),Z7564,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3278⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3682,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1063,(R (R Z5665 u32 32) u96 96),Z1063,Z1063⟩,⟨Z1972,(R (R Z6971 u70 70) u88 88),Z1972,Z1972⟩,⟨Z2750,(R Z7677 u88 88),Z2750,Z2750⟩⟩,⟨⟨Z315,(R (R Z4084 u32 32) u96 96),Z315,Z315⟩,⟨Z1211,Z5839,Z1211,Z1211⟩,⟨(R Z2100 u112 112),Z7138,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2856,Z7769,Z2856,Z2856⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4861 u32 32) u96 96),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1427 26),Z6650,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u45 Z2312 45),Z7490,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 Z3095 124)⟩,⟨⟨(R Z772 u80 80),(R Z5306 u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1782,Z6838,Z1782,Z1782⟩,⟨(R u113 Z2554 113),Z7593,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3353⟩⟩,⟨⟨⟨Z162,Z3739,Z162,Z162⟩,⟨Z1103,(R (R (R (R Z5715 u32 32) u93 93) u96 96) u126 126),Z1103,Z1103⟩,⟨Z2020,(R Z6992 u70 70),Z2020,Z2020⟩,⟨(R Z2782 u126 126),Z7701,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z342,(R (R (R Z4569 u32 32) u96 96) u112 112),Z342,Z342⟩,⟨(R (R (R Z1302 u81 81) u90 90) u93 93),(R Z6050 u70 70),(R (R (R Z1302 u81 81) u90 90) u93 93),(R (R (R Z1302 u81 81) u90 90) u93 93)⟩,⟨Z2201,Z7214,Z2201,Z2201⟩,⟨Z2883,Z7787,Z2883,Z2883⟩⟩,⟨⟨(R u107 Z548 107),(R Z4884 u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1490,(R Z6722 u70 70),Z1490,Z1490⟩,⟨Z2329,Z7512,Z2329,Z2329⟩,(R (R Z3153 u93 93) u126 126)⟩,⟨⟨(R (R u82 (R Z930 u81 81) 82) u90 90),Z5382,(R (R u82 (R Z930 u81 81) 82) u90 90),(R (R u82 (R Z930 u81 81) 82) u90 90)⟩,⟨Z1853,Z6854,Z1853,Z1853⟩,⟨(R u113 Z2616 113),Z7622,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z985 u81 81),Z5484,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1884,(R (R Z6889 u70 70) u88 88),Z1884,Z1884⟩,⟨(R u124 Z2668 124),(R Z7646 u88 88),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z187,Z3816,Z187,Z187⟩,⟨Z1156,(R (R (R Z5769 u32 32) u96 96) u112 112),Z1156,Z1156⟩,⟨Z2055,(R Z7015 u70 70),Z2055,Z2055⟩,⟨Z2822,Z7732,Z2822,Z2822⟩⟩,⟨⟨Z363,(R (R Z4774 u32 32) u96 96),Z363,Z363⟩,⟨Z1365,Z6430,Z1365,Z1365⟩,⟨(R u107 Z2233 107),Z7247,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u26 Z2964 26),Z7816,(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z5012 u32 32) u96 96),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1617,Z6763,Z1617,Z1617⟩,⟨Z2456,Z7538,Z2456,Z2456⟩,Z3246⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z1019 82),(R Z5567 u112 112),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1943,(R Z6951 u70 70),Z1943,Z1943⟩,⟨(R u113 Z2713 113),(R Z7664 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3876,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1191,Z5792,Z1191,Z1191⟩,⟨Z2078,Z7094,Z2078,Z2078⟩,⟨Z2843,Z7755,Z2843,Z2843⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(R Z4821 u112 112),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1403,Z6554,Z1403,Z1403⟩,⟨(R u107 Z2270 107),Z7276,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3045 107),Z7842,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R Z5230 u112 112),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1756,(R Z6819 u88 88),Z1756,Z1756⟩,⟨Z2522,(R Z7569 u88 88),Z2522,Z2522⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3707,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1071,(R (R (R Z5670 u32 32) u96 96) u126 126),Z1071,Z1071⟩,⟨Z1983,(R (R Z6975 u70 70) u88 88),Z1983,Z1983⟩,⟨Z2757,(R Z7682 u88 88),Z2757,Z2757⟩⟩,⟨⟨Z323,(R (R Z4384 u32 32) u96 96),Z323,Z323⟩,⟨(R Z1223 u32 32),(R Z5846 u112 112),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7142,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2860,Z7773,Z2860,Z2860⟩⟩,⟨⟨(R u78 Z498 78),(R (R (R Z4866 u32 32) u96 96) u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u124 Z1449 124),Z6688,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2316 109),Z7499,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u124 Z3099 124)⟩,⟨⟨Z776,Z5333,Z776,Z776⟩,⟨(R u107 Z1815 107),Z6842,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 (R u82 Z2558 82) 113),Z7598,(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩,Z3372⟩⟩,⟨⟨⟨Z167,Z3760,Z167,Z167⟩,⟨Z1110,(R (R Z5746 u93 93) u112 112),Z1110,Z1110⟩,⟨Z2028,(R Z6999 u70 70),Z2028,Z2028⟩,⟨(R Z2786 u126 126),Z7707,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z346,(R (R (R Z4584 u32 32) u96 96) u126 126),Z346,Z346⟩,⟨(R u26 Z1310 26),(R Z6072 u70 70),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2205,Z7219,Z2205,Z2205⟩,⟨(R Z2890 u88 88),Z7792,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4897 u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1528,(R Z6727 u70 70),Z1528,Z1528⟩,⟨(R u45 Z2334 45),Z7521,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3176⟩,⟨⟨(R (R u82 (R Z934 u81 81) 82) u90 90),Z5414,(R (R u82 (R Z934 u81 81) 82) u90 90),(R (R u82 (R Z934 u81 81) 82) u90 90)⟩,⟨Z1862,Z6862,Z1862,Z1862⟩,⟨Z2647,Z7629,Z2647,Z2647⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3570,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z994,(R (R (R Z5532 u32 32) u93 93) u96 96),Z994,Z994⟩,⟨Z1888,(R Z6900 u70 70),Z1888,Z1888⟩,⟨(R u124 Z2672 124),(R Z7650 u88 88),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z191,Z3826,Z191,Z191⟩,⟨Z1160,(R (R (R Z5774 u32 32) u96 96) u112 112),Z1160,Z1160⟩,⟨Z2059,(R Z7025 u70 70),Z2059,Z2059⟩,⟨Z2830,Z7736,Z2830,Z2830⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4789 u32 32) u96 96),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1383,(R Z6458 u88 88),Z1383,Z1383⟩,⟨(R u107 Z2237 107),Z7253,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7823,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z616 u80 80),(R (R (R Z5016 u32 32) u96 96) u112 112),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1621 u93 93) u96 96),Z6797,(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u49 Z2505 49),Z7544,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3260⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3652,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1029 82),(R Z5577 u112 112),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1956,(R (R Z6959 u70 70) u88 88),Z1956,Z1956⟩,⟨(R u113 Z2720 113),(R Z7668 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z270,Z3880,Z270,Z270⟩,⟨(R Z1195 u88 88),Z5803,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2085,(R Z7108 u88 88),Z2085,Z2085⟩,⟨Z2847,Z7760,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4839 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1409,Z6598,Z1409,Z1409⟩,⟨(R u107 Z2277 107),Z7283,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 Z3083 124),Z7848,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z5268 u32 32) u96 96),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1771,(R Z6823 u88 88),Z1771,Z1771⟩,⟨(R u49 Z2527 49),(R Z7576 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3322⟩⟩,⟨⟨⟨Z139,Z3713,Z139,Z139⟩,⟨(R (R Z1090 u81 81) u93 93),(R Z5691 u126 126),(R (R Z1090 u81 81) u93 93),(R (R Z1090 u81 81) u93 93)⟩,⟨(R Z1993 u70 70),(R (R Z6980 u70 70) u88 88),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2763,(R Z7686 u88 88),Z2763,Z2763⟩⟩,⟨⟨Z331,(R (R (R Z4516 u32 32) u93 93) u96 96),Z331,Z331⟩,⟨(R Z1227 u32 32),(R (R Z5864 u112 112) u126 126),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨Z2155,Z7156,Z2155,Z2155⟩,⟨Z2867,Z7777,Z2867,Z2867⟩⟩,⟨⟨Z512,(R Z4871 u112 112),Z512,Z512⟩,⟨Z1468,Z6706,Z1468,Z1468⟩,⟨(R u109 Z2321 109),(R Z7503 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u124 Z3103 124)⟩,⟨⟨(R u16 Z795 16),(R Z5364 u93 93),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u107 Z1828 107),Z6846,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2588 49),Z7602,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3380⟩⟩,⟨⟨⟨Z175,Z3767,Z175,Z175⟩,⟨(R u82 Z1128 82),(R (R Z5755 u32 32) u96 96),(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨Z2041,(R Z7003 u70 70),Z2041,Z2041⟩,⟨Z2797,Z7716,Z2797,Z2797⟩⟩,⟨⟨Z350,Z4624,Z350,Z350⟩,⟨(R u26 Z1317 26),Z6182,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2214 43),(R Z7228 u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u49 Z2902 49),Z7797,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4941 u93 93),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1583,Z6739,Z1583,Z1583⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7525,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3182⟩,⟨⟨Z957,(R (R Z5444 u32 32) u96 96),Z957,Z957⟩,⟨Z1869,Z6868,Z1869,Z1869⟩,⟨(R Z2652 u60 60),(R Z7633 u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3583,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z998,(R (R Z5544 u32 32) u96 96),Z998,Z998⟩,⟨(R u45 Z1898 45),(R Z6908 u70 70),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2681,(R Z7655 u88 88),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z195 1),Z3837,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1166,(R (R (R Z5779 u32 32) u96 96) u112 112),Z1166,Z1166⟩,⟨Z2063,(R Z7030 u70 70),Z2063,Z2063⟩,⟨Z2835,Z7742,Z2835,Z2835⟩⟩,⟨⟨(R u16 Z371 16),(R Z4794 u112 112),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1391,(R Z6478 u88 88),Z1391,Z1391⟩,⟨(R u107 Z2241 107),Z7260,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7831,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u45 Z634 45),(R Z5024 u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6802,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2509 113),Z7556,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3672,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1042,(R (R (R Z5653 u32 32) u93 93) u96 96),Z1042,Z1042⟩,⟨Z1965,(R Z6965 u70 70),Z1965,Z1965⟩,⟨Z2734,(R Z7673 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z300,Z3884,Z300,Z300⟩,⟨Z1204,(R Z5821 u126 126),Z1204,Z1204⟩,⟨Z2094,(R Z7117 u88 88),Z2094,Z2094⟩,⟨Z2852,Z7764,Z2852,Z2852⟩⟩,⟨⟨Z455,(R Z4850 u93 93),Z455,Z455⟩,⟨Z1413,Z6604,Z1413,Z1413⟩,⟨(R u45 Z2301 45),Z7288,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u124 Z3090 124)⟩,⟨⟨Z750,(R (R (R Z5272 u32 32) u96 96) u112 112),Z750,Z750⟩,⟨Z1778,Z6829,Z1778,Z1778⟩,⟨(R u113 Z2550 113),Z7587,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3337⟩⟩,⟨⟨⟨Z158,Z3721,Z158,Z158⟩,⟨Z1095,(R (R (R Z5710 u32 32) u93 93) u96 96),Z1095,Z1095⟩,⟨Z2002,(R Z6986 u70 70),Z2002,Z2002⟩,⟨Z2773,Z7692,Z2773,Z2773⟩⟩,⟨⟨Z335,(R (R Z4564 u32 32) u96 96),Z335,Z335⟩,⟨(R u26 Z1261 26),Z6006,(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2178,Z7172,Z2178,Z2178⟩,⟨Z2874,Z7782,Z2874,Z2874⟩⟩,⟨⟨(R u43 Z532 43),Z4876,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1484,(R Z6714 u70 70),Z1484,Z1484⟩,⟨(R u109 Z2325 109),(R Z7508 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u82 Z921 82),(R (R (R Z5377 u32 32) u96 96) u112 112),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1838,Z6850,Z1838,Z1838⟩,⟨(R u113 Z2605 113),Z7608,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3432⟩⟩,⟨⟨⟨Z179,Z3793,Z179,Z179⟩,⟨Z1148,(R (R Z5760 u32 32) u96 96),Z1148,Z1148⟩,⟨Z2047,(R Z7007 u70 70),Z2047,Z2047⟩,⟨Z2809,Z7722,Z2809,Z2809⟩⟩,⟨⟨Z354,(R Z4740 u93 93),Z354,Z354⟩,⟨(R u26 Z1326 26),Z6230,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2224 43),(R Z7232 u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2928 113),Z7808,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z589,Z4946,Z589,Z589⟩,⟨Z1587,Z6753,Z1587,Z1587⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7530,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3232⟩,⟨⟨Z967,(R (R Z5466 u32 32) u96 96),Z967,Z967⟩,⟨Z1875,Z6872,Z1875,Z1875⟩,⟨Z2660,(R Z7638 u88 88),Z2660,Z2660⟩,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3550,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z981,(R (R Z5472 u32 32) u96 96),Z981,Z981⟩,⟨Z1880,Z6880,Z1880,Z1880⟩,⟨(R u124 Z2665 124),(R Z7643 u88 88),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z184,Z3810,Z184,Z184⟩,⟨Z1153,(R (R (R Z5766 u32 32) u96 96) u126 126),Z1153,Z1153⟩,⟨Z2052,(R Z7012 u70 70),Z2052,Z2052⟩,⟨Z2819,Z7728,Z2819,Z2819⟩⟩,⟨⟨Z359,Z4747,Z359,Z359⟩,⟨(R u26 (R Z1333 u18 18) 26),Z6406,(R u26 (R Z1333 u18 18) 26),(R u26 (R Z1333 u18 18) 26)⟩,⟨(R u107 Z2229 107),(R Z7237 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2952,Z7813,Z2952,Z2952⟩⟩,⟨⟨Z606,(R (R Z4992 u32 32) u96 96),Z606,Z606⟩,⟨Z1592,Z6758,Z1592,Z1592⟩,⟨(R u16 Z2451 16),Z7535,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3239⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1009,(R (R Z5550 u32 32) u96 96),Z1009,Z1009⟩,⟨(R u109 Z1931 109),(R Z6916 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2699 49),(R Z7660 u88 88),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3873,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1188,(R (R (R Z5788 u32 32) u96 96) u126 126),Z1188,Z1188⟩,⟨Z2068,Z7052,Z2068,Z2068⟩,⟨Z2840,Z7752,Z2840,Z2840⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4805,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1397,Z6518,Z1397,Z1397⟩,⟨(R u43 Z2247 43),Z7268,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3041 107),Z7837,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z5198 u32 32) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1749,Z6810,Z1749,Z1749⟩,⟨(R u113 Z2516 113),Z7565,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R u124 Z3295 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3683,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1064,(R (R Z5666 u32 32) u96 96),Z1064,Z1064⟩,⟨Z1975,(R (R Z6972 u70 70) u88 88),Z1975,Z1975⟩,⟨Z2751,(R Z7678 u88 88),Z2751,Z2751⟩⟩,⟨⟨Z320,(R (R Z4216 u32 32) u96 96),Z320,Z320⟩,⟨Z1217,Z5842,Z1217,Z1217⟩,⟨(R Z2101 u112 112),Z7139,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2857,Z7770,Z2857,Z2857⟩⟩,⟨⟨Z489,(R (R Z4862 u32 32) u96 96),Z489,Z489⟩,⟨(R (R Z1438 u32 32) u60 60),Z6652,(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨(R u109 Z2313 109),Z7492,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 Z3096 124)⟩,⟨⟨(R Z773 u80 80),(R (R Z5317 u32 32) u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1784,Z6839,Z1784,Z1784⟩,⟨(R u113 (R u82 Z2555 82) 113),Z7595,(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩,Z3355⟩⟩,⟨⟨⟨Z164,Z3756,Z164,Z164⟩,⟨Z1104,(R (R (R Z5716 u32 32) u93 93) u96 96),Z1104,Z1104⟩,⟨Z2021,(R Z6993 u70 70),Z2021,Z2021⟩,⟨Z2783,Z7704,Z2783,Z2783⟩⟩,⟨⟨Z343,(R (R (R Z4571 u32 32) u96 96) u112 112),Z343,Z343⟩,⟨(R (R Z1304 u81 81) u90 90),(R Z6058 u70 70),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2202,(R Z7215 u88 88),Z2202,Z2202⟩,⟨Z2887,Z7788,Z2887,Z2887⟩⟩,⟨⟨(R u107 Z551 107),Z4885,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1519,(R Z6723 u70 70),Z1519,Z1519⟩,⟨(R u45 Z2330 45),Z7514,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3169⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u90 90),(R Z5385 u112 112),(R (R u82 (R Z931 u81 81) 82) u90 90),(R (R u82 (R Z931 u81 81) 82) u90 90)⟩,⟨Z1856,Z6855,Z1856,Z1856⟩,⟨(R u113 Z2617 113),Z7624,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z986 u81 81),(R Z5499 u112 112),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1885,(R Z6892 u70 70),Z1885,Z1885⟩,⟨(R u124 Z2669 124),(R Z7647 u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z188,Z3817,Z188,Z188⟩,⟨Z1157,(R (R Z5770 u32 32) u96 96),Z1157,Z1157⟩,⟨Z2056,(R Z7018 u70 70),Z2056,Z2056⟩,⟨Z2823,Z7733,Z2823,Z2823⟩⟩,⟨⟨(R u16 Z364 16),(R Z4782 u126 126),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1371,Z6434,Z1371,Z1371⟩,⟨(R u107 Z2234 107),Z7249,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u26 Z2965 26),Z7817,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z5013 u32 32) u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1618,Z6793,Z1618,Z1618⟩,⟨(R u49 Z2490 49),Z7539,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R Z5570 u126 126),Z1023,Z1023⟩,⟨Z1949,(R Z6953 u70 70),Z1949,Z1949⟩,⟨(R u113 Z2714 113),(R Z7665 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z263,Z3877,Z263,Z263⟩,⟨Z1192,(R Z5797 u112 112),Z1192,Z1192⟩,⟨Z2079,Z7098,Z2079,Z2079⟩,⟨Z2844,Z7757,Z2844,Z2844⟩⟩,⟨⟨Z406,Z4822,Z406,Z406⟩,⟨Z1404,Z6586,Z1404,Z1404⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7277,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z3079 124),Z7843,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R Z5248 u32 32) u96 96),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1768,(R Z6820 u88 88),Z1768,Z1768⟩,⟨(R u49 Z2523 49),(R Z7570 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3708,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1072,(R (R Z5671 u32 32) u96 96),Z1072,Z1072⟩,⟨Z1990,(R (R Z6976 u70 70) u88 88),Z1990,Z1990⟩,⟨Z2758,(R Z7683 u88 88),Z2758,Z2758⟩⟩,⟨⟨Z328,(R (R Z4476 u32 32) u96 96),Z328,Z328⟩,⟨Z1224,(R Z5848 u126 126),Z1224,Z1224⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7144,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2861,Z7774,Z2861,Z2861⟩⟩,⟨⟨Z500,(R (R Z4867 u32 32) u96 96),Z500,Z500⟩,⟨(R u124 Z1459 124),Z6694,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2317 109),Z7500,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 Z3100 124)⟩,⟨⟨(R u16 Z782 16),Z5336,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u107 Z1818 107),Z6843,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2575,Z7599,Z2575,Z2575⟩,Z3373⟩⟩,⟨⟨⟨Z172,Z3761,Z172,Z172⟩,⟨Z1111,(R Z5749 u93 93),Z1111,Z1111⟩,⟨Z2029,(R Z7000 u70 70),Z2029,Z2029⟩,⟨Z2787,Z7708,Z2787,Z2787⟩⟩,⟨⟨Z347,(R (R Z4588 u32 32) u96 96),Z347,Z347⟩,⟨(R u26 Z1311 26),(R Z6094 u70 70),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2206,Z7225,Z2206,Z2206⟩,⟨(R Z2891 u88 88),Z7793,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4899 u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u26 Z1537 26),(R Z6730 u70 70),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u45 Z2335 45),Z7522,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3179⟩,⟨⟨Z936,(R Z5417 u126 126),Z936,Z936⟩,⟨Z1863,Z6863,Z1863,Z1863⟩,⟨(R Z2649 u60 60),Z7630,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z995,(R (R Z5537 u93 93) u112 112),Z995,Z995⟩,⟨Z1889,(R (R Z6905 u70 70) u88 88),Z1889,Z1889⟩,⟨Z2673,(R Z7651 u88 88),Z2673,Z2673⟩⟩,⟨⟨Z192,Z3829,Z192,Z192⟩,⟨Z1161,(R (R Z5775 u32 32) u96 96),Z1161,Z1161⟩,⟨Z2060,(R Z7026 u70 70),Z2060,Z2060⟩,⟨Z2831,Z7737,Z2831,Z2831⟩⟩,⟨⟨(R u16 Z368 16),Z4790,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1385,(R Z6460 u88 88),Z1385,Z1385⟩,⟨(R u107 Z2238 107),Z7255,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2999,Z7825,Z2999,Z2999⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z5017 u32 32) u96 96),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1622 u93 93) u96 96),Z6798,(R (R Z1622 u93 93) u96 96),(R (R Z1622 u93 93) u96 96)⟩,⟨(R u113 Z2506 113),Z7545,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3653,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z1030 82),(R Z5580 u112 112),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1959,(R Z6961 u70 70),Z1959,Z1959⟩,⟨(R u113 Z2725 113),(R Z7669 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3881,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1196 u88 88),(R Z5807 u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2087,(R Z7109 u88 88),Z2087,Z2087⟩,⟨Z2849,Z7761,Z2849,Z2849⟩⟩,⟨⟨(R u65 Z440 65),Z4842,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,Z6599,Z1410,Z1410⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7284,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 Z3085 124),Z7850,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R Z5269 u32 32) u96 96),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1772,(R Z6824 u88 88),Z1772,Z1772⟩,⟨(R u49 Z2528 49),(R Z7577 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3325⟩⟩,⟨⟨⟨Z141,Z3715,Z141,Z141⟩,⟨(R Z1091 u81 81),(R Z5701 u112 112),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1994 u70 70),(R (R Z6981 u70 70) u88 88),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2764,(R Z7687 u88 88),Z2764,Z2764⟩⟩,⟨⟨Z332,(R (R Z4556 u32 32) u96 96),Z332,Z332⟩,⟨Z1254,(R Z5865 u112 112),Z1254,Z1254⟩,⟨Z2175,Z7157,Z2175,Z2175⟩,⟨Z2869,Z7778,Z2869,Z2869⟩⟩,⟨⟨(R u43 Z519 43),Z4872,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1471,Z6708,Z1471,Z1471⟩,⟨(R u109 Z2322 109),(R Z7504 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u124 Z3104 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5373 u32 32) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1830 107),Z6847,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2602 113),Z7604,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3382⟩⟩,⟨⟨⟨Z176,Z3769,Z176,Z176⟩,⟨Z1130,(R (R (R Z5756 u32 32) u96 96) u112 112),Z1130,Z1130⟩,⟨Z2043,(R Z7004 u70 70),Z2043,Z2043⟩,⟨Z2801,Z7717,Z2801,Z2801⟩⟩,⟨⟨Z351,(R (R Z4704 u112 112) u126 126),Z351,Z351⟩,⟨(R u26 Z1319 26),(R Z6186 u88 88),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u43 Z2217 43),(R Z7229 u88 88),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2916,Z7798,Z2916,Z2916⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4942 u32 32) u96 96),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1584,Z6742,Z1584,Z1584⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7526,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3183⟩,⟨⟨Z958,(R (R (R Z5454 u32 32) u93 93) u96 96),Z958,Z958⟩,⟨Z1870,Z6869,Z1870,Z1870⟩,⟨(R Z2653 u60 60),(R Z7634 u88 88),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3585,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z999,(R (R Z5545 u32 32) u96 96),Z999,Z999⟩,⟨(R u109 Z1918 109),(R Z6909 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2682 49),(R Z7656 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3854,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1167,(R (R (R (R Z5781 u32 32) u96 96) u112 112) u126 126),Z1167,Z1167⟩,⟨Z2064,(R Z7032 u70 70),Z2064,Z2064⟩,⟨Z2836,Z7743,Z2836,Z2836⟩⟩,⟨⟨Z372,Z4795,Z372,Z372⟩,⟨Z1392,(R Z6486 u88 88),Z1392,Z1392⟩,⟨Z2242,Z7261,Z2242,Z2242⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7832,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5029,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6805,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2511 113),Z7557,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3266⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3675,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1044,(R (R Z5658 u93 93) u112 112),Z1044,Z1044⟩,⟨Z1966,(R Z6967 u70 70),Z1966,Z1966⟩,⟨Z2736,(R Z7674 u88 88),Z2736,Z2736⟩⟩,⟨⟨Z308,Z3885,Z308,Z308⟩,⟨Z1205,(R Z5828 u112 112),Z1205,Z1205⟩,⟨(R Z2096 u112 112),Z7127,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2853,Z7765,Z2853,Z2853⟩⟩,⟨⟨Z459,(R Z4858 u93 93),Z459,Z459⟩,⟨(R u26 Z1415 26),Z6616,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u45 Z2309 45),Z7289,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u124 Z3091 124)⟩,⟨⟨Z761,(R (R Z5273 u32 32) u96 96),Z761,Z761⟩,⟨Z1779,Z6831,Z1779,Z1779⟩,⟨(R u113 Z2551 113),Z7589,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3339⟩⟩,⟨⟨⟨Z159,Z3733,Z159,Z159⟩,⟨Z1097,(R (R (R Z5711 u32 32) u93 93) u96 96),Z1097,Z1097⟩,⟨Z2006,(R Z6988 u70 70),Z2006,Z2006⟩,⟨Z2776,Z7693,Z2776,Z2776⟩⟩,⟨⟨Z336,(R (R Z4565 u32 32) u96 96),Z336,Z336⟩,⟨Z1280,Z6008,Z1280,Z1280⟩,⟨Z2180,(R Z7203 u88 88),Z2180,Z2180⟩,⟨Z2877,Z7783,Z2877,Z2877⟩⟩,⟨⟨(R u107 Z542 107),(R Z4878 u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1487,(R Z6717 u70 70),Z1487,Z1487⟩,⟨(R u109 Z2326 109),(R Z7509 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u82 Z922 82),(R (R Z5378 u32 32) u96 96),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1849,Z6851,Z1849,Z1849⟩,⟨(R u113 Z2612 113),Z7610,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3433⟩⟩,⟨⟨⟨Z180,Z3794,Z180,Z180⟩,⟨Z1149,(R (R Z5761 u32 32) u96 96),Z1149,Z1149⟩,⟨Z2048,(R Z7008 u70 70),Z2048,Z2048⟩,⟨Z2815,Z7723,Z2815,Z2815⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z4741 u32 32) u96 96),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u26 (R Z1328 u18 18) 26),Z6350,(R u26 (R Z1328 u18 18) 26),(R u26 (R Z1328 u18 18) 26)⟩,⟨(R u43 Z2225 43),(R Z7233 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2934 113),Z7809,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z593,(R (R Z4956 u32 32) u96 96),Z593,Z593⟩,⟨Z1588,Z6754,Z1588,Z1588⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7531,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3234⟩,⟨⟨Z968,(R (R Z5467 u32 32) u96 96),Z968,Z968⟩,⟨Z1876,Z6873,Z1876,Z1876⟩,⟨Z2661,(R Z7639 u88 88),Z2661,Z2661⟩,Z3525⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37641 ok37641)
