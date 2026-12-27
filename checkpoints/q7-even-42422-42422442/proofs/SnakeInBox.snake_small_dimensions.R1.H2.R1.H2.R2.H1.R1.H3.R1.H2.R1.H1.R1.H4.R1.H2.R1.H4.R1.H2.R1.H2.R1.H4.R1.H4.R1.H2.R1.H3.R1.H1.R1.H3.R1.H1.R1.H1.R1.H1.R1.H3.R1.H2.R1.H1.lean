import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s28082 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244397) (lf 57349) (lf 57349)) (node (lf 26940786663461) (lf 918839882200645660) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062962225558880396) (lf 6789041407241773760524) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 140203907735787)) (node (node (lf 92918464454791) (lf 756694358199435294) (lf 92918464454791) (lf 92918464454791)) (node (lf 130854635782310) (lf 9298275992726942973982) (lf 130854635782310) (lf 130854635782310)) (node (lf 2023623) (lf 1310800) (lf 2023623) (lf 2023623)) (lf 2023543)) (node (node (lf 10671480971) (lf 16644333688) (lf 10671480971) (lf 10671480971)) (node (lf 9224227824150620029082) (lf 123158187999296) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 8707718987882426777656) (lf 843877) (lf 843877)) (lf 1148555359906676926)) (node (node (lf 10671579275) (lf 1008900884195442704) (lf 10671579275) (lf 10671579275)) (node (lf 15369609413) (lf 9372063005305799114848) (lf 15369609413) (lf 15369609413)) (lf 136904835915977) (lf 3211569))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 57728186064937) (lf 1080987063388209180) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535523156041) (lf 101164465455116) (lf 44535523156041) (lf 44535523156041)) (lf 62129856946257)) (node (node (lf 5033271307) (lf 1135014319085289502) (lf 5033271307) (lf 5033271307)) (node (lf 1378164162030886946) (lf 8265006128515753967656) (lf 1378164162030886946) (lf 1378164162030886946)) (node (lf 761931) (lf 101166076067876) (lf 761931) (lf 761931)) (lf 13872496543863466033208)) (node (node (lf 44533509398537) (lf 1008913531800387648) (lf 44533509398537) (lf 44533509398537)) (node (lf 35738356244511) (lf 123159127523406) (lf 35738356244511) (lf 35738356244511)) (node (lf 1990851) (lf 15839232108) (lf 1990851) (lf 1990851)) (lf 3326217)) (node (node (lf 88521357615255) (lf 7527172381168909221904) (lf 88521357615255) (lf 88521357615255)) (node (lf 57729796874309) (lf 14966833214) (lf 57729796874309) (lf 57729796874309)) (lf 9150666052579047833768) (lf 3408193))) (node (node (node (lf 11074084997) (lf 3473791) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279962452104) (lf 918828892587393054) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 53331750363153) (lf 9529851918) (lf 53331750363153) (lf 53331750363153)) (lf 132507124990184)) (node (node (lf 9887580933094851559428) (lf 112161729380387) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16443220153) (lf 918836590108311610) (lf 16443220153) (lf 16443220153)) (node (lf 1126021967398912154) (lf 12617826342) (lf 1126021967398912154) (lf 1126021967398912154)) (lf 17114833147)) (node (node (lf 10134659219) (lf 1135019269370642508) (lf 10134659219) (lf 10134659219)) (node (lf 17114325151) (lf 9150503897146556252218) (lf 17114325151) (lf 17114325151)) (node (lf 15638241477) (lf 16375513168) (lf 15638241477) (lf 15638241477)) (lf 3408153)) (node (node (lf 1008911880453079184) (lf 927828389891653660) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 972888033719779464) (lf 7010402333927667777544) (lf 972888033719779464) (lf 972888033719779464)) (lf 1941613) (lf 3342667))) (node (node (node (lf 13355786375) (lf 13087637532) (lf 13355786375) (lf 13355786375)) (node (lf 846771849111306380) (lf 9150422816960100646942) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 729159) (lf 12617777200) (lf 729159) (lf 729159)) (lf 139104933028083)) (node (node (lf 1171471) (lf 12885426211) (lf 1171471) (lf 1171471)) (node (lf 8120705081) (lf 1117015864433901664) (lf 8120705081) (lf 8120705081)) (node (lf 778271) (lf 129749620490288) (lf 778271) (lf 778271)) (lf 139105067245805)) (node (node (lf 10671546503) (lf 864770297587531792) (lf 10671546503) (lf 10671546503)) (node (lf 106115490054304) (lf 9298167925027583557696) (lf 106115490054304) (lf 106115490054304)) (lf 16040911015) (lf 3178789)) (node (node (lf 125905692598437) (lf 139649520484380) (lf 125905692598437) (lf 125905692598437)) (node (lf 59928551710733) (lf 1044909887320358920) (lf 59928551710733) (lf 59928551710733)) (lf 139104127590605) (lf 3473761)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 31339370061863) (lf 1144019866924613660) (lf 31339370061863) (lf 31339370061863)) (node (lf 1695823) (lf 87970326118412) (lf 1695823) (lf 1695823)) (lf 16175194343)) (node (node (lf 110510650499205) (lf 10940039198) (lf 110510650499205) (lf 110510650499205)) (node (lf 35737416572945) (lf 102265856147496) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510288969) (lf 747687701318516772) (lf 6510288969) (lf 6510288969)) (lf 8523800691)) (node (node (lf 13892837519) (lf 16913031292) (lf 13892837519) (lf 13892837519)) (node (lf 12953559227) (lf 139650862661696) (lf 12953559227) (lf 12953559227)) (node (lf 106994141370981130044981282) (lf 1062950674377605176) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227907)) (node (node (lf 837756402512576650) (lf 102264245534736) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1630279) (lf 104464342736958) (lf 1630279) (lf 1630279)) (lf 132506789388489) (lf 3162419))) (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 128104447402149) (lf 1144046255204073500) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750412361) (lf 104463000387596) (lf 53331750412361) (lf 53331750412361)) (lf 62129856716849)) (node (node (lf 10403029131) (lf 864783498371137576) (lf 10403029131) (lf 10403029131)) (node (lf 16308920467) (lf 9298167911833444024360) (lf 16308920467) (lf 16308920467)) (node (lf 1007699) (lf 104464611000356) (lf 1007699) (lf 1007699)) (lf 136904835801273)) (node (node (lf 10035389090457605734408) (lf 918844288233209928) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1432179870104240158) (lf 139651802185806) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 7315726437) (lf 8560172060188781084734) (lf 7315726437) (lf 7315726437)) (lf 3293453)) (node (node (lf 8191075032088930599054) (lf 7600977371862391160848) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135754527527676485877828) (lf 1826896) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7315742763) (lf 3522881))) (node (node (node (lf 13221601413) (lf 112163272884259) (lf 13221601413) (lf 13221601413)) (node (lf 11611234443) (lf 1144008873956327454) (lf 11611234443) (lf 11611234443)) (node (lf 942163) (lf 101164599672846) (lf 942163) (lf 942163)) (lf 7852679219)) (node (node (lf 9887797112474236461060) (lf 123158389948512) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12684927125) (lf 918844286689706056) (lf 12684927125) (lf 12684927125)) (node (lf 8389369933) (lf 129753513033766) (lf 8389369933) (lf 8389369933)) (lf 17114816755)) (node (node (lf 801725406134829203) (lf 1117015860944044067) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 175926223028280) (lf 9298167921729048674362) (lf 175926223028280) (lf 175926223028280)) (lf 15906676901) (lf 3375389)) (node (node (lf 352291) (lf 1134993975837704220) (lf 352291) (lf 352291)) (node (lf 1044953874296242312) (lf 6125057697579801018376) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 13429734148749317144652) (lf 3359055))) (node (node (node (lf 11208417415) (lf 1597468) (lf 11208417415) (lf 11208417415)) (node (lf 1062952877763625100) (lf 7600923336363444011038) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 974931) (lf 11946688562) (lf 974931) (lf 974931)) (lf 16980549875)) (node (node (lf 9961376916589078724614) (lf 13423370312) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16711622825) (lf 105565599039546) (lf 16711622825) (lf 16711622825)) (node (lf 1826975) (lf 1071984262045827120) (lf 1826975) (lf 1826975)) (lf 1139548160517701820)) (node (node (lf 1261038683465875464) (lf 1080943082922541072) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1614019) (lf 8855355999663247949896) (lf 1614019) (lf 1614019)) (lf 66527500755017) (lf 3326245)) (node (node (lf 15369347237) (lf 13690830876) (lf 15369347237) (lf 15369347237)) (node (lf 59928551661581) (lf 855787292420718600) (lf 59928551661581) (lf 59928551661581)) (lf 9298240007368016167116) (lf 3162467)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 57727112241161) (lf 927853678659469340) (lf 57727112241161) (lf 57727112241161)) (node (lf 100948774286038799349235726) (lf 103363488645132) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 140203773485263)) (node (node (lf 900799099506311300) (lf 900827138461597726) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1369129474381381648) (lf 113260972589096) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 729161) (lf 8560036937906308562980) (lf 729161) (lf 729161)) (lf 16712130791)) (node (node (lf 26939175854093) (lf 17047249022) (lf 26939175854093) (lf 26939175854093)) (node (lf 16980091067) (lf 138551887888456) (lf 16980091067) (lf 16980091067)) (node (lf 1876163) (lf 104466221760574) (lf 1876163) (lf 1876163)) (lf 3318163)) (node (node (lf 1279072873654468620) (lf 123154966773776) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 13893181639) (lf 107757710114864) (lf 13893181639) (lf 13893181639)) (lf 136905372803273) (lf 3359035))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 101716168319113) (lf 7379454321087469649950) (lf 101716168319113) (lf 101716168319113)) (node (lf 53331750412305) (lf 130851279847436) (lf 53331750412305) (lf 53331750412305)) (lf 62129454063665)) (node (node (lf 13624500363) (lf 1008913530189774888) (lf 13624500363) (lf 13624500363)) (node (lf 12416606373) (lf 13423181896) (lf 12416606373) (lf 12416606373)) (node (lf 1007643) (lf 103365233475622) (lf 1007643) (lf 1007643)) (lf 9187586568371679461560)) (node (node (lf 88520417976457) (lf 1117002666804314147) (lf 88520417976457) (lf 88520417976457)) (node (lf 106115691405471) (lf 139653010145376) (lf 106115691405471) (lf 106115691405471)) (node (lf 7852630117) (lf 127556100358206) (lf 7852630117) (lf 7852630117)) (lf 3293455)) (node (node (lf 8191210140077751713934) (lf 8855364976076177129488) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99135754527527676485861384) (lf 720652915320127496) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16846266603) (lf 3227973))) (node (node (node (lf 7231862348606289805445) (lf 9663963152) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12550758539) (lf 112160789856286) (lf 12550758539) (lf 12550758539)) (node (lf 16443482309) (lf 9530114062) (lf 16443482309) (lf 16443482309)) (lf 16577880243)) (node (node (lf 112709673787525) (lf 138551552737404) (lf 112709673787525) (lf 112709673787525)) (node (lf 846777896962130068) (lf 927853684967718988) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 15101305037) (lf 101160438923312) (lf 15101305037) (lf 15101305037)) (lf 16846250171)) (node (node (lf 1243008891726479364) (lf 1144037463741677664) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 106115691421857) (lf 8855337980866691924032) (lf 106115691421857) (lf 106115691421857)) (lf 1892455) (lf 3490077)) (node (node (lf 1400995) (lf 927833887449874460) (lf 1400995) (lf 1400995)) (node (lf 99740291179273090748661770) (lf 90169080578056) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 139104127639725) (lf 3424599))) (node (node (node (lf 1140924423) (lf 112161125400604) (lf 1140924423) (lf 1140924423)) (node (lf 12819193999) (lf 9371810767442782191646) (lf 12819193999) (lf 12819193999)) (node (lf 974871) (lf 12617777232) (lf 974871) (lf 974871)) (lf 16980582645)) (node (node (lf 9731956875) (lf 15033720928) (lf 9731956875) (lf 9731956875)) (node (lf 34638576115755) (lf 123157785346106) (lf 34638576115755) (lf 34638576115755)) (node (lf 1585320401457348696) (lf 15972810800) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14093884496544902529118)) (node (node (lf 1261056277933621256) (lf 7084306408210998558736) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 55530505183301) (lf 8265069198701746569292) (lf 55530505183301) (lf 55530505183301)) (lf 62129453998121) (lf 3309863)) (node (node (lf 1324114368224616482) (lf 16643981340) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 130305886871749) (lf 7231979435594699227144) (lf 130305886871749) (lf 130305886871749)) (lf 9298226494919463764140) (lf 3342691)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 31338833158153) (lf 1135019264605519900) (lf 31338833158153) (lf 31338833158153)) (node (lf 999912930287337614) (lf 7010591487311040937996) (lf 999912930287337614) (lf 999912930287337614)) (lf 17114718415)) (node (node (lf 900812294115631236) (lf 1116979577059827742) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11216124835161333628944) (lf 138549740404776) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 2040025) (lf 90165322580004) (lf 2040025) (lf 2040025)) (lf 2039929)) (node (node (lf 44533509398543) (lf 900827140743299136) (lf 44533509398543) (lf 44533509398543)) (node (lf 139101174472877) (lf 131955086458956) (lf 139101174472877) (lf 139101174472877)) (node (lf 1892515) (lf 13154877508) (lf 1892515) (lf 1892515)) (lf 3178761)) (node (node (lf 10551960965571011592206) (lf 139647641436176) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13893165191) (lf 12348710968) (lf 13893165191) (lf 13893165191)) (lf 9150666052579048063176) (lf 3244351))) (node (node (node (lf 4630683653) (lf 3359103) (lf 4630683653) (lf 4630683653)) (node (lf 828755251310133384) (lf 9297915704756752678942) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 62128917192781) (lf 828740400520232974) (lf 62128917192781) (lf 62128917192781)) (lf 13577312604388730732592)) (node (node (lf 42333143932939) (lf 1409091) (lf 42333143932939) (lf 42333143932939)) (node (lf 12013838485) (lf 16107536496) (lf 12013838485) (lf 12013838485)) (node (lf 1810587) (lf 7010591501604692099110) (lf 1810587) (lf 1810587)) (lf 8523849851)) (node (node (lf 87970662170760) (lf 1144024269602144328) (lf 87970662170760) (lf 87970662170760)) (node (lf 140200686117023) (lf 138555109113976) (lf 140200686117023) (lf 140200686117023)) (node (lf 7852564517) (lf 15570108496) (lf 7852564517) (lf 7852564517)) (lf 3227925)) (node (node (lf 123708011454609) (lf 9372062961325334003728) (lf 123708011454609) (lf 123708011454609)) (node (lf 128107668906181) (lf 630578719991365640) (lf 128107668906181) (lf 128107668906181)) (lf 16040943819) (lf 3408201))) (node (node (node (lf 2617368583) (lf 878304191582781456) (lf 2617368583) (lf 2617368583)) (node (lf 95119232770189) (lf 136350046027806) (lf 95119232770189) (lf 95119232770189)) (node (lf 120960776175764) (lf 91270202916902) (lf 120960776175764) (lf 120960776175764)) (lf 68727597867123)) (node (node (lf 918813498284261508) (lf 12482723875) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1098981675118133396) (lf 1008919577772163150) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 16980353229) (lf 12617121840) (lf 16980353229) (lf 16980353229)) (lf 1711436586065756268)) (node (node (lf 188435) (lf 1135043458626453624) (lf 188435) (lf 188435)) (node (lf 106115624304824) (lf 9371864829330008408128) (lf 106115624304824) (lf 106115624304824)) (lf 16040927463) (lf 3440927)) (node (node (lf 10773348921001831055364) (lf 109962706092060) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15772278987) (lf 91268592222216) (lf 15772278987) (lf 15772278987)) (lf 132507057823917) (lf 3318163))) (node (node (node (lf 4899086345) (lf 131954482479132) (lf 4899086345) (lf 4899086345)) (node (lf 16040583335) (lf 9150593953745941037086) (lf 16040583335) (lf 16040583335)) (node (lf 2023641) (lf 12751994942) (lf 2023641) (lf 2023641)) (lf 16980549861)) (node (node (lf 113809185431687) (lf 16107462768) (lf 113809185431687) (lf 113809185431687)) (node (lf 105015911211163) (lf 139650460008506) (lf 105015911211163) (lf 105015911211163)) (node (lf 1013431976714764448) (lf 1071960077756121144) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 140204578889919)) (node (node (lf 1946378251) (lf 837764098355052560) (lf 1946378251) (lf 1946378251)) (node (lf 13758963909) (lf 8855446074954330406990) (lf 13758963909) (lf 13758963909)) (lf 108807751456828358694338600) (lf 3244331)) (node (node (lf 15503532199) (lf 1008908577555300380) (lf 15503532199) (lf 15503532199)) (node (lf 130305886822541) (lf 1098953083654373384) (lf 130305886822541) (lf 130305886822541)) (lf 69826572574799) (lf 3309929))))) (node (node (node (node (node (lf 90117) (lf 3309933) (lf 90117) (lf 90117)) (node (lf 31338833174565) (lf 927847081589604380) (lf 31338833174565) (lf 31338833174565)) (node (lf 1062970472097464460) (lf 7010402336126691033100) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16175194347)) (node (node (lf 110510650499207) (lf 94568940027934) (lf 110510650499207) (lf 110510650499207)) (node (lf 130853293572238) (lf 9372062969021915398174) (lf 130853293572238) (lf 130853293572238)) (node (lf 1630359) (lf 15570567272) (lf 1630359) (lf 1630359)) (lf 8121147507)) (node (node (lf 13892706443) (lf 16643981379) (lf 13892706443) (lf 13892706443)) (node (lf 9224227824150619963546) (lf 131954281152576) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876645) (lf 882806687403638840) (lf 876645) (lf 876645)) (lf 1148553160883421374)) (node (node (lf 12550660251) (lf 1080958478233501712) (lf 12550660251) (lf 12550660251)) (node (lf 13758931077) (lf 9372081019704308629600) (lf 13758931077) (lf 13758931077)) (lf 136904835915945) (lf 3244337))) (node (node (node (lf 1597587) (lf 3473785) (lf 1597587) (lf 1597587)) (node (lf 57727649128457) (lf 1117015860944044060) (lf 57727649128457) (lf 57727649128457)) (node (lf 53331750412365) (lf 103363488907276) (lf 53331750412365) (lf 53331750412365)) (lf 62129856946225)) (node (node (lf 2885804043) (lf 1144021518340046878) (lf 2885804043) (lf 2885804043)) (node (lf 1378164161560985618) (lf 8855301938875533361192) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1007709) (lf 855787294299766820) (lf 1007709) (lf 1007709)) (lf 13872496543862660726840)) (node (node (lf 10035389073414974177288) (lf 1080969474624847936) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 69823350956091) (lf 131955220676686) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990819) (lf 15973449838) (lf 1990819) (lf 1990819)) (lf 3178765)) (node (node (lf 88521357615247) (lf 8265042144118633463824) (lf 88521357615247) (lf 88521357615247)) (node (lf 44535120437257) (lf 13154017348) (lf 44535120437257) (lf 44535120437257)) (lf 9150666052578913616040) (lf 3440961))) (node (node (node (lf 13221568645) (lf 3506559) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 1008900885134966814) (lf 1400875) (lf 1400875)) (node (lf 62127843385361) (lf 846777894545326094) (lf 62127843385361) (lf 62127843385361)) (lf 16175186156)) (node (node (lf 81000833945388945089052676) (lf 112161730093132) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416491669) (lf 1008908582655885370) (lf 12416491669) (lf 12416491669)) (node (lf 6510321741) (lf 1044926379995037734) (lf 6510321741) (lf 6510321741)) (lf 16980599027)) (node (node (lf 10403094675) (lf 1144026468625399884) (lf 10403094675) (lf 10403094675)) (node (lf 1144019871287689374) (lf 8265069188806141919290) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15638241445) (lf 8781713156148537688168) (lf 15638241445) (lf 15638241445)) (lf 3424537)) (node (node (lf 123158188531856) (lf 1008893184392282140) (lf 123158188531856) (lf 123158188531856)) (node (lf 1044945627757707400) (lf 87970057420808) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 68727060930667) (lf 3391821))) (node (node (node (lf 10134610055) (lf 286748) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877763674276) (lf 9297996769550045495326) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 974937) (lf 10738073648) (lf 974937) (lf 974937)) (lf 16712114419)) (node (node (lf 43432789811215) (lf 12886237248) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639529) (lf 1117024660526923888) (lf 8120639529) (lf 8120639529)) (node (lf 1843423) (lf 130849266335792) (lf 1843423) (lf 1843423)) (lf 1139548161054703836)) (node (node (lf 86871553228934) (lf 900799095143366672) (lf 86871553228934) (lf 86871553228934)) (node (lf 1597507) (lf 9371954901322555981888) (lf 1597507) (lf 1597507)) (lf 15503777959) (lf 3195173)) (node (node (lf 11342749829) (lf 12482723868) (lf 11342749829) (lf 11342749829)) (node (lf 59928820162629) (lf 9127198728) (lf 59928820162629) (lf 59928820162629)) (lf 139104127590573) (lf 3490145)))) (node (node (node (node (lf 1138821) (lf 3342703) (lf 1138821) (lf 1138821)) (node (lf 26940786663433) (lf 918844280247222300) (lf 26940786663433) (lf 26940786663433)) (node (lf 61028331806735) (lf 10738565132) (lf 61028331806735) (lf 61028331806735)) (lf 140203907735759)) (node (node (lf 110512261111941) (lf 10603749406) (lf 110512261111941) (lf 110512261111941)) (node (lf 62126769446953) (lf 105564391079976) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120967257) (lf 6789149506826970382372) (lf 8120967257) (lf 8120967257)) (lf 8523800679)) (node (node (lf 7600770206283894702214) (lf 17046683683) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 106115557187757) (lf 123158724870216) (lf 106115557187757) (lf 106115557187757)) (node (lf 1892581) (lf 12348686392) (lf 1892581) (lf 1892581)) (lf 3252619)) (node (node (lf 1279038238836817932) (lf 105562780467216) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5302198343) (lf 1310803) (lf 5302198343) (lf 5302198343)) (lf 132506789388457) (lf 3227955))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (node (lf 101716168335497) (lf 1144050653250650140) (lf 101716168335497) (lf 101716168335497)) (node (lf 62127843434569) (lf 882782498147827724) (lf 62127843434569) (lf 62127843434569)) (lf 62129722695761)) (node (node (lf 11476770955) (lf 878307491728326696) (lf 11476770955) (lf 11476770955)) (node (lf 133603213598867) (lf 9372062974519473537064) (lf 133603213598867) (lf 133603213598867)) (node (lf 679963) (lf 1044925280483409956) (lf 679963) (lf 679963)) (lf 1121531563521933528)) (node (node (lf 79724190736521) (lf 927851487487967304) (lf 79724190736521) (lf 79724190736521)) (node (lf 1432213955031851066) (lf 131956428636256) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 7852597349) (lf 107764890763326) (lf 7852597349) (lf 7852597349)) (lf 3326221)) (node (node (lf 8191210140627843104918) (lf 8265060158517142978576) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99135164195684672269221896) (lf 15570108499) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7449960523) (lf 3547567))) (node (node (node (lf 11074183301) (lf 107212047613968) (lf 11074183301) (lf 11074183301)) (node (lf 15772000427) (lf 102265185058846) (lf 15772000427) (lf 15772000427)) (node (lf 679955) (lf 103363623125006) (lf 679955) (lf 679955)) (lf 16577896691)) (node (node (lf 95117487743115) (lf 131954482970736) (lf 95117487743115) (lf 95117487743115)) (node (lf 16443220133) (lf 1080973873275338824) (lf 16443220133) (lf 16443220133)) (node (lf 6241755165) (lf 130853024677926) (lf 6241755165) (lf 6241755165)) (lf 17114816747)) (node (node (lf 1220629) (lf 1117015860944044099) (lf 1220629) (lf 1220629)) (node (lf 175926223028272) (lf 9371954898024021098554) (lf 175926223028272) (lf 175926223028272)) (lf 16443547845) (lf 3391773)) (node (node (lf 417827) (lf 1144001175226662940) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 738665108900970504) (lf 1663051) (lf 1663051)) (lf 139104396091627) (lf 3457359))) (node (node (node (lf 13356032135) (lf 107214866432028) (lf 13356032135) (lf 13356032135)) (node (lf 12819194023) (lf 8265006123018195828766) (lf 12819194023) (lf 12819194023)) (node (lf 679959) (lf 103366442352696) (lf 679959) (lf 679959)) (lf 2007283)) (node (node (lf 9961593089371192508422) (lf 13691805772) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 136902151184553) (lf 109963645616186) (lf 136902151184553) (lf 136902151184553)) (node (lf 1843297) (lf 15570108464) (lf 1843297) (lf 1843297)) (lf 9335178535360133824700)) (node (node (lf 1261056275651919880) (lf 1143993478645252112) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1630403) (lf 8855365006862502707272) (lf 1630403) (lf 1630403)) (lf 66528037642341) (lf 3162407)) (node (node (lf 8412490009117514285188) (lf 13825064988) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100344827939109294114947140) (lf 103363220471816) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 9298240007368016167084) (lf 3228003)))) (node (node (node (node (lf 1138823) (lf 3506545) (lf 1138823) (lf 1138823)) (node (lf 31339370061861) (lf 1008918473160097820) (lf 31339370061861) (lf 31339370061861)) (node (lf 100949364644900102929465358) (lf 855760899175481356) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17114718443)) (node (node (lf 7379454313395251101828) (lf 918841536971112478) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1369155863667154984) (lf 123156577386536) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 991321) (lf 91270471270436) (lf 991321) (lf 991321)) (lf 17114783987)) (node (node (lf 44531361898509) (lf 900827140340645946) (lf 44531361898509) (lf 44531361898509)) (node (lf 139100906021037) (lf 139651399532616) (lf 139100906021037) (lf 139100906021037)) (node (lf 1925351) (lf 1044939579771912254) (lf 1925351) (lf 1925351)) (lf 3326211)) (node (node (lf 1279072873654419468) (lf 131951059927056) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 15503794375) (lf 679984) (lf 15503794375) (lf 15503794375)) (lf 136905372803241) (lf 3391803))) (node (node (node (lf 2483134469) (lf 3441021) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160357) (lf 7527028273677414498334) (lf 128105521160357) (lf 128105521160357)) (node (lf 62127843434513) (lf 87970460073998) (lf 62127843434513) (lf 62127843434513)) (lf 13577312605488510992464)) (node (node (lf 7453250302387237781643) (lf 1135014319756378152) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416606357) (lf 13691617356) (lf 12416606357) (lf 12416606357)) (node (lf 104576584825608356753915930) (lf 91264834207782) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1121531562716496056)) (node (node (lf 720655664502898824) (lf 1117002666804314179) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 140200686117051) (lf 136355548954736) (lf 140200686117051) (lf 140200686117051)) (node (lf 7315693637) (lf 13153992772) (lf 7315693637) (lf 7315693637)) (lf 3457297)) (node (node (lf 106113677910161) (lf 8855446040869469945872) (lf 106113677910161) (lf 106113677910161)) (node (lf 128106595147973) (lf 630578717843881992) (lf 128106595147973) (lf 128106595147973)) (lf 15906726091) (lf 3260741))) (node (node (node (lf 1006706695) (lf 10939924496) (lf 1006706695) (lf 1006706695)) (node (lf 15772115115) (lf 113260301500446) (lf 15772115115) (lf 15772115115)) (node (lf 14832672917) (lf 130851414065166) (lf 14832672917) (lf 14832672917)) (lf 16846315699)) (node (node (lf 112711552868493) (lf 139649520484387) (lf 112711552868493) (lf 112711552868493)) (node (lf 1098981675520901284) (lf 1008918478260535372) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 16980386013) (lf 1044936275599491120) (lf 16980386013) (lf 16980386013)) (lf 9372081034555501134010)) (node (node (lf 1220755) (lf 1117024662070427760) (lf 1220755) (lf 1220755)) (node (lf 106115691389089) (lf 7600977398250670227520) (lf 106115691389089) (lf 106115691389089)) (lf 7449944167) (lf 3522845)) (node (node (lf 1466531) (lf 1144006672784883740) (lf 1466531) (lf 1466531)) (node (lf 13893214411) (lf 747672308155727880) (lf 13893214411) (lf 13893214411)) (lf 130307900154029) (lf 3359067))) (node (node (node (lf 4899020807) (lf 112163272884252) (lf 4899020807) (lf 4899020807)) (node (lf 16040583339) (lf 8855337962174994251806) (lf 16040583339) (lf 16040583339)) (node (lf 103367511432038938879508502) (lf 127555966599272) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16712114405)) (node (node (lf 113809185431691) (lf 15033172035) (lf 113809185431691) (lf 113809185431691)) (node (lf 11585104751532957909018) (lf 131953878499386) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1585320401457348688) (lf 12617924658) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 14093884496544902398014)) (node (node (lf 1269787) (lf 8855193839290336739344) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 8855365009061525962828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 66527500509225) (lf 3326247)) (node (node (lf 10847144904496058220550) (lf 16912449564) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 112713566560397) (lf 855758701360300040) (lf 112713566560397) (lf 112713566560397)) (lf 9298240007367613317292) (lf 3178857)))) (node (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (node (lf 57728185999397) (lf 1144026463994478620) (lf 57728185999397) (lf 57728185999397)) (node (lf 1071978770998050958) (lf 7231952416195958210572) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 9372026984762366017742)) (node (node (lf 1138699) (lf 1116982328389730334) (lf 1138699) (lf 1138699)) (node (lf 11216124835161333628944) (lf 139649252048936) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 15101272265) (lf 1044925280483147812) (lf 15101272265) (lf 15101272265)) (lf 66528306077753)) (node (node (lf 26939175837705) (lf 918839888039215168) (lf 26939175837705) (lf 26939175837705)) (node (lf 16980091053) (lf 136353133035596) (lf 16980091053) (lf 16980091053)) (node (lf 1990891) (lf 134153036005456) (lf 1990891) (lf 1990891)) (lf 3211529)) (node (node (lf 10551960982613777399830) (lf 7527136352371890192400) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8486430125394151096454) (lf 12617146448) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9150666052579048063144) (lf 3326271))) (node (node (node (lf 4630814725) (lf 3383707) (lf 4630814725) (lf 4630814725)) (node (lf 1044936279962468516) (lf 11544018974) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 53331750395921) (lf 103363622862862) (lf 53331750395921) (lf 53331750395921)) (lf 132507192107241)) (node (node (lf 15944059559941) (lf 1597612) (lf 15944059559941) (lf 15944059559941)) (node (lf 16443138213) (lf 16644407416) (lf 16443138213) (lf 16443138213)) (node (lf 2056395) (lf 8560118003799113007142) (lf 2056395) (lf 2056395)) (lf 8389615723)) (node (node (lf 87970662154376) (lf 927853686511222860) (lf 87970662154376) (lf 87970662154376)) (node (lf 12819325087) (lf 139654620758136) (lf 12819325087) (lf 12819325087)) (node (lf 6778560549) (lf 1071986461069115472) (lf 6778560549) (lf 6778560549)) (lf 3293461)) (node (node (lf 105563922088080) (lf 10603446300) (lf 105563922088080) (lf 105563922088080)) (node (lf 128106595131529) (lf 720654014831771656) (lf 128106595131529) (lf 128106595131529)) (lf 16040943787) (lf 3424585))) (node (node (node (lf 9597689991) (lf 878307490117713936) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125925) (lf 138549069316126) (lf 130303739125925) (lf 130303739125925)) (node (lf 134155184308372) (lf 11141382182) (lf 134155184308372) (lf 134155184308372)) (lf 68727597867109)) (node (node (lf 918828891648401546) (lf 12483584058) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1098981675520786580) (lf 1117005968829251662) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 794719) (lf 127555966140464) (lf 794719) (lf 794719)) (lf 1711436586065756252)) (node (node (lf 253975) (lf 1144052856904466556) (lf 253975) (lf 253975)) (node (lf 869299194305118368) (lf 8265069192104676802624) (lf 869299194305118368) (lf 869299194305118368)) (lf 16577798375) (lf 3473695)) (node (node (lf 1315106069256880132) (lf 112161729380380) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13893197963) (lf 828737101985349640) (lf 13893197963) (lf 13893197963)) (lf 139104396091597) (lf 3375457))) (node (node (node (lf 40134926016521) (lf 136352529055772) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040386703) (lf 9298167906335885885470) (lf 16040386703) (lf 16040386703)) (node (lf 1777815) (lf 107762877595716) (lf 1777815) (lf 1777815)) (lf 16980549861)) (node (node (lf 10671497359) (lf 16107044931) (lf 10671497359) (lf 10671497359)) (node (lf 138001528610987) (lf 109964048269376) (lf 138001528610987) (lf 138001528610987)) (node (lf 1013431976714764448) (lf 12617973816) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 140204310388927)) (node (node (lf 3959660571) (lf 900814493138354192) (lf 3959660571) (lf 3959660571)) (node (lf 112713432342661) (lf 9298167932724164952142) (lf 112713432342661) (lf 112713432342661)) (lf 136905372803303) (lf 3309867)) (node (node (lf 15503515783) (lf 1080966172666970140) (lf 15503515783) (lf 15503515783)) (node (lf 130306960629901) (lf 9127460872) (lf 130306960629901) (lf 130306960629901)) (lf 69826438324303) (lf 3342697))))) (node (node (node (node (node (lf 90119) (lf 3342701) (lf 90119) (lf 90119)) (node (lf 22542605918217) (lf 1008911876090232860) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854107422429315212) (lf 639588118269378572) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140203907735783)) (node (node (lf 110512261111943) (lf 107213927727134) (lf 110512261111943) (lf 110512261111943)) (node (lf 130854635782286) (lf 9372080983420424912926) (lf 130854635782286) (lf 130854635782286)) (node (lf 2023575) (lf 15839002732) (lf 2023575) (lf 2023575)) (lf 8523817079)) (node (node (lf 10671480967) (lf 16644595832) (lf 10671480967) (lf 10671480967)) (node (lf 9224218816401005428890) (lf 136352327729216) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 942181) (lf 8707746009480191049784) (lf 942181) (lf 942181)) (lf 9408965512754617893054)) (node (node (lf 12550627475) (lf 1116987275252531216) (lf 12550627475) (lf 12550627475)) (node (lf 15369543813) (lf 9372063014101892137072) (lf 15369543813) (lf 15369543813)) (lf 128108608430249) (lf 3309873))) (node (node (node (lf 7158066364012550996100) (lf 3506553) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716168335525) (lf 1135030259721961500) (lf 101716168335525) (lf 101716168335525)) (node (lf 62127843434573) (lf 12617613324) (lf 62127843434573) (lf 62127843434573)) (lf 62129856913489)) (node (node (lf 5033517067) (lf 11275624488) (lf 5033517067) (lf 5033517067)) (node (lf 12550824083) (lf 8855364989270316662824) (lf 12550824083) (lf 12550824083)) (node (lf 761883) (lf 1044938478649671716) (lf 761883) (lf 761883)) (lf 13872496542763149099064)) (node (node (lf 10035389090457605750796) (lf 1080971125838446656) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 69823350956063) (lf 136353267253326) (lf 69823350956063) (lf 69823350956063)) (node (lf 1597603) (lf 16376103028) (lf 1597603) (lf 1597603)) (lf 3195149)) (node (node (lf 105014166282395) (lf 8855337954478412857360) (lf 105014166282395) (lf 105014166282395)) (node (lf 57729259970569) (lf 129749620514896) (lf 57729259970569) (lf 57729259970569)) (lf 7449976939) (lf 3473729))) (node (node (node (lf 10000375941) (lf 3539327) (lf 10000375941) (lf 10000375941)) (node (lf 1342130965958639626) (lf 1080958479173025822) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 62128917192721) (lf 7010591488410552565774) (lf 62128917192721) (lf 62128917192721)) (lf 16175186152)) (node (node (lf 9887797105876965343236) (lf 112163273670732) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16443187365) (lf 1080966176693944378) (lf 16443187365) (lf 16443187365)) (node (lf 8389402717) (lf 11140726822) (lf 8389402717) (lf 8389402717)) (lf 16980599019)) (node (node (lf 12013707411) (lf 1008919579315667022) (lf 12013707411) (lf 12013707411)) (node (lf 1581121) (lf 8855446063959214129210) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 130857453863016) (lf 16443613413) (lf 16443613413)) (lf 3490073)) (node (node (lf 303139) (lf 1080950779503951900) (lf 303139) (lf 303139)) (node (lf 8560262138234951729288) (lf 87970057682952) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 68726792478797) (lf 3457357))) (node (node (node (lf 11208351879) (lf 1335324) (lf 11208351879) (lf 11208351879)) (node (lf 1062944631225090188) (lf 9371783745845017919518) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 729111) (lf 127554087092272) (lf 729111) (lf 729111)) (lf 16712114419)) (node (node (lf 43432789794827) (lf 12885450816) (lf 43432789794827) (lf 43432789794827)) (node (lf 12953526441) (lf 1135039059036438640) (lf 12953526441) (lf 12953526441)) (node (lf 1827023) (lf 655408) (lf 1827023) (lf 1827023)) (lf 1139548161054703804)) (node (node (lf 3825393673) (lf 918813493921284112) (lf 3825393673) (lf 3825393673)) (node (lf 565315) (lf 7600977402648716738632) (lf 565315) (lf 565315)) (lf 1908841) (lf 3227941)) (node (node (lf 15369314469) (lf 12885426204) (lf 15369314469) (lf 15369314469)) (node (lf 44535388872717) (lf 846777894142672904) (lf 44535388872717) (lf 44535388872717)) (lf 130307497500845) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (node (lf 57727649128487) (lf 927851479636181020) (lf 57727649128487) (lf 57727649128487)) (node (lf 61028197556295) (lf 738667310071709708) (lf 61028197556295) (lf 61028197556295)) (lf 17114734831)) (node (node (lf 110512261177481) (lf 13087522846) (lf 110512261177481) (lf 110512261177481)) (node (lf 62125695639569) (lf 109962437656616) (lf 62125695639569) (lf 62125695639569)) (node (lf 794713) (lf 846768000416923684) (lf 794713) (lf 794713)) (lf 16712130803)) (node (node (lf 1187857) (lf 17046986878) (lf 1187857) (lf 1187857)) (node (lf 139101174472891) (lf 131954818023496) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925349) (lf 127555697705016) (lf 1925349) (lf 1925349)) (lf 3285391)) (node (node (lf 10478164980977407000588) (lf 109960827043856) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4899528711) (lf 1826976) (lf 4899528711) (lf 4899528711)) (lf 136904835899561) (lf 3277107))) (node (node (node (lf 2483101701) (lf 3375485) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160359) (lf 1144052852273938460) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535523123217) (lf 1098955282677628940) (lf 44535523123217) (lf 44535523123217)) (lf 62129722695729)) (node (node (lf 13624254603) (lf 900827139132686376) (lf 13624254603) (lf 13624254603)) (node (lf 1089973376418857106) (lf 12483657786) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1007691) (lf 11006509092) (lf 1007691) (lf 1007691)) (lf 1121531563521933496)) (node (node (lf 88520417992845) (lf 1008916280780783688) (lf 88520417992845) (lf 88520417992845)) (node (lf 1432213955031851038) (lf 136354475212896) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 7047258181) (lf 1044939574134571070) (lf 7047258181) (lf 7047258181)) (lf 3162383)) (node (node (lf 8191210140627843104910) (lf 8855355968876922372112) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135754527523827993837576) (lf 15973736558) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 7449960491) (lf 3178821))) (node (node (node (lf 13221666949) (lf 94568939913232) (lf 13221666949) (lf 13221666949)) (node (lf 102815948431499) (lf 105563719991326) (lf 102815948431499) (lf 102815948431499)) (node (lf 16443449541) (lf 12617629710) (lf 16443449541) (lf 16443449541)) (lf 16846332147)) (node (node (lf 112709673787531) (lf 136350985551907) (lf 112709673787531) (lf 112709673787531)) (node (lf 16443220117) (lf 1117002670294368328) (lf 16443220117) (lf 16443220117)) (node (lf 8389369885) (lf 12617859114) (lf 8389369885) (lf 8389369885)) (lf 17114816699)) (node (node (lf 1946329107) (lf 1117015865977405536) (lf 1946329107) (lf 1946329107)) (node (lf 1441187619047669808) (lf 9150666026733141884986) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16443547813) (lf 3440925)) (node (node (lf 1351843) (lf 11274616860) (lf 1351843) (lf 1351843)) (node (lf 5302231115) (lf 6789140484234552836104) (lf 5302231115) (lf 5302231115)) (lf 132507057873069) (lf 3539279))) (node (node (node (lf 7305658333200028598407) (lf 107215269134364) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11476983951) (lf 8855301933377975222302) (lf 11476983951) (lf 11476983951)) (node (lf 974919) (lf 12349341752) (lf 974919) (lf 974919)) (lf 139104933028069)) (node (node (lf 9961593097067841052682) (lf 13826023502) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 136352328261800) (lf 112162668904506) (lf 136352328261800) (lf 136352328261800)) (node (lf 12986944728738600517712) (lf 1071986461069115440) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1139544861982818492)) (node (node (lf 1261056277933637652) (lf 86871082516496) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1663171) (lf 9150512912042392404040) (lf 1663171) (lf 1663171)) (lf 66528037642313) (lf 3211559)) (node (node (lf 1368103) (lf 15033171996) (lf 1368103) (lf 1368103)) (node (lf 100344237589254090412032012) (lf 1098981672299167752) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 8855504637150434525356) (lf 3260771)))) (node (node (node (node (lf 1204359) (lf 3178869) (lf 1204359) (lf 1204359)) (node (lf 26940786647049) (lf 1080976068271767580) (lf 26940786647049) (lf 26940786647049)) (node (lf 100949364644900102929432590) (lf 76971183046668) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140203773452495)) (node (node (lf 900812293645844612) (lf 1008913529518686238) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1369155862660448272) (lf 131952670539816) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1843417) (lf 828752495148138532) (lf 1843417) (lf 1843417)) (lf 17114783975)) (node (node (lf 26939175854089) (lf 918841538850160698) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953559213) (lf 113263388508236) (lf 12953559213) (lf 12953559213)) (node (lf 1990887) (lf 1071961177536184382) (lf 1990887) (lf 1990887)) (lf 3350935)) (node (node (lf 1302559) (lf 136349106503696) (lf 1302559) (lf 1302559)) (node (lf 13490512007) (lf 1826864) (lf 13490512007) (lf 13490512007)) (lf 132506789159081) (lf 3506491))) (node (node (node (lf 4630618117) (lf 3506557) (lf 4630618117) (lf 4630618117)) (node (lf 128104447385737) (lf 8855193846986918133790) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750395977) (lf 87970460336142) (lf 53331750395977) (lf 53331750395977)) (lf 13577312605488510795824)) (node (node (lf 1155085) (lf 1409059) (lf 1155085) (lf 1155085)) (node (lf 16443187379) (lf 13825835086) (lf 16443187379) (lf 16443187379)) (node (lf 1810635) (lf 1044926379994775590) (lf 1810635) (lf 1810635)) (lf 1121530463204868280)) (node (node (lf 79724123619464) (lf 1117002671837872200) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953575583) (lf 138554572243056) (lf 12953575583) (lf 12953575583)) (node (lf 7315693605) (lf 1062977062656868432) (lf 7315693605) (lf 7315693605)) (lf 3522833)) (node (node (lf 123705863954577) (lf 9371954874934276915216) (lf 123705863954577) (lf 123705863954577)) (node (lf 110514274869385) (lf 846753704886501384) (lf 110514274869385) (lf 110514274869385)) (lf 15906726059) (lf 3293509))) (node (node (node (lf 2617319431) (lf 9664225296) (lf 2617319431) (lf 2617319431)) (node (lf 8633913990596238000266) (lf 123155906297886) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16443285653) (lf 12617678868) (lf 16443285653) (lf 16443285653)) (lf 1126035163149394098)) (node (node (lf 112711552835717) (lf 139649520484419) (lf 112711552835717) (lf 112711552835717)) (node (lf 1098981675520901268) (lf 1117004869317623884) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1810637) (lf 12348489776) (lf 1810637) (lf 1810637)) (lf 2072701)) (node (node (lf 1220741) (lf 1135039060579942512) (lf 1220741) (lf 1220741)) (node (lf 106115557171361) (lf 8265060184905422045248) (lf 106115557171361) (lf 106115557171361)) (lf 7047274535) (lf 3359007)) (node (node (lf 1315073083908046852) (lf 1409052) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 15772262603) (lf 6789149491433807593480) (lf 15772262603) (lf 15772262603)) (lf 139104396091621) (lf 3391835))) (node (node (node (lf 1140924421) (lf 123156241842204) (lf 1140924421) (lf 1140924421)) (node (lf 16040419471) (lf 9150485867354883948574) (lf 16040419471) (lf 16040419471)) (node (lf 1827033) (lf 1540256) (lf 1827033) (lf 1827033)) (lf 16712114405)) (node (node (lf 87420906365063) (lf 15033983072) (lf 87420906365063) (lf 87420906365063)) (node (lf 11585104751532957843482) (lf 136351925076026) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1585320401457315920) (lf 103366441697336) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 14093884496544365527102)) (node (node (lf 2080612379) (lf 9371702673355143708688) (lf 2080612379) (lf 2080612379)) (node (lf 11953940559313576148996) (lf 8855446073854818779212) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 108807751488355205487820840) (lf 3162411)) (node (node (lf 10847144904496058220550) (lf 17046683676) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130305886871693) (lf 8560145008904202862600) (lf 130305886871693) (lf 130305886871693)) (lf 1957999) (lf 3211625)))) (node (node (node (node (lf 1335435) (lf 3408249) (lf 1335435) (lf 1335435)) (node (lf 57727112224777) (lf 1008919572671741980) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071978770998018190) (lf 828739302619283468) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 1974385)) (node (node (lf 1006739467) (lf 1116979577060089886) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 9150422822457658785832) (lf 1466419) (lf 1466419)) (node (lf 16711950553) (lf 11006246948) (lf 16711950553) (lf 16711950553)) (lf 13872496543863466164312)) (node (node (lf 44531361882121) (lf 918841539252813888) (lf 44531361882121) (lf 44531361882121)) (node (lf 1135012671898730668) (lf 138552156323916) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1925315) (lf 1540176) (lf 1925315) (lf 1925315)) (lf 3227913)) (node (node (lf 10551960982613777399822) (lf 8265006115321614434320) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1646665) (lf 1540179) (lf 1646665) (lf 1646665)) (lf 8855486620552901755048) (lf 3350935))) (node (node (node (lf 9463472261) (lf 3408255) (lf 9463472261) (lf 9463472261)) (node (lf 1044928033423917192) (lf 837764099294576670) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62127843418129) (lf 855761998687109134) (lf 62127843418129) (lf 62127843418129)) (lf 132507124990184)) (node (node (lf 42333143965709) (lf 102266125443130) (lf 42333143965709) (lf 42333143965709)) (node (lf 12685090981) (lf 16912842876) (lf 12685090981) (lf 12685090981)) (node (lf 1663131) (lf 101166210285606) (lf 1663131) (lf 1663131)) (lf 8389615675)) (node (node (lf 3422724115) (lf 1080976073842098252) (lf 3422724115) (lf 3422724115)) (node (lf 17114325179) (lf 139654889193596) (lf 17114325179) (lf 17114325179)) (node (lf 15906709733) (lf 15838576720) (lf 15906709733) (lf 15906709733)) (lf 3326229)) (node (node (lf 123156108132496) (lf 837756396002066460) (lf 123156108132496) (lf 123156108132496)) (node (lf 128107668906121) (lf 639585917098639368) (lf 128107668906121) (lf 128107668906121)) (lf 15772246187) (lf 3457353))) (node (node (node (lf 10134560903) (lf 900827137522073616) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125901) (lf 139648580960286) (lf 130303739125901) (lf 130303739125901)) (node (lf 134154915709076) (lf 11409817642) (lf 134154915709076) (lf 134154915709076)) (lf 1675405039932162148)) (node (node (lf 918828891447050372) (lf 12482797626) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1515577) (lf 1144027566593523790) (lf 1515577) (lf 1515577)) (node (lf 778319) (lf 1540144) (lf 778319) (lf 778319)) (lf 1711436586065690716)) (node (node (lf 188423) (lf 756683904920027152) (lf 188423) (lf 188423)) (node (lf 106115624304800) (lf 8855365002464456196160) (lf 106115624304800) (lf 106115624304800)) (lf 15638257863) (lf 3490079)) (node (node (lf 11611218085) (lf 131952938975260) (lf 11611218085) (lf 11611218085)) (node (lf 8634004080183119200394) (lf 103363220209672) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 139104396091565) (lf 3408225))) (node (node (node (lf 4899282953) (lf 138551552344092) (lf 4899282953) (lf 4899282953)) (node (lf 16040583311) (lf 9371954882630858309662) (lf 16040583311) (lf 16040583311)) (node (lf 2023647) (lf 13154648132) (lf 2023647) (lf 2023647)) (lf 2072821)) (node (node (lf 113810124972175) (lf 16107724912) (lf 113810124972175) (lf 113810124972175)) (node (lf 7010609527555859234970) (lf 112163071557696) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709958095008) (lf 7231979461982978293816) (lf 123709958095008) (lf 123709958095008)) (lf 1148555360443678942)) (node (node (lf 3959676955) (lf 918828891647868944) (lf 3959676955) (lf 3959676955)) (node (lf 15369576645) (lf 9298240000213807661152) (lf 15369576645) (lf 15369576645)) (lf 132506789404873) (lf 3326251)) (node (node (lf 1035920284480454790) (lf 1135009369000722460) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1062970472097464516) (lf 127552476479496) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 69826438291535) (lf 3178861))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 1135012667535654940) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062970472097415308) (lf 87970325856268) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 132507192058063)) (node (node (lf 92918464454789) (lf 10603487262) (lf 92918464454789) (lf 92918464454789)) (node (lf 130854635749518) (lf 11544100904) (lf 130854635749518) (lf 130854635749518)) (node (lf 1108007568620961942) (lf 16375873652) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 8121147495)) (node (node (lf 13892706439) (lf 16912769148) (lf 13892706439) (lf 13892706439)) (node (lf 9224227823600260169882) (lf 138551351017536) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 107764488110136) (lf 876647) (lf 876647)) (lf 3162371)) (node (node (lf 12550627467) (lf 1144008873016803344) (lf 12550627467) (lf 12550627467)) (node (lf 8412634141899923931268) (lf 74772361379848) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 136905372803301) (lf 3326257))) (node (node (node (lf 1089541) (lf 3539321) (lf 1089541) (lf 1089541)) (node (lf 92919941079177) (lf 1144037459110920220) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523155985) (lf 855760900383555596) (lf 44535523155985) (lf 44535523155985)) (lf 62129856913457)) (node (node (lf 9597722763) (lf 13087604776) (lf 9597722763) (lf 9597722763)) (node (lf 16308986035) (lf 8855446054063609479208) (lf 16308986035) (lf 16308986035)) (node (lf 680011) (lf 12617809956) (lf 680011) (lf 680011)) (lf 136905775456441)) (node (node (lf 10035389090457605750792) (lf 1135014321366990912) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 69823216705567) (lf 138552290541646) (lf 69823216705567) (lf 69823216705567)) (node (lf 8929278100447367282850) (lf 882809985938522174) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244301)) (node (node (lf 105014166282391) (lf 9371846788543219826704) (lf 105014166282391) (lf 105014166282391)) (node (lf 57729796874249) (lf 680016) (lf 57729796874249) (lf 57729796874249)) (lf 7315742795) (lf 3506497))) (node (node (node (lf 11074117765) (lf 1597475) (lf 11074117765) (lf 11074117765)) (node (lf 12550774955) (lf 1116987276192055326) (lf 12550774955) (lf 12550774955)) (node (lf 680003) (lf 828740402130911246) (lf 680003) (lf 680003)) (lf 16175169768)) (node (node (lf 9887797112474236461066) (lf 123156846370912) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 16443187349) (lf 1116994973712973882) (lf 16443187349) (lf 16443187349)) (node (lf 6510321693) (lf 127554489745446) (lf 6510321693) (lf 6510321693)) (lf 16980598971)) (node (node (lf 12013723795) (lf 1080987068958376032) (lf 12013723795) (lf 12013723795)) (node (lf 35738356228145) (lf 9150593969139103825978) (lf 35738356228145) (lf 35738356228145)) (node (lf 15906676933) (lf 130857722298476) (lf 15906676933) (lf 15906676933)) (lf 3522841)) (node (node (lf 319523) (lf 1116979577059786780) (lf 319523) (lf 319523)) (node (lf 1044953874296258696) (lf 10738532360) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 68727060930637) (lf 3490125))) (node (node (node (lf 13355835527) (lf 548892) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877763674252) (lf 7527136360068471586846) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 680007) (lf 1310768) (lf 680007) (lf 680007)) (lf 16980549875)) (node (node (lf 43432789794823) (lf 13087801408) (lf 43432789794823) (lf 43432789794823)) (node (lf 16711688377) (lf 1144050656337707128) (lf 16711688377) (lf 16711688377)) (node (lf 2089183) (lf 1062977062656868400) (lf 2089183) (lf 2089183)) (lf 1139548161054572732)) (node (node (lf 3825377289) (lf 927820693310242832) (lf 3825377289) (lf 3825377289)) (node (lf 614467) (lf 8265060189303468556360) (lf 614467) (lf 614467)) (lf 66528037642343) (lf 3309861)) (node (node (lf 11611185285) (lf 13422362652) (lf 11611185285) (lf 11611185285)) (node (lf 59928820162573) (lf 101164197019656) (lf 59928820162573) (lf 59928820162573)) (lf 139104127393965) (lf 3539297)))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (node (lf 57728185999399) (lf 1080973869248479260) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929465414) (lf 828739301008605196) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16175194319)) (node (node (lf 756683911430455428) (lf 878304192522305566) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62126769446929) (lf 112161460944936) (lf 62126769446929) (lf 62126769446929)) (node (lf 8120901705) (lf 747687703466000420) (lf 8120901705) (lf 8120901705)) (lf 17114800375)) (node (node (lf 9346855575561) (lf 17046683715) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107373) (lf 136352864600136) (lf 12685107373) (lf 12685107373)) (node (lf 1990885) (lf 129754720993336) (lf 1990885) (lf 1990885)) (lf 3293443)) (node (node (lf 1279072873654468628) (lf 112159850332176) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 6912860231) (lf 12617146416) (lf 6912860231) (lf 6912860231)) (lf 128108474212521) (lf 3309875))) (node (node (node (lf 4630585349) (lf 3391869) (lf 4630585349) (lf 4630585349)) (node (lf 128104447402121) (lf 92369580261406) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192783) (lf 9395896332) (lf 62128917192783) (lf 62128917192783)) (lf 62129722499121)) (node (node (lf 11476787339) (lf 918841537642201128) (lf 11476787339) (lf 11476787339)) (node (lf 12685090995) (lf 12886310976) (lf 12685090995) (lf 12685090995)) (node (lf 614427) (lf 828753594659766310) (lf 614427) (lf 614427)) (lf 1121531563521802424)) (node (node (lf 88520417992841) (lf 1080973874818842696) (lf 88520417992841) (lf 88520417992841)) (node (lf 12953575611) (lf 138553498501216) (lf 12953575611) (lf 12953575611)) (node (lf 7047258149) (lf 12751339582) (lf 7047258149) (lf 7047258149)) (lf 3244303)) (node (node (lf 8191210140627843072142) (lf 8265069165716397735952) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135754527527676485877768) (lf 5239505895649074839560) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16040960235) (lf 3195205))) (node (node (node (lf 13221798021) (lf 107213927612432) (lf 13221798021) (lf 13221798021)) (node (lf 129205167038635) (lf 109961766567966) (lf 129205167038635) (lf 129205167038635)) (node (lf 14564237461) (lf 104463134605326) (lf 14564237461) (lf 14564237461)) (lf 16443662515)) (node (node (lf 95117487743109) (lf 136350985551939) (lf 95117487743109) (lf 95117487743109)) (node (lf 16443023509) (lf 1144024268058640456) (lf 16443023509) (lf 16443023509)) (node (lf 1843421) (lf 855785088431358000) (lf 1843421) (lf 1843421)) (lf 16846315707)) (node (node (lf 1946329093) (lf 1135030264486920288) (lf 1946329093) (lf 1946329093)) (node (lf 175926222979120) (lf 9372080998813587701818) (lf 175926222979120) (lf 175926222979120)) (lf 15369543845) (lf 3473693)) (node (node (lf 1368227) (lf 918826688060915740) (lf 1368227) (lf 1368227)) (node (lf 5302214667) (lf 8560027915313891016712) (lf 5302214667) (lf 5302214667)) (lf 139104127639757) (lf 3359063))) (node (node (node (lf 1122313) (lf 109964249595932) (lf 1122313) (lf 1122313)) (node (lf 16040419495) (lf 9298023791147809767454) (lf 16040419495) (lf 16040419495)) (node (lf 581655) (lf 104466222415934) (lf 581655) (lf 581655)) (lf 16980582645)) (node (node (lf 87420906365067) (lf 15033172003) (lf 87420906365067) (lf 87420906365067)) (node (lf 1531963) (lf 113262180548666) (lf 1531963) (lf 1531963)) (node (lf 12986944728738600517712) (lf 15838576688) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2089087)) (node (node (lf 1261056277933637640) (lf 92368640737296) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1613893) (lf 8855446071655795523656) (lf 1613893) (lf 1613893)) (lf 66528037642281) (lf 3227943)) (node (node (lf 1324080283297005574) (lf 16107044892) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 100344827939109294114947084) (lf 12617580552) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9298240007368015970476) (lf 3309923)))) (node (node (node (node (lf 1335431) (lf 3277173) (lf 1335431) (lf 1335431)) (node (lf 57727649128485) (lf 1117004865827602460) (lf 57727649128485) (lf 57727649128485)) (node (lf 1071978770998051014) (lf 9395634188) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 17114718439)) (node (node (lf 900812294115631238) (lf 1080971123556745246) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1369155863667154960) (lf 136350717116456) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 1777865) (lf 103365099257892) (lf 1777865) (lf 1777865)) (lf 1144050661371822310)) (node (node (lf 44531361898505) (lf 1135014320964337722) (lf 44531361898505) (lf 44531361898505)) (node (lf 16980123837) (lf 123158993305676) (lf 16980123837) (lf 16980123837)) (node (lf 1892547) (lf 12752224318) (lf 1892547) (lf 1892547)) (lf 3547567)) (node (node (lf 34636696870927) (lf 138548129792016) (lf 34636696870927) (lf 34636696870927)) (node (lf 15503843527) (lf 101160640446520) (lf 15503843527) (lf 15503843527)) (lf 136904835670185) (lf 3162431))) (node (node (node (lf 2483200005) (lf 3539325) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160329) (lf 9150341752166807830558) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535388905489) (lf 10738581518) (lf 44535388905489) (lf 44535388905489)) (lf 13577312605488242360368)) (node (node (lf 15944059559947) (lf 1409187) (lf 15944059559947) (lf 15944059559947)) (node (lf 12685041829) (lf 15033794656) (lf 12685041829) (lf 12685041829)) (node (lf 2056413) (lf 11140464678) (lf 2056413) (lf 2056413)) (lf 2056315)) (node (node (lf 87970662170764) (lf 1135017070347386952) (lf 87970662170764) (lf 87970662170764)) (node (lf 17114341567) (lf 139654083887216) (lf 17114341567) (lf 17114341567)) (node (lf 7852564549) (lf 1071984262045827152) (lf 7852564549) (lf 7852564549)) (lf 3424531)) (node (node (lf 123708011454623) (lf 9372026932528314974224) (lf 123708011454623) (lf 123708011454623)) (node (lf 128106595147913) (lf 7010393326728413020168) (lf 128106595147913) (lf 128106595147913)) (lf 16846282987) (lf 3342661))) (node (node (node (lf 1543626759) (lf 13087408144) (lf 1543626759) (lf 1543626759)) (node (lf 103915460059301) (lf 131951999451166) (lf 103915460059301) (lf 103915460059301)) (node (lf 134155184308420) (lf 11007164452) (lf 134155184308420) (lf 134155184308420)) (lf 2007157)) (node (node (lf 774698310208405636) (lf 139651064365182) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1098979476094877844) (lf 1144026467081896012) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 2072797) (lf 104466221613104) (lf 2072797) (lf 2072797)) (lf 68727732084845)) (node (node (lf 1237015) (lf 1144046259834699888) (lf 1237015) (lf 1237015)) (node (lf 869299194305118368) (lf 8855355995265201438784) (lf 869299194305118368) (lf 869299194305118368)) (lf 7449927719) (lf 3408159)) (node (node (lf 1315106069458231330) (lf 102266124582940) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 13758980235) (lf 8560036922513145774088) (lf 13758980235) (lf 13758980235)) (lf 132507057823949) (lf 3490139))) (node (node (node (lf 2751602697) (lf 123158389325852) (lf 2751602697) (lf 2751602697)) (node (lf 12819161231) (lf 9150503881753393463326) (lf 12819161231) (lf 12819161231)) (node (lf 1777863) (lf 1071961175657136190) (lf 1777863) (lf 1777863)) (lf 2040053)) (node (node (lf 9731956871) (lf 16107044899) (lf 9731956871) (lf 9731956871)) (node (lf 11585104749883086422042) (lf 138550948364346) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709958095064) (lf 1044938479991849016) (lf 123709958095064) (lf 123709958095064)) (lf 14093884494345342271550)) (node (node (lf 1946378259) (lf 11543904272) (lf 1946378259) (lf 1946378259)) (node (lf 11953940561512599404548) (lf 9298167931624653324364) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 108807456308923179341512744) (lf 3195179)) (node (node (lf 11342766215) (lf 918836583665713180) (lf 11342766215) (lf 11342766215)) (node (lf 130306960629957) (lf 104462731952136) (lf 130306960629957) (lf 130306960629957)) (lf 62129856897103) (lf 3228009)))) (node (node (node (node (lf 1597579) (lf 3424633) (lf 1597579) (lf 1597579)) (node (lf 31339370061833) (lf 1080977167783411740) (lf 31339370061833) (lf 31339370061833)) (node (lf 8781650092016033906830) (lf 8707691942095406694412) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129856946281)) (node (node (lf 2885787659) (lf 1116999920575774750) (lf 2885787659) (lf 2885787659)) (node (lf 1378133375235407890) (lf 7600923341861002149928) (lf 1378133375235407890) (lf 1378133375235407890)) (node (lf 16711885001) (lf 8560118002699601379364) (lf 16711885001) (lf 16711885001)) (lf 13872496543863466164280)) (node (node (lf 44533509398541) (lf 1008911880586788928) (lf 44533509398541) (lf 44533509398541)) (node (lf 1564735) (lf 139651667968076) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 15570796648) (lf 1925283) (lf 1925283)) (lf 3293449)) (node (node (lf 10551960982613777367054) (lf 8855301925681393827856) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 57729259986953) (lf 1827004) (lf 57729259986953) (lf 57729259986953)) (lf 9150634525732254580904) (lf 3375425))) (node (node (node (lf 10000343173) (lf 3441023) (lf 10000343173) (lf 10000343173)) (node (lf 1044936279962468488) (lf 900814494077878302) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 62128917192777) (lf 78070694674446) (lf 62128917192777) (lf 62128917192777)) (lf 132507124990184)) (node (node (lf 42333143932933) (lf 107214867365946) (lf 42333143932933) (lf 42333143932933)) (node (lf 12685090965) (lf 17047060606) (lf 12685090965) (lf 12685090965)) (node (lf 2056347) (lf 1044938478783889446) (lf 2056347) (lf 2056347)) (lf 8523833403)) (node (node (lf 82814444134824463330082835) (lf 1117004870861127756) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 140200551866527) (lf 8265006138411358617658) (lf 140200551866527) (lf 140200551866527)) (node (lf 16443580645) (lf 15972810832) (lf 16443580645) (lf 16443580645)) (lf 3375385)) (node (node (lf 123158188531870) (lf 918821190502694940) (lf 123158188531870) (lf 123158188531870)) (node (lf 1044953874296258756) (lf 846754804398145544) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 9224444023324234301610) (lf 3293515))) (node (node (node (lf 11208302727) (lf 107212987154460) (lf 11208302727) (lf 11208302727)) (node (lf 130303739076749) (lf 8855274911780210950174) (lf 130303739076749) (lf 130303739076749)) (node (lf 134155184144532) (lf 101165807632432) (lf 134155184144532) (lf 134155184144532)) (lf 1675407238955417700)) (node (node (lf 918828891648401540) (lf 13087752250) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4362543145) (lf 1080987067414872160) (lf 4362543145) (lf 4362543145)) (node (lf 1040479) (lf 127550328799280) (lf 1040479) (lf 1040479)) (lf 1711436585663037532)) (node (node (lf 10671546515) (lf 9663905808) (lf 10671546515) (lf 10671546515)) (node (lf 106115624272032) (lf 8855446067257749012544) (lf 106115624272032) (lf 106115624272032)) (lf 15638257831) (lf 3522847)) (node (node (lf 95119098552453) (lf 136350985551900) (lf 95119098552453) (lf 95119098552453)) (node (lf 1679437) (lf 855758700152225800) (lf 1679437) (lf 1679437)) (lf 132507057627309) (lf 3440993))) (node (node (node (lf 79791760605864921497911300) (lf 139651063988252) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 104465014505614) (lf 9150666011339979096094) (lf 104465014505614) (lf 104465014505614)) (node (lf 1826967) (lf 127554087092304) (lf 1826967) (lf 1826967)) (lf 2007269)) (node (node (lf 13892722831) (lf 16643981347) (lf 13892722831) (lf 13892722831)) (node (lf 9224227824150620029098) (lf 113262583201856) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709958062240) (lf 8560145035292481929272) (lf 123709958062240) (lf 123709958062240)) (lf 1148555360443547838)) (node (node (lf 10671579283) (lf 927836090902626320) (lf 10671579283) (lf 10671579283)) (node (lf 13490495621) (lf 9298276029010826690656) (lf 13490495621) (lf 13490495621)) (lf 132506789404841) (lf 3178801)) (node (node (lf 1384489) (lf 1144016568389681180) (lf 1384489) (lf 1384489)) (node (lf 990904631520952460) (lf 639588116121894924) (lf 990904631520952460) (lf 990904631520952460)) (lf 13503521126143666995278) (lf 3195245))))))
set_option maxRecDepth 524288 in
private def p28082 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd3a746c06f078d3a2e1a68e5a9bc313846f04e89821e06426fec6a1103b20744174ddf8642056c1a48ddf1bf93a1e35f8e85864e358626f8d609b9b124c6e64e0789be381a741ce7f05aa3a06335867f0a4d39fe0aa8153004939f62b683ae9cf7135c3754e79817a063272cc4db098a1ae472c4dcd82da3734350481d9062207273bc7510fca20d273ace510d3935866b0819a9cc7139c7314e73896e12e41804e718d0a0c8c7034e6f8296063a27ec4e309f939b626d848b098a37aa3c9c8310f2539ae3098e108f9f20ec3e784729c231a4c34a8526869b38441a64e6989c6126c27b47a98f561ea23e5c8110f95399e6a98e65895e0642731c6c10dfd398603c816e9cbf19f426b86e69cbb0a3c1a74e5b8916131c2784e598de6383c2784e57891e39562b686a289db122421f84ec9ca71b0c3734e5188da0eba727c5870a4e172c36286e29aab13a46aa4e4d891211042774d5586623552725c4d708b539262638e089c3f03ec0e147558f3e1e9c41d87e50eaa1f8c70f819a9c8f38240ad87e703361d7e3d5875e9c8b12fc3734e43898e1234704816d1c831f7c71fc8210e8538f6348868d0a4d37866f0819a9c57137c2638e2a9c77139c19c81ab097e1bfa70ace150ea938e636586c90a4d38de36486549c6b139c366833f0e0938ce26a845a9c630de422b44f3898a136c3cf87db105a0d2c279862f0db938be05a81909c5b1f943f148058b5e18ec4024e2b891a384c2784e2982f6063a713c18f0e83379c3a04ddb82ea056c6ed819a9ac7358c0b64e2582b637f2711c4e706821834381409982c20e542434097812e002404c4de98b0e37a2710c75510761e7c1a54db78ab214f46db4e1f88ca13c270ec6630ce6386e30986170a4d386603c83aa8ccb199433a85269c2f183437e46058d7a1b6a300c6010c0a149a6fbc4df1bed385641d87da9bef13c43ed883b0eaa20e46fb4e0389be380a6fcc4cd1bf113ee27184fa9c270d24708c7e30fca1e9a707c7db1c1b20ec41c4e0b89b2176c3744df9864a37e2704c48d09e113ee24c84cf09f5381e3798839107638163cf83489c0713146ee8dfb105e118c41887dd09e137be2718dee9c030e441e34dff906220ba6fec4e1064205f40cd4dfb89be1ae46ee86f3105e20c441e4df989be1ae46ee882f10621d5c41e8df7833611c43794df5867a1bfa6f9c6cd0d1e37c627383330dfd37be24e8de49bdb156437e4deb8db613c46bccd79105d37a634784e70af6149c36586010df919b6330866d0a4d1d763f2875c9bcf20c43a54de589a613ea6f1c7e30fca20926f0c3491bbf1d5441d879e9bbb1ae436d4ddb831e1d5441d87488be7138c2f94dd98d1e375e33b8dd589321aba6e9c38b0755076601d81d89ba313541bc84588d6b0b84249816e8ac7073c2b186b49b9f092c2934dcd904a1d163f287449b9714f42cd4dc98a820ecc2cf48058a7a17b23bbc6a9090d1db62da80ab04ba095206fc291100a1d8a06dc0db0016037a3b5c5ad1b8d07ce02c81c50ed607cc280850703ae37046e3476b838a1dac3b6882910561d843bb81d70a06371a031c063090d371e05182449b8b133c22d4dc3893e165c3584dc1880e1d823dac7d90f6936fe1ca802486eb0d941ba4dbd813a04440604dbb892e121a6dcc3b30b3936de31d859c8d6b01ac0fe46ad8d5a11e435a47f790321fda0c2c187030a00926dac32f05f91c9641587249b67136437347078e0e001a6d8c111052136be3b588291b5b1dfc1484dab8a9217aa40bcd9f05311e2639c88190e4d0fde24b845a87e30fdc1f884c08e8f20a43c4471782de1c5c3a348098976100a376c78b10321de2372c6e5096e1bb23d9c5590b35197e1b283770cbe1ecc40488169b5320143ff4da78e4a201641587808e2b1c544024da590521daa3b7c7fd0b911c2e385876e8fe3142438a87f09b4716c42d984c09b430a4c6cfc76b10521dfa3c6c82b0eed0a7e09e829e8e1b1c343c64d9d880e1c8a3bac369009e153c1c3473b893211720f8c1c703e11c46388873a880f20a43ba4401880e12d42004d9b90061ca63ec87289b331c9c3d8c8190f61365e0e6804f0a9e07aa6cac8010ecb20643b245bd8b7a02c412a47eb8e161fac2844d938b9236463ba88290ff917ce267849509f117be2f7850d0be5363e0e4805903e529d641d875494e7151c37143c980aa0f22518c23f0472150c2cc45a38b4628c453a856f14e51ef640887bc9b1b138c24d84f88b47168c51b856d1469168e2b8857314fd16862d1850b0b412f3e1068201179d362e271849d09f535ce2718d729b1313946b743b387720ecc2434d878b72186a6c2c3051b071b4436785269b0335740d88d7f830200921e4c55503e90f0e1e48477078516e62dc85b7098135f6263818d09de35ee3a58d7990621f726bbc3cd07d91be627384870df213026bac4e5072235ce1e984189ae31b1c1238313060535be1c8841c9adb0e446b5c4e3083135a636687009acf138c26884f69acb1b1c3754d638eaa20ec39f4d618de6357e3ae87e510850bfe0bd82f285fb0bfc25f82fc9abb057c0bf81b083c307842c7823a9ab714fc2cc4d598b9e17842934d578ba2178c2934d55830606aa6a9c4c308760fb26a8c4db088a123427a4d4f8986136c21d8d4d891a13b26a5c0a9015a13026a4c1c503b1) (q (ReplayFast.packedGroup 6 0x3d341d54f75816a10127b9c5970b1a0e1a7b8c05b01213dbe35c8f5f8d0a3d7a7b6c67705d21aba7b5c3411ed31b3437f4f678f961d6a7b2cedf09813d8e35c86f09ec311c43504f5f8bf21bc27aec4cb1bce1efc0c684af07d93d6e02280d69eb309441814819892a20627abc5a50a5215dc2e487d90fe93d5635c8f538d0a1bc27a8c18303613d3e01f80909e9b11bc34d816e9e97126475c866f0296115c0b5836f08de0eaa7a4c6850de53b8632b8ee09e8f0e4420c4f459d323b7c3734f438d0a39627a0c38b08213cfe2b68e749e7b0f542604f3b814e037227bc49d09ed3ce607f841a9e6f03fc09c4f3582b605d40cc4f338c1e106a798c4c709e205d43ed8a7503313cbe70784f09e5b1f742774e7d871639f2795c15f00493ca63428f278d721bca792c3411d213c8e2fa84149e431a042b286b09e3f19f422f4f1d8a960e1a78dc3d3082d3c6625784108293057c0a44f1788be1dd416d4f158e1e1f02789c4cd0c093c4609780870ffd3c3e2e386329cb71f0c72d8ef906de195c22f4f0d8f0a0a42785c5bb04a93b160b78e3f1d893bfe6f183729df315b43524ec58fbe0dca72dc7bb0f8615b41d4846d0d45393677c86fc9c870f342074ddb898e3c126e3c4571afa116a6c0c3eb095a1b726bec04d070d20ee41d80c4979f0f4c20c483b8e121c9a418c7670e520322415c03f00861162414c061090d20861c08456903f052c22e4819899e13da408c4dd1dfd202e26d8e42900f13846ed475589b61d5232fc5370cbd1ffe2748d808ff7136c6be47ef82fa3b123f6c4db1c99076629d81d88fd3136c72d409989d202623f2c1c71b8d13d61058bce853f072c14f43c984220f220cec4e1033907be0e381ee86e7136c27a42a383960a8a150c1cb054109160e4824486cb0d941b9437786ca0dda0ebc1c503ad076e0e281da8823137420846f389be1bca0ccc4e10331067e270819e8deb137c37a46f189be1bc220ac4dd0829103e26e840e8827137420941d5838a0752259c7e509651d463f287508e132064384473990321ce238ec8190e391ebe41587ae8ec720ac3b147d990561ffa3e2c8110f891cce408873288e72084239413f904204fa3e1c821103d1cde41887368f7f20c43e1479d90761efa3c8c83b0f211c4e3ce87128faf1e7440547d58f3a1fea3dbc79d0f6d0f463ec83d08e631f64398471f8fb21c7a3e8c8290fa11c1e41487068fa720a4403479790521e5a396c8290e5914263f685088fa31fa428447c18fde1422259c7d709651efe3e984b28e6f1f5425944738fa211ca1e8c7bf07a11c4e3e083d0827f1cdc09f40078e26001a384c709000d3c263428e858d7e05f47424f078aaa07d60e381f489db136c276419b89c2066a782c48d09df136c2774e31892e135471846f789be1bda6f6c4e71bd93c0e3608e9e9bcb139c6f2476b83921daa6b4c4e71ad107ae0e681ea83fb073c0fe44f989c613e21eec36d07b90e1e1b483868833139420c44ff89c613fa1cdc36b073509560e882548837139420d441789ca105a20ec4e50839107e272841e8e0b139c38246fd89ce1bf2380c4e70e010ab60e982ac835f13a40d741a989d206a20d5c4e9035506b627481ac8dff139c37f470389ce1c0a748c6c11d2138de3498e368edb07443b645bd83a216f2780c49b1acd35762748d5c9c9f1abc3568e990d1a393a0d8c4e903613bfe0cc84af0821353624684db02de39046a647178e2e1f9a77ec5910d553bee01e808e9bdb1a546f64ef98cf2199c3004ef78b96384277ac4e50722121a779c4cd1ddd3bc62668e288f8f20d43f287c69ddf05d40c74eed8a861672704c68f0fc537d635c84cd0db537ae26d8dea8fc7139c3668df48e87136c70487e30fbe1f9441088250e863b6a724c4db1c913bae07780f500493b6e24982e300fa15cc76d44f189b613c2774c6bd1cd920be418882f0db5392e347866f09ae392c35782bf0dcd3b9e270815b03353b962148eba9dc7052c0b44ee18296116a76fc6c50d86149a3ddc8210f753b7672081689db3175476c474b9062052c3a58e288f571f9c71487538f561d4a76dcebd02dd3b662e585269adf183c6b74ed789a639a276ac6c11c2d3b063608ec09ce3137c35f8e709da71a8c40d88399076137c41c86f29d83139c3068ec09c2f139c70b478b90321e2a768cde30d453b3e36084e70d1e385a766c5db0dc93b2e26386bf1d9305ec1938df79bee11942318d609d8f139c30586fd090203fc20e4ec589161afc1938df69d8702d41f74ec186821c026b7c4e91add034606880249adf04246b74ebf89d20c7c07d81ae89ef138c27b4ebd88e21a8a75dc38b075d39e62658e789d7312647254eb7864a3aca75ac68f0d5d1c3e00387d90e1d3abe3638eae9d67131c0ba8e4789c2391a758c15b02d93abe19e8e9e9d5b01dc0b74eab92ee02f45594ea98fba20c43a581909d4f052c05a818c9d3b0c4463a47c98d4617e474e88228e6b1eac39a417190761f220b4c17108ca05a2752c14b1d453a7e2738e9e9d4712c4251818e9d4305b471f87a29d3f18343804e9d8c6e203e408880e9d3711ec24286ae8dc713642ed86e29d331a442bd86aa9d2f121c355859107353a562b786a29d17136c7454e93840a2f6a748c4e70d1e1bfa1fbc4d70cfa0fda725c6711c953a3e3f187e50f4e) (ReplayFast.packedGroup 6 0x1e0a86ec0a32197432c14850db806607526e0cdc10489436624f8094818700d41b28d990185435e0168d48a1a7154c86950d5813e4332869c52f20ca43460198d48a19f1dd41c38043048143362d6829521971e3412250c780b2431a864c2951b4e0312863c555218b0a546cf81f48f6f140428385c88e4301fc3db8720a187027c1225043866a410a860c38b08521042821c1b32085422601e812b21112dae5b58b6908522dca5b2c439085e10fc5b24b6b884610d45b550bf8b5e17a201fc05d007d42f624c84d70cde115a85dc607072e105a85cc4d507a6175c1c083fc9ecb13647b250b7891210a427750818912420285ac48906e5210642088430f9638b4207846109dd42ce2638e1309e142c62c686b0a15f010c2a083bb070d42b62da854904b617b25e9c259008e03725e5c8790ada21ba5e4c39d0b31152e2a3854b0dc908461088217041a088c5e44211842208741038bd2842308445e5403f807e0252855c2db2153051415646798d821c043098e631c221b0473184790cf1428e34a81fd0c26428a64bc207041a325a853c63b1b95429600f801101b924b64a6856d1259428e00b80191c2142862a481eaa13f0c5c3608e5ea13b0b941ac493d928a24f44978439125124f621f8435127925164a3892d0856251284dc8a711fa064c4824eab9d562752178c2f11999426639a87e6a12f02f40944f5b898e064a539cd4b1eb519e626b867914e6115a796cde71e5931761788c5ca03340643514211842232220c9c48b0ade3b44278418b831612940c95095891613c2849c41321231284277508f82963742846c31f20ed422e26184eea113029c06c4e67817a39243ee87bf1bce131c733508781560362842c1cf039a08f2025c04b009e116277fc379205539363748e4d0dcd3956245843f1dfe3952810d0210fb900ae2b4802aa10715fc3048644a1031314277507f892605b283ec1af097a120c20f507b896e12e41815079848e098a83bc60d0e061c0423c8695096e116422d854b1c7141d605e8437024541ce6ae907103621ffc25e8399083141c62418161083241be1ed80249ba3125c6e8506d892e0f1a835c04500921162775d0591dd53bde76f86e89c9b1b0477b8e4ca0d314f411e4eeb9dd635fe82c81af035a05846bf4e6b81e203dc01247c1810e020401247119c721c3e37f8e6b0e01129e24684f0805710d4262848d09b635340b6802b073e01cc1d287cf094e112c1f683eb0b8a1f04388870e9be31b346f85067811a04e2832c5770faa1da27bbc1b31eed418e25d83fca0c3060c0d6505f8fbe376a82ec39901f21062815c08d2055416e1a98c74a0b305fc0af81aa9f6f3edc1b2414982fe052282bc24704cd41560ad880aa0a70b7440547f98e3e1fe2828c7dd1c91413e0bf84c0a09b00f406c504b879a104a6e6c6571b9941262ee86e8a08f091c17e504589761c02795c1611e55410e07d81aca0830cbc1ae503f8d0a27d27bbc33501f606ba71dcf7709f211e423d8e3aa07b0b740b64f77897212dc19c8f7720770ce437f4ffd8b823ff281cc4d109f9404e1859012a06f05d477344ff8b8e13fa81ac0bd0996064227fc6bd0db9126e24d84fea06704240d650318a3617b2259c4b3106940be3658704a05b1d94393502b8b2a0f0a814c5dd04c5358e0ad8d631dcd409e70784eea04b15742ad8486a047186c14150218f7e0fba7f4c53f1fd107260e481d89ff73fec277501f8aca08f280ec6851331406e35090199bc613ba80bc6851661405624987c31c7e1a8c238816ca0270cbc808c2470605403e1238260a01b093c293478d8f1a1e02387c15101721c3a805c17b099a0642804c4451e09401e24587fa9ddf131c7774fe5898e3f943f450058cf61b92801c7150b9136462d485310b923644122500182f606427ffc2e71fc13ff62fa863e9d0f1a140ad81751d0d3fee41c87da9ff31d443ca4ff789b2176c1fe4ff5887602f43fd4ff3821235d27f8c49f0b220efa7f7c28d19b9035e02380d69fdb02bc0124feb8ce21ab27f4c53d0dc901c6084841e800f1fc403880068f5b1f443d64dab8b6a36aa7f3cd7b1c913f963ee8de71ddd3f8e30786449fc30c247e94ead85c63ab2308c611082d3f7e1b684c09fbb0b9411f4fdb8c1a1c0a7ecc7d5000d3f5e1998fd58c1a35a27e9c32f06b13f4630584169f9f185c71c4fcd9c721bf27e5c17d064e1afc6fb4fc98d0a1a827e3c5850b1e149a7e2c1f704713f0e03b82e31a993f0636683009f7f36641b24fbd85c615bc3524f8581c63e14209425384a60c0a7ddc0e303313dee0be8f7a9f73085466a4fb78f6e1da230ac5930d59184630a86110a4d3ed62a383869f6705d40cd4fb188e620fa7d7c8251f5b38b42784fab814e035a7d4c6cd0e09399673283ec9f4f0e4420b4fa5895a0fba7d1c8351c5a3c1277bc5d51ded3e861e6879c9f3f176c3234f9d8e0e1ff27cdc4bd08053e661c58e429f2f06c47cac101020a00927c9c6c706221baa3b7c7d10edd39d62d3879c80f701ec2b98e749f23183c20e406d83ee01b27c7c5c108093e3634786fc8e271c4c0034f8b8b1a149a7c4c7cb0fc13e1e2118e429f0b12bc0cc4f838bea1c127c0c5af0bd93dfe240841e9efb02f47ae4f7b864e3b9a7bcc049070d3dde24281aa9e9b1eec1d543b18922195c22f836f0762))) (q (q (ReplayFast.packedGroup 6 0x321c62b829f0cb61d1c3b08d4903fe0bb2779c4211f311d0675887411de5483624583250d0a056c8b7912b240b1f6c9028d60a417122c901520985c2358a903c2e10d413d367a687dea40b12942785203898a13c280dc48b20353d862328f608ddb0a8c3768244a4030c8457b4d8189923602256c4ad07d539de73b8190a3ff319c5e3821518ad47f6145834e9c4f389c89751fb848e41ea8fcc26d04c919ee33d86690a4d47de3858726a3eb084454351f38aca195c34e4ec384c609842e08ec2a3d71dd48f58386a3e3109c6bb51ef9b061302794c3251e5147b621384109fab0cf47ea4dc5892a37126dfc36b1b7d11ce1cf8472a3d7151c1314e8d82de15947464e19886e3862392c7250e3545d627083cd01c6109c8ba819908ce1cdc3ab51e98cae44ca8f3c325166147968ec8af0a3c70c8457851e18cae3ef2726c6c11c9945b653a8e0d22d9477e7848b62a3bb02341e351db82b601f40b751d985c2377a8ebc5110a2e166a8d9c50b23651a5e28b85210d2e459a28cc1cf0a311b4e290851d06da1b4a8eac5110a2e16628e9ce0d0ded474634286bf064e3b4a8e7c1dd05b542ae85582d29e3b12546e28f1d225947361ca8dbaa063143c81851cb8b6a09528e4c1cd03a209828e3caf1064e2cc28e2c0f703ee0a0a8e1c1dd04c1470633e8f16a37f090411c855f1ab546f614e82f6a377077413451b984c246de2da85e8a36b14f42cc91b38a2617a28d8c1f7047946be0718410a35b26641938988a357016c04751a984be17ba8d3c15b1f7546962a2854708bd468e23c8704a34301bc09c519f8846422a8cec5c104cd466e0ad8f09170546663ac8e3f1d593a163428e84a32f183c79c5195848e0a028c9c0af050d041e0838024a32311e47ed518f866635a2846d08d224146366bc86048c0318047ed518b8b9a149a8c4c2e506ad461e0378d4ca30b108c5ae51838d0a2cda8c0c39101e545fe2a2902fa17e40bc2f4517d80f20ec278bc45b092e3c5a0f1c4351349022e04581e3047145ee26184a6a2f33ac472084a6903b207434f4e8582b63a12898c32115f1440e881913114c945de35b8704a2eb0f3407181991ece10428b9c28b150d38161928e0522df29d4706916e9f4b1b742518fa49c0b0b8470251718b8e1b628b7c32522db3d242588ee6a2d7124c17086a2a0471a1458445198a32074428f9022a2cf0dac2434a0da2ce108c50651698196033c0125167884210d450e5131864244c24d7c05b007a024a3e4c43d087210944d7470d90d2219401246a58d0a1f22284c70d0a111a7e34f84630d49459616d82d10c9e0ab28b1c889111a00928b0c3211311418619d90609bf71a141928dfaa2bf03fc7a3515d8b8e29128adc32313e9456607f86190839455e2128634a2630c8c52e41d7842e075a863c20d218d13fe26484fe9d5b124c7564fbd89263ef277cc4891df12dae172913083f7073c0fd4b6596ca2daa8aac3152139454e10a90d69edb12647b6413f889604fa1e8c36707a137e60ba8df8a2a30c5c46850a78ab2429a5e9c0ab17a5076624e8eb4838b07140ec512d892a44b271dc1b71c7513de26984f6a29f1afc1918f48a29b1b1c1888e5ea2970a9c71b5149853a0bdc1218267056e09928a3c6b9064a37da837c41d08360e64837463989da10fc3f0880f0c71180634a86931c72180438043b588520e2c207406180c20ed41cd5145879a430269bc36906d6145c28884971a6d234633886e49197234446285c7119544ce24a84cf08ad34de1df83c1011a166a69ac31506c11b4e36984c097af34d466f86231a6d24b625f86e889eb24b44a34211842244cc27a8c91042a2f5a8a1c3270de64506238819aa27f0c641b0513d80ee353217cc2f9098144ee36384c092773fc47fb892b9276108c21a892a927724ec21489289fef0da41b68ff6a2730da41b684d90bb6101289bc36d06d63f4289ac5dd06361b92899c21117c2326c1028cb49fe30da41b58ff0a2630774120512f85c241fa1edc1dd05a503ce07983db083144b626784589f170c3c12381e904c11b7e2c18f8a8b6f15642db85268db31b6425186dea257128c2588e46a2530c9c5564fc581023f12893c6090c06149a094c06f0251449613c823ea18b074c0e8830490c321844428eb311910f2602c90c4838f071c1e4512389863f2a850c0472141441e2a1804703d52e368838b8ca24305f4773511f8a8608d402081eaa22708bc8895107868a441a88ec07f0e3e1d9a88dc56103f907ee28b81fb004944662af81fca203017c02d828297432e7c18a830f1742440427384e9222f293488acb09064e2ba25d0c30f062a2e82889c55f2223017c0fe510f8b520912886c5a50b91442e3c68296a21304340de50a983a607dc85485210049441e27184e9037d44160fc823aa20313a48809103864a0c8c525510189ce13a457c832114b940b681680c097432e8427384e9068507c614987830e1607c287fc64921fb1e2c1514ec9899a1af476450fb80aa43a287cc781052943de0518244a1eb01540fa50658b5a09120ebc52f0c4e154c83281d6a1e7189c2a98576a1e3043406c50ef864e28ba876c05903e943ae2ac84e509ce16bc31d861aa1d3155c0fa50e78b5a4372872c5d30a4d3c1e02c8f06a1c705d4263818c8d671acc357857b0cc9438603f90df8e3a) (ReplayFast.packedGroup 6 0x45b630c8aeea25744ac0ad848b0d0a45b490245ed8a9207742f645898b1215f4293524f87ae02ca926c44506e504a605a8128a3a7474c3ed52178eca434290ac4c51bb947be07f91e587a6106a8f1c5e70dd5477e6bc86dca39f11142188b22a1770f4c20150b985122a1a7d8c4e507a642ec7d84ec58706116272dc44100f23b126e6cdd11c62052c6e64107891615b4413843f0fbe485c72d41038206041a7c2d0b91f0947063d787f49f0b10c47c2511581c644528d0c2e3032545be0378b6a9e7f01e479f51159f0a42e62378414a16f18641e98fa6a1270cf4387509180f2049a7e8c75b14ea1f2c3ed909108213ec685c91ee9eb312942774f4d8eb629d43e587db21253c261e98fd09d7b16546cb4397872e1072717ca990ade2cd259fc4291e9a42da31cc56d0c71197e21c91848a0b06147ac8024873f0e7c81c8b3e873f3af40ad839f1c5e45342828ebd0cbe0e7c88a8eb29df3179c069831b23752cfe2f98b3e9dab0c6c8e74b3f8cbe3af40ad839f1c5e2cfc717817502b639243ed8a75033203843ef8e3f0fba379c26b8493073e3bbc0a5813900de05bc16e91c116c70c6c5574b3f96c63c248a68b3e9d7b197c1cf8b011c921f746f38e2f1dde3acc18f867d09ae1b0474ec14b1c2b116c23c86fe8a0b477c59f42a18a0a0a826cfc45b08be125c3ba4d8d8706117a32fc39f13c912ae62b820118b511ce8f28348873f38bc6f2839f05c238bc6ef8e9d15e10e7e1cf81751b1a123c3f487db0fbe29d471f82e123410e7e1708d8d0cbe27d40ad848f09c21a14192916f08e6206c39f84ab09620e7c35146e3887e123c26b8e5a8cbf38bc3718d8d05c2197c2f989ec8cbf367c377848f0daa197c4f7856d087e42d44ea92151d7a05cc6b8465f863e27bc2b68e55087e1a0485a8fa90fbe17d430c87c313d63be47d7865e9b3f38544f1848f224229d43ed8373087e27ba413c43f06e51b8e1708e2f1bca363424784e10dc6209c51391e7202e056c8b7847310361cfc25584b122d60e7e35a8f49073e3ec2413c6e3241a27d23ebcd9f03dd1bee3eb87728dc738bc74e8e2f0d8237946c68ec71daa209c2b286e323c631e437d86448dc71b8c70a8e12904f3b54340848f0d4620944138e2d0f521b8c8f183488dc731b436086e3091e0e741b98a0d08522842925c14b1c513ebe1c590b50fb605c47c34ebd8fb61f7c53a87c31d7a066a769cfad0f4d128e3428ed30d46128c7d74ed38d0a3b4a70ac32113c511ce170815b091e1384342916f064a358440d873f1dce12a435186b508e61d62341c3211c2a448232fc48f249642d43ef87c30f761a8c236868307520ebc017865ea49710fc2148a1ea4932f1c62b820518b5491e0a587faa48b091c13f523b9cde116a8f2c7a11bce3a8a898c32522611d563aa83489bcb134c27e4d8d85c2056c8f28e2f09a636346f289e702ea3782731c67d1b89379671784d31b1a0c7c1928b131bca11e4731523783ce09828f2d237247638bc24982e123ca479c4f681751ac6490e0a583f6a1f7082c87d51e585c248dc91d91e51c5e0c446358ab71f320acc1fb51e5a4764792630c34718c149062b7828b0c6d45661c89158a47f3e0c7c3523d83a6074417e523ba46e48ec74e8e2ea4770b846ef8e2f247645ec3f489f70cfa38c291dc2e109161f7c71f8eb102960fdc7174e7b8cfa39ea91cc4d723811b8e37182c11c1548de717914d05c2377c57551a182b646827c8c0ff1f2148d63de87e0a46712dc37f523182963bc2917c5df04d148b619e8d68a4570a14914c06503f915162a3854508ad489e0a58eee8f9b1f343af81989c5f17cc7175225849239fa717ce2f0eba2c028eec48108f216548ee52219ba20b1c7184e2fa44205d42638e490fba379c717815b0fb629d40cc80e1026d488e8b48260a4431d744f251799fce402a033c0870265018e03380629c8f13147234f1d886a0faa62fc4c522f1142628482a28ebb0a7c3ae86ef068a06541928c7906863e9455e4ae58aa61fc23aed1d9053e1d7459e8af715ca2af41878c6095cb0d1c19e92208ebb1d7414f8b3d24462b9414f8abd1f32486462f82b3056a125422d4ae5a4460a7c34c8fd51e3a2b92910cabd061e31ba78ecfd5166a0a3c4cb8abd061e3e6490c824703ba31ac1598d8d04c2033c0698f1c95cb0d14176922115c9488e14f8af6a4430c3c635521f8fa22052572d17315c91d763ae8f29853e2cba3aec29f167a122c14f82e11e521d744f94f29853e0b842458f290fd21f7c3e18af702b63acc40586cd063e052c37f84790d021a8432b845b24322af2794c29f13e5210e14e82f28ebb0c84859429f8be60a7c79488431c5a482c4f68f2910861d741929036a4330cf48fd45698ad23c5214fd21905c20a7a90ece33162d48662f989ed243227d424592030fbe38fc1708eb10296122c90187df0f861f8c19e84790d021a8432b845b13aa47ee18791faa34306640b780e12341486e33f838108bd48661708ddf13c5485e0a59014a42b0cf44fa5213851e0d2a908c0db1d56302a907c5c715713e961878c749f330cf471043dd9a960f72710c30f208d321e83580d880970dfc415906b009601423a0ce2103350af62e384cd017a10f40c8874f0ea61f1441b8fa4853f0d1434c84931bbe1d040a78c7518da0abc16082bd18d2)) (q (ReplayFast.packedGroup 6 0x1efc3ed8171017a0f3495a91ed228a048c1b78389161a01bc24b83c0a59b27bc8e78ddb0fbe38fc3dd87dd0f7e1f6c0b88b23091a195c9658b19256a45141b78b0d092e1172965c6571c62135492a8b0d166601e40b252c98cae44cc6e2804d1f8623e447e81531f293f0e40c8fc29c330e241c88b0d092238626e9c74f0f8a1d343dd89ef256a2c647188b0d092201e42168dd2a56b132c05e91f09ed71a3c7b54fc39656264c95a89ef098e123427787df1c7e1eec3ee8de70cae3f0c579913d258e2c647188b0d00f2059459992551e96052c7788b3482cb0ec40a5816902d61a6c0b252c793de131c24684ef0fba379c95fc17b206944f624689ef09ae135459a8f2d16313f0e4c98b2b256a27bc26392bf16060cc47a88157227a2ccc7e1908b15294b1658c8e3116194b0e73f845aa583135c260513d9656055c4c992b513de131c32b913d1d354afe5958993256a27bc263848d09de1f7c71f87bb0fba379c1a281c3257e418457952bf8cae27bc0bd8e29206a052c58c8e3124aa1354586917d1665451e0ba9146a57b1d246f38e0d0fba1bcc23184f0a5770cec7a852b5a56a110458652b9a5662bca95bc175064a06443a48a751c1a3ecc2388f2690731d243408838a56b10ec8e78d7516313afe75f90b2a1334264782407ba4161f7c3dd87c30fba37fc6f389ef098e064405a80bd16322ae47198dd1062a195c58686d9088201ec2e091bb15294ace07d9060a56305f41908e46a55f05f4723513d85ba44f495747ab93de131c278818315e61eac4f752af96060bac54a4f598a5a3d62937c1830d9a0cfc1814d8f8aae16b493747e59b4a101c6c785070fc94ab629e85e88c7b37a431e52ab8682042438284bb097e107c24181b09dbb3b74278461585d21852709ce131c911a9621986a4a5530c8457a4dc18b52434404f8dc0a54f074c0e8830687bb0f7426052a5839e07441414de188e23782951c55b204a0ecc24c85a0a543126426b928ca53f06040d4529d801a0ab2802c5d520094a6e1169118a1a314d4868529982e23834721846d0de14a5e2468e58a1170c24197909c8ceb127417384d3062e45443388675251935e66bc908a85ff1af417f528f83064a3a250c5dd09413d0e2458f429da73b4c1a54fad88c63eb290fd21f0cb94a5632b8df4a5273c4c0a5829d0cae0b5a948cf3d0a4d4a3e19d8d70a29f04248f24de99bd21b247c64f2f89163cbc8a7528d8dce1ab4357855b1dbd387e34282e11c0d31be1708e708dd31b1c18986e8967f12241c58b3e8ceb19d429e86ac98d7108c8458fa10fb506ae0d58e1f036131866378c6118d54a2e3478702a34b469422f845b07f2125c7bc50f78b5243da944c3e307460d92943c47b25014a162af9280a507177c20052818ac607f403484869b2b0cbc71041db9b2a076a93fc3bb24d549f62ab8201079149ee12d911e986f319c61b8111181549e6009800b011d49de311910ca4eb188488652738c96194416c5271877a025a29cc649054500de29c80371a911dce3b9877d24df07d40028244a4db12fc0d84fcd8c1638447e6526b8a82167a730c4911cc140ce19a9032a4d305fc0d44c5d98f231746344205840a085465b526797de0e9468c526587b2107a4d2c631074e2692406c32f10192aae7658aaa96ef132c2668b76a033122c80c5263898e438c6f387dd1e09497e2649020a40f122c7985021879a108c2e390211e0940f60d983311aaa0d5c0ab903ca13342640924de39af63bc2276c48b0ada13b46f1869ca3270cd41af5115a22a33ac3128ce4a22b18a43138d389e5b132405e8f2d201511962188f18875f119423783aea1ab464c12a4165892211bc0b283ae9d9b19f418b8ecc8097125c02541978926481a02bce0d0f3a1f3c379819700ae03a2848c21721a1327e04e80c491a3017c11380949027325464f820d19152036185835689430c6c468440f901a204c0b88e2d1e0a0dcc2508461081d3e8626e84c31f411f3622090908f9703ec0d881351aba05848b4440d88ce103439b475b9c921f9c3d487dd1bce1f6c7068791098e123435f832302f61bd417a90b30696064416f90d4882710c43e587db0f9a104a0cec43124be1d6c3ed819c9eb30e941b24e8f851e3a3c8044f4d898e13c20cfc14b02ce0ec20cec19f033a11947ac47cb82e229d488a475b8eb63d343e584610829104e78283730942104a78cc4c51e09129678c87db0949208633984991041440e89891029d3f0cdc74f49af825626ba74bce991d2d3d2e26b8f4a80f7123c03d5147898a451a854c145215141c60af90709eff3dfc38152618b021aaa1eac3d50b7d4636262918d240546be3378e30a28713148ef4fd182fa383453a86bf22853d9e19285f90ded3a4619e8e90894b038c2188fd106e612942508461033a3d9c8d7441388ca104a3e6c4a51e09104e07187cd08253e1607184311fa23c1418f87db0e0a29d40b885f51f09497e2188f189fa310c47828f190fb5204621880e309121fb41c587db1fa205c44084fa9867a3ea2417c82f0f411bde53a8e0d0dea1bdc2589140a4bb1bd48f7c5f523dd496e1b68369080930fe35c86dc980b301408d8c3ea4b318648f740b384a202ca92bc6df0481495624c8e32a4a7123462f4f1982e229d4071819f033a11bc78c5251891a480a902c2e706b1) (ReplayFast.packedGroup 6 0x123490187df1c7e1f0c24b8b0d1db62a542b481dd157115a65958b35091a480c1e98b33092e2c3402b8b19086a02e457987dd1bfe1efc6f385690cae1f141878993a41e1b623e2cb2b16322c343dcc4351a3915a622f836f163227bc1f9c4cd1b021704907830f04d202d473240b993de123490187df0f761f746ff8de70fb6136c26688fb11ee05ec35e8ef120163c4c36e814b029a053c05c86570cb2196c1f083e707d2171422d879d092e119c58683a9075601cc2b443d393de2cac59a848d24061f746ff8de709320f4c5798ef11dc23c4a1e9c49913de2cac59a848d24061f746f383d314ae3acc18f8ab90cee0c3c22d814b21c602d471082b9201d0f4e4f78b2b004e23e447e81830676126433b845b029603d407781b102ae414c74d40578f8a2cac4f78b35091a480c3ed817107a62c8c1eb84bd0796133401388f911fa015c52b87b916060fcc59982e11c260c7c07a8dd1161a430407081b108f63b1479540f582aa39fc79580f503610fce1e98b2307ae009c47c88fd093219dc12784571c6239fc1b783f3161a03d459f87cd80de04d202bc9ef166a123490187dd1bce0f4c59184bb079613340ba805716661c1e737824e80af27bc759831f02b6123479880e501ce480c3ef8e3f0f861f746f387db02e2136c2668027021a23ec47b87cd152a264c0a5814d029e37443838709161a1dfc397838b076a17d43808b372306483435c805705322e4a4c9c9ef1de244bc4c98af28f9b27bc76d82e3161a423c40547c5966a27bc595848d24061f7c71f87c30fba379c26688f911fa1f1452b8eef1d66052c18f824f1ba22ccc5868edb152a1f3422d845f08f20e045dc8af30fde2cdc3818fcf0dfd2ee64f78eb3063e3da459b920d1327422c58147cd93de123490187dd1bfe133447c88fd0cae19fc36d92151e261adc59b909315e51f164f78b2b091a480c3ee8dff099a13a43e286570db63c4c35b8af3030613023e2c02711f223f43e28af3030603ec19d8f5108f6058422d8e7f019a02ca3e2c9ef1656123490187dd1bce1ee45818027021a3bc43ad814b166e093c22d8b3308f211ec1708e13063e1bfc25f81aa8f73009c0d98c75062a2ae23a7c4990cee0b9c75a43cf8296093a1ccc1dd201d009e01387cc86e30b847b0912e804f009c4f78993088210ec7248b0d16321f746f383cf1ba23a941cc424d86f20efa0b4c61900f741147bf40279032009a025c1550095009e126816913de2cac6ed87dd004e2c646f3837115e60c2403d814b1d46346c1ccc1690cee19f45998e6d166901ee1268b2b13de376c3ee8de702d2131c0138b1906e22bcc1848dff1326093c59983990cfa2cd473686d9096217040c8807b016a1134200439982d2346a1b8c9ef098e05a44c9817b031e06440a580b51ba22ae4586831500f2093c5998ee9166a179c33e91bb012e2fb2127c67724a909360b489ef1656131c6ed87dd1bfe09341278af315720c6c3028b34849f0c3c55c424d838631d20ccc31506ad009e4f78b2b1bb61f746f38993004e05d481a402793de2cac6ed87dd1bce264c01392bf15e5009e4f78b2b1bb61f744c980bd1bce062c52b818306e2009c274819911f223f40a583f70cfe2ae41878399067e1b349378301049a093c7958e111b760a946df4399966a2cac4f78ddb0fba37fc0b48df5166d0dc60138a57132627bc05e8b2b1bb61f746f387b915e6060c1b880e10732012c25b874f15710e661cc89ee8f7327bc6ed87dd1bce05ec89e8e790296012a1b8cb2b14ae264c4f78ddb0fce1cd405e812300de009c1bf83708e9f418480981c286e3125c1e0848307222c8c95a80e12575009e52b8993161a01e43a78027007a2fea013ca570e9e009c4f78b2b13262c3403c80bd18122ee40e18097008601041a292c703fe30ac6068af306e235241988761184e1e5c194474f932627bc05e83df1656376c3f38735161a01e483a874f01c223e447e80d91e5630240e192c715e60cc47a8474f93262c3403c8013001602445fd4199932627bc05e83df165605a40cc8b0d00f230b45fc803d01221cfe00980d8833327bc6ed87dd092e264c05e87bf1bce06642578d5306de11741ccc14b0315066681a89ee82d327bc4c9816914ae056c0ba8dc307321cfc59584c71bb61f6c3ee8a751bce3a240cc473f93260e6403c8b0d1b8605a452b86570e7e3c0458c473f93de02f4265817502b644cc6e2836f02963df473c87570e9e374c0cc87c5164603841f683cb1ad90e666e189ef02d2295c0ba815b0cae264c1cc8b19099602f439f91331b8a0dbc0a58f7d1cf21d5c3dc874f1ba606643e28b2301c20fb470c83cb1ad51cfe4c989ef07322c6405e84cb1b8605a452b817516563aa46ed4399932605a452b8dc302b6195c4f78e31161a12441cc816b029637149658b2b0f76417a1ccc99302d2295c6e186571c6227bc0ba815b0e7e38fc53a87df1f7606646ed8b2301c22cac6b98dc507323d3c5fd4dc39326195c1e787cd90322caa2bac68f1b8505a67e180e1259204240b443cf888210ec96241699656123432b89ef132623ec47b8b23239e376c3ed87df0fce05c43dd8e3f0e6a4b340a592b5163238c426a8b0d00f243041c58ebb0f9a048c0b4816b02ca0f3c20a82210a56154c2ba80bb02b205747ec52b593de376c3f387350fba)))) (q (q (q (ReplayFast.packedGroup 6 0x131c754493b91da10a449d8ff1126d22561b490bd12a90bce44a82f28c231afc2fc86f485e73994308817b0dda1afc72b8e611c92131c3ee8de71c5206440a682f28ddb0da485e895a85e71f6c706879102f60c8c17982f50dea1bcc04f85ad0d121bb2730c3691d61184672b80110046007c00c870d06d2133430888f51222052c191873b1c0522567308e9b10be354c4508e8d0fba392472b88949d1b0da46f38dff1d193a6e1b483211d363a947548eb31d6342f44a74ea986d242f443e4ea58d1e139c24e8b0c9d37395c0be83211c8e38943ab8dff1bce0da443b8e8d9de23c4c0a5873b8cae1cea744c68f1c4539be16f91fc8c230044011801f003223d4308870c9ccb0044011801f00321c32730c68f0932139c8b3836909321a3c33b8dd908ae117415f84b718ea069c37f4e5786d219dc8994e4d8c4630fa70cc1bf0eb9383e24c867708b9380627481831fbd37be18a91ba99a706cc6694dd389123b92496c4b91259370e2ec918a9b7f1ca439880c5000203a26d9c4c7032611c44054d7384e20d626b6c5a9218535ae18a82d49ac7098c31d821083e708040f94d618d7e3d2470790948a97152c6a9c3692179346e90184631e4d334e18b8cd28a9712642a54cd385ce0d8265dc5df0c85317e19a8181836613a407d92b320863ddc62f818108f6121494085130ac209541424c5f836603ec959904304fe0a1c0c08f0a985b38b47244c2b83a2073c07d833504fd309e1098cb6981b17e494c48f98686440c63c47bd80f215b42218e57104620943de874511f12fe61018cd297db090c17b4bdb8b823dd25dccbb91a9d2f5605e8d4f1af6062a259c4b309fd2f360da84fa977335ec81a4b3597b62f541008bcc96671b0c6d9903086bf06cc1af4b2b89ae12643378e4e9647162c5434b19805e3d62586c0190046058c8b34b039976085c6574af389aa3ec22a5d0bd0cde135c2a58f449573007c01181891fbd0b6633e84d707ee117c6cf8fb5253a0b6254ac4d71c9917ae29e863b0bd5295e2a08f7893df0174047499380863ed247dc39d012123e61d78e6091ef3e543ff47419b2e117237bc49908b51ba619286f680eb0c8c859400780ea001a23ac31920911056795848687a70e2c2168414876b05d43a0834b08e21e7c3d08e0d1bce3a8c379419b89b2179c374407393de015c0cd814b09ae3ae433e8e6307ee117c599845b16562c341b78475098e1fa43ee87bf0f8a009c57986c703063e4c26083f10b820f2c78e8b18804f1f140ca89ef0336052c02b8e6316563ae459983d916061fa43ee8de70fb605c417084c709ae19f422d84790926117c1b783f7161a053c0a68027021a23ec47b817b0eb642cc59b8191063e1b0438285f50c322c8c1c58429167e0ed420a807301420f4a3e3c7c50336052c02b89ef1d722ccc7318b2b07b22c0c17084d70cfa116c23d84931d7e009a3e2c19b0296015c75c8b331cc60f640138a570d3b06fc1cf43d993de066c02b83170296398c59584c709ae19f422d847b1d722ccc013914d1cbe2bcc3608b370fde0f620cdc0270d3a2cac0cd8b030f5706e42f9419b8d3a2cac013819b14ae07660da85f28337015c0cd8b3711f223f40ec831f0cf107664f781750d3a2cac02b84d303362cdc7348b0d0922358c90482dd166619c40ec419b93de1a7459580570f56295c0ad8175064a066c3ac8e3f225e13dc59947ab80ae1a745958027036a37bc59982e11ce24ae2397c31f03551a7602b869d229a2bca34ec9ef098e18467f38e288ad3131c71443f3a3a639221eccf7714ad0f4e384872f01d10f063478f6880af206402b40f982b605d41928d6081eb03ec775906b105604ca05cc7c70db9015e59a8b2b00ae135458c80b9166e2ae458c89ef166a2cac24692030fba37fc6f387db09b603d490c8af281eb13340bd86bd20161b741f383e1174e1e72079c1b306ad03be0a5829d03ba0b5a05cc9ef091a480c3ee8dff097202e458180ef14ae3acc765831f15e647ec55c40efa086009a05cc9ef099a009c0868c3f0eb6451c9078af314ae0cec8fd405780ae2c64595848d13de2cd490187dd0fbe379c3df8dff0f8638fc1e98b3301722bcc2b4814b01e603bc07a8457092e2c3476d8a9515720774266818b1d460fcc1f486dc81eb2cd4079814b091a480c3ef8e3f0f861f746ff8b190cae19fc16683711606264c4f78b35091a480c3ef8e3f004e40f452b8c5f24c602d407c40ef966a03cc4f781550296123490187dd1bfe1efc58c836f1eba1f1405a830f01de1dd47da826881df27bc59a8b19091a480c3ee87bf1bfe03cc1b787c5061e052c7ae80b50fbe38fc01388f911fa0df407c880b1d62055c52b87ab067606c407780f481f30b8c54a81dd237209a2079c15302aa123490187db1c1a2c6401388f911fa10d42118b0d1646125c1c880f31cfe020c82e80f9078238041ec906f08aa0df42fa85591eaa149c8a58b368ad32cd459583d31666015c58c80b915e6123490187df1c7e1f0c2b4845b08b2195c335867f177210d42118b0d16460e443088a9505c61a7c7b08e8c8c230e4401388f911fa023470085651f8e1a741ec861123052ee61b789ef166a2cac599848d24061f746ff87bf1bce2c6426687c507e6195c15d81dd152a0b8c80d8f9923051f169078d808ad32cd459583d31666) (ReplayFast.packedGroup 6 0x164c474846f08da127c94b83c500de049c1a38d4c8e77131448a88970fba379c6ff886b06d202f481a818b0962052c39d86da9167009c457cfff11bd1be637c8904912f0da423290bd122d21ee01388de8ae315c475d4877850a091c45d485f81a60e6618783988df30da424c84d50cee115a369c33d0d9a139c1b691fb09810f667598e4710f90ab63668e01067e47ea013c02710ed062619a9154804f39944768189091605ec26383d9085e13bc3ee8de7004e131c1b4818f0296135c78f402791da062401386f907b2131c245842f09de1f746ff82ad0da6217c27f88ae90bf144428e86d30bd2131c245842f09de1f7c3e187dd1bce05ec1b4818f0322052c05a8abd10be37bc24b88b323c21172425c2e31b651b4e263848b085e13bc3ee8de702f61b4c425818e90bf122c21784ef0fbe1eec8ea89370ada1d0c6e9916f1165212e26a84c7091610bc27787df0f76423c49b856d1ba6059c08346d389aa05ec35e86d28f8f1afc7af43d98df20f6401346d39c9221ec3ee418991ea1be40c48879004e0bbc3698955126a255c7438897036e1f1a369c93f10f1062637c8027055a0bbc4768941172221f435e81891c7617cc754885f11ae06e4439884b099236720c4c4cf092a138c011801f0da606240db84f8928324fc5c88908927f0da48969133127b052c32b84f4926b134c2718e3b1571235e78091d510de2f2c2158d3890f713341b4836d1bce37fc0c88bdb0db91d4e1b4836d12691be637c802711da39943a988d7213e24447fb88eb0d7e05ec2458c6b171606cc43d48d79c921f74263893d11ae22ba49ecde702f60da41b68191016a24d626a83fe915f131c3ee8de71bfe0da44a086bd1dd2402c77886570dba02d40a5845d0b82125c4948743115e37bc46248d78fb605ec46b8fa10d6e3a7c4ad48d78fba0da424588d7157a0c545ce48d79bfe379c263817b0d7a402c63586dd07d22e8a3a9c8571cca009c4768753098e122c21884ef0fba379c3ed8a7506d221b446b89091dd23cb477886570296117422f8479096e13544a1903b1125235e84f88d7125f19f489a484989aa3e3a3a9c8ed0d0a3994263848b086213bc3ed8e0d0d7e1bc42fe85fb0c3a1d4c48484c7091613bc3ee8dff1bce0da41b18ee91e5a3bc432d86590cae1b740a585c908be1ff426a88490fa11d4e47684310ea6004400c8091124e2fea43dc0110046007c00c8ecb22c51be647a802705de17cc0db801f00460624271836906da0dac00c8495225a44cc2678b91058e0b34369835902c61be242ec0e3074a2172413c4b70e09009e43b8027092e209c732817b0fd2131c3ee8de7031e052c1b4845908ba135c32b8ee91211209e40c88f48ea7125c015c36909ae00aa27ac4cd1de21d4c41b8604805719f422b4027855a23b41b4802b1d62009c26b892f09ea253449a8489104e1f746f3893d10f515a62b688e889eb0ab4473802b1d62009c8ea856909ea251469c456991da0ab4497848b085e0dcc47682ad125e1f746f3893f0296135c17081070ad221ba49fc4d706d23c7a497c4d706d224bc4a98947091e10a41b987dd1bce21e449ec4c71c52052c78f4877855a2412013ceb10056239c01382ad11da0da41b68877129a24d44ac842f21021af426287dd1bfe13fc36e893f0b8213541fe4877855a47541b48877127a13544a78f0b09ea347c1708d0d05820afc22f4f0b899a1fa477487dd0cae3b9e6f3924b08bd24f60bd82ad23aa23b449e8ba71a7213d42b6893712521af474d4877855a475443b494f85c2253c083893690ef23b443b886f179610a469c4eb1855a239c1b48905225a44cc16382cd05c233ea5c8c3690cfa44ca259c6bd09ba0f34259402b903200aa55cc6c1157100ae47488e7055a23b447a84891d6239940bd8ee7122212248cf842909861f6c3ee8de702f624140c887df1c7e1eec6ff87bf07160da41b188471e160c7c78189090d7a3ba432c865b1d361b74235846907d22e441d4834700553c2e24482e121653b9e8cf87db1c1a1afc19186f308d231aa758c8eb11da23d421484891cca05ec26383730fba379c6ff8191016a3ac275fcf9d0b913ac689c8909098e1af436e85c109aa496a746c34101f60a12707c0d3250535ae0da9038927713ac0df492780f223a2156c2ad06d20d7e85e890885e7179c8a842ad9d621314476835f05e60b9c21882ef00221484011801f00323c143ee8de71bfe0ab43868ef11e2622ec0a586571ad50bce17988e690ff17e4691486d82fa469a1afce5711da0d7c746886d12a221fc0bd89271bb61f746f3818f06d2052c7074927885210bc49c8ff112ad21b63a782f31cae2484476886d1276246424f8e490fba379c6ff8ebf1aa6249a75fc3691de23c4c0a5865708b924ee1b484291bb642f424c87dd124e379c33b893a86bf0bcc1af88e6912b1f6c8cf435f912a0044011801f0032215c75f80110046007c00c916305ce0d7a49dd23108b9225672b88f5064e05f42468e471dce29d43af87db108a23b4308837312762252772c33706b13afe19a91629d1b3a3443b84cd1cc13ad61b490bd126d3ac672b88f49d1b13147464ea982fa05ec42f4d9d82b645d2062c6bd099a402c77886dd0062027c0628d9d221d256e35f86bd12b53a960088023003e00648b14e9b88463e843ed8f189d1b)) (q (ReplayFast.packedGroup 6 0xc4e26a8ec48437086c1898c99041a32aa189c2070402337a10dccc31966085c647420f84360c4c4098209041e326a10dc3571606084c10d8cb486af322c644822119210c4e100820717f10c3621189b0860f14d486b42c780b21f5c6d842ad9a921404876419d873a0e6a0cdc619255505de17a809189fe031203dc3410c32042403d4057813a039c41d4027833a3994048802711da05dc02b81750fd21f6c53a819512760e7c3ae91a710b502460bb890900ae239c0ce80271cca13340bb8057012205d41b4912d2266052c32b818f0e9a1f0c71f83708123065470c892080af0674013887b02ee39940cd805711ea056c0ba83d9063e24443f487db1c1a481c070890908ca3d5202bc87b02ee02443668e9f00ad024630e819b10f6009c0ca819d0d320ab40de809106120c1c16391d6860f21ec24b83090336009c0ca81bd06d200441b58019078a023c163c2e506c102460138195037a006400f810b0c3a067434c88ed06d2004404891d5058e2f1463f8c3510ba31ea163c61d11da10bc4a242ad8336067430e887b0d32004428b851100320ab419983091be2463c84e86812146166c1ac82dd058e15a404a8ceb198e2ff410588b11caa22b2163c19d0d3234da157c14d0e110ab6163851d0c3a145c30d819d10f60c2415782ac858f0cbc43d42af86121a6400885170a22006484e859b03fa465414381eb025e47d2156d04110f5066e0cd8369225a0b1c7f0887a83370da4899417790f605dc0cd88e711760c3436385dd125a404a0cdc819033623d40ce8027241a24420cdc87b1d5e05de0bb8b9111e905de01381950f8a0ab40bb819d10f623b448888e7067a35a42fa848b085e0dcc3f0880f0fba1efc92088a710d2131c45d833d0a3a35c41238313033624b447585ed079a3b0a156c177004e067424588ed11fa10bc1b987db1ece239a0bbc87b004e0674476851d0a2e427c30d8177055a0c34157887f10f10abe2638685061a1a64895831f06b20b74172909a855b427c48841778a3a145c84f861b055a05dc5c88950855b2e444a3417790f623b42fc830d1a45009e01388df02ee067475282ad0be612140c1840f034e0d5c7b4890912220b8424983690022008c00f80190e1a47a42bc42ad9d4a060c207819d0a220ab471d833f0d9a3d4470084d11ad23f5436982751f02232c9378307055e239c1708d0e86af06dc47342ad833a1a6475284e9092a1a5a0bbc8f51d4a05dc43d82ad03660cc40c1835711750d8e22b82cf08b10d5e1b480110a3a007c28b80190616091c369907b05fa0d5c131826101b2177c30d909d03fa46521abc2b90576117a156c33106d2355423d8309055a117422b8e7305660d5a156c30906d20ab422c82c706ad0ab673982b506ad05de752887b11ce0ab40bb891082f311ec0d5417790d60ab40ce88ed0952125c0bb87db24161fa443e41779c1a05dc1b48517003224247a18f6f1eaa01cc18f85f5205603ec25241779c1a1a142758699091613a426e81c317161a5c0ab87cf12120e3c24584dd06c60044011801f0032131435c92031eaa1f743ef85fb0e1a215c4238dff081a38fc6fa86b502ee05e432c865b000d12a62758011003212a442b81c30122249c5e344a991d223b40ce8429216a1f6c1c5848b09d63834342818309ba0cec07d81ab02ae1f3c25484650de10ab615688ba8dd30cfc0c187e3090a06aa2bcc6851bfa37d2252c1fd050d103e271836d09a644ea0cec19d11ea395c482435f89a206d46c5419d920a103c0ce887b1ed624420cec02711be241437c819d081e23ac476835f067603ec434846508c20fca1afc31f08460da407d846510821ae41af44658bea21da230c4230986118c23684ef1f12390a207c6f911d6009c46f8905033a11943e284a50d1e23b46f98e911f5217d448485c70846130c1b4836b1e0a3ebc20787db0fbe18d431981711c7e15947c3846f08c215e448c849f078a01bc046816f044222aa2bcc5c70846103c31983cd09863c143ee87bf07d614b481080350fb605c47c3838f0c6a3ebc14585790fea1ebc1ba44a580e6147428b861b122223b42fc88ed084634fa232c0110046007c00c9163004e241437c8465115e237c49b88e712221be44828ff111d20c947f8892b06d242d43ed8e0d094a11c4793835e894b42d43ed8a750022008c00f80191f661c32232cff11256009c47685f508ca12944498faf112112967f884a5125217d44958027126a1ba47ff891c8dd342d437487da894b3fc449588ed1ffe17d47d78ff1094a3ad448c91470c1a24e2252cfaf10dd119648a89130827122477981711129067637c8905004e23b400f801910ae1cec0858d5311ae12942fa819d0826223a0cec5f511da10c4451868f1ed20c7c0ce88931142412c7c48464914717d447684310826224c45088a30d72210249bc68f1f5124d648a8e09128512962188ea5094a0c7c45d8285048e237a46bc0e31d49210626183cd10824a6437887db08c613ba459c4eb0379225e0e190608e7721ec39d886ba51e22ea39dc9050df2242436a85110a3a1cec2f488ed10ae10c41b48011003e34cc69e80d9185e0fa4475473b9166239c476802710ae1cec7b588eb122210c42628f05079a1f9c39a87db02e20da41b5851700321ae494c88bb0bea091c19d8285050203840fe914523da) (ReplayFast.packedGroup 6 0x121423d82e90b261ac2647c0d31f16439482b4c8989063d42619c30f048e49ba417c1b3231115ae3c587988acf195c2e0831522920b52003c2e11cba1e8c71f87c30f4237fc6f384cd0d7a20bc32c8e2920161b740a7814d016e170c2b3865b22d611c434380070d69159e2b585671e2a001c0ae86b48c231ae470f84c5091a380c9018e590fb61f74344868b1c1a37fc37a8c3f0a62169490f43638eea0d8a2b8c3270c211246248807d0ae1181e0e881d31b690e5e3038396843b2fbc653821d1a3d309e098826492430f9c17d454d891a3b7223ad11b04fd0d4e10c8a8680170d4c18c800b205207342ee826712422fe4372854d025a176c76f84d708e924861a98319001640a42ee86e5058a44fa1a9c31706a52256892909c8bab0e3c1e145b7902e3c1a1a9c5b70baa225417285b70baa002c44a8667150e4014490821109560d4c097827e9243073c5ed8644912b0d6444a82790c89175633e86e50baa07342db86450cce2f6a430c6c70609176e1b685da8b6f248461381b3039a3fa440c866718660d6418f88610b6e30cc0e68fe91cbe48e40aa8edf0afe07aa619c4d704660b0c6cb82c508bd309e88f8361183604ea490cc27150e30cc613892100160d4c33e86e50c760a041428c7f8abe48a2613c2e51243002c40c810d06c20d640d9831f10c2135c3338219150e31fc0979113068a248430e829b0efe101c6268ccd0ed643dc3f28ccb0c76332210ccc890432444c6138cd5040232f2613c203184d32266508c9d043e08245e8911319252f9e10c8ca1193a087c5e8421984322f9c1098be2843308647dc4c7f9fd215fc11c81cf1db23bda63dc0eb0e621e1262dc5030bfd30ce255911323fd105e1b5836d082e009a60dc233220d172e8e38a548b1318242be8644815f0b9c7f540138cce149a005c317183630cc2e585d503a245343b691cb003e02bc005813706a6199c62d400b9866453460d835904e6472c00980af003e002c3b681350c8a172c0e88589012a15fc3338ed88b13199c2c44c5b8a4e2f6c143855f0c8930ce18b8c08983f06cc8c94c1b86321774604c67d0dc92fe632385590c85199e26b86c30cce1b9a2edc36b0832009a2dbce0b1f3e176c2db4bdb8c1e009c89345b78b6e190a5e5c13504ea190a255c4ab18cd06067ca8d7e80cf060407d8066883703f420d4bbb89ae117a5c8c7e915e12dde914828096d3048408a8c0496cf150c2cd4b358c2e1a547d44b0389b2478a55cc2e5012d283636383110a0926c615386549163135424c84568edf14c43b745a7864a3c9c344868b08d21ae426f84cd02ea37e445892b70eae37fc39b87c50b4e269629883e10edd22c60ba88b092b3256451749a3898a13fc21c8fa292b325644e68a93152e2a249058ee90fb61f7453a8de71de2052c4d180731d922a6c45288a72119268e90587df1c7e1eec32b848b122a2a3c71884d5033e2a324acc959139a2a4c5448ec90e9e2a6a4adc3151dc925664e68a9315122a2c1908eb2817310f42e380b892af10e478746bb8d7639d436e47a7899a389a1a5c34b0f3e1e9c4aace0d1c5a346a4a9d2a914b11d5616f893a82fb05f4190875492a3127c3478efc929f16e471e494d85d61b7c3564847867e211a4a3c61f22192516299803506c9250e30f8f569283250408c8121177525065e18117186524fe6318bc50236302249dca8b05c22a5a49cc52f043a352249bc71d10b524d63308654925b15041d98487093216623c6c2a90ca91c4601387110c350fbe08a90f70f1a0a5205cc4af096202e41f7492ba1122fba494c17b0579235e36486cb1c22235a493c44122f9067e21f819f020d2486633835119b924760bd84cd1cee3c4a178cd1705e233ca48cc1cf03a20a0240ec81d1e25245621c8d7909fd1fb62a285e88efb23ac82844efa3be13ba3bcd2a30b3919262a2863f0a7f150429f8456880b0e0420243d19af60f422fbc60d00e516ae240870287a3131c3f640a5839605ec26284db1bce1e4c6ff8737206a0bd436d86dd06ce16ac05282450c9214c43bc877b0efa1fac1e887150bee1722489c1bf18e923f67788ff905fd20be4178e5c91db09ec66048eb899a1adc25b8de71bfe063c77086da91af386c38148d184c22af2465c54920d122c619291411e4d22be31187c4915b1afc19183491c0e3eb43d341db8a6a076c2e448ab85d242c2451cda7052922861068f06912b08ec1078a8691270c3c55748918a0e0912447d0ff0ef121fe8e0857690fb1c7c78642078a5e081c2aa857690f718a414a487980a6045403f4877888211145b4486f90de10f421c89a290df26842228b6690bb1f0c71f8eda85f7307460f83e318350be617d82f890b700a408e807e90af0e8401d4373a2860dca423c1831f8120ee262848b204e3d52410c485250d204e09089a48f9f10ec79644a38916128a1e2c4911cb500ee01d83c48f8b133461f475d832a24ea3a0c53325111cee12d8daa8bd716bc2f546f9846e49c2369c04111a11a5e2638b768bdb097c850456989aa208228ed137004d13760138e9689a3123c79f44a989223d2a252c4eb14191196069922e881f0c5c72f440d98da319c10f840d22262f1a206cc6718da082462d43d9807a3eaa165c2cb0e810f1629d8fb703890e3e02483f920da3ed21b8c5351a910d5e10582091669))) (q (q (ReplayFast.packedGroup 6 0x19dc3d087df1c7e1f6c706848d021a0d1407d87c502ee1d6c46f88d915ee2a2446e88db05be184418f81b1155a055c0b7806f0f9505de72487e70f521f746ff8de70fb61e447378a9902ee2a223e2c82b1eda06ac340831f0de6396435f8af68f4312e40b9923a8f3f03441a4ceb9217a01340a584990cde3b1423982dd0f4a2bc41a484df8d7e2c5c7b984cb0d6220e471443499df22ada068cb2f1d8a137c26686b915e205ec0b687a506920344703879f0f42052c234879d1bce37fc12790010f8a0f8458b416d899a19dc1a282e91eda1a04793883d1bce1fc2077c16d01dd02664358311013105b672487e70f521f7c71f848d068a39dc242882b1c3a0d1473b8157067619dc24c816d069e052c22d845d23f60da48b98b4300e520ae2428f6c88e711cc06844639c660b0c23240998cee060c27486c70132135c85e83f11ac903be47a834510862ada068ce07069211c42318ea081632f3406880ef10561b543768b3101323ae40a58bce81331b1c0c18311218a13a426b81830d8e130475c90bd009a19bc24c8311126a3e4c0a98fb51b46151471e85270132160401286b101620acc4304b4389d203ec19d8eb11ced20ae07780d11c16392c5a18697163e19dc6138499068a2f3c0a5845b08ba12d425c836f105606ac18f8d591c2520ae07d8157090610644158b291536164421182df230e0f1a613c67709320d142c982e919221ac48ee8bcf029603ec22d845d0972433c3ba81ab0352151c16d823b04820c741358c269c9719dc274834501f60cec73b85db1d61382e06880ef16621a5c58f8499174b2cf40398e4908721f746f387bf1bfe3c3a5a1cb3101df3c94077481f8d82126472540ef9d123dac068868f03360d0440f807301de39243f387a90fba37fc3df8de7091a03ec33b84990d2e2b6457b90011c5239bc05a814b1532117417486b1215e04d2077c697163a01cc72487e70f521f746ff8de70fb61e4433b810d1cde2bb45478e291c160ba40778ab2903f2c5c0398b2f0cee126434b868f0b8e207c3d08e6f15e22c84549817b084a12cc455902f1749207e6f387bf1bfe207c27f842516853c3e8b88657103f171c40f86dc95b310e42e38373103f3604751836f103d0d7e3d2835f15791e9616f8a9286bf2b7c2e39173069e1e94407915715b10cfe1be845c81a30d7c19f8e8901a124f66e8893d1c610346787849901a120ae5898b29153601f459f40d189aa03ec059833b0bb63d446ae81611e2a009441580d09e2b073c0e8827e979f131c72487dd1bce2f3a28cc14b0cae495219fc33f0a323c3e59884c71c921f746f383cf179f38a457c451981f615a424c83410d1e38ec30b86771eda1aac718859c862739fc189433f867e03ec19d83451cee05840af8483179e2afc01380b3048e034c142827f0a32446c3e081349c3b0b746eb433f868a39dc2418bcf004e057c0b0833b016603ec0c186cd067e4a9c0128383870638744584f0d86462bd2785c30f1de539ae0138e6a9c8b12e47224f079d6e291a780c323064a298277ec17502f6298277bc84315753bce07b8e6b22d2079c8074ee19c7a1aca76cc6910d1a370a762c32315e101c65ed836d00e2009a75dcaef1ade2baa4d2c9a50e6d1fc63c98dff0fe13ad621d8431162937d619d830f1d2e48f435b8f950dba170470447f18bc237d40ee831c8bf717ec2fe87f09d63121423d8c911d321aac410858704fe0a1c0e891271b0626c2704c247061e079c1314d5985be2a6a421c33b1c420c3c0e98e088bc305ec35f8323108638a22e7c43d212d136649a867109b23e4c2f08d590b9e38f42c186b09d5f02f458b48438296210a754c285050e09248544ea78646262249ac6c70d1a0a9c49a43db86360f6a752cf2b1f2d3a5e0c1833b20213a462fc8b2082ef1ae40bd832302ed3a1e0e781cd04713826123818301f60cec73b8d5d04fe0c0c14281611c1215846c14e7d861e28ea73bc183067606aa70ccde70f26386273ac5e521c939ce366833d166a0c3c7cc8247247a0a9c1818173032202d47c582611c360774732d22b23290d1e68b834719f539761a08e5b20b2009c0c04e5b8682066c0848485035d38d61a081ad035e12fc24286fe867f0cfc71a4e5786821c12721c341050d38ee3818701090a49b2713c34105090cfe19f84851ea1387e0e18c6c9c3718640138e1a998717046614e199bfe37d2705c17b01221af417b4aa992b22aa251cc959147138268b48f8a9c0303f48f24dfd83f238e25e7c0fd179d37e614e8491818a0bda215c42b0921323e1878c8e9beb0bfc9498ef09be717642c586469be30f7c8444db59eaa3ff43e24db3892601e473e4daba10e098a39fc0090e7d369e3c182969b3b0b9c4ad45bd81fe16f41424d8b83f2370a6bfc14b101535ee0ee8fc5244535e625a84bb0dcd35c648a80729ad30cd41ac4d55897612f48094d5385aa3a9c1334d4d85ce464a69bc2432339346e2e08dee89df131435e84ee9a1f0c8c3084cc9898e4022663c4b709760ffa661d14905ad32f603c8b3e996b1a148d0476f8b4a1dba421c84305a932ce1718cfa830f0c641ae40cd8432083a059c0cd07ae061c07880b29957107c01340d581aa48da3b7c5530edd328675684712341326e18a92049933174c1258266855f053c15740d181f604d406680d09923) (ReplayFast.packedGroup 6 0xd2455b83110e5d005e04c835f02da005c0108eb70dde03e2010c0170cee296c24c86ef14aa131c724888d1116221c444896d0fba18441e88de7220629443d08e3111622bcc527836f197a294a00bc17d0382131c00b879f1679005e33b8499171a1a3c58685751d32104400b802102c613743058f8d251612dc18f845b0296201a0e0cb310cee12645c6868f161a15d474c88f1082105f61a281c114ba19dc24c8b8d0d1e254458685751eda3a6404b9281098210420b6c09906be05b4126817d09be12bc34784c70d9a3ea430c89971f0a2c9a0bec24d09520fb419082dd02f90c86126867709321a3c1f686b102fa0c842cb82df12b10c8634784991d66131c0ba831f06424584575815b0efa20448b6870482fb131c0be80731d1e2622126cb2f0cee23c407c83d70d1e09342b4837f162d05b604c847302d915d624c86730b0e1aaa1eac5bf07aa12d46e3453f848e3992210c4211e810d7e04c835f0a7e15d436d84af0f3f05d426386770932451c72487dd1bce063c0a58eb308b60c7c89891fb157d1b6e1a281bf0a7e31d430e810d14ba1d6c73e8a4a8aeb02641af853f14aa03e62ba87a523ce05d46f080f88aeb3db434080f9965e2cc435c80f88a7f0d1428e868f09ce126433b8f6d0d56254474c8587037e104400b800f004202540b18f3709b913060e692491101104671c8e1686bf0d7c04c841108e612a4257ceb7167912a68a384c7093239243ee8ba51bce2c7c1e78eee88e712a452d8073098e19dc24c8e490fba379c3d087e70f5237fc3df848d171a2b647378a2f1eda1a44346888d11121304528441181320d7c23984110d1e19dc24c84af09bf480475944af821a05d4263848d02b63924759877d1e621f7418f832100e6236446e8de70f7e37fc382861915b23bbc0c88aef029e053402b441187da2e3472487e70f5201cc2088e6f15311046174841087db1a3c33b8499091a392403987dd0fce379c3df8dff0f523bbc56c8e6f029638cc22d8a8f11560fb2239c4730953296c33b8499091a39243ee8de70f7e37fc2548ad900e512a672487dd1bce131c5258a51079e38a2239ca5b0d1e0cf459a8499171a2c3433b914b0d9a12a4174847289531a3c19e8b3509322e34586867722961b34208847380e6131c24c848d1c921f743f38de70f7e37fc3d487a115b239bc95384c11465104624c868f0cee1ac47d486190c262cd4586914b115615d436f83ed002e008422b8163073624b21afc09906be05b21f6c4b9096e0cf4953824c86bf0d140df835f23ce31e41a18c75061e2ada1afc35f165e0f5e33b8499099a2bc41908e251bbe201c3ab87a5029638cc22e82dd1c3215d43ba435f8d1e19dc5c6849911e201cc59a8fa9049a0f5c2fa86190ad222ac9408b1715260d7c145830f03d2316464b8c6487af23c4347867709323ea412685f50c3215a429f858d24320d7c58b424da296386c7d4416d81322952068c6650c29026640c809881630cec0848c89083102660588099049a03441eb89910ce21b547308eb9029605547628af108e623c475c814b217a126416e87a5165601cc90984df0f4646bc3dd8e3f161601e422184a881a3093404c80b101a20d140e183ed02da2bdc0bd80ef1772052c1278b1c82db126426383d108220c8c07788ad02da052c16f824f151d104646c88dd11b6237c5768611049e0c7c0aa815303010fb64cb8ea710a2215430840d1849a034404c43d19a9e399c5ea87dd06de052c6ff929508b9093619d824d0713074c71088b6849b02c41268345038639dc1c490610212009c07081050202131c24c867703b220ac73f90b9049e3ad475590988713418408480270932214c33b81d912ed0e0e24c86aa849b0d140e1867711e223d424c8ab703b30cec8308101020a47ec9614099816202640ec881f049a42f41b7866f093226647338af907122c7a126c81f1661076604c80b103b2093424c8999070605ec5dc8b3d163e0e2432b84f5231a052c2448dd116250e262638e331c62052c58983d11c510e0e04c81d915f1093604c8b3103b302c40ec834503861a3c744819b00e609348e782bd851e318a126c68f0336009c7448073068212644c4899710a605ec4d18e5d0efa263c1c1870483b302c474483450386126433b88f11cba0dfc0aa921c813302640588f6b0f3e0764126843b017a131c24c8d4f17aa1f740a58de70f7e37fc81a84af09620fb41b7845d0cae1b6c59e424d9ed626620ecc4c71ed612640c184e9068a070c4888b3d1332243458f8e490ad213543ed87dd057a05c40ec87c515e6418459480e1086210447a08389049a2c4a3e2c0731c3a3a3a3cfcf6b166113062b484d51b064a421bfc4cb00e6264405c8b2e849b164412642bd8d2238f46c18f3c83b312bc1e588eb098105de1bf845c817302f405c82bc8163076405840ef8646131c35f92bd1c5102c605880ef02ed1cbe0a982e903ba35ec7e2922482ef1e7c0bb83d79c921f746f384c71d72052c7148ea3217a0dbc24c866f0f4200ac26b834507ae1cbc46d8e490fbe1eec3ed8e0d091a131c7158ed30dea1bcc16e82df0d0211b472786b1151201cc2b285970c520ea457543d791b63ae485e804d02961264015866f09d2055c2428f2b10160b7416f86b11512160c2c68f7307ae3d920bbc4990f3e131c72487dd1bce)) (q (ReplayFast.packedGroup 6 0xb841d686570cfe3c4c41a8833106e1d143e187a90d6a1a841a7806f04461a0454987051bfa15e2050c16f08d6057435d80a10e6d144632c8dff0a221b722bcc1dd047907662398578832f076433981d9002e124c1708819068a1bcc1f687df0f86065c57b88db1c260c7c1818163037e0a7c5254163802e0b84709831f07da1f746f384c710320d1436d81630dfd0c0e32b866b0cfe1a847368e1b0d0245da0cbc3ed0fbe1f0c00b82470fc60cf436684790d02065c32b830f06060fb43ee8de7098e1e82379c34515e21ba42ff46db90320d1425b84bf0cf318f40d543f3802e12e40b984bf1d3a1e9a1d6c3411032005c1a2860d06d6052c0aa81530f4e3e540b9828503620924795436b86820dac0d5847b090a209c22d436b897212fc8d1845a83b3005c24982e103b20eb41f687df0f86453457c920d1f92292c32b831b1c8a0c6c00b82e107da1f7c3e184931f92195c342916b0fb6383440c834509ae18f40d5831f06d60fcc7a486270d6e01cc2ee8e7a8c7b005c170847b02ae11666bf845a875b005c40c8b3115e24a3c7028a5483b3005c17081d9098e0fb43ed87dd0fbe1f9c7068dff0f861ea41d68af715f20d3c31e868522d50eb60ec8819068a0c3c489801705c220641a28e77067611ec0ab8e2123f6202c0a5845908b60da415a88431c3d076600b849305c220641a28b2f166223d44788af10bfe0eb473b865708f6210c0e181d88ce71b0418d8e5e8c7f01bc043808102de3bac0ab8f108bff0d140df85fe8c7b159461f8f550b8218b42fa86338c7e01ca30bc9a300e5184e70d82848bff3ca452a45e19b6a005a2dfc819156d169e00b8af91dd22cf22cbc5df0c8115e640c8b308aeb407c319451188d21a1c35d89a48a0b055426fc4d51b191376806830289b3108c42044d18aae17fa260c41720dd12be2948946895b0d143aa42cb85920b2a1b5ce8b002d01c61b58070895300b449c448f87d22512241c6cf13610f6609583d888e731bc00b4421805e1d02208c52f21210fb63f4801682cb123c0b243d78cde4a821e8d23d0a090ed622184d08767105c31e43ad8af2005a1b6cb330dc90c4e2a9894286233f9400b42cd899e125413482630156321a147cd4b190d0a266e882cd1c610936710830f048e0a94779828482fb18b468f416d8d26385a07ac341064103be1878e96814b03ec78a80f4802f206400b40999abe15c203ac3cd0841005e126817d002e05b430e80a51e020264263848d1d6e227444c8a610eb603bc68780751da60a240a58a8105ba3c1c0e08a36849b005c052824d02fa3adc52c424d814a05f400b816d0c3a252c4a48a7902b60c947d9875f108a169c5bf84d70cfa3e4c2ee8ae0814b0294188417d814a093414780991c921f746f384c7002e0d140be8e291676052c7868e2b05ba1d540e08aba851f093443586c70306135c1a28e77067611ec0b0815f254e19f4506815508b5093605280170132093400b816d068a39dc241828f00e20c4c59c40718a221484038431381320d1473b815f02c211ec1b681c3112e0a3c72487dd1bfe131c6fa921102020c4c7ca436d868a005c77b40a181420f8475f41798682183407d8e3a814b02641b68179075a05b404c81790c1a0d141a08ec107ae0ecc1e882ff04860ed40e18c7717121af400b8e490fba02944ca43d7802e2ce21e8c17b0d7a0ecc17a43b58c1a3a321d9cc2d0f2905e60bd82ef0132131c00b816d068a0c7c4a9860d1d822ce472487dd1bce37fc302865702c61c1425f81790ef90eb600b8eb314b10db600b836d15e90dfe71c870486db026426380171c921f746f38e7315750d7e52c8fcb15e90d361b5836d19550d261a086788643235c387428f802e24020e0c67d1da905b604c8017038205b49548eb282db05b400b8a5883830d140b681bf1f4a005c55d416d80e60d140b681c30132005c4ca8445057905b604c816d002e07048a6810d051e39243ef87bb0fba379c3ed8e0d0f22123433e84c7002e0c4419083231c5222b435f8ed302960b740b386f50de60fdc5dd85e10c4e11b41b7831b075a2b32190d14d15e90c4600b8b3a851f2e143ad8b4c8383005c1a2809902da0704126c17d1676240c47f8d0f167107064828ef682db026407d816d068a005c374817d0cfa0d0426380731c921f743f38de70f5238a40b18e6f0296066c3818a9707ee2c942fa8b0f08262c6c77c8aba82fb005c57a416d8682131c00b83450dd238ec57a807312022ce430c86170c26268c724871116361f7433f84d507023b9a0b1c479090a1e840d54099802e2cb2010c0fb068206b425c80f4802f206404c801700420d140df8345229a3b3c47c402b87661de2010c099002e008440f816300563ae40a58eb715360b7c82a402b805601cc5178e4905160b7c1a6402b9d72052c0a98155093200ac26b84c70ce22e3418f91030d8e0c447c98889145e14142a2848d05be3b74405807d02ae293c8e68a3b0ba238f20b1c345037e05b475982e9063e058c898416d82da29740398eb9029603bc17490bd06de055424c802b09ae131c3388889149613642468e491f263dcc52887dd0b821ac421c87bf0d0212b47fd416d85d20c7c88181638622318207cc31b07b62c0c0e98ede80431b54730881f14aa479c75c814b00e62cc41da828f13220a2c54988f11d72) (ReplayFast.packedGroup 6 0x330402a8721052a0e743c1877f0e3a101c03f8003221d1cde6908cdd1a3a18bc2d38643142a108c07f8a1e8137169c06c809b014e313408a805321ee25943bd873101d6108c68e45b797de33746908ca7005a085418387670f6a1c7c2db8cdd10220e7437fc8790dfd16de5f78d2119ba329c10a83070ece1ed406d8263015603640248d1908423472109c6310b6d07262978555040e1fcc3fa8da50ec607d40008d4881270974666803d173e42bc68c80931a4618ec0f183b7077a07240ff8213214e33ec353882a8393078c1ce90af1a3200ec21c81c8812718a4049839d0392080439b482b93de121a0e4c1c900761d8c21d90f8812700f43b581ff0402024c02f8cc08ed707243b08da5080e363c3b58cc1189a08bc4d747f997de3464933802f0a5a21e43fc90f2904f0e7410a802d0c3a18ec2ca8d23150e097466690cd052a0014870481f87c600ea0f1c1e3103b10ec43b47218eea1c3c68c802f0e421082186c30d1359204e2aa85770faa1dca37dd0fb0df61342408ccdd1a423474387842110f234646268a5718ea347c323812d10251d1614a87830efe1fdc20382450a06141c2bb472580521ca438f874501811a4e01486930e4a21e23f8ccdd184a34743e2c3e5023e00d43d280c90a0614b43918d1f080e49ec3d3d0c31999030e04e80c28f4b00d408f83e51f7e0322061c11301851e8e02a857d91da313229bc39d17de046c2478d210a92073401a836f1a3a0f0c1f280c90e4e1c8c3d8840706ca140c29b8d25218633342da90ad04b617c42be88c50cf5123e01a83e9091e3664064479f84ea348a3adc0350de61d6c39387230f62101c3cf8d1f0a5a0e841b2479f8c7649ec6918795999a027c8324741994e071420887408ef3027c01a811f0eb6030c3918d1f080e1d548328d228eb7047c37980c88eab156411a8eec8e8b001442d4325864a345a0f1c7450872078a061c3a101851d360648d9b24e9030e1f2852d01851d164d6843f13411d061008d1f0e6f444c66047039a3a348432383e30e051cbe2a38f788e1f0e9c1d18d1f0e07295c68c46ff989a04b463a46f387ce0f9469089931a311b8e0988c748db70f9c3178a148d9b1a9c94046b584ea3132349c09d021e030233cc3410c1a38ea31ed0c7198117fe4f2915b13c517e62fc89f48bc3499c68f45a7903227b22bcc11f023204842bc44c9899230fa2bccc4d12563092288d06314e6100226ec20b192512ce0038a8a88eb3a145784473849211d4142440599f6416c68b43f3800e2c121f6c0a119810dae235907e8693360c26e431182964952181c0b51a6d076619a80f2832f001c5744163836e31d2099c3352066042483e4017960e001e099801705c2001c0cb8e1306220c7c0a584d702c61b0433e8e1482c7005c099815b032e0fb43ef8e3f0d6a0b843f387a9069e05d426387dd1bce064408d8345103206540df839f1d6e2662003c017026620641a28195037e0a7c0038abc826704cc0038a3a8267001c00b82e103b204cc0cb84c707da1f743ef8de702c63b040398aad1c52052c37183f71561058e0ec800702c611cc55f4163800e2ab2099c1d90266065c00b8007157a2ab4774865702c5076640c83451cee07640cb867d09ae18f20ecc345103239dc24287e30267065c003801705c20fb43f387a9069e1f746ff87db1c1a2af40998abf00e622bc7aa4133800e04cc55f4197800e16fa099c01707da1f7c3e187dd1bfe1f6c70686850bc215948b540a18402329a003c19702f6005c24982e123b2001c26383ed21661f743ef87e7063e379c71f87a91c5206440a580b5014204cc78180731d1e1b8c737831b07ee472452788e9131a2a3407d863f026904ce0cb80070142135c00b849305c242cc18f91d908e620641a28a5d063619f472286788143001c263819702f60fb43ee8de7032202d46ff801709260b84859831f09b6476440c8345014201cc09981d902c606fc52d8889111a2e2c35e84ff06421cdc36e8a5107020f2c42441d9802e476432b867f1dd2296c484890701e904ce1f687dd1bfe11cc00b82e1167a13fc58f893d09aa041c58940a1832e001c26383ed0fba379c714814f029a005c17087e70f520d3c0bd81910fbe38fc3e18dff092642cc18f87db09b647641778819068a18740ec830302c606fc52d888711161af477486dd0a22196c2e0916b0142159405a806f0236088c4b68a39026607748fc85788607183448c849305c2195c33f83030d3e1a847b089090aca1a0435a870500de088c71c8a9903f215e20ecc61d032e001c00b83ed098e05ec3ee8de703221f7c3e18dff0fb6136c23982ef0b4e2cf4485890f0d7a1b7428885c122d6159432340079032065c00b91d9000e29542398b3111e223d41a4417f82be05fc0d54007832e05ec40c8017068a076459785ff11ea23c447788f3099a0d041b5807301ea001c285850f0cfe264407d8e3b0c322c841f9815708d606ac25984b9097a2c5c0698e7508090fce1a08819002e0d143d383f3029619ce0d5847b090a0eb6919845a86d7005c0cb8819165e13342ff81d905c20d1430683ad103a195c1b5814b1c5240543a643ad832e07643068017103217fc1a088f111ea0d142b283ad02ae06ac25f87050d2a1a4c6e18640875b15940cb81d90c1a005c40c8b2f0bfe0d0447888f50926))))) (q (q (q (ReplayFast.packedGroup 6 0x4c653853507be026c660820103de348c1038c4d04ea33342d485c90ffa20042038765221e000c1b842078c5e04641e482951b521eda0f7c2010a6a49d43fe88011b4a1d94874800106e1026e6908cdd1a3a18bc653853500260f7c04d80c184f609bc6268ccd0b52364c87b409b9a42337468e862f0c86024c136826313b9024e6918d1d002631348f2840b143d00de889802f812600dc5f78cdd00260f7c68e8121005e309401480c90e4e1c8c385871d080e026c0608d1f04460e9c42d86930f4503060098037012633745f7802f184a00a41ef8d1d02420324393870b0e46101c04d80c1199a430c28381ef1982015410581f483df18ec2ac85af0a92073413d82291b6e077e6ba813d84f21c42060c093002600dc66e8bef005e309401483df1a3a048406487270e161c8c203809b0e5a096c13a8c4d026a09bc029809d1982206410589810d2610a4075409b984a2fbc66e8d2321f633043ca8d2319ba2fbc68e812104b609b4626813523ca102c4bf402f97de3474090801307be0fe412f85ed1a320e8c01783c313b100be01781ff0452330402a807f0e321c6c6d287af06ca14040fa4093806e2fbc66e801307be34840498c250052046c064872b0e2a026c612802900260f7c08d80c90e561c5439187270e16101c6b68ccd1a3a18bc3db826f1982082c87686b4813734746908d2324ea14c469282c5059e33ec0b38c548127348466e8d1d0c5e024c4ee86430c8e00dc5f78cdd220e306c0ff80ad013633341f7827d1899024e66e8bef1a3a0484690862f006e004c069825912d2333432186470126313402990f701460fbc3bd840704161cc43bf860d198203a414b896b04f20c92049c03717de337413d8cc104162574119827d012502b666e834706b22aba04dc0ab0b760954139908b068e2aba049ccdd068e0d644b0403797de337400983df194e00b410a80370126309408d80c90e4e1c8c3948d1d0eca1c2c203878521ae1404281809b1a461e9c13a826f189a43b4660409b823621ea049ccdd194e08541ef83f91a3a34641d1803a806f004c1ef8cdd1a42329c29a8bef005a08541b887690e2a49dc6918761080e36940498c4d00a643dc01b8ccc8127329c66e8bef042a00b41b887611b4a09ec660805503dd00de13781ef1981004e009809b0b4e337401b85490082030468f8d1d0af218c40ef809303d602344b28969084619143078966812700dc049809b03be0e746128cdd0182347c68e86310af2096c666809f0e8a088467d82c3056231546798031027a02b43c4815083bf024c6128d1d0182347c01b80130eea1bcc68c83a11415024e06080370026026c12f85ed0126023406d40c1806e3374009809b24f6447c8578ccd04be34646128d1d0fe20e743ad8778806f3374009809b194e347401b8c250066030468c90af1326347c1ce86310822085c86987670ed2348c39487d51b7a081c2be40c1994e00cc2bc801307ca032439387650e8100de66e8d1d0af2329c009809b0b4e422401e8c4d006e347c2978631042e024c1ce80c101b6037404691810ba9030612e8ccd01460a543c1877f0fee101c44885768127337468e8d1f0c62004c04d85a7132634641d08a0b141e3f8c2524037802634746538cdd0136169c371809301b5004e5f78cdd006e004c6128d1d03be347c111863101820e7408d87250a65077e68e8cdd0136077c4028d230c522fbc01b8013184a030429b89dd1d7a34620efcbef006e004c6128d1d0182337408d8029013615240e6825b015a14dc66687231a32027c203836920ca348c31d8559217e199c6ab40c18eea34641f283a3141502b612d80c1013e3332009c03719ba2fbc04d8bd304be011c2f68ccd214a3cec62681df1a3a02b41e1838f0726004c2d785b10c8a397c8d440138a92073400985f0815b20141148d23198218a42d6840b0df500de66e8bef194e0854056810d006e0e7468e85b7184a1c943b390da8b6f2fbc05680370b6e33722eac9cf084627422dbc39d194e085401681d50ece1c7c37f4037815a04345f78cdd194e085468e81df184a04d401b8d1f074e10443928766806f30940868cdd194e08542d3803714161c9421c85338f0a0a5201bc09b0a7a043410a802d0b4e10d4214843f074621c443989cf0192276c5088a151a321c9c39485cd0bba03f42bf85931afa1d943c28fcd143226fc50b8c55006e0a6c50d84c51bf5077e68e8bef0e1e279a056cbef19ba329c10a85a7015a309408d896512ba077c1ce8d1d0e4a10e43b389690822165468f41df8b4e25943dc8962815b329c66e8bef0136169c0568d1d0af22594211843912ce25a41c888270ba902b666e8bef1a3a15e438789628137026c6128d210b4e337468e83e70db6190c32380ad215e346429987a50852183c50840ad813630946908cdd1a3a0f9c4ed82690db6191c2a18643015a04345f78135005209ec0648cc10e4e082c3d889cf0842077c2ca83871a3102b666e809b184a348468e857907ce259204dc09b0dc6026c844803d19ba34842d380d9015a34742bc862f12ca25a42118f3312cd026e6908cdd17de16dc5e98ccd008e026c390820b043e330467d82c505620b0c6928cf318aa04f439b8c4d111e43da39bc27b0e6d1c866908cdd17de16dc5e98ccd008e026c68e862f021a0fbc626873704f6) (q (ReplayFast.packedGroup 6 0x1c6608d21019207fc0028d1f0aaa14a431681c707c60c945f78df11899001600282631982337401b8001000e348406481ff046a08cc5f7835903de081c626827d1a45001666e8001000e330469080c903fe001468f862d038e0f8c04d8bee800b333466e8cc11a42032426885a90002001c0ff8293038a1e0c3bf8781189a1d9438584070fb20f64053824517de001418381f5194e1edc02383df01b900de6608d21019207fc01b8d1f0aaa33743168001000e07c2056c3c9189a00040038bef015a1e7a0e3cd2119ba18b40008007038d00de6908cdd09a200da0f7ccdd0002001c6908ccd0b52129201bccdd019200dc2c685930002001c66081ff124a248c0f78aaf04d2099c11a823317de02b469185bb0dbe38f410640378002001c06481ff19ba14dc6128aaf04d208d45f7811b006e1e0c14840378002001c66e8cc11a4214dc61280c903fe2abc134823517de081c691855900aa08cc1338037146231d45e581c28a6f337469080c909a207be66081ef046a2fbc02a8cdd0002001c0ff87d7052507be6908cc119ba07146268001000e07fc6538aaf04c614d45f7908907be09d469181ef1a3914d60008007040e1e7a0e2c001000e07fc02c81c5194e08d45f781150fae0a620e2c001000e14d414987830f021d9438587d921ae07148768bef1a321edc1ef90ae846308c46b9453382624132297c81721f509663f28dac81af02ac12c80d686e30dc466c40c99982032466e8d2100e613463178d1c894b045486e44219a46081e31180ac819303243238cdd1a4200040038591094a2a1c2108bef0c8634742688c2504ce0f9c10386b489a3347466e8d21135e313410383df0e0510862c884a50c3a3474090829b0f061e043b2870b0f621f641838421194e34643ba83df0f6e43d2252cb9f0402082c1048ca717de33ec02086a90d4e025402ec05d10510326064864687c7368445040c999ba3484000800709a203245f786430ab249fc68e8d1907c6081c62684a51a3a156493f8d190a5e01048d5452f950e34846538269103e0e744d740c9950e187402a80ad1a463474090829b0f061dfc3b2871d080e0c1c65380c9073a00dc03f8c25000609648878ccc89a33374100820b0412329c5f78cfb0586150c1628bf924fe167c1de845c838f36840e344af896e202220ac4b91f351046221886e87eb09cc19043ef892a0d8a1c3c227044a22521b8c11718750d9619b9204841b198c6ea41df841a077a1a3c5430f650be62748414855b3cac0d8420d8242046c61140c98ab2150c2cf403b80762fac08c8bbe818f031c00180c8805300a403f41df976a047c5fd40ad9b4243ea049c55f0d521b3201fc39d070d00ee0908115189500de1ce871d10b63472017c55317de0f7c1fc8d1d1a32499c312852d10fe2c62009c053022e03aa000ccdd1a3a024c68f8631007600dc01f802f00260f7c0008c25023e02b4666809f018e1ca43c2829503fe0834660805f223502b62a4804104b609d40f58c4d044e18f2000ccdd0c620f7c1fc85ed1a3207fc113852d074233042aa85770fe61fd46d287af03ea00041b24093807600dc68e803f005e337488f823504be36dc612839d07761f1468c403b994e337401d8d1f042e347401f801307be024a01dcca719ba004c017803f006e077c66082011a3a0f7c0568ccd00763094019811f01921c9c3918765080e352428190c2807733740ef8cc104020f7c1fc803d1a32071401d8761073a1f94626812b1ee1077e31d85590a7a16bc0e7822f1b6e09ec0ef40ad806e347401f802f19ba004c1ef80ad184a00cc08f80c90e4e1d943858275189a09bc6608201055902b60e8863b0ab214f42d78b9f07ea0fec3b6825d05f209d438880ad1aea08dc6db40c18c5201ca01bcd1d19ba348c314803f005e004c1ef8037068e347c1b88ccd0b5a03041fc85ed1a3207fc11383a10a5a204c66043719a4600dc1a38645007e347466e862904b627721a3cd1d007e00bc66e801307be49ec88f8ccd04be03062d68c252186047c04f83ef0ef500de68e803f19ba004c1ef8ca7006e347c10b809386e230941fc88571a3100de6538d1d19ba348c3148093189a046401b927d1981024e68e8cdd1a4618a401f802f00260f7c01b8cc10402030461283f901263464666803b073a1daa060c033023e228c064409384ba2a1c1388237015900fe66e801307be348401f8d1f0c5a14a468e8093184a047c2088d23018233041068555218e0d1a252c12f18e9104629484af0e9a200c00183ef8e52031a049cd1d1a4200fc68f852919ba18b400983df01260304660820d0aaa081c1a3431384ea3332060c0c11a41026e1ec8c4c8127348469185a5007e191c68e8cdd1a3e18b4017809b00260f7c04984af02561ff438a87d30f0e0fbc660820d09a20c4c216829487df010411391aa87930444863403f8136073401780130a86447c11a83c904ce00fc2ac85bb08020da493f85270cc6093c24c8e3d05861aba01fc3c9013600bc11a854300262e7c3218401077616742d092a3007e093a1e4c02f0136447c66e801301a6444c66083c9041233ec16282c30df238ca1e4cd2119ba00bc04d8d1d223e010411a801301a6444c66083df040e46ac6264371823e00cc4188410868f313413a8ccd064b16a480187728137348466e8d1d0c5e) (ReplayFast.packedGroup 6 0x87c049402f97de31340298cdd0002001c660820b005e030468f402f97de3374660820b000600040038013189a22a4002853d014616bc2ac90a71b6e01fc13981c50e21004e66e8bef03be004c68e8cdd1a3e18c40018001000e2fbc1d38b510786267c5af802f00aa2d74211837916ad015668e8cdd1a3e18c4000800701fa29b43ae8c74802707fc0098229194e33745f78001000e037c01681d48027347401781ff19ba000c5f78001000e33040098d23155e0c4c02a8001000e001414881f50f061dfc28085070eca101c8a990c3194e097c612402f99ba000c5f78001000e00146268115005e347c68e8631074e2d7c4cf8b51026a0f0c1fc838f16ae0e448c240c18aaa07d2017ccdd005e348c0608d1c814733746268d2317de04540298001000e33042ab81f4805f2fbc62681ff005e3304114826f0137329c66e81150002001c66690dd0522140c04d402f8ab200142d7853d19ba2fbc626811500a607fc2ed807f03a200bc29385eb100a0db406e8d5b1aea07c430d407f84b23372017c001000e001412e825b03ea0a446128ca70a02485c3c1400380062fbc0008007000a3374017861d014601fc10a8223194e347c2f6863b184a348c68e817d019231341368ccd0b5a442c86140c98c3a001c029809d081603ac396877f052d02b61ce859e80ff028c017800300fe313413d8c7f0c8901fe051802f0c3a33745f78001000e001408a80ad1a46032414c87830efe1d9438e872d00fe347c3fc82eb04b6365a03fc053000a14f468e840b00fe03ac1ce83a3013a346461283f91ef102b608a80530c3a000400380050c7634741188d1e814733745f781df0006028c017861d17de08fc1128d1e814700bc66e800317de313408a80a30c8a313466e811504fa028e0ff80050c7607bc691402f99ba000c5f78001015a347c11182c7005e038413d82451a46189c55380a312e6077e0908d1c814706cc51a815b091a3cc2017c2c719ba2fbc0568d1f0446000c0008007000a313408a80a31a46189c4b982990f061d9406481df005e04d20efc3070009028e66e811500a6088c00080070ac209bc13c8ccd0146095466e8001000e00142f681df184a102414942c799ba2fbc0568d1f00060b1c13d8d230c4e3474090822599ba088c000800704ee0a641ac8783044a1d9417542c799ba2fbc0568d1f044600040038c4d022a0b1c69185530c4e0a643c1877f0fee1f4c68e83a70816316c8794307a15a0bae2548ca6858f33745f78c4d022a02b413e800285370274149cc7b1b6109f666e8d1f04460004003838704ab329c06f84a8815b33740018bef173e00142af853d015a07fc10f859b0127024c67d40ad8006157c66e8bef015a34740908255245208fe11f800284ab33746918d1d0c52001429e855f189a102c0f78aa51b12167211fc22d04ee0d620f7c22d06b209ac064ccdd0002001c8738ccc815b001405680c8800733045f7800319ba07bc68f85550416015400080071a3a04840fa41ef8416000400380050c7607ba001ccc117de00040038cdd0416000c0f7cd2300263472001ccc100062fbc66e820b00aa000400381ef1a3e3474090863104630e9c14d90df00fd07d66d781f483df337410580550002001c0028db71a3a0e74090887d00ff001442d807f184a00b42f68ca6838b35d41c88419217e19bc6bc4003800607fc5f78cc100aa0004003800519ba347409080131a4607bc68f823d0c620e9c0e2829b184a24dc3c140138242004a0f7c0050ab216bc13e81ef06ba186c07f81090379084e18f8404800700040038cc103fe313466e8bef022a34741098d1f0026348c00288cb0462000a009c6290a5d000e08a85af03de156430d859908120e7414887830efe1c7439688790006004a118cc4d17de337408a81ff1982001417582391d0e08fc1ac8583065e09642da825b04aa007c118873a84b3000400382591999091613b835c846711e43244207861a26ca064d1190032157c6e5853d0b3a127c0e785af21d6032201dc5af0a7a081c2728561039e429c6db803b104208ca0a9c15307ed00ee7a3849f0bb612d401d42339b9636dc35386a91de901ae035838e827b15840e78619027908c606e866d129907260e48874840f16bc95680d30bd507c630c802703a20fd20f7c33706ca427485341df8b5e07342a487108393001c48f41c782be49a20e2cfdd0bd905f60ef8bdd1822047466c40dd8cc20db201dc66d25190016002803b04de348466e8d230c46035e3218072819338f4940403b9a4200ec2688cdc815b08b413c835881371e0c3b29152807701cc66e8ccd0002001c69080050c8609ec62690f7080e1dfc14b81191a3900de01d837117b9001606481ff000234846608007006e3374002809b184a035c68f862d07c6313406e82310159035e66e8c2503fe035c62680dd046635ca06ecd2119ba30940008007194e434413a87631a461e04311829281af000400381ff058d026e66e8001000e330469081ff0136347c31680dd189a05f406b812b04ea10845f7417d9a3e33040ff8ca7047a04ac01e81c9073a3dc206ec001000e0f8a04dccdd1a42134466e81ff038a313429a8bef046e35ca002ccdd0002001c69080c903fe33342d48005184a027c8618dc12196101c653811b0efe2fbc149823502f900166668cdd0002))) (q (q (ReplayFast.packedGroup 6 0xb2415f90150a9a159403782230482273201cd20b0fce1ea40d780070d32008440c895f01f60b841a7886710c621a41a0817f098a1f746ff86050cb6196432b86bd03b61f7c71f87c30f7e1f6c24584db035a279c76d84290716273431f805104aa27a474d803906d50956069813480731af4262800709fe3a6c6bb8295089600e43c1873902a101462e086bd0f761f0c3c88699016a452471b80510aca1a8c1d4901508d21a1c01c83e906ee1aec3d641af8d32095434c8021160e1a640108aaf098a122c1a081950dde480c0d787db0fba03ec3c88de71bfe0a7c35e860503b6195c2e089e502f63bc4805814d016a452471b825704ca090c17b82f50a7215ac196405180a20c4a12bcf1503d2095c309431383ba08f413281f704de09241a6802480a300440f3805104ca0b5c1c2824b05da149c0fc823c853f30cc57441af861e20640e18ae913ca131490587dd1bfe181432b8de7091605ec0c7814b1316238c3e78e5d09be2bf20d6c33f01e9067e0d681af08f61e82051c021033e0c1c051875d053d0c1e00385a6833f00841838819033e2932183c021155e09541878ae924161f746ff84c50c0a293490587df1c7e1eec3ee8de70fb629d424589e513163bbc80587cf10da3cd40a5810f02262bf457f90b709aa0ec457d42eb80422c1a163cec70976465a15bc00704650956010823390322c020cfc1950d3905966368c67081a08846414021804205920bbc6570a09059618a89d4817301e405c414f892e05da05cc44102c9008601080678a3a05a2010c0b9062a2af40a78315061220641198e490fba379c0108ac7148e402c0d980b500cd008618a8309033e22fc45e80211479067e18a8e490fbe38fc3dd87dd1bce133435e8ee91de2402c0ed814b016a09540338a4522ba290414484d5033e28fa12ac337062a06cc442888322ba0c841838a408467231c4648a43004306cc010414f8172056c0ba8315157a133419b827d091a392479887db0fba03846f38f151dde06440a5814f029a138455e810d01b6009c190867f060e0cfc2f78b651a822e9c69e86d70f3a0d9c1f088c100ae2b420edd1df2415019e19b8c2b00ce3972010c0211eed05a63068337123202f206dc0ff02d1008623d8020817b183474f83371fb60c8425b823281730c5418481db07be036c55e84cb017216fc26d848d1c921f6c3ee8de71bfe02f44bc884f109a26140bd8ee90d7a402c36e83e907c21e745c58ba306aa0d445cc86010d3615045d540bd817a2f543e78c0b029622fc45e835120ed02e640c8255091a39243ee8dff0172260c27f89788173132c05c87cf158909564c08ac312522b7a0edc315157a133412a83091032076c4c0897d12f2213c42689851c923ba435e87dd0cae379c6ff8e3109aa402c77886dd12f602d40a585c10e86117c85d8a8706de0e044bf82e5167e18040b3835118d9076e18a8abd099a0954184881903b60adc5708ac71c921af43ee8de71bfe402c7788f130dba02d40a586570b820a2426a845f21762b341b78cbd15b50ade18a82b7058e0bac18f83391d6628ea175c31506120bac013831303a6074462e88bc858f0c5415b8e490fba379c1848351155a3ba4778865702960b1a15bc3151032231c464832483b70c5455e84cd04aa1874184881915aa2b4c560920b09b605ec77486bd0fb61f7432b865b1bce37fc8058ef10dba02ec0a5814d0b820d945c586bb0b92076c3fe8c570e8e0adc29c8c6886cb206456988c3118a0d44300833f1592191c3a18b22867f125c19f4325866e0c4e26a831509ce18042eb867f0702144422f430789aa486a175c60b0b563c22163d1911c65095618a83091032095455e82c715c6260c5628adf24163ba43ee87df1bce1eec71f828909aa3bc4565814b124d0b1e18a830910320b1c4c08979130a1fa477487dd0fbe379c3dd8e3f05121354778819f12f50b1e2668315061209f426d848d088a35443ed87dd0fbe379c3dd82c7119e2334563817b0d7a13bc8058ef10b82170c05a80b7017605341448acd080201e41b78b3f0756119c1c687130f390b1e18a827d1aa20a6e3ef828909aa2ac4149c44300f21f0c3dd8e3f05250a660cf81671ca213b2149c165076909f618a85be84b30c244494255862a2aca122c6bd02f61e7211fc30f13a908c6537800713910896881911684173dac57441f58bea0c7c14340c9819227da0f8c02f160907be78a84730049077e81283b70735075600389e2838b246c003887083030b8c582413d945a272474289fc82670c9c4f140fda0b20602075c5f50265026604c8f7a81bf001c4f340dd86de1efc6ff8d808193171c26440c1800e27a2051c0071375026e003895e8127001c4fa407f800e275202ac119023e2eba01dc11d17fd00be00389f08027001c4f94005874e4474254400197de33740ef801319ba000c5f78001000e00140178cc104f6348c01d8d1f0446189c551403b800a004c0178c7f198100be0018001000e004c5f78cdd041625c45508aa3000a347421780ff153d00160098cdd00062fbc0008007000a3134029802f0076347c1118aa30c4e348c2d7826f0ac2026c2a485ed027a309430d8409053500ee017801319ba2fbc5cf80050abe372c02a8d1d005e004c66e80030002001c0028aa3154225c4314842f026a348c01d8a9e80ab) (ReplayFast.packedGroup 6 0x2c7a111c4c710961d0c0a583f7134d082e0a583f71625072e35c801302f60bfc6ee8c3f05ea0a7432b85c10486354a094c6370c6a15942e08241025209a203fc35d0027072c009831b00fd075623d845a8397004c18b8b62833f3b2c57b4013833e001c00989f2833f004c5838013039505de2ef80d3082902e67428b2c80a3095458040139032004c4f6801304fa0ada017c2e7183d004e009830f00fe00ba009c01303aa00be12c8013057e2ba2009c4c5002600bc02880b9000e272c34184a68173004c02880b9005e0c4c5384051805e0144191823280a302e4164802f805e004c049802f0172004c584402f82ee13140288f2f005d014602880b902ee131424692030fb61f747068dff187e17041118b0482ef05dc003832310ce218c308417782ee02e424689e5131605ec16b8bb90296082a0bbc6bd098a014430e810d02ee001c19188ad1c060d2c1838c3f0a62123416f92031cb21f6c344868b1c1a1bd42d282950f06219c43187ea82ef1a6405c86bd098a136c246918d2406195c3ed87dd1c1a37fc61f853113ca2384472917905ae052c24c824f08b62bf425a85c507c2091423484490de219742fa881508361f442fe8afe817305dc1a88355062a0d1435e82ef00a218740098819033e02e40de810d047e278446a88d3149205ec246917902b60b5c7988031029a02741758add00ae039c63582af1b4e2e4a11fc6bd098a08fc16040b980a205dc1aa8315033e004c0d982cb13c2261c573817b1c923ba45dc87df15ae1eec71f828909aa02e456742cb82ee01441aa8315033e1af42628abb047f42540ed87db0b823834111cf550bea190a0cfc315059505de18a801302ee2afc2628fcb147505de18a801302ee27840bd848d1c92088c16b87df02961eec71f823f130e2ee456b8289049e1354567892715cd05de18a86bd098a353411f8abb1e864254736831f0fba195c4ea88b7117641646f39179033e3e540bb8eaa859719dc24c86150d5a0b2c1a940cd819a44445f3431d8ac21912189c48d24061f6c53a8e2516110c262148dd3246a3c12183c82d12aa20d2175c60f0b7a465a15eca6b000e270a12bd03714a9014602885a700a20adc18a80510b7d08fe18a802080a3014411f801713e508fe02881cb862a2af20a7c791091a131426d803902f60b5c04882f7029a072c284405180a2053c003823f13c5053e03980510026024c35e8323098a12349018ed309e61f747068dff1c9a1bd2028c25700a2053c12bc257057a01cc18a89d5062a123433b82d7122a0c4455942d79bc6480a010c02118bd0b265268ecb13c90af612b807313ca05ec262848d1c9224543ee8afd1bce1c1a12bc25700a20af215fc31515590af60a7825784ae004c15e82bf062a27547658a3a8583291c76589de857f0c5455f42bd85de004c12b911716123d0c582425784ae01440a782578026095c262807304ca0c5414d8abe853f0b8c74a429b950e32d455d426595162c2465a8b0484af123435e801304ae01cc48a8265157625dc559829b240509962628819062a070c4c58b09160a111441d81db0c46319a12bc48d05de004c010831d03ba2c24582807313ca1a1448a80a315fa0b741448e5515f500861728c1e8027004c183802084ab001c4f64233800e4abc4dd4013804201fc0108007002627cc18781d5000e4ac44dd4013802600841a282331ed60c72119c0210466004c7448819068a070c347819b000e257c8e782bd00e508ce1878021000e278c0108007002627cc07d83411e2a1a3c0cd8d5d1d121af4013868f000e01cc4f5848d134610bc901837313d21f9c2e080d30f5239bc4e682e903ba0994124824b0f8208e492b826f0d921c12009c021000e004c4f84223a31a2af2028c31506122ab2010c0510e9e00820d6c4c51bd5014640c8051160105ce25c847b01490146583805102e606b44f2848d24061f6c53a822315d20f0418f90371499088e24692030fba37fc6f384c50d1e3bc43028e170296195c25b86f6835b27940b9814f091a480c3ee8de71de2052c0d6420b849e2bf2028c05102e61a3c0d7c677070506b6127848d1ae22bf2028c051041605ca0a7c89315d101460d682ef063a05cc0288b071d122794347819b004e0d0424c8677098a20640bd8e490efa1f743828de70ab21e84778814b049e11742a090af0b3a053c0d781d3039a0b5a0d7c7cb038603f20d6c17305820afc354868f06820eb20b9c013160901460b9823300a205ce1728dd900410146557831513ca0c54583805103ba0c540098b0505d2028e35e817b098e39243ed87dd0f22379c6ff8ef120163c4c36e814b016a195c6614051861e0c54574403986ce111c12240138d3200e405180130d3200e405182ea807300e418381ae807306bc00981af000e1a6401088190072014437489d680a306bc0038c3313c500e690587e70f521f7c3ee8dff098a06bc00383410d32008440c82ef0c0a195c0d6886505c200e41a7817300a219ca0d6c69900420c7203ad17d156100e626281af24161f746ff86050cb2195c35e81db0fce1ea43ef87bb0fb605c4003869900422064431886705c20d3c0288039021a3a3c0e18e5b1c6a39744f580e1029e10c44f383c500f20f4c03a876f075d00e60d78007098a482c3ef87e70f520b841a78051007201ec4f540518296)) (q (ReplayFast.packedGroup 6 0x379c3ed8791091a0b5c0a581ad0cae45e40bd84db000e022c16a829d05ee027c062910f07c2101c122877f052e2e3a052c013091a1af40d684c71c921f746ff86dd0a621f7c71f8de709b61f6c01c82d7029a45e4018817b014a0b7466e8995206a02dc08d816f08d6057435d88ff1d7d029626386bd1c921f746ff86dd0b821f6c3c8848d05ae052c8bc80b5035a195c0bd808b05aa45244c240a383ba0b4c16d814502aa0afc754409783660cd47bb81732085022e24684c702f61af43e7918d1c920b5c8bc86570fb61f740a580b705aa1e446ff829d0dba364417b40798d7a3d2441e80759bce1e4c6ff81ca809701cc025909f014601d403c8097014a30cc04540a5888a131c1728ddb0fbe38fc15b408b812e01e403a80a3088a012c19c909f002633243ed87df0fce1f840b88e3f0e6a203c05281dd091a022c6ae8f1506a2052c0928af7121205ec07990071fea02d408d8111163a37bc19f816b193217942378e110336048c5938f231c85022e02580a300ea01e404b8339213e02940ee8cc90fce1cd43ef87bb0f86111407081090202009c0938af7120e2c9c0bd81ed162203e4125826d047208ec04581e1076e0ef470882f881f312340ee8013213e0cfc13180b50ff603e40a5868105b637448bf4127809601e404b8125a13e2ce2091c1f904de0dfa07cc48b03ba048c3fd806f02962dac8f982da81e707740098339025217d40798d5d1c4e0a1c1a8824903ee39fa079c1dd01c2049409380b500de0cfc1368238814b33243ef8e3f098e0ada04bc075009630cc0518075088a3c643ee8de71bfe029404b80a300ea01e405284c7088a3c643ee8de71bfe02ec57a40a5814601e403a804b0026029416e8c331fde337454b8a89091a111478c87df1c7e1f746f384c7201613bc08d862d02de11c480c40a58146111478c87df1c7e01e403a804b098e02946198288812f077417284c701e602d46f785c10dba1b6404b8ea281e7131c0c8818b0962052c0c78e6c8177402c35e86dd016a346a058c17b20161af436e830305ed029605184451e321f746ff8de70fb61e4403a84c702f6402c7788f130d7a1b7405a814b0acd01e603a8d9d009501d602580a300ea02942638cc90fbe38fc650833900262a1c1728aad247a060c423926f054a0a9c45d8078814b012c3a78aba80f32cd412982510a4e079433f82db02aa3a9203ac0a319921f7c71f87bb0fba37fc6f387db00961d3c222909f098e2af449486bd20163bc478986dd016a02ec05b814b0b82170c0a68079156624f426a807480f3123426d84c70072233456a893d159a100403c836f167e0eac233838d0e260912051c04b213e02c461980a501e60b940ee899701462622079c04b016202946198989009603cc052909f01f22652052c3391eee410c61581b308f612e472e80110149063e32b82da81f339243ef848d12de265c42e8915131a24f44c740b180960ce4058897681e70ce411f40b1864a317a04bc65702960b6a025c073016209542638e490cfa1f743ef8de71c7e03cc111928f00962cec6508af902f62a6c17281dd1daa0d4c0a5850f0a2a1484119404b844602c494780f30cfa095419a809700960b940ee8ed507b60d4c0a5850f0a2a148407c818f17aa2bb20c7c14b1c921f746f387db1c1a131c35f817b0f8e3d4c73c818d0bea2c5405a8109067e0a1c12481552151012e2638e490fbe38fc650928f1512131c72487df1c7e32843ed8e0d0d7e1f1c7a988a5114e2a442fa8109050a0a1c124856309ae107c14984bd151a012c15640979c921f746f3867d012e0b940ee8ed506a6052c28785150a4203e40c78bd51681063e0bd8e791635025e72487df1c7e131c04b827d1539025e0bd8a97021a39243ee8de70026131c03b828d031e2f740a583f7012d088e079822304b239243ef8e3f04aa131c59d8ca11535088e12c8255098e0a6a079c0b10cfa004c07989990162088c009867d01e6095419a84c722aa0a52122c4cd0489076e26281da86ab10946064353802642aa1a8c01322c90d3e0098f16869b176c83842df8bb641ca0c0c2df03010d2e0868410868b133c1f7433f8026470a06ac01301a90c96009882e8647004c91c431b800e456a106c68d04190c5e0098e7a862b11fc410431380264012188c01324e50c3e0098e5e85ab004c16a42db80260b6a169c01305a50b4600982d0860f0fe439740718a4a01c2071c013173d015e071805685ff004c74142f58a1a0f52175c01308c50b6600982d8859711f44a742c9813a36fa0f6c4431b65055e0f6835681e70cd48218f7701e612e423d815705ba1162111c255066a004c1648223105e2662111cc5f044626e2164c255066a004c164882f12ed0b262638c5f05290ad615a82b3056209848d28262816302c422282c18026347215bcb3919422a62144ca8904fb328457a40b180fe266403f8335098e004c13e8289056e0cd471082a51aaa47ec1238013247a060c27482e70cee011415f828504fe15840588d86857f04240138f94808b004c0f382db008a0982144c33500fe131c15f8289132d0afe00982b7a13a0a564ca8cb512dd0a2633b89891c921f746ff8de709fe3bc4188898e84fb01fc4bb42538da2094a12cc013066a427212ac335047f004c902407f866a06cc03f4223844625d2119ce7901f2) (ReplayFast.packedGroup 6 0x241c05e4127831e031672487dd1bfe379c3ed879114ea05ec02b848b07be1af4774917905ae1964018814d024e031479a412780ae122c16b814b1dd2195c263893d07be005c2758127053a293c3a1895905ca0b52083c1ad00ae05cc4c487e90fbe38fc3dd87dd1bce135426381ed15d6041c03941ed8fd21f6c53a8f3501c2056c3ef8e3f0fba379c2458dd10296438c0b580b50f9906b600b8a4b02e7015c24581731e9a1f743ef8de70f7638fc0d6807303da2c449138dd083db13542638107820e3bba0d6c17300ae122c7a687db14ea1f746ff8de70f2205ec1ef86bd20163ba416b80310cb23cd40a680c5818a0bdc151878f0e52327a0b9c01702e6296a083c43f0ada041c245829882e7004c02b848b0d320f7c00b893d1dd20b5c32b814b024e0a7416a82e50b42168c68f412782f61fa43ee8de71bfe1f6c3c886bd0921015e0f6874f15ea07b43a781731672265400b8efd09d624f4093805705ba0b9424489591e9a1f7c71f91da824f1af402b81ad0d7a0f7c02b84891e9a0b5c3ed87dd02961e446f38dff024d015e1ef893312624964246815b22f22db416b8f310062053402b41f59d9629620f6c1ed1676088c0f6c1f503da08cc75941f583ea067c0ba84c70d7237dc119c31f047d06b632b84890359088e0b98ecb15e907b600b8a6503da2a120fac129002e296c0f6c48d05ae14648c641e589e21f6c52c8fd115e90786134826703d2373a01cc33300710756197803883573b2c59e419b89021a44346835303d2077471e824b16ee49920c8c0132311063e00b8a5a831b1f8440787db1c1a3d8c7908956831706f405241779c5e2ce20b9c01714b10576765896c8253005c52541279bf20b52092c43521010006009800081f3074c0e682d281e736ac13440ef8c3e338a025cbc718ce046c605403986160d62010c4990cee05dc65d856909aa0bac16585b90d65005e01c8017186613ac010804b016f070c052c01318e9012e00b80390042004c275804b067639dc07d807102fe03bc123923d02c21b3c14291691f162f6a025c017030600e4010801309d213ac19d8e7701f6091c8fd923d02c24914142911b03f20e646c380cf0699005e010800715d2029401c802102f602dc00b804b0d8239243ef848d0026001c47388e3160a262c33e84d7152a2c0c0398afd05263fd49218afa809700e405b8017014a00840bd867d226a004c3608b03062e135c72487e1101e1234275800711ce238c57e8073087203e407982ed0096052c19140f383ba03ca084c013237503ce1308341049205fc3e080f281f302d492391a481e7092c36085c10bc6384438281230bea15d205bc0a5007200840098007002e0fcc81180b70bba01c433e84d7062e391435b8b090042131c27580071ac203cc471831f020a04040d58e7f03a903ce72487db1c1a00e401084c709d6001c6b086f111c60c7c2fa81ab050a11ec0b08249258502de010848d002e05ec01c8013000e19f437285e715fa02dc33382d902963fd44c540b7804239243ed8e0d000e005c01c8013014a19f43728d791c8a0fcc27484c701f64b0433386b711ce01cc4718b0904ca355c7a98d6103f207d200bc0210026131c26d80071c92005c3ed87dd0d7a45e46ff80b5173a1b7412285c107c20f2c57e84d5080502960108007014a2ba475c84c71c921d2c3ee402b8a8200aa052c021000e2ba472487dd1bfe1f6c24680210026131c00380170d7a45e416b86dd0296093c57e84db013f0f9c1f08b9b0489012e0038a8b10962c12022c6c1061d00e60038aaf004309640258013004200e46b483130bba44d433482c5205207445ed86428073012c0108039008a01c40b48b3c808b123403f83351936004c26380a50c0e03bc12391fb1b2a2ce435b82a50d0a425404f87db0fbe38343e186f10d4217d432b8285057e38240f3804511a20acc8d240a5891a131c4cb8b390d0a425404f87df0f861a8432b8a99098e42543ef8e3f0fb6136c3a18ead16222bdc2358d6f02f61afc3ce8b271c620f3458e402180960cd411f80210072004c2638abd0cfa3b34333914d0dca2aec16c909502961f745568de702f63aac0c6409f85c62a6201cc0392116027a051c65b0cb217ea04fc039013e365419891fb048e028c00982b481473f8401c409f8072012c7eb8331013e2afc1778e490fb6383434286b90de2122c72c87df0f8606540038a8705c6217435186a10a56196419488b9116a2ac43cd8d6f0bf62ad204fc23f157500e60258013066a01c401c8e9f213a183471186790d921b2c48c869524520a0486a8dc30c8500e60258335047e01c430e8039013e2be490587db1c1a0cd400386b91eaa02941728e6d0bea246432b80a31559029690587df0f8612340528fc905c62a22052d20b0fb638347aa8f430fbe196c32c819511b223741948a890f3621742fd8eba813f012c30e8071066a08fc57a8039891a004c0ca84c709b605ec35e81ad1c9245e416b87db0fba1f7c0a687911bce37fc71f80970dba14c4052865901160b7466e8405007240d405b811b02de11ac35d85c90ffa101c3a3910f05460bda01cce490fbe1f0c2468007203a0a5c351877f0f0e1e5c196848d0d7a06b432c84c71c921f746ff86dd0a62136c3ed80391c1a3d5442885a515c9022e00984c70d7a39243ee8dff0dba)))) (q (q (q (ReplayFast.packedGroup 6 0x19c16e80bf017a03740628b2d00e2124c342807700e62954146856f0f7a1a943518b0b1642208c7f987330b9e2c5a062c2e700ce0b7400b84c7091a079434280c481bb264400b815c817b2bd4342898915e201dc00b84c700d202f205fc031003a427c17382dd017e01dc5988017098e01a452e40bf936a02fc4dc401d806224bc17382dd213e257c4f889ed003a01ca06cc48d0926288a00ed03f0039035676b85dd092a359c1a282cc818b007403940bf936e40747ad40bd803a297a051c8251c5a2e4200ec48b0ade3b44926400f803a003c0e681d1239203642ef826280e33dec0ad9198806320640188071002607fc4c88003157249e4910904d1d5e3092038c9ed0063019c01489f300ce00a4173807113c60b7426280bd10ce218c4f889f5092601dc3a18fcb207e153465a920313ce26ec0a580730fb61f743ef8d6f1c1a1efc3e18e3f13d63d547e486a302de17d405186570aca05642cb873d092e11744f4815106de00c48f8407180ce00a403889f305ce00a44f884c5017a01cc6a88e41194101c619b801303fe3a7c306835d1fb612fc3648919037a121434a81b100e203d408292291b8607a40458efb04d102f6014895e817712f425c83ff04be0ff2048c2c31b3d022e048808b040a1372058c1e31321027e123853f232a46cc06a81fa8123022c5e8820117b1022e5f18205193901be0ea802880cf004c19782471b2a47ec15a405780ae0b74263806700de01a6246815b0e2e129a033c4eb0026000a02bc0131fa600a6014801714b6015c033802902e5015e014801714b6022c0148b3909d6005c02b81bd098e3acc3f4831f0fbe01cc4cb8e3f03220ada02bc02902b6019c0458057098e2ce4759920709161fa418f80e10fbe2c740d580730f8638fc21c806905ba0b94405816f02ee2a640a5807d20321a7c58886810cae125c8ac845b164e12dc7c1846080d300a402b8b1d0fd21f7455e807308721efc48489070116131c0348a9901222c442b6809f017e2c9a04fc1dd00260f3420983091d8617d40378249050e46fc084409183ba2424483801322b20234593823916d60f342c78ec30496384409140698fd21f7c3e187db02e22c74263874323423ef44258b110d0211b432b814b22b20d3c59384b7247d019e57b802980ce00a402b80690026482c3ee8de72016136c3ed86bd03b6027c048406980ce00a40458057002e29dc4d18a7f0052005c045889f1136088c05e8a8280cf005c52580298116015c034802900ce13ac35e8017098e12340ad8e49231a01cc3ed87dd0fbe268c6f38dff1c7e2c6c55980bb0dba196c32c89590b863ab48d08687029d00a603480671c92015c5768069018a3acc18f815b0fbe38fc00b84eb005206f40c889591d5a2622014c073021a3acc3ee87df0f861bbc26380070b8e02c446e88d906561e643cb877f052218e40148aeb22b22bba058c5c70872131c3a18fbd109602c457540c581162bd205fc619050a0a1c1258249021207e474040b18cae125c06e40298e3a171c3ed8a751e6a056c24687df1c7e131c003925f01ca039c05882af052205ac31c802881631ec43c585c708721f6c53a8f3502b61f7c3dd87dd0f7e05d426383cd24be10ac07280e707d602fc157870906ea0a8409f40698026022c02b84c7000e01a47648cdd1676122c9058ee90cb22c7c16b89150f9e1f6c3ee814d052e1e446f38dff157e1e0c87e80b080d3022c0838e490fb61f7c71f8af5018a3acc8d6808b155a056c57a848b002613ac03482dd02de049e037800280d329d479a80e101163acc18f8f150252176c00b8af51c1a004c263835b02aa0a14143824b049201a40938aef1f220e5c2b185270cfe0422034cba109d61454335810912b2158c0fe874305c601a457592531b76052c32882d4821307740fb8108824f29d479a80e11d660c7c7068155050e2be42118a751e6a0384759831f1e2a176c0ba801709d61ae47d0812702ce25646c58dee82cf0b8c5cb41558bea3d5457c412981163acc18f801715ea131c275915512b22be465a8072824f02d40989263172e059c5c341099cfe0b6a083c05715d9022e3a7808b15ee0b9c33b80f90932015c0838615041a375c35683530b0e16441b18775096e11740aa81eb17b6105c7708ed904960bd2083c08b002e292c0458175091a056c7238e491e6203840838af881bb052c06e845c820f1f6c18f801705ce19dc07c849900ae13ac35c8aed11be01cc0c68355155a038c2fa8aef03320a140cd8287037a092c35892ad0abe4a0408481dd0dbe07dc8b482a905a5022e04581ab031e022e045801709d6004c33b82e70c2a000c67d86ad12b2444c66e82091981022e02b808b1d96185c58f408b80ae022c0bd8bb90123005c528408b8cee0b9c35e817b091a392416b87db0fba052c3c88de71bfe0b5414e82f70122022a062c7e90fbe38fc2758017021a06f4759815b063e3ab40c8895880af13ac00b8057021a062a010c01301a62e848e484650bbe383c3a9802103ba191c5fc837924d5015e00b8107018a015c5318917033e05a45a7405780ae031408381291d66049c42c81692359049e3f487db14ea3cd407085db02d2005c26384eb024e1d0c4ac8aad01a6177c084412795f2056c275868515d63bfc6e682e312b1031608380c5024e05ce7658b3d1212) (ReplayFast.packedGroup 6 0x19e0348003037244fa01cc039014600240338017098e01bc1af8077800619f407c84d70632454485e84990bc60da4946406f808a2cec02280030cfa03e418c86d522a21bb42f183d680cf0024034806700de334c4dd406f80ce00e4004831900d2000c0ec89c680cf019c01c80a3001227c417989e31f96130c4f4406780720024034806f00ce272c6698a2a80df00e4051800900ce01bc18f89ff224229d43ed917b14560bcc50d406f863202fa01cc073000601a400483190146019c01c806f00ee131c00b8d611d66292a03bc685098e005c18c8069000601dc8d090ef151101be59b801714ba01bc03bc67d01f207740e08fc506a6036429092251af501be57c80bd153500e603380a300120c64034800303b227d401c89ba80cf427c0044039826644aa004c01300d2000c0ec806f00d201dc0dc8b2f001201bc033806900ee06e404c80970d2e000c59885cb00e900261979047054a47ec3038039048e01dc03481b900de019c00188f5049a3c2c6bd827f2236002424c8677069e115c15c91eb06fa42fc83c406f80de026604c806900ee06e44f6409980ce028c04b809913fa27245169123143102662468099091a480c3ee8dff0fb6027c7e880c913f5027e24692030fba37fc50d8a2909fe27fa04cc9bd016a2712033c06900ee06e404c809f012e019c53d8b4917063dec3af884516922e0c35f8a7b064e2df42b886f523de2dea033c03900d201dc0dc80670132027c04b84cd0006172c1e780da8133019c04f802880cf01a403b81b900ce288451289c3013e27e435e8097144e3dec19380990ebe2874422925c80cf025c033809f80d2034c8e4885f065e02cc82b900f208e079c15382a5013e02e4922911b0ac2006464740db80ea201c53e40b981fe39aa05ac915137d01d657880750eae095a058c31f016100e60348039016a02e405187ab0052000c5a38b7f14f22e047e88f7b064e13343a4882d0eae1e4c0e540b980d203ac001803906b20c7c05a8fd3005202e45a4919b14f502e6014800301b502d64f880690006039c4f6803900060d64051831f016204f201cc03901ea02e405a80dd81ea2cb205ac05714b100e607a80b90006041401c8109165e2bc426686bd016a170436e88350ea2037477841098072041407a800319662aa2082c0f5017200e401440f580d203ae00180e7837234d205cc9ed00060d6418f803913e602c64dd92af13c501be001806e815f039c058406980d202e4051810522a2178c001867101f202bc250831909a619d4083851703ba39a42ce40b981d601a418c80030172041426981b714b2427c0518a5d06b2292c34286bf063e3d2441f87c30cfa44d4083807303ba03d4517410580d20c640018d690209041e7298352820b06f407540b980d20414051909f10322bc405c8b30820b065445980ea81eb124c14f40eb800644fc03440e7903a0d2c5b7843716e903961108bfc80ef000c1b040699032039403b80a300d1039603b89f281c300a44f94077903201da03ccd83030a009418082ab069101de03b81890026025c03c80a3005201dc00185cb03ba038457840b58d7a05ec0ee8013000637bc13180b50486247480586570e920b4c3c891bc81c3038406ec14b01b9038647e84f5053a195c16940dd8d7a05ec0ee82d105b60a7432b8f13123a20b405a879117da0cfa06dcaf100622cc201cc003007101e603c818900ed036616d814505a501e603c80a313da019e03389ba80f306f403c40d58006256a03bc01300ed031619a80bf80060d62051c00303a901de40c800300ee35a40de406793ea019c26289f2812f000c77240779032025c549800300ee273404bc00302c901e60018337033101de406802880cf3f2c4f14031899a01e200ec5d11aae38f4930400385ca00743d58002804f31c43188c7280070b9c03b8a9300ee2cb403b8027003a000c005803100ce405c16e809700e61afc0d9856f09261a8c40d8e0d0f8e1bc40758b20812f01dc0138b3080cf01dc0338af0806301dc01380310006295400e800b00ce025c7428b30812f0b745a58b450d0a15bc24980a30d4501de013803100ce005c1738077012e2a745558a36812f009c018801705ce01dc0338a89145e131c3f78a9a80ef00c4013801700ce01dc00e80030062009c005801700ce131c16e809700e602f465a8a5c817b131c76587430416212a04bc4c715f21a140c9807280ef2bd40fa8b3a80630074001800b004e0b9c03382dd139a278c43489f500e627c406c856f23a2025c4dd4027a13e000e00180670062007403f802905ba004c52a91c70809000e033803100522a4c00e8013066e0d7400180db19ba04bc0138f150642142c0f4911107d901a60148b2e8063007403f89f313da004c16e84c51376049c034401d9032007401882e5152500c6018806705ba00a400b8319037a084c0c34031803a0b944e6401d80620c6400e80d500620074173806705ba02f405f807701ba2bd407080c514b103867bd87591c7e3b8c73140dd817e00c400e84d305ce07fc039828d0ade33ac73485a0817f0b9c4ca8031003a02f418c80bf1d0a058c4b640bf80ce262205ec031213e0b9c59d8031003a02f426980be818b06dc6f240bf80e615bc146807705ce07fc73485a115722f8205ed09f133101c62af808a803b00c4497801d05ce)) (q (ReplayFast.packedGroup 6 0x32fa126c0131a25092e0098d188493004c375424780263452122c01319f1090e0098ca6847f004c651406f802601ba11dc01319ad08e60098d108467004c5f44229802633da111c013196108860098cf48427004c17e420b8026310a103c01317c908160098c248403004c62641fd802633ea014c0290c6507ee0098c70832f065c4f141f58026345a0f7c013199905b6364816c83db004c5f741eb80263372050c013014233720f4c013192e336c1008ca480a7004c660400580a600120a0c14702820b52013c013004e319a0f3c0130bc107960098d1e8387004c3724157842a055c64541ab8c8e01ca0cac62f18cd00ce0198194805b08dc04a4021837e00840e1401d8c8e190c0d5801c800b00b400241bd844a06f42ff402380462fcc69383a51a59008e0118bf1074e34a2011c3a30045078e17d83e5124234120e5c275039507862a08db882b308a40ac41dd80e606e60dc8cef19e2188467240118dca004437341b7839a07440374193844e44420c8c33d002648f40c881b7054e48b470d816703261f8c23c85448207040c26041db81921bf20e9cc951d2632ba0c0c5bb0b5e01ba04dc09b0006262a0a1c439088a2592057c14307e1025e04b8d89015d023e02e808e82b701dc0ad4065839e019200ec1d1003905560e9864f016503360ff80cc822f04a40aa4113830224ea02dc55f0639002e0058c0f1872044c668405580b6015a01dc94118c630d408a8bc4806300c45fd811700aa2ef2018c031007506ee00181ba83b304a4059858b0c810196053806500490756073830480ab2da402a401d8ab200720e0cb01002e27920dcc1b90c5218bc6a341b99a7a188c69f41a9873a02520cfc0c50e0904661d0852d0f4900265048a07140228140048a02822f04640898bb28063045c018403b980a048401d4195a05a3522076c00303850146001805080cf019c4ce80e9887a01ca033c43b0872267a02cc00713d5011e30e8439085e019c32f842f16a500c65b48c05021e3052010c021002e011a010c02100e600c42fa8e010bf227aa018c00313ca00c4023c003038100c601080730062016435c80fb039a03a4217804724a21f6c70686f5063e0b7c4f540e9804201cc07680fb07be034c08681951a7e31446178ce5026a0b243aa877101d234e2076c0fb01a6339409a828b011a273202cc02100e603ec086819507be034c07680590026067a076c28b02e6274a074c6d311423312018cd6b0062000c0dc89f280b3305c6788c41018e0274391872d01da03a420480590c36158465b416382661aaa018c01302c63022017c105035100a601880290c5a00ba0e5c273029907066b58050808f011c0208134837b005c02841b9800e005c5b040e185860ac40a440458d1a1a4407080b50dd50046008804480f301e402240bb817601120dbd0470089003e00780448043008402240f381e601120a8c151008906ce1cc804483630cfc022413f827e011209ec13d008906b674b8044835737cc022419f993201120cdcd63008904a6094804483333b0c0224193a0f201120c8d219008903be0778044831f44d402240b5816a01120c6c5d30089062e2e880448313097c022418783ce01120c2c25d008905ee12d804482ef092c0224175849201120b9c1dd008905c62e6804482df177c022416b84d201120b4c5d90089059e0f4804482cb098402240cb81960112067c0cf0089058e2f3804480231b0c370801081a7034c022415582aa0112008c5e30021057694f802482b704cc35841598abe2d9a00ec5bb01650046008801c80f3004403c415580220782081c0110205048e008812281fb004407e4151802207ba0a7c01105f1053600882ac8297004477040d1802203420a2c01111ed04fe0088ed8827b004473a4133802238f2094c0111b85049e00887c08213004433d410580223caa07cc0111bd103d600883d081df00448b440eb80221b7a073c011030903860088ede81bb004433240db802239fa06ac01105fd03260088e10818b004471c40bf8022360a05ec0110ffd02e60088d84816b00446ab40b38022149a012c011004902c694d808a8147299c00389be813f0e742ce40998966273204bc099012e027c213843116e9027e10380998f9202642178433135502663e489a9088a2dc204bcb79061a10ec5b9407f8bba011203bc0770006238a03bc00710c901d68e4804480df098c0224057802207447f6402387422fd2008c0110007000c022401f848e011200cc267008900460088023003e006447380070e19011640c8ab713aa005c0038aaf14763acc02b8045157e44a4363840e80af001c02b8aae805300a4017406996aa001c5094067800e284201cd11519e235143188d3e806300c466f8ce70c4233a2018c0310c561894676403181de3382017cbd70c5218bc6a140298c4e18c469d400b8016044408c8c1c8017311c08f8c0080131ae426c400380d2002400580f500522cbc01c802900d200c411f802f063e028c06a84cd01ea000c03a8b30806300a406e806901ea028c014803901aa01fc2e5800300ce00c457840678052035407a8b30807300e4014c06900fe00a403480090016028c070402980d2002400580a30052004c00180b106b100e607a89ec8013002403b800900ce00e459680a30012019c01c8319213e0314598847514a9) (ReplayFast.packedGroup 6 0x5cc0ad91ab0226002a04bcbc3127e047460340798342068c0d280bc80cf097c15a405b8136019c0748073000e050c034405993e6001c111401b82ee006a029c059053d00b631d80f8804f059c0b4806e801f05ac0b285b500ea164c0074005816602fc146400382ca000c00d806f02de05a439f8004801f093c0684005801e02dc24e814b05d2026477d80b10439000e00d816500de009c0b48003000a037c183802d039e07ac0f780530486092c0f9812b040100b6013801b00de05a4001800502ca0c1c06f80b503ce04c413440058b22162424f80dd039e08f40f4808d0131000e0138003000a016c016807880b70594037805b2106182404c8265011500b60f8802700060e2419d802d02ca01bc0968131024e4a9203cc1650196033c0378169003602cc05f80790146025c0ea82ab0049025e0378081024e471203cc01b04fa02ca002c1650196033c0378169021a1624066812d0262028c2ca8005210a46c418f8078800720640b2806f004e043404b80df0b12033409681310146165400286450c1a000a002c1ff0b2a19140938bf71a62313c65480051a5d03362c480a320ce02342ca821104f61912051c0990532033204bc1f10146000c0f880a300de05941ce8307004e057404b863b04d1025e3228097222604e413b812482bb01bc0b2839d060e04c412541278c7609e4108412585262fda051c06f004e05a40b7801b02ca18340bc82c702da028c129812d254a0a0c02d80b2814708c415e825b014604942618429079a1f743df819881bb03740b140b580de18ec2bd85930a7a038c00d80dd01f204cc0598483012e1264940409785060a0407d8296804f20640b280d30196009c2998000804f01bc00d816501a64ab401380728037060400d82830a26147c28d806f025201cc04b91130071025e037851f0a36144c09488190001006e037801b0b6206040b28127012e084413b8700812f144c28f8165012e03fc096806f0a3604a403980b5027a057c017401b812e060428f8165003605748e280ee82bb025c0e98073003601bc2d981810a36147c289850d02ca026440c815d0b3a457c09e80ef008e44045fd8ce5042a32b20aec1810071006e037851b0a3e144c00a800d02e201cc00d80e702ba368c09e84e309ca011c5d4415d812e01bc2d981811e72059403783fb02e201cc2678047058100be0238c80803701bc0b2851f02e2025c039800d003606040ca84b907f600bc0ae8297044a0a1407f84cf051d057e27d849b23690576006801502be0574000419580de16c42d98195052e13a4827419580de05940b8809703020a1409680ff01f6089403984fd032a0a3e0238d2e805f147c0938131050a00bc14b415d81f606d40ae402d84a600b20e9c17100dd06560698164812f01bc2d88165012e065424a84e3099e0a3a0cac18d00dd025e037818d00de05c40c08195012e0b020cac16500de05c40008127831a4222016c9bb000e0a6a00ec06f02d602ac0698533003a01cc6408195190900760b580d300de02ac299864304de0074046802c812b04240c7401d8c8601bc0b580ab01a614cc0db826f003a049c016c4ab01310076037816b019e191c00a8095005a007433580d882af055c0e9424f85d24412011c02304e9048e1358122818f314c6188ccb21da47dc063420585820814029820103d6079431883c8808f011c0348425043f0a740038a1c81230b14048410f97be304c0878c3c81cb087c07242178266044a101c47b250907a60f48217049d05760e3815c806733146178c511a1634cc656809d0a76080c01942a582e60a62151c16b236e0592042c08501bd0a861c880de81430284029406780ce0a941518445054d096e15080071381078e0f1825a837b08dc14c4003800606f2010c0030041002600180088227000c08940a38006028a15ec0030579019e0018066808f000c02341c980060722034c00300d108c60018230844b000c11241c58006071215cc0030bfd05fe001817e856f000c73b42b58006408a0dfc003037d0ace0018b088563000c47242af80062382156c00316b10a9e0018b56854b000c5aa42a38006266a150c00314d10a7e0018afe853b000c5ad429b8006293214cc00305d90a5e0018342852b000c58042939a560e8c697429182aa0b4211ec1cf039a0846108823d01310a3615381d4851305bc5fc866b016509fe0db83f900e909f6153821283cf079c13ac3c301bd09a66418c81074231f2107c20f013107c600181f084a7000c1cf41c180060b840e04251800607020cbc003032d037e06f800315f509062c982e902e60902111c003160d01de03b8252807b00f4020816a842f07a4111821704a1099e00189e48497092c0f683a3058109960c289af0505098e137806e816f000c05b40138006004a04cc003013109860018afc84bf001c81f425d8082000212dcd031a120fa417d42599d222cc2009c013122506de00981b68023004c00841818026060201bc013006d045e009811683ab004c0ea41ad802606b2022c0130089003e009800e80eb004c03a41078026041a03cc01300f103ce00980f284af004c6bc417d802605f210ec0130439095600982f08033004c00c419b8026066a129c0130a950666009819881eb004c07a416b802605aa0b2c01302c902e600980b884a3004c646424f8026))) (q (q (ReplayFast.packedGroup 6 0x1140a983f9003e00a411b806500df113422782da80cb043c13f8043052e034c27380c900ba0432022c043026a00fc844808d01560a0a01dc1350022006c04d806504d601bc0a9803f0076034400e86450bd100ee008809b00ca011404c82770022026c135801b03f207dc00881650152032c40c9109007502a609a81cf0166009405482ab017102a614b80c503b5026e024804300f70594136803080cb073c09a8011003602640fc81f7013601940ba8185005208b406d807a80cb04d40e780b302a60a14053806521e2049415481388137004400d81cf03f207dc0b28175003e09b4018822b00f642a406a407b85220b6a036c08d00b5011604d81cf026a004400d809903f207dc059804504d605940a9804900da032c03d864d015d01ee13b826b02ca012409a8153007e033427480a900f6049a057c1cf03f202cc32982d300f708ac08f406d8092004400d81cf0166009406d82a90291011609a80110036073c0fc80b3020201b4327807b0092010c022407b83ee073c0128455029101b608081f9026a004400d81cf016602fc0d680af00da010c11590a905b501b600881350036073c0fc80b3017e02bc08081f700f601b406f8049008b0594136804500b5037e0e780fd00f2037a080c10102ea0a1206fc1cf029a03ec13690f102c901b60e7801102a6041c0ba826d00d901ee0d68135002201ec11682db009a42a401f817502a502be0fb84e9039e04d432a8479090a120418882d3253601341158029028a037c057803e817f0044329864d05a608b4115823b048e08cc126823f04720e9c0eb409b839e04d4008801b063e026c04c81f902a205c405f81ac8137026c0fc809881370c7c0e781350022006c0598151013207dc112801f042602fc155809b02c90546064819e826b151c2a080288153012487880a907b9049e228845305b5011e0e8804681cf09bc10840b981ce02e203fc15f025d01ee32280c6809f2ea45ca862917590086018803701a5004640c801104a2004a008c81902ba0084008807b009e20640b9807f00e6026414581ea80ff004c744807f0125024604280fb0196071c0938083004901fe009805900a2024403f8d0f005700ac0cb407b82e60a9409a40538026088407d807b0c1a082c122840b00a504d604c80b503f900ae19d82b701f605fc0b08150804320640ae80a5037e03ec08781730132060424c81f1016a15cc01082990451008624c847b08f2153c08780a5037e00840ae817301c600ac0568559026a395a0c0c54f021e02940108173013206040c7868f0d2a07c405a80ad0ae608a20c7c04f02e6038c087813b03170574069805a83130b3c15d814883030b141618e3282fb01dc052413581a604d2063c03900e5001e00380c68067001c0194119800e0462004c0070011030e00380c282f3001c2474171800e0ae20b6c00704cd058e07a910903f503d621680f482bf03b4025415d81da0292095c26f011502f60c88196810b03ec095406d820a357405e808500d9056e285850f022d048600f8196800f2064003411f806e05f408090f0802f09cc0374007800e005c0094007800e0a5207ac441043d026e02480f4812f07ec08f80970242026a0acc559013d054e03783f902c9052e0798072828744040d4411f97622f0c04d811f1789025e04b809a815702ac878413b80ba06a201dc03b024d04e662e8213032d04de077807281830394060413582de12ba098c089010602f2023c0c9008d044630780728183030408840cd85421072036c105004a0334036412f80b6026c07d81be821b043447d410b821a042a076c10d01d904b608681ba813704ec04d412b826e026a093c13901350226044809a811b023404d40838106026a069c0d301350496096809a810f021c04d40ff81fe026a07dc0fb0135048e0da809a8103020404d40f781ee026a065c0cb0135033e067809a823b04c404d40f181e2026a03bc12f0135000e03b8002823707440e54115873a168206fc3c701bd04461df80de821f0de406f410786f6037a07cc3b901bd022604480de81e7165406f40ef8b22037a046c08d01bd03a62c280de81cb160406f40dd877a037a068c3bb01bd020e04180de819b0e5406f40c18726037a05bc49f01bd02c6060826081470ab40038a1a8127024c1594091855e001c431407f8562001c4334047839e048a008c4d701220042022c10f008a045408d8c02808b2edc0888bc0802319f40b98775092e026402284d7039a004440c8257031e05641a380731f4e011c6728d0b04123312022c775092e153c26b81cd003a011433e81c300fe05cc03981f1013215bc68680e519d5023e5ed8072806300c402dc1350135011633780450d61007602d808f00860074079405b811e42bc03f899309ae125c05180b7016213e402d8c80816f01fc04680730532026427b80b7039e07140e48439043502de04682990cfa125c00840a389ae023c33e914d020d023e021854f0eea135c24b80a3031602dc04d8189039a038c0488173011e46ac10b800a816f028c03f818b0eea125c2a784d7215e023433e809102b601cc04c81f10ade08a405ac2e303e1028e3ba81cd014602d4041815301dd02d605280b1903203b2051c77509ae073400c80a3010619f46cf817501b5028e3ba80430a9e135c857867d092e0924362809b0122) (ReplayFast.packedGroup 6 0x6bc889803b0026038c007816b0132013402a8287003a069c3bb82188017000403a806502ca0a0c880804103264364071813b003d001603b811d000a002c0898299005e342c61080291a0d00be0038011000242bc0b2826f041d00a6624809d19aa046401a83e51a1a43240269113043249ec141400b800a044c08e8077008e00a4022802f003209bc139816b02420a94030800a805f001c00c8273007a05ac03a90af0a8602b40908175010600946ae8063037a044c6808cfd02f23062014c007023a0064023807700521594857812103e201848898287005e048c0e081bd03c6028c2518068800b07c40028037037a003201bc1fd05c205b2002c173000e00140438081011a011c08e807500ee05ac0b2804d04e605d401c8025007e35740318036800b0474027811d00ee01bc022804b010201d40438235011600642a48004811705ec0d5406f809e08d4113802902f60a0a027c12102c9011e03b811d009e206403a81bf0682011a027c099016a0a64027812300a5013e40c8012808f17dc142828702ee07e4023850f00dd00b62fb804f005a0032005ccb9188a333c67f800b218d001e40c8006802b00540cb4073848201ca029c05300e502160ad8072800b00140cb402d805a01ca001c00300e5003e007807280ff0254039407184fa065a013c02700e501be0ec807280db045c0394065827e01ca031c2ef04490186177817080bf45340cb405d8366065a02bc19b00e501560948072809f0ecc039404d8c7601ca025c60300e501262c98072808b182403940438afe01ca01dc57b00e500e60b480728067162c03940318b0e01ca017c2ef052d001e05280ed000d007628a8477005e0672003c007003a05bc03981eb03ca18c416040158676060c78a814c800f007429e80d3031a05bc03a8073103200e400380311b9604543d9855d0abe013c09780130112037400a8486800f07fc40c801d02de00e403980d30a7a0f7c0978235046e02341178bc90aa215642ae80011e36331c6f6817d0066001c21f8258807300e440c80d3025e08dc00e8075031a083407540398076034c01c816502ea206403a801d02de14f40978013020a010c07d827302b204c2021c0d3007205940ba80750076206404c8013020a13a4097801d0a7a0634099914f04321aa401781df029d00ee04c8039103200740b780d30a7a04bc009808909d203ec042809f02b2157c14381a7204a1aa410c4039803a20640b7825d01a600740bd8819002202ec021803b02de14f401c80b702b2050c097404381e2493a01cc0d300ea14f40c6813301c600440178cc7004a010c01c80e10025010e0c480128073034c071802f007100ee0698819046a04ba01cc075004a1e3409e814120490076069801d080100de6278d31185234bc0618d2a806304cc2ad859a805f0174031805a803f02dc060401d802205aa00ac0fb254a0a1c0d38090801b191403940018002031c3228001800207fc09a80110036003400f90af002a00740e780b3005e00c423f8202806307fc0718dc8805f1944325829905a500860ff81130532055c1034015802a007e0068819000207fc008801f022a05bc010816a803f003400081ff026a007c2cd816f0c85007e068801100e20002006c81900220004006801f005e022c09a8001001a007c008801b04fe04cc24c81ff01a2038c09d402f8022054c0ff826d0316017c0d480d080430574069401f801a04d400081ff0022006c01f80e501de007c0e7813300e60c5402781e0803f42bc000801d8022022a006c0010022010c0064015800200448578070801b026c045400180760264008801b026a007c1408919050e00740108015089a1144017800d1032000401f80e901e6042403987ed037100061448000805f007401d80990022006c09a801f05020a1c010817510320a1c48c828100620afc02b8103005e03dc0b1810e802b00ec04c8011003604d400f828112320a1c00e802102ea00540228dc5006e03e401882bf00ae040c0df803901ed011602682bf00ae040c07b812d0be600bc087803981ea07ea01bc1751c6637140178031809201fa017c2bf00ae03dc88490f100950056008801b026a00ec00f828112320a1c04c801d004205d4006802f002a00fc07c80f308b601cc26b85e9037100566e2801509aa116c23b817f037e3c6c04b810b01a500be00a80da8043010c11b805500de036422a80e30151007601d801f050200a40c28011042204d4322802f003a0a8a00fc01f0076004404c8031004200e40a980d304e200da01cc031004201240088211026a00fc0798039050603ec05390f0807301cc01c81b8806304d40088031215e00740228645054500c602184e9026a004400d815304fe453c0ba8105005e08dc037902500c202cc0a7864b0ca20b4a017c02902de031a010c01102d600e40b2401f8076004404c801f005e054c1388020805f004400f8211026a00bc13880390062012401f80f303b900be108813502ca0a0c02480a7007e43c4079812501fe01cc2f9802e807306141388030803f04d4008804300ca0594138801f007e01b40968c36803f00440328165003e05d403a816b026a006c0b78073007208dc03780ab052e139c064805d01b502ae11b806f09aa010c22d829709ce032402e802501530b440a3902502a9019609a80110036)) (q (ReplayFast.packedGroup 4 0x2e000800909d6002c02e8125019e032c00a81be8017002c02c800924161f7c3e18001000a02f434c80670916048401384ad01321a8c2b28573047a09d40068011011e084413c80708017000402f400990320142000c819000e003c00585150a46146c009807f002200042fa85f7009a04440048017063607d2007c0050032002c108807b019e032c007821100f608f42fb826304de09e412a82a900c2009403580228033001400881e680170014005823d0032023c013816701cd0066002800b001f00040f3400b801e049403a806d008a00ec00088190015003e00781b7009a4a92007c00f02e6010c019801b0165003e0028099001e023c01381670255003e0038099001e001402d80190abe0a0c5e980208033015406b400f800a00ec01880490132003c0e781cd03a2015c952400f80aa003a009c00b0092026409b800500fa07b2007c08f01ad002e005814b03e2044c14c816d1ce2014c049400b8496001608e800500ee003c0b280190362002c022804d03260812007c005023a01d40ba88190026003c0448083026e01e408d800c801f001408e8075010a05dc09981af2226003c02481110132035c0bd80a0801f001408e807502ee00b40908061010a04cc0d7800f24f6035c13981f4801f047403b800500ea02140bb81331032) (ReplayFast.packedGroup 1 0x40c800300a20b0421c8009000213ac0ae4003800e02c2000c0a502da001400484eb0002002c0f880730006061c01581be800707c400081210005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28082 : (runProg 6 (evenMask 217) (s28082,get4 s28082 0) p28082).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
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
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 33] [40] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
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
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h16 h22 h27 h30 h64 h76 h78 h87 h88 h90 h91 h104 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s28082 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3813,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z990,(R Z5149 u78 78),Z990,Z990⟩,⟨(R Z1992 u104 104),Z6891,(R Z1992 u104 104),(R Z1992 u104 104)⟩,Z2815⟩,⟨⟨Z173,Z4190,Z173,Z173⟩,⟨(R (R u87 Z1196 87) u88 88),Z5310,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u107 Z2238 107),(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2999⟩,⟨⟨(R u87 Z340 87),(R (R Z4502 u27 27) u91 91),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1515,(R (R Z5667 u27 27) u91 91),Z1515,Z1515⟩,⟨(R u49 Z2490 49),Z7744,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u109 Z659 109),(R Z4808 u22 22),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u106 Z1774 106),Z5867,(R u106 Z1774 106),(R u106 Z1774 106)⟩,Z2662,Z3546⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1007,(R Z5183 u78 78),Z1007,Z1007⟩,⟨Z2050,(R (R Z7000 u64 64) u128 128),Z2050,Z2050⟩,Z2843⟩,⟨⟨(R u1 Z201 1),Z4248,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1276 u26 26) u27 27),Z5377,(R (R Z1276 u26 26) u27 27),(R (R Z1276 u26 26) u27 27)⟩,⟨(R u45 Z2299 45),(R (R Z7452 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3075 u64 64)⟩,⟨⟨Z372,Z4572,Z372,Z372⟩,⟨Z1575,(R (R Z5688 u27 27) u91 91),Z1575,Z1575⟩,⟨(R u113 Z2518 113),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3359⟩,⟨⟨Z751,Z4868,Z751,Z751⟩,⟨Z1849,(R (R Z6628 u64 64) u128 128),Z1849,Z1849⟩,Z2679,Z3615⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3884,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1041 u88 88),(R Z5214 u22 22),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2067,(R (R (R Z7117 u64 64) u88 88) u128 128),Z2067,Z2067⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R Z268 u22 22),(R Z4337 u22 22),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u90 Z1346 90),(R Z5456 u22 22),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u109 (R Z2328 u105 105) 109),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u109 (R Z2328 u105 105) 109),(R u109 (R Z2328 u105 105) 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u65 Z434 65),Z4644,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u87 Z1618 87),Z5729,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2551 113),(R (R (R Z7842 u64 64) u104 104) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3433⟩,⟨⟨(R Z827 u78 78),(R Z5066 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R Z1885 u104 104),Z6740,(R Z1885 u104 104),(R Z1885 u104 104)⟩,Z2734,Z3670⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4132 u22 22) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1142 u88 88),Z5265,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u43 Z2212 43),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2973⟩,⟨⟨Z300,(R (R Z4473 u27 27) u91 91),Z300,Z300⟩,⟨(R u12 Z1432 12),(R Z5500 u22 22),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7674 u88 88) u104 104),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3189⟩,⟨⟨(R u107 Z556 107),(R Z4758 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1677 u88 88) u128 128),Z5781,(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,(R u113 Z2614 113),Z3488⟩,⟨⟨Z922,(R (R Z5101 u22 22) u78 78),Z922,Z922⟩,⟨Z1953,(R Z6824 u88 88),Z1953,Z1953⟩,Z2777,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z994,(R Z5156 u78 78),Z994,Z994⟩,⟨Z1996,(R (R Z6926 u16 16) u104 104),Z1996,Z1996⟩,(R u87 Z2820 87)⟩,⟨⟨Z180,(R (R Z4206 u27 27) u91 91),Z180,Z180⟩,⟨Z1218,(R (R Z5352 u27 27) u91 91),Z1218,Z1218⟩,⟨(R u43 Z2247 43),(R Z7399 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u87 Z346 87),(R (R Z4508 u27 27) u91 91),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1546 90),(R (R Z5671 u27 27) u91 91),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u49 Z2505 49),(R Z7755 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3321⟩,⟨⟨(R Z665 u78 78),(R (R Z4838 u27 27) u91 91),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1784,(R Z6261 u16 16),Z1784,Z1784⟩,Z2666,Z3553⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1019,(R Z5189 u78 78),Z1019,Z1019⟩,⟨Z2054,(R (R Z7015 u64 64) u128 128),Z2054,Z2054⟩,Z2850⟩,⟨⟨(R u65 Z225 65),Z4274,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1290 90),Z5410,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u45 Z2307 45),(R (R Z7467 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3098⟩,⟨⟨(R Z379 u16 16),Z4592,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1593 u23 23) u27 27),(R (R Z5692 u27 27) u91 91),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u49 Z2523 49),Z7798,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3378⟩,⟨⟨Z772,Z4876,Z772,Z772⟩,⟨Z1858,(R (R (R Z6672 u64 64) u104 104) u128 128),Z1858,Z1858⟩,(R u49 Z2688 49),Z3619⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3942,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1071 87),(R Z5221 u22 22),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z7136 u64 64) u128 128),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z273 u22 22),(R Z4352 u22 22),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u90 Z1350 90),(R Z5473 u22 22),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u45 Z2337 45),(R (R Z7563 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z455 u105 105),Z4697,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5745,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u113 Z2555 113),Z3451⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5071 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1889 u104 104),Z6779,(R Z1889 u104 104),(R Z1889 u104 104)⟩,(R Z2757 u22 22),Z3680⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1147 u88 88),Z5270,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u43 Z2217 43),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u90 Z2979 90)⟩,⟨⟨(R Z321 u23 23),(R (R Z4480 u27 27) u91 91),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u90 Z1454 90),(R (R Z5653 u27 27) u91 91),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7679 u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4764 u78 78),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5792,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2636,Z3496⟩,⟨⟨(R u90 Z927 90),(R (R (R Z5130 u27 27) u78 78) u91 91),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1962,(R Z6848 u30 30),Z1962,Z1962⟩,Z2781,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z999,(R Z5165 u78 78),Z999,Z999⟩,⟨Z2018,(R (R Z6973 u30 30) u88 88),Z2018,Z2018⟩,Z2827⟩,⟨⟨(R Z189 u76 76),Z4220,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1222 u22 22) u23 23),(R (R Z5356 u27 27) u91 91),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z7406,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R u107 Z3033 107)⟩,⟨⟨Z356,(R (R Z4512 u27 27) u91 91),Z356,Z356⟩,⟨(R u90 Z1552 90),(R (R Z5678 u27 27) u91 91),(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u113 Z2509 113),(R (R Z7770 u30 30) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3326⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4844 u27 27) u91 91),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u107 Z1815 107),(R Z6465 u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2671,Z3589⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1029,Z5199,Z1029,Z1029⟩,⟨Z2058,(R (R Z7035 u64 64) u128 128),Z2058,Z2058⟩,Z2859⟩,⟨⟨(R u65 Z239 65),Z4296,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1335 90),(R (R (R Z5445 u22 22) u27 27) u91 91),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u45 Z2311 45),(R (R Z7503 u30 30) u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3102⟩,⟨⟨Z390,Z4609,Z390,Z390⟩,⟨Z1601,(R (R Z5701 u27 27) u91 91),Z1601,Z1601⟩,⟨(R u49 Z2527 49),(R (R Z7811 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3388⟩,⟨⟨Z776,Z4885,Z776,Z776⟩,⟨Z1863,(R Z6715 u16 16),Z1863,Z1863⟩,(R u113 Z2712 113),Z3635⟩⟩,⟨⟨⟨Z87,(R (R Z4001 u27 27) u91 91),Z87,Z87⟩,⟨(R u87 Z1082 87),(R (R Z5250 u27 27) u91 91),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u106 Z2198 106),(R (R (R Z7162 u64 64) u104 104) u128 128),(R u106 Z2198 106),(R u106 Z2198 106)⟩,(R u113 Z2934 113)⟩,⟨⟨Z286,(R Z4364 u22 22),Z286,Z286⟩,⟨(R u90 Z1354 90),(R Z5481 u22 22),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u109 Z2357 109),(R (R Z7646 u88 88) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4708,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1654,Z5757,Z1654,Z1654⟩,Z2575,Z3456⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5081 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1913,(R (R Z6792 u64 64) u128 128),Z1913,Z1913⟩,Z2769,Z3719⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4158 u78 78),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u87 Z1188 87),Z5276,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u43 Z2224 43),(R (R (R Z7364 u16 16) u30 30) u104 104),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u90 Z2985 90)⟩,⟨⟨(R u87 Z329 87),(R (R Z4494 u27 27) u91 91),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1477,(R (R Z5658 u27 27) u91 91),Z1477,Z1477⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7686 u64 64) u88 88) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4789,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1743,Z5818,Z1743,Z1743⟩,Z2647,Z3505⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R (R (R Z5135 u27 27) u78 78) u91 91),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1975,Z6856,Z1975,Z1975⟩,Z2785,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1003,(R Z5170 u78 78),Z1003,Z1003⟩,⟨(R Z2044 u104 104),Z6993,(R Z2044 u104 104),(R Z2044 u104 104)⟩,(R u87 Z2833 87)⟩,⟨⟨(R Z193 u76 76),Z4241,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1226 u23 23),(R (R Z5361 u27 27) u91 91),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u107 (R u106 Z2271 106) 107),(R (R Z7428 u88 88) u104 104),(R u107 (R u106 Z2271 106) 107),(R u107 (R u106 Z2271 106) 107)⟩,Z3052⟩,⟨⟨Z363,Z4556,Z363,Z363⟩,⟨Z1560,(R (R Z5683 u27 27) u91 91),Z1560,Z1560⟩,⟨(R u113 Z2514 113),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3351⟩,⟨⟨(R Z746 u16 16),(R (R Z4848 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1828 107),(R (R Z6565 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2675,Z3609⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1036 u88 88),Z5206,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2063,(R Z7108 u88 88),Z2063,Z2063⟩,(R Z2866 u64 64)⟩,⟨⟨Z256,(R (R (R Z4323 u22 22) u27 27) u91 91),Z256,Z256⟩,⟨(R u90 Z1341 90),(R (R (R Z5450 u22 22) u27 27) u91 91),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u109 Z2317 109),Z7523,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4620,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1608,(R (R Z5705 u27 27) u91 91),Z1608,Z1608⟩,⟨(R u49 Z2531 49),(R (R (R Z7836 u64 64) u104 104) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3415⟩,⟨⟨Z823,Z4902,Z823,Z823⟩,⟨Z1877,(R Z6725 u104 104),Z1877,Z1877⟩,(R u113 Z2719 113),Z3653⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4008,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1127,(R (R Z5255 u27 27) u91 91),Z1127,Z1127⟩,⟨(R u106 (R Z2203 u105 105) 106),(R (R Z7308 u16 16) u88 88),(R u106 (R Z2203 u105 105) 106),(R u106 (R Z2203 u105 105) 106)⟩,Z2947⟩,⟨⟨(R Z295 u78 78),(R (R Z4469 u27 27) u91 91),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u90 Z1358 90),(R Z5489 u22 22),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u109 Z2363 109),(R (R (R Z7654 u30 30) u88 88) u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4724,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R (R Z1673 u88 88) u128 128),Z5767,(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,(R u113 Z2602 113),Z3463⟩,⟨⟨(R Z906 u22 22),(R (R Z5093 u22 22) u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u109 Z1930 109),(R (R Z6805 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2773,Z3756⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4176 u78 78),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u87 Z1192 87),Z5304,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2229 107),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u106 Z2989 106)⟩,⟨⟨Z333,(R (R Z4498 u27 27) u91 91),Z333,Z333⟩,⟨Z1506,(R (R Z5662 u27 27) u91 91),Z1506,Z1506⟩,⟨(R Z2483 u104 104),(R Z7738 u30 30),(R Z2483 u104 104),(R Z2483 u104 104)⟩,Z3250⟩,⟨⟨(R u45 Z627 45),(R Z4802 u22 22),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u106 Z1768 106),Z5843,(R u106 Z1768 106),(R u106 Z1768 106)⟩,Z2652,Z3521⟩,⟨⟨(R u87 Z969 87),(R Z5143 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1988,(R Z6872 u104 104),Z1988,Z1988⟩,Z2795,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3816,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z991,(R Z5150 u78 78),Z991,Z991⟩,⟨(R Z1993 u104 104),Z6893,(R Z1993 u104 104),(R Z1993 u104 104)⟩,(R u87 Z2817 87)⟩,⟨⟨Z174,(R Z4194 u22 22),Z174,Z174⟩,⟨(R (R u87 Z1197 87) u88 88),Z5311,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u107 Z2239 107),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u43 Z3002 43)⟩,⟨⟨(R u87 Z342 87),(R (R Z4503 u27 27) u91 91),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1516,(R (R Z5668 u27 27) u91 91),Z1516,Z1516⟩,⟨(R u49 Z2491 49),(R Z7748 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u109 Z660 109),(R Z4809 u22 22),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u106 Z1775 106),Z5868,(R u106 Z1775 106),(R u106 Z1775 106)⟩,Z2663,Z3547⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1008,(R Z5184 u78 78),Z1008,Z1008⟩,⟨Z2051,(R (R Z7003 u30 30) u104 104),Z2051,Z2051⟩,Z2844⟩,⟨⟨(R u1 Z206 1),Z4252,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1278 u26 26) u27 27),Z5378,(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u45 Z2300 45),(R Z7453 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z375 u16 16),Z4574,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1576,(R (R Z5689 u27 27) u91 91),Z1576,Z1576⟩,⟨(R u113 Z2519 113),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3372⟩,⟨⟨Z752,Z4871,Z752,Z752⟩,⟨Z1850,(R (R Z6649 u64 64) u128 128),Z1850,Z1850⟩,Z2680,Z3616⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1042,(R Z5217 u22 22),Z1042,Z1042⟩,⟨Z2068,(R Z7128 u30 30),Z2068,Z2068⟩,(R (R (R Z2890 u88 88) u104 104) u128 128)⟩,⟨⟨Z269,(R Z4338 u22 22),Z269,Z269⟩,⟨(R u90 Z1347 90),(R Z5459 u22 22),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u45 Z2331 45),(R Z7552 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u65 Z437 65),Z4648,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1621 u91 91),Z5733,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u113 Z2552 113),Z7843,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3434⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R Z5068 u78 78),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R Z1886 u104 104),(R (R Z6767 u16 16) u88 88),(R Z1886 u104 104),(R Z1886 u104 104)⟩,Z2736,Z3672⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4141 u27 27) u78 78) u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1143 u88 88),Z5266,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u43 Z2213 43),(R (R (R Z7337 u16 16) u88 88) u104 104),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u106 Z2975 106)⟩,⟨⟨Z309,(R (R Z4474 u27 27) u91 91),Z309,Z309⟩,⟨(R u12 Z1433 12),(R Z5503 u22 22),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7675 u88 88) u104 104),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3205 u128 128)⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z4759 u78 78),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1678,Z5782,Z1678,Z1678⟩,(R u113 Z2617 113),Z3489⟩,⟨⟨(R u90 Z923 90),(R (R (R Z5127 u27 27) u78 78) u91 91),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1955,(R (R (R Z6828 u64 64) u88 88) u128 128),Z1955,Z1955⟩,Z2778,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3825,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z995,(R Z5157 u78 78),Z995,Z995⟩,⟨Z2006,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2006,Z2006⟩,Z2821⟩,⟨⟨Z183,(R (R Z4207 u27 27) u91 91),Z183,Z183⟩,⟨Z1219,(R (R Z5353 u27 27) u91 91),Z1219,Z1219⟩,⟨(R u43 Z2248 43),Z7401,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u43 Z3016 43)⟩,⟨⟨Z348,(R (R Z4509 u27 27) u91 91),Z348,Z348⟩,⟨Z1547,(R (R Z5675 u27 27) u91 91),Z1547,Z1547⟩,⟨(R u113 Z2506 113),(R (R (R Z7758 u64 64) u104 104) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3322⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4839 u27 27) u91 91),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u43 Z1789 43),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2667,Z3557⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R Z5191 u78 78),Z1023,Z1023⟩,⟨Z2055,(R Z7016 u104 104),Z2055,Z2055⟩,Z2852⟩,⟨⟨(R u65 Z226 65),Z4276,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1299,Z5416,Z1299,Z1299⟩,⟨(R u45 Z2308 45),(R Z7474 u104 104),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3099 u128 128)⟩,⟨⟨Z380,Z4596,Z380,Z380⟩,⟨(R (R Z1594 u23 23) u27 27),(R (R Z5698 u27 27) u91 91),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u49 Z2524 49),(R (R Z7802 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3380⟩,⟨⟨Z773,Z4878,Z773,Z773⟩,⟨Z1859,(R (R Z6685 u64 64) u128 128),Z1859,Z1859⟩,(R u49 Z2693 49),Z3620⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3980 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1072 87),(R (R Z5247 u27 27) u91 91),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7139 u30 30) u104 104),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u113 Z2921 113)⟩,⟨⟨Z276,(R Z4356 u22 22),Z276,Z276⟩,⟨(R u90 Z1351 90),(R Z5477 u22 22),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u45 Z2338 45),(R (R Z7565 u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z459,Z4699,Z459,Z459⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5746,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u113 Z2556 113),Z3452⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5072 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1890,(R Z6781 u88 88),Z1890,Z1890⟩,Z2762,Z3684⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4148 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1185 87),Z5272,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u43 Z2218 43),(R (R Z7353 u16 16) u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u106 (R u90 Z2982 90) 106)⟩,⟨⟨(R Z323 u23 23),(R (R Z4484 u27 27) u91 91),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1457,(R (R Z5654 u27 27) u91 91),Z1457,Z1457⟩,⟨Z2435,(R (R (R Z7681 u64 64) u88 88) u128 128),Z2435,Z2435⟩,Z3209⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4767 u78 78),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5798,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2639,Z3498⟩,⟨⟨Z932,(R (R (R Z5131 u27 27) u78 78) u91 91),Z932,Z932⟩,⟨Z1964,(R (R Z6850 u30 30) u104 104),Z1964,Z1964⟩,Z2782,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3831,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1000,(R Z5167 u78 78),Z1000,Z1000⟩,⟨Z2020,(R Z6974 u88 88),Z2020,Z2020⟩,(R u87 Z2828 87)⟩,⟨⟨Z190,Z4224,Z190,Z190⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R Z5358 u27 27) u91 91),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R (R Z7410 u64 64) u128 128),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,(R u107 Z3037 107)⟩,⟨⟨Z357,Z4520,Z357,Z357⟩,⟨Z1554,(R (R Z5679 u27 27) u91 91),Z1554,Z1554⟩,⟨(R u113 Z2511 113),(R Z7771 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3327⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4845 u27 27) u91 91),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u107 Z1818 107),(R (R (R Z6489 u64 64) u88 88) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2672,Z3591⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1030,Z5200,Z1030,Z1030⟩,⟨Z2059,(R (R Z7056 u16 16) u88 88),Z2059,Z2059⟩,(R Z2861 u64 64)⟩,⟨⟨Z244,Z4308,Z244,Z244⟩,⟨(R u90 Z1336 90),(R (R (R Z5446 u22 22) u27 27) u91 91),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u45 Z2312 45),(R (R Z7506 u88 88) u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3103 u128 128)⟩,⟨⟨(R Z400 u88 88),Z4611,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1602,(R (R Z5702 u27 27) u91 91),Z1602,Z1602⟩,⟨(R u49 Z2528 49),(R (R (R Z7822 u64 64) u104 104) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3395⟩,⟨⟨Z811,Z4894,Z811,Z811⟩,⟨Z1866,(R Z6719 u88 88),Z1866,Z1866⟩,(R u113 Z2713 113),Z3637⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4002 u27 27) u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1083 87),(R (R Z5251 u27 27) u91 91),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u106 Z2199 106),(R (R Z7171 u64 64) u128 128),(R u106 Z2199 106),(R u106 Z2199 106)⟩,(R u113 Z2937 113)⟩,⟨⟨Z289,(R Z4365 u22 22),Z289,Z289⟩,⟨(R u90 Z1355 90),(R Z5483 u22 22),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u109 Z2358 109),(R Z7647 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3153⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z4712,(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1657,Z5761,Z1657,Z1657⟩,(R u49 Z2576 49),Z3458⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5087 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1918 109),(R Z6794 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2770,Z3733⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z4160 u78 78),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u87 Z1189 87),Z5281,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u43 Z2225 43),(R (R Z7365 u16 16) u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u106 Z2986 106)⟩,⟨⟨Z330,(R (R Z4495 u27 27) u91 91),Z330,Z330⟩,⟨(R Z1489 u30 30),(R (R Z5659 u27 27) u91 91),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7704 u30 30) u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3234 u64 64)⟩,⟨⟨Z618,Z4795,Z618,Z618⟩,⟨Z1754,Z5819,Z1754,Z1754⟩,Z2648,Z3506⟩,⟨⟨(R Z959 u23 23),(R (R (R Z5136 u27 27) u78 78) u91 91),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1976,(R Z6857 u104 104),Z1976,Z1976⟩,Z2786,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1004,(R Z5171 u78 78),Z1004,Z1004⟩,⟨(R Z2046 u104 104),Z6994,(R Z2046 u104 104),(R Z2046 u104 104)⟩,Z2834⟩,⟨⟨Z194,Z4242,Z194,Z194⟩,⟨(R Z1227 u22 22),(R (R Z5362 u27 27) u91 91),(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨(R u107 Z2273 107),(R Z7429 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3067⟩,⟨⟨Z365,Z4558,Z365,Z365⟩,⟨(R u90 Z1563 90),(R (R Z5684 u27 27) u91 91),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u113 Z2515 113),(R (R Z7785 u30 30) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3352⟩,⟨⟨(R Z747 u16 16),Z4860,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1833,(R (R Z6577 u30 30) u104 104),Z1833,Z1833⟩,Z2676,Z3612⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1037 u88 88),(R (R (R Z5210 u22 22) u27 27) u91 91),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2064,(R (R Z7109 u30 30) u88 88),Z2064,Z2064⟩,Z2867⟩,⟨⟨Z258,(R (R (R Z4324 u22 22) u27 27) u91 91),Z258,Z258⟩,⟨(R u90 Z1342 90),(R (R (R Z5451 u22 22) u27 27) u91 91),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 Z2325 109),Z7526,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u45 Z3113 45)⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4624,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u87 Z1612 87),(R (R Z5706 u27 27) u91 91),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2532 49),(R Z7837 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3418⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R (R (R Z5061 u27 27) u78 78) u91 91),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1879,(R Z6732 u16 16),Z1879,Z1879⟩,(R u113 Z2720 113),Z3654⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4012,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1128,(R (R Z5256 u27 27) u91 91),Z1128,Z1128⟩,⟨(R u106 (R Z2204 u105 105) 106),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u106 (R Z2204 u105 105) 106),(R u106 (R Z2204 u105 105) 106)⟩,Z2957⟩,⟨⟨(R Z297 u78 78),(R (R Z4470 u27 27) u91 91),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u90 Z1359 90),(R Z5491 u22 22),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7655 u30 30) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4732,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R Z1674 u128 128),Z5769,(R Z1674 u128 128),(R Z1674 u128 128)⟩,(R u113 Z2603 113),Z3464⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R Z5094 u22 22) u78 78),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u109 Z1931 109),(R Z6819 u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2774,Z3758⟩⟩,⟨⟨⟨Z160,(R Z4180 u78 78),Z160,Z160⟩,⟨(R u87 Z1193 87),Z5305,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2230 107),(R (R Z7377 u16 16) u104 104),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u90 Z2990 90)⟩,⟨⟨(R u87 Z334 87),(R (R Z4499 u27 27) u91 91),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1507,(R (R Z5663 u27 27) u91 91),Z1507,Z1507⟩,⟨(R Z2484 u128 128),(R (R (R Z7740 u30 30) u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3255⟩,⟨⟨(R u45 Z628 45),(R Z4804 u22 22),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1770,Z5845,Z1770,Z1770⟩,Z2659,Z3524⟩,⟨⟨(R u87 Z981 87),(R Z5144 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1989,(R (R (R Z6873 u64 64) u104 104) u128 128),Z1989,Z1989⟩,Z2801,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3817,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z992,(R Z5152 u78 78),Z992,Z992⟩,⟨Z1994,(R Z6895 u104 104),Z1994,Z1994⟩,Z2818⟩,⟨⟨Z177,(R Z4196 u22 22),Z177,Z177⟩,⟨(R (R u87 Z1198 87) u88 88),Z5312,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u107 Z2240 107),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u87 Z343 87),(R (R Z4504 u27 27) u91 91),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1517,(R (R Z5669 u27 27) u91 91),Z1517,Z1517⟩,⟨(R u49 Z2492 49),Z7750,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3263⟩,⟨⟨(R u109 Z663 109),(R Z4810 u22 22),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u106 Z1777 106),Z5870,(R u106 Z1777 106),(R u106 Z1777 106)⟩,Z2664,Z3550⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3863,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1017,(R Z5185 u78 78),Z1017,Z1017⟩,⟨Z2052,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2052,Z2052⟩,Z2846⟩,⟨⟨(R u1 Z213 1),(R (R Z4266 u27 27) u91 91),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1286 90),Z5399,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u45 Z2301 45),(R Z7456 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z377 u16 16),Z4576,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1582,(R (R Z5690 u27 27) u91 91),Z1582,Z1582⟩,⟨(R u113 Z2520 113),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3373⟩,⟨⟨Z753,Z4872,Z753,Z753⟩,⟨Z1853,(R Z6657 u104 104),Z1853,Z1853⟩,(R u49 Z2682 49),Z3617⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5218 u22 22),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2069,Z7129,Z2069,Z2069⟩,(R (R (R Z2891 u88 88) u104 104) u128 128)⟩,⟨⟨(R Z270 u22 22),(R Z4340 u22 22),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u90 Z1348 90),(R Z5460 u22 22),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u45 Z2332 45),(R (R (R Z7556 u64 64) u104 104) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u65 Z440 65),Z4656,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1625,Z5743,Z1625,Z1625⟩,⟨(R u113 Z2553 113),(R (R Z7847 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3437⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5069 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1887,(R (R Z6773 u16 16) u104 104),Z1887,Z1887⟩,Z2742,Z3675⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4142 u27 27) u78 78) u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1144 u88 88),Z5267,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u43 Z2214 43),(R (R Z7338 u16 16) u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u90 Z2976 90)⟩,⟨⟨Z315,(R (R Z4475 u27 27) u91 91),Z315,Z315⟩,⟨(R u90 Z1450 90),(R Z5504 u22 22),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R (R Z7677 u64 64) u88 88) u104 104) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u12 Z573 12),(R Z4760 u78 78),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5789,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2628,Z3491⟩,⟨⟨(R u90 Z924 90),(R (R (R Z5128 u27 27) u78 78) u91 91),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1956,(R Z6839 u30 30),Z1956,Z1956⟩,Z2779,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z996,(R Z5158 u78 78),Z996,Z996⟩,⟨Z2008,(R Z6940 u104 104),Z2008,Z2008⟩,(R u87 Z2822 87)⟩,⟨⟨Z186,(R (R Z4208 u27 27) u91 91),Z186,Z186⟩,⟨Z1220,(R (R Z5354 u27 27) u91 91),Z1220,Z1220⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z7402 u30 30),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,(R u107 Z3028 107)⟩,⟨⟨Z353,(R (R Z4510 u27 27) u91 91),Z353,Z353⟩,⟨Z1549,(R (R Z5676 u27 27) u91 91),Z1549,Z1549⟩,⟨(R u113 Z2507 113),(R (R Z7762 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3324⟩,⟨⟨(R Z693 u16 16),(R (R Z4840 u27 27) u91 91),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u43 Z1793 43),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u43 Z1793 43),(R u43 Z1793 43)⟩,Z2669,Z3559⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1024,(R Z5192 u78 78),Z1024,Z1024⟩,⟨Z2056,(R Z7025 u104 104),Z2056,Z2056⟩,Z2853⟩,⟨⟨(R u65 Z227 65),Z4280,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1306 u91 91),(R (R (R Z5443 u22 22) u27 27) u91 91),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u45 Z2309 45),(R (R (R Z7478 u64 64) u104 104) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3100 u128 128)⟩,⟨⟨Z381,Z4604,Z381,Z381⟩,⟨(R (R Z1597 u23 23) u27 27),(R (R Z5699 u27 27) u91 91),(R (R Z1597 u23 23) u27 27),(R (R Z1597 u23 23) u27 27)⟩,⟨(R u49 Z2525 49),(R Z7803 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3382⟩,⟨⟨Z774,Z4879,Z774,Z774⟩,⟨Z1861,(R (R Z6708 u64 64) u128 128),Z1861,Z1861⟩,(R u49 Z2694 49),Z3632⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3990 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R (R Z5248 u27 27) u91 91),Z1076,Z1076⟩,⟨(R u106 Z2195 106),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u106 Z2195 106),(R u106 Z2195 106)⟩,(R u113 Z2924 113)⟩,⟨⟨Z277,(R Z4357 u22 22),Z277,Z277⟩,⟨(R u90 Z1352 90),(R Z5478 u22 22),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u45 Z2339 45),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u12 Z460 12),Z4700,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5747,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2557 113),Z3454⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5076 u27 27) u78 78) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z1892 45),Z6783,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2764,Z3688⟩⟩,⟨⟨⟨Z139,(R Z4152 u78 78),Z139,Z139⟩,⟨(R u87 Z1186 87),Z5273,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2222 43),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2983⟩,⟨⟨(R Z324 u23 23),(R (R Z4488 u27 27) u91 91),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R (R Z1464 u76 76) u91 91),(R (R Z5655 u27 27) u91 91),(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,⟨(R Z2456 u64 64),(R Z7682 u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3210 u128 128)⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4772 u27 27) u91 91),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5799,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2645,Z3500⟩,⟨⟨Z936,(R (R (R Z5133 u27 27) u78 78) u91 91),Z936,Z936⟩,⟨Z1965,(R Z6854 u30 30),Z1965,Z1965⟩,Z2783,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3842,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1001,(R Z5168 u78 78),Z1001,Z1001⟩,⟨Z2021,(R (R Z6976 u88 88) u104 104),Z2021,Z2021⟩,Z2830⟩,⟨⟨(R Z191 u76 76),Z4236,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R Z1224 u22 22) u23 23),(R (R Z5359 u27 27) u91 91),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨(R u107 (R u106 Z2269 106) 107),(R Z7424 u88 88),(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,(R u107 Z3042 107)⟩,⟨⟨Z359,Z4524,Z359,Z359⟩,⟨(R u90 Z1556 90),(R (R Z5680 u27 27) u91 91),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u113 Z2512 113),(R Z7773 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3328⟩,⟨⟨Z724,(R (R Z4846 u27 27) u91 91),Z724,Z724⟩,⟨(R u107 Z1819 107),(R (R (R Z6492 u64 64) u88 88) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2673,Z3595⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1031,Z5204,Z1031,Z1031⟩,⟨Z2060,(R (R Z7062 u16 16) u104 104),Z2060,Z2060⟩,(R Z2864 u64 64)⟩,⟨⟨Z247,(R (R (R Z4321 u22 22) u27 27) u91 91),Z247,Z247⟩,⟨(R u90 Z1337 90),(R (R (R Z5447 u22 22) u27 27) u91 91),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u109 Z2315 109),(R Z7507 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3104 u128 128)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4612,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u87 Z1606 87),(R (R Z5703 u27 27) u91 91),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2529 49),(R Z7833 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3399⟩,⟨⟨Z812,Z4897,Z812,Z812⟩,⟨Z1867,(R Z6722 u30 30),Z1867,Z1867⟩,(R u113 Z2714 113),Z3639⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4003 u27 27) u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1093,(R (R Z5253 u27 27) u91 91),Z1093,Z1093⟩,⟨(R u106 Z2201 106),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u106 Z2201 106),(R u106 Z2201 106)⟩,(R Z2942 u105 105)⟩,⟨⟨Z292,(R Z4367 u22 22),Z292,Z292⟩,⟨(R u90 Z1356 90),(R Z5485 u22 22),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R (R Z7651 u64 64) u88 88) u128 128),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3158⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z4716,(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1663,Z5763,Z1663,Z1663⟩,(R u49 Z2579 49),Z3460⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R u109 Z1924 109),Z6796,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2771,Z3735⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4170 u78 78),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u87 Z1190 87),Z5282,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2227 107),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u90 Z2987 90)⟩,⟨⟨Z331,(R (R Z4496 u27 27) u91 91),Z331,Z331⟩,⟨(R Z1490 u30 30),(R (R Z5660 u27 27) u91 91),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7735 u30 30) u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u45 Z622 45),Z4798,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1755 u42 42),Z5828,(R Z1755 u42 42),(R Z1755 u42 42)⟩,Z2650,Z3517⟩,⟨⟨(R Z960 u27 27),(R (R (R Z5137 u27 27) u78 78) u91 91),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1979,Z6858,Z1979,Z1979⟩,Z2787,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3859,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1005,(R Z5173 u78 78),Z1005,Z1005⟩,⟨(R Z2047 u104 104),(R Z6995 u104 104),(R Z2047 u104 104),(R Z2047 u104 104)⟩,Z2840⟩,⟨⟨(R u1 Z195 1),Z4243,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1254,Z5370,Z1254,Z1254⟩,⟨(R u107 Z2274 107),(R (R (R Z7433 u64 64) u88 88) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z3073 u64 64)⟩,⟨⟨Z366,Z4560,Z366,Z366⟩,⟨(R Z1569 u78 78),(R (R Z5685 u27 27) u91 91),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u113 Z2516 113),(R (R (R (R Z7786 u30 30) u64 64) u104 104) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3353⟩,⟨⟨(R Z748 u16 16),Z4863,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1837,(R (R (R Z6597 u30 30) u64 64) u128 128),Z1837,Z1837⟩,Z2677,Z3613⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1038 u88 88),(R Z5211 u22 22),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2065,(R Z7110 u88 88),Z2065,Z2065⟩,(R (R Z2887 u104 104) u128 128)⟩,⟨⟨Z262,(R Z4326 u22 22),Z262,Z262⟩,⟨(R u90 Z1344 90),(R (R (R Z5452 u22 22) u27 27) u91 91),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u109 Z2326 109),(R (R Z7530 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u1 Z414 1),Z4636,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u87 Z1613 87),(R (R Z5707 u27 27) u91 91),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2549 113),(R (R (R Z7839 u64 64) u104 104) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3420⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R Z5062 u78 78),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1883,(R Z6736 u88 88),Z1883,Z1883⟩,(R u113 Z2726 113),Z3656⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4016,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1131,(R (R Z5257 u27 27) u91 91),Z1131,Z1131⟩,⟨(R u106 (R Z2205 u105 105) 106),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u106 (R Z2205 u105 105) 106),(R u106 (R Z2205 u105 105) 106)⟩,(R (R Z2970 u26 26) u42 42)⟩,⟨⟨(R Z298 u78 78),(R (R Z4471 u27 27) u91 91),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1413,(R Z5493 u22 22),Z1413,Z1413⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R Z4752 u78 78),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R (R Z1675 u88 88) u128 128),Z5770,(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,(R u113 Z2604 113),Z3465⟩,⟨⟨(R u90 Z920 90),(R (R Z5098 u22 22) u78 78),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1939,(R (R Z6820 u30 30) u88 88),Z1939,Z1939⟩,Z2775,Z3759⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4184 u78 78),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u87 Z1194 87),Z5306,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2236 107),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u106 (R u90 Z2991 90) 106)⟩,⟨⟨Z335,(R (R Z4500 u27 27) u91 91),Z335,Z335⟩,⟨Z1513,(R (R Z5664 u27 27) u91 91),Z1513,Z1513⟩,⟨(R (R Z2485 u104 104) u128 128),Z7741,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u45 Z634 45),(R Z4805 u22 22),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u106 Z1771 106),Z5864,(R u106 Z1771 106),(R u106 Z1771 106)⟩,Z2660,Z3525⟩,⟨⟨(R Z986 u91 91),(R Z5146 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R Z1990 u104 104),(R (R Z6877 u64 64) u128 128),(R Z1990 u104 104),(R Z1990 u104 104)⟩,Z2804,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3818,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z993,(R Z5155 u78 78),Z993,Z993⟩,⟨(R Z1995 u104 104),(R (R Z6920 u16 16) u88 88),(R Z1995 u104 104),(R Z1995 u104 104)⟩,Z2819⟩,⟨⟨Z179,(R (R Z4205 u27 27) u91 91),Z179,Z179⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R (R Z5315 u22 22) u27 27) u91 91),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u107 (R Z2241 u105 105) 107),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,(R u43 Z3007 43)⟩,⟨⟨(R u87 Z345 87),(R (R Z4506 u27 27) u91 91),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1518,(R (R Z5670 u27 27) u91 91),Z1518,Z1518⟩,⟨(R u49 Z2495 49),(R (R Z7753 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3317⟩,⟨⟨(R u109 Z664 109),(R Z4812 u22 22),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1780,(R Z6005 u104 104),Z1780,Z1780⟩,Z2665,Z3551⟩⟩,⟨⟨⟨Z35,Z3864,Z35,Z35⟩,⟨Z1018,(R Z5186 u78 78),Z1018,Z1018⟩,⟨Z2053,(R Z7010 u104 104),Z2053,Z2053⟩,Z2847⟩,⟨⟨(R u65 Z221 65),(R (R Z4268 u27 27) u91 91),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1287 90),Z5408,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u45 Z2306 45),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3087⟩,⟨⟨(R Z378 u16 16),Z4584,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1588,(R (R Z5691 u27 27) u91 91),Z1588,Z1588⟩,⟨(R u113 Z2521 113),(R Z7797 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3375⟩,⟨⟨Z756,Z4875,Z756,Z756⟩,⟨Z1856,(R (R (R Z6669 u64 64) u104 104) u128 128),Z1856,Z1856⟩,(R u49 Z2687 49),Z3618⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3926 u27 27) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1070 87),(R Z5219 u22 22),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z7131 u104 104),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R (R (R Z2892 u88 88) u104 104) u128 128)⟩,⟨⟨(R Z271 u22 22),(R Z4350 u22 22),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u90 Z1349 90),(R Z5461 u22 22),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u45 Z2333 45),(R (R Z7560 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u65 Z446 65),Z4696,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1630,Z5744,Z1630,Z1630⟩,⟨(R u113 Z2554 113),(R (R Z7850 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3439⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5070 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1888 u104 104),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z1888 u104 104),(R Z1888 u104 104)⟩,Z2748,Z3677⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4143 u27 27) u78 78) u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1145 u88 88),Z5269,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u43 Z2216 43),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u106 Z2978 106)⟩,⟨⟨Z318,(R (R Z4476 u27 27) u91 91),Z318,Z318⟩,⟨(R u90 Z1452 90),(R Z5507 u22 22),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7678 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u12 Z579 12),(R Z4761 u78 78),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5791,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,Z2633,Z3495⟩,⟨⟨(R u90 Z926 90),(R (R (R Z5129 u27 27) u78 78) u91 91),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1959,(R (R Z6847 u64 64) u128 128),Z1959,Z1959⟩,Z2780,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z998,(R Z5161 u78 78),Z998,Z998⟩,⟨Z2017,(R Z6972 u88 88),Z2017,Z2017⟩,(R u87 Z2823 87)⟩,⟨⟨(R Z188 u76 76),Z4212,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1221,(R (R Z5355 u27 27) u91 91),Z1221,Z1221⟩,⟨(R u43 Z2250 43),(R Z7405 u104 104),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u107 Z3031 107)⟩,⟨⟨Z354,(R (R Z4511 u27 27) u91 91),Z354,Z354⟩,⟨(R u90 Z1550 90),(R (R Z5677 u27 27) u91 91),(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u113 Z2508 113),(R (R Z7765 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3325⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4841 u27 27) u91 91),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u43 Z1801 43),(R (R Z6457 u30 30) u88 88),(R u43 Z1801 43),(R u43 Z1801 43)⟩,Z2670,Z3560⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1025,(R (R Z5196 u27 27) u91 91),Z1025,Z1025⟩,⟨Z2057,(R (R (R Z7026 u64 64) u104 104) u128 128),Z2057,Z2057⟩,Z2856⟩,⟨⟨(R u65 Z232 65),Z4284,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1334 90),(R (R (R Z5444 u22 22) u27 27) u91 91),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u45 Z2310 45),(R Z7502 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3101 u128 128)⟩,⟨⟨Z384,Z4608,Z384,Z384⟩,⟨(R u87 Z1600 87),(R (R Z5700 u27 27) u91 91),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u49 Z2526 49),(R (R (R Z7807 u64 64) u104 104) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3385⟩,⟨⟨Z775,Z4884,Z775,Z775⟩,⟨Z1862,Z6713,Z1862,Z1862⟩,(R u113 Z2708 113),Z3633⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3992 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R (R Z5249 u27 27) u91 91),Z1077,Z1077⟩,⟨(R u106 Z2196 106),(R (R Z7151 u64 64) u128 128),(R u106 Z2196 106),(R u106 Z2196 106)⟩,(R u113 Z2928 113)⟩,⟨⟨Z285,(R Z4359 u22 22),Z285,Z285⟩,⟨(R u90 Z1353 90),(R Z5480 u22 22),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z7644 u88 88),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u12 Z470 12),Z4704,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5752,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u113 Z2558 113),Z3455⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5080 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u45 Z1905 45),Z6788,(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2768,Z3716⟩⟩,⟨⟨⟨Z141,(R Z4156 u78 78),Z141,Z141⟩,⟨(R u87 Z1187 87),Z5275,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2223 43),(R (R Z7362 u16 16) u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u106 Z2984 106)⟩,⟨⟨Z328,(R (R Z4493 u27 27) u91 91),Z328,Z328⟩,⟨Z1466,(R (R Z5656 u27 27) u91 91),Z1466,Z1466⟩,⟨(R Z2457 u16 16),(R (R (R Z7684 u64 64) u88 88) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3211⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4787 u27 27) u91 91),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1731,Z5807,Z1731,Z1731⟩,Z2646,Z3501⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R (R (R Z5134 u27 27) u78 78) u91 91),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1967,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1967,Z1967⟩,Z2784,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3847,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1002,(R Z5169 u78 78),Z1002,Z1002⟩,⟨(R Z2043 u104 104),(R (R (R Z6981 u64 64) u88 88) u128 128),(R Z2043 u104 104),(R Z2043 u104 104)⟩,(R u87 Z2831 87)⟩,⟨⟨(R Z192 u76 76),Z4240,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R (R Z1225 u22 22) u23 23),(R (R Z5360 u27 27) u91 91),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨(R u107 (R u106 Z2270 106) 107),(R (R Z7425 u30 30) u88 88),(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,(R Z3047 u91 91)⟩,⟨⟨Z360,Z4548,Z360,Z360⟩,⟨(R u90 Z1558 90),(R (R Z5682 u27 27) u91 91),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u113 Z2513 113),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3339⟩,⟨⟨Z738,(R (R Z4847 u27 27) u91 91),Z738,Z738⟩,⟨(R u107 Z1827 107),(R Z6545 u104 104),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2674,Z3606⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3879,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1035,Z5205,Z1035,Z1035⟩,⟨Z2062,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2062,Z2062⟩,(R Z2865 u64 64)⟩,⟨⟨Z249,(R (R (R Z4322 u22 22) u27 27) u91 91),Z249,Z249⟩,⟨(R u90 Z1338 90),(R (R (R Z5449 u22 22) u27 27) u91 91),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u109 Z2316 109),(R (R (R Z7511 u64 64) u88 88) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3105⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4616,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u87 Z1607 87),(R (R Z5704 u27 27) u91 91),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2530 49),(R Z7834 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3405⟩,⟨⟨Z813,Z4900,Z813,Z813⟩,⟨Z1873,Z6723,Z1873,Z1873⟩,(R u113 Z2718 113),Z3641⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4004 u27 27) u91 91),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1126,(R (R Z5254 u27 27) u91 91),Z1126,Z1126⟩,⟨(R u106 (R Z2202 u105 105) 106),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u106 (R Z2202 u105 105) 106),(R u106 (R Z2202 u105 105) 106)⟩,Z2946⟩,⟨⟨(R Z294 u78 78),(R Z4368 u22 22),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u90 Z1357 90),(R Z5487 u22 22),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z7652 u30 30) u88 88),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3163⟩,⟨⟨Z512,Z4720,Z512,Z512⟩,⟨(R Z1672 u88 88),Z5764,(R Z1672 u88 88),(R Z1672 u88 88)⟩,(R u49 Z2588 49),Z3462⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (R Z5091 u22 22) u78 78),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R u109 Z1925 109),Z6801,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2772,Z3739⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4172 u78 78),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u87 Z1191 87),Z5289,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u107 Z2228 107),(R Z7374 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u106 (R u90 Z2988 90) 106)⟩,⟨⟨(R u87 Z332 87),(R (R Z4497 u27 27) u91 91),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1491 u30 30),(R (R Z5661 u27 27) u91 91),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z7736 u30 30),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u45 Z625 45),(R (R (R Z4801 u22 22) u27 27) u91 91),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1756 u42 42),Z5830,(R Z1756 u42 42),(R Z1756 u42 42)⟩,Z2651,Z3519⟩,⟨⟨(R u87 Z968 87),(R Z5140 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1986,(R (R Z6862 u64 64) u128 128),Z1986,Z1986⟩,Z2793,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3860,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1006,(R Z5174 u78 78),Z1006,Z1006⟩,⟨Z2048,Z6997,Z2048,Z2048⟩,Z2841⟩,⟨⟨(R u1 Z200 1),Z4244,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1275 u26 26) u27 27),Z5375,(R (R Z1275 u26 26) u27 27),(R (R Z1275 u26 26) u27 27)⟩,⟨(R u107 Z2276 107),Z7448,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3074 u64 64)⟩,⟨⟨Z369,Z4570,Z369,Z369⟩,⟨Z1572,(R (R Z5686 u27 27) u91 91),Z1572,Z1572⟩,⟨(R u113 Z2517 113),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3357⟩,⟨⟨(R Z749 u16 16),Z4864,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1847,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1847,Z1847⟩,Z2678,Z3614⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1040 u88 88),(R Z5213 u22 22),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2066,(R (R Z7112 u88 88) u104 104),Z2066,Z2066⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨Z265,(R Z4328 u22 22),Z265,Z265⟩,⟨(R u90 Z1345 90),(R (R (R Z5453 u22 22) u27 27) u91 91),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u109 Z2327 109),(R Z7534 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u45 Z3121 45)⟩,⟨⟨Z429,Z4640,Z429,Z429⟩,⟨Z1614,Z5712,Z1614,Z1614⟩,⟨(R u113 Z2550 113),(R (R (R Z7841 u64 64) u104 104) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3432⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R Z5065 u78 78),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R Z1884 u104 104),(R Z6739 u30 30),(R Z1884 u104 104),(R Z1884 u104 104)⟩,Z2731,Z3668⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4124 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1140,Z5264,Z1140,Z1140⟩,⟨(R u106 (R Z2206 u105 105) 106),(R (R Z7333 u16 16) u88 88),(R u106 (R Z2206 u105 105) 106),(R u106 (R Z2206 u105 105) 106)⟩,(R (R Z2971 u26 26) u42 42)⟩,⟨⟨(R Z299 u78 78),(R (R Z4472 u27 27) u91 91),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u12 Z1430 12),(R Z5499 u22 22),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7673 u88 88) u104 104),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4756 u27 27) u78 78) u91 91),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1676 u88 88) u128 128),Z5779,(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,(R u113 Z2605 113),Z3467⟩,⟨⟨Z921,(R (R Z5099 u22 22) u78 78),Z921,Z921⟩,⟨Z1943,(R Z6821 u88 88),Z1943,Z1943⟩,Z2776,Z3760⟩⟩,⟨⟨⟨Z164,(R Z4188 u78 78),Z164,Z164⟩,⟨(R (R u87 Z1195 87) u88 88),Z5307,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u107 Z2237 107),(R (R Z7383 u16 16) u104 104),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u106 (R u90 Z2992 90) 106)⟩,⟨⟨(R u87 Z336 87),(R (R Z4501 u27 27) u91 91),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1514,(R (R Z5665 u27 27) u91 91),Z1514,Z1514⟩,⟨(R (R Z2486 u104 104) u128 128),Z7743,(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u109 Z657 109),(R Z4806 u22 22),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u106 Z1772 106),Z5866,(R u106 Z1772 106),(R u106 Z1772 106)⟩,Z2661,Z3545⟩,⟨⟨Z989,(R Z5147 u78 78),Z989,Z989⟩,⟨(R Z1991 u104 104),(R Z6889 u88 88),(R Z1991 u104 104),(R Z1991 u104 104)⟩,(R Z2810 u23 23),Z3811⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28082 ok28082)
