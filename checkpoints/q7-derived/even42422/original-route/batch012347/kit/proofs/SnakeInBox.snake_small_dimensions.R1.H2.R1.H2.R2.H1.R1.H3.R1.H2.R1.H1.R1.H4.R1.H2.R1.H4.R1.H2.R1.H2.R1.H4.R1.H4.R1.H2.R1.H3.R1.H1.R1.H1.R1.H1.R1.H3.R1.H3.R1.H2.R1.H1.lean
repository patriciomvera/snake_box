import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private abbrev L (a b c d : Nat) := node (lf a) (lf b) (lf c) (lf d)
private abbrev N := Store4.node
set_option maxRecDepth 524288 in
private def s36844 : Store4 := (N (N (N (N (N (L 5637 213265 5005819820644360 5637) (L 9998687764228108 51211318 51421252 9998687764228108) (L 13578310213 14044563013660 13578310213 13578310213) (L 120483 8953897401511990 120483 120483)) (N (L 9804452357 208191 42014732 9804452357) (L 7663276583 23123212304 7663276583 7663276583) (L 54367883 7471615056047134 54367883 54367883) (L 17074703682760 35694088 17074703682760 17074703682760)) (N (L 9501844199707654 207213 16237689085972 9501844199707654) (L 63793843 23125309464 63793843 63793843) (L 108115 17482160576552 108115 108115) (L 15195230769 58533908 15195230769 15195230769)) (N (L 4974933053048890372 17480959458328 43020324 4974933053048890372) (L 8739121689 8457463871340568 8739121689 8739121689) (L 113363 28504533056 113363 113363) (L 16271069753 29976731696 16271069753 16271069753))) (N (N (L 83595 211229 15964429144072 83595) (L 7824008685366414 12531118139427 32811575406 7824008685366414) (L 8036632798268098 15420836846620 8036632798268098 8036632798268098) (L 61196997 7895893671979072 61196997 61196997)) (N (L 27017945737 214345 25538100236 27017945737) (L 87595 12526286295056 87595 87595) (L 31863445189 8740314044999710 31863445189 31863445189) (L 61707947 15972885909516 61707947 61707947)) (N (L 2285640201 215971 12117486886954 2285640201) (L 15718443541 6414433812757528 15718443541 15718443541) (L 32941386389 66672766 32941386389 32941386389) (L 32408981680 82003 32408981680 32408981680)) (N (L 8139287 28496930844 26350225446 8139287) (L 33604326554 14589757504540 33604326554 33604326554) (L 49757 28508203086 49757 49757) (L 63083 55353400 63083 63083))) (N (N (L 37032581 200999 8174887233413128 37032581) (L 18979 14044585826368 18979 18979) (L 10890808901 14589757509662 10890808901 10890808901) (L 27037223 8953351672225876 27037223 27037223)) (N (L 44899979 212309 22317386766 44899979) (L 31856089741 24465402896 31856089741 31856089741) (L 14918913551 58769448 14918913551 14918913551) (L 16524545476780 29967806478 16524545476780 16524545476780)) (N (L 23794622093 219519 32791128120 23794622093) (L 8470687271 12392631134232 8470687271 8470687271) (L 108231 16520099979340 108231 108231) (L 30722645 16246159497252 30722645 30722645)) (N (L 48049799 16518888349726 26352846896 48049799) (L 50691743 24204306460 50691743 50691743) (L 48671 7893830477048884 48671 48671) (L 13449173917023294 16246167885892 13449173917023294 13449173917023294))) (N (N (L 18619911 202035 32784836616 18619911) (L 15691169481860 17482178690124 15691169481860 15691169481860) (L 31325522569 25811255326 31325522569 31325522569) (L 16270021161 15348101308424 16270021161 16270021161)) (N (L 23257750149 218465 42018836 23257750149) (L 10703754299199504 6767925729979408 10703754299199504 10703754299199504) (L 13040393801 13769684058152 13040393801 13040393801) (L 34288293583 15348104454164 34288293583 34288293583)) (N (L 4938833749578622995 16518884679696 11429459545124 4938833749578622995) (L 16930540709030 33325903896 16930540709030 16930540709030) (L 25473561 30112006196 25473561 25473561) (L 33354359 55397414 33354359 33354359)) (N (L 21515021448 88099 26327681080 21515021448) (L 25953919136 12531118139420 25953919136 25953919136) (L 54885 8953897133076532 54885 54885) (L 205711 16386429344872 205711 205711)))) (N (N (N (L 34323 212243 6905775927597064 34323) (L 10069198377858070 51216448 16386402865232 10069198377858070) (L 5840189336398889988 16518473613340 5840189336398889988 5840189336398889988) (L 117349 7895069038252096 117349 117349)) (N (L 9808650761 220481 22048425996 9808650761) (L 14107824679 13213483677712 14107824679 14107824679) (L 14649955909 7050089782607902 14649955909 14649955909) (L 28628555 14519710525452 28628555 28628555)) (N (L 21378702983 216433 32787982356 21378702983) (L 63792787 13214557419544 63792787 63792787) (L 109267 16521157978152 109267 109267) (L 12955629021876272 29975199786 12955629021876272 12955629021876272)) (N (L 28635900563 17948 43032612 28635900563) (L 16255314457 7895888303269912 16255314457 16255314457) (L 128735 34141699136 128735 128735) (L 6777679273082794040 16795918460976 6777679273082794040 6777679273082794040))) (N (N (L 6836920372497540 210207 11288262494216 6836920372497540) (L 25946308241 17066620905507 25946308241 25946308241) (L 8036632797480068 17070915889180 8036632797480068 8036632797480068) (L 62245541 8459668263321664 62245541 62245541)) (N (L 13764332424324 209227 16236615344140 13764332424324) (L 20492642436106 14175560028176 20492642436106 20492642436106) (L 31863442061 8742238190362654 31863442061 31863442061) (L 28628557 16795909023756 28628557 28628557)) (N (L 10876100105 199555 23664291888 10876100105) (L 24340417173 8455127409114136 24340417173 24340417173) (L 16797136168084 17066634571828 16797136168084 16797136168084) (L 64875251 15346766466084 64875251 64875251)) (N (L 14429715 34142485532 31718955046 14429715) (L 33333 17475986537500 33333 33333) (L 24422941 30120394836 24422941 24422941) (L 66975467 31730751544 66975467 66975467))) (N (N (L 39131781 199979 16373517938696 39131781) (L 84643 16518897262656 84643 84643) (L 14114132549 17475986542622 14114132549 14114132549) (L 61197991 9639002118152 61197991 61197991)) (N (L 72205 221525 19079917582 72205) (L 16241464267916 28491950096 16241464267916 16241464267916) (L 6020685853485730830 12531118139432 6020685853485730830 6020685853485730830) (L 122479 16247764342798 122479 122479)) (N (L 21647137417 26220194851 16381584137284 21647137417) (L 8470154775 15416288133144 8470154775 8470154775) (L 126687 16521173721172 126687 126687) (L 33484564149 15348109172774 33484564149 33484564149)) (N (L 9855475836790792 34344 46178352 9855475836790792) (L 34276212383 34136456220 34276212383 34276212383) (L 114335 7050092735397940 114335 114335) (L 34290392767 55412804 34290392767 34290392767))) (N (N (L 39654023 210231 9776977157132 39654023) (L 10351220159693830 16522790363232 10351220159693830 10351220159693830) (L 31191305352 28495620126 31191305352 31191305352) (L 6489131342348980264 14525346642952 6489131342348980264 6489131342348980264)) (N (L 11839114384516 200035 22050523156 11839114384516) (L 32397157009 8949356815739920 32397157009 32397157009) (L 13040393745 15418957791272 13040393745 13040393745) (L 16524813913294 14525349788692 16524813913294 16524813913294)) (N (L 76309 26212323352 22323153956 76309) (L 8668436843023510 8738114216421400 8668436843023510 8668436843023510) (L 47691 25817546806 47691 47691) (L 33353271 29975158826 33353271 33353271)) (N (L 7616019 24472742947 31972696120 7616019) (L 25953919136 14592710305820 25953919136 25953919136) (L 6381115388755739682 7472305472045110 6381115388755739682 6381115388755739682) (L 209815 60931688 209815 209815)))) (N (N (N (L 75397 206101 11015016163336 75397) (L 21650812559 54101582 62446672 21650812559) (L 27567426181 14595394670620 27567426181 27567426181) (L 27576869 7473131447949376 27576869 27576869)) (N (L 4758337232222555140 204101 12113439383564 4758337232222555140) (L 14105727525 16512031143952 14105727525 14105727525) (L 14654153293 8457464676646942 14654153293 14654153293) (L 62773995 14522126453772 62773995 62773995)) (N (L 27824823943 212339 22053679140 27824823943) (L 13919781 14588952197144 13919781 13919781) (L 109141 47274036 109141 109141) (L 32409246441 58540088 32409246441 32409246441)) (N (L 28635900549 24470383644 12116922753062 28635900549) (L 16255308313 8742237385056280 16255308313 16255308313) (L 108187 33338486856 108187 108187) (L 33484826856 28366630962 33484826856 33484826856))) (N (N (L 9703941 218399 6203875186985992 9703941) (L 30241272465 13218609922102 30241272465 30241272465) (L 54366919 17074673999900 54366919 54366919) (L 8601235784829092 8953348987871296 8601235784829092 8601235784829092)) (N (L 11278859 216397 31712139276 11278859) (L 23801976485 17474107494416 23801976485 23801976485) (L 16247378252940 33331146792 16247378252940 16247378252940) (L 12814822679300172 14519711049742 12814822679300172 12814822679300172)) (N (L 10884489741 213919 16791216646192 10884489741) (L 24340154516 12527360036888 24340154516 24340154516) (L 45591 15417635553334 45591 45591) (L 8813030826419378 14525353983012 8813030826419378 8813030826419378)) (N (L 40185491 42810398 23936918576 40185491) (L 97855 26862440476 97855 97855) (L 59095765 32271032416 59095765 59095765) (L 63093 42552 63093 63093))) (N (N (L 51718789 208171 26342361096 51718789) (L 84517 14045667956808 84517 84517) (L 5912387943877872708 13767022252062 5912387943877872708 5912387943877872708) (L 64868007 15344343197704 64868007 64868007)) (N (L 9431338016052228 210267 37265422 9431338016052228) (L 8737018385 34129116176 8737018385 8737018385) (L 15283559959694 17066620905512 15283559959694 15283559959694) (L 17074804303 58530830 17074804303 17074804303)) (N (L 11014615144584 26210226192 32791128144 11014615144584) (L 5588619561984091158 24467500056 5588619561984091158 5588619561984091158) (L 126615 17074687635568 126615 126615) (L 33484548789 28363497510 33484548789 33484548789)) (N (L 9857679021582344 25812566056 8390122004863024 9857679021582344) (L 34275683999 52465692 34275683999 34275683999) (L 24202299619416 8457467629436980 24202299619416 24202299619416) (L 17556546632894 31999188048 17556546632894 17556546632894))) (N (N (L 43851399 198973 19900934156 43851399) (L 30917873314 10464698314768 30917873314 30917873314) (L 28088907 34132786206 28088907 28088907) (L 33483510501 15971274248200 33483510501 33483510501)) (N (L 14041895736452 209251 23929578516 14041895736452) (L 91699 8738937776406544 91699 91699) (L 10891858449 14045636759592 10891858449 10891858449) (L 123505 28358778900 123505 123505)) (N (L 3898878469 51195928 8315628480913444 3898878469) (L 16255315509 7893826718952472 16255315509 16255315509) (L 42571 28501911606 42571 42571) (L 65400503 58545194 65400503 65400503)) (N (L 41760403 33331146787 61921336 41760403) (L 36419 13218583964700 36419 36419) (L 117443 8950049110786102 117443 117443) (L 201993 16799286225004 201993 201993)))) (N (N (N (L 75399 214297 11291504691208 75399) (L 7821947101064334 58820192 32004693096 7821947101064334) (L 30791801541 15420568410140 30791801541 30791801541) (L 30722597 8950875086690368 30722597 30722597)) (N (L 27017941639 206151 16236615331852 27017941639) (L 7663276553 21244165136 7663276553 7663276553) (L 5984022775292528652 8739489411272734 5984022775292528652 5984022775292528652) (L 65920747 14526153000972 65920747 65920747)) (N (L 14177456430730 203659 12116950016038 14177456430730) (L 14969381 10878088920088 14969381 14969381) (L 6128138514200037396 54089806 6128138514200037396 6128138514200037396) (L 32408983784 31197053032 32408983784 32408983784)) (N (L 14592727393412 26862437916 15965226037286 14592727393412) (L 65896107 12528165338140 65896107 65896107) (L 8811378329097370 30118297676 8811378329097370 8811378329097370) (L 65399016 55403570 65399016 65399016))) (N (N (L 18094597 202021 22315813896 18094597) (L 15414813339792 14594749278262 15414813339792 15414813339792) (L 54365831 12528165343262 54365831 54365831) (L 27577895 7895895551027278 27577895 27577895)) (N (L 40704651 216399 21512101902 40704651) (L 31855040165 16515797671952 31855040165 31855040165) (L 14919441935 52465704 14919441935 14919441935) (L 32408717997 15346492262414 32408717997 32408717997)) (N (L 9575653213215752 211867 46743602 9575653213215752) (L 32796657812 16513104891928 32796657812 32796657812) (L 60999 16519563108424 60999 60999) (L 31779429 28362973220 31779429 31779429)) (N (L 41758355 13426109218846 16791205081136 41758355) (L 17062194719 32241635356 17062194719 17062194719) (L 114271 34154282096 114271 114271) (L 26129806186588 16797532743742 26129806186588 26129806186588))) (N (N (L 3936775 204081 35692552 3936775) (L 10280715586651140 14183643782220 10280715586651140 10280715586651140) (L 5912387943877871624 17065557159966 5912387943877871624 5912387943877871624) (L 16270021223 15346490689544 16270021223 16270021223)) (N (L 9434638162336260 211297 12253580518420 9434638162336260) (L 20899323727888 7190000759236624 20899323727888 20899323727888) (L 10892384841 14592978742312 10892384841 10892384841) (L 32409245391 15346493835284 32409245391 32409245391)) (N (L 12116140824712 13426105548816 61948012 12116140824712) (L 25683650199 27688737816 25683650199 25683650199) (L 31765077 26890768436 31765077 31765077) (L 17075377121460 16246160021542 17075377121460 17075377121460)) (N (L 21649238665 28505319464 31185227826 21649238665) (L 17071665 58769436 17071665 17071665) (L 30257297568 8739492364062772 30257297568 30257297568) (L 199939 108112 199939 199939))) (N (N (L 6977933276680327 207165 13490529011724 6977933276680327) (L 6587436581 7469551592681488 6587436581 6587436581) (L 54368971 8949221255833630 54368971 54368971) (L 8742248285587656 16383591111688 8742248285587656 8742248285587656)) (N (L 4165213703 209257 38826004 4165213703) (L 48065203 8740312165951504 48065203 48065203) (L 15192072777 14183613110312 15192072777 15192072777) (L 15195755089 16247765915668 15195755089 15195755089)) (N (L 11416119813 14044985595928 15964957601828 11416119813) (L 7664849433 7190826466705432 7664849433 7664849433) (L 38427 34139077686 38427 38427) (L 66973367 29976719408 66973367 66973367)) (N (L 79499 47220276 49848382 79499) (L 104131 15417615608860 104131 104131) (L 118467 8950598866604086 118467 118467) (L 203021 62498414 203021 203021))))) (N (N (N (N (L 9733 216337 5779876012365832 9733) (L 81439 50364451 31189946436 81439) (L 11427678725 14182002491420 11427678725 11427678725) (L 124611 7191381591232576 124611 124611)) (N (L 9808646661 209815 11288799365132 9808646661) (L 6587436553 37763088 6587436553 6587436553) (L 8247326714725514 7893827524258846 8247326714725514 8247326714725514) (L 17074703681736 55382024 17074703681736 17074703681736)) (N (L 9505142734590982 197999 38838292 9505142734590982) (L 32662447763 39860248 32662447763 32662447763) (L 43603 16520352668712 43603 43603) (L 15195218481 29973626916 15195218481 15195218481)) (N (L 4974933053049678340 26213891100 26349701156 4974933053049678340) (L 16257413685 8738938850148376 16257413685 16257413685) (L 113355 30115151936 113355 113355) (L 13237654830239832 15972895346736 13237654830239832 13237654830239832))) (N (N (L 99979 212253 42012680 99979) (L 21650813585 12531121548340 21650813585 21650813585) (L 7473132551373956 17070110579740 7473132551373956 7473132551373956) (L 61196965 8458843629594688 61196965 61196965)) (N (L 10464723799172 216393 13487828928524 10464723799172) (L 40008172554 13213483683856 40008172554 40008172554) (L 27567950477 8951420279105566 27567950477 27567950477) (L 8812479994762410 16246153205772 8812479994762410 8812479994762410)) (N (L 6581132813 217465 22858985514 6581132813) (L 13912597 6766277536267288 13912597 13912597) (L 32939281045 12531149073460 32939281045 32939281045) (L 32408457392 108192 32408457392 32408457392)) (N (L 6565383 28505319452 15965226049574 6565383) (L 33601180826 15414394371100 33601180826 33601180826) (L 25475613 30118821966 25475613 25475613) (L 33355379 58499128 33355379 33355379))) (N (N (L 39129733 202023 8315624722817032 39129733) (L 20003 14044996081728 20003 20003) (L 14112034373 15414394376222 14112034373 14112034373) (L 62771943 8953903038656608 62771943 62771943)) (N (L 53288587 214357 12113701527566 53288587) (L 31855037069 25807585296 31855037069 31855037069) (L 6020685853485732934 62971944 6020685853485732934 6020685853485732934) (L 16524545464492 15349981936654 16524545464492 16524545464492)) (N (L 21647138441 221567 81976 21647138441) (L 8470687255 12530070088728 8470687255 8470687255) (L 126675 17069855797324 126675 126675) (L 30714421 16795915315236 30714421 30714421)) (N (L 6414433838244998 17480961031198 15966568226864 6414433838244998) (L 66945727 26888671260 66945727 66945727) (L 115423 8456780434664500 115423 115423) (L 13449173914926142 16247778498628 13449173914926142 13449173914926142))) (N (N (L 10235399 205107 11014211902476 10235399) (L 15692243223684 15421668114516 15692243223684 15692243223684) (L 31191305412 26885001246 31191305412 31191305412) (L 15194165801 14523736024072 15194165801 15194165801)) (N (L 27552717445 220075 6274108103346196 27552717445) (L 25950509713 7049400708787216 25950509713 25950509713) (L 15187877449 14044563013672 15187877449 15187877449) (L 34288291535 14523739169812 34288291535 34288291535)) (N (L 40708755 17480957361168 11429465836580 40708755) (L 16930540709014 34131213336 16930540709014 16930540709014) (L 31765065 32259498036 31765065 31765065) (L 31780407 58543142 31780407 31780407)) (N (L 21515020424 88227 16244131530808 21515020424) (L 50691248 13218315528220 50691248 50691248) (L 58981 7050093003833398 58981 58981) (L 206083 16798746208360 206083 206083)))) (N (N (N (L 4650039322884967428 198933 18826139656 4650039322884967428) (L 10069198377858062 52465699 60870736 10069198377858062) (L 5840189336935760900 17068231524380 5840189336935760900 5840189336935760900) (L 28627557 8739493974675520 28627557 28627557)) (N (L 9808654857 222127 22316862476 9808654857) (L 14103629321 13763241588752 14103629321 14103629321) (L 10354461197 7190827272011806 10354461197 10354461197) (L 28628523 15344344246284 28628523 28628523)) (N (L 27821153927 218023 11429486808100 27821153927) (L 8527149196461202 13764315330584 8527149196461202 8527149196461202) (L 108227 17483234322472 108227 108227) (L 12955629021863984 28366159920 12955629021863984 12955629021863984)) (N (L 24333593221 83484 31181557796 24333593221) (L 8739115545 8740313239693336 8739115545 8739115545) (L 114331 27432884296 114331 114331) (L 13237654827085880 16797529073712 13237654827085880 13237654827085880))) (N (N (L 68101 213279 8174062599686152 68101) (L 30241275537 17066632212532 30241275537 30241275537) (L 101959 17483234322460 101959 101959) (L 64342725 8741143242129472 64342725 64342725)) (N (L 13764334260870 211277 16374054821900 13764334260870) (L 45438603 14587878461456 45438603 45438603) (L 16247378252996 8953344424468510 16247378252996 16247378252996) (L 29678181 16797519636492 29678181 29678181)) (N (L 10884489743 201607 23664304176 10884489743) (L 32930883237 8736602387921944 32930883237 32930883237) (L 16796195850388 17478951435316 16796195850388 16796195850388) (L 65923827 15348108648484 65923827 65923827)) (N (L 8138247 26213896222 31987391526 8138247) (L 33309 20508 33309 33309) (L 47693 32267886676 47693 47693) (L 130811 31999188024 130811 130811))) (N (N (L 43326085 203051 16785836371976 43326085) (L 85667 17480549957667 85667 85667) (L 10890807817 45169694 10890807817 10890807817) (L 64872167 15343269451784 64872167 64872167)) (N (L 3896777227 210263 37253134 3896777227) (L 16241060825228 30102568976 16241060825228 16241060825228) (L 32132404879 13218315528232 32132404879 32132404879) (L 17075330667 16385203297294 17075330667 17075330667)) (N (L 23794621065 26222821411 16793901000772 23794621065) (L 15988452903 17065555587096 15988452903 15988452903) (L 114327 16522784333920 114327 114327) (L 32947153589 28363485222 32947153589 32947153589)) (N (L 9857674860046344 99880 8319478382252080 9857674860046344) (L 50163359 47212572 50163359 50163359) (L 115297 7190830224801844 115297 115297) (L 17557085609182 31193878608 17557085609182 17557085609182))) (N (N (L 43848327 214327 19095624716 43848327) (L 5299825683971458054 17484863044704 5299825683971458054 5299825683971458054) (L 31191304328 30106239006 31191304328 31191304328) (L 33483510503 15349980363784 33483510503 33483510503)) (N (L 14038137640068 202083 6203876797598740 14038137640068) (L 32262677164 7050087903559696 32262677164 32262677164) (L 15187877393 16518473613352 15187877393 15187877393) (L 17487022118094 15349983509524 17487022118094 17487022118094)) (N (L 3898878483 23125313048 12116654317604 3898878483) (L 8739122741 8949220450527256 8739122741 8739122741) (L 63069 26891292726 63069 63069) (L 65400563 15972893773866 65400563 65400563)) (N (L 7616011 26220255286 41016 7616011) (L 50684064 15417347172380 50684064 50684064) (L 118501 7894517940256822 118501 118501) (L 220075 16386966215788 220075 220075)))) (N (N (N (L 83589 208149 10188750858248 83589) (L 25677872791 55617571 64022608 25677872791) (L 30791799493 17069305270300 30791799493 30791799493) (L 28625477 7895343916161088 28625477 28625477)) (N (L 4758337233296296964 206149 23659044876 4758337233296296964) (L 7661177353 17061789054992 7661177353 7661177353) (L 14651005453 8950045889560606 14651005453 14651005453) (L 65919723 15346760174604 65919723 65919723)) (N (L 10877042234502 214387 15964972306468 10877042234502) (L 13919765 15413589063704 13919765 13919765) (L 15726848581 47798326 15726848581 15726848581) (L 32409246385 29980442686 32409246385 32409246385)) (N (L 12389946041476 26220194844 12116929044518 12389946041476) (L 5624718865319612440 23126883356 5624718865319612440 5624718865319612440) (L 128715 34143796296 128715 128715) (L 65400052 15350796683314 65400052 65400052))) (N (N (L 18092549 220447 11425701448712 18092549) (L 30249665177 13426115510326 30249665177 30249665177) (L 60658375 17488066179100 60658375 60658375) (L 118375 8953898743689280 118375 118375)) (N (L 19667467 218445 31980575756 19667467) (L 23801976461 45162512 23801976461 23801976461) (L 8318657665534092 47212584 8318657665534092 8318657665534092) (L 32408721069 28361956366 32408721069 32408721069)) (N (L 10884489737 217469 46219312 10884489737) (L 32796664996 13214557425688 32796664996 32796664996) (L 42567 16517147189302 42567 42567) (L 125557 15349987703844 125557 125557)) (N (L 41759383 51199006 23643320368 41759383) (L 8740695583 27400359964 8740695583 8740695583) (L 59095757 33344778336 59095757 59095757) (L 63085 108088 63085 63085))) (N (N (L 51726981 198961 15961199517704 51726981) (L 10277415441155076 14183106911304 10277415441155076 10277415441155076) (L 5911824443228325896 14041900161054 5911824443228325896 5911824443228325896) (L 60657319 28361953288 60657319 60657319)) (N (L 9434636550935556 212315 31712663566 9434636550935556) (L 15183667753 6415944567515152 15183667753 15183667753) (L 16385086166158 13218583964712 16385086166158 16385086166158) (L 17074802255 28361959444 17074802255 17074802255)) (N (L 12114126772360 51191824 82000 12114126772360) (L 5588619149531696150 25809682456 5588619149531696150 5588619149531696150) (L 16934842764438 17487004499056 16934842764438 16934842764438) (L 32943483573 29974110246 32943483573 32943483573)) (N (L 21649239701 26222821416 31721576496 21649239701) (L 17480567057566 53516316 17480567057566 17480567057566) (L 24202299619408 8738942608244788 24202299619408 24202299619408) (L 8989227831901374 32002333776 8989227831901374 8989227831901374))) (N (N (L 52240007 199997 11428944694284 52240007) (L 30913938566 11840188854288 30913938566 30913938566) (L 28089931 6415946446563358 28089931 28089931) (L 32407669449 15972884860936 32407669449 32407669449)) (N (L 14041896524420 201065 13488899518484 14041896524420) (L 10770135703634962 8950044010512400 10770135703634962 10770135703634962) (L 15192072781 14183076237352 15192072781 15192072781) (L 15195757161 15971277393940 15195757161 15195757161)) (N (L 7121154581 13424765463576 23665336356 7121154581) (L 8739122729 8738251655375896 8739122729 8739122729) (L 63059 30112530486 63059 63059) (L 66973427 14523746509872 66973427 66973427)) (N (L 41760395 33331146819 64022584 41760395) (L 38467 14043220831260 38467 38467) (L 117411 7472855227863094 117411 117411) (L 206089 61974124 206089 206089)))) (N (N (N (L 83591 217369 11428943645704 83591) (L 7824008820896918 63014512 32810002536 7824008820896918) (L 28642216581 17069842143260 28642216581 28642216581) (L 26511909 7473268886903872 26511909 26511909)) (N (L 20573393541 209223 16786373242892 20573393541) (L 14107828777 7047751441333264 14107828777 14107828777) (L 5984585725245949964 8950595645378590 5984585725245949964 5984585725245949964) (L 62772939 15350786721804 62772939 62772939)) (N (L 14177456430726 211321 22322114598 14177456430726) (L 14969365 11840996260888 14969365 14969365) (L 6128983214411523092 55662676 6128983214411523092 6128983214411523092) (L 16593399697584 31730778220 16593399697584 16593399697584)) (N (L 14592728181380 26894700572 16377544470566 14592728181380) (L 25548117146 13765120637980 25548117146 25548117146) (L 113245 32265789516 113245 113245) (L 128635 29980392504 128635 128635))) (N (N (L 9710085 204069 12112896221192 9710085) (L 15418974878872 15419383005238 15418974878872 15418974878872) (L 60657287 13765120643102 60657287 60657287) (L 31252071 8951426721556558 31252071 31252071)) (N (L 44898955 218447 16376747580430 44898955) (L 31855040141 17065553489936 31855040141 31855040141) (L 14918915655 53516328 14918915655 14918915655) (L 32408705709 14522126978062 32408705709 32408705709)) (N (L 9575653213214728 213375 31180509240 9575653213214728) (L 93751 17062862802968 93751 93751) (L 36375 17069318926408 36375 36375) (L 31779413 29973585956 31779413 31779413)) (N (L 48049811 13770109259806 46166064 48049811) (L 21861400079390 33317474332 21861400079390 21861400079390) (L 49759 34156379256 49759 49759) (L 130687 55409726 130687 130687))) (N (N (L 10228231 207153 31174217736 10228231) (L 24338844293 14595960645708 24338844293 24338844293) (L 31325523653 17477874023454 31325523653 31325523653) (L 16267922985 14522125405192 16267922985 16267922985)) (N (L 23257750155 213345 21513662484 23257750155) (L 20905770115624 8456638163871760 20905770115624 20905770115624) (L 13040393805 15417615608872 13040393805 13040393805) (L 34288819943 14522128550932 34288819943 34288819943)) (N (L 7088659 13770105589776 62472302 7088659) (L 33201942195 28494047256 33201942195 33201942195) (L 23374361 27427641396 23374361 23374361) (L 16868812368052 16247770634278 16868812368052 16868812368052)) (N (L 11015690987656 30115938344 32795846706 11015690987656) (L 17068593 62971932 17068593 17068593) (L 30257297568 8740316997789748 30257297568 30257297568) (L 201987 114256 201987 201987))) (N (N (L 70153 197951 21511577612 70153) (L 7661178405 8736188997316624 7661178405 7661178405) (L 61709003 6767927609027614 61709003 61709003) (L 17074703682788 16385201724424 17074703682788 17074703682788)) (N (L 10611335695 199021 13488902670356 10611335695) (L 24609384083 8953892301238288 24609384083 24609384083) (L 13040390673 15420568410152 13040390673 13040390673) (L 15195755057 16383594257428 15195755057 15195755057)) (N (L 11422415381 14594741413912 16239836557348 11422415381) (L 16255315497 7261195211407384 16255315497 16255315497) (L 63003 26893914176 63003 63003) (L 64868023 15349990849584 64868023 64868023)) (N (L 7616021 51210292 31725246526 7616021) (L 100933 17066889341980 100933 100933) (L 118435 8739904949361718 118435 118435) (L 206093 62504558 206093 206093))))) (N (N (N (N (L 9735 220433 6202088480577544 9735) (L 8463855119 50415168 31726819396 8463855119) (L 11428727301 14594320924700 11428727301 11428727301) (L 124579 7261750335934528 124579 124579)) (N (L 5509489161 211265 11288805656588 5509489161) (L 14105727527 12388846811152 14105727527 14105727527) (L 105037 8738252460682270 105037 105037) (L 120427 58527752 120427 120427)) (N (L 21378702987 205711 31177363476 21378702987) (L 48064147 12389920552984 48064147 48064147) (L 58963 17070110579752 58963 58963) (L 15194169905 28363538470 15194169905 15194169905)) (N (L 24333593235 51138588 15964957614116 24333593235) (L 7664325145 8950045084254232 7664325145 7664325145) (L 128733 32262643776 128733 128733) (L 13237654830239800 16246162642992 13237654830239800 13237654830239800))) (N (N (L 83603 215325 5851894024521736 83603) (L 25946308249 13426114986036 25946308249 25946308249) (L 8036082504795268 17482429013020 8036082504795268 8036082504795268) (L 64346853 8740318608402496 64346853 64346853)) (N (L 7047339141565572 218441 26343409676 7047339141565572) (L 40024692258 13763241594896 40024692258 40024692258) (L 31867640517 8459663699918878 31867640517 31867640517) (L 121453 16383592160268 121453 121453)) (N (L 10876100109 219513 44646442 10876100109) (L 30698021 7047752515075096 30698021 30698021) (L 16797136168132 15417367117876 16797136168132 16797136168132) (L 30729779 114336 30729779 30729779)) (N (L 14430743 30115938332 16377544482854 14430743) (L 17205417301146 16513910193180 17205417301146 17205417301146) (L 24422989 33340059726 24422989 24422989) (L 33355371 31193878584 33355371 33355371))) (N (N (L 43324037 207143 23657996296 43324037) (L 22051 14594751899712 22051 22051) (L 9816541705 16513910198302 9816541705 9816541705) (L 64869095 28355640840 64869095 64869095)) (N (L 53302923 217429 12113707819022 53302923) (L 12117892221068 26881331216 12117892221068 12117892221068) (L 6020121941324106766 65073192 6020121941324106766 6020121941324106766) (L 16317982808236 29967818766 16317982808236 16317982808236)) (N (L 23794622089 51138595 49889342 23794622089) (L 15988453943 14041898588184 15988453943 15988453943) (L 108183 17482172660812 108183 108183) (L 6705586425683814452 55396388 6705586425683814452 6705586425683814452)) (N (L 78361 20515 16241447182384 78361) (L 25954184863 27425544220 25954184863 25954184863) (L 114383 8738255413472308 114383 114383) (L 13449173378055230 16795923703876 13449173378055230 13449173378055230))) (N (N (L 18632199 207155 6202226456402956 18632199) (L 10347921624810502 16521179750484 10347921624810502 10347921624810502) (L 27029768328 27421874206 27029768328 27029768328) (L 16267907625 28355620872 16267907625 16267907625)) (N (L 27560059533 221537 11289873106964 27560059533) (L 32397157037 7190138198191120 32397157037 32397157037) (L 10892382737 14182002491432 10892382737 10892382737) (L 8953355324476622 28358766612 8953355324476622 8953355324476622)) (N (L 47000211 26212317208 8174203796737060 47000211) (L 16929599868054 6415945641256984 16929599868054 16929599868054) (L 23368217 33333243956 23368217 23368217) (L 33353331 29975146538 33353331 33353331)) (N (L 79387 88131 51415096 79387) (L 50691232 14042952394780 50691232 50691232) (L 54887 7190830493237302 54887 54887) (L 207763 16798749354088 207763 207763)))) (N (N (N (L 69253 202005 11014210853896 69253) (L 10069198377856014 52528712 16386939738192 10069198377856014) (L 28642218693 17480549957660 28642218693 28642218693) (L 30724709 8950600208781376 30724709 30724709)) (N (L 4757210232804084740 198981 12113433092108 4757210232804084740) (L 7663276581 14038120544272 7663276581 7663276581) (L 14651005509 7261196016713758 14651005509 14651005509) (L 29152843 28361955340 29152843 29152843)) (N (L 27824824975 219505 12116681580580 27824824975) (L 92725 14039194286104 92725 92725) (L 124627 17484844941352 124627 124627) (L 12955629020815408 29976772656 12955629020815408 12955629020815408)) (N (L 28628560517 34332 32792176676 28628560517) (L 16257413673 8741137873420312 16257413673 16257413673) (L 108235 28506630216 108235 108235) (L 13237654558650424 55402544 13237654558650424 13237654558650424))) (N (N (L 3412485 215327 8385168833792008 3412485) (L 30249665183 17068649934900 30249665183 30249665183) (L 20746823 17072526508060 20746823 20746823) (L 64342693 8952249476235328 64342693 64342693)) (N (L 13764334260868 212301 36741132 13764334260868) (L 61692587 15412515328016 61692587 61692587) (L 15145852569740 8953894180286494 15145852569740 15145852569740) (L 29678157 55384076 29678157 29678157)) (N (L 6581131785 211325 15966582919216 6581131785) (L 32930883221 8947708622027800 32930883221 32930883221) (L 45639 13768368099382 45639 45639) (L 64349875 28362960932 64349875 64349875)) (N (L 14433815 23128259614 32792700966 14433815) (L 27165 24441802780 27165 27165) (L 24418845 33341632596 24418845 24418845) (L 128755 32002333752 128755 128755))) (N (N (L 51714693 204075 35680264 51714693) (L 87715 17480559688768 87715 87715) (L 14112033289 12392632707102 14112033289 14112033289) (L 62770887 15343537888264 62770887 62770887)) (N (L 3896777221 213335 26343933966 3896777221) (L 16241464264844 32250060816 16241464264844 16241464264844) (L 32132402831 13768073439272 32132402831 32132402831) (L 17075330663 16795909548046 17075330663 17075330663)) (N (L 23798817421 13420736819216 51462212 23798817421) (L 5586648824694721558 17477872450584 5586648824694721558 5586648824694721558) (L 126663 17072540151904 126663 126663) (L 33484557013 29974097958 33484557013 33484557013)) (N (L 9857679021583380 26219669544 8389847126954032 9857679021583380) (L 66944695 47737884 66944695 66944695) (L 12391577405141072 7472305203609652 12391577405141072 12391577405141072) (L 17557085600958 31730751568 17557085600958 17557085600958))) (N (N (L 52236935 219447 10189287729164 52236935) (L 31052353159 17487010528368 31052353159 31052353159) (L 104011 32253730846 104011 104011) (L 32407670473 14526151952392 32407670473 32407670473)) (N (L 7189451020506244 204131 12114506833940 7189451020506244) (L 32258742416 7190825392963600 32258742416 32258742416) (L 13040392777 17068231524392 13040392777 13040392777) (L 17487022116046 14526155098132 17487022116046 17487022116046)) (N (L 11415071251 23128256536 12116660609060 11415071251) (L 7664855593 6767926803721240 7664855593 7664855593) (L 47643 27428165686 47643 47643) (L 66974455 16797527500842 66974455 66974455)) (N (L 8140307 27431622732 16798721298488 8140307) (L 99907 17066620905500 99907 99907) (L 120549 8457467897872438 120549 120549) (L 222127 16386969361516 222127 222127)))) (N (N (N (L 99973 211225 8384069322156040 99973) (L 25677872783 55617603 8390129521055848 25677872783) (L 28641168005 17481623703580 28641168005 28641168005) (L 28625445 8458293873776704 28625445 28625445)) (N (L 20573393543 209221 13487825776652 20573393543) (L 14107824677 10877015178256 14107824677 14107824677) (L 14649952781 7472852006637598 14649952781 14649952781) (L 62248651 14523468636172 62248651 62248651)) (N (L 7258857692533894 202101 16789606033444 7258857692533894) (L 30698035 17062862796824 30698035 30698035) (L 15725791765 50419776 15725791765 15725791765) (L 32409244337 55394384 32409244337 32409244337)) (N (L 14588969297028 25812566044 8174891259944998 14588969297028) (L 50161323 41434140 50161323 50161323) (L 104091 27702369356 104091 104091) (L 33484826856 28366643250 33484826856 33484826856))) (N (N (L 5511685 198949 8174200038640648 5511685) (L 30249665169 13770115551286 30249665169 30249665169) (L 52792967 41439262 52792967 52792967) (L 29151847 8951425916250184 29151847 29151847)) (N (L 11279883 210255 19901458446 11279883) (L 31856089771 12530067991568 31856089771 31856089771) (L 16247378249868 47737896 16247378249868 16247378249868) (L 31871310509 29972569102 31871310509 31871310509)) (N (L 9575649051678728 219517 23932727346 9575649051678728) (L 32796664980 14588952203288 32796664980 32796664980) (L 48711 17066903007286 48711 48711) (L 31779443 14526159292452 31779443 31779443)) (N (L 40185479 12528863702046 15966568214576 40185479) (L 17062723127 28476198940 17062723127 17062723127) (L 58043085 34150087776 58043085 58043085) (L 60013 114232 60013 60013))) (N (N (L 6907426824589445 201009 16236078473224 6907426824589445) (L 10280715587439138 14595423774792 10280715587439138 10280715587439138) (L 5912387942937561096 15416289706014 5912387942937561096 5912387942937561096) (L 8671741968485542 29972566024 8671741968485542 8671741968485542)) (N (L 9434638162336266 215387 31981100046 9434638162336266) (L 15179469329 6767788291024912 15179469329 15179469329) (L 16385086164110 14043220831272 16385086164110 16385086164110) (L 12885191691914318 29972572180 12885191691914318 12885191691914318)) (N (L 12116140825740 12388846814736 60899432 12116140825740) (L 5588619561984085014 26883428376 5588619561984085014 5588619561984085014) (L 25473621 24474840116 25473621 25473621) (L 17075377129684 15971282112550 17075377129684 17075377129684)) (N (L 20574972553 26894700584 31990012976 20574972553) (L 98881 54041628 98881 98881) (L 24202299617360 8950048842350644 24202299617360 24202299617360) (L 197891 32804497488 197891 197891))) (N (N (L 43855495 203069 12116139466764 43855495) (L 15829951136902 20438855696 15829951136902 15829951136902) (L 20747787 7893690085304350 20747787 20747787) (L 33481411273 16246152157192 33481411273 33481411273)) (N (L 73231 202089 19885223956 73231) (L 10774259140945442 7191375148781584 10774259140945442 10774259140945442) (L 13040392721 14595394670632 13040392721 13040392721) (L 15195757137 15972888006676 15195757137 15195757137)) (N (L 11416121877 13426107645976 8597240898675748 11416121877) (L 8739122713 8949357889481752 8739122713 8739122713) (L 42523 32260022326 42523 42523) (L 64874167 15348380230704 64874167 64874167)) (N (L 81563 47212579 13494539814974 81563) (L 101059 14180660309020 101059 101059) (L 120551 7895067696074806 120551 120551) (L 198925 61980268 198925 198925)))) (N (N (N (L 99975 218393 12116138418184 99975) (L 7824008820896910 65111672 32005741676 7824008820896910) (L 30789700229 17482160576540 30789700229 30789700229) (L 62247653 7895481355115584 62247653 62247653)) (N (L 27015844485 211273 36728844 27015844485) (L 14105727497 7188488930737168 14105727497 14105727497) (L 5984586550283113484 8950870523287582 5984586550283113484 5984586550283113484) (L 62772907 28356681740 62772907 62772907)) (N (L 14177456166022 213369 15965240741926 14177456166022) (L 30700085 21246262296 30700085 30700085) (L 32941386437 58808416 32941386437 32941386437) (L 16593399697584 31733923948 16593399697584 16593399697584)) (N (L 77335 27423184924 16789862903846 77335) (L 33604330666 14039999593500 33604330666 33604330666) (L 25475669 33339535436 25475669 25475669) (L 65147 28371355704 65147 65147))) (N (N (L 18098693 207141 6697143594672136 18098693) (L 15418974878864 17480967322678 15418974878864 15418974878864) (L 8106588688450694 14039999598622 8106588688450694 8106588688450694) (L 29150791 8741145926484052 29150791 29150791)) (N (L 53287563 221519 42015758 53287563) (L 23801973389 17477870353424 23801973389 23801973389) (L 10622897679 54041640 10622897679 10622897679) (L 31869737645 15348102881294 31869737645 31869737645)) (N (L 19499129481 215423 31717382200 19499129481) (L 8470687283 17475181236248 8470687283 8470687283) (L 60951 17481635789896 60951 60951) (L 31779381 15971281588260 31779381 31779381)) (N (L 41758343 14044987168798 13080343903280 41758343) (L 21869721845302 34124353564 21869721845302 21869721845302) (L 48719 6767930561817652 48719 48719) (L 17076903487 58555454 17076903487 17076903487))) (N (N (L 18616839 197939 31711090696 18616839) (L 30783396517 15420594372684 30783396517 30783396517) (L 27030030985 24200636446 27030030985 27030030985) (L 16270021221 15346759126024 16270021221 16270021221)) (N (L 27552717451 215393 16376749153300 27552717451) (L 20905766178832 8738113142679568 20905766178832 20905766178832) (L 15187877453 17066889341992 15187877453 15187877453) (L 32409243343 15347299144724 32409243343 32409243343)) (N (L 13380115 14044983498768 64045172 13380115) (L 33201942183 30104666136 33201942183 33201942183) (L 25473609 27696077876 25473609 25473609) (L 17075373451444 16383598976038 17075373451444 17075373451444)) (N (L 21515021460 32263430184 25522371640 21515021460) (L 21998972989488 65073180 21998972989488 21998972989488) (L 59096224 8952247865622580 59096224 59096224) (L 203659 16248990390376 203659 203659))) (N (N (L 3359904263 201023 16239308101644 3359904263) (L 5513169417 10877012555792 5513169417 5513169417) (L 53843595 7049402587835422 53843595 53843595) (L 16524007557320 16795907975176 16524007557320 16524007557320)) (N (L 10611334667 200045 8317000722974740 10611334667) (L 32662973107 10878086297624 32662973107 32662973107) (L 15187874321 16520084232232 15187874321 15187874321) (L 15195742769 16795911120916 15195742769 15195742769)) (N (L 4973805503337735172 15419375140888 16377276035108 4973805503337735172) (L 16255315481 7472301445513240 16255315481 16255315481) (L 6237280849675981850 27430787136 6237280849675981850 6237280849675981850) (L 8953906156129462 14526162438192 8953906156129462 8953906156129462)) (N (L 7616013 47737891 31993683006 7616013) (L 11428729413 17479207775260 11428729413 11428729413) (L 124651 8741141899952182 124651 124651) (L 197903 64071284 197903 197903))))) (N (N (N (N (L 9739 210195 9638995040264 9739) (L 10069194215795726 50366016 16248963387472 10069194215795726) (L 5840188786643076100 15418957791260 5840188786643076100 5840188786643076100) (L 8530729332999330 7472856570040384 8530729332999330 8530729332999330)) (N (L 9804456457 215361 8596275604768780 9804456457) (L 7661178377 12526286288912 7661178377 7661178377) (L 14651005515 8949358694788126 14651005515 14651005515) (L 29153899 15343538936844 29153899 29153899)) (N (L 27821153931 211313 31982672916 27821153931) (L 63794867 12527360030744 63794867 63794867) (L 42515 17482429013032 42515 42515) (L 12955629021876304 29974151206 12955629021876304 12955629021876304)) (N (L 28628560531 51206172 16239836569636 28628560531) (L 16255314473 7472851201331224 16255314473 16255314473) (L 113307 33336389696 113307 113307) (L 13237654830231608 16247773255728 13237654830231608 13237654830231608))) (N (N (L 99987 220445 6203737748031496 99987) (L 30241275545 14594748753972 30241275545 30241275545) (L 8036632260609156 15421642156060 8036632260609156 8036632260609156) (L 62245573 8951424842508352 62245573 62245573)) (N (L 13763258682500 197963 15961736388620 13763258682500) (L 20492642436106 14038120550416 20492642436106 20492642436106) (L 29715958413 8741138678726686 29715958413 29715958413) (L 29678187 16385202773004 29678187 29678187)) (N (L 6581132809 221561 12255731147824 6581132809) (L 30698005 7892177451498520 30698005 30698005) (L 15146928408724 16516878753844 15146928408724 15146928408724) (L 6669628066400871474 14522132745252 6669628066400871474 6669628066400871474)) (N (L 8138259 32263430172 43556902 8138259) (L 17066525 17063668104220 17066525 17066525) (L 47701 34145369166 47701 47701) (L 66975475 31197024312 66975475 66975475))) (N (N (L 51712645 197931 15961199505416 51712645) (L 26147 15419385626688 26147 26147) (L 14112034313 17063668109342 14112034313 14112034313) (L 61198023 29967820302 61198023 61198023)) (N (L 7118946179815563 218453 23659569166 7118946179815563) (L 16241464267940 27418204176 16241464267940 16241464267940) (L 6020685853485732878 66649128 6020685853485732878 6020685853485732878) (L 16524543891628 15972886433806 16524543891628 16524543891628)) (N (L 23798817423 99875 26348658756 23798817423) (L 8470160919 14591654406168 8470160919 8470160919) (L 114375 15421662085204 114375 114375) (L 33484564181 58542116 33484564181 33484564181)) (N (L 7656974857 83496 16378886660144 7656974857) (L 34276212407 33331146780 34276212407 34276212407) (L 130783 8949361647578164 130783 130783) (L 34291441343 16797534316612 34291441343 34291441343))) (N (N (L 37556871 208179 9776970865676 37556871) (L 10351222039006754 17483252431956 10351222039006754 10351222039006754) (L 15969948371080 27690310686 15969948371080 15969948371080) (L 6489413298765219880 29966233608 6489413298765219880 6489413298765219880)) (N (L 27560057477 197987 8596276678510612 27560057477) (L 32392960657 8738250581634064 32392960657 32392960657) (L 15192072783 14594320924712 15192072783 15192072783) (L 17487022118118 29969379348 17487022118118 17487022118118)) (N (L 7400970914441363 13421544225816 8385310030842916 7400970914441363) (L 16930540702870 6767789364766744 16930540702870 16930540702870) (L 31765017 34138553396 31765017 31765017) (L 33353319 15350794586154 33353319 33353319)) (N (L 8141339 100012 31703736376 8141339) (L 25953919136 14180391872540 25953919136 25953919136) (L 58987 7261199237939254 58987 58987) (L 208131 60925544 208131 208131)))) (N (N (N (L 71301 205077 6202225919532040 71301) (L 5155429569463331854 53577292 61921360 5155429569463331854) (L 30789702341 14183076237340 30789702341 30789702341) (L 27576901 7262025213843520 27576901 27576901)) (N (L 4758336132710927364 202053 6697144131543052 4758336132710927364) (L 6587435529 15412515321872 6587435529 6587435529) (L 10891856397 7472302250819614 10891856397 10891856397) (L 29152811 29972568076 29152811 29152811)) (N (L 27824823947 210291 12254120535076 27824823947) (L 14969395 14176633763864 14969395 14969395) (L 108179 17074673999912 108179 108179) (L 12955628752379952 55394360 12955628752379952 12955628752379952)) (N (L 28635902613 99868 22860551206 28635902613) (L 16257413657 8952244107526168 16257413657 16257413657) (L 128723 32264740936 128723 128723) (L 33485089513 58548272 33485089513 33485089513))) (N (N (L 5509637 217375 22047377416 5509637) (L 25946305169 17480966798388 25946305169 25946305169) (L 5876288089845695494 17484844941340 5876288089845695494 5876288089845695494) (L 60132005 8742242753765440 60132005 60132005)) (N (L 3938827 215373 31175266316 3938827) (L 16103487915146 16512031150096 16103487915146 16103487915146) (L 16245364197516 88104 16245364197516 16245364197516) (L 28625485 58529804 28625485 28625485)) (N (L 10876099081 212349 16241460828208 10876099081) (L 32930876053 39866392 32930876053 32930876053) (L 61017 14043246008374 61017 61017) (L 64874163 29973573668 64874163 64874163)) (N (L 14429703 26217626654 15965762920490 14429703) (L 42429605916 25786601500 42429605916 42429605916) (L 47645 34146942036 47645 47645) (L 128747 32804497464 128747 128747))) (N (N (L 43330181 207147 25537051656 43330181) (L 91811 17480969944128 91811 91811) (L 14114132489 12530071661598 14114132489 14114132489) (L 62770855 14519709476872 62770855 62770855)) (N (L 10342375949 214359 16236883779598 10342375949) (L 90673 33323806736 90673 90673) (L 16385086166214 16516862994472 16385086166214 16385086166214) (L 17075330639 55385102 17075330639 17075330639)) (N (L 23798817417 26210220048 31717382224 23798817417) (L 5588619561984091174 24199063576 5588619561984091174 5588619561984091174) (L 102039 17484857015392 102039 102039) (L 33484556981 14526159816742 33484556981 33484556981)) (N (L 9857679021583368 26220194856 31184703536 9857679021583368) (L 66944671 50364444 66944671 66944671) (L 12391577405141072 7894517671821364 12391577405141072 12391577405141072) (L 17557083503806 31733897296 17557083503806 17557083503806))) (N (N (L 39657095 202041 6906326220285964 39657095) (L 24471487622 10464695169040 24471487622 24471487622) (L 20748875 33327476766 20748875 20748875) (L 33481412297 28355633160 33481412297 33481412297)) (N (L 14041896524426 207203 8597238751192084 14041896524426) (L 32262677136 7261194137665552 32262677136 32262677136) (L 15187876425 17480549957672 15187876425 15187876425) (L 17486886587598 15350788818964 17486886587598 17486886587598)) (N (L 11416119827 23125329432 8174890991509540 11416119827) (L 7664855577 7471614250740760 7664855577 7664855577) (L 48715 27696602166 48715 48715) (L 65400551 55399466 65400551 65400551)) (N (L 8140299 30115977312 60870712 8140299) (L 35395 17478939338780 35395 35395) (L 124645 8738942876680246 124645 124645) (L 200969 16799283079276 200969 200969)))) (N (N (N (L 71303 213273 19899885576 71303) (L 25677344399 55674452 31736256616 25677344399) (L 30788651653 14183613110300 30788651653 30788651653) (L 30722629 8739768852584512 30722629 30722629)) (N (L 27015844487 201031 18811482124 27015844487) (L 14103628297 11840994163728 14103628297 14103628297) (L 5984586550283113540 8458014432464926 5984586550283113540 5984586550283113540) (L 62248619 28356669452 62248619 62248619)) (N (L 14175577117830 205173 43073572 14175577117830) (L 15717393941 17475181230104 15717393941 15717393941) (L 6128983214411523140 52516936 6128983214411523140 6128983214411523140) (L 32408720049 58540112 32408720049 32408720049)) (N (L 14592728181394 26222821404 23665860646 14592728181394) (L 50157211 12390725860380 50157211 50157211) (L 128667 28507678796 128667 128667) (L 65400040 16246163167282 65400040 65400040))) (N (N (L 9705989 199973 8385306272746504 9705989) (L 13215790084240 14044993460278 13215790084240 13215790084240) (L 60661447 12390725865502 60661447 60661447) (L 27577927 8459669337063496 27577927 27577927)) (N (L 37558923 213327 12116139991054 37558923) (L 23264578189 13767018582032 23264578189 23264578189) (L 106063 50364456 106063 106063) (L 32408718029 14521858541582 32408718029 32408718029)) (N (L 9575653213215756 210303 16791485081650 9575653213215756) (L 16791892478100 15413589069848 16791892478100 16791892478100) (L 48663 17479219870774 48663 48663) (L 30729813 15350793013284 30729813 30729813)) (N (L 48050839 13424767036446 16241447170096 48050839) (L 17062723103 30089957404 17062723103 17062723103) (L 30122813644 33348972656 30122813644 30122813644) (L 59997 16247776925758 59997 59997))) (N (N (L 69127 203057 16373517950984 69127) (L 10280713976038404 17481641819208 10280713976038404 10280713976038404) (L 5912387943877872648 16515801341982 5912387943877872648 5912387943877872648) (L 119401 14521856968712 119401 119401)) (N (L 9434638161548292 207763 12116141563924 9434638161548292) (L 15183667729 7049263269832720 15183667729 15183667729) (L 8389164117101710 14180660309032 8389164117101710 8389164117101710) (L 34288819947 14521860114452 34288819947 34288819947)) (N (L 12116140825736 13424763366416 16386952846444 12116140825736) (L 25683650215 27420301336 25683650215 25683650215) (L 23374409 25817022516 23374409 23374409) (L 17075377129652 15972892725286 17075377129652 17075377129652)) (N (L 21649239689 27431573544 46690354 21649239689) (L 17071673 55617564 17071673 17071673) (L 59096284 8458017385254964 59096284 59096284) (L 199555 42576 199555 199555))) (N (N (L 52252295 205117 21511565324 52252295) (L 15829951136902 6414020422152208 15829951136902 15829951136902) (L 5948486421909898250 8738115021727774 5948486421909898250 5948486421909898250) (L 33483510473 16247762769928 33483510473 33483510473)) (N (L 4165213707 207209 16787446984724 4165213707) (L 10774258872239122 7472850127589392 10774258872239122 10774258872239122) (L 15187876369 15420031537192 15187876369 15187876369) (L 15195757105 16246155302932 15195757105 15195757105)) (N (L 11422413333 13770107686936 23933772836 11422413333) (L 16257413687 7050088977301528 16257413687 16257413687) (L 63051 33333768246 63051 63051) (L 66973415 28366106672 66973415 66973415)) (N (L 79507 47269428 26356516926 79507) (L 102083 14592978742300 102083 102083) (L 124647 8739492632498230 124647 124647) (L 199949 62446675 199949 199949)))) (N (N (N (L 75403 220441 21510516744 75403) (L 7824008820894862 66684542 32811051116 7824008820894862) (L 30791797381 14596199980060 30791797381 30791797381) (L 64344805 8951012525644864 64344805 64344805)) (N (L 27017941637 213321 13075512065036 27017941637) (L 14107824649 37769232 14107824649 14107824649) (L 5984586550283110412 8458839066191902 5984586550283110412 5984586550283110412) (L 65918635 15971275296780 65918635 65918635)) (N (L 74257 214393 43597862 74257) (L 7664323093 6344065068055576 7664323093 7664323093) (L 29718055573 65099896 29718055573 29718055573) (L 32408983728 32002359406 32408983728 32408983728)) (N (L 6565395 27431573532 43544614 6565395) (L 33604330650 14177439071260 33604330650 33604330650) (L 25475661 34144844876 25475661 25475661) (L 63091 21798968 63091 63091))) (N (N (L 18106885 197927 12112902512648 18106885) (L 15418974875792 13770118172736 15418974875792 15418974875792) (L 102985 14177439076382 102985 102985) (L 29150759 8742245438120020 29150759 29150759)) (N (L 40705675 211285 22048950286 40705675) (L 31856089765 24196966416 31856089765 31856089765) (L 14918915599 55617576 14918915599 14918915599) (L 16524545476812 28357193742 16524545476812 16524545476812)) (N (L 21647138445 217471 31985818680 21647138445) (L 7664854567 45166616 7664854567 7664854567) (L 6165082517612825622 14595954616396 6165082517612825622 6165082517612825622) (L 16271059509 15972892200996 16271059509 16271059509)) (N (L 48053911 14594742986782 25547537456 48053911) (L 50691767 88092 50691767 50691767) (L 65119 7471618008837172 65119 65119) (L 13449173917031518 28371361860 13449173917031518 13449173917031518))) (N (N (L 10231303 199987 31979527176 10231303) (L 15692245060258 16520106008652 15692245060258 15692245060258) (L 31325523593 24469072926 31325523593 31325523593) (L 16270021193 15347295998984 16270021193 16270021193)) (N (L 27560057483 217441 16789066016788 27560057483) (L 20905770115600 8949219376785424 20905770115600 20905770115600) (L 10892384785 17479207775272 10892384785 10892384785) (L 34288819919 14523470733332 34288819919 34288819919)) (N (L 13381139 15419373043728 6203878945082404 13381139) (L 13081309170838 32252157976 13081309170838 13081309170838) (L 31769177 28501387316 31769177 31769177) (L 126583 16795915839526 126583 126583)) (N (L 20574709896 34142485544 49839160 20574709896) (L 25954181793 66649116 25954181793 25954181793) (L 52837 8742241143152692 52837 52837) (L 204035 16248993536104 204035 204035))) (N (N (L 3359904261 203071 16376747056140 3359904261) (L 14103629349 19337852944 14103629349 14103629349) (L 61710027 7190140077239326 61710027 61710027) (L 17073763371208 16797518587912 17073763371208 17073763371208)) (N (L 10611334663 203117 8598475701782548 10611334663) (L 47539859 20411594776 47539859 47539859) (L 15192072721 17069842143272 15192072721 15192072721) (L 15195230801 55388180 15195230801 15195230801)) (N (L 4974933053049678354 16518886776856 16789594468388 4974933053049678354) (L 8739121705 7894513913724952 8739121705 8739121705) (L 114397 27699223616 114397 114397) (L 127609 15350796159024 127609 127609)) (N (L 7612941 47744566 16244131536964 7612941) (L 13576213061 13769684058140 13576213061 13576213061) (L 120515 8952248134058038 120515 120515) (L 211217 64077428 211217 211217))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (packedGroup 6 0x104906744590652eccb662ec66ff192a2ed435d24243566fb2d18ac299c839a9bdd1ba9bcd24240c66ef3a1a6519bacede3b58c0d992d272992647791da679724c19e2b2810e2169c920e78a7e40a9272465662b98a926d48ad23248a66e736f899d9a9e6a641466e33d48f4e30366df2868f4e3984a572848a559b6cb8e3d5879e3e966d708689a19b4ca122da8a519b3ca1229466cb2068a499b1ca1229266c347191c191fe47e0e666bf0de815b21a8aa5055c156006815998fcce298f66bb3a48e9e30366b73cb8c3e3ad66b317c87359abc5f21cf66ab36b8db630366a32dfa6a19a9d27246c664b2dfa6499a8cba246c9272992d05249ba6499a7c3e60828431994cab6281a6519a6ccee3cb665799591819a5cf3a917a67a9a4d1b29a3d27249b668b09084019a1cee20dfa68317c86c599fcb7e3b4876a3e066630bda66199ecb7e3b487723e066771e5837e91a66732b08ba199bc862234666b498925d999c8b2460913f498913d461d24246166632d4a65f2818aaa28da65b92fa45d995d26249d665328d839a993d182498902d992c41229e8f81991cf563b6a6432e387863e6649f927925d98fceda2e38cd63038f5236b8f9598ec36e0ee5063471906198dc7621045047498904598cd1c2471924998bd05298ad27244266270db8ef21b166230d9a469363cb86363661f3b6a61b3a88f25985c3e610d44af01f84ad984cb6a2068a4d983c71e2b3839d982c902922660705da505980cca63288aa597fcd3a37365fb3d5a5f73bc8f9913ac49632984e997cd24a97bd1c640e65eb30e8cf5979cc3e33d65e331088b633f658b324a589079cc9e37341df077801e079496b3278d3a25a84ed977ce2e30e8c9233d65db3b68f29970cc563ab50933488595153cd1e1535083324a54d41fc0be120907e1348bbe2f284aa970854d41fc48241f9082494925641a909212a8bc215365d7089a5d30378aa543bd20a43b65cf3218dcd153c16a15365cb2d88a51971c18215748171f7892a20565c3423906996fc01a089512746b912596ec94e2cc65b73228c0d96cc86a01465af05881ad96ac7de28a8811969cd1e15265a31208c3219284a9967c15e09181a1966cde235f65973788cf5964cc3e33e44eb03b84e9931c0a293151eb48c91e9963c3f20fb8051962c0e213b658712287b24384fef4958fed960cbfa3734fab3ea801595fc3fe5df657b09185b195dc3ee1cf4fb33ec801595ccc52360442f10b822595bcdf6333656b48c91fd214c7ea2548851959c94a2508b3142ed25242e503f0e78fdb3f6903d958cb26258655f1fa8851956cc8633e65573218cf548bd122482922d952e54a47e655316a996d478cd1612291e1953c0e2139654b49590a9951cbd2420925647465432668aa5940d25241f51e3058892a9408551421c4920298c5e1314fbb3ee90853f4cbd23f491e194fc7ee039899a326887994ecd7e3498d2a2cc653741f9252429653330380521368c0e0148ef60e086cd94bd256424651f124a52e1308bd62f6a51d94bc01a00784e62fa855d94acd2e15750c70ae85e53f0cfc243150e30ff81621d7854642390e1949d08e3fa65231fa80a63178849408c7ea0298c5e2134fcb3f29021423d25242350bf420925642f651f139896b00b855d257c96a2c1895d3fdd1ae3fd4faf01a83fe1fa816212282ba154908e3eb8fea40581ae0c0890a2888851946d232447651712480a631784c1944d1fe41cd23241c650f30a807612c51d73ee91d62f4650b060a50734e855d940cd62423925247d4d8f2d88bb1361cd862f68d8d93fc48a02f84d108dd272414423308c802e08d64fb1c686ee1c7966193dc6f61c896d993cc7ae8fc55f356e8e8657c64ef2778cbe9035a7702d8c7213459636588cc669d59330618b3164bcc9e3488ddd61dcec23c587ba48f92424434d07341987664c8cc264b64eb4859145341cd066238cbe6224d073318cca6544d033418bd634064e72e1a4e32848aa5937c50a13ca0552edcb862ed64932e1a491923cb8a92348b722d8aa5936cd3a3744d3f34f855d935c746934cf5e3d68c0d933e472110a4cb0f98051931c7ea2918c5621464c334d8d322cc64bf46da4bb498918192dc3e606364b32d48a3292bc40292ad1864909049929cb461008b9e928d046927d26246d517723789313f5cfd645d649b2e1a48a2c18bad29bca7a29b8f81925cb8a218a49323c89a1923c86226a648b2188b8626864873d58f9d920cb862d98bad376e06281d85128204dd73768bea375647f414927240a647b3e0a47741891c64a0473b3508b311cdc73a2cb873591cc3720f8844191bcb820f3a46191ac3ea10d545b1f789f2279880d515d45a5158c0d919cace1be8f0d918c766915645f2dd8aaa2ce8ba1916e45e9169bde1b79ba5917d7065b986d65b4645b1c086ea6e264570d68411914cb7627f8ac22ea417b2b08b9905cc17205e8b31152c48a152644f0b28615912c48212b644702481d5) (packedGroup 6 0x44bd15223b485f44c885d404d12e217500f44d885d0b0d00e0b04fcf40482c1005cfce0054fbf3ef80153edcfb600544d712184d52e6cb762e668df0d684132e08411a36cac22e7cb762e766cb2daa6c9a35c36610d4f8b2df8f89919cec691964632e0a461985cb9298568d311a8bb5988cb92988658b125a589153c48a15365c7126a5c5953c4969536607126a605a33cc9e9364d3f1268d3d921cb8e92144c712484c5210c7ea210484f1fa884d398ca1a39842cf28782cd12fc49212f44c312484c113bc49613b44e712584e5138c49613844df12584dd293ca1229349071fc8905211c7ea211484b1fa8849268cb8a2684bbb2e18bb921ec7ee21e455f126855d269cb8a269499f2e2899d26acb8a26a49af2e289ad3e9cb8e3e94f972e38f953e7cb8e3e746171278615913c49e91368cb0db83c110fcb9210f44332e4843191acb9291a44372e4843510ecb9210e4f9b2e38f993e8cb8e3e867bf1e5a7bd9b7cee69b750831259081947c56294764732e4a471110cb9211068c7356a3e1a30c762a1668bf2198aa5a2ec9e6356a41da2dc40e2bc8989a2cc34a05ecac22dd839e9bd8179a2bc8f2258503f40f91c9a2accee3c868a79dd8f0da28cc3e3aaa89f2fb8cf5292ccca292689b2e288622a968973998f29a24c3ba0f0830e9e0669f2e4a69da23c8be2a9688b1e5837e1b168871bc834a99467df28a9f112eccb862ec67072dd86f29f7656b16a8e19447e56a44766730f3a475459d1c6459518f463926944fc85a45d88a644f9159491cc4633e51c30db83bd451ceda3c98f2e3a4a63d40ccb7699c91c246e91c6490924a40ca83140ecb769c14a4b28481162b387224918a7a29c839e40d903a48591c6451924a22a8f1a1fd8e662924f139e18f11a20c20a08480519e5cace2d7a795a0ccace1c88116332a831a1fc8d62328c3e3238cf5a1ec3669cf4ba32dd8ba1a1dc1420ed8a9e23468731bd8ec63c352472848ace1c88ccaa1b8f1629d92464929216471914640e88aa0e487f60b48a4da1bcace1c88116332a86b0e7a5f23c56867113a675a18c5f2198685f0c7a639a16cb820d08411a09c9c2a09685727c8e19a14e62a1ee684f0b4a6cda12c2d20ee51434909141445e6f60e4504f445904d55bc11655b6833a0c839d49bd2722df926e3e050c348c90c1a11e6323c566a39a88a62297a479a10cee23cb66d72e488629b5683f1bda83b3b18f1597dcb921e8a5f544ed16a44e683709b853209a41c7071805128cca0628c662f2e0a62da0cca7a3c5682f330a39d69cccc23329a71a0accc68e7682721688ad9edcb5a9ed682312486659f2ceda3c950531db8ec21c68b820d08ace9f290513f1c01646b8fc5989c79a989681f2d183ce9c0cb829c0681b0fca507126a505a05c3420e666372e0a635a04c3f223e8b3198dcebe29ea6361b1680f1c6a285a02c10a0e7680755e819e6a2680355a819e69767ff17c8665915cb821dca4559e4cb8e9e467fb14fa05d9fdca060b48a359b9c8629b9652b2328a9e0ed518f471918d402d116402516b49c91690e8c49a94a43930e88a620e467f32748b462dd88de9fa8ffe4019272485916a46f898a2968b9d9fbca062ac82f639f8b5228d66cb284a6c99fac19e26f826d984ca1298467e73328ac6044885a27288ad484d21648467e32a88f259f7c34a9be67db3308f15989c5f2989483b20e80a99f5cb8e3b68f99942cef2942a6d99f4d10a1ee674f2ada74d9f3c3662e4844610c83c20ee820a9f34ddb8ca853e37667cf0c2a7819f2d272442923640a87ba3c5853a0e7525f0d286a6145839d294ca1229446c31b0925d942cf561e683ea942a7bd91ecb7e91e67ab2b3a7a99f1e7863c3679728182ea9e567c30c8831201467bf2e4837e0fa84419eeca9e2a686c59edc19e10067b323c8b319ebcf0e19383999d0cb762d08f3a9d05053414926e1048af63e051832d391819eac39a97c8f0d97ec77e2e1a5f91b0d26248e46bf1af8aa21b051833ce8ec22818ab239d91819e9cb520baa7a30d0a6519c8e7223c1647b91e84119e7cb0a2c3873d9e6ca069e5ce7628d66772e4a6759e4c79a97e662f104a62e1ee678f1e6a6819e2c1420f0518328d91824639262471923a49d926a3c18f7e3798f719e1e4ba48e678304d812a014677f17487d5434d272434677b48e8f0d9dde68e48d6773216919749c919629f676f3b98eee303676b2bda6792ebcb862eb6767188a221444d116444676349f917348591719d7c2ea9d6ce769946757356819e24e6753043839d9d3c2ea0e664772e0877291d674b067a0f99d1cabe2d18ba19d0cf829a48ba1942e50a1d0673f2e4879e91a4a530c78a519cecac69cdccbe3c5673317c86692e6caba27c8b999cbca1a2cc672b3248cf99c9cdd678f672329c88ad9c7cee23c9671b3cea6799c5ca760e5671304383959c2cb929c264773cea476915670f2ae89f62e7670b1e0a4699c1cb4699c65cb284a5c99c0e6720d091ca)) (q (packedGroup 6 0x1cd6b1746691262036b1317cab0f3d5873dac2cf3a3b08f723c18de63df6b071c88cc23c66a4b07daa4a2636b0307d8269abfc1f61035a8f147a3755a3eafe5a38ac26a36aff2ad8aaa5a46afb042a4b1abdcdc63708c0dabcc7fa0bd921dabbc3e60878431915c3ce9156aeb0f3841121ec87a2a96ae71fea409ab8c1f6a5f6adf2d29176a518a2d459d1664a06adb28baad79e18f05a95ea561036ad39fa8dee24e6acf2fb8eadab2cc562106ac7356a161493d06649364a39288ba1395ce563ab6ac31b88f0daafc86226768939a7a891aaecb6a9b48a4e39987f64056ab72bb8939aace6c22e96aaf237912daaaced63986aa70268845aa8caa20ee6a9f2ca8961aa6c85aa386a972ce8aaa27687faa506a930858051a52e94a28d6a8f2138c4e2586a8b03884edaa1cccaa0f67230448cca9c86a833b68f2da9fc27e2686a7b9a98b9da9dceda3e56a731838e61a9bca9e0ef6a6b3b4a935441d1060056a670ce840da98cc5e9576a5f45c91bda96c3660f06a5729d8989a94c9b6a386a4f36789922638a76a92caf21036a47a7a902da90d04610069eb067a9e9a8fc34a1bea74da8ec7f624c6a373218dd1999c7fa2d2a66628c6a339f18a35a8bcd923df518f4638f719d8c9869d88f7da8acaa210d68e7a398a359c5d14222948b322c88ae28aa715a89c93a2bb8f71a88cb4e0bb8e8628d69aba6aa74da87c0ce05269f73ce8ec2a7d6a1b077aa0f356aa0da85c79ea84cf563e66a0f067a161a82d172417415b0378159a81cf3aa5a6a030bba6519fdce669fd69ff3ce8f7da7ec7120e68a7a3c369f73678f7da7cca9a3cb69ef023808225769eb2d6904645684022bc8931a79e7ee39fa7c517eceea17e8e61a78caee3df69df2bd8f81a76c82a23269d740aa76b08da68e9daa455a74cc0ea73c8fe36c899da72c3ea17ca7be1cf87363d7a5c5a71cd0e3058cd235891e747391e5a70d17226369bfa5da401a6ecf3a3b08f7da6dc8863c1667b99ea77691969b328188d223588561fd913292e8a2d97ce98697ca839a6bc3ea11069ab3f69285a69cbee3aa69230dda921941c18294169a3a61a5f2919699f3558f71a5ac772a5aa679a66cec23e0684f399a84da65e4c22658905a0ec6faa0e699321889a1a63c7faa58698b23e8959a61c34a1be839da60cec29d0697f2168989a5eccce45491e5a5dc08e211697323d8b31a5bca9e26852430e09241a5ad2824188419a54e95245f64af2d782ea92ba795a59c3420f3840da58cb3a39da45ea57e4be28b695b2d18ba20f3a95746ca95308d840da53ca32a52e4ba46d8ba1a51d162462694328ca4ba46d8b9d3f5cfd6486692ba4a8fa5a4fc372014693b3b0a9373ce8f81a4cc3ea10c692f3568e15a4acd92264692732b8f29a48c5f60b3691f3158849a46e78628b4ebb23c899d3acceba2f78eb19decab639d8b4e28da65292e8a7a9de69173b18ab62818e762d3a46648d923a465a4ba2228a2da44c8de262690f2bc8989a42cb3a39d8b9e92f8a35a41c3720b369039308dd1a3fe52219c66bf2d682ea9d387fa9af68fb3f19199a3dcef23e668f32239195a3bcace0baa796a39e64e0e55017a398f053eacfaa40568eb39da465a39ca7222868e32378985a2dc5f21af68b32a68f299d1c7629d0670f94381a59bec8f226866bf9938a31997cc42210650f3ed8ff193dcee23ca42db01782da0488fb23f764df21888c5933c0ce03689a192cc6f2a2c64a73998f7169dc0860238a4d49cc382498c0da2a9525f20ca6c5495ce660b48a55494cb622eb52430dd805148fc6f24974faf1898fad48ccb7aa2d52272dda6f9438c48a43852232e4a4cd487ca0692c52172dda4a5482cb3a99752072dda70d12bcc3612b51fb2dda74547ccb929af4817309881525ac49a25a51df1c6a4f5476c50693750c712390c5474c51669d51c7120a50d105cb8210544cb12184c92eacb762ea45eb12385e917bc48e17b45e712385e5134c48613444cf12184cd151c48a15145531228551203c7de20348131f7881112ac48212a44b312084b1262cb7a2624a372818a3528bca0628b4ba72dd8ba53e0cb7e3e0441f2e0841d103cb82103441b2e084193e1cb7e3e14f7f2df8f7d264cb7a26449872de8985263cb7a26344a712084a5452d1c64524fb748c8fb5406d2324064fe348c8fe1437d232437515349591513ecd2563ec50e749590e541bd25641b51cf49591f9458d21645850074859005393d2423934a7f4908a7d469d24248f51a349891a144dd26244d4fcf4988fcd456d262456514f49c91a544bd27245342c349c82c1441d10644b500f441900d46bd10647c512b4419129217d1ae2174fe746b8fe5407d20a407519f494919d23bd25223b4fab4948fa946ad25248150f749490f53fed2523fe4e4f4898e4d469d21e39351a34888e4d2f4d1da2f4519f4738bd1466d1de2f451534748bd12bed1aa2be514f4688af944dd1a62be4a7f4678a7d44cd19a29f48ef45388ed) (packedGroup 6 0x4b5a6514d6ce764f9504b92081de412989e54b98a60678f3233b995e05586f2042a00d19ec772689433f0cf867a68fa71e39993e262d935a4d793d14f8d04e55e467b0cf968a0cf9686539433f19e9a3e0cf98ae39993e262d935a4d791454f8d04e4f8433f0ba8b520cf989e69398990cfc2ea2d48342991833d19ec2ea19e5a6792b989d62bcab63cca4829f28cee6a298b669b995e69e83421bca6bd55cc45a11a957262b904e39983ce5a19aa29c7a7ca699a4766a9650b3b8a69992fd26e46c5a9f92fa7ed0cdc72204283910cbc336008832d696c5d232e5a531c8995d692c7821f158ab27a819e485568f0ba922544ad77e03e9a2a44a967d5a0ce763c3512b5a3912a62a514f33b88c544ad68e5a09a5245391295a0d68e5a09a5a44ad12a1d69a4944ac77e44a9a9711c9a6b17487c5696d68e5a08ee20ba8b5291791b692e8a363998f255a0d68268e5a4f0d28e86adf56830ba8b529179a6a46d91ba5a0a4ba450a6f228d8e663cc8cae33b995e9c1956a69689f604288b162ac2ea2d49a9662aa45e1d691b6693a4ba28d8e666a7ab8a699514f9179a6a45364af0d286fa9d6433f0cfa6ee6955a9ba3087c569ac40669a9a63174847162ada626a85683114968262a5a6bad7a81d453d14e46d5a635a69a95694da3e3d09a625a6e45e92fa7955a5c2ea9de40fb03e9a355a4c60e17c8eb54f4cef21e38f9a3d3a6b503eda2a5df80fa4f4846a3789691413c3420f38ab60ba8b52a398a3645f919208d904e9a2840d5a4c77e17687c55a2e5fa62d557b4f89575539e5fa55e53d311a93d292094e63788d86a8696894f8e64655e53d30ba845a11a93d219ed3e25a1867a62756870d083ce92ba796a3b8242a5453e33bf92d69de53d3116846a4f893d14f9e67269a53e3412a48254b8de236181dea8398a5412cab60ba8b520f383424f893e6100a81a41253e70f3a476920a8014f8e47655a53d311a8de24f495769208d86077aa0e6a153d3378a6469208d86a0181deab19a894b7c09607452db06080514b5d56a1be957532ec77e1f1433f69586de69b42c330e8f3103ed68e5df82c20cf8cba68d40173f480fa0054cbb68a8cba4b5969262a9a9a0ba914e39d923a40ba9fa44a9a494b5da2a91791b246d91ba9a391a699a8b5245392da58d969639dab0a9429699453e4ba9e5aa2262c9a5244ac78aa724cbb32e96926989a9a3d0c2ea19e4cbb91791ba46991b699aa4ba45691b29a38b52281912a4b592de58d96965a1845239da962ac28ec65398a365a68f0627f82f21e48f5632f8cba32c83ea1cf85e24538aee3cf8f42467911a4f4514f3dc914e3568d4eac5512b91791be48491ba9bc91b692e915a46c8b762d48a060baa79628d8a3262c93e24f99a6a39b8e82114834a55d839627f80fe04380fa44a9216067825a3da8f622038e16387912e4468d1a31a919d44acaf20f483d6005912a4f4e756203433f68d833e59f515335689390cfc2c25a3977e0cf9a3a68a903a46d915292eaa223b8878a0df86c617c9a21454cb520baa4ba28d8e66a88ab8a626433f0b0968e5df9a3a68a968268aa6462d482ea40e91b692e8a3639b8a3230b87de41191b29a38b76281915210080723d8912e0599a9e4f4956a69bab8629e833e0d18f7e3f18d9a3659199ae6d19e44651532d482ea40e91b692e8a3639b8a3230b87de46ca68e2bd9a9e4f4956a69bab8629ea7423df8d9a365915243e8775ae1c2ea40e91baa06e6f20e5810a6575a9f0baab855a0c2ea114ab8662742c35a3977e10184726a79a3608f9a2a2d482c25a496961d68e76917968246c91b646ea68e99a91a6ac2969a1e18f569c3968617ca8199c3e87265742c30b0a70e68e6b8f17c8f56a06eb123bc8736a068fa59c3c3420ba8b520f38b82378a81e40e92261d891b246d904692e8a3628c863a1fd8e660ba8b521008192281a7963d89a5244b85f223689161cda79e1999a86259a57334ba5710b0c2ea0b09a626a6867b1bea7790b0c3420ba8b520f38b82a07903a48991b246d91ba08d904692ea6f2103840228d8a320e5815e01980b21f782ea2d48a069e58f624f89a6a44b867a24582c29c35a9f68d977e5a3967e68a9a9e3b8877eae3875a692ab9717c8f2e1af86c6ae4cc920e084e5ae3c2ea2d4875a40e91b692e8a363999a22ae2cee217c8f2a19a86660278c461305a9f68aa6466a7a6726895a9f0ba9a9e69bab879c1995dae0ea0a2646b7f1b7a651adecb062eb6b771b78399a02c722a026b7305d855dadbe76a46c6b6b023a55dad9c7f22cc6b633168ea9ad7c7621f16b5b9b0a45da3ae8eaad5e6329176b530448271ad3c33a1b16b4b1fd8959ad1d1ca4028271ad0cb3a2e76b3f36f899dacde6a691766b73bcab369ada7c9acece76a686b373b8a7ca1e38f2e3e68fa23a78c869b86b332a88441acbc10e32fa5f13d4cf9a3e8a7ca3cb8f523d3ab2b3218c3e3036b273b08f0d403d00e0056b23312ab1f3488c0dac6e51e))) (q (q (packedGroup 6 0x321847233d838a3bf872578ecb862e49e3a11d6cc31ec9f7978ecb162c48a960ef9e131948745747cb8a2e1955a55489b655353e74f985b1152dd1e15b858615e9e1278e9e1a78887b61529e3e7869e221edacc1152cd1637b8549b30cd16b2f854b16d90a64238549b2fcb8a2e3acbb3788dd57d3cc9e9535f0701b84a579fcb8a2e4818203882391a7c69e7d39ef21489e5d1a7c69e7c1852a795469f146853679f469b1a78a7a1a66cb71998a461986cb303b80e226865c734b856a971644b30aa44ab2be512358644b01ba4494f9d3e61546cab02f8c7294dc5ba94d84d12efcbbe2f28d61b29c4622ec6ca321689c22626c9f11983b9b26ce5a1856be3020827aaf86c973488d7d18fe1c288b863e8a16c4303483aab106c9336e886e2676c8f2da88f235b88322556c8b2158d9226b6c872308c42023884db17c31e9b4ac5e2956b0326fab0192aca3692aa7b5b20cc3a3128f21b1fcaba2708b9db1ec2c605f8051b1dcaba2ea6c73038abc9b1bc9ce367ac6a3df8a5e29c8b9ea978985b1ad27e4a091729b089862968b9db19c1360c683b5b18caba27c9a51b17cee20dbac5b3ca83beb15c08e31088c221259ef3308cbe67b41e315b80960786c530a48959b13ec4e1b686de59d6c4f5b486f26686c4b172855eae76c470baa705815ec468bca2ca143a055b11ec4613d852681a6c4782384fa8cc6c1348491bd818c87e33c599f126849e1cd599b6678cbe666604f8138522142853a812604f813852e13fa061813ec1281365bf96f81d56a8d59a0679b3569ce04288e84fa88959636579a726589aa1b10c0860546c3f1ea85c611780f9b0ec2822686c3700680320ca6c3300d803a9db6c2f31484c1b0ad00a4726c2711284356e1db8a6648cc26e16c230678275b07c6f6b036c1b17187c512fcc5a12f6a7b0918262a9e840d5a1d6863c56c1714b853ab04c5168af6c0f2af8cc2a118ba1074c17293281d13c4ce7e3c46c0b0248331aa2cc9eaa26c073228ef9b00c0a20146bff2af8ba1afec98eafdcad22e76bf32cf8b9dafbcb3e2798b9dafac2220878051af9c09aaf8c16e0756bdf05d81d5af6cac227d810e2eaa6f6a616bd702780a62936bd32fc8bfe3746bcf2f68dd1af2c4ee3bb8c9e3e955770d68ec62af877255dabc7adb8ba13eac05ea16841a2ba83ce0f783da02c8a7e0c087e23ea684f469a6f2a13552f9b2a61239982d254b6bc369e91b52b8cae22626a43a909055aefcace0e66b2f2b3ab2da13cacea13a465aeecaee261684fa138399aede68e3df51672378d9e24e91663df552f3b1952daeccc4a3ab6ba39b1aba29b36baf0fa8471aeaceae3158a4dae9e6ce9b182caae8c0a20c96b9f2c28b0e1d067773ce8f0e9dd8f7dae6c19e278826991ce472ae684424888b2a21c89a1ae6ca9e0de89a2a20c90201464cb024809a293443b32fa4310dcc372a20837210f843a0dea4c9454c16e08b485f27b915102ecae223788e2465919a02e885dae2c93a24f88e2ae68811ae1cac22e86b833da8939adfe392096a159990cf569906b7711487821f36b372c98955ac5c7820fa873dab1c3ea10e6a332a788cda8aeb36a376a1b919a63240e500f21c821626848872218c6e40367af2e891ba469a6f29eb6a0f3b4a7410dcc3e20dc8435a7ece86482694b2cea949a41c3e2a4169e71e0843947bccd20488fe647b535f0d2935da72c3e22cc69530d29225a4fc08207568c3237898da29c19e1fea0dda21ce669ea681b2aca9e5994c2ee99468070fb8615a00c37aa4f647f0ba8ab60f3a47d9f1cab22b1970d9e8c34a0d097319dccec63b097f99d6cbb62c38b0a1e4aa2a1e48f999bfcb7a9dc667b39da6793c4cab23c48a359bbc3cea1666b72b3810ea61668b03d88c999ee7c628b441fae0841d999cb4e9e866532d3a65191fc35a91fa8dd94bcec655a64bf41c8ff15c4cabe5c464af028a55d8ede6922e757132ac8ace5c4631b3238c8a2a95c7b2ce8a355c5d7162b09c7969ed15a24e5a6f2d2893aa518a3555cd57218aa6fd55cd5728c65a673b49a5392f8b9d693c34a0e658b73b0956962cdfea3da9ffd62bc7fa28c58a71dc9ae1628cf3a39ea679627ce7a626cf3aa298f815a2cf0e5a1e6322e7557b396a44d34fc73e34f87350e8c5760e855772b68ad691e5573188a3b555bc55a303556b2ac8e762d3aa3154bc34a9ea54e739d9b894f9e52e42a53e327f8ba503ec0fa68d53d3ada88c54d7c2e6489535b067a1394b5c2e6add40fb03e967d44ac19e1fea149412ccca82d433f1df85f29e740fb68a912a116846a5df80fa55c9a2a0ba833e41292d64d698b2694a7794d6c2ea2d483424d6904e9949a5255d535b39d9a3d4b5cab60baa71e3b8a482399a69a3cb8cae65792d654b98a6628810a278a6654b5cab60ba8b520d0904e55ba8e5412c2ea2d492d64128e664d6989ea21995d4d6c2ea2d48ab628d917e08d904e91595694b5c2ea2d492d669998b14b5c2ea2d483424d6904e) (packedGroup 6 0x54a9c96723cb162c4874154ac4da0018b8a2e3856a79293b61738dd654a454f153996d681cd9e7fd55632ae9c0d153cb162c49562153873d678d8e21d99af164be4be06855632a48a961b19c962a48a961b290de5589f6a1ed9f1d558c4da001856a54adfb67a39fea7fd892637a8d0e91253b72e18b9211e454f2e38b921e944db2c58b121369c961d044db54a996e12d84922e18b922bf856215584da1c9865217f85f21caa6ce558847611e992e0e2823e014854e4e793b64d5a6964ec592f2e18a962e4847611e812a0ef556378687b278947272c58b122a48b8e2a58b921cf86ca1e944db2c4952a15c8556156856265b84ba12d84922c58a922e38b862e487261cf866a39887a65568bf213680520c28476792555b139803a30347271caacc21c9552b65b80061868b162c48a922e38a962e4865619787461cf85621e986761b29e7e2e18b9254a9eea7869dc275e82ba179847a01a83fe05790ca08f8ff6068552b1ed9dce41fc3fe5d54bc73cea6a1248c4da1b2454f2e38a96558967a4efa7820ef454b02d99e5133c0d612acc9e139416b1a084cd01dc16a1544007153800601d861a5568062129906e42a84aa16eacbe7fd44ab2e28b9254a4077001854e167955a152861a01d858e16284aa73d9a062f19d967e982562484bc72e28b9272344ab2e28b9267884aa7b59ce62f19c8e7634bc76788b8a2e3907e64b9ead12acb8a2e38c2212a906e42a8bc672f9cee726907e64b9cb973bcb8a2e3acba2e28b9216e9ca308f82312f1cb8a2e48bc67238c2212a906e42a9ca273b85b5728cc2212a906e42a9ca216e9cef3829ed2762907e7a94bc72e28b8e64b4077001955a186807615d9d4e6789d4230884aa41aa5022f190de7494bc72e28b9231c84d202b80be743818208e4077001854e556861a01d906e42a8bc5683cb8a2e480ce08e5a070a49e3d2f1cbc616dacbe7f68e067e959fb2e28b8e3754bc71ec8b921ea8a922e38a961ed9f361e9872a7d690de1b24007556854e757861a683800615d8bc6681407712084ae12984aa96880763088c2a67e5ca31ed9f460959d812f1c23e2f185b9681d55a1539d5e1869a0e00185762f185b61538b862e487aa1ed847a788552b08f824e09995292f1cdfa37b9f9d001c61a556854e757859e152858e001906a4238bc530ccd1e1544bc7683a5a67b48dfa16d87b67b2400718684a600184a9015c23e075400730c8c2230d8bc62f08c12186805600080060188076681855242590c27289dde7e3865a17b9f25728c9522129ca29319fcab159cfd728dca22309de9683c48242b90a641c908e12b84a612a800201880763048bc23088c3230a99fa15d8552681dece76e9eda2548a4692b59fb6819fbd153df1e1538566757454f7c79a0e7de861a55699fa41a908e2e28b8e2e49c9617185ca1ef82329c99ee21539da1725cb8e2e49e3a1e95c8f09e8231685c0d6014401317b80123f45a0f2c58b121d8873e17c9a0b2e38b92680d96a61a877266359fb12084ae12984aa01880763088c3230a99fa681858274d9c967459a027555a0773b9df27f89f86680ca46b2159ff02f84d167edfbe1609d4167dc5ce67cc23276859e731f84d1678cb8a2e38e2237559af2e28b8e2e498e26d381f656853e734793e566acde2b25555f35a8c0d556c54a7a3555302f8c7213450df2e28b8e34e90dd152c54a15b9d5d2dcc3ce2d18401248cb8a2e195525569d1e2738d76557454b1529d5d243c3be11d454b161857a15287262c58b121d147277c386563da9f15152c5861528726685890e2489e3a2dc587f195874554ac2327624923248952a2e28a8e0d6877255d841a417823645c91b266b99aa5549a0a67c829209f9d927628e062769a0661f99e566bc1ca99c94fd66ad9aa5539d1e2cf88de2e78a5a26259ab2a3829209f9d927628e0627089b667899fe67e987f33b88d1248cb8a2e39a0e55881ca09f8922680552b2e28b9261f952a072827e24898792dccb8a55099ae072827e66a892326d9d89243da161c985861528b722e38b862e49a1a621955a072827e67d976e7649c8e762890e24883ce78e99b61dca8de4158f3a44d5e3b2c58b12b325a171c99a1678e6b433cb8f26335a6b993fcea2b175eb72aaab41685cb8a2c58b122e38b862bf9eb66869a0e27487461d085f219486561d899be9b3835a93f9a157adcb162c48b867ad874617c99b6a81c35aa815eb72c58b127ad87621d05eb72e28b162c49eb629e8ed2106823646cacc666baccb17c8745b31ca5e2748ba97adcb162c48afe1d185f219486569b39eb593fcaaaad0a6a61065eb73cea7422988aaaa5a99b178ecb9261a472715287260a4953e2f2cb8a2e4986a07d99791c9dee205a85861528b8a2e39e3a1ea872608f93e616c8d0a2f28d1634790ae7f68fba93f9eb6437cc9e37747271529ee278e87aa05a858612e861a2e18b9254f824e7339cee3458552425908e43790a616d8de237b8e0273d9ce6)) (q (packedGroup 6 0x4605ee32aa8b3aa505ea70d99ea57b6c45a9d65ed7180a6dd7b4cb5e9d75ecf0dbac9d7b2cd9eaee8f857b1c9aa2698872a205eaf2e689f246f92123875ea7112a7097a6ceee3b9a6e29aa8f9d061cb32061a9957a4cef29e35e8f19c86623968ea9780c9ea24f9e027ad5e7f11183660f0a69e9e05e77237aca179bca161fb8eda2a95e673b4ac61797d27699a8f71459c9ba4595e572d8a6c5794c7ea1fb8bf22f88cf62315e3f1fa8c062f88a4e9b1831e3ab43ab0ea8aa578ee40e8e18dee9045e3337389ad789d436777cd9e50f51db8139dde476a2ca147a069788ebd2a9d5e1b29e8411783c5c61f55e071cb8b3152cc19e83754a752c89b627694a552cd4b227094a1780d16246f5df31fa87ee05088c977ac7f21fbab3d777e04e820a2de13ea329453c7ea1fb914d775ca161fb8ee20db8aa5773c37e1b35dc352187fa5225dbb53094ae1fe94cd76cc71eaef5d97934873d764c20e24089a1763ec9635f8d263e5518f2d3918e28d5d8b27ba92d761cb622934a47291884d757cc8634c8c0d3d4ceda3d45a332e28b926259d5e68c5d832afa90975ec3ce9a85d732d183ce2f15d6b2e9a6a61055d5f07d9565755cad62bda701214c09a3138851753d9da39d99cd74dc01a007823919edd3619e9d367de467b0018b8e2e4989669098b219e5d43194873d74dde4a1ef9d0b001872668a5cf7127849a1d143a305d83a172fc0be94d51d312191d172edec67a384fa7425cb3025ac2d4edcc4602584c1243c29211e47277929cba1c987aa4ed9d3673d890e72c9ef61ed9f3572ccb162c48b8e2e49cb2194874679f9cbe1e95cb373d800672c995d74ddd821ed9d794edc7aa4ed872674d5cbb1c99e4a72e8b862e487aa11e9d370a39da1749c28e08c5d1f32484e1745ce4a17b5c9b1e9873d725c06e64b497300b855d1c9c7aa7269c961ea80061c98b8a7fd89727ed5d0f31190dd243cb862a58b9224350df02284c11c9cb122c58746437872573fc5f21e95c9b7269f793f9cfe641e497325c9a31733de0678384f67885cc32378f3ab1b5cb37339cb279585267305cb314c851a72c5ccf7bc9e5e1479ccd64bd92e12c5cf70a193b573bc6f291f5ce764787fa64451e330991e1735cc9203584ed72fca922a586ce1b29c971ca9c9572ac342a1a5c9b1eb9f69723cc9e13859f70c2a92167cdd8275c852a1499d8e4399c9959ecd9e5ea469f03884dd136c602398400700184da1a7967a2e48b8a67d567b1a7967a1779da20a39e4959ecb8a2e485c667c469f59e869e7de5a076309afe07d958543acd0e358469f1a7967a2e38b9262c90ea68198e26bc87666c45a0766b98c21da98bd66bc76e1dc9ad143acb8a17199ae43a87726b781f656050eb2e28b8e1728dd617199ae2e498ce68198d91a7d67a723800643a869d62ccb162c4a6ad59ed67a7da9c9643a9c960018b922e387a617c9caa2a58a921b29e8e14a852662c5cab00193b643a869e0a79d0a1499e8d682cc9255658b372a90e678c469f1a798b26829ef213d852673558b31a79cbe795567b001967a62c859e1a79a0a72fde5e140853279490e672c5a0b13c851a1479e9a4399ccd62cd67a0019a0a62c9ce672f9e561ef9e05739def21ef9e2172fc00613d852673585c61ef9e0e2a486ae19886663129caa03580861399cbe0515cd71a79e924399cc162cc0067da9e8e62c85c67c758b362c8a9213d85267b186ae1989d0a035808613981462f59cbf2fb8c923cb831e3aa5a0f03584e5682da0a1ef9e22781852a13d85266835a0b1a79e567bc8cae13d85266829e91683de0e682c4e21378c920359ce561fc0d6137567b001967a15f84d959ed0ea2c58b1261f98b143ac00615884db1369ec67c79f6a14c853674280d61398c927f450e70358bcb32484e5136df1e1409f69001c4da43a8bca1ea800643b90b216c9f1d001c4da1ea861a1d790ea4398006194865e7ff90ea4398b162c48f6a7fa85721d1400700183fe7804bcb2e28b9208f8bca67c50eb43a84da2e28b9217187be08c953e2f29d69439d0ea13687aa00181922e28b92162967a08c818208e9a0e08f872a68285b202b823e1ea861a42b90aa41c8fe24399f0672c875e016811a04883fe0e29db2b0d866679d8a462259e6d682c0ae08f87aa1869e56730806e7c1907641e90ee3f9875e04681220ff838a770ac361999f0229188967bf567b00184da186967a1ea9f1e95e90ae41c9f067a3567b1ea9d7275e9f0641b90aa16c826276250eb13687aa0018b162c48b8e2e18b921cf85f26829cee3f790ea72f9cd66869892a07967943acb122c5873e17c9a0a1d084da1ea8006186875e43a90727c19e6615c86567db8f6a7dc5cd70e28b8a2e483fe7899dd611786520ec82327999cd6761806e09080b20465cef186906e4399f061d79e660ff86527755cbf2c48b161cf85f22e4952b61a996a99c9755153cdf616d44db153800606484da54a858a1ca996e7de9cbb1ec87ae7bc552b) (packedGroup 6 0xb7591b692e8b420e2861a0bfacda61542ff43182ba4328fca0bf82fa01e9f0db8ccbba5ec660f40aa60d308cc2212c6e2f8aea2aa3c0a285b8ac7565eb6e271558745b88cd5a39da2b21ada2b9b87c7565e96e07b81871e8a16e1b26e97a9b85c7665e66e130388225b83e4ca0756d4f24bad4e3dc6e0b20a9a76932abd602a6e071d59605b80cbae36f8b062c2899e2a68f95aa6c9b2aa66dff46cadda91e6dfb2afadd5b7dcb4eb366df3421895db7bccca3c26deb20681422356de31c7969d9c5e71646e50db3b1835a1a890da9b09062b786de7b51923649282369b0ade3918addb2b68ba1395ceb22c98b0a3958832b766ddf2c98b0a9b2881a395addb3128955b75cb422e8568b2af96893f5ce1a3f58991b74c2ee9de65c3293a5c29b36dcf1d4adcb1d59795b71d7561689505405c9de4056dc30ba969db6fce7a8ae6dbb1bb87061c796c9b6dc71ab036db31c685a21ee691326da911350c70e3506daf6ea870e6776dab6e4870e6706da71fead99b68dbc61bd99c1b67dbda1bd99d5405cb4a1fe8cbe4056d9b2ac8b4a28b6d6f07d88deb5b41db15b81d9b65cef21e68fa1b64cc4e21050172b19015b63c8aa03d83c559ac5ce59a6d8b218a0ddab6cab2ab66d6f106aa0ab5b501728b918a92ea4ea48e9015350ccc23c24907350890545dc9be45d6d879348b31b60ccae9376d7f1dba939b5ec7f62286d773648fa1b5cce76afc6d6f26f8989ab8c9e2237aae1b5accbe3f36d6739e8e766af6d6339e9ac5b57c86223265b31fba5b1a89d15a99aaa25b56c7121be9b79b55c7f676153d321893d299b4fef3138c3a2314fdf3fb8fdd443d10e1ee69df1c78ace3b0876ea776d5329991359aae6aa3e56d4f1fd8e667956d4b1fd892db51cec61bb8f0db4fcc3a33c5db344390d71c791a69bc90d63f3a46676ca60e1a886aa39282bab4f6d436d885a66606d3f17b90be4745e8f19c8c4a7a35cff1d19cfe1d06d3b3bb8fa53eac71e0d08ace2e08ec21db8f3a3e0a6de49e928248d902a4188f0e983839a39d8fa99b7c2369a3a6ddb4dcbe6b4ccc0a3ab6d2f045839db4ac096a656acf2f5aacdb49c6468bf6d232f88c063ab6d1f13b886e32789adb32cbd6b326d1b2fc8c063bea5f178ccbf21fb8bfe1fc9e31b45cbe62fd8cf5b44c6f66e06d0f05bad05b42c56a3616d07033822559ac1420ac54f359a811253c6a63029aa61b40c7fa045a0a1b3fca7e2be6cfb02784c5a77cf0e48d82369a3a9dea165cab0429ca9b3dc16e0896cf33978ef9b3bc4de13880ea98059b313980ea1b1493f124849a162493724d8ad224f56df5b787221be99b1b3ac10a3309f25b39ecd63138b323d78d7db38cde23309999b37c2ca1cf6cdb2aca799b35cc4e34a8d7db34cc52131448301f8c36204912641e8481b33cd2e35f6ccb2fa8d7db31c5ca1f5642f3daa42d5b7d66a1bd96ddb30c6fa9ea6cab2f68bfa3ab6c9f07d8989b17eb1aaec6c2f0338145afccf3aafc68f71e3a8f5b09c566076698f315809a95746b7ac6a98d1acc6b61ac8aa5b07cef23e86bf3797a939aeece5a9dd6b1b2f78bfa35f6b13904a781ac1ec6a3e26ac326dabf1aade4ba9e6589f1b8989d076c1760766a93083aa91a88c5d21f469a31558741a65cc5a131589f3b0989da63cc4a3aa69871be8ec646990d691986a239985e219a696b21c89ad938cb8a218a4e17faccca2d287fa7fa69631e1a485a57c70e3c3678f3ba8c0a9e369432198ca9a4bc5ca1f1691b1e387c5a42c4b6166689b3598c0da20c7861f2686b1e187c5a0ec862764680b3b1aac1244e66a92e8b562ac8e7628b89127ff67c727687faa578b9d9e3c862a269d9249067773168ead9d7c77e17c87c61afab1a19849132448f719d6c49219867377558f819c9e8169bdab859b9c01a007822561dc76e4428a6261d662f23781f6103aa0a2624ad72b5aab549bcef621ba4e5442cec21db87ba98b910a2bd926d9b7e99a2bda8599a9cace1c78f1572acace72a46c31b08f719a5cec63b09be1994ce7a39d9b997f5df0a7ee8df67f565f31fb8a162a965a706d81c20145feb2ac9fe9968c5fe92b65372f68bea33f64af0d882cd91fca8a0ee644b0da80f1904c49e12586c98f2ca2a8f260df23488ca813cc429575fff2818b4a44d53434d0934601453234c993220144f0b3c28a5e3c65feba468f194dad36a4db80517f8cef23b986157f6cb561fea6797f4cb7e9a391962b9a99962bcb4a62b555b1259559682c4966825fcb142aca97e9cb46af15f9f3b1ac1d7e3cec29dd5f873a1a6514b5c34a4b55f7b2b3a8097dccacea685f6f2aea98d7d6caceac15f372aea7357c9cace97c5f170d6a9695c5d7125c55f0f2aaa9617c0c79aac44fcf2b3a839393cacea614a0f2838fcd282ca0a39351a328291a123bc7e623b50131f8901179bcb8e79b4a473158a457bfcf3a99f5ef70d9ac25078c1760785ef32b3a7c57bacab6a8844af2e3a6e5120c48212b481701c8815460cb7e)))) (q (q (q (packedGroup 6 0xb9d91424698ac63c18a72b635463984831a0c794614cac6b6b2982fe6c182fe1ada85e4ca8efe0dbac66518956a2b19812b7591ba469a7926758ccab5e59d73c28f063b0adad604cb6a399a6c6421ae5668a970335d85ce16654639b2adea5188c3eb4c556b4caa85e0bf9d914cac36eb19a85e1ad8efe2da9e3e284aca60bfae6a4ca97c65d78b4239e94625ffadee492a6c2b1f98062e288f2b23ac929348b32403a58d518cb6a284a6122068142b77830e2328a8e96c817223eae054e8c75a6e646b72ee86b53c6c85a26c88a51adee623c693a20bf8abe2d0946255a86b66009c2a7088e761d6add66e591b246d91ba9a3a66a469ab0a70ca6266719f9e6f246b74e88f1a518956a3bf8abe0bf8b825c083ceb7591ba4699812760a2ba1ada2b23569bdaa1c99d5760c2fe39d9b01604d8126dec142a3258132afadd646d8b429e4981239da7c62448f3a7065813711ad3e7035703602ae4660481422799d820b483c555acefe0bf96f25c0ae225be54632af8f1a0bf8b82b93946255a98026f29c220d68ec62818e767c3add646c91ba7db9196469a9b6701556b2af956ab759b7a7dbd1b692e91b208d83ce2d08abe050ae52b6f81ea0b4840e9e6835a6f45b7b2afadd646e91a62d09b0239da7c66f1a872670556b602ae465f881423b1956a1bd975d518ee4e2af8f1a0bf836e518980270883ce39d875ab759b9646c91ba08d91a617ca78a98d9c063c18cca67154630bf8efe5188eb2994a2b9518c36e2af82fe9e2add646e9b7a46994616ded9ce7db99c1518cabe0bf836e9e2ae46b7591b208d83ce518a28617ca6368ae8f0614a853614fa22e899a046316808a17384c1518c2fe39dae5e7034f1b0bf8efea1d9462b96a95e3c69c266e78d5a39ea2b2b17a2b93c6cb5e4e882fe2afadd646e91a6b9f8f1a6dea2867e786e26655b7b1d69b793c6c36e9e48f1a9e2ae32b6a4f1b3c68cc2b5e6e7f1d696cda57d3a2518a95e0bfa2865a9831e0f18142b8cada1b9ccc4e312a6c5b96d462b9c6a674e882fe2afadd646c91ba08d91a6a99ae59518d462a1d82feb9ec75a6ab6a670f3ae7a050a78aa99ae51b9eee7a39ea80a669adee6f16e7b6e49996aa19b79b96d6da5b38e7aa026e431d69b9db5ec75a6654f1b3c68f1639eae41764c75a6e45463a1d93a20bf8b82b5ea95eb9e8abeb75ae5a46ea696790ae7e0c790be0ee83c6b6f833a2a7ada229f885a5189fa61bd99dd518d4625199bce764a781b9fd6da7e99709b9edbd61bd99d1b96d3a2a1dad7aa5783ce0bf8abeb7591b208d916ab93831e0eeaaa2b6f833ab6884121d88fa23648dbeb9686f665b6e5b6f2aa9a6f36e4f4e8ae59b5ec2fe6c193a2a1da95e0f382fe2afadd646c91ba08d91a6b5e835a3b1840e3c581eab939af6b9dccca65b6e4fb9481425a96d7b2afadd646e914246993a20bf96da6f2831e669adbe6f189da3328f1a3c58e6629cad7a2956dbf46c82360f38142b9483b6a99c1eaa99695f0bfa85e5a968774e882fe3bfae6a58498022af8b42b7591b246e916a469a8766048d5a8aca95e5f1ac5eb6f695fa17975e7e797e1a1dcabea1d97c639ea80a5f8975ea57ae4e29c8ebe1e68fa23648dbea949805a1de85e0c7975e5f8a83eaa18caea1d97fd45ed17a419840db9cc2fe6c26e6f2da8b31b98c2fe6c153a3b9282fe4e88d8eb9883427b49b014e8c2fe4e89b05b9ac2fe60353a30bfae4a0f3903a4e8ae560d091b208d840e07a91ba9bc8ace0a880f60e7ae631c8996db95c1ca68a53a30bf9afa0bf93a28a186fa6b453a3b9282feb9893a28a1872267589e68a953a30f38abeb7591b208d834210381eaa0787621d691ba9bc82feb95ae521c880f604e812e0e599964e893a696382d217ca9229eea2a601489b676499c9b4fcd5ab4facca8ac6e67b8c9af5b4fcefe3568cbe8acad3e8aa6e630bf9af6b97c9da8a96e5b0bf96a5b95c3ce0d0840e07a839e03dae530ab85ce68a6e4f3b09819b92c2fe5e76a3b237aa39b91d80a7db97fdb90cec26ea6e333bf8d028aa8cbe33299d594aee32492556b2d08abe55aa67a0b487f694a6e3f49eae3b4698f05b7bc70eb7b6b130db83c6aa8ab11b8de93a995adf5b8ce6c2b7e6e072068959974c0e69746d7f3a585f99c0cb429c06cdb17187c19c9cb429c96a8f03380515a0cab25a0501739d90157f6cac67f66a872b1aa85968cab239da871613c19e83b521f06787fa48750bf0fba5a13f2c7b68a14fabaa389591aac3160f142ffb7387aa1018bba0bf8f761dba28a1d587a6b5f92829b0adfa49da4ba1aaa85e98e82d2b7d984d1aaed7e4a0a6c2b7e861a17ca2721238faa58942ff1d5ae320bf87561aa44d32afadd6472911246e91a646c90d208d8ec61bb84d11aac6aa1bb97991aaedce1868abeb7591ca44491ba46991b243482365e68ec6134c7660d690dab79a4621aa8f161ee841a39a83da02f8c7214285ee42f84d10bfee06b738676a17a62617ca2721d58abe) (packedGroup 6 0x5599a3a9179f0ea5291b246e82de0bc823646591a61038f0607d81ee07c8885badce762ac8a223bf836e1d69a221df85f21af86c63ba8ef6bac846668ea94a0b4ab63ad88669bacda0e0f06eaf39daeae2ee9a39babcab291791ba469a70dbaac77e1f26ea72d18ba1b8ecb422af8ec2a4e9a52afc927a37fae399d2c1de9d259b31af8bee3ba99b1ba8c3821b14a6f1db8a6dba2c36e3b8a41129be68e08d8a6da6cc41a1058a62a6c6b5345a8236afe687f168ab51296d05ea1f917229689912b4cba62ea8ad2ba26c9f2d08ba529dca7646cac9d00dc0360108225497ce9a4976cd71158bb571ecaaa71e64af0fba4ad28bcaaa28b6a733baaa7162bc942b354adf2ab98ad02ecade02e67af2b0a7adaaecac6aae684f1bea84d22ccaca22c4013123801192acb5292a41d328481d19c8cac69c869170d2a91554bc6fa54b6b3b2acab399afcab69af6af32abaaf1a39cab6a39513f26c913da99caba27d81f6a9948f723d8d45ba7c656ba6ce5a3ad6e9716a8cc609c88ae07aaa2f2158a72a8b89adba4c40e07d9b4d6d2c1f66d26e8f327a5fdb9fc35aaac6c9f07d89d2b9f8baa2b68ad22968416a82ac9db84c182b846e8b2989179ba1cada2e9517b07d917a2636a4b07d89d2b9f8ba61d891b23e9823645a8d92a9259eb9da99e9a99c85aa99664b1dba6492bdc9d229d4a6f105841a2bd8a6dba0c9f6b1d6e7f2748ba629d91b1b9dccde21988c5b9accee3cc4d6f35b8e4548cc9d207d8aba481885a46caa6645a92317abccc67ab59eb46c8ba5555d55604399e9b99cede3378f2db98e6f60e5618b3128eb5834e0d2096a1897b2cf8a29c9ec9b97ce664826e4f40aa6f208d91bab936e5b21b89a1a5ac8f2a5a6e47042ae45b95c9feabe6e539b09062b93eb862b6a859b92cac20d087723b4abc67558ada91e6ab33b4a4799c9cac29c9671b2d0a71a27faab24a064b3045a4b1b91c6f20e7519b39b8e82466690f00e80461fb82262684a7745a823607d841a1058a76a436e430d08419b8ccac2b756d5bb5696ce1b896d9b7fdd560d08abe3b0a6deb7f6e23339ae21076c0960766a33a8c83bdb88ccda3036e0b3cd8f71b81c6ee1d987b9b7bc8fa0636deb56489fe6d56b67285ab65b79cdbea956de335d8961ad8eb621986ddf27f8ba9b6fd5d62749c09b6bc9f627095dd92bc60a92b675b127a759436c1320ef4a2f2ce8a2d134d0da1346dab03d83bdb63c7123b08abe2d0a7ada95c8f226969b72848b8a23cac92a6d67b32e2a7b12bbc9d207d916a08d8af62bbaa55b61c8362936d3f172855db4cc5caa1a6ca721b8ca9a93c1f6a936c8f984a6caa21c2d2a216c673daa41dafdca9a03c6a4bafd89d2a926bfb07dabf9b17c722b036b8b35689361f7ab89afeea4aafdca7626450ff47590fdac4ce763c16ad723caabdaadc10e09c6a67417823645c91b2afd8989a94cb8ab24a72da6dec8eb61672f303a4d29cb69b32b68b9da57c8dea47c1f6a95687f417823645c91b2afe678723cab3d3c2ce7e9fba7863c2687718282cd9c5c9c29c5ac7d829e0a68c284fa8d1685732f9ead928cb469288b719f1ead628d679b9b2881aa1f674721b8aa56a7da9e91765478c68cf5679d9e631fa545350e6323506637330a83d7dbc3620c283b57a6c2ea28d5d930ff89351ded0f61de5d83399ab25714c7623e95c472459ffd710de9a3e65c2b313a55d665d996599870e5b359971c487226655c230b2809e0cc4fcb3f2a265291c0a22915c1327c8ba9703ccbea155bdb293a91e9b35b9f216ac7646c916aa945b7b1c6871e59747071c1ade1675e04688b84fa88f50bf0c290bd61dc35a1d98419604c31ab8254631698cc261d532bb048e1948ec2f2a3e454b1418549436c7062af8766b79862a436488307aa4951adc2fe2e086b64caae4eb2994626049c5248e9bd60d68ec6b298ab239d8b4e28199d67048cbe3c1aada48d9196220a2a5675cab239d8b4e05099d548ec6b6b93aca60bf9812b92875a6e786b6b93aca60bf94626049c524ca8e76b929b7a7048cbe2ac9bda48e8f063b0a62671658131adae4a4ca8ab22d382fe60454630bf86b64ca9462b93aca66c15bdbb29948e2ac8b4e92ea79a0b490beac481ba55a59d7a6c8cae3c183c648e82d2aad5813b7591b692eae569e6956b0ffa101518df0e1fdae562578d7668a532b1ad82feb93aca64ca9c426028abe0f3add646c8236b959462711956a703966b27ca2a555ac1420a881ea103833a9e254630bf86b6b93aca64ca9c422afadd6b9591ba4699462703956a6f4aa86673556bb93932a0bf980a4e8ae4e0db932a0bf86b6b299c426028abeb7583ceb95946270391b29a3823698985f255a9c4e98d8a9a8a98f3a3df89c23648eba70d556b0dba62617c9c4e1b1a6369d1546359a9a294cacefe1ad94624ca82feb99532b1adaca60bfae4a55aae4255a932aa99ae4955ac2fe1adaca63bf94626bd8b6a0c7a6ce29387f66c18e662b182feb7591ba)) (q (packedGroup 6 0x63765ab01ea5a9745c2ba74555eb247825e57a684f2fe8eb54a1ce7a54250670c7a5c9417c34aa13498f4199286417917207d8d9e263702badeaabdc09c466a20401703f8015c08c47e11e8366a6b701f2848aa61b38f2e323a54dc06e8022a96c2b3bc86cd9c5e7167ad687fb0aa87dc05c03a011822d626cab239d8ec26265fc337b8e027f070133da9f11c03c2ea28c46b711d86b50d1c0b20d18395c02ce76a5270073b6aa11c00c5c6bffc4521f06ffb171ab75bfdcb527a66b03067a95e3ffab01bfccea29b46fef020814abfac02e0756fe72d482ea1006fe3272a97dbf7cb5a0679175bf6cedaa856fd79f0a6cd10dc3ea0d9844610d6fd30d98446a4c6fcf3a88a51bf2c26e2e96fc7a579041bf0c33a0ee6fbf47c8051442c3421c79109443e6f24436fbb3108f21bd1cbd6321af456a6c3ce6a66edb316aeda1cdab9e1958e5a421aebd951cc469516fb7316aed98c3caa622f83c1842c49e12586bd4f2cc1e4f260a7829a30e15ea151829c58215fa109128c4a28b1851682944a3128852e8296d6f1db8342b5b6fb33b08f89b4ec4e2723ad39bebcc3a35f6fab2da881a2556fa70d8830a0ee51174458ba1be8c5f21dfa8b61cd8666be7e51e1f06f9b945a6c595accc295a6f970908395be4c5ae5676f8f3da8e1dbe0c36a498592f30a992d57cd5f2994ce765645c4b9949c4a3a19ba568eda3abe0967e2ee977e119af89be0ef8268e5cab330872272a6f83be0977d693caca69366871e5a685be0ef82be2c75668a6f873b8a619be0c38a2ee87aa49480f9bb9eee6b49c79e0fa8f561d06ab333d8ee22a964371e1aab13d3ce2a3d3642f90ba435aacdb6a5ec8f3a1d887821df98d66b9835a0f3aab14f0d3c2193ad25bdfc77e9136f7b04c813ea68c052963a9a1bddcdb2aaf441f21689ca07d841dbdcc446a1e6f6f1138bb9aaacc0e33da4d23a48602aaa5d2710a9d25a79c45aa796f6b36789d63ce9d8a483af6745aa68ea38af6329c8f7dbd7cee21b15a933569a91bd6cac29d05d971dfa6820dba8b63b885f29c787ca3cb8e9eaeb8c927656f572798ba5bd4e63aa3280860cc6f4f3b8877e0db86c69c7a84230f9691bd2cbd6324af473ad8f29b81c4721f26c7b3b5a44d9cec6fa9ce443fb1e843da60ccca270968576ccabea6047670d087663b1ae061d49db1518c71a5186f43a5c8c0d9a0cee29a06f3f03b84e53d3e63e3d3aa759c5eed246c65eb0da81320f0439b0d286fa0e665132a283bd6f6caba216a7155c3da766f655ef06f81ce0145557555a1b618ea1bd555c636193a28153cd4f2555811604295ed53cd4f25c34077345807548bca2a96a922e3a262eb35d895d877ce2e97a61c794484b1191c02e007814d188e1c6191864a188a1dd871e1c6189864e8ba61c7871862a8736f3b00b801e0516f3737b90e9bcccdea43a6f2f3948e5e19b6f2baf9abe22326f272cb8441693c6ea6936f233108cfdbc7c4622ed67532b2a751bc6e5b2014813223251530339151bc5c5f2a2d86c6328a54dbc4c4662ed695f45a82360f3a95da62c36a111821210c58130508b6a206a61260488ca0c3a5b206ea9898bbc2ba0be61e313e851e8cb61d3878a1d2189a2ed878c646188a1e1bc3c65a9136f0bb32a5e9a55c3cea558ba5bc1d88a35698795a1cabe5a16f031d698e9bbfcb462dc904646d8ba5bbecb56af06ef7b3ba449bbcc75a6b06eef2afa95975ac3ce75a6eeb1179e0daf0c8de26d8d5aaf08ba5b35eab609bec2a09b621bb35a219bb9c79e0faaa129218aa2941844198ccabe32f8b9a98c8f05b1ec3c20ee80ce021ac79bb8c08ab38cc461315baf2878a120cc599bb38999a3329badbb7eede8e78df28e46edf37e8df69056edb197acf9bb5c9d2b276c739f0a5c9accc01e08b4187061ab31af2c9e282c5e2faf2ac720de8441688c75a68843030ff830105ac50205a5a3f68e88876899a3e221989578ade2a78b8b31bb4d16a9a3898d7e1c7027e169df39da9ddbb3c78a1f26bab2daabaa9b46ecb34b8d261d06ec726789a621c8225bb0c02e1396ebf2938eb5baec06a0ff81a1badc15e0696e878b5a2f2142a2c1886e21a88885368896dbb0ff9789b35ecd6148851a89d6cd7896852a8946ad31eaadba9166ab72cf89ea2e942c70b18325a78ca122868eb5299c44e0d9a931264c9f6aad4977299897644d498f264898e29ca9e1a6cc21ab3584562c18b0e2688a9e10c67cf46e8ec20d2876a4354ad3274ab5246cae862b461ef2748af6296a1cb46ca9b145ec8de26f81f62d6819e0f3840e45e9056417915a401aad179fcf563e553cb226880d4f0e1ee192a1c90f8e7ce0f89e7d221d3c25dfadfa46da4ba688888659fa79668d91ba9bc835a4698fce55d9a421e191b24348abe3b1a84e9e785e248f995d221d77eb7e91ba469888668d831e4f28e66babc6729c3e51629553cb2afa70d4f0c75a5df4887bad9a26babaeb66898ec60d68e760f38b822ac8a064f093ca1178466) (packedGroup 6 0x508802a013804600e822ac48b0fe11c832a270914e4dd93064df82ea4da9daa3b6b00a0e1537707da179270cac22748b9e46c823600a804e0ca8b9611c803a05289c20d0aafe48c83ce4cd49c34dd93064df810e27053733678ed23df49c30baa0211d3d31e27093720db8ee22fc874e1df845ea329a0e1b3474f2708ee24dc9dd60db802a2fc8be200e84e61b285f21319a2e4e9874e4e65a2f2bf87ea1fc9cceb149cb94dcd4224c7802a013b0fe0ca93722739a2e777d14e50d537350b92e20baa2054dad3865088bfe2fc8dcac429381270f18a2e5942200a804e011803ac4889c24dab12a4d493221dc8ed23ce9a522aeb17d4dac9c20f3b18a50fa47650049c32e5b122c629dde5088b7a00a804e011803a4c193864da8ed2c6393723ceb1924e0914e17493762168aba270ac7e6949fae46c8762465b1760d292cdc64cd9ea7f92829b0903a2e692ce77c9375c63ced21dab18e77c93762aea741c63d3064b3b0fe0d286ea5a3937dc3fc7ea00a804e2daa6c6c3f9e6f2da8a4d104c3ce104833a79b718b2fc8bfe3d5aa76374914e777b0061d88b96c48942279b833a4d9931eaba823646cac7e506717711787d1777d422c5dafda99d9402c60931e777949e7a99302517b1879c193bd777ced23ce94121e09ea64b8903a46ca68e3df9ddec169435c60c7564c7717f4cd8ac277c92c9c5dcbfe2fcb176c5f8eda374a6d9c5ff17611494222ff8bf2372b1825279492273b17dc60f17a1d5b12a4d3b17f367a421c5ec7564d471771faa2ea1149a2a1faa2ea1d5930dc43f10e4b99302ad4d1b2a79e68e7bf545f0b9b0f25174a630faa9e5296cb460f389d207d8a5aad48a61c5cc04600eb16f08ba7bdc5ac46a36370d71c8b0d5c59ce76119a2b9c58c95625681ca360715f1fa87f22da8959c56d34656494aa043a9f5c55ce76533715377794d9c53c4460d9a789c52c4562ec7147c4e92d18bac1ca8ba714305188c9c4fcd76bea6f271e8a5f60dfaf25c4ec10e04293a9c4dc22e110602f0baa02dc4cd4222ff8bf23788d9e372a421c3cc7ea0b482eac3c94cdc4bda6aaf4712b27089ce4cd914e4d3712727092b5c48cb422d79349c47c532143a32dc46c44e2ec60c707da0c5c45d48611a92b9c44c7ea00a8046536b07e920914e36392c653081d676e819e83c710fb1f8ba64bb89ce45392fd93ac36679b533f00a804e011803a4c893424a7933e4cd834a1ba8ab69d4810e1fe90363c6e4ea3c667eb92092b9229c85a270a7ea0e788a63078716a5e710b367a1b9c41ce669f271031fa802a0139d86795b0ff3a88325c3ecee2c3970f73b8a5f1c3ccea229570ef9e4aa160e170eb3a8b089c02ebd2b656fa32afb0097b3c46600a804e7b3afa20cc70e72e1a5f1c38cbf200e84e5c37c452c2c70db3b88b920dfa5f1a09cb1e2c48aa59facabaa094fff07d8ffe9fa689b35ca899c35cb46b038a7a4896e9f316ae9dc34c42ab4170cf15890ddc32c78671070c70c7a611ac4caae32fab11c30d7a25e987fa5eb6b33006ab3144edb3e6ceae366cb498b21687fa2378f1a44e8989c2fd16224c56ab5aa965e04399715aac10a04496a9affc34a1beabbe9bdabfdb30c31e0ee69db0d28ed2b304c7f1bca285121c48631f8fd19c2cd7638f5a2f50689c250853c71bd97990dcc7824f19ea665784524f3837259f86f20d2a70a2a7977e68e8ac240e968e46e9a369bc839e03d8116a769a2dc2ec51a8cb70b73b186f65a170b31e087c9c2bcd9ebd967172738d9e9c56b5bad69281443c34a44370ab1da834a9d49fd240a70a70cea9ad443c10e2b286ea443839d9f4c5ae1da9eca9f470a349c9a76051709f0cba1f1c26c4f68da70971fea381c24cdd68ea68f30d28ec63f3a8f2393708f3ba860e1b1708b0c78a55c21d9d66576eb317ca8b61b18ef6bac6b8f1e1ab8db54c31ebfc5ecb9a3916a36789d67b26b0394381a1a7dc9beac067633ce8ec226e88dea7d8d9eb54a761c20d15624e6d53b549275a70c71e5a55167a7d88de3679166bda927e091a9c1460c2ea460707f1158bb92bacaea29f6fc70f3afc69ed6b6b2eb8cee9a68b623cc8a9aada67132b2a711b5bc85ab5b707b1e8ac1dc1dcb66bc460c7067a0c5c1cce66413706f2e59a39adac8c62348c56ada706b2a68ed6a7469cb287a9c91cec73a1d26f0f396af0da99cb0a35161cb88e852a8854af707daa662bda1c9c19cede3358f2dc18cede3b58e46ac88e41c17e03e61fa2359d9e76689a705b174affdb00c16e911677f117a77d4f2c1429e2a5ea0f18362b00406701993c935bcce635b438700e804e0e1a5f1c15e332148a321c14caae28d6a23117aa21298c40e46c8a622e7513f1fe913dc13cb8e723acee2c7aa75c12cac24b570472b0b0430d2ae45a6dcb6aa6d4ca31389c8e3288fa1c0fcc3e3aab03b2fb8cfd3c4c2f63c4703727aaaf93c4cb523c470331188bb9107c3ce10751abbb18231047c38a0474dab46a8da9c0be4966d2db4a))) (q (q (packedGroup 6 0xe1c1fe50e83860f6868e20092ea104802a013932ec40948a0ca82ea270468f4ac802a013804611392eac40832a4cb948a0baa4820759486067a0e1104c7ea00a804600ea48245381d60f692b2521947e4cb819e104844e4bab102052810e770a011104d2b2521819e1fa8d8e770a0f10f6c04600e822e2984387040948e1e08386a4b81024d2943a99194d67a992fa07f92be508802a2ff804e2fc94d23728d9e1a383da067841252e468f4d29ea64be802a01380460758413c3f94c60ca82ea88343db04092be50894d2275a1550e1c1024f741ff040b07e50c417b50c810350e810205eafda50f417b50e83861a38102507942226d8b3e237817a0f68ed2ac18ed205e89b62cf8b7a36784122b0834a2e79a5246c8ae6465885a07f44131048aba26d8b3e2e791b245a9e7607aafd24b844134b89df250643dbc36940105ef0da1d883da500876a05e43db26d8b3eab1a6224b881ea2b08b9e46c916abb49e7636781ff777941905ec45250441030e1941e50e868e040943605e936608fa6463b69422af4ad963e8876235689b62cf88de1f68ba6af091b246d8236456841224b94124a3940201c987691881fe07e83daac0417b50d8bfe2fc8dca50f9422367942226da421040d366508943a0e1868e45394a628288062978f82040943e0e1943a45394a605e94a251a8b3e67a417b45394a6b1d91b29da9401040cf824538de21c994120d0810253094ae4ef8b3e045871605e41030d08ac21f68da6368876e7558baab94ae4e46c91b646e928229ba64a45691429cd81fe07e898225f8ada0f68eca2bd93ae4ea928a1d388a6040a8fa1ff88a12bdc7160e78116506472750492e277593961c99f461bf93f5297e646453941a2ae941eab091b208d8a5e174943e4c792e2915b1761df9401297c5d20d0931ead7aae9201c8066e7941d282d41e45394a65088d926e7880745394191a3c38650e94224a9868e28288062bd8d9250889d22978edaa84876287b937aa30aa5ebb54a5f36494222748ad24de93863ce8a5d2bdcaf650f8f833b69e7d2bdc8062748f3a4d9ac9e7c591b245a941eab894029429419297cb3e237ac6abd98f7e46c8a5e2e74a77472900a09a4a0b00e804608a94224a989d22ff8be235f8a0a3b68f56201a19e29d938252f8b3ea924a772748af629d8ad21d8ad752bdcd5a4de4a0b2f88bfe35f803a011822a50889d22bda8ba86881f64e0468f50e83861a3474fa5e8c1e305892d1a3d4224a989d28a9874e50892a62748a0a9918af650d8b421a3abc20679351282ca0a1d3942252194921a3afda5274a0b2828b961ea847d2bdd4bec4c94c1282cbe22ff874e35f8b422e494224a989d21fa802a011a4ea7a99dd6900a41e2e981d646ca15a9a3892a2bd9485200c366011803a200474f1d3941250892a62d089d2bf68ba646cb1729a38af6282b10e3e0947ac0d93bd3e0c9d22d08ba646ca68e7bf9401282efda0fa8b920d9a5f23af8a092bdd4c27bf946d282c366011803a08b84421d8a93650f474f7a994224a992e21e08b422748ac2a3691b6456a4ba1d3942e2bd8a0aa4b93d9282c8de2824af7a4b930d282c19eae0aff51d3c7827a9b0da1d387ea2ff80463a887c6b12a6c51d3c7ea00a8c060138326185a79e293468f2cf9cc10e1d43a1d392a6508943a1d38b960e1868e2828f8243fb1224a49352296b1522748bf200e914e52b8af648c87620ce835a51e8ee213986cd4a4c74e1a390fe00e804608a942207d89d229d9da21dc9dd650050ff1a393653e0e64611e4a0b508868e201803a1d3804608aa179201c1f64d9468f1d39422011803a0d9868e200c22ea4c468f93a943e93a9ea62748b96c488ba646ca68e2e4836697c8ebec3687ea3ce8f823df8762367b0224c281ea453868e200a67e4cb948a79b831e1d69449200c02a013804600e88011a3c9d200a804e011803a1a388034c88756519468f2aa8a063ce8b96c488ba646ca68e3df8da63688f8245a91ba2de87da99f929651f885ab28919623a868e0d4835e2009ee26f682d2b6a480320088063f1a8fa4668a090e1d2e250e90fe1d3803a0e18046c5b9422c3f874e0e1802a013832a00e814a011929251a932251c810e80b52932b089d22e5b1222e791ba9bc91b22de802a013804600e834a4a493424cd8a06216afda4658ed24d452930d28ac22deb04a4a482ea52a944e216810ebf6b0f23b49d0246552930d2ae469c493a943fd43a0e18ac250889d22e5914ec36b1222e791ba9bc90fe6ba834ab9193b943fcac250889d250e8b960e1b0da4c1b1222e791b692e91b29a3874e11fa6461eab0fe101936a7b28d9e2b087da00a804e011803a3cea9fe4dcac6e3b38eca4c8929251c8776239aff63a090fd4dad4ce4d4947a0bab1854c2daea536a67e52453070e1b0da4538ac250889d22e5802a013804600eb122c3f8b9e0ca91ba9bc89c24c19322c1193094c1c2ea51cb0464ec49c3508afdaaf49e2686e43871d38b96) (packedGroup 6 0x274b125229c806c2c845204088a6270898d201f0b2114804600eb16ec2c84521e083ea10781023bf87ea011803a08ba9ae2a8aa162018a0a2978a4d201cbf22ff8dde2019421297f0b211487820fa841e2e4810250887ea2ff80462fc803a08ba9ae2a8aa1637792e2297a6c6201cb0a2da88065299e269084a5f3998a5d120e6c61978a4d107c10210784823bf8bf22f88cf6298c5d2add498339d94b5120c7ea1fb88c5107c9821208e660408abe50887ea00a804e011803ac5c8a629b28a569b182d22cd8ada2e791b646e915a469a6f22b9841e4c8946e237819eae04ae72af839a4ab4adb27489b64ae4a6312081025088a62274a651298c982120802a013804600e8a624d081022af8baa46ea6f2c5c87ea4c986fa8f28399298f1722608482040903a46ea6f22989592a8f92ad298cb46c5c810239d9472abe93b1260c4820408abe508929a2608e764bd49832748e669b292ca4bc8b42237aac206791b63da9a79120c1023bf898228292e21e083ea1fa8bfe0118482ab1b0162b68ae62988a4d2b9c65ab368d3d2b6c7ea2ff80469b18a63ae7acda157448304087820fa8abe2e494221fa802a013804600e8452c5c8482297a61229381d62cda79e2e8865646d91ba45691a691993224ab946e27488de067abc224e93d66ba8d4a1728599297cefe0b4865a1cf8f56b46833a2979326a769351297ea1a48987224e74483288887e2af87ea00a804e011803a9b28a569b181d62c28b367508ba246d91ba45691a691993224ab946ebf7819e84da10e1c88481282c7ea00a804e0c9ad22295498304094224b8898211489c2c5c898d270c1022af88a291791bac5c91a69199325260cabe99d898e2ce88a226093264a78ec61be89d25a2498f51caa1a4d149831e0aac61fa87ee232828aadd48a704092f62af845291791ba469b1724b9a8724b448a30baa949200c7564c847db52794ce4d4a9c24c0474fc6094111c9ce7652a468fc08aac5107e4664958399104c79e0fa804600e8366bdcb1350f6d4aa4cd946aa8f92ed08ac5f2ad8417b1fa802a1fb803a2ee88ca11a84660514103040936650e817a2e19422c60841208a949e3b6b00679f83dac39b0ee1d88d92453833ac0c932e51f841e4ac422b104b18205e943a508a6464d483ce1c9822a920914e530874e52b885a98b868d08ac41250ea64605e822a1c9c33a0d6b0fa51e422b50ea646104817a4d48102508802a013804600e8726a34af1208a92c64c0b10207d945e0caa1691c9d4da2d994c245e868f1ff92c5104f18205e943a5088bfe2fc8be200e8f761a38b622d987261d387da200841211989822298dca33e84ee3cc8e662288d9e4d394ca4b0904e4bf48a300a803a052a0ae8f4a34a14388a1260cb623018be29c7833e3ad48a71a3872610487da200802a00e817a119814a0118b66075810208a9422c60874e2c38b0a20187be82c88a2229929a07da0d1229f13a04592b5228f1464a848072ff80461f1ad3e1d0441305e868e00a80462d98802075803a040822a50884124a9a0c64c7480305e87fe1c947db05e87261f687ff11a8bb91f6c17a1a38be22ff8b6650e914e35f8f762fc8dca1c98102508802a011803a08a81d61f687fe367934e52fa0c64b047ff1faa1768aba29283f81f624a92b91f6c7ea00a87ee00e8466c50474f1fa802a1fb803a2ee846a119b1421d3b11627294a11d3c9be26c92b51c9c17a1a38b66c60943a50894861c989ba26c9492453947d1c9f18205e868e2d8948a2818b364cb83ce5088b7a3ce8b6652188de2be91867ff927645b943a1d39492453872651fb0327708aaec0392e91d3cd9ea388a72a7f4727508b1824ac81f600e8102011822a05e943a1fa8726920914e51f9dc286647273dd94222ff8bf25248dca367a1a91a3cbae05e44172ad8b52415a4bac419e99104e48250743db50e8bfe2fc8eda3749e7d0e1c3ce10541ff275898d040c10250c838607f943a508802a013b0da0f6844ec40832a1a38726104874e1f6afda53647dbc36942200a8046920914e075933ebf687ea5309dba51794b11d3efda4c04413c36844e1c9b1021fa802a01184124b292fe4bda48245381d64bc912a4bb4413c40b0da1d3934e92084111d3f0da1c9802a013b1020ca87ea011874e6ba9472920914e0ba81d651ba8a651a474fc368726c4086ea0d287da1d394c91f6c34a1ba8ed2c408b7a00a804600ea48245381d605287da52d9c9252a47db0d286ea1d3e74ea7990291c9f1024ab95924a6929e4b0a7ea1ba834a453a6be4ad468f50e83da113b102c36838607f94222ff8bf2378afda372b17a367868e4ab95924a6929e1da8ed21ba834aa6a8f891a3cd9e00a844e013832a88392e21d393260ba94710f6c38607f943a0f6868e378b17a2ed8b0a788468f0f68bb6c369422200afdac44868d0f6c3dac369422200872616baf6a2ec92f251b874f1baa7d11c9cbb61d5868f2d98b624d392ca104d14e4cf43db1d5929d)) (q (packedGroup 4 0x3018be20408efe05e92523aa417b05e87ea79583da4c783ce04094221c99ece201947291db026533480704083da4c79422c5987271fa9e5600a804e0ca88064bb872652a82ea413a1be11a92b5201c7ea7958806229a48226048a71ea88a6920802a1fa9e56013832a4bc82ea413b11686f48a71fa9e5692094b5201c7ea7959ef226c880622992f6c56846a8a848a726c802a1fa9e56013832a1feaade8a5a1fe067846a0ba9299201ce7626c92f6c56846a8a948031bea7a5104d40255d943d0f6c3da4d9804600e841299d88a69ef442739d9f8d104c1024d9841220184262ee47db2a8aa15109caa20ce845a109898ea8487da1d592c91f6c7ea1c788021f6947a7619e563b1a885200c02a013804600e88023b087521da9efe4359279263c45a1fa92ea519932e3b186fa7b4948a761a88679548074d9804600e88061e7a73ea6b88a7115822d201d3662e481023bfad19104d3662e481023bf836610483daa19ad190f6c3da50c441310493650f6d3661d39ea60f6441f3b1834a46543db10781022af8b92508804600e8782c2c8452201898e2ea91b246ea6f208ba7bea6b88a60f6833a2a889c2040b0eec5549c32168abe2de8ec24658a0650b498f) (packedGroup 0 0x17b)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,58550957),(4,3759428843260194351155),(5,141381939357200257403511378953),(13,21918982287),(21,14037734197265),(25,22279223282185),(29,40025478671),(46,134101095418602099125646109675367433),(62,14591656800320),(64,54101624),(71,4761189365385006084),(85,26883465353),(86,8670639496175239),(90,10351223251427879),(92,8811378329066123),(94,30253090497),(97,605631542721451687497252506),(113,1894291770786889143430),(116,4511425704892637325),(118,14041767813261),(119,27425579149),(120,27425327757),(121,17487022118055),(127,10106657350368785),(138,8742382893623956),(140,27690344591),(141,211743),(155,12425587352411148),(176,33484298981),(177,12390349482628),(179,12252775786643),(182,105399300703017951442242114054),(191,21506589215),(192,4974933052108577284),(203,28501422229),(205,9859944751048721),(207,29712805557),(209,9857674859519495),(220,13285986214455),(225,19662099986958),(228,19248976242696),(230,9859951067148820),(232,62215821),(234,4439367421641697929),(246,54101534),(248,6838228195553937),(259,19657937923086),(260,8950255267922463),(261,10115471698573849),(262,19662099983374),(263,3811435706829984263705),(265,4476745099029048),(267,6730611074864262),(268,11016497343630),(269,25543127697),(270,8389839745768521),(271,1792762621751404081814),(272,13078081645710),(288,15146924731045),(289,7335878853892539431),(296,4185192348235354633),(297,20073077033476),(298,62738054),(299,17555867407561),(300,20079522630148),(303,32930617509),(304,30646815364),(305,30648912516),(306,20210784423430),(307,62738057),(308,8328092872223),(309,10351222039006726),(310,17212950832821),(311,47795846),(312,60386471),(313,60378758),(314,52260007),(315,30917873286),(337,78140938),(338,20218437193225),(339,10703691086586408),(340,40024692234),(343,31452124810),(377,21035421296146),(378,21043474884659),(379,21043474359826),(382,17212682104501),(389,16654588274322),(392,16791486146613),(399,22053726261),(401,26881365641),(414,58550961),(419,7894519030554766),(422,10911423485731878),(423,47795855),(426,12459740303493),(428,7825388319108787),(429,4041991543681511967),(431,25549431974),(432,25923647756380),(449,12389938659897),(461,49898666),(462,2310084218940546442394),(467,100032),(473,4261783183310361),(478,26748804693558),(502,66928279),(511,59081361),(512,2183829455355263513),(515,11406618723912196),(516,11406619797654020),(517,22279762250253),(526,4132521344844763269),(528,15696548434117),(529,14595962014340),(530,15695473642116),(531,15696547383940),(532,31865277069),(535,5984762471740088844),(542,2273100658112850898054),(544,27836912143),(545,8739011609836641),(552,4088064785005081),(556,1551520861901215186039304),(557,4439755275991616150),(571,13694015496033802),(573,8812479994763946),(577,14183645927050),(579,7894515137976969),(580,7516304999544298010),(584,8671254341561479),(589,11688643994617868),(591,23667754636),(599,31729223820),(602,16448427742887),(604,31452124807),(605,3848347807923899764250),(609,11759150178276422),(610,813190783305485917192),(612,4903334301642531342),(615,31998186694),(616,27836124302),(617,31998186638),(618,31998184590),(619,16383071587470),(643,14675322630318099),(651,23380216818244),(652,11969020535539732),(653,11970670340647444),(657,32935873173),(658,7755215367590425),(659,29583837332),(660,16797136153241),(661,32805062804),(662,3876957330356753),(664,32397147793),(665,30240748174),(667,28398206598670),(669,12425583190874120),(671,7588219999861902358),(692,7572182285841),(693,11689678545656332),(695,23376050819604),(696,11757294752402446),(698,7588219999858734614),(699,14539611208171025),(702,7570346339377648666),(732,9999031630833676),(742,24204447889481),(743,24202299093072),(744,47270115416),(745,47270115408),(746,47270113360),(747,115420),(748,59087520),(749,59095200),(750,115360),(751,25028950543948),(753,4475093408824858),(754,61165190),(756,7173748923172946978),(776,20080193718788),(780,40026002954),(799,21489275417),(808,34275421351),(814,50687664),(832,33349030600),(833,8742243837465118),(848,12428414002948649),(859,16592183595696),(865,32274487468),(867,59091616),(874,13694432249957454),(885,34154340046),(886,2142998696647255413286),(915,19257708261896),(917,17281938987700),(920,17212950832818),(940,33350330548),(942,31998188230),(962,4264467271543325),(964,2183901133802596893),(966,7659221030466258952),(976,8326479624729),(979,4602449121285595810),(980,17556937735330),(991,26267917806702),(992,66974446),(993,26267917802558),(994,26267916753982),(997,34291182830),(998,34291182782),(999,34291178686),(1000,34290130110),(1001,17557085609150),(1002,3970640873626081412),(1003,2106482312537493481997),(1004,7081983121665035268),(1005,7154040715702963204),(1006,203559),(1007,7172055114212445188),(1008,204595),(1009,7298155903778819076),(1010,46219329),(1011,25854790888985),(1012,7335878509758284834),(1013,1044226288683509637134),(1014,221977),(1015,137993),(1016,203529),(1017,150281),(1019,31869735622),(1021,207629),(1022,199439),(1023,7424717049151896081),(1025,217873),(1026,221969),(1027,27836097159),(1028,13799293733342726),(1029,8330245610057),(1030,203541),(1031,204565),(1032,28506688165),(1036,4263987179180569),(1038,47270083097),(1039,12426138184068104),(1041,213789),(1042,8172136432947720),(1043,4087232486191633),(1044,4476739046882841),(1047,14827767554403865),(1048,219935),(1049,16797807241881),(1051,201509),(1052,203557),(1055,10496525),(1056,61165199),(1057,51734693),(1059,199467),(1060,8425237270579340),(1070,199475),(1071,47526547),(1072,203571),(1073,21035421296149),(1076,211767),(1078,13833189533831),(1079,30646815369),(1080,4405037115917),(1081,61165193),(1082,12814822948522060),(1083,204605),(1085,199487),(1089,256661320673644413977103364),(1090,4476739048717849),(1091,1317342343380087313),(1092,222017),(1093,1750639672488634376),(1095,187205),(1097,207685),(1099,7444245549811274778),(1100,7498148007314492438),(1101,7516303143849202714),(1102,4584397541615893524),(1103,850138490570293909512),(1104,215881),(1105,8989158429780642),(1106,219977),(1107,33483494083),(1108,14175577119369),(1110,213837),(1112,217933),(1113,157513935385971025283458570769),(1114,211791),(1116,217935),(1117,5984022706571452940),(1118,2038411892534553617),(1120,4476745500867097),(1121,215893),(1123,4300479372765716),(1125,7444104811786046486),(1126,7281940867342173218),(1127,7011619336587609122),(1128,14680282805364274),(1129,215929),(1130,8387783135665802),(1131,208745),(1136,24602028168),(1137,20080730589717),(1139,201581),(1140,39487557129),(1141,7155734524663464994),(1142,8174891275718697),(1143,6767926818665001),(1144,7711229236749),(1145,187241),(1146,203625),(1147,271296174662301883736263684),(1148,16933229772423),(1150,47276409373),(1153,24202299085329),(1154,15594727956),(1156,217969),(1157,1750498381620848652),(1159,813190677333598021649),(1160,1792762621681473227908),(1162,203637),(1163,567765169637493801232900),(1166,72387552951062352637466172199942),(1167,1466518283259347250729497),(1168,6838365632402564),(1169,16524007542949),(1171,193311),(1172,115413),(1175,17141943347917),(1176,8670639482802823),(1179,8143080477519510),(1180,8670639491453575),(1185,6343098851670032),(1205,9857678894709273),(1206,3500820990655270020),(1207,11841933744778),(1226,12427863439482928),(1238,9631076203025),(1239,3416739779197465),(1244,13449173915704887),(1256,7472305203609629),(1261,31317904013),(1264,16789602857013),(1265,12523200074268),(1266,1857453452836433371786),(1268,8178470873831625),(1272,24204447889425),(1273,2001853407402401802),(1301,2291763998558476365876),(1302,5840647836106263044),(1304,4476745495630367),(1337,4473986771303296052),(1340,7472851217065993),(1354,24469110312),(1355,7508385757163033),(1364,20217629527567),(1365,32791144501),(1366,16661580728487),(1367,2236333553466789681826),(1368,3826102565609973824),(1370,21511551509),(1371,4367592538999445154),(1372,32795871285),(1373,8743639346719),(1374,16860746704533),(1402,1885175847345810840073),(1403,3699789372880132742),(1404,8740317004098064),(1434,21504508489),(1438,14173287538204),(1440,25854794574392),(1441,2183901135422660664),(1442,2183901960056381496),(1443,3418732771947030),(1444,16866929110707),(1445,8326479886873),(1446,8328098101785),(1450,26883400201),(1463,7471614260455481),(1472,8493544428872332),(1475,7755226541009033),(1476,15421656855129),(1477,8741145934869076),(1540,7508385767961233),(1555,5639130610416145),(1567,47795849),(1574,8743636204600),(1575,4476742139407925),(1576,4476737707851289),(1577,7471610895302175),(1578,1750498175462418449),(1579,32274486981),(1580,29980454581),(1581,8743636201492),(1611,1006285604487727158276),(1612,4511425704485265035),(1624,17074695002217),(1637,6767789379715129),(1638,8458017387631156),(1639,97443),(1642,16455824414833),(1643,13218600484383),(1644,32664809138),(1653,11429486858281),(1656,8949358694793791),(1657,539375486392450512864262),(1659,7895059513266784),(1660,7857613177377294),(1661,12599998100115),(1662,63037151),(1663,20217226874383),(1664,17479216168488),(1665,7261196034015247),(1666,16661581514919),(1667,60378761),(1669,3500680253165605508),(1672,47274013),(1676,29975715855),(1678,88160),(1679,8741143392639134),(1682,50684063),(1683,9856649445257748),(1684,1173570163732780195902),(1686,32397160081),(1688,4349364626790890648),(1689,1173569424516829969463),(1690,32397163665),(1691,548792224456107534854156),(1692,4185192351471292457),(1693,29583807109),(1699,12102154865161),(1700,8458840944453709),(1701,4349364628535721112),(1702,10076016906877465),(1703,8328098114077),(1704,8458287431301645),(1746,8739901728104975),(1758,20432847417),(1761,4476027610784361524),(1771,28367202948),(1795,6633563740602405424),(1796,24204447887433),(1800,14592735267477),(1802,16315023723140),(1808,4602484304986602658),(1809,3848347209169083053069),(1810,8740318624148032),(1812,17557085609023),(1822,23380216818196),(1827,62745767),(1829,1803271984679754250),(1830,4584466533044534426),(1832,27690343953),(1834,2183901746365739537),(1836,31854774925),(1839,2021204811648344079),(1845,31320526473),(1849,1958964517782580133918),(1851,1533409089457764889),(1853,65619610),(1855,4584466532908219546),(1858,58556597),(1859,31317904009),(1861,21043877013013),(1863,61172903),(1865,14181894275727),(1869,27690344069),(1872,8809174059529365),(1875,8740318607605800),(1879,4530145099213014178),(1882,1750639123539704334),(1884,8740408933917),(1886,2292127782252592669),(1888,13246177254617144),(1889,30254925972),(1890,12955629013721105),(1891,8988952148429004),(1892,5984585725244357141),(1893,2300661701498616759440),(1900,17077420606),(1907,16930540702879),(1909,17140997254809),(1914,34288803523),(1916,27028959889),(1920,997874819449475834380),(1921,4511425704497872555),(1923,25949454481),(1924,8808554107843733),(1926,19669758524954),(1930,8811238461092944),(1931,4602480794112179866),(1932,17487013709454),(1934,4295746323640275024),(1935,17072014067353),(1940,33349014211),(1941,32808217284),(1943,26335964616796),(1945,1173569987810915810359),(1951,66972910),(1955,8742039295707284),(1956,34273585814),(1961,50675353),(1963,2039433621913493545),(1965,47270111824),(1969,4294723363639204996),(1972,4263157702078998),(1973,34289608373),(1974,34284602015),(1978,45656336921),(1981,13288402138265),(1983,51304497719),(1984,34273585818),(1985,20073077033485),(1987,16265816644),(1989,8743762542094),(1993,8329029759496),(1997,6777679272678298168),(2003,62738063),(2006,13237654560985625),(2011,12459740309128),(2012,8330640372232),(2014,9859944751049745),(2017,5849893581334),(2023,4265087366884905),(2025,4475092870118941),(2032,8389851825363505),(2034,3947871805906959),(2036,3811544745261477166102),(2037,4295746328354415212),(2038,4265429349732920),(2040,17556665624210),(2042,2183829458319077417),(2047,7516303142908367898),(2067,16040145816196),(2069,8174203805159465),(2072,8742248285587529),(2089,6239536845703180),(2100,3175539949974068233),(2103,7473132685824132),(2114,49901219),(2146,16868814727348),(2161,25096044431876),(2162,4185192351450550822),(2164,23933823029),(2167,17074301029553),(2168,12116918815241),(2182,15966583996457),(2234,16588959996561),(2235,4973807084423358980),(2243,2273154701307697771158),(2246,16042700678294),(2285,26332602871888),(2308,33065617046),(2315,32811110504),(2317,30115462752),(2321,14038809516682),(2322,6977933679333511),(2323,16654588274325),(2324,24204447855121),(2325,19670830431773),(2326,4474338760936452153),(2327,92324437),(2329,25854794034713),(2330,25543392918),(2331,19662508932637),(2332,3735819338133609604),(2333,17060085274),(2334,2292129221326943254),(2335,28361962132),(2336,115405),(2337,66968766),(2338,15489718391438),(2339,31998186126),(2340,15489719176334),(2341,27836912270),(2342,30253355662),(2343,195425),(2344,3418935574931468),(2345,26146316539996),(2346,1071499419310914807825),(2347,24602028179),(2348,1750639125022396953),(2349,7118946850904203),(2350,213845),(2351,150285),(2352,8425243860378778),(2353,32936921749),(2354,29583809157),(2355,27836093063),(2356,17279518606498),(2357,4151347049530999962),(2358,16524812852395),(2359,31192879812),(2360,16933634019990),(2361,16935246204054),(2363,4259569152813996617),(2364,25522373177),(2365,33484296375),(2366,12527377613369),(2367,17139786148505),(2368,199463),(2369,32123213455),(2370,33483494071),(2371,4848197706489269252),(2372,28360124552),(2373,51730597),(2374,203589),(2375,23801450149),(2376,27432946341),(2377,153357),(2378,98890337),(2379,8326479900180),(2380,586227236880787359408919684),(2381,33347719880),(2382,2217886738614036568218),(2383,32130567823),(2384,4439966382225697935),(2385,4476031121142401686),(2386,187185),(2387,60378767),(2388,13209322938897),(2389,17074705257188),(2390,16524813650120),(2391,15696548432516),(2392,17280321821324),(2393,4511953607518947994),(2394,6633563740597932561),(2395,3322579573783420494376),(2396,16524529194661),(2397,33604330643),(2398,10700453748678157),(2399,45099533),(2400,17487425036006),(2401,2220195442338317),(2402,31320526479),(2403,13353362459780),(2404,16868545252552),(2405,17073763371121),(2406,16317982808177),(2407,9432782736202244),(2408,25854785908265),(2409,3500891359399975558),(2410,11407790176242197),(2411,9434640178747908),(2412,7085755747341444),(2413,4458087161577702562),(2414,2309849608515594040461),(2415,7188488948357770),(2416,8742383975229588),(2417,31856088719),(2418,32808217236),(2419,17487022118121),(2420,16934842736263),(2421,2272956119881219120778),(2422,34290919656),(2423,17074301002407),(2424,2291836020967344802454),(2425,17075376607974),(2426,27019784839),(2427,219929),(2429,34291150495),(2430,34284602039),(2431,17487022116011),(2432,15904050597526),(2433,32123213453),(2434,15489718099083),(2435,14504285088001032),(2436,28642218644),(2437,13078217174155),(2438,33484810933),(2439,34290903733),(2441,34273585817),(2442,196417),(2444,2183901962205182025),(2445,13237654151786025),(2446,24603865748),(2447,4602449191089046690),(2448,66972865),(2449,66974401),(2451,174873),(2453,196437),(2454,89440853),(2455,16040145817797),(2456,7984500730397),(2457,4087235842159124),(2458,213885),(2459,31192879752),(2460,17060085277),(2461,48054431),(2462,2183900309579139128),(2463,26267917779511),(2464,17136699140758),(2465,33468279455),(2466,27029768201),(2467,211839),(2468,196449),(2469,8950049109503552),(2470,33484825289),(2471,11016496292491),(2472,2292127782252592666),(2473,13237654827074073),(2474,2356472141043391890594),(2475,17205418617498),(2476,25549433514),(2477,9859949053882897),(2478,4494221511301360290),(2480,220001),(2481,32806906564),(2482,32805067465),(2483,32806906516),(2484,32805067412),(2485,14252096437905),(2486,34290130079),(2487,14539889302847001),(2488,8989294401258658),(2489,21244223109),(2490,8777913827689634),(2491,19662099986969),(2492,215833),(2493,181017),(2494,27836910734),(2495,7444104398663094806),(2496,6674118882329),(2497,3416669174379028),(2498,16593391542445),(2499,16796185873044),(2500,9856644067895313),(2501,4476193597595150),(2502,4476193589706257),(2503,65398967),(2504,3473900873859744420369),(2505,6673313575444),(2506,16524007018663),(2507,1107159247668909791855770),(2508,32797190804),(2510,6777679272671997465),(2511,34267545238),(2512,8743236710462),(2513,8671259584470678),(2514,1116363161968707930176017),(2515,9857472864203286),(2516,9856648229432337),(2517,3064198385737501522449),(2518,47531668),(2519,25952086676),(2520,1173551973206249478682),(2521,12254120538165),(2522,55465242143),(2523,8989020060222626),(2524,17479206497820),(2525,17075377105061),(2526,8326479884820),(2527,32397144721),(2528,3500503712831706249),(2529,17555867409094),(2530,13834129845393),(2531,2245069725646425236100),(2532,130743),(2533,23380884732441),(2534,8742245594665608),(2535,58031282),(2536,12528158519831),(2538,2183901954535861268),(2539,1118157134697361322518),(2540,8811239547181722),(2541,9997656972077073),(2542,26759229106),(2543,48053902),(2544,3843905110712587398),(2545,1118157804029905775124),(2546,66974452),(2547,6363559412897703961),(2549,34291184318),(2550,6777679272675930153),(2551,4402949244878872597),(2552,65398935),(2553,11548799724179985),(2555,23380884744733),(2556,1750181518664540686),(2557,11979542804607061),(2558,5779596979229220),(2559,32797190820),(2560,6836922120737924),(2561,16654588274331),(2562,13237654554439221),(2563,21506589225),(2564,8811378329098891),(2565,9857679023157780),(2566,4265429344217629),(2567,6674118883865),(2568,32796664995),(2569,33753238678),(2570,8174884138278953),(2571,8174885222506537),(2572,13248581618389529),(2573,4902735066863770636),(2574,27835835019),(2575,13237652943826473),(2576,65392823),(2577,12428414269042744),(2578,21515021333),(2579,16867872843956),(2580,26328300023856),(2581,2183725488440119856),(2582,19662099985433),(2583,14661857919129),(2584,24609376404),(2585,30247042713),(2586,66945712),(2587,4265427729658390),(2588,13237654554439209),(2589,12596373170323),(2590,34267545241),(2591,6361902448870957582),(2592,66945696),(2594,33065624735),(2595,4439755275991592073),(2596,1968078748045682224273),(2597,33484820597),(2598,4367980190405057186),(2599,17075108172516),(2600,17075376607956),(2602,17144231355081),(2603,16247378778764),(2604,33484296391),(2605,25549433510),(2606,31705055821),(2607,8671259584467606),(2608,11759150178277902),(2609,31705045560),(2610,24603865736),(2611,16524806543015),(2613,13078217176217),(2614,24202299088921),(2615,19662106279450),(2617,2092913033848825864),(2618,8328098115097),(2619,4263154077150216),(2620,1000350921526468613207518745),(2621,34291155639),(2623,8599032458209940),(2624,2217922837779799710874),(2625,23932512403),(2626,8315973705996421),(2627,14252094864528),(2628,11758256690334734),(2629,2183055401591517705),(2630,34276208304),(2631,3085761198471752987665),(2632,12599998097555),(2633,33484826729),(2634,1579626877415909832297486),(2635,32397163693),(2636,21516594318),(2637,51304524862),(2638,51304526398),(2639,14038137640073),(2640,8671741968487078),(2641,174925),(2643,3419218117953556),(2644,3416739772903956),(2645,1750639119378426894),(2646,3418935574932494),(2647,7442766773364734481),(2648,66968769),(2649,19657938711054),(2650,16383072345223),(2651,27836100238),(2652,4511883240118262426),(2653,14595962014345),(2655,11757088458445326),(2656,1118157134700453589033),(2657,3886305449256538616342),(2658,10947106513543),(2659,16864779537037),(2660,27836125838),(2661,32930613892),(2662,26267917808190),(2663,13378460768848476),(2664,2309344499465481424004),(2665,17075374246100),(2667,25543126158),(2668,30253334161),(2669,4348978564537336986),(2670,51304526446),(2671,7473132535586884),(2673,1035021108688100298792),(2674,8811378326978195),(2675,32408182470),(2676,2236405611061097104546),(2677,37748502047),(2679,4476741737528857),(2680,32943220404),(2682,7514824228755220497),(2683,31729193605),(2684,65392839),(2685,2784860963086856),(2686,13041429012),(2687,51304524910),(2688,2092913038017704470),(2689,17060085262),(2690,171807),(2691,8740415765559),(2692,66972862),(2693,66972831),(2694,4265293515602457),(2695,7047339143139972),(2696,16587347800721),(2697,7516092999688821260),(2698,3418733584072218),(2699,6888797296071078983),(2700,8176613286291592),(2701,16524813914830),(2702,5987717959399545356),(2703,9859950664497689),(2704,10104240880494604),(2705,5064866031465670673),(2707,3085762854474521263633),(2708,1140252706465882630079642),(2709,31998188174),(2710,21516595848),(2712,28507736741),(2713,8390129952855210),(2714,51304496183),(2715,26749511816),(2716,33618519735),(2717,34291184366),(2718,458919686058983091085837),(2719,7297072974078605),(2720,66974440),(2721,25854782762537),(2722,32125832847),(2723,3500503231390880388),(2724,3735817411837107844),(2725,6677217972756),(2726,22967089928777),(2727,16247378228876),(2728,33193800340),(2729,14595962014349),(2730,2217832871891193916066),(2731,3811453721503374023194),(2732,1135521152922279992716950),(2733,47270107665),(2734,1778638907876940514893897),(2735,31998186697),(2736,24202298039885),(2737,25543392910),(2738,16864779538629),(2739,33350340276),(2740,8738255421866553),(2741,31998188233),(2742,2183901960995908164),(2745,8316995348240969),(2746,19662099986966),(2747,14246448278667),(2748,1533938093599765516),(2749,4602202692574348450),(2751,10068163423644689),(2754,1807455655720794762557528),(2755,34275419290),(2756,13237654829443657),(2757,33605117087),(2758,32677944012),(2759,4367909821669803170),(2760,4422058708693517474),(2761,13238067549745208),(2762,4422058708291650722),(2763,4265084135944721),(2764,27686674053),(2765,17280321821380),(2766,8326479622664),(2767,17555867407558),(2768,4494257177246657186),(2769,12425587352411144),(2770,15145852540997),(2771,16930540708887),(2772,47412183607),(2773,98878037),(2774,100450901),(2776,8742382893098132),(2777,17209723291290),(2778,17143555266761),(2779,47412178463),(2780,31452124813),(2782,115403),(2783,12113439367689),(2784,5984903209631912972),(2785,47270115353),(2786,107812556033129075531792406951761924),(2787,17549418654380),(2788,31320788631),(2789,17144217169589),(2790,4902630611648519176),(2791,58031274),(2792,8600133710196882),(2793,8600133710210712),(2794,8742383033608340),(2795,15414812553360),(2796,17075377134260),(2797,28398221585518),(2798,17075360851621),(2799,9859946764315668),(2801,4475093415652895),(2802,9356202746376),(2803,16524812864206),(2805,29583821445),(2806,4263984624316945),(2807,14041762306692),(2808,27417975433),(2809,14045251968653),(2810,3735817413582200452),(2811,24204447887437),(2812,4476745909581886),(2813,8701967509033095),(2814,6026879402484973073),(2815,4263987174453780),(2816,14038809517709),(2817,8953906156130998),(2818,14592727393421),(2819,2183901753897938985),(2820,189281),(2821,6203878960026121),(2822,25953917585),(2823,34288008375),(2824,4902736442195976712),(2825,7189798242556548),(2826,17549015993494),(2827,10464725373572),(2828,17556679805063),(2829,28494080647),(2830,7297072978272909),(2831,14594479571601),(2832,26883205769),(2833,3418732640877081),(2835,8738114216423991),(2837,31326309001),(2838,2301059778242215750804),(2839,2183901753897931289),(2840,1173570164832963957310),(2841,61925968),(2844,2254563524284368098438),(2845,47270109257),(2846,8777906835777173),(2848,33484823269),(2849,31328406153),(2850,14252080946759),(2851,1968278275934209978902),(2852,32407133898),(2853,16524814698700),(2854,16860746704530),(2855,92324432),(2856,11758256689549838),(2857,8671741968490150),(2858,33350342324),(2859,10316732260993100),(2860,27836108423),(2861,14663736976548),(2862,34154060913),(2863,62766705),(2864,14661583975062),(2865,32397154976),(2866,32274501324),(2867,16524543891627),(2868,31856872068),(2869,1750216703033482252),(2870,13288405811345),(2871,17205410998931),(2872,31320001156),(2873,2217886527369021328026),(2874,4265081716355601),(2875,29851479207),(2876,8953906152959155),(2877,10877042236038),(2878,30648912533),(2879,295536007888346133676176406),(2880,3535613033971995161),(2881,10877042234505),(2882,16524537586347),(2883,10877042236041),(2884,2069320298299128047657),(2885,33349030563),(2886,8953902788340886),(2887,7297070828166278),(2888,33350321844),(2889,66933919),(2890,32930613901),(2891,5047132831447527958),(2892,34288796333),(2893,33350314147),(2894,17557070900391),(2896,16522764386865),(2897,13237654554444343),(2898,5987719060522048074),(2899,920353527679505997299227210),(2900,17139791915673),(2901,30254901317),(2902,3465180459479367737),(2903,27835861128),(2904,16516865387120),(2905,28501406325),(2906,13237654147853849),(2907,1172794100384710537745),(2908,4476744831642174),(2910,13218315522077),(2911,17212540022453),(2912,27835861097),(2913,15146927073413),(2914,7473339247693956),(2915,4476743344992790),(2916,16315023724741),(2917,66968759),(2918,11971017158466116),(2919,4330223564931235897),(2920,3609647624541470777),(2921,11971017158466121),(2922,20574709769),(2923,3717731401039385152),(2924,11267322865537553),(2925,2183901753897943593),(2926,14041878637069),(2927,1903624284602066309184),(2928,6343643758606869),(2929,19344417308),(2930,47219252),(2931,92225),(2932,8326479899161),(2933,92324440),(2934,47270113307),(2935,24204447887377),(2936,8494579525966476),(2937,17555867409038),(2938,8458837183211601),(2939,7224499296082059),(2940,16245358414476),(2941,45665790484),(2942,92336737),(2943,4476743347355161),(2944,34288812751),(2945,7894587749773456),(2946,26147120273500),(2947,7755226526325386),(2948,11773486375055),(2949,12515685449244),(2950,14171400083996),(2951,53516353),(2952,4367979984651125922),(2953,17203805369483),(2954,55617601),(2955,32810025081),(2956,92324377),(2957,8743636204564),(2958,2292129434754662974),(2959,13483945434861656),(2960,19662099984910),(2962,8740407098905),(2965,2039046245248676369),(2966,31058662542),(2967,32908814868),(2968,12426134022531080),(2969,65392329),(2970,33484301001),(2971,4511425223462327450),(2972,31869745365),(2973,33480872644),(2974,25817022493),(2975,4476807367376410),(2976,47270105617),(2977,4185544333147001380),(2978,33468270233),(2979,17487022085799),(2980,2642467316405346249745),(2981,63577251541553922967771734650378265096),(2982,16866929109171),(2983,32939009701),(2984,16930540708999),(2985,47270113309),(2986,50687648),(2987,16796188235924),(2988,6697630696551062),(2989,9434636551461380),(2990,18419642538506),(2991,4422057950488651924),(2992,60378763),(2993,8388132642300042),(2994,31871302810),(2995,25952075935),(2996,14539887831195150),(2998,32933237925),(2999,31184708207),(3000,31320001161),(3001,66934943),(3002,25949450897),(3003,4263978980355086),(3004,30112006173),(3005,2051378594901942407303),(3006,7778340739596),(3007,3418385819117580),(3008,7893690085293085),(3009,8458289309569054),(3010,17074704732876),(3011,32931145365),(3013,13081309949071),(3014,1857435438436982527108),(3015,30256738961),(3016,17073763356869),(3017,34273574542),(3018,7191451133877901),(3019,17006373193876),(3020,12814753958240844),(3021,12814753958238257),(3022,20438914697),(3023,60395175),(3024,310071218169265385156247110810),(3025,4494257246646937780),(3026,4494257245568198823),(3027,17139654553241),(3028,7471686748287634),(3029,24204447889485),(3030,8743236697113),(3031,17136699139222),(3032,26267917802567),(3033,7444423398232464973),(3034,4476191179563025),(3035,59063961),(3036,34267280017),(3037,16592989426889),(3038,1182449019987070902674569),(3039,8527906587371157),(3040,8670639483589255),(3041,33476144821),(3042,50419741),(3043,12955904301375536),(3044,8735636018463281),(3045,2584130318511991168525),(3046,16797136148645),(3047,6803663508818592),(3048,16265816596),(3049,24335430291),(3050,16246438728905),(3051,16524545479372),(3052,26267917540414),(3053,64309909),(3054,17144231348933),(3055,1163642690644694750794884),(3056,21515020311),(3057,1443936741721647121),(3058,1750639121656978444),(3059,17140733536921),(3061,2254473452291820688518),(3062,66974367),(3064,11757019067589134),(3065,9998206727893516),(3066,14038137638532),(3067,7191376240384649),(3068,17139791915668),(3069,11970669802961433),(3070,25949453969),(3071,13288406597265),(3072,13288405810833),(3073,66974398),(3075,6128138514196347417),(3076,16795918457392),(3078,1163753533381660511114372),(3079,2301059004803573427343),(3081,34284602009),(3082,32002907849),(3083,2291096299769985769999),(3084,59060881),(3085,1750638916444369425),(3086,17075106334920),(3087,17075374762184),(3088,9857678891561489),(3089,9858297366852113),(3091,34290887847),(3092,11970670339854868),(3093,4185544318647553061),(3094,16587347803793),(3095,12528434301960),(3096,2301077830372426342562),(3097,65397479),(3098,2301077688878490289314),(3099,115372),(3100,8626016485650961),(3101,30252827289),(3102,34288004767),(3103,59063953),(3104,7425738431041672204),(3105,11842073215112),(3106,16796192172697),(3107,32664809110),(3108,8953350880025648),(3109,6908242986046000),(3110,4185540056966254117),(3111,14592728133652),(3112,1163753714054513515634825),(3113,25543121943),(3114,157511503089809271505358172689),(3115,7444423398635118157),(3116,50675871),(3117,2183408072502832681),(3118,6203864581950501),(3119,7659361836674353164),(3120,14595961948700),(3121,14664815962777),(3122,4602484304986604194),(3123,15691842144905),(3124,6731298269631625),(3125,2183724724993143316),(3127,50675345),(3128,100007),(3129,33076643478),(3130,17139789556377),(3133,17140997254806),(3135,17139791922840),(3142,30252809881),(3143,12116923011593),(3144,58820189),(3147,8423247364586641),(3151,8494098489643693),(3154,30252809873),(3155,27019522705),(3159,28642215564),(3160,2217832695279053801617),(3162,30254924433),(3168,99905)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s36844,get4 s36844 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s36844 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (packedGroup 6 0x227d2e28528127900892690240631ef828e10a847a2eb8b0e2c28b062c09d2692092521e9836e049a8420e292569b983320ec85f299b806203982260608745225c89657a40631e992569b9833217c861a0b48b8a1d88aa626786ba1d1ac269b988461d18182971a506089856202b80624b89139018e342900a0a2901a306145889e018531f8f5863a90952e34b8a41e247a1614b8c91a24aa1594a9d1a69bca8311eec7ba98a8f85049c7be749828e10a90820498e2a11b847ab809252c0a87a62eb8b06267aec62a6836e495a6e61b285f20cc92a54a2e12e4a2a1314a9c646a9b528b246a129495c03200f8225424cdce97f90913f9d3c218d863218ea1cd049c7be0a385dd018c0621298fe60494bc32f08551453cb66b254cf33b88eda1e94bff1cc9e052fcceea96d4be30b2832929bc3eaac34843210aacabee419b36f8f8100acbe250c819a00a8bf250e914e50689f62ff92a500ac19a4b2943e2f8943200a941204087ee1fc899e36489a207a8f3a33c943a453941ab1d91b29a38a6e7bf8f864d994021d8837e9a087524fd4cf32d08abe8eda9b900ac02a2ffc1021fc87ee268821a4d9819a4b2943e2678d9207a8be250c8f3a2fc943a453941a2ae931eba9a95a46c8a7aaed4bf32f8943206692ca50f81021fc87ee2678d922afa9ba4a0a6c2ba9931d00ac19a4b2943e04087ee1fc899e3648be250c802a506914e50e814b2afadd69a4a9b900ad2a62f8943200a89f68a9402b4a2844a4b8931e2f8943206692ca50f81021fb87f22678d9240e91b29a3802a506914ea6e943900acbe250c92e24a9802a00e887e27d810e052a0b12f8cbbac60941211a845a4a2474f39dada5066c19a2f8941e2d98bb6040819a2f8941e1fa87f22d9895a1fba492264827e4a29eda1d34be333c8bf2264819a3b6b0e62ff941a2f8925250b4bff04087ea1fc8046922ad5e1088286b414be350d8d5a2f88bfe2428d7e1faaae533cd436356890a4d34bf32ee8199264c1021fb87f22ff8bf2264419b06681021fc87ee33c936608689a133cc19a33c93525074cf32f88bfe50d94320668cf250689f2b1d91be484890a3568d7e04087ea1fc87ee268899e8a7a3fe3648286383889a82a4cf304087f2a649df207a92e22b08342a56931d264cdce26747cf1df87cd066d43604087f21fb819a5079346267419b1d3928a2fc8be22ff943650c933e506925646ea6f2469936a07a9342373819a50e8cf232f8992112a2a9264d41a4b8a8324e5419b50c92a65069256472900a4c791ba9bc914246da4ba27f802a013803a0669ea64b8814ac3f810e50b832a0ba92f680a8df622c419b09c899203d819a4b853431d3934299194394d0d4364cf941a50c8b424a9934a4d0a8554d2cd4a4d2536b1fb81021fc89a14d1cd5a4d1533f50d92a64d094324a9943627f87ea1fb936a07ab1224cf91ca402a68a09c536b50c92a650d8102925941eaad91be48481021fc87ee26ba4963649d8a507535304087f21fb89a208693662fc8be22ff94322678dce07a87eac58931e2c38b6a50b8aaa1d6a95a4fd835a7c094014d3d43a50d81021fb87f22678bf22f8ac965079e5233ca4ee506534b50c8b4204087ea1fc87ee26892ca07a9436356941e4f3895625781ca4c78b0e2da81924a9928a50b89fe1e7ac9ebf291b64cda4ba9919ef650ea7964b8534736492a650c89fe2d0933e46f9212385934316a93954cfcba650c5337504943616b92a529ac06e64b497729a89750c0c06a0c0532f2d1a9554c9cf3ab8e52932d39291228caaa228439b2b383994c8c182c34530f2cfb0354c2c36eb0a53072adb00d4c0c57295c52ff18b9d154bec27ab4352f72adaff54bcc8febdd52ef30ba5a94a2c7f24a252eb78c81014b9c57a4ed52d31619cb1241c18a241525f2da925d4b2ddea04047e72d5ab8902ec7e602e52c70d2a9854b0c7129eb52bf842a5314aeca1a9e352b7275aa4d4a7cab29f1529b3b09fd14a5cb3e78052932aca6794a3c1ca5c0528ba438101495caba70447071c1999548ccede3248f2d48be2668a1850288f522727aacd5481e87e481512b5b582ea5f750ff3d6aa71345cd1605890d7446908e1544ddb8bc85168b04dcb20a88222db4d3f2daad852bdcaf634fa2da142a30934fc4fe13ca3852bde3468c985228b14ae730b922d2b6cada2b98dda14d853281a4ae72b6a0668c8853a8cc4adb2b68ae6141850a8234ae72b6a076145a3692b6c502144850e8204a5f2b68a5eba18502144a2dd2b6cadac15851a14aa3292b6e2c28af85368b24a5f13c84fec264a0b82684fa8c049c32f6a84d263e29e24aa28d260c13e0ed48a78ada2a637aa2b1201cbdea2744132d19d690f6e73e2a8a6d9066c44aa96417b2d4819a0bc8401040f182504931e201810222983da4c783ce91d943d040c72605e947604088a610483d9229c8a60f69422a588d922b492a6a588786c4b48a705e9431201c75a4fd47271df8bf200e85f213986bd) (packedGroup 6 0x46853214e9f49046cc920469ce214d9cc9046c00a7b78bd602284c22858a1e12680d6155805102fc0be3249de614d9dc902fda0e727853277240af77f800a7b7849a04680ae941859e064859a02f93860ff9ec25d5811f13c848502fcc9e153867102bc3fe02f80ae046800a7b7859e064811e16685b1047c49a4e186721538c9e79385227aa40af046801202b861a75fa59e3fc90727c19e5902fc00a7b7811a004849a34e80be75ba59e3fc8fba0479e7a1429551047d3861ac9e823da9e8502fcd9218684f2129906a41e906e9408ffa3fd90aa767815e09180be67fa59e06985ba95e84ca0808206320a46e23789baa828985046c00a7b7849a34e811a02b9f4a7728a1a28583fe5df84ba3038c9e0af9e95046ca1a2858c863118c0d02bc11e0029ede34e849a2868a1602b8c9e3038c5a9cc9c8d02bc11e0029ede34e849a2868a1602b8c0e12e8c4605a995d02bc11e0029ede126861a2858a1e321816a02b9db67aa8a021ed83fe01a90f243b8ff642ca59e75d8182941857212d9eb20148e0203385c20969cb502bcc8605a8c66047995e05a800a7b7849a2858a1e15c84b6155805202b881603397560ff9de677b9c9e1ed8e02305825a01685c242b91ea3ee8fe233384d61be8119205d07e7589de62059ded05ac50214d9ea9047c00a7b78d3a126859e06485b219c859a1ac854e3198c9e29786620029ede18685f21ca816a0479dae7939e620ff86825d6416b41a907694090ee280816a25a9dd1280ddb625ac7b60ff875d205c2463809fc916cc00a7b78d3a126859e198867217c896a16c86b32868a16aca45b3297995d004c06e01a9dad002ddfe0ff81922c0854216780121648b1a258978a122861a28485b22058656a9886b27e59faa0029f7d1acc91e1ac481701a81622848816098891e249aeba7a09f827ee8ff2b21907273a851e12948172849f967e69e7229a892a0969f7eb219cdd16cc1922c0854216780121648b1a258978a16c9f522499f4116cc53665740137ec848a00483fe058806a09881a23fd90b63fc90721279386064861a2a185b22058c227a286567d98f2e4e99ff9205c49e4e19fcd16cc49e4e18d22150859e2868a1616284ba3038c9e2059f4a7aa87b614085b1205ce0a16e850a14d9e95122ca027cc42bf1429755004c5422c88b1e1d182be0588a1219580127729f567d7806a0ff8c324278ff606b890a205aa627ce4013289801277d9eba0ff85025d5401328982be1ed865605885422848c32427908e3fd90a60048c7676d9ebe7aa806a0ff800a12281ad31dc7b6058861a14093e609890e277842bf150859e064858a0afa57e76b42bf289861a01b82be41a811e12984f27a542bf05882bd289ca0228987b67729f221ed9f560ff806a1ed8162150859e0648a1230c909e3fd81ae2428c76195aa627d788167ce4c77162977d289c1622898c9231d9df67798c3242390a60049dc931dc61a4384a2718690e22809dc617c84e1280cb1e2c88542178874517bc42a0a1846d153ca1a285ab21151c42a11d448b4ea9e9d121c50a79e42bf4238545047c06e14684a5004c536153400b12187f60648c462c68a122c0859e00289660049cea24a811e1309a7e0278a2a727411f0648591004c19216785920648b021fd8b1a2598a12130995e0278532772937a7d4400b12493867b7848630b80721f781621868c461228a1a2858a122878d160049cca7729f56096809e1948d1e30c84c27c8909639290c23f891d617b8c66002a89a33e887e0478329004c4867b784924e18d1605880120af825a280865277d87b64f94a032c88b1e1d142bf2c88b1e7849c9d004c4924e18c2e01c81621868c462868a1628085321409c8a73c9c9e72d8d1e30c809e1948c921ed9096428909a1309cc6a268cf6430a51a48a90ee3928cfa3bf875e17b80123a2887e3db8f620fe82be31e8c76289880e245acfd345ce6628a8a8a0b483be058861a284866a0ffa5865da96223459cca7d5825a30ca526bae4d1728485324d185021bc9cb61ab97ed121c486205ca2a28483fe5eb44872058c2e1f78d1624793b2121865277844877b781624398c324288d1e1218e4a7ca44871219ea14ecc4924e19fa1345c4922059386743857e0228c2e7b78d1601c816277d9dbe3478552425909e9468ff620381a621f93af08f824605380ce7584d172c88b1e78448177b788163da8b222c79e1277b48177f98a2a34588154eac90aa9853a73c0978d19fc50219f99a54e7c286b0b539b2a088d14e5c08e70a538732193754deca2a24a9a7d4ddca1a2858c3aac7536738993533488dd14d3ec361394fab2c68a122c08faa211534b0208a16287816eaa35347774838e7345343948afb69b1533f1c599a144ecbd62f68dcd1acc9267e0403b00e80460894063018842a0a387be749847ab8085dd018c28e10a87be11b842a1ef87a67498b8a0a3836e11e8bae2c08b0a2c380620ef932244e88621ac874544ec0ce9b9814d)) (q (packedGroup 6 0xb4839931dd75a1c697f5061ca860614a733af8a72a4a4a6f3b6a8a9265ca86930a6e922dc79e29b4607195a995176cde643a45d73098072203442f379a9c5106c18208b42830a0a0b285c824e89542830a08256099a0190a0e03a094a16d05fce2a234412715fa515046ce2a04681260a085dd049c11a0498c4238a8c8600a806205f85d633d841a12480a6421857e0808562001842e176860510bcdce3758d3234daa9210b83ee2cc46071248c869f2a61e9aeaa6234d8961176d08602984923218c4233d8b0a1768dd23738c0e9aeaa923e4860639845db31080a63218cf64218d0a10b8dd69f2afb6195a102892a1c23eba27110bcb0e2c2821a3709cfd106ce2a05f828a42080621068bba10b85da6759985176d9d68a989ce65e441b0498c4238a8c8633e8cf604685d605f828a4208062083821a33c841a4248dc200a8f264f2a6ba675a28665b965e1c0996510bd9d6660441b675938d05fc11a31d415b2daa7b1046c1263108e2a3218cf60188c8638a81263108bba90d878200a8762106828205b823200d817e10b82262e2899633e85da0468f92abd8a1a056411b4be8e2a3218cfa0f0828205b82264b99082b0d82322e281ea22d815a3c98e660468ca922dcebe3c788b619c8fe63db969d176cc4233eafaaaf9441b38a8c8210685d9333cb6aa2b441b0498782320817e08c80623218e2a3108bba90d81ea1d88cfa2308cce424841a9f88f269c783c23af88b63db96a2a8196c53dbcac2b90823646cadd522dd63abd698e1106c20242188c22e287f63998f1ebed8ea222d83c6a98833aa2b8b363db841a634963a22897293dbd05608da4ba46c8a2e5adadeaa364cab54f965e61a9756413997d05fc2322e280363108e2a3218d224dd8dce3e38f9233e815a089817e959afad320c06204990820a285c6945b085049c06242081262668caa0a28996b0e88ca3218e2a4918c8233e8c3a25799d665d4e379639242a1d4d6310b8aa532acc8638a8caa3738ccf1e185dd10bc0de10b4cab049899a38a8c862f68caa17787824be88ca33e4cab38d8caa38a895e35880623334e373218e2a3488dce38da6461774e8b3118cf538dc0628a98c761e08caa4208e2a0188d6238d895e4b992fa6758c2138dcc868774ccf2638ccd358cd6227989fe5634d6356689ea6cd4d173459b3627c9b15345c9da27a9589333db3656389fe8a94cab0188caa2eea43532ac0622ee8c673199b05320c90a2278d22beb4c7738a85dd319c7565ec41270188c8638a8dd22f68bba4d98cae36481ea1678c6608c828a0a0812633e88562324c6738a879e375498f263a0f5049c95e84081263199b31049d2e20494c676cd9b2a2738fd5308d98627f953d29acea69b34a279708a175c597122aa8ab65c64a035b79b5925acd760728961129efb612942e70bd82e65be46d398086d1259cabe39ea52aa0248170bb98091d7e49e3dc44cb132a71d170c4ca9f845b33108c3e9b1454f3108955152e96e1104523008814d135ceda9f284cb30f8f2d129d086316aebd121c09eb3842bf7d3ac1d081de1aa4d411f18e8636482411b7b09e8a13e9d0502fcc2a8718d6102bcc2ab2b91c5004ca862a286c5002c0ae18680be0468012047800a7b78b1e2a18f96129907a3fd907643b906a42e9dfe0ffa59e767875e1ea87b27919f7610a87a61ca86764319f31047de8a046c11e02f80ae0029ede65785720469de67ee83fe7f082bd046c0ae02f811e081800a7b7995e15c84860af83fe77d9dee1328c6a305811a479a56d0afc59e0af44cb2849df677b9dda31aaa62408890a21fa9c5121c59e3809fd50afce365dc420702f995e12e8efe0478a1a2848eaa41f9de677e8f02772416b77b9fde28a9f81047c16a064811e080820602281922c0811e2c6820225980be02b97660ff9df677b9dda7698c26046807247f92029468ff6203887e4eb954e06982860579d6105ac1922c0811e2c6820225980be05a9c9e7369cea0ff892a5d9416b064811e080816a081df9224a9fe505ac1922c0811e2c6820225980be02b97660ff9df677b816a7768c26046416b016825a47d92029408ff615281a676d815e324a54e758411f0029ede15c995e02fc0ae0029ede2a08a8602f8206141811e0af816a15c8caa7439d050afc20613c9e89047c20614184f216781922c68a122c082be76b811e72b9e82b21896679a892a166adb90afc20614081922c68b027729f520ff820225984867ce420702f9ec1046cdee343892a35840bf02f811a324820679e8536796420714685227d2411b02f9a0e0469cae14c9e59046c51a1479cc902fc00a7b7811a05a80be12681922c68b020ff8206bb082be73a82022599cda121c92a5e942bf2858a1e0229a150aecf6a7f1420705a853214e82060ff806a06486567c89f4a12382ba420820275f82be7ce42070819f5d0afc15e02ca59e1f7a50d081cf6a7d442032c68a122c08962a98416b1268a1a2858d2e3148c0d046cc92) (packedGroup 6 0x68455eb5649b5aacb9ae1554c3ce2e08b5a554558b17187cd1ffc7fe4c355576cb9592067810e840afee81155536d6a7626d0554f172a919534cedab209d8d03ec7aa03e53f76cb8d860779a92858530f4c397ad489c19e489530f5ad94b66cb9b5253493f61e09a36c0095924c39ae154ad59252d9b2e1ea8d866a480fa9d2530f4c3997d536cc7a02e54d34fd9412506c37e9ef8782bc553f75ad941a5349b524fd9b5d535cb262ca873d506c77e50654d36d4a6461d6a7925349bb66dfad66a8654d36d4a7929918f561e1903a46ea6f2469999e534a962b4e8dbe0408ffa6b89b5a68f997e3f38e4e17284bab0554d352d9b529e4a6466cb946f2d6946e6b847d311485c61f454cf1d8a92d532cf323b58eb5531dc6a99c9be5530c3ce50fd43e6d754b792094b5428c77e42854bf9b9aa1d52ee4361f254b724294b302c9b5152bcf2a52ac3be43986cd4f8cb464f854a72c28b2625654a3112aecd527cd768baac86391549312d9241523cec2b1740b302c97ad522c44699d4f9b2cb8f9951ec78ec01545f073a90902cc0b228054373118c5a3ca47276b89b5a55d9b5d02cdb2e02c9ea6634945e50d877e842836e50485f2a2d80121cd86c662ca6023ba822a1c982d26d68abe928819268d855a30384ba35e8666315895d517ef4e50dd45e513943651e9ae151fce1e3da8f0551ecb466d794725648ad26d68abe47e91ba4699b5698d997d2b4e9623648dbe2b49b4151cd46651bdb5a6d59f9e65f546b6d689666af54671e1aa21517dea651298d1513dea6634544b0f3943f91d9ae150dd43635b543bc188f3150ddea6634942f2d183ce50ad8a62f140b35eb80b228054277de8a7ab17541f273aed102cc0b21df941e0dfa7bebc59411508cbd65a48f31507c0b21df8b96506c7ca1f1ac3e11c54131d69abd4dfda961f240b36cb80b24df54033b68fa54dfca025eb41c706e81c5280c7566c040b36b880b25eb41fb26b8a9ea6b40b35ad80b228081fa40e91ba9bc91a646c90d22b08d6e6d68ec63f3997e98d923e5049c8135be6466d74a0340e91b29a38b463b48f3a3df8d9207e9b564dc9b42ab59b1a27ca4b265f41fb40e91ba9bc8782c169592c11997d02cd6b640e91ba9bc91a646c90d20d28ac25008a0235ba95a07a9b566d7942650aa6466d68ec61bea73aaef9b1a0b880b292581fa6d04d6f2d1993e651a6466509f9e6204a03506903a46ea6f246991b2434834a2b08d6ea5681ea6d7942650aade69919b426d68a0207eabbe0b880b135bd99e9bc91a64df99469919942a848ffa9219882a0c8e4e2a6992a03d817e35b541b1d88786a079945504c5e222d53f750093f66405403b9298d14fdd8a6a07531f4c7a3d618c86368c4afb688147db1f6a73d061cf560fa8b921e7aa16061a4854f5e67e1baa8514d0d3d64d050b734090b54f9c4fe81953df166858ab9caccd4f6c9062ff53d794884814f3cd9e3ce8b5635688debd99156496ad4d4d0ebd64d0a9969b343b711383660ed53cb2d9a7b1205c096b3842e70b9881658453c3276ac754edd3b64cf53bf4ef87021b596614efd9a61b796654eed376297492724992894edc7061c086fe59d51172b091154cfc7065b4933e6e953b30408b8aad953af3b196853e4cf923948ef94eacbdec0e51ef8aca10289291e28a64c7302d8c7247b451b146a316817853a8b953a72c18b0e063538f2c387454ddd3761469cd64dea37613ca33d4dec4f6c2e53778c0a2e614c85028179cd68b45367146a3028b98532817451b4d9a09a146a0894d9c5266a347ef1fb87f226781014d1c5fe95d530b34e8ddd398d39623144c3157801e13046bb38f8c86391404b009804a0caa7591abc6ba1ab8e6268243ab6eb83a94b8c9de1fe89354b1cabe2e747d31e287d1491c8f2b24522bb7f9609480cd22388a5cd47ae31a33f51e714ca2f5474d1d2841851e80351d3146853280151c70ec80860c950f3adfa0b143bc59e099824e83450eb2f5a9a5438e6461e18cf69558eee3e850db1e3930942dd0b6872a235431c6f26bb50b742da27613da22542dc4fe144a22142ce03213fa03542bc7ca1e187ca1df998e1f2878254a50ab27fab46914426f27f826e91450a30dbaeb141dd0761af509fa2dad9617c90773279075426c9fe38750939809a0d422ccaa49e462718786264229556008ac99189c61ebdfaf0e2f7acfa41e461f189861e424863218ea21ebeda26d189e26a9d9862618aa1b6beda281424e26a18da1b1422d556a65863d41fcbee960507b41e864a18ea22141ee28218ca22941dc4e21398ef2ba8506f2f784c541acf56a3d4fc311781360f14fbf0da90d910fc36610fa8d528dc2f628d40b33b1aa1a1be8fce0b58e4e02c8fbe3f18fc242292fe47486a5413e4ba4bd4ffb3d59c413fdc77e11787c93f5ceb2b59a2b93eed1ba46991b692e8aba28b889a3c14faf1da9a6529dca767ad4f8f0ef83c60d984793dbca2a3dc4d0b07a932d32ae6f24b18c83))) (q (q (packedGroup 6 0x170caa21705d17195abb94c8c2864c853072d49305602c0fa6025d0f36d8dae36f81023035d072b3a8f1740cee2c075cf3667af79738cbeebd25cdf3b7b069107cace10744a303d84a110bcc6a10b5cc73bd9cc5736e5b22345cd305cae0d733c3ea2d88b8628485f20df879666786d2732cf5ab5f5cc72a68eeaa74473b2b3b0a91b4c73a3bd86d1241c3ea3d5879e2d88a122e18b32241874124cc2d2b558931730cb620615cbb17fa90572dc4623634d3f0c88d3d0c3c30e92b5cb31118366a24457736c855a15d5caf2e28ef69d148fb23ea612206830ebc65c432379c41727dc86724dbfa99c994d720cea620fb08971dea16531952a3bb821a936ad253a3ceda71d8e8e7205c8b086a48d720ceda3d5a6a91cee4d21ce8c0d71fc33a0e55b539639b516d6cea20c7ad52c3a83c6aa89b5971dce9a3388f2171ac1022e2b0f5710c9b2a5f5bbb1d69bb96d7cea26d75c130c68d3d6f9c736a0187416eedb8299c9bb96f6c75a62e5bb72ae96496d7e7e26d75baf127a8214f5c76a4f55ba7284b0a16e7cea2bf55b7fad4aab56d7cea20c7b0eab5483beb158f316d5cea20c79b56c3a5b5bb158f296d5ed52b165b53284925e2da9b43934af416cdcede9baa4d2a5c5b1b20a8a556c5ca12b9ca5396b8c9da92c5abf2098a556a5c1ca08288fa155a4b5519d4662ed498b2ab89b22625a932d9ade16a3cb7aaab58a76298665556c5f29ac86be004855a9809559248c55a1558c0e0148ef62485a7f0c584b61985a7b99c9ae54a3cd76173928e8ba8e3a33b9021699c6caa78988168de6eaad05a2f3b78ed6a265a171d698f1684d8821b359ff99c96a167ac02a0145997920ab6965fcda23698fd1651e89622859437bbacee8c8593f1ea876a66b98bd52bcee20db94ad64bd8821b2592b0429969640c2d298e58d30da812a0f058a79fd8661620caa6980af3d61dc39607ab0a55e2e926387512b0bd91295c5cf269648f2d329e58e0db85f242f86ca0149a0e1558ca6a0987455c4c382490a58eb8957033569ad95b7cdbe92340bf01f80bd487caae487555f35e955d5adc44ea1e5693be49b6d598ea1659895293e6c37e7a447a3c1e837e1e88ef25558c9e9538f9a11056772d4a74e9939305598ceee93655eb1f6847e0a394c5555cef21e89dcd554c47e1f654bf52fa6d954ac79e92154c7a8594bf1e78aa2a6b474b1e783ea1d24d6f26f8d6d191c08219181d5205c58e205859121ec0320d8887952dc58eb4a859151ccb8eba29dd6451543f2fb943d51be6e2a9d546b980a54d519cb0e10c544f0bda9f950fcbfa374542f086aa5550ac21a9be509f3748d22257479b1e6909d504eaee08880512b8cb7a2b3a6b6272885a40a916a2b8841d443c76a44353f71e7868d428c4561f64ad31d587ff03e9b0115dc8fe35140fb5eb857651380f91c9c53aa0f457715d80fa52d9b2e1c993f62d68efe0f3942a1ff472752d9b2e03e8576428872656493f60f38ad250f472703e94b66cb857642893f651987254fdc36ebd38ff6564819e27aaefe0b494121df85f208a8eea1b150a350480fa7a998d24fd90a250b85754fdc57652d9b2e991946e428c0fa52d9b2e15d90a2564aab6472900a27a819e7a9877e9aca8b61f193f69d7859eb42a51e15982d209da162844a13abbf8526bc150a303e9ea6634947252d80fa15d90a250bd42e6d750a36cb90a2991946a6b854733fd80f9428dea6634845e4288b5a50b9b5e11790a299194726b8530f8ac858284045774c394be03e9ea615d54c3af7858d52fc0fac099b514c3eeaa03e84666d44fc30c58fc1459cec227b8d5a3ce8b5645940fb5eb96b64c3914e4c380fa2ee457753098d103ed30e52d846a15d80fa2eb88622c189a29b9ac2e83740fb4c3846a03e87be1df878652d952a6cb959206794c6564afee52f9551531e0b227894c554ad59204394c7531992915dd30e11a959252d9b2e15d997d53cc866377457704295e903ec0fa4c3846a15d94b654a94f22eb88622c1ab9e26885569b9ad0683754f352d94f205595926cba0b22789b1954ad99e172846a6cb810255596622eb8b0aae7952a0e8855ac328e3e1ae8ddd598c46a5649b2e53c95eb634a9f66d0555708c85ca564819e554e1268358256856552b35c8ce6391544b006afe915dd30e15d914f1168bb935bc19e2d688dea57b08115dc5765ad47ff35b9b5915ddb5652d9b2e1ff9592453930e356952a15d98d21d69abe6d7a6722ed833e6b8514f6d595561ff94b66cb930e03e98d25648d5a15d83426d7944a564877e453a71e3b884ca3cb96921cd86be66c917b1569a09453d17a35689ee6c695522ebb02a907913a45355535549c7515dc78627b819e2eba41e8568576ae755571ff94b621f955659895ea1d69b5e634887e99c9abe6b885f21df8ee213286be9ca8f2d57ad4b66cb87fe6d580fa564810e21f819e35695ea1df87c6055a0ba160a015598c7fe4c3a64697ea6423af95ea64f9c7e0d0a86e) (packedGroup 6 0xaf68e7239a86fa393839a2f480fa65cac8e03f82d640799760c087e564adaee52399695acd59e3b0ac5e54f426f83f8b469a1826e563daf2568ae56663426f3cc87829f8a9ae96281ea40e91be48491b29a3958e27f992a09baa6a71f83fe1a0a95151ff0de5ac94ea5b196c227f93e22af8ec259791ba46f8cc2469921251f56b3c3796b171fcf328d68caebe356b39a196b164ad92a27f878240e91ca40291ba9bc8ac242aac2207a9adaa6b9dde71f558f5608ed254f903a46f921246ea6f246c90d22b0a7060b49dde19a958e17889e6356923e38756b31e08b4653a96a25b189fe4f88ed23ce91b246d91ca9a3915a40293723df96b2364a10e07e81ea841610f23688f29d596ad841d22609c96aeab596a91a7c69e137837aa6b60ff3998ea222880f9222ca060ba9306465888a0e560f335d81ca7bd59275d4875664960e30dba681835e07281784f682660cb2749c1d831c4e24ee60af117a85d823c7229f660832b09605558caaa5585c533649c52a8a474b127849a1d2522312692da48848b304589f233188b181eca1262060773a8a4f581ad222014820a11fa61517ece9217e541300aa6e1260c366a418982504606727d89ea701603760382fe5d146b710186b5767ce6639d9d9d80cc5368aa5d9f76780f980bc536140a23980ac6f68f760230c89b191b8cec61b8601b1d59ad15ddea025eb4c7731d86e61bb9775805c13e0ef601349480f9803d18a2bcb0bd5f0c19e35692e11c0e65eb648e451b5c70258286d6583513f2ab913d1c0c6ea1c097c1068c38a04281a17c1ca221d582ea7c151675cf91665d4570f0ec970d801cee20db86c9800c75656158532b498517e8e93aa9a9bdd6a3cb4e7e8591f6a3917d520cab60ba83954ced4821d59339644d91e1d597415cdd9121d597353c0e2623c0a259477ed5a916440f0e291de1bc9bdd0e1c3ce0e1840e1d8ab4d7f5eb4a4c1483b07388397f4dde26c4425b096826684f4e7f578959239f95a97f2e506ab15dafa0e9dad08ed3ca08e589f1dc989d7f1d9ae0f3a47944fcb4a44f5fc38dea11e097a0797ebc7565ca5fa32d59b2d7e6c7565ef5f9709582628005f8f097a0c977addea5a95f871d597b97e0c76e5ca5f7f1c5ad2d7ddc7565e65f671d59755360c7565e8497334b856a25c8d8115cc5729455f570d08ac2a565ae32cf9ae1079cd220794d8b3148586362515334b857231484c109ec27a4545f4b2e38bfd7d1c156b0b808e2315f4303688c53eac8c20238cfa3eaac428c642c331282c17cecc4603bdd1e03acc922f280ee03a49732f58bda25c84e5019e51a0195f332a8abf54b7c17615b92dd7cad5867a1c7565415dcf77397b5498c0d24984f1f022a995048cf1ea239e8502dc0b60485f232c2a5617c1c2e65b35ef72c3aa9d251c94696e54f3234a66e53c40eb03aaab17bcde9e97557071c18c161c297057b8cd3aa8d5ecf0eb8aa5796de5a5ed5ecb1249a357b1edc65e75ec32da85b17aecc863258f2d2fbcbeebd15eab0d09f857a8c4929aead297a7cb92c065e9ba0084417a5cc963774cff3218c4633f41b349086c906ade265ca400306a800206c412301681217a4d252a985e8b03481457a1c14ebe081557a0c87e2125e7b08f822579dc06e96b5e73159ab7101fef3201f9ce7447880d06bc16273981ad72fc56e9814bbf10a92f916ece060959cbe16ea54a2ef5e6f314857e43759e3158a505068d4fe57f810e5d8415f0578242068593f64f99e179aed426c149b35e997aa26c97a178cde325885e63585811257f5e5b5e785ae541567b59e97bd77dddf66da5e4f626983578cd62a626962d789d50607d97a954dc7fa54d5e2360e87fa60a5e1b3569915781c8de7815ce79498c31261c8de261516f7399915261c9ba2df913645b9276bd88985781cb8244d905645ba91d0b1c3260b1acdd780c5068b45df73679b4577cc78abff558b6e587fa6e446a3ae9aba20ddaf5d190c45e562462f18b86421a85def1dcae7d734ca1273451731d59af507fc1fe367aafe4ad8a7a45c927ea7f5deb043810a6705de7579810a6775de36c28d9e6bf56939349691777c2d20baa6d203e53cf26e93cd776d02e9c45dd73ba860ea225dd34179279093c24e22b5dcf1d59b09772c36e970a6ce3ba8e5a1b15dc71d59aad770c7566c346e31b8a81976ec7566c45db71d596a576bd2429385dab11fa6754a6cec61bb8f15032c14223440c703280c64a645f7040821a4da41df0c285f6a4141d30778b6a0745da32d1959a7e7953d767cb6a2944cf716c8cf5763e6d2948541f367941d762d6a27e7965d75fc5ce07282b175dd4c6a85952ab49821a3bb855a3745d6f4fda73e0f6837a36f841975acb522d69b2d758e402aa9a159755ea3a761569355b8741481c9f648153b726fafc54aed6926c34ae701e8ae5301cc064ae47ef1fb9ec53e4cc963e44c171ea93b5176cc1617644cb3b884c9749c9bea57474b3d58749175c92a17544db3d684d9)) (q (packedGroup 6 0xc11996528dc7822e4837e9ef8ee274086ce03e80e228d88a139cc88a03f8d3f1d6957d28dce6628d415b28481591b4c75a1b44a372f28f31285c37e1e28b92265cee281e86cd103d1ba9bc840d25dccee391488bc3780fe20dc75a77147e703f9dc51f6cb462e580fa2858e8628d46d303f969d103d2d66b443fb1d6969d0e7c5ce4b28d76072a2ea39186ba24faf22207879e3fe41fb284a0f24e4925e2da8996930ab4103fc0fe2e581fab4983fa0e7847e75b439f2e581fa03f83fa57aafda4e2ad26156855622d86023d58f9a0fa879e78b87561d294f640e91ba9bc91a62b08b464b287da1b4996e0d2840e0e780f60458ada32bae22a0f9c151b4dbde66990326f1ae222978ada12d82867a643fb07e80fe2e595524e29d7607ecb9603f81fa11fa67653d903a46ea6f21d583fa79086d26f89c667798e4d1b4d03a46ea6f246991b29a391b62d18b761d5a01a770aa1a1078fce0e68e4ea6e9d063d88cae0fd80f66bd897699b9afd0fec0fe1d59b1203f8b9607e847e99d94f68068ac2a83888a1d88ea29f8a46907ec3fa03f81fa53d903a46ea6f246991b24348ac24e287561b487e66f89c663b1aa1a3f3839a39982d219a85e248f99dd1f9c5ce40e91ba46991b29a387566b49b0e3f3a9ba32b8d9239046d317d81fa53d83ea4e280fe2e487960dfa7be17c999e08282129e7873e2c78f5a1f98ad29f0a92201484b619b8ea61b447e740e91b692e87569e59b0d0fec0fe07e94f640e91ba9bc91a646d915a1d583fa5508ad220d94966f89c66718aa1a3f3839ab5a8cb239c8e6a0b89c1a54b83fe70c89e61f9483740e91ba46991b29a387566b49dc2a6e9b0a3649de2b5a821a9239af50fec5f607e94f60fa938a03f8b922e587960dfa7be99d85f2667820a08482860a3827e086a79e535873e2c78f360fea7c2a48a06a12d859a02a8836b3943fb40e91b692e91b21d58ad2228930639987f62569d4e34f83fa70c4d3f375903a46ca68e1d59de23dfb09282f8a7a14c968d07ed38a07ea68653d80fe552875640e91ba9bc95660d28ea217d8ac25029b1265b8d3ea83a7061bc9afa1d882d20e79ae29b380f66bda79eae78cee6c685fe1559cd9559e6866b4554b806888b1d59b020baa70665b41fb53d80fe1d5888a502a68640e91b29a38ac21d581fa6b443fb1d59c622d18b763759c3e23e9fee91088debbe8f620fe912d07ec5f66c49b0aa838ed23ce93721d8a9fe6bf8d9208681f9222e68653d903a46ea6f246da4ba46c8ac203f8b76806834a9a387566c49b0a6c08f3a3b49372222a9fe6bf9af63649c8934fcea228483ea2e49a969b4925e2da8d3e552a7c231d88767a7555f0a1847d0c0c1ca0c0555717d92b1552cea22848b6a4978c761369b41550c7566b4aa3e6c354f703f9db54e2c0febe252af9bcb045176d2ae3dc85da3c152af39c8e6a65f40ff4ab80fe69285ca4e2995e172903a46ea6f2174b046559538b03f9a4a172941a68943db3938fce0f685168cb52af03f9a4a172967d4a8c19e27a8abe489872609a51f34e79e99114edfa46e91a646da66a2af8b462dd8e76be88f723c183f624485d90f6c72639343731e0a92d09bc9eab0840ff03f826e0fa9f026ba83725af903a46ea6f2c1199850dcc0fe09b837255795990dcc0fe09b87920f6845256642d73a9832219c40ff47c82d60dc826e1e4879a27fac9e46ea6f246da4ba2d192a2509a7962b4996a39380fe04389feb2791b692ea7962d191ba9bc9426469915a4e2996a5aa839aa868fce54b83fe39c8e6a32c87e665d52a34a885aa66252a327fac9e472900a46ea6f24a8810a66252a32b089fe09d90aa0ff98750afc79255582bebc951f347c8b4609b8f9a76251f35b0837353d826d0b5c26e0b58372557903a46ea6f246987922d1958e3e6959e667ad2622d855a15585fe47c9f9ea8f839aa86ad6a4a88ad20b48e665528a126af9b1a9dbafbd47cd03a46e91a646da4ba2d195424abac5ec3592a67d6a7963af82d25718e662b49b1a28491f2a009221563ceda83f8f25557c792c004373bb9826d0b5c26e0dc94f653a82d65b0437309b94f62d1ab8e1e483da11483710f6c3da7f2ad2553dc792c0141a308f81a1527c9bac2b48fb3789fd11c4c712b7447f31fc88f94dad36a91c547f1d5ae154e4c5ce9c246d71d586d5103c71610351dfab491dd4d0cb624d0415f016815d15dcf5e15d4d9b03e9911248c49a2484c772a19b351cec6ee1ce46af1ab9d1d189c61a18948fb70488f921eca1e21e4c731458c710eac0860ea49972a489952f4cede73847d3173949d0dec75631d437353d94e27e794ed07ee9ae07e837a2c189026e7430355785990b5cb461f49d8909bc26e1679a4909bc26e0b596be40e91ba9bc8ac25069aea566b04266142d709b8452bb39aea89985c60dc426f506b0de51f826e2d1958e5ac89fe3ce903a46ea6f246d915a46ca68e2d1861a64a834a3b4ae563df998a4e293923658d9a460aa1a) (packedGroup 6 0x4fd81ea08786e21d5874a54a8dc29dba792aa28d923af8a9a1e789fe95aa3f28d3869245c88263fbaf2a22799c51a4df361a09ad11a3c5f6087840e0d78b9602eaf724fd81ea3d583ea1d290be22dad26180952a598815a1b8aaf6720abe917dc06610387562b485f6717868e6a79ba11a3c35e02e875610380662b485f62d18aaa2e891ba4699c5e9899aea3b1ad9e5a045f717d8756103821e27f80662b48aaa2d18b9e46da4ba39c9b0d17dc756103835e2e580babdc93f60199a2a1d290beb49868e1a485f51b8c7564cd922652146ab087840e0d78b9602eaf724fd81ea01987564ae922670b469321882221568f561e78366a859e5273c92229db882e232465b1968fbd1a3c35e1e78f561d5840e02e821e27f8ad22aa8b462e783ea9899e2e46e91a61a3879ea858ebe8fca34eac49bc61a096811a3c40e0d78b9602eaf724fd80662b4875607a821e27f8aaa2d18b9e472900a4ae9c1609c811267646870d785f7598ad2510dca12b289c42236ae6e576421f02e835ebdc8e69019c21e1038756bf6949a01943f73a786710f8cd7aa7b883909ad1ca40282690d7c40e1d5940a019421f10387565028f7601940ff103875656495aa39fa661019c40e76e80660d7823e2e5840e03f80ba1d58ffa1d69db21d8868e07a83f610d82220879aae0d98b9242f831e0f8ad1a805805110dedfa46ca68ea6e91ca4028ec208f840e02e8b921d59de2074826b2d187566bf9afa65b89d2067a7f209aa83614e96850fdc40e3fe875a1d583f66ab840e2e5823e76c87621a3821e08881eab7e91ca40280ba42f842f1d5802a6bd80527049afa65b8112ae643f71038756b7e91ba4509afe6bda7e665b42f32d18ba2472900a46e91a646da66a2ddafa239d96820ff83f63dc8f0629da8362448fba10b406703f806621f840e2d18b763ce8ffa3b0adfa46c91b69a3a66aa6e8a027c3afa239d82f20fd8f7211489123099ce5019c0fe0d78b462e5840e1d595622e891ba46991b699a91b29a3823e2dd8f3a3fe8ec276ca9ba1d8868e07a806625b8a02281afa239d84520fd8f723c1ab0a47d912e3448c6a36a40672d187565588ba246ca68ea6e8ec23ce91ba46991b608f8b766c0906a7c3afa239d84520ff83f63c191fe29d891201943e328483669ef879672b83e1074f0c6074435f1d5840e55580ba0d79cb256143e3953a8b50d7c40e03f80ba0d98756555835e71995e671383ea111a69e522a98a6f886e26ea90be9e086aa014435f0d7840e02e8756ad6958610d948a1d89fa10d7c40e28040ff03f8353103883503fc5f602e83e220180fe1039db903fc0ba10383662e48b461d58352284831e6d58ea2c3aafceb5490aa03f9abe3af8ed619c87ea9458b062c28b0ea26a6ea737969215687623518d923e292829b0aab68328ba50d4cf3a9a183ea02e90be10383662e5875600a9b026b48aaaad68ed2a838f7e1d88d921a381ea0d49afe088821e01483160ef869e022866219c9a2a1808e9e5a48ede335aca50d4c40e1d59b0291791b692e80ba0d989d23698da2440840e1d59b0291791b641191b22aaa6866b4aa0e3b4940e50183521d5ae6a6bd435345a8762281a6869bfafe20d783521a186922bc88ea05e8fc6466869e8ce51033999c7a0ff8e570b4adaa29d48071038756201ae7925dc7566c0944e6ab480702e840e6d787562018aaa6c0480702ea68620183e22d1840e1d58ba246ca68e02e90be2e59b0a00a9b123b4aa0e68aa9fe1d888fa1a38222087805212d85de13793ba65b45f702e840e7ca83e317d83e11fcc5ce25d41d32da881a9b287f22568e56c4f81d143edbcaa1c99c543dc2de48e50ab0c78ea2c3aad52a3f506bb6badbd40cdbca67186f67019bca6719c1e3b1a9813fec40e7704e731d58e713aac3ba0efaaba5c34e739fb9aad39ac40e8004de75308599222cb9a27c8cc64ca4807103a0191f9dace2599af11e4e28688f9e46144a2aa3408806b01a30d1b4cde68e345b755aa1c1103dea602e42e31278be61248c0a3aa866503fcedea2f40bb1d580ba03f86d240e82e22b0840d0b8cb9622280ba76a40ff1f980bb1d686d203f903a39c80ba46ea6f23fe40bb03f85b61e4b0061b4903a39c91ba9bc91a646d915a46c83ea3d5888a2d18b7656995ba3f3a4660e68e4e1be8c1a57c82e202e8de278b9f628cf9d0631c40bb03da46639a8fce3068cae3b1834a4aa8ac256dad6a32c95ae54b95b22358d5a27980bab524e7341a85b528dc02a5a44777038a54e2f29421176c10a16a90a916dc75a16d80fe6b345b71d68e7228d90321b4903a46ea6f246da4ba03f9aca9e580fa3fe903a46ca68ea6e9db23b093ee4fa802a4fc8de23ce83ea46e91a646da66a2b084062d1875619da7be1dd81ea43e910243d91ce42985b66ada9b61769ab916dd03a472900a1d5819e27a922609a810a16d503339c8a361b4903a46ea6f203f8b466b29ac6509996528dc75a1b4903a46ea6f203f8a363fedaaa)))) (q (q (q (packedGroup 6 0x1b8c0fa91791ba9bc8b461b888367e7aa3e59748371b886aa03ea45e46da4ba20be7965a846e31a480fa1aa86e20d696c266288071bc968d1b8e45e46f921246ea6f245091b208d83ce2aa8a062d18b765b999ba0ba8342228a966a058f620e588b23da81ea44b853214f9bee38488da25fa9926fd4383a2d83829ac469301998da1a4882e019821e62f845e2d187d61719f9e657469320b80fa01986e21a49952a3a96511a4c69203e46e3019990a5a696411a4c8061a480662d18e7622886e11a4c0661a44807019990a590880661c482f03e80663fd882e1e6995520bc0661e69892656965a201c2eac35474b022808619c46e37e796311aac0fa1a1caaa2d185f21dfa8b69aca45e46da4ba0e0d8a694787c503fc15a03e8aaa0e086867e99aea2d18f3a0f3a6a21d887ca11780fd1a1caaa019868611787ca1d8aa0e6ba990a39d93251a4d88eb1196551a1c0661a1963aa3a98dd1a1daea642918259043831df87cab0f87c5056c0fa056a6465688b462aa826a91791b692e86e22e59fa6560802a765415b056a64603e85d29df87c61d8877e0e045f79a68cee50e43832aa8b462e891b208da68e0e083cea07aa2a08196e90e0c0660e0965a64382ea9c198910e0caaa2d18ba246ea6f246ca68e019963aa9aa7420baa0fe3af8a7a0e59872a2a811663e415b03e815a99195a209a8b462aaa45e0e084c37e995810e1c77e838415b1a1815a03e8aaa91791b21178b460e083860f384c212baa29130cb4603e8aaa91783829919af10e1e68e08d83ce7e982061d8acda689435343083523ed415b03e8686917a6462aa8b460e0815a6baabc66dc415b03e83ce991806603f9af2a8a96c60baa70668040ff91791b699aa4ba41191b208d83ce2aa8a062d18b767e98f3a4ff93fa5a880ba44b8342228a966bf9930639b8f6a01c891603faeb625e88e63fc815a465438346da4ba1b891b208da64617c877ea2d8ee21cd8386629a68207a94360e092ea1398bea17d84c11a1c0fa1a18692117afa699180661a398e201998da11798d23f08aaa1aa46e3127849262946ab3b48f3a0198b464d8802a01486e21d89a52b1889ce1aa98c51b8c0661f085c662546aba0e98cd1a4c0fa1a1a646019963a0ba86929c198922aa8066680aa0d1a4c6861a3c06662f468703e8aaa0198b4617c877e84287369a0a0e22e891b692e98a61a1877e17c801262c8ee2a2d9f3a65146874b3963617dc55652444533b0a68e2aa8a062d18b7639dafa2a6e9f0e3ce8f060b78c6a307912e1148d1a47d90ba46785e646844af1d887c910dd0ea139442f01998b9106ccc280a435317a8a0d09ac06654c421f01998dd074ee5e9c7415b3b391d5013c45e634ae8abd48ee298e803e008804e0b281b22f484e503fc8a23a0a45e46da4ba4c182ea3ce91be48491ba9bc904646ca68e2aa8a062d18b7644bafe601c81660698ff23faa51a23b945a2038d96a7f8e0e29e889a0e540bb3a0a99d019c0660d440b31d695a9019c0ba02c815a1038b960c7835e1d290bebdc93f6b4981ea06080fe36f82229b6806608791fa472900a10b92f212b92ca9db8b0629a406702e835e3d580fe103af721e7a62642f875601995e24ac95c22af91fa46e9546469aa86a0f9a2a5758cae73ca66d03fc40e02c80ba0d78b96bdc93f607a8f5698983ea1d58b922d180fe08791fa46c916a106826a0748a12670afe271088dab9b903109ac0b202e835e1038b96bdc93f607a821e47e80fe10691ba450a6260c7a7e610d81d32e480ba02c815a0d7af72103874a01981d22e593f607a821e47e91b245a8f561e780fe10689d229c826910dd1fa472900a46e91a62af8b461d59bc6a1c92a2399a6d240c441b1d5840e672875602c80ba0d7a6261039bce08791fa472900a46e91a603f8b96bdc93f607a874a05680662e4aa864a89c0a0749c1d03fc40e02c80ba0d78b96bdc93f607aad263d5a6260fa87561d2831e05680662e495e257095de2af91fa46c91ba45a91a610d95d60749546576a87226da8c23999a2a3649abe106855ab0ca6d902cc40e25d80fe1038b9602e835ebdc93f607a8756989821e47e91ba47291a640285f602c9bd24a899cd17dc5f602e835e1038b96bdc93f607a80fe1a1815a36fa6da2a6a7861d5821e47e91ba46991b692e8abe3afa626019868e75399c67c396823c1874e1fdad82b68468f47e91ca40291ba4698abe1d58e765a090fa067a83517dc0ba0d9835e1038b96bdc93f603f86860568dbe9b68a9a9e187561d290be3d583ea2db93b2afa821e27aa06602c813e17d468710387566c0840e2e580ba0d7af724fdad26106840e2e580ba0d7af724fd80ce0d9821e17defa20b483bd087c0663fe40ff10380ba0d7af720198756578959203f8abe47ea62639d91ba57091a6a1c9545056c68e17d835e3d583ea10387569e4868605686aa0879aea2599ba1087c35e02e868617d83ea3d5815a1aa91fa46f921246e91a62e5840ea85af72) (packedGroup 6 0x27f824e7ad91ba46983820d6a95a00a9a3e0b79cf208781eac0b9b390b7c01203e8aaa0d6a95a07b81f227f9eb646c82360f3aafe46d904605e91ba4698a062dd84c2be88e767c38ec60d482de1f78f0646594163ec8cb240444c303e8aaa0d6a95a07a80660048b460f389fe7ad91ba450824e6c89b3a6d288f266284af27f85aa12b438303e811e074a6269918f561e190be0e0883a6bbafa27c382d21fd802a73caa6e232438303e80129919aee39d89fe7ad91ba45091a66b5a72265a437701998da03e8aaa2d18066074a6462e891ba469811e98983761a3421fbe88e767c38ec60b487f60878f050ddcaaa637a63661a43533b1ab11087ccaea8c41d30d481d2087424f27f8aaa2d18ba246d915a093421f6dc8b4603e8aaa0048ba246da4ba0e0915a46c82360f389fe0879af20d6a95aabf81ea6d3a4966cf824f0678d5a2b58375087c0120f380fa2aa8b462e891b208d821e27f91b646e91424568a060198b766bc835aa8aa95a6c981ea5f09b3e23c84c20938d920e59a01130c9fe167998e12bc112331888ab2288ad0e5c5aa222424f23c81ea450a96a26bad1e2158a7e1a5868a8c8a33637d824d087daf20d6ae91074c35203e80120f38f3a2d18aaa2e891b692e8382af19aea0dd8a062dd913623691b208d916a4ada68e0819ade0749ad66b6aad69258d9207a821e3df43772aa8b462e891b699a819e35692963db98a9074c01227f8f3a2d180fa2aa8ba2472900a46e914246ca68e01981d268043532d180fa2aa8ba246da4ba0e080fa2aa8b460048ba2472900a46e914246d915a46ca68e01998be63898da0dd8f3a27f98c64dc98ce0d481d261a43772aa8b462e891b645691b29a3806662f98e26368f3a3b489fe4dc8f7e6338d920d48862ab589ae63281ea48985aa61a43530198b4623688f29d598c9074c112ba5411f03e8aaa004811e91781d25a78b4603e8aaa0048b96019823e11ca45e07491b692e84ae0d491ba46996c239d90aea1c96a10d4e6465b1abc65a8421f29ea959074d1ba9bc91b641191b208d83ce0ba8342a59af96bf9411f01998ba2d180fa2aa8b96019801208f84722e891b692e84ae03e8066004963a0ba8b9608f847204790ad059ea6a62f411f019809f9c198bd013c066625401303e804e00481666a7959d004c09e013801203e80662d1821e0bd920a0478e6618a81d23c9a1f2b1ea3ad087e6462aa8b9656fabc6569877e3b8aeaa11c81d20dba8420b494a9059c04e004957d013c0fa513804d03fc77ea4b404f01380fa02780122aa8166087845e03f8efe3f5434791791ba46991b646c83ce2aa9fa6510944611440ff03f9aca9919acd087e45e46ea6f20878efe0d1aa3e5a743475b294e6228421f17483460d49b8a5b482ea087435391791b208da6466a696d50d1e45e46c82362aa9fa66a696c9059c77e69a804f013944e03e404f013801205980fa91791ba4698aaa6b19aaa98d9965013c0120139ac909adbc27e99b89087caaa0d6a95a07aa4a2064a45e46ea6f25b4839603d82a5059cff601380fa91791b692e87da19d804e03e809e91791ba9bc91b646c82360048aaa087a4a24828b4692e8aaa28c80721f783ce2818b7639d8e6e3d894525b491360d0a96624581660d1aeb60d48ff1087c012b7080f9069c1c206d8e36969404f00480fa01382f6482811e192862ac27845e89aa222708a1b5013c04e99180fa02780122aa815b6b380ff7e99aa9013c67699180fa027a45e46da4ba46c82360f380122aa8a062d18b761d5804e03f912a5b5a4a24828a32a07a9663d8807244d8916bad877a3fa40ff91791ba9bc914246d8aaab70a4a24828b4692e8aaa28c807230b83ce2818b763ce913624581660698ff2946880e6b1969e22c9965027c0fa004806651398b9004c01205680fa2aa8b46027a7929908ebe2e891ba469959e560883654f409f03e80122d1809e91791b692e80fe5688aaa13040ff2aa8381027c26a004c0fe05685d2a1a80fa027a45e46e91a646c82360f385d22aa821e004845e3fd87c21d8a8deaba833a29ea78a0dd99be6fc8e763328f050ddc2369a38205004c21e02780fa91791b692e8b4600483769e596c50dde45e46da4ba2aa9fa620b421f03e809e91791b29a382360f385d2087845e3fd87c21d88206201421f02780fa2aa8b460049b767e99aed004c77e004409f174a86a17480fa087809e1178ff61f0876276c80666438e762aa9892ad5a871027c21e03e806639d88a258e401303e8aaa17ca8b662c80122e891b692e98a666c822ab0d809e139832a0dda60103fc6e203f9da203f80fa1a195811b8c15a03f959d1a4c3161d283c50e0c5f21df838112bc5f21dfa8b69acaf9e62940ff03f815a1b8845e03e869291791b208d83ce12b845e1aa9af21e187c2171883b0198885201c7621e1aa2a70044af12ba8dd1b8c15a03f86aa03e869291791ba9bc91a61b89aea0d688063b1aa3e59c88371bd9681201da1e2019721)) (q (packedGroup 6 0x158aed91a1c62a19ec75a12b83ce0568ac25b2a4765b5462b1718cb912bc01207f835612b45230c785f20cf91c21988a6a437435700481fe148862a1729b5ea1a83ce19e87620d5467ba4b852119adaee99c9b750d3d0be0c78a52c22867219a8b0a1fa84b60d38fbe10b462b1df824d148c01207f81f212bc31e9d7801220e831e3a8aead07cc1fe148867a16780123d5878642f831e0b5adfa46f921207caa12a588aa236483be00a998673c9c0e65c41f30b5adfa46e91a62af80120c787863d585c642f81f298daa86a1c802a6c78e663efa02210b41f3b7e91be48491ba469801207c86866ba42d70049b5e66287863d5801207c85c618a835ab4e859e6d78f5642f80662d1802a5679b6e4f889fe46e91ca4cb914240281ea6d282d603d9cf209b9b226ce8aba23c84ad19ec1fe14887d61e1845e00481f23d59b5e42f831e0f38b46b4e867a2afadfa46c91ba08d91a645083461a2835a3b1aeee00a81ea1a3998654f8c22abf997a0b583ae73c997232fa6323aa8e669e7834e19c42d73d5831e9d690bea9b83be9128aa210b8fa269f84b60b58602abd468f00aa636aa18ada73c9b1d1a2c01219eadfa46f921246e91a607c9aea65a801207c86850d1cd024388bd60d146873308abe1e1958216a89fe386909a3648d5a3e89ada3af9d9e3c1467b00481f26d780060c7862a662835a1e18f56b4e959e6db93e216a89fe46c91ca08d900aaba868687699420ff827603d84fa2b6867a8b546871a0a1d60ff827603d85262b6a2be19ecc46438462b0049b5e6bb452300481fe6d7831e0198b469d7aeea14887621f1859e680862a6dd9af27e79b7118acb4699c9aea5609aee33093e22af91b246d91ba46fa68e99a91a6484ab0a4269d9e5c045230f383572d18bc66ddadfa46c8236a379af107fc52203c81fe0198b960d5a86a698a881148c0f20f380662e5a7021d8937d130ecee0f64453114965d03ccb9601980f211c81fe2d184c20d5a64611490ad130cb9601980f211c83ce1f287629c044535b096a27e796bd10bd99ea684347438a5e66af42df2b0834240fab8503cc1fe0f380f21d887860b740f303c81fe0198b960d187c5102c7224314387984838207081b696c82922344383162859a1568d7d0ddcac20d0ae62ae1434f1949d8e29543471719a3d03cc0f21d8a64607f82f30f382df9c0835503cc0123a887c6171834e1f185c607f8012284867ab3b8ea26eba64618082f219c832298687ca9f88a9a3b789920a7828e03c9b5236182dea2e83450d5d9fe5b143533a59ed50d3e79ebe686650d1daea99c9aa50bcc6529c342df697a6726a241ff0198b961dfae0669681fd09ac7229c9424f17c86bec38a6b2156855617c9cca08a866219983220c48ea64af422b9ac855662c999e12d84ba4909559087c9560e8895907fc0662e5aeaa11c81fe9e4adfa46e91a646da66a46ca68e2af8012baa877e17c86be9ac8b461f1a51e0a685c625c8666b2d895e2278e666a0ab0a6a241ff00481fa1df85f21afa6b21f287c6947829a25c85c6b2d895e2279a8507ec77e17c86be62c8a123a8a0767ce866507de66a4568ad692981d107cc31e470836e2848b8e3bc90da49ca60213941ef3978669074d15a0b48a561fd9d91065c1ca001893e35da2eac5781fa39186ba206af2105ecaba2b09649047c6f68ef40bb00c8521013d32a2e8401303e944e00480ba01381d204787863d58f9e3648dbe2969ab9047c0fa2aa8b4607483ce02e804e047817a065826a0d187e5065c6766b383ce2aa8b462e891ba46991b646c93f24fa84526b2417b2aa8ba246ca68e08daf4e05ea92e1d8aa2a0819b8d05eda46af19a5502ec04e07481f602e9ac603e80120f3824e27f804e9918aaa2d18ba246f921246e91a66b29ab605e9aaa0d68352a5688826ac417b9919acab658d9295a996502ec1f603e8aaa2d1804e2e891b607491ba469a66a46ca68e0569ac602e9aca39dab0a6b340bb047877e013801203e83ce09389fe0db896e2aa8b462e891be48491ba46da66a46ca68e08d8a062dd93f24fa9ace6ad8f3a08188f205e81ea07c81ee102aa2e29f8ece3b28f7a02e920a9288f6aa9e8e1502ec0ba0b490f652b8d4e929417b2aa8b462e891b20f38b762818f3a44b824e27f91b6411817a9a3a95a29e83560d3a9fe34681fe065910507fcaaa395921507dc0fa2aa8b46004804e2e881d20f391b245a823607f87863d5a6466ae89d2afe81f62bb8a720bc9ac907fdaba6b181fe6b341d310b804f04780662e581d2013a646989a86a1729a3d013cb4603e81d201383ce1aa8aaa2e891b2087abc6a8a94ce690421f9a38236689a92e1d882066bc404f074811e03e80662d1821e03e8aaa019868e013a92e1d8aa0e638421f2aa8ba246da4ba17c877e0e199b208a82d2b7d98dd074c11e074a626991821e6ba80fa2aa8b462e891ba4699b6e39da872661421f0dd83ce04781d2989a6463d5878642f801203e8aaa0198b96) (packedGroup 6 0x9918a7618987c21379aaa187863e55e9079189c40e1d88a7a75c86266394a7b1899b8d29dc40e29ea67229d98b929edace29dc6da8a14a27011acc69919ea620ed7be541972a5ec979a9c697b51e4cabe2d0804d1b0c6c25e6477b1c3ad11011eeaa011466b76c990d011ecc601145b772183566f043ab5ec979a55d97bd011d0aea2080461f585b60ea97b916dc046a2087d619a83ab2849e4a8a1acee289a23e1e4857a1438a9e2a885b6811831e0ea466b4f1a2850fbd7462d083ed137c68a0d3803d0b8dec24384047baa9ea601198de01180fa7a987d617290aea20972a2d484de6388bb20b844df5ca801263543ef5d294fa5cc974633089fec2d4047011a88219a97b9011ecc60fb804603e877a42ba88220e90ae29e84de29d87726ba9ada06789ee83d4a7b39d83ce2ac9b3e29e9aea574875a356819e6aaa4aa83e82d215f9e8d29ec6f661395a120ed7be20e84dd1dec0fa1f087621e1877a29e83ce663a47665a4a7b5de97665dc9a8e39d8d5aafc477b1de8a7a137cab21374a7b0f38ab239d9af2a1c924ea37477b2ac97be137d89a1bd9aea3308a3d0fbc4de2ec83ed137d0aea2084de004b07652e44dfc1d97b21f2876276c84de8a146c35ec877a5ed44df1bd97f90b8d8be63698ca1bd86c1011c7d615e85ca13780461278be62fd8c0230282e2b4dad1655cae2e51544df13787d529dc77256044df51284de15e8a2642b4a73865a18213da17d289e23e88b880713da285040c7863d5802d011f07604080450fbc80652e410304087ca1d88a260fb801290d43ef76c97b1040c7d615e856642b85ca7a987863d5ad3a1d083ee04090b697aacf6925410304095ee97a90b5296c51288c4a575d2973a45994f9293e60aa4f4a430f38ec23cea479289ca265ef4a3f3b08e76b8fa939289c0126da4a0f2cf96891b0cd5a1b04a032af8cc2a11addd274c0420098492126893e0758d7616349af3b09ca91fae6f6509404f27f804d1f7c0fa1f787e9221cb422219629161cb2a2c3895a16189551facf0a1fa8ec66e0497f85983fe883497b26889a621ba5fd25dc13a04b842d25cd59616a9b61239c9725ed48db23988da8789e0125cc5aa54148ef2279519109cab210948eb1d695bd22cc2ea2ad88b1239c8da81784f281c48db822a1e28b948b3a05902a08d95a2915958122be76ea8448a36b99b666d8acea565489b2d09506b9597b5221d7f6618ae5654948833c7a2e51b0cec23ce8e761b09681212d72a5ef979ab92960520fd65a643935e63c483b1dc979920dcb42541979a5edae56581482f1d699651f9d8d669e9b69182d5765e645b3686988666da6725db445319a98dd0e0dbbabc0415b47e91ba469815a3b087e5056cabe3c38e7a2af8159011c8066d9402f011802d00fc5b2114402f00b801e00f842d0c6c60a0e08319201c0125ee47eb5ec8f126b047df3309b611f6c75a5ec477b2d09f9d1b8c5aa56041d327981d11aac6e22af86aa0d08966b6397f91b8d85e5fc98a258946ab58b989e5834643a918399182ee0e4f743832daa79eae7ac9a15580220758de6312838116cd086beda9962938022b26a79d0c6cb6a9e785b2295831a913ab1a37945b316c883e026838116cc1d63798c4e0e04453421a6c6295a79e0c6906e913430f00481a612b8a12019836e0c386421f182c6114803a16c868a1f28696b2aabb23ab8c5630f860a79c86aa77283b21d6895e23586e11aacb0a2da8a420ef9cf2345931e1aa460b06984ae004ab9e1659dca06482d21d686091a5c2c60db999e2658ee23a68b161b392325a4403b00e92e916cc01212b81a61f185b20db83860b186420c38696155855a15a877a9b1a6ce02892be2098c4220c875a1b8477b004836e0e182c6190830e667877a0c68a3e4af8c62bc68d011decb6a2c28fe629583beb159cf21b8cd161aac6e2905469700484ae06987c616c8a120db83861f282c60c3999eae7a6c69b380a20b483b21d6860a064859631386961aa83f24af8d6a73688491aad99e1d096922c48ef698086cd1a5cd02206af09182e4a22af9ac916cd086158ab9e9b144530db8b8e3bc988243643870b189963b88afe2c48b163ca86ce1d085b245e41a706985caa1a86850b1c60e66c41a71a181a61e18b96019ae05069c6861e18f5612b85c61f081a60e182c600887790e1c7863d5ad3a99184ae0048b460d183861148e661d6860a29799a2a869991182c75a3c78ada65943873d5ad3a1d686aa2979965069c01212b86861e185c61f0999e9918f562e58ef2b659076182860e1de8386b48aaceb2aa776aec8dd216681c20699dae4038b06289add646e91a69bc875a1a5969d1dec2c647180920fe9f5607a82a50e1c01212b86861e1ad9641d860a17187c299183460e1877a3f9969d1dec6aa00443876678b461d6ab8646e91a69bc86aa0e186951b8d99a6689bbe3319bb10e1dabe0e146ab4218a551a5daca659a8326ac468719e8b9601986861a3c472baa468b))) (q (q (packedGroup 6 0x82681560b5ae6605642d73a785c2a6b874a4e7415b1e0999e9349692180ab15047c03e0118472006811e056877e838aef1056c11e00f801a99187e5048dae699c98d5047c03e01184720068012047836e1df838671a8695047c046006803e11c80126d7a6461d698ba6aaa6726b3403f006803e047840e6d9411f006803e048811e00f85ca274801a10380461128782aeb869e5ae804e565810a00a9ae67c99f7232b8e662b6874abce91f1047c01a00f840e011844a047801a048c40e506aef1047c8a25ae404f103aef100fc11e6d9804601387be00f82c6172812200e811e11c836e006aef200185f29d7955a093822a1b1a7ba0b483b203e86663af8b52399a8a2315929e2338cca3309c6d048e79200f411f00f801a01385ca1df80120939bda1df830d013ccba00fc03e006804601387be0489c9e19a82f2047412301385ca00f801a11482d662f81221c381590b5cb467e786f604898d9013c03e00687e6006803e1f18762114804611c801228491fa2af91ba46982d60139af275c98bd0b5d1fa472900a0048a127c7a376b3b86f68cb93bac479582144a08a09ba39e0ec83aebb88c4647a835698498fd06cd8de1dc85b5056c3566aa41230d58159013c6f6a0f9f6a142acee8cf404b1b89ae900fc04611c801ab4c812200f804a6d982d6637404b011803ea588d929908eee3af859e04887863d5ad3ab4c804a11c801a06c86f66ba8cc26b98b462af804d06cd0be06c8a0207c98d906ce33e50c9b62330a3de3408e8a73c8a0900fc1221e18f56b4ead320118472006803e00489726d981b21bd9ae506ced321e18f56b4e943242fa3226d88cc28da90e234084ba73ca2d613ea099048c7863d5ad3ab4c804a01184720068122167a642a588ebe3b98d926f9856615882e206c831a1d69b890c6c6da6b241b306c87790b8e33e8c0a13a13e83fe82683b287c41b347e91ba46981b21bd870e6ba9b861e441b32af8a02b588f0d048c7863d5ad3ab4c804611c801a00f80126d980121de87dd012c01ab4c959634f81f254c403f2848786667ad323d58b8e00f834e0c78ea60d18ada29784b6bb69d16156a79e1cf9e3e963a76ebe0403fb4c8786040803e0c682e2297401b0dc80fe011801a11684662e18372048803a23986261768ee29c7af863cb84ca01287261ef9f1a8dd80eac47937a822a2e6bce84b619581b11c9c6260dc8046048801a1768ee2ae546c313da05d1afe682ae4a8b5196d6061c897b9176c46654196065ee810a11684661c885da1afa099189c046006837219686251afe6e64e7465b23984662e187be7c6a3761968ee29c78f2e13280eac47937a220a089196c7265814627011812200695061198b860dc86263b8a71e1f18f2e132a9e203a86be3968eb61a28b626e99606042a0d5189d5061168466581810a189a6e64e787268264627119960654197ba176c10a11684661c8a1968268156920a49a7898a55006c0460dc801a11c86261e2a92e5ec84721e28b920df95061968ee21b396065ed85da07a84422c89881196d7b22d096065ed948e5ee401b0dc80fe01181220dc844a189836e00e8cba1ef86c23b8af5ea10a71e13286ce9ca8bca00680323ef865a1a583311b0c03a5ec8b425ed97ba3b0adfa2afac0e46d870e92e83aa5e5462704897bd0eac77e0b1824e17c822a62980f90dcc1220dc804611684665e695065ef96061bca7a23ce972a9da9f1640a81ea789a75292697a10dcc0460ea97b220d837211c43ab011844a04883aa20e85ca27495065ca979a5ec97be00aa76a46c85f6ba097a10ead7ba0ea9729048c12297e812201186260af8471189c122553862519ee3168f7852682d4627239947a989ad96364867a5ee97b618997b119ed51e5498abe19e412301186c2b4c84667b68b8e2398a763b6a7ca3cbb04ec0187be8dd9f1a4ddb11e822808a7a2812129dd5065e68a763b197b929dd7ba5ed960672a97291b0ed3299186c25ee47cb0d087ca41649af6b189ae6b24a2743a934d226c722093969603e4047baa8045221db6a1fac68663847cb9bc94811f0d71e1a196591c9c7221c297d919ed51e5489526542add64a18d41189ccc21e4461f1bd96c1011cbba01143ef5b1a67258e40f3a839871011d0ae01180f26b9979a01981a662f40f303c804631f96b90bcdb6a1dc98d503cc0f2011acc60bc80660fb903a19e91ba4ab95310fbc06606996390bcc89a58140f3991b0b2a2083ee01180f217287c21d8861e0bc86265b942f30bc866b6ff863f69e99050bcc2f219a461f1879c9e0bc98dd187cec61bd87e68948abe47e91ba4698f161c9850ac1740f31f2a2861d880f26ba861e1c886276fea81e642461f53b861e5b840f31bd86f2b13965603c9719187cb5e06993e264287ea59043ef011a8825ec83ee17287c21d897be76c97b90fbe88218787ca1e083aa0fb461f2219859011d0ae2ee8045137e55a3cb4047baa804628984de9919ea61f944df0118a260049b5a) (packedGroup 6 0x5db96265d18e861c282ee999403b00e80f9048cb461a188863ce812207f41031a181021f043572d19d790d1d282418a6ee6354123048903907fd6525929e6659041f31a19a15048e692059411fb929799012c7ca9bb40470fb8122047804a011801a171834603eb16a07f81f21f18cba2b09aee1d8aa0ea0799590d1c122047804a288801211281f300685c66539c8632e9a79048c44a00685c61f1877e00685c601287c61d8811e006aeea2219db2048411f5ee801a10d81f2012804600685c6617aeea1f18f3a5898762047877e5fc41f3012804600685c61f18762006aeea1df972a76c97fa102962d012c04a011844a10181f21129b6507cc1f263741ff5c681f2595404b012878eb068019074de0e006404b0748046112840607f804a64186fa0d29ed203e99066528f561e198863309f2603dad3a0d1404b00a844a6b98f561e1ad3a0d09346006844a1be9ed203e9b62012835625d83473b1801a17183862b6924a0d1a5ee32043571be801a1718d0267ba36a8cc9f26141804907fc44a00685c61f5845e5ae41d3011844a1018b4607f8356074936e4e09f9e4d541d30d587863d5934647e91ba9bc91a63d587860048abe00685c6b4e845a11481d26ba83da62241d362f91fa46ea6f246991b62d19f9e919839a61eaf0639981d1116d1a63418fce61c92a663e445325da79907fc046112840600685c61f5845e07f9639112c01a10dc46a78344075ee84065ec440b2af8caa41691bab76a8dd101c4061e68045101d7b62d0979a7e797550fbeeea006404700685c61f187621f5846a11784060fe804610297d9011c76201198ea1df9bb9011c3eea078045102d72e5f5922a5f7440700685c61f5846a11784060fe875a00685c661698665d3962ab928cba5fd44070fe875a00685c61f187621f5846a1178e7a1018cba1aa44075d297524c997450fec01a171a8690fbc1a658f43933b08ec66bc43872b3a08d0dce286144a23d0d3d05aa16431b8cfa072149a2d10c3cd5a1d7abed0b8d4ca3cb42d77fe9f9228a9dfd08ac636884421f535821e1cd41f7934a58e014873e1849691056c34aa39410320f98ba1b7990d03fc6866f6404f2d782f63a1b051011d8ee76c98f100fc6720b2866500ed1b692e97967ba9605006c04e03f804e00e8ee23cb801a00f882e1df86bd00ec01a011804e040803e97e845a119803a597953e1df815a622988e624875a46081f661b415b1df82c6056882d040c22a006810108ac03e013801a1df99820c39869047d08aa66404f006996a0478046006803e013845a61aa672663404f00f811e013801a9918f5665a953e2e1834a66286fa7b480fa9208b62734935a65d411f006804e0e2804611c810300f840e660404f00680460138466597404f006804600f8102006804e61a4103112840e59b404f2d7801a10183ce01385b26808bc6663404f006a646012d98265a998a0d58966659403f5d5801b013804a011803e1198b861dfa92e047810a006a71e3b88f2e13287c61a282c61af8eb6a788b626e980ea835401b08a811e00f804a1dfa92e97e804e011845a119801a0b1803a0b581026f642d71df82c6056875a26b422b013811e00f804a1dfa92e97e8046116801a1df803a08a995a2269a1508ac77e0b1875a6b3815b17c824e08a80fac1c8665047c03e012877e0118466006811e3b88f2e1af83f9047c03e012801a011846697e877e11682c61f185ca00e83fa17c824ea2d822a9d7ac3610d8665013c04a006877e0138ee23cb86be34f404f006803e012804e97e811e172877e056959e566875a460957e07dc24e03e415b1df95f622688e9047ccba012410308a85f2093a8b61998a26ad8404f011846653a404b011803e11684660068102991804a16785ca013811e042815a6ba98be2d783ce9209ada06789ee356827640090469edafe607d80f9056c10a11684661bca09abcea482a4fa13a0ff819e0e498caa759b3d012c7c61d8804e012a482665b06605584e28319342a9880fa0b5810a05682e2140a0710b5c2d6572ad0257142d70d286f273b967654d9539012c11e05685aa01298da99c9b71056cb868dd9f1ab3b93bac47a08abcead06022a48286381d68e4824a8494103011803e1168466006815a1728102013811e0b59aea6bc9aee460a0110b5c10a11684661bca09a055af3a0d34103011801a00f815a172845a11981029908eee0b5831a6bb95826baa6423af9caa62f431b11684660d286f20c6810a82681560d3ed06920a49a865a93e6d2a13ab3a9aa10c6d59a5678cc27b4a3de03e8b6233d42d75a8861e5b096be330a3de920af0aa3196ad056c45a119a86a01382d6056810a10282e3826af3ab41a196095a3d50b5d5320b588b280442d71c886f2573415b0569aee1c8a375056c6f28dd411f560953299c95a1013c3ee5a8403f00f811e0138b921e2837e2658ee21b3af5e1dda7bd013c046047801a103803e01395966b98782112abae00a96ba04286f2)) (q (packedGroup 5 0xf3834251da47a03c8ebe6faa61a045804a03e417b00685c6a1a800605e41a70408006112801a171a86a07481a66da9c9206c82f218f41b33ce8346a6641a7074801a171a86a040800611283ee027417b1129b69040c102001c1d200140f300e801a17185f5001c01a17187c61df803a0b1801a00185c61f187629df81fe00481a6a1a8ea298681963cc8ebe33b80f205ea74103cd90e596993a6249ae264d400700685c632e801a171a86a0fb83020bb800606982c6186844a595990a2b081b2a83400706980122af963a03c98beb7e91ba9bc91a62af8a120b1800600685c613042ef0c082ee5ee43031fa97bd0bbc60a5ca42df2d0837618d82dd0b1c2c61129ac20b1844a1f642c70b180660fb81a662e875a0b1c01a00e8a6200685c632e81ff0fb83fa21241f38cea37213c8506142a2fe825aee28f641d3bfe8019059d3ba61f9365048cb6a9b1403b006affa00e411f92e9046bf99c464c140ff0f3aa429bb404726e949e367920e383403b00681d211a80fe63581d2006846a03f9b6207c83ce0488046074801a11a80fe991803a2d781fe3ce811e6cc81fa05980fa77d9b462818985059c77e17ca6b2a2da7ba535ae8e2674123074801a11a81f2bbc80ff01181f2004a64600681d2117868604880fe07e81fe40e91b29a3801a171816507fc1f2011a64600681d2117846a22140ff07c8046991801a074845e03f412307c8046991801a074845e07f410300681d211a97b100ec01a1718cba011a646074803a040801a11a87e5047c3ce047409f027964d047ddee6b9409f5b8a6725c7403b040803a0748046004a646bfc8ea207ea6ca0b4801a117868611a8122680809e58e410300681d211a97b22d0801a074810200e845e26496062b0add646da4ba2b083aa04741ff1a1963907cc01a074846a5ec810200681d2117960600685c632e811f5ca811e5ef4103991804500ec1fe011a64600e8b6a00681d2117b0fe17181ca24f846a040877e0b186a239984a6166830235282eebbc8b46006845e1a181f23ce8f7249aa6c240e9bb6b75410307f8046991801a074846a0e081fe011a64600681d211a845e1718686040839a40e91b29a381671f1876205940f368080f10e6c01a117963907fc046991803a2da801a074845e17181ca11a81fe1df82c61a88e66129859a35297b22d097be3ce8f7249aa6c20e1e082b7542ef206ae7507fc84a5ec403b00681d211a845e00e8012bbc403b03e803a91797d6) (packedGroup 1 0x7e804b006803b0019a21006d77e001c01a18a81a60b1801a171803aa1a87c61d88a629df8102001844a02785b2059849205e8f3a635a672))))) (packedGroup 0 0x40c45e17487cd00eef8600e40f33b886ce65789969539a3267c409f))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,18427027660813),(1,98989),(2,14524141822477),(4,28504801821),(6,98844),(10,195),(11,33604328075),(14,17139788770845),(15,32796657811),(17,2292128883922738765),(18,98996),(19,23376049760797),(24,25682068111),(25,41730589),(31,1025761389542119606821),(39,17143417897655),(43,2021455024098396693),(44,6767788291013136),(45,4758337235311401481),(46,26882154633),(47,2021455024102860837),(49,7444423326555459079),(50,15969948349073),(58,4331669298864549543),(59,8460291599344807),(60,1177994473567530265947280),(62,55673428),(63,1659508228144506892),(64,16587345965713),(70,16455277830799),(71,3848347209169072567321),(72,32805067460),(73,31861334693),(82,17077427297),(86,2092913037876144136),(87,18420581800457),(89,24473847849),(90,4403831274281687125),(95,8495884658107016),(97,34283296927),(101,4348978423872445073),(102,34290918095),(104,13747660005897),(106,14177456371727),(107,3910693760801284),(113,3699788614818142854),(119,12599999410835),(121,17487022119591),(123,17006523673236),(124,4401858540228079657),(125,1088250721374673073409156),(128,16246168177292),(129,13460100970200602),(135,15145850993842),(138,16787446985269),(142,1182670669673065281819782),(147,14662797978285),(150,6694659757974025),(154,4263980323058196),(155,4903334576521486856),(158,27686410889),(160,12116140036113),(174,16798746204776),(175,34276208287),(176,65395429),(181,16795923720277),(183,6672910922248),(184,17142348097716),(185,7472301440264725),(195,2201845783663259725),(198,11429480518182),(211,28870509868057),(212,34289330869),(213,4476812066831901),(215,34133033501),(220,22322139689),(222,33333740089),(225,47284535836),(228,34139075191),(229,2039503990657667601),(231,4602413933149896337),(237,15483263068296),(248,8071331963807877),(253,17141933099156),(259,25945752093),(260,3418389980396046),(262,15959188598313),(263,7444210364093853209),(265,8743642769976),(267,4510438475514317956),(271,6838846671109785),(289,31320001173),(290,55403563),(296,8174203790447113),(299,13287177862685),(309,66974437),(310,33081648821),(311,8777845916420296),(326,15966583984169),(328,7507558723311769),(337,7894519165300879),(338,7297071899817102),(339,8319554244680394),(348,31861331621),(349,16593130987181),(353,14113844841115),(366,1966424600940137999),(373,22279759104525),(379,6768546510085769),(382,17213353193141),(385,32930351748),(395,2861375151288637205525),(400,572145603695181455173649),(401,14045654620809),(406,17062846288412),(414,15964966015017),(415,3465172475251024423),(419,7894586810249360),(420,16791887753861),(427,4512200725850324647),(428,8636626584839842),(429,7894513926599199),(430,32408456880),(432,5779590532582920),(436,4293627074702516272),(437,12531143836217),(448,8494029635422896),(449,13218338632249),(452,16262654489),(462,600858699613206753325585),(467,23380884757065),(488,66940575),(494,2292128671981924400),(500,8494029762536073),(507,8388127270444164),(508,8777501772176017),(511,55617600),(513,21485604389),(517,8319547656460970),(528,8777842149134533),(542,4439649722338194067),(546,2039503990657671209),(549,3681984076846471689),(551,31726835789),(553,32005767281),(555,8988125892803746),(557,66938015),(566,12116951109673),(571,4258589148525377552),(574,8951012522253888),(577,8987505407400095),(584,586198588888659606420137092),(585,4258303820544907832),(588,1569904771330367199652364),(593,4511425016630686861),(602,8494579525966481),(606,8953351021090446),(607,16375136443421),(608,501446277529962246306080911),(610,2996110820121608),(611,8317002341982285),(620,14183645094428),(624,32945055924),(642,11288262496807),(643,2183901960053234232),(645,17139788770975),(653,4367592538462569626),(655,4476744293722686),(656,4476738641607190),(659,2078994880227672922761),(662,3176385752659681321),(663,15966584522793),(666,15766344002196),(667,17556950868681),(668,11429482091022),(692,55617565),(694,15966584508457),(696,2182526808952676878),(697,2165852236374370325),(701,8174891275690025),(751,13147066669705),(752,40023381514),(760,14592593963652),(763,8777845780097204),(764,4457805617201508002),(767,7826077127376555),(769,8564054375080580),(773,17066629300793),(793,58818656),(796,1034912703361480397316),(797,1178151542236581403903130),(809,595709333491861189265001604),(810,14825075131313689),(819,16246439254668),(828,17144351915678),(831,17074569449637),(834,5038041743505942),(856,2272956119885648305802),(859,3805351367162385),(864,52465729),(866,16317976496781),(870,28495620126),(882,15422877698693),(886,4185192337487710217),(889,4258587778034507908),(920,4277589817034116233),(930,17074703682725),(931,4602449397242234018),(960,4403688126772703792),(967,32930613897),(995,7894514061615240),(996,8742730934877878),(998,34273585823),(1002,2217814681016895608969),(1003,1173569424516829970999),(1017,32792193077),(1043,28671613352473),(1054,32792199221),(1055,34155127023),(1060,15283953413257),(1063,4331880540387248268),(1064,34284584593),(1066,17139790604953),(1068,2996171402994012680),(1077,43648570890),(1082,33350340308),(1083,9776969032201),(1084,12113454080017),(1087,64087735),(1091,2290401544027255313),(1093,3419213807233032),(1102,34154340069),(1103,2996110820120584),(1107,59081375),(1108,62215845),(1115,1959036859198928617502),(1140,5779876015788556),(1143,8738942892453945),(1145,4257175713551239177),(1146,4475784486940414102),(1147,8317003689433200),(1152,34154076905),(1153,1750638642908635662),(1159,1533938090377750545),(1160,1792762938340823075972),(1163,23665917993),(1164,65392295),(1169,32407133901),(1173,21245010063),(1176,16934842733191),(1186,8316999641100300),(1187,4494081046277872273),(1188,8330916694072),(1190,13237652943831607),(1191,2183901960995908116),(1200,2183900653704983062),(1201,24205521631312),(1204,62212749),(1207,22994559117),(1208,5984763572326273548),(1209,31319214733),(1211,22280832846357),(1212,32408182473),(1213,23380213643801),(1214,21243959945),(1215,41101321749),(1216,32274470565),(1217,23376048437785),(1218,17486885526699),(1219,12186609047564),(1224,13148413566601),(1230,27430831692),(1231,8738942616629812),(1233,33604332179),(1234,14521590422153),(1236,16524814699726),(1242,7296243507993732),(1245,16036111927337),(1249,16455825729186),(1251,33612457130),(1252,16593391540881),(1253,16315023723145),(1254,31193928328),(1255,11084274406020),(1257,15209858668683),(1258,33349817032),(1259,2183408072502833207),(1261,2784860963088401),(1263,6767926801885736),(1264,47270107721),(1266,8811583144565402),(1267,7931138043846221),(1269,4476807770038297),(1270,4006951489757085355),(1273,2995182450250107400),(1277,8987433856999566),(1280,17557086395582),(1284,17557215627426),(1287,14539888238304782),(1290,14252498304657),(1291,16383072353937),(1293,33484819109),(1295,32677945038),(1298,27418237575),(1299,13041429021),(1303,8317623645330053),(1305,15483398859918),(1306,15283953413263),(1307,4602448914733434018),(1308,8989158426897049),(1311,24444698143),(1312,9857469239274504),(1320,25952075417),(1321,33742489740),(1324,30120388684),(1325,8636413163690666),(1327,34287992462),(1329,66928270),(1332,17556949818060),(1333,53312690),(1334,134101095440362763878709435491167241),(1340,8953285933372040),(1354,66968735),(1367,7894515136405129),(1378,1885177543000644157492),(1438,17482425622044),(1453,34284584601),(1463,17555867406990),(1473,4474338619714464297),(1476,2309344253519954783876),(1477,17144230300872),(1485,13769706606622),(1501,1957447782857956143638),(1506,3398695166929699643440),(1538,28476211228),(1556,33341632596),(1568,16934842748566),(1577,6131276118674681941),(1600,24603865621),(1607,6147208718346656282),(1609,17480558378014),(1611,8670639491474582),(1615,17479216169535),(1637,33483506377),(1656,16447756389007),(1658,11152187264132),(1668,8670639493312150),(1675,4494292362021395106),(1677,4494080773544569506),(1689,2273371086018267145366),(1695,12462161474181),(1700,8494923123350156),(1711,16798344123028),(1733,4331809623768406170),(1744,586208347920316431466054810),(1750,17139785613465),(1751,33476143769),(1759,4475091396357649),(1808,22962928652814),(1812,1206513731595149070056986),(1821,34288516753),(1837,30254903953),(1838,24335165587),(1839,32122948237),(1840,17553721497759),(1841,4458051561390173858),(1842,32670838453),(1843,4115214007216728735),(1847,4494292360816854178),(1859,8988677405264034),(1865,14536584854256145),(1877,1569904773301517074340364),(1880,7473132520638476),(1882,28507683357),(1887,8493544427823752),(1905,25817016349),(1907,63012976),(1908,13490761415028249),(1909,63794847),(1910,14641718671976465),(1914,7050088975180297),(1916,13287467073169),(1921,576978741138354081641489),(1926,3681703568247914526),(1928,4582848594143644188),(1929,14175547701263),(1932,2347211537732044077080),(1939,2291075676702546358300),(1942,16518481994268),(1944,7047323542626825),(1946,16522789568561),(1947,31856085641),(1948,31453435533),(1949,9434640181114893),(1950,10876906703889),(1952,15695472822345),(1953,37782032),(1956,30252567205),(1957,17487961642190),(1958,1792762621682010100868),(1959,2272739524612303164548),(1960,4494221511301352077),(1962,5849893584409),(1966,65396455),(1969,25807577628),(1970,4494080773544569509),(1971,4439367421643797129),(1976,16524813638827),(1980,595841809091410179678606468),(1981,31729202828),(1985,6767789370259989),(1992,33750620812),(1996,16996028190855),(2000,15969947816583),(2001,8176401219919497),(2002,8987161406308011),(2009,33320),(2013,47743542),(2015,5047132832655487510),(2016,10874740047388),(2017,65073217),(2019,1625876454459603950601),(2021,2562979757172204040),(2022,66649153),(2027,41452062),(2032,3428937805285842961),(2033,1774170528419719952918),(2037,3139916886899135101465),(2049,17135758298265),(2051,6146152361876272652),(2059,8174203247551017),(2060,15964408406569),(2061,4041991681919467548),(2077,17142344150709),(2091,7507558723302033),(2104,17136699140761)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (packedGroup 6 0x54479b8e088928e4435f6cb959227a89be71c4257095824a8024253094835d1b7e0d20999f8d1b5c7565fe46bb1d5962d0e7c7566094387215a9110dfc33e03c435f43ba0d2090a121071cfde02d41bb1b596125f186de5f8419709f828e0bb409f065809e0d7821a23c942a403a6d621b897a37381ba3488d320718b6a40881ca257435f0278196375409fc37b14a065802a02787560d79c5a0df81ca25fafb69108f6a90e9e6a15fa3a90dfcd92367942e70e409f065802a0278d9250b9679027d7bec37979e3ce819600ab14a12483ea0278a9e0d9837e50a97b22d096065ea979a2b089ce3eb409f00a879a2d087ce46c8b9a0e1844610c81ea0868dd61ae809e0e7a421027d812027a4210e1c02a1f391b20e147cf3cea68e3e1876211081ea086941e5ea479bc5297b11aee716c53981d0e7c9f2273981d03ace1eb048ba9027c9ce60f404b03a804a380809d065c5ce1e490860e78196408439f07285ce1e4839e0a9881a1e641bb06e83e6b7b439f1e0820a08484921e480a667a87d62da902231781ca173821a421883e0bb87ce0e785ce1f786ba4c247cfa2a87ce34e86291f5c84a1fc87922c990864d19cba10a83121e687d5212c20a084849267a80a61e4483f197ae9ea4141c72e4a9ca12499ea07180a6256483b9968a2d20dd4363a7866520be6b2155858d00ac33e773401300a801107dc1f6004458716180110f8c3e2004470f1c38011205d45e00447f325a8011065c19600447eb37980111f9c7f2004402f00b801110bc42e004424f09380110e7c39e00447df4e4801115dc57600447db28d80111f5dd7e00447d369f80111a1c686004467b19e801119ac66a004464b19280111f3d28e00447cb4c380111f1da9200447c320580111efd4b6004479b1f48011187c61e00447938ba80111e3e0a6004459316480111e2cd6a004457f15f801112dc4b6004456f15b801115ec57a00445831608011073c1ce0044563158801115ac56a00445671598011156c55a00441bf06f80111e1cd6600445cf17380111e0cd76004459b16680111dfcd7a004477b35c801112ec4ba004458b162801106dc1b600441c30708011155c5560044777ae092f51dce4ba7f541cb07280111d7c62a3ca474b3248e891c9cce211a417b34e846900ac02a05e41f700a81f51c3c02a57b470700aabe91bcc02a22b442f00a842d1b8c02a488443f00a843d1b6c02a26046d300a9ef11b1c02a7b246c300a9ea11afc02a7a646ab00a946d1a8c02a68d469f00a9b411a5c02a731468f00a9ccd1a2c02a3a3468700a892119ec02a329466b00a9a2d192c02a5c4463f00a8c7518dc02aad041c700a81c518ac02a9ba462700a8bf1187c02aa26460b00a9cdd17dc02aaa445db00aa801174c02a3d345cb00aaaa9171c02ab1c45c300aae2116dc02a9cb45b300aaa51165c02aa6d459300aa5a5163c02a490455f00a9d5d148c02a3d444f300aa58d132c02aabd44c300a914512fc02a9ae44af00aa63d129c02a9db44a300aa4d1120c02a935446b00a8c0d0e9c46a1f5439b2d3ad710c9c67a0c9852a14ba0990c9e7fa8c042f33108399001c61a55c8fe60c98092007a44e2fe83a60bc80062a8861a3c991de8c0864a8f943271868fe655c82ca0e9832511cd3be1b686fe1c296d90e9c3a63f9446764587565ce445f21f8cf9014c02a2a58a8a037a58e64c80510e9c3a641e445b00a8aa67a7842292d4453312ae99112c70630599d910ddefa9f79dbd103c57a945431b0c68a0a14386c1102c4061d59315101c33e50243fb07582dd0fbc93e00443db16380110eacbd6af3439b2c2ab350e0c02a12692d90ddddc65e5434781ba336149a2cd0cfc006004430f995874d0c0c11e41542f315782dd0bbc59200442df16580110b1ce9e50d867109ac762c2341ff2aa8b3a0c341fb07f8f71004da3a5df8066625977e1d59a2a0049a265df83ce1d59a2a07ea64691d9a4107ed77e07e977e09ab06e1d59a3e68a42bf0d68772290426b5df875668a801268e42631c5a3d507fce663da978907ec06668e41d37749efd012c59e012809d06cdc261d59831069c9ce2799b2905ec49a55b410bbb7a3aa90c8e0a90840f37d9996d03ac0ea8e1a39637aa39903ac0ea37f8df28e840eb1b4a389027de3a37e8e0690a404b37d8e0a906403b00e8246095a12d00ee192098a0cd006c4a282c401300e8012006403b001995e012809e03a85d277ca0ae00e85f20cf80f219882d2042978e5c9826a580410b00184ae625409f012803a2d08006657809e10394a20af978e54097925808abe04287222e8911646e82d24699d82bab4103894853a80f40eb03a840e00640eb012809e00e80066578a121dfa8b662caeaa17c833e03ca7ba199acb61f18ea603a829e231996219e40f39458481027c09e2e5868d027c006148804900eca16027af86942800600e97825c9978665780f258081160b740f3027836e0408006027af863b88f2612fb0661df80f1) (packedGroup 6 0x2168ec21ce979909ac7561c59605096c23eacc42570e79c15094deb23da9ebd081cb1e2c682ba22141d38308f6a82e40bb70c89e27064023007914e49481a20748bba920844e0cb80222a6886221080ba0b98205088c75a6004207218a206081875a54442071d6980227897fd02ec32e5f195aa6e69b966e4958a7c189e287d4023494801e0748bba113832e2eb8b062c0a48245381a22e1849aa7389a2108842a0888aa69e78ee23b5860a19a86163388e4600880ba79c88460dd82e611ca1ea879a0da225a025074c01e4539252068af6e0cb87fe3ac9c4a07482e688441d35f19f06884403b00ea11a861824a8d9401f92081a20cf801e6c081a20cf979e068833e6308b62b8081a20cf81d26c4a6726b4836e49bae7a0c79cca29a8011007c33e068820600799966c3401f0cf81a26be82060cf801e068ae021268252649981a5799c6670683ce0678baeabc8b066eaac92a7c8f32a7384bd094c33e06895860cf81a26308206288833e00781a2b809b0e5e79af606789e21fea8421e999ae8faaaa684f4207074833e068ae026c48ec23ce958663082065e7833a0db9fc5081cf3a2df8e762ac8efe2889afa5e7875a0af83ce0dd9ad2244a4aa17c905649d82d2ad8826a08141db0338381074c33e11b8bb9007c33e0078e2a22b8bae0608b0646a401fb8081d200781829b987ea4808701007c6da07481da2ee846e2a787ea007859aa4f80920ef41dbb80920222b41d30748c4612681da022aee209482569268cfd095e48e02e87ed076c1da0688226561425312688ae34e86a1089c25282c888209541d30608226039a9ce9b9ad064548c46126ace2074825a05e8e3d096cc461b193a9074c5c283788e636341a32eb830e1638426068818211481d208980deb84a6e6b418922b8085b21ea849a2c1aec638a87ea3119e92b5787c609687a61ca86961b2430f1638426068818211481d208980e6a73a6e6495ad06248ae0216c87aa2e1849a99b8bae2c08b062c28b0e2d8ac92211830e39186d2a1085623b5860a7268c6212f86150c3c7c62d8a66e1d5ae0222c830e60d88ee609430f1d587aa0bf992611997425cd830ea4e48ef278898d22ce66e391806222c47c71d588ed096c7567f0825a5e8abca5e9458f10981820688452074ae12b41856a454858e1c0eb7a46a458f1d587aab80920299b91da49487027b197665d8b0965da445324888f21f141d3173845224f92529978922b808426126b0322ee82860748bae3388cd61828b062c3858e34b9152480861e2678a9e25a832e25cc4be136496b02a85f6259c6120b3458f338a65e248859a38f8d3a1b1875622787525f241d3b8081a2074445349485ce1149152391445325989220688426060849a1568bba173859a1eaae022e1828611881d22eb866a3908b022c28b0e3c88dba26684be2a985e611480aa1639c99259c93e9488922173859a494ad9124fc426085892206081a21ea849a24f82862ee493f17392f2b80a66eb578c421708cda24f80a61669202c0a493f07d8c061e949239208426068818296f88eb09f8bb9109c756b8084265ef47130d08ace2baa859095c2568074427b8081a216c84261b688621d597a25eea93a49da4ba494a4825eb874e5e945b31d59f825ef442722b8d921b688621098bba2a681a2b8085b21d597be1ea8f3a3e1927a9bc80f21d597a2581972a2b283427df45b3494a4821c087561ea84627b185b25469592c259515109c6da2a78a9a2e18a82b8088ae38a92523cb8d921d587125eb97ba10997bd1c4d8820de86ce1ca992d1b6eb7a2684637582846254241d31d581d258145c704389e21fea9be82c41d31d597ba5ef97aea779729068e9b21d5ae020748bba11385c6108842a0889e860689f9a1da979a1d4a6825e541a31d581560689e6282741a305581a282745c70748bae2c19252920a9b21d5849a269a48a2688d3a2a685b21d4863654245b321087565e997a2c3089e2900422333b88627d1a66d074ee02074844e0d9b11a5198bb63638b0ea359f861d8844e1d5849aa19872a5eb87569dc836608797fa1bba52e4a482d21b69e21087e84ab8d41d31d597bab80821e93e81d21d597ae5ef979a1da9899074c7562d897be58181d25e6421fb80849a9ef8182088821eb7385c60f8cea61a3421f1e587561eaae2a6de83e23b0875210992920dd8d921fd85f29e794d6087aabec3043e36de8e769ef82221e583ea1d5849a58b87129de97de0b485f272e855a9e794d60e0977a16c84b60f8866e6cf8c3e3159fea93798291b7de4e6cf425309486dd112c44a4cf48e711b8e9641948b38fca3ee827889685048afade89a5179d2520cb4553019975d003d08e42e85e617a800e2f38551228c4f21d1488322090ee82c489b605806671548877ef9fba2cc488343b9f9505ecc8605e484b6f580665f8444b1869706112483f3108fa91fcefb63c783bd1f7c7de37e8e0690e47df9078dee90847d76c49ad299c98c11f3c87e)) (q (packedGroup 6 0x2c0816a14d853214082060948c926838f6a73e416b01d86160cf800a194865e1718b222c7816a671866e15b874505ac616002865e01d87b601ecf6a7d7407701a86160cf800a194865e2848a862a280761b2807a7b791527f79f0a7d487b605aa8aa753853614c9fba4399ce905ac06a01e9ede4549f0a185800a7d487b61979fde2a18a8a19480761b2833e284816a75385361d29fb905ac06a01e9ede4549f0a185800a7d487b619480762a18a8a1b2833e1978f2a3379a0e73a853265b407b2c78b22185800a194807901dc61600286522c88b1e1d1806a185833e00286524549f0a7d49f2e1ed807619f9eb101dca82747987e233406b185800a1948b222c785621d1400b18580761958b222c7800a4548745002c00a1858076195861a171887e0cf816a7b785620d79eee76f9efa7b99f0a74a83fe01a892a175976660091221c5901e8bb416b1858076195848901ec5421d1400b18580761958b222c78746185800a01d8c5a0d79d1201e9152751407b74c807a21f8a1a2a08c262319d3a05e891a752880e447af3501dc30605a9f120cf9dfa2a2807673e83be7d785320e387b6599407705a9f8a0b5835e7b792d27f78c2677e807a21f84924d29d9a01d9096946880e2469fa90c1c57a0b5416b0b592d20c18f6a05a435f17181e10c1c2d617184922c68a1e18d934a0c1a9922848b022eb835e7ec430704b85910b5ca82232861621f82d679b863e0c18436199800a7544307284980a79b830600287b674b4307284980a1869d2a7c49dbe7be92ee01a911a44890ba40792fe0c19ee617c9eee1ba97ed18fc6160b59e6e0cf8b222c78a121d5863e1999152673874617c867274a83fe76f46730029d2e14d850274f9cd6748466710d800a19942d71718a120b59b2e7f9866f19b892a3da9f8919bcf6a75446677448a2a74c463f77e83fe75446372a088c9188d7b6169979d185ca822328a82bb888c517bdf1a0029d59171cb1a2c089564b4895903ec0fa5be875658845c3ae78bad163c49e00f82ca55c837515dc66e18883750c3cbea2f5830d127c6723f9837511cc6660dd446f3daa281114edee67a4427b7297c5095cb5a0f38d6e3d982550c0c3ce0c0a6ed0ddc33e0dd43df2cfaf550e7e7be557a6750e6cc0a25c430f102875d06ac23e06a42fb16c979d05ec49a05e42db1e185750aec49e396846909dcbde1b1425726f9e05091d99e1f642432a4863d08ccc962fb421f59e802900dc756581821e00d80c292082321d597a208f8756043910ec30979a3b88842055a0a108cc30e08c803603087565ea97a25eb810e09142331d5a4825e9875600d97a29208756030803606882562ee823e1ea810e278824282ca4f21edafeea5d85ee8e4889e38988ad087c0360308756920821e0688232095d62258696161fe89e2758a402064ad920be4243278a3d508cc03603087aa920830e08c9852171825508cc30e00d87563b0871e09097a1087c0360308756920823208797a61d597a23dd810eb5b9fae09d985226281ea0ae42771d58ec21c782437f697ad087d622586961658a87fa2ab821e1d3423300d8756920981e60f982e58798463b0871e7f640371d582325ea87aa030823e2ee8036090846d00dd9961d482da2ee844e08c8756378803660f98465cf97ce1db827500dcbba1138f3a2eb8b062c080c208f8f761d587aa9208b86068a48a4bc8862aafac9216c9ec600da6e6bca8d9283787ba7b3837a3ba85c2187a4de0beea620b742db9209b2e665839d08ccbba030a4820b6844e1d5896e08f81aa08c82fa86842db92080c22eb87aa08f8bba11b82da1d5839a1e5979a1d596063ce823e1d587aa7b193d50e6c7568fc82fb26f97a50b6c7561ea87621da979a1d4a79e17c83750afc7b28e442432eb8b0692281a22c38b0a2ee842a1d0421f4628f1a462916245f916a1fe8b4a45d824271040c31d59506030b07e2eb821e0688b0e2c28f761ea875273f8375087cf76c1f85b249487561eaa48208789b2c30a3f29008cf2210421f3dd92529208cee17387e639087863778c9a39894f1030c0c27a1b07e7eb40c30879f86030876e494b0321d58f7678c871a57f421f1d59f8603094de0879f860308756537a482546876e378925209d9591030cec21dba6de48da6a632b871e0d0902aaef82be03d910a16792524148b7e1d58e42364afb249e92824188712b90a85a21587e2030888e0f788d24cc82da6084247262824644f42bf0d0876e9b7a60d0adcb0a4e342773cea93a49d927e401927a92e8ec2186838a2df87562818ab20af8e76626839a28f89121d3ad9a0b4871a1ed8d5e0ad880a246892a0be902646b8cd231b8a7e0ceafc20ef846203d827653f421f0e287561d4863654282fe72d972e2ed97d20d98b0e0878762a35439f1d598363dd839e113973a1db86de1c697650e7c2be0b487561ea82fe98e84665f983661da821d0c3c75692097a50afee361eb98b50aec7565ea97ba5e897be581a7be) (packedGroup 6 0x6d833e13741b718e86c21c4879e6678fa23bb81b51c4c6c218e8db61e7999e06dc33e1d58752109ad2622d860200484ba1e78f9a3d593462d08b9618781b607a8712b7e91ba0df91a6481aa8654347131738212164859906dc33e1e783ea4fdaac617381b616646230cf86211b0efda7e1464b1ac85f21cc85fa19286851acc82e9a0463b36086391a2cb829bb83024158f62413463b0cf9af50afc2be8fc447f0cf847d175c7160df44c31308079171cb5e455917e1dd448b0ba848913ec33e13e45430ae84810b9c33e243422b0cf807a0ddb07e494822a0b9435f1ef87c23c842e3bb882e108ac33e175419b171863a08a407b01e840a3b6804e2e383760668f82c018db636ba69aaa08f2638886661ac868a0d7832e87490861b0895e1f08b6e4f6435f3c9866621e835e874ac0a166435f0cf8f2615084861b0a9960d79d360a98f8d01ec40a01e470329b8db636b84bd1bcc33e6b443630cf975a1d599a50c2c3620c283bd1b7c33e31940f30cf802a7e6946203c46170cf979d14ed52a1e78616b494517145850614ea345145e386145a3251b6e3c28f3892a4a246d393682dd1b2cf323cb8ede12f46c723cae591a8c8f611a4697230ac86b15aff234041bb7a1833e561416b0de889a06e816919fc79e1af467b156866622d4673bdb815519bc87e291466730f82b9197db4626e9b31193c36a49883bd11cd57211c40b302ca05619393e6814464f14b8dd918fe56670a46231889755176c5daa4c41230488331020cc96b3c4077020816e01d404b012802918dcce2ba69a65027c476027847d185cd3a1bc41fb483925a07e45ef92f84b1175c75600d985658b9eaa64945d31368469171e3e6193a1f116ed75e1bd97e114ac5fe67a451f14a851e479452b8db85268b8427f1949c21017c05e31c41c34a2891e249a3c502ce05614a80b106dc27e06d81c21af457320c8791154c33e65b45430d987f1148d61201996fd13edb06137c0665e744d713ea091105c9be10540473ce8d5a01144cb1f7a3a68ea8dea8e4448b0678b5a4878ade1fea00d119e9464c14437124849a0f641879208185105cb5a06793b674982d24559d55103ce4633f8e3d0fee1d219883750e9e17a092a1010e6e15e84484fe845438f02281567d081450cec376b26a1d10cac4a63e542d73c8a94212f4267145a215094c3be2a88f2908ccb06a9941bb1bd884905ac55267440b3144853e812404f99180b2013816a17740b3013a7ca094816a3b681ba2eb8b0a2c38b662d8a7d6a9d80b23a48e9e1328232ba78f2e7b8874508cc59a0f681761caa44619840b33b682660d78bae2d881ba2c2aa7608ca7d62c0a646013816a2e382d60bba4da0ca833a1d5822602c435fbb88f2d0cee64610987525e7432b266818235842d72eb8b6201382669f2ae9e2c28b0e4b78745099c1ba2eb8b0aa9d8b6208ca7d62d9a646013a7ca05a859a0f68176a63a93e911944a1caa4da9e4ad5e13b826630fa559099d1da099ad7a5d74267874adc906ec16a92094d1013c2d649483a6bf6a792094832a2eb8b0aa9d8dc69f28dc212f8bba05aa48253482d63b684d6ba682b6013859a09fa49a5c5404f9f282520ca8bae2c2aa763718dc212f8eda3cbb0322cd8b0205aa48253482d63998b8ea9881e2bb8ad5e0a9899a2a9833a01381ba10997760999611013c32ac0c82522eb8b0aa9d8dc69f28dc212f832e0d7876205aa482534875601399223669e1a45b9f0687e404f1d5aaea415a4ba01384164e8404f1d580fa5bb804e5b3432b05aa48253482d69f282523b6832abc78b0e79f943e0ea8f2e7ae817a0f6ae9e120432b3d5832a1d5816a92094d20b5a7ca399aa7650f83aa3ad838e1199646648991a3669e1a23789ba0ba8ab669ba202064865e166438f1d5835e1d896a69bb84166c0435f09485210cac16a92094d25e99dce356ae1a90742d7920816a534a7ca05a8eda4948bba2eb828e0a68b062c28b0ea9d82d6a64943e0ea8f2e05e82de0c1ee9e1d142d73b68bae2c2aa7605a84d613742671d5889e586425305a8492126a48253482de0f682520a68bb9094c49a124802601094d20fe42036818756789416b3b68f563e08db636b816a08082071d68375080ceda3d5a6463e08db636b979e1d4837605ac39a2eb8b0e73d84be12ba5d901ec5d2aa0407703399e901acee20db83beba285f2a18a00602280d619e400b0028b222c7908601d85727848a120028076214806a17b908501dc06a002833e0298a12a988b222c78b1a2878b0201d81ca01eac8605a82020ca847e78a9da67299e1678782660e3853253842030028a1201eac8601d856e4218b222c79e12944416b0028a12920aa6101ec00a01d8a12a988492287870e072806a0cf890a4e6934a035813201ea48211f407b2c88b1e2c68b0278a9e0a7599e1678d9e1e14085b901dc202002406b0028a12a988b1a2c081261038961002c616002865e01a8076c048616002865e01d807a3528b22))) (q (q (packedGroup 6 0x1d4822105bc37e18e8792c0f9049054ed5e18e809607c83da07485ce1c481b9025c1f2075863a05481e206e837e04481d22eb8b620258b0e2c28305025c56207881ba05481d60258bae2c1ac922c081f22e182260bb8e4638f80220078db219c816d078f03205481d618e809607c837e17382ee3918e3e10381a2311817a36c82760dd848608a87ea045870a80941532eb8b0607889a221c8151078c0ce054c08a0758152c0c814d075c0969208bae2d8aa622c181f2218a992b57aabe23180ce0228e2abb88bba0bb939e42f8381025e4822eb8b62a988b06025a992af8ad5d025c09623a809692081e21738bae2c189a636ca9b2b248b0e2c2849207cae020b88e4505bc492311835e11a409792081e202581d615e816e0cf42e331182e10d7c27647a433f2eb8b062688a9a2a789a636cac922c0849207c8e46311846a0cf82760d7433f3118b8647a409f0cf809d05ac33e05a45bb0cf85b9239c33e95442030cf82010e7c33e0e744270cf8425088c33e08840bb0cf80b906cc33e06c42fb0cf82f9236c33e64948d70cfa0351adc33e1ad48cf0cf88f922cc33e4ce45470cf8545227c33e33c489b0cf9c99225c33e73f48930cfa695223c33e74248870cf99ad11ec33e11e48830cf940d21ec33e50145df0cf85dd11dc33e11d485b0cf9be1214c33e70c484b0cf9bc9210c33e60148330cf9c3520bc33e70f480b0cf96f51fcc33e64647ef0cf9bcd1f9c33e70e47af0cf96f11e9c33e5b647870cf97091cfc33e60346af0cf980119ac33e60646370cf9aad183c33e6be45c30cf9b05152c33e5a944db0cf98f5125c33e630444b0cf96450ccc33e1e9432f0cf9b110b8c66a11a41f30cf832e0b88e222ee88ae10aae021e9925215281f2c0c8bae495a6e6125833247041f30cf82e23888bba0cbae0222b842a136854a4948eb21e990fe0ddb02a30e8e2e94d844a68287920df8e7a07c454b0cf84da0cb82e23888bba22b842ab8087a6c0a925230e8e2e17c854aa73899e2c98b2a1d19322454b03e1ab88da0df454b0b88e22136b02a30e8b862a78a8247a44db0cf832e0b88e222ee88ae10aae021e992522eb8b062c28b0e2679cf62a7854a1369cfd152cee23358b8618d90fe187432f102832e2eb84960b88e222c1899e21cac92920b02a494ad9222b8c3aae783a2454818202a81f5136c2e2388899e2a6ac9230e8d2e12f84d90cbc2e23888bae2c1899e2a6ac922c38b0a30e832ec0c854a179432f2eb8b0e2c2832ebdb801e1d0432f0b88e222eb8b062678a9ab248b0e2c2925230e832e152c74234b84da0aea79d136c4da00444970b88e2222ba482af88bba0a18b062678872c0a8e2e0538156022af6e00785890b8c2e238988ae9718bba01885c10b8c2e23908bae2c184960e3acb212a44972eb8b0e2c282e2125854a3908dba348a4823149152362846ab80866aa6c81ba089842a2ee449712584920e3454b2eb8b0e2c2854a3908dba73d861d152c2e299b8e422eb854aae7a79e0e8801e454860e0a9aa8a0e3454b2c38b0a286ae022e1854a94f86722a98ed63ba80821cf46731088bb9152cb0e2c18549122c9e2122466b0cf87461d0860e1e9438f476837d0b8c2e21de86710b8e4820b887861de92524f4838e0558bba2eb83b22c1849e0feac920ae438f1dea48249493d24e582e21249e6e02291523908dba187838e2ee8bae0eb83b219a80ce053466b2c38b0602284924e989a221c896667a42e31deb0324948d4ab80866a79b8e4234882e200d9f990b8ce4236e8d92a6cb032124846a49480f6b8087e609d82e119ad25292093d2a6cb0324e580f6352ae021eb82860a788ae0fb858a36481a21f9866a3cb47eb0cf875a58447e70cf87fe1e487e61fa99251f9c7e61facec239d8b4e3ce9e5ea7f47e70cf981a5c28342a3b47af1eb863919cc6721f8c2922ee4673494a4824f4864500fd2529208e4600f8c624f486720b7829619146731738672007403f494a482a5d808e2eea49a0a1abe203382de0e0803e00847df2f58bda377925292087de318809a2118862926abe283747df38a83da11c8176494849e9208092911b0322f8426769c852e09947dbb19a4251f5c33e6bf400b284800a40847c767a84f21648556063414305086391f0cada0df47bf14385328c947bb23586391c9c33e1f545fb12f8f3217e87251ebe2aa8a988928a647ab5b781851e4df861cc47770fa87969ab476f2eb8b0a97d475f7498ffd1d3c8f21d2eabe18e473b297837d1b0e82a0df45230cfa4fa21286fa14844df4a69f7506dc5ce38f418713781b61b7873a7a1a79213781b61b7873a1b087565ad863a581979a043ab3a5eb8b62061473ba85833e56196b6013879e0fa8aa22a18ef2a6b81ea1cc979e0cf8f5618e9ad277a96a69ad8ae240d9afe40193caae69af91ccc33e6c34713044837d137c1b60cf90a231941b706d9c760cf81b6019979e0cf80661e7a4867968d9218e86c2b7e91be4849c0e77341b7) (packedGroup 6 0x8fc1e2268414f08f814d051c23e051422f08f822d11ec23e11e447f08f85dd0acc23e11f41bb0ac81b90a8c2a206e42ab0aa81b90abc2ae06e413b04e81b904bc12e06e414305081b9072c1ca06e429b0a681b90a3c28e06e429f0a781b90a5c29606e445711581b9084c21206e421708581b9086c21a06e420b08281b90a4c29206e412b04a81b9111c44606e413704d81b9083c20e06e42870a181b90a2c28a06e45cf17381b91f1cb56a8944432d68441099c0f609946b366786b119fc3ea19f467b19ead250cec33a12743032e0830102dcaaa02d47af01980c9136cb02136414f21f814d1e9c87e213478721f88451dcc87e340463b23486391c4c8c618e470b23286391c0c82a18e46eb20686391b6c82218e413b04e86391b5c8ba18e46d333b86391aeccda18e46b720986391abc81e18e46ab33986391a9ccde18e467322f863919accea18e4667230863904bc12e18e413304c863904fc13e18e465f21a8639191c86618e463f21287565f9444b1e9875658342e30b8844918dc80a1d5961d17ec7ee1d597e917dc8521d59839179c6ba1e145d31b58859164c87a1d5931115cc8821d59319101d9faa404203b8c8ac20d286ea40f40cb0328205055c9e600740cb1d584960f385921bc835a10187260d485d20c785e61e48abeb7eaeee46c91ba08d916a469a8de1d885f60328fa23648dbe74382da08085723a9801e6af8155032c1ea2a6837eaa1a83e18e8cae5b780ca08045f71e48b4600a9f9e0df45e7174831e42f87561648b961c9888e12586f20d68406284b0eab549b5abf38eda130802a42a8dca007847a2c1864e2798d0a1f145d316487561bc84961c98f560df8b961d5854a40e91ba9bca81e1d8b04606e86b69f58791164c5921e4adfa46ea6f215d8b961d5875a18d85d215286b60d081ba7de837d174c5760f38b461d5a6260cb824e1d88bc5164ef8608145771d5849513dccc20df44d7684846264b43470d184d6816850e8be44d713d84d5146d3521b4404b38e8049089c2260a9c2a606e421f0878029141cb8e3bb8aa5136cb1a0028955131c0a613c863d12fc8d240844bb27182d9121c842273873d119ce4600a446317c833101eceda01e84c23cb947212493760df419706581b903fc2ea2d4a6ee03f90560648771110c19e119917510ec366be983c20ee80861c1440f11881b9061c4ba166416f01e816e06143b712f862a17441f766781f50d8e2668a98e0a8aa435f146837d0cfcc8e32189a90c1d7321d584d90b8c75657e41af128889502dcb3aa53405b01680023fc8fe202da31e06ba35502dc50602d42db5ea87561f5421f087875623341a7069865d0b5c7e61d598410b3c5ae23942bb17d81b909dc7b689e4233166acce162422399b863907fc57e25741f33cf8e6e07f41e32188639075c71a1bb8361070c9de1d241b7033808e07d41a31fc87565cf417f0c791c105dcb9647082d20c7afa252c416f33b8a6e3b6b04e1c08e9e0b58bea1aa405f1a98c1a0174157aa68639054c08a68390922f5888e13140bb00a843a1e4409b58687561eb4097612875620b403f07086d9007ee1e183401b07c8096006801e06e85ce1f88599007c09a18e823e006809607ca48202e82de007af6e00f40bb218af2a293403f026863a08f801a02581f2920af3aa4f859a00f8e2ac0a403f07c8096920801a494809a18e886223193d2315803d026c87e08f801a02581f2920802219182debdb801d008c87e08f8155006c09a18e81b636e8db24948152068849a02581f2b80a48205b8a9e21c899a05d8e2a2eb8b0e00885ce06e801e075837e12a8442006876202e817e12f81d105fc7922b18cca28f87fd008c17605485ce008417705481b607c80961668db205d816e2668a9e026863a36e9252068849ab80a4822eb8e462c28b0e32b817e06e8022007a4460eda9ae1d8872a15d84be1e487fe2b18a3e088417f07c8e4605481b6025859a36c88722a78dba49481a2126ae02920a9b2164b03205f934617f87620cc82ce17e82d207887fd05fc37617982ce1998fe505bc09607c816e166817e2eb8bba2c1aa7d05fc1f2025816e166a482054ae0206d8dba155a446007802236c8b862eb8bba3918b022c189a219c842a2a9a79ebcb86661f7817905bc1b60548dba0268db2494849a07c85ce00881d607484be05b409b06d925202581f29208862b57a0de05f809a16641b72eb81b62ee422b0c599e9088c66a1e1848a6cf41b72c1aabe18eac922cd8b0a05481b6007802206e9252068849a07cae02920844e38c8cae08896aa07482da12f42231ff879239d87fe1e482221dd8891088eada4a787fa1eb82ea1ab41b707c81b5078c792b8d866a1e19b3e1a288d9054d25202581f20b7a482054aaa6026ad8902fcd0e02f41d706e871218e4153054ad5e18e809607c83da0b7a48217381ba512837e044816e2eb8b06b2484e60758e2a30f88ae08c82bab0083f9075ce320068db227888b212f8376)) (q (packedGroup 6 0x5dc7561bc888e746acee839868283b4103513837691790be46d904610281922dc82d21c380d20ee40b71d585c213e849600ba45e46d9046019854a02d81920b999022dc40b71d585c213e81f2183802e91791b692e806615280b611ea63a0b4920ab7d8e669c7879102dd44e0dd814204d837e02d810200385ce59a8029040c13604a840a0ec8286257a862161915267d845103acbd630e8c52683873902dca221fd87a6b219f0e315810100bc75613e85c291791b2019854a12580b611e802e0cba76aa3286f100bc3ce1028756a3286f21d6aa2a0dd87627db83c23d5802e0f1836a08a40b71d585c213e8496019854a07c860e09b80b61d681ca0dd80ea0cb87263ce835605d8762838879103ac756170875a0dda45e46e91a607c806615280ea1cc81761bcaa860df40eb1d585c213e875a0dda45e46f921212583ce10284c23b6802a03a920a3998f6a976a7923d58cae1bc9c5238340eb0198756152840a130802a0c284fa17084960f38b460b491c20ef86f20df836aa8a87620ff8f56500842e36484b6474888902dc756125826e91791be4848aaa07280b61ee870a25794a632b8a9a078864635287824d4802a03a8e0e167821e0a98fa607a876210440b71d5875a0dd84960f3840a1fd86da1ab80b620e9f0e0b48e661e491c209483be1bc87261a9830a0daaa2a50499ea1d8802d09bc26e28889f200a85ce1d681ca1e08376257859a2058c5e1e9426f0bd87f602d826e0b4aa6e18e42f71c281e20b681ca27387f2257426f2aa840a1d580b620e82d20bd8e660dd91c21bc835a7e9a95a0cb81ea39d9ed61e187920b684ae273802907cc0661d5854a17081f227a89e627689b6050802a0b681e21c2863a1fd86d21cc87ae7c387fd07cc37e09b80f61d585c22d184fa2e991b692e904612583ce2dd806615287ae1ff8aaa07c84024828a322458f627ff41f31d587ae1ff8aaa2d18ba646e91a6125840a0b483fe47086f27e981f20cb802a130a5a21cc426f1d585c22d184fa2e991ca402846e11e826e167800d11be0b21d585c213e806615287ae1ffa2a624281420b98702aa587fa1fb41f32d18ba646d90462dc82f64569f9e35681f224d92e22b987c5019c38a1b780660e9c47603243731eb87fd0abc9fa1f589d60b641a727d82d5055c64618e411b321845d032c0d62ee86de032811a0ab807e8a989fe27a802a1b481a618340cb04682ae2eea2a6173802a1b789ce279860e072a10218580660ff82da1e181e2032828a52c87e21c2411b01f82ae2eea2a6046802a1b481a63f286de17389ea007411b01f87561d484260aba2a6035837227f89ce0df81560b687860788eba0a2820e0859f4e18e99d619a86a604684b607d4157055a2a50dccbba1b742af2ee808b8a9808a00a89f21b741271178c8e3218eb9022cbba8a980d617389f61b7407f035808a00a81268a98e2e38a837e8aca2b60aba22e0dc807e8a6866681185268a1407f30a891a01f4373022802a049a2a60aba22e0df85ce044a046439880688f42af00a8e2e8ac85ce15e856284083a6892825e478a0468a6808e033814e19941270228126069c02a8aaa2a61e08e3239185ce0df81a681184ce0dc41a714b825e88b857a8404127035808a00a85ce8a9801e27a89be0498756170801a0b64127022802a049873e0068841049c37ea038791022cde21e482ae022812695588a5049c7920ab808a3788126b25afae34a81a5049c7920ab808a035890a3528de2977846e049a29a955a2b615f856a1f2a22e892807230d8d1e05890d6203446f3788771049c66604999d60df42af13da2a9069c8a62ee8de28a981a6b32899e0ab81e1022cc3a30f80890abcbba378a2a627e89f2277a06206c8c3a310841e8ac42830f68952162415320f8695035c37e003c00e48b408b8ac8f6a8ae400f00390e60358089051c46e89e40d7420800d022c2820ab400f8868152035a25a894853e80e808a05185124b4acd283a861a454987e890816202286761408606beda24e86b800e3faaeb9140e2523c0810393d8791035e0328868502054a27604081464b4a0ee454a24605880d689d84aa89f8df630c908e4298fca16f4153054a02e89d850a88d41538968a5a894414788680d6022814614d850216885aa4b4802a1e08152185860e0679d1914de21a02280d60519e16054d87e0db8151144c502896a25214fa03a144884a88c450314085361428102212a235140e27614c8502810a23a212c0d61398c9e012484707285ce11d81b920bc1e21c2482b1b48029209c6a61f74823078ab3d207c7827c847e31fd80b51e1c8f208f47030238785107cd4a1f8432339d8a063b1a4667dc929248d80f6a4587f610788561c240ab932832269dabd61c080a9206c0d605346d74988aa605386d50fdea620fda55d0aec2ba0a9480b07281b91fcc78200a47ef0ffa145082c20a67a47eb31587a51f9c65e2a947e3072895d1f7c6461c447d707889a9177c63a8138709) (packedGroup 6 0xde80220729f2215f802a317849212886461ba84be050809e0d841073178492128802204187821ae881e15e8e45041cb0a2eb80221ba8c5e041802a3178492128802219186ea3d68b2615786661a9899ea28837e16a81161f689fe27582d5045d2d215f820643c410700a84921288f5e04181160df879216a8cc28e7857e0df8792330a42d045cb2e2c284920908f2d041c4921b290e9008c0a631787a60df802204187820de8112074afb63a8a09a1e4835a1bd871a47086f1041c02231780a61e984921288106322a61a1dc41070df802a33183d212484a20df890a186a0b68ec81120418116072a15e0008ff24068302882afb60c7a3de0c383590f4c656194a6d1008cc5e02987a6002849212883d2008837b072881d008c37e2238022053ad520da8792498a31a332a3de3bd837a0d543d331780a61e9837e12484a2223800a00a8cc60f48022053ad521dc8792498841a8f78ef60de86f10f4c1ca0df802a331888e7c8815215f83368e743cf3fc8fea41c908e2f084b10edc5a203f43970b381c9042c10a00a40170059c950dcc016121405b00580590d6c016196435700585b90cdc01618841ab00581a90bec0160be432f00588d5057c01605743130059e750c0c0168bb400300580010bdc0165e642eb00596050b9c0165ef426f005985d097c0165eb42570059729094c6d20884207849825e82241a700584261d48615056c57ab7c413f27281a504cc9f20b5411f0ac80c903fc616005c016081402f1e182d9006c13e04c401700ba482005837e00b801a03f815a094811e281875618382560b6425300b801600680fe1d5860e10582d9047c02e006875620c9b2e04789be095875e14c9f3d005c02a03f8756094802a03f837e16a80168e4425327b860d07cc63a18aa545005c01600b8756920860d005c0161d58496094802e00681f1094c59e03f875e0b641f311f80fd047c02e920801a1d59b2ea7d883103fc02e494802e047840e07c8ad21e480161d5849615280fe39d88029e486f103fc02e047840e07c8ad21d5854a00584960f382f6183879275a80fe0cb8a069e58f3a64741f30bd9d6a00b80fe2de811e10380161d5804e125854a18387fe0cb83ce237868a2818ab63ce88862be876217c91861ac84b6629419f73d83b505ccdd601240ff00b811e10387561528172067811e005875612582da1ff834203f81ea0a1a966415905a92ea6f24c194821fd882e045837d03fc02e006875600584960f3832e3cea4761bc81f21d883021838b6623c80fd07cc5f29ac94d625e419f00b804e1e4815a0d081722b49ed21c8837d05cd25200b415b0058575047cbba00b40ab0068029005c01600b84562ee40431158bb1005c2f61d5860e01081f2005802e05682f63788b8627b8d5a0fa8ad22d880aa6c581720c4811e2c9802e1d5840a0cb93ce0b681e21c189a1047c02e2d88a120fa8d5a06789ee2e187562cc832e4f382da240811d05cc02e2d88a120678b5a2e19d8697287f6399893685891620159266b82817107cc0160bd8ad2730802d047c05685440170bd801e056804207c87560b9857221e86f20d282520cb8ed22df8ab60ba819e27b8b522818d5a3ce918e39b8e820478af20f483d6171885e9a39196457a9fe31ea6f23658016520411f3ce8b7e2ad8b52281afe6047904240b927644c912e52094daa7f425300b804e3d08791056c2f6094815a1d5854a1ff848a183415b0568e6601089fa0bd825207c802e2d8a6ce79582d21fd875615286f2183834aa7a9dd9056c2f6094804207c83ea0568756183802e2d88de22e19b16356826e3a8a43d056c2f609481f275a875615287fe0ba875615286f21ff810e056426f09b87910c2c7061e142f7920802d0b9c2521d5854909bc756152ab2e1bc425300b844e0108de20df847e003413304c99e9010c042bdb802d010c02e00aa48200681f21d582521e4804209ba5ca79582d21fd854a18386f20b689be190426f2d781f2399802e2d8a4820068756152860e1bc82da0d289be06788de1be8ec6417a7aa4578931010c79207c87562b4854a3d086f1009c04200980560fb425300a825200b925200b801a1d582da920854a18387fe11087fa1fd86d21ee425300a802e0948a9a920802249486d23cc8712023a4c60fd42533cb80221b441f39a181f108acde211f41f31e481f21d5854a00b822a1ff82ea9e5919299d8fda1158336154422b1e4802e0f8875600b8b6207c854a08a8a4a0df422b00b9e561ad868d07ce86600b41770da812a0f04137be999ea0c581360f14103050880902dc47a05040670da87e500bc75617083721d585c213e84960f381f2183944e0dd802e019854a02d86f21c9aa2a1d890be3d5810211e812a04d842d040c40a0f3944e0dd87561bcaa2a1d88f5608a8792130802a5008d9209b8102094817509bd0be2d1808610b812a04c83960df42533b68f5642f8762223a47e19383fe10b920a399869108ae45e46e91a6968837d)))) (q (q (q (packedGroup 6 0x5f806611e85ce00a8cc201640670c783660ef400b008aa6202e8102014857e31780a67a0888e0028492b1583ae05080b61b5806611f831e0349b5e15f8e32325809d034ce9607b409f0278ef9019cee611f9d0e38c4053008aa6249480d202e8022a988c5e0299e820148cae199817e1e4805b03f86de2afadfa46e91a61374053035805202e8022a988c5e0299e82223800a02d817eb3b87c1014c022a9880ba0c78c5e0299e82223800a12483660168e9628e80520ee83be0068446b1586d60f980e60128e4294e405b008aa6202e83660c78c5e0299e82019805a19983bd019c0ba0d98022b30aa61016c00a22380d202e836601980ba1118022a988a522c183660c780a6223800a01681ee22380a600286d60ef40d3008aa626d780bb03f810200880d20dfaa623a8812a04182b202e857e051412ba9887161b9af86112410700880d231780a6a989e820408492007810600a837e169a37615fa8ba1b741070df85ce1b480de81d816e041826e17985d208080f6094863a02584ea26d8515041c2ea0bd876a3b4af5a1b741030089e91034c02203481027a482b1040c37e0d6a285039e4c23258469034c022a988c5e03440df11d800d034c37e0d6a28612480d24948475034c37e0d68792115809e034853a0e4a3be0df80fe1ec86de8dd8b42b6d80db1738029034c7921d8879e1b79db20b9409f1e5824d019c7920df802a9518336330a39e15fa42d016c4923918e424b491521878c9a3258459014efb6195a90500ec0d267a40230298c5e00284920088052016803a15e85620198b062c382b62daab9e19485f21e9847e42f888eb3b809e06380da034c01a7cc864d027c0620ee83662258822728406700e856201690be31780a60148022223800a124a81267a80de0daa48211e83ea1d186561948a520ef87a6006403b016849202990be002888e00880e667a836a0378c5e014837e00e802a16a8102034855a041809e019862a1e4a546a0b41070df802a16a84920ec801a1a5a829040d0be037888e002894e25183ea2eb8479034c03a0df805a12480a642f800a223802203999ea0da8c5e01482ee1e28102089809e034410300a85aa223801a05489fa331a385039c3f206f855695982ed00ec05a42f878200e80de06f85560bb40df31780a612499ea0da83c2006acc21e9403b92080a61e0805a42f8c5e0148022223800a124847a0fa89460bb855a15599ea1dd90be22384920379262076862a05a8039037c0de10a8225037c3660fa9d420ef40d397480e607c40bb0ac800d027c02a0df89fa044a0b1016c052920811d014c09e01685ce0148286035405301481ca029809e016878217382ee155a482008849206e80ba67a85464d140bb014809e016a4820848845014c022072809e016a48217380a61e082ee014855a7bd888e317800a124814242f81020e08446039a5d218e84a61ae862611a8e5e22640530298c5e12487a62da80ba42f831e07680520ef40bb02e81ba15184764d1842208486e102ec0ce1f3409f07280a612480ba0aa82a603487829209ef60bb812a155847619f809d02ec1ca008888e0298c5e12485ce15f85620349ef61d0874603682a217c80ba2d98b6a1e9865e03784761e7809d037c00abbd40bb7bd874617c860212480a6036888e317800a1a78876bbd9ef60a880ba027845622540bbb498171016c0d20728022242888e0298c5e002849204190be062828e0ae80de2c384f27bd8052038a5d24c0878a1299e96087862a223a54602e8059037c022034818a0a390be31780a6072888e002849295982ee156838203784a6974418b07281ba15f85627bd874619483c5041c0d207281062c383ea7bd857e06e81732eb8475041c0d2008888e029800a124a56604180de05c874222885fe082846105cc1ca15885560e081ba4d1809e10a8239037c88e317800a12482120378216225856215681728c685c9041c1ca008888e317800a124810603780e6062855a1298aa5062c88e002a5660624107223800a008a56603481ca0298106062c2ee045c28e03241070728562155838206e85fe4d188b608e8545034c37e034828a0a1800d034c10604580d204ac1ca008888e0298c5e002849205090be04a87a610b99ea0368b6a0628bfd034c02204181ca04580a6317849203480dac3385560aa867e9208475036c8a2b7b8529034c88e00280a6317849204b80d203687a62da8352141869d045c1ca0298c5e12483ea13c9ef604b80d2036812a15f878a1e982aa129a4e611d410704580a6124810613c80ce04a8241041c1ca2238152124800a02980220458b6a074a5660418171090c1ca7bd857e0aa925202741d39ec88f293384f1045c02222380a6317800a12487a6b21812e13c84c604181721e18286032410707284920a7828a1588896b7b85d9008cb0a2eb802204181ca7c8857e0de9302317849212886463d68f562c9890a045855e3248666267821e016e3aa82f805a85941173d58106) (packedGroup 6 0x21807600080deb2ead2672840df0008086102807607989fe03780022c381e627f8bae1b740dfb2f8c86037813601f920204c824607ca4c213683da0189e4507ccb661b740df23c8002b498f5637080de2d9810711e80c9037cc862cc85b64e1854d021c1e600089fa24289fe275808501dc00207989fa27589fe2428076021e482041407701d80860029152257408700081e627e8c8603781e2156807e01d855612681fe19e81f212786da021870907fc0020b389fa1e19e7a033822a081800101dc556156849a00081e627e81ce15983a215b80761328c8601f80de1e181f279e80e207dc31a0df41f300081e627e81f20c2407700081e627e80761d3827a0ab407715b855a126800207989fa321807e037878601d92fa07cc8b619e82ca12741e707481e507be3d618ca311079c002076c2ce8e441d308a8001054c7760bd4043378804100ac15200a41470518029072cde211741bb094802906cd24600a41a7378821d063c6aa00a407b01e8029062cde208c40f337880f105fc7aa00a41773788335030c0c200a4173c19802900dc03600a416f3789b1505acde24d4413b37894d104dcde244e4133378907d04bc60a00a412b378afad049cde2bc2411b1658029042cde2b3240ef37898ad039cde2ac640df378a4d9034ce2a00a40bb3888029028cdbe00a408f36c802901fcde2373406f38f8029019ce3200a405b1de8029012ce2e00a40438c6845d008c17604d40030198022173802a010800227c89c601682d5000c022173802a000804a32b8d4a1678066387921a9b0ac761b7805b012800230e802217380661178c920df81ca010816a016857e2d9804e2ed821e0a78345016c5ce1dc404b03f804200885ce00a806612e800200885ce01981ca00a890a0df811615a8cc68c2a35e853806e0c481621d483cd000c06600885ce010804a07280fe00a837e331811624284ba903a14e8c28d56000875201b85ed012c1ca2578c4200885ce04581a60b7888e03980221738066072811604680ee010c04200885ce01981ca012895e3108125012c04200885ce0198c3a049404323c8022173802a1678066072a482010841e2568b360df9eae1b7404392088f200885ce00a859e01981ca010829e0a2808ea9589a23648a9e2a6837e0129ef6a2b8cce10c8b361fa888a0cb8f2a1e4404b0198022173802a010837e33188f20a2aa56268885636480f61fda4821678d4a384921a45288aa2ae86dd010c04200288f204a804a0df84aa01f404b07282a22e28eba2a78a820df946a01f4043008828e1b188f204a800a0164023920804204e81ca05b802a0fb806602e84ca012802204c81722528942a95812a3ae820e0e9800a2a78a8221b858a2ff81b607d80a20ef40bb05b813a01081ca042800a05f404304e81ca05b8066257804248080dd010c16e04e8042034802a05c82fa02e4043034813a072816e2d9804225682fa23c8dd6087a3f9034e482072812e162895e1df878a529813a05b80661cb817e03481323ae886e818819e069417f07992021ce417305b813a0198132086aa5504cc02a0878132908412f072895e1df816e04e806604b92020cd845e8ea8c8e3ae821d04ec13a05bc1ca054c782042413b019802a04e83361b0413b072810a0fb877e1e284a6019811a79f412f00280df0cd8151019c12e3d5812e072806604280de1df878a0fb832904bc1ca019810a1e08336037874e07280660428782087a3a9037c1ca019810a1e080de2d9812e05c895a2ca88f2101816a1f7412f07280660428782002828204b816aa33873904bc1ca019810a25086da0378bb22d9878267e877e1e283ee1e181e2085828618e84f232185b5037c1ca019810a1e0877e0fb812e1e188f20788216086820e037814205f863a00282821b6894a32193864809f4a07d40df037837d04bc1ca05a802a01983360df812e002895e4d48826a0b879104bc1ca05a8dd604e802a01983ee162a8ce2bd838e0dc812e050875203783763d585561e7816d019c0660a780c9045c00a07f40670df80661ee800a0c94067045874e17381ca019800a1ab818e0b780ef0df85ce03b821e1568189063c74e0df878a062821e03bdff67fc80ee0d1418b79f84a63b6ad15019c95e529817215f874e0df870a2a78a9a2a398823e58065045c37e17381ca045816a1ee800a1468c9e02c416b0ea943e321817a4d4816a257413b072813a1b68c864274117045878505fc1421c241732c08b1a256416f4d199e9042c10a257416b00282dd04cc9c604c41531e6a39d051c78238f413b04e86da1ee412b21c8216268410b0028599041c1b21d382d5040e3128d384fe90540e705481a5035c6ba00a40d3390810902ee3fa8df8dfa8fc404b3138c4201240b751f8255029c72a0f6409f002835d01fda7209990b1016c05a0df40670878345016c4e602c405306080ce08b40237ed9f1e37e9ff5002d086008aa6202e9b5e01f8022a9880ba6d787920df8102014800a)) (q (packedGroup 6 0x168adb21d8a6b2158a361014c02e2af80060e48f1630680060e4805200a403300b801a001803201989ea2cf802a0e4968630680530068066aad91ca44491b29a390d22cf89ea2af82f615c85921da8fae1a6adb20318f8a3d28f4667940333998e7a9ff837500bcabe001ab260b9402b0b980070008006102805200694c622dad261e7952a14eaa1215580a208b825a00c805600a9fe1001c006000801e014801a27aaab647291121e8802e1e480fe014801a0dfadb21d88ca2531ad2654a99e2034810100befda01440071b7805200680aa001925200b400701496b6014876e0bd804e1e480521db80060068ec60168062043804e1e4ab3a0974063000809a7f680f9016c00201480aa24140530148106006405302a82da00680aa72881aa000801a86889be007402f00094c6b49aa1609680522a685dd006c0fe00680da3f2401b03f805a11180620be806e006879276c802d01bc2e6018c05a111802e006879209584d2017e7920bd405b000801e017802e2e5847601693c246c916a0189c42aa681ea36494be0b9406300b8b9601784760b982da086817d017c02e2e58476006879201785220168ec201989da28393c246ea6f246c90d23b082ea0bd9a4e0d2876a18ba7cd017c002016802e2e584769ef81ea086801e4f091b245a9c420b6405b000802e2e58476036805a018805e1e5a79217d89b60af405f000801e00b801a1e480620168abe2cf89b6ab091b246e90d2469a6f200b8b9611d85220ba82e60bd88b63b1834aaff93ae9198e4e178805d018c05a00b801a1e48abe3b080620198b3eab082ea0bd834a4b0a7cd018c05a00b8b9611d80da1e580020af89b6007405b0b6802e2e584760068792086817e1f58d9205282e5006c05a0ba800201b802e036844601e82fa0cc807600685f60258062276a37a1eda3b9006c446095806e0bd802e2d0abc62ae801901dc0022d082e600789b62e98256adb82f501bc02e01680660ba801ab73806a93f82d2aa5825d006c0da050882a0278019019c002007406305081b9016c002007802e2e5838a11dafda016806200b8b960e284769ef821a0b64063b8c91b29a38061016c02e2e5ae3246ca68e45a838a11dafda0169c4207aa7be018c2f67bf82e5016c02e2e5ae3246c916a0e28476036882a0168062006863a055800a19784ee0e3406303d82020bd405b2e5a7be0e781ea0e1863900bc0fe1b780c200b803b01382e500bc79203f86de03082e603f86de1038456030802e9e4800649482ea0978b820c882f500bc0aa0b881a22368b7a9e4804e0c192521e486ee0c88d9900ac05a061401b20a87b9004c4561b7400793e854a1be86f1000c02e004801a00a81161fc8006000837e0c9a9ee053881a033806100bc01200687f225786ae00a802e04580060df80ca00e80621338325018c012006802a045800600081020e6824a29c403b00687f2004802a04582de00b849a25780060009f4e060806202c81b606c805100bc01a1fc8006019401b000802e07481d9004c006004801a1fc8465006c0120e5802e8e44013920800204781d2160857a001806600480761e5837e00e80122e480ca00183261e481be0ec840a12783fa3e48e5a01b90be1c3801a4988cca7f34077001857a074837e1608066159803a0c984ce00483662e4999e1cd8076a6bad2609e934a020a54101dd99e00181020c980120d981be00086ce3ba843e0ec849e01b81de1b789f6006406faea8eb100ec0060dfa84272380b204080fe0018f323cb8e5205c80122e487520fa83763a790be09180ca2a181be07380020ec8bbe102803a04b813d012d8821ef402f00089fe92086dd001c00692080130418001001c02e0008006004804a034874e3aeaa5621c908201b837e0c6a9ee053406f4b98115004c02e1fc802e01b83ea0018012124802e06c8c46128811a023846a00a9cbe1d1854209f86020668375004c02e00187f20f6859a00481ce01d8c3e05e9dd6059837d01dc43611c858e02987064da401300b8145001c02e0048006051a482000890a0128076002813e907a31290881ee1f68d0e19b80ae8814077920800204f804a25792e6242a41e8c4a42290081ee02f401300b80d232180ba10d80120bc84a1004c02e03480ba10d80060fa80123118c3e310859a0f68472163849e06f81ce1ca842e048837e1af8166038a8b5004c0d202e8c86920843614e83ea2e480024c28dde12083da2fe84da1a7813e2daae9e1f640070fa802e00080d620a818e0048b0a73d87920df8006034853a4c283b61d0a3761e581d60d540070fa8b0a73d802e06380d6001401300b807600b818e035801210284a1004c02e06380d60fa9cf6001c146012801277584e20018562159895e1baac8607d40077758bfa286802e012818e20a80d60fa8b9215084821808e5e1848376056833a00182de024a5e2048401300486a101dc18e03583ea2e480d202e843614e930a37783da136a4c100bc00207989fa275802e) (packedGroup 5 0x480c9012c0fe0008b9601484460d98049014c06603f80520ba82620df408b8e980871eda3e101cc06601580362fe88fe031823e01f817a065405f1558895012c3c20228141010c2c2018403b1b780fe1e4803a134805e02f403b0148b5601b87924b18abe46d91ba99a91a6095803a3dc8f3603f8752b5181520dd403b1e48e7639e8e66014837603f803a0ba871e8f5403b097b08a0c7800a12740178d7a14e8c28162005401f00080fd003c1e21c440072e180aa862a4f5000c0660348002001801e2e18076003804e00e804216ca37d010c332227836e1d4837642f846213587d220d8b1e2c8864a225403b01d803a02582da001801e299844e034800210eadcd00ec00600e800f0df87921c6800d00ccc4e021807e1d2401f0ba837e1c5800f01d800d001c076001800f034a375001c37e0018cae1c687921b98f2e3b882f5001c00e0ac837e1c687921bf83761b9847a0d98b921b7803201d804203d83b200782c67ec9ece00180d28e140070018671007c0322a68ee23b685d203380ae47291be402921209c801e07a8d9201c89aa17e404300382b20df86fe0dd847a0d986de00c80760ef83160c7837e2e4804204480d62a68a820348049010c0d281f400f0df80d200340070108005009c1ca00140030008025036c1a600140d700085dd034c22a00140cf000863d031c1c200140c3001800206240bf03c800502ec1fa00140b305d8005011c04600140af0f7800502ac006000816d029c16a00140a3000813a001409f4058005026c00204a8005025ef6a00140930018002049408f0018002042408703b8005020c002039800501fc00600099a901eccc2001407716b800501ccd9e001406f3568005018c0029668005016c9ba00140572778005014c9e6001403727b800500cc9fe001402f965800500accc6001401f3868005006c07e001c0fe00a86de00182e6032801a113925200d401b000801e006802a1b780aa0b689be06a9ca2868402b000802a00680060079b7e0b9402b0bdadce00a87922e585f200ba7fe1988e663a882d2482825d00bc01a9a1847a002837e003856215e857e47b402b00a871a0df402b006802a492a6c2aad806500ac02e0068066aad91b29a3802a7bf82f500bc0321238abe006867601989ea2cfaab646d915a00b8e4a00a8ec239e85723c585ea30690ca433837e4498cca32d8fd235488e239d892e24e8072204403300b801a00c8052019aab6472911239e837617c837e))) (q (q (packedGroup 4 0x97800e019803a013809e1e4400703f80063048c523128c4e30e875200580ea0d7401703f800215a85820df801601e802a1e4a8b21c4400700183ca2c3801e00e8bb601980fe004825600e8b5601b840e0ba87520d0837600985b20b9a85a3cea47a08d8ebe3b0879201280b9009c0fe004825600e804eb65879202d82f632a834d001c0fe00780260188d2e300808e00e8012095800610382ea1d4837612081ae17c804e0bd879202c8765001c0fe004825634b8d26020803a0bf87920138742225889e0cc80063ca8b6227040270198cae0188d2a023803a0248026013874a0b980460b6404b03f87b68f5404303f8276897403b019803a0108eda9e49e7e014806a01980fe01b804a8f887b6019806e8f8a3a60a6828e0a79c8e858a41e869a0ba8d48056057850e071406b03f806600e806e01d80a2034a3a5014c06600e8eda79f806e012a2b1010c0ca019803a00780420048475010c06603f801201b80520cc993e010a3f68a2a3be2ca82c201f87b68fea37e036828e269405303f87520dda8429c78c3e0db8ee2904801222390be01a85f23a483161a1a00648c98822c881ad010c06603f801201b833264fa3f6bb28041012c2c201f4013007804a) (packedGroup 3 0x8036103805a0a4829a00192d20d78c3a02680720b6400701980fe01b808601980fe0008056016806e821a36e0df851e1c5800a20b8635000c006004801601980fe01b80020a68089005c06603f8012064806e001800201082961e3a3ce82a85260df401303f806601b80061d483760078492005803a0048002095837e0bf8792013801a0ba80220fc805e2c28bb5006c01a03f401f01980fe005806e00187520dd82de1268556000837e00882ea006c71689e401701980fe001806e00ea3e21eda3a6034840e09a837d001c08e001807e34880a60068c4a3138c3a00e9e56)) (q (packedGroup 2 0x1587520dd805a0a7828e0b6823e1f5882e0888b262ca8d36310833e067802d003c0660008036015805a003829e0b6803220b400f01980020158036004828600580321f5800e30e807d005c066000805a0b64013019800600080560168012002882e0b640130308c3a0d74007019803a) (packedGroup 1 0x3a2ee806603f803a000803610380060038012166800a0ba85d600f401303f80660008036)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

set_option maxRecDepth 524288 in
private def s10111 : Store4 := (N (N (N (N (L 69253 128735 32784836616 69253) (L 55915157 121453 31717382200 55915157) (L 25125 213345 25125 25125) (L 10890807817 28356669452 10890807817 10890807817)) (N (L 37556871 65119 8314800625960972 37556871) (L 81563 15195755089 16239836557348 81563) (L 64317077 24465402896 64317077 64317077) (L 16247378252996 16247770109988 16247378252996 16247378252996)) (N (L 13764334260868 62247653 36728844 13764334260868) (L 59853444 125557 8316591358901290 59853444) (L 50161307 130174 50161307 50161307) (L 15192072783 108112 15192072783 15192072783)) (N (L 10611335695 31773257 16237689073684 10611335695) (L 14961161 65400040 16244131530808 14961161) (L 130751 8458432386473032 130751 130751) (L 8600133718083732 8174062599686152 8600133718083732 8600133718083732))) (N (N (L 75403 108187 19095624716 75403) (L 41759383 32274502884 62472302 41759383) (L 18957 211325 18957 18957) (L 31191304328 16795909023756 31191304328 31191304328)) (N (L 52252295 114335 6696731814679564 52252295) (L 7824008820896918 15195230769 31718430756 7824008820896918) (L 64054420 24467500056 64054420 64054420) (L 8318657665534092 29974097958 8318657665534092 8318657665534092)) (N (L 53287563 62245541 26343409676 53287563) (L 30917873286 65399509 32793749546 30917873286) (L 47011483 32264740936 47011483 47011483) (L 15192072777 64071284 15192072777 15192072777)) (N (L 10876100105 17074703682788 22053679140 10876100105) (L 27554353 66975467 61921336 27554353) (L 97456 8459669873934412 97456 97456) (L 108183 8174200038640648 108183 108183))) (N (N (L 39129733 8811378329097370 19900934156 39129733) (L 48053911 32274499788 22323153956 48053911) (L 90673 211867 90673 90673) (L 10891856397 114336 10891856397 10891856397)) (N (L 19149321 59096224 6908250365648908 19149321) (L 42286737 32409244337 16240104992806 42286737) (L 13081309170838 7190139271932952 13081309170838 13081309170838) (L 15283559959694 29976719408 15283559959694 15283559959694)) (N (L 7118946179815563 62771943 31712139276 7118946179815563) (L 27545125 65400551 16241447182384 27545125) (L 33604330650 33348972656 33604330650 33604330650) (L 108179 9638995040264 108179 108179)) (N (L 23794621065 62773995 22322114598 23794621065) (L 12867109 60013 31726819396 12867109) (L 28642218693 15346490689544 28642218693 28642218693) (L 126615 8174474916549640 126615 126615))) (N (N (L 51714693 59095757 5851894561392652 51714693) (L 21515021460 17486886587598 22860026916 21515021460) (L 91795 27418204176 91795 91795) (L 31863445133 15348108648484 31863445133 31863445133)) (N (L 10464723799172 120551 13487825776652 10464723799172) (L 59064985 32408983728 32792700966 59064985) (L 16930540702870 105550 16930540702870 16930540702870) (L 13040393805 31197024312 13040393805 13040393805)) (N (L 19364385924 64868007 11703824700436 19364385924) (L 27545097 127609 8390122004863024 27545097) (L 97855 7262026287585352 97855 97855) (L 16797136168132 19899885576 16797136168132 16797136168132)) (N (L 47000211 62772907 16240655521834 47000211) (L 28595749 17557083503806 61921360 28595749) (L 15696548432516 14521858017292 15696548432516 15696548432516) (L 113363 26342361096 113363 113363)))) (N (N (N (L 71301 114331 5991120222297100 71301) (L 55913093 29678157 82000 55913093) (L 25101 218465 25101 25101) (L 31191305412 14526153000972 31191305412 31191305412)) (N (L 43848327 115423 22048425996 43848327) (L 79507 15195755057 43020324 79507) (L 64309909 26881331216 64309909 64309909) (L 15145852569740 55396388 15145852569740 15145852569740)) (N (L 37558923 64344805 8316587332369420 37558923) (L 47795846 33484564181 26351274026 47795846) (L 65896115 27428165686 65896115 65896115) (L 13040392777 16799283079276 13040392777 13040392777)) (N (L 10877042234502 33483510503 38826004 10877042234502) (L 27554341 65399016 51415096 27554341) (L 50163359 8459669337063496 50163359 50163359) (L 61017 8314800089090056 61017 61017))) (N (N (L 19632032900 128715 11015017211916 19632032900) (L 40185479 16524545476812 11429459545124 40185479) (L 55845 213919 55845 55845) (L 54368971 58529804 54368971 54368971)) (N (L 6977933276680327 115297 11701122520076 6977933276680327) (L 7824008820894862 15195218481 32792176676 7824008820894862) (L 64047252 27420301336 64047252 64047252) (L 16247378249868 16246161070122 16247378249868 16247378249868)) (N (L 40705675 64342725 36741132 40705675) (L 12865061 64342741 8317004481071152 12865061) (L 65889963 33338486856 65889963 65889963) (L 6056784125626454032 64077428 6056784125626454032 6056784125626454032)) (N (L 10876099081 16524007557320 15964972306468 10876099081) (L 27554313 130811 64022584 27554313) (L 97440 8459670142369870 97440 97440) (L 126687 8314937528044552 126687 126687))) (N (N (L 43324037 25475669 13490529011724 43324037) (L 7656974857 34288819947 6204153822991396 7656974857) (L 63267473 20438855696 63267473 63267473) (L 14651005453 15346766466084 14651005453 14651005453)) (N (L 20573393543 118501 8315625259687948 20573393543) (L 59064991 32408720049 43544614 59064991) (L 16930540709030 80926 16930540709030 16930540709030) (L 16385086166158 15972895346736 16385086166158 16385086166158)) (N (L 20193805 61198023 32785885196 20193805) (L 14967335 65400503 16378886660144 14967335) (L 33604326554 33327476766 33604326554 33604326554) (L 15725791765 8172413332232200 15725791765 15725791765)) (N (L 23798817421 65919723 15965240741926 23798817421) (L 25131 26129806186588 16248963387472 25131) (L 14595962014340 15348101308424 14595962014340 14595962014340) (L 16934842764438 15961199505416 16934842764438 16934842764438))) (N (N (L 43330181 58043085 5992632050796556 43330181) (L 20574709896 15195757161 8315628480913444 20574709896) (L 124595 30102568976 124595 124595) (L 31867640517 29973573668 31867640517 31867640517)) (N (L 7047339141565572 124651 18811482124 7047339141565572) (L 59064977 32408981680 8315629286219818 59064977) (L 31748663 108628 31748663 31748663) (L 15187877453 58555454 15187877453 15187877453)) (N (L 27418237578 60657319 22855832596 27418237578) (L 14967333 16271069753 8601228238968880 14967333) (L 17062194719 7895344989902920 17062194719 17062194719) (L 15146928408724 16239307053064 15146928408724 15146928408724)) (N (L 76309 65918635 16790411339818 76309) (L 22029 202053 8390129521055848 22029) (L 54366919 15346491738124 54366919 54366919) (L 113355 8319473013542920 113355 113355)))) (N (N (N (L 71303 108235 9776970865676 71303) (L 14588969297028 32408721101 16248977021032 14588969297028) (L 55857 220075 55857 55857) (L 27029768328 16246153205772 27029768328 27029768328)) (N (L 52236935 114383 22316862476 52236935) (L 79499 15195742769 43032612 79499) (L 46745748 33323806736 46745748 46745748) (L 16245364197516 58542116 16245364197516 16245364197516)) (N (L 40704651 61196965 25538100236 40704651) (L 60386471 65399539 31183130666 60386471) (L 50157211 33333768246 50157211 50157211) (L 15187876425 61974124 15187876425 15187876425)) (N (L 74257 33483510501 11429486808100 74257) (L 27544073 65147 60870712 27544073) (L 50163359 7895482965728332 50163359 50163359) (L 108231 22047377416 108231 108231))) (N (N (L 18092549 104091 6202638773266444 18092549) (L 48050839 32274502860 8174203796737060 48050839) (L 28592653 219517 28592653 28592653) (L 61709003 16246155302932 61709003 61709003)) (N (L 6562313 24202299619416 8315212942824460 6562313) (L 7824008685366414 15194169905 22860551206 7824008685366414) (L 7664854567 33325903896 7664854567 7664854567) (L 14919441935 55399466 14919441935 14919441935)) (N (L 44899979 64342693 31175266316 44899979) (L 14962213 17075377129684 26352846896 14962213) (L 25548117146 30118297676 25548117146 25548117146) (L 43603 5779876012365832 43603 43603)) (N (L 23794622093 17074703682760 16239850215460 23794622093) (L 61691531 128755 31725246526 61691531) (L 90272 14518635730952 90272 90272) (L 126663 22315813896 126663 126663))) (N (N (L 39131781 49757 16789063919628 39131781) (L 21649239701 34288819943 11704343745572 21649239701) (L 63005328 20438855696 63005328 63005328) (L 14649952781 14522669618212 14649952781 14649952781)) (N (L 20573393541 120549 8597100238495756 20573393541) (L 42283665 32408983784 31182082086 42283665) (L 16930540709014 102472 16930540709014 16930540709014) (L 8389164117101710 55402544 8389164117101710 8389164117101710)) (N (L 27552717451 61197991 11701390955534 27552717451) (L 14962185 66973427 8319478382252080 14962185) (L 33601180826 28507678796 33601180826 33601180826) (L 6128983214411523092 8313150821636104 6128983214411523092 6128983214411523092)) (N (L 23798817417 62248651 16240118650918 23798817417) (L 12867085 13449173917023294 16386402865232 12867085) (L 15695473642116 29966233608 15695473642116 15695473642116) (L 25473621 16236078460936 25473621 25473621))) (N (N (L 51718789 30122813644 11288799365132 51718789) (L 21515021448 15195757137 23665336356 21515021448) (L 47008405 33323806736 47008405 47008405) (L 31863442061 15972892200996 31863442061 31863442061)) (N (L 13763258682500 32542149860 16236615331852 13763258682500) (L 15414813339792 32408457392 23666909226 15414813339792) (L 31748633 114784 31748633 31748633) (L 13040393801 16246167885892 13040393801 13040393801)) (N (L 27417449604 31777385 8315626333429780 27417449604) (L 12864009 65400052 31721576496 12864009) (L 97975 8458294947518536 97975 97975) (L 16797136168084 5851894024521736 16797136168084 16797136168084)) (N (L 40184467 61707947 44646442 40184467) (L 55851 203089 31736256616 55851) (L 60661447 14522126453772 60661447 60661447) (L 128733 31174217736 128733 128733)))) (N (N (N (L 75399 128723 9776977157132 75399) (L 40185491 32408718029 61948012 40185491) (L 28598797 203659 28598797 28598797) (L 15969948371080 16247763818508 15969948371080 15969948371080)) (N (L 43851399 130783 6204150601765900 43851399) (L 21650814607 15195230801 31181557796 21650814607) (L 64054436 34129116176 64054436 64054436) (L 16247378252940 15348109172774 16247378252940 16247378252940)) (N (L 44898955 64346853 8316999649232908 44898955) (L 60378758 65399525 31720003626 60378758) (L 65896107 27432884296 65896107 65896107) (L 15192072781 61980268 15192072781 15192072781)) (N (L 2285640201 33483510473 11704364717092 2285640201) (L 14967305 66975475 16799258171448 14967305) (L 50160289 8458432923343948 50160289 50160289) (L 126675 11425701448712 126675 126675))) (N (N (L 37032581 128667 8313701114325004 37032581) (L 41758343 31871060172 8314941286140964 41758343) (L 55821 210303 55821 55821) (L 14651005509 55388180 14651005509 14651005509)) (N (L 19145225 59096284 22853735436 19145225) (L 42286745 32409246385 15965226037286 42286745) (L 8470687271 26883428376 8470687271 8470687271) (L 16385086166214 58545194 16385086166214 16385086166214)) (N (L 53302923 60132005 8601223407130636 53302923) (L 10242569 65400563 15966568226864 10242569) (L 33604330666 33339535436 33604330666 33604330666) (L 109267 5850244757067784 109267 109267)) (N (L 23794622089 17074703681736 43073572 23794622089) (L 61429386 128747 51421252 61429386) (L 11406618723912196 15343269451784 11406618723912196 11406618723912196) (L 102039 11700579357704 102039 102039))) (N (N (L 43326085 59095765 42014732 43326085) (L 21649238665 17487022118118 8315216164049956 21649238665) (L 93875 73744 93875 93875) (L 31863445189 14523474927652 31863445189 31863445189)) (N (L 27017945737 124645 23659044876 27017945737) (L 30241272465 16593399697584 31718955046 30241272465) (L 16929599868054 104524 16929599868054 16929599868054) (L 10892384841 58548272 10892384841 10892384841)) (N (L 27552717445 62770855 16236883779598 27552717445) (L 27554343 66973415 8389847126954032 27554343) (L 17205417301146 33340059726 17205417301146 17205417301146) (L 32939281045 18826139656 32939281045 32939281045)) (N (L 40708755 62248619 13491876431914 40708755) (L 22053 17557085600958 16386939738192 22053) (L 15696547383940 14519710525452 15696547383940 15696547383940) (L 114397 35680264 114397 114397))) (N (N (L 51726981 49759 11288805656588 51726981) (L 21515020424 15195757105 15964957601828 21515020424) (L 64317093 21244165136 64317093 64317093) (L 31867640461 16246159497252 31867640461 31867640461)) (N (L 13764334260870 28625477 16374054809612 13764334260870) (L 84517 64349875 44593194 84517) (L 50161323 122992 50161323 50161323) (L 15187877449 55412804 15187877449 15187877449)) (N (L 27418237572 29676105 23661142036 27418237572) (L 27550245 33484826856 32795322416 27550245) (L 97951 7895482428857416 97951 97951) (L 16796195850388 11288262494216 16796195850388 16796195850388)) (N (L 40184453 8812479994762410 31180509240 40184453) (L 28595725 212309 32811051116 28595725) (L 54365831 14523737072652 54365831 54365831) (L 113307 31711090696 113307 113307)))))
set_option maxRecDepth 524288 in
private def p10111 : Prog := (q (q (packedGroup 6 0x4081310efc43e0f184410abc1020ef429f0a782ad1d2c3fa13f46e323981c6232460b05a860905bc16e11146a7138855e145444f11386a507cc1fa07c88ce1408a661b885e223d40bf00280b1021c08602f41f307c88f91d0c8ce07e88d9195c21607b88f1189c65602986251bac1f623e469f18e80a61a7447711d851d043c23e0a640fb04380fa04c446311986e9100c59a118418f1698a21055c2ba063811a09885a608b85d20b585c21638a6212a8401008c022055418f1698a25014c052063473b0f481350e5c50e11e42df0c783020b7435b14e835a0e5407b002800601e4727002800601c4097210821e07e8835010c16a0b6402304e81320108022025420f1c9820d139c4ee13982a51cdc35e0d982fe0314733148800a0634727080821608488651c8c25628183bd1c3c2ba0b546f70e78a551abc31a13f444f03086ad02ec08a02e42cb11382c9074c8fa07e890d00ec03a074410b00a81091bac47214446b300b808e1ac81dd10fc42a10f42f3095848e15f403f00f82f11b9c2022544507141890d166c46a11d85991b8c49a14a46cf12385991b0c97a0808931173c2c20b445af000800603144c324d81ee25d44bb13084b916ac86a0e98819149c9d623183a6271438313b851503bc37203b43770e08375125c02229b41d312581d1113c5ae16a85ce149844d15fc256092857e166442f10b83b114fc9e6267853e27a430f0c38139101c83e24a417f05f8216210440317682a10ebc42e0ed41d30eb82ed065c196073c40610081ce07486c10fbc4aa1228999073c3ee13b81de0018a6a02381ce1c543ef1e383ee100840608587961d2823e0a846c30fb877506dc1b61bd82161c346bb0238a091adc02e29a46b311a8181162c48a14ac02e06041e31d2875e078876d0e4c4aa06241cf084874906fc48a06ec02606041b7084821e1d0419312a8191013c04e06141a7101840214a419706f81a6065876206681c216241a706f87321cd81a607387260e486e1065c19606d81ba1d483921ba458b06f874e0e486e5011c04606343ef0b387210e4c04612a818d0e3c3ee08e823e0ee438717085ba1318589074c2b20a941bf07487721d881be1cd41d307487660718731074c1b607487390dfc24e0eb82490dec4ee28740ef03b86ba0de86cd0dcc38e0dc43770dd837e1ad43730e083921ac40ef0dc83861b0409703b809600546931a4893e24681aa1f046931a4819a07087d11a4c7e6067895d12ec4ba1a44a7729d893a084886d29dc202081884529cc98224c8212217498307d81ee211483f07d81ee20f492b215821224a488720b8212237484321081f6084892d210c85a07b8841004c0060048109003c0020038109053c14e02580c5214c85226081f6221485307e821e2144a6f04b807129ac492060420f24e88460838951299c82e24381fe23e4a570228a5602c4a630508179297c3fa0ff82a5296c4b20644a5700a80320ed4a531058341293c2be05082a10c3c3de0c34a4b07b820225e47971e385e21e54a470ae822e28b4a4305e8a3f08982d101dc00601d4a3b00b80b10b1c48217141230b181210cdc4ee0cd4a3702381dd13ec566171409f13e809e077499b060800206348bf26683a622f449f0f881310bcc49e0bc45f30f8813903dc58203d45ef0c383da17045eb00a80b1048c14208b81220a8829a1778a1d0a5c296108415b0508159129c09a14844631238511110c5ca110426308b82610bac3b200e82e9112c42e117444311085e9054c11205443c30e783c10edc39e0ed43631128361111c446118436711283650d7c44a0d7436b1128369113c44e17c44530468139055c452055415311481510b2c44e17b41230b28121056c45205644870468135116c3120c2848612984d110fc43e11640af02b80150eac24e28c82510e6c1d61f240f70e680f60ea4a3300d8181007c01e02c42e30e782e109ac3e216e412311481220508159099c3de0f68269098c2620f8826528bc3fa0ff82a128ac06a0198015182c2260b6445f111845d174c5a616e45a3168859e11e45cf17485ce11e43bf0e783bd0eec39e0ee460712085110ecc39e0ec4083182860501fc07e0008081162c58a1638479188c22e0a6452b08b82a1149c52614a8479187c6221874a2708b8269288c59216e42e310d82e20ed44b7023852112cc4b612c83e514bc4f214b40db00a80b902fc0da02c40b702d800602f4a1f02681dd0ccc3320cf8421051c14a05180150cdc492144432f0cd832e1084a1b013818d285c4e613a8421284ca120608357119846a0d54a1300080060638a0f11c81dd282c4ee077460f00f849e0bb4357063800a077434b0d583f60d245f718385f5281c03e1278181148c4f2077451b146846a1484a031fb85b620044df1388531136c4de11984d9185c08e02c45ff13d81dd176c5de1768479109c61617f441f111843211743170c583410a7c4fa108429b0a7841e0a6409310f83ea1098459022c08a0248421) (q (packedGroup 6 0x14c11a1698051041c34a0d184920c6851103dc12203d8552041416b281834904fc47213741331648721047c2ba18840b302f80b2051808e0a940ff1d681e607b872d03ec0e200740d70358206082888e22783a620740df0f981f623b88b20e988f5035c272087847d01bc4f211e40430eb867900ec03a010816a04f85f201b811d02ec21e250891e06a87c5028c21602887ea06687d5028c1c2067896101bc4c228c406b01a82161ea81c221e406b1e6883206a8839019c79a066879d011c7f608781fa1e98a361f8404303f803a182816a04781821198492122804227e89ca07e84d22848989010c16a182803a0478a0603f8182122830e0fe403b01080de01a806e01980e2182816a0b5816e00e821a28181ba10a849a07382ae10e8a6602781460b0828e0be84220db878100ec60a01b803a136816a11b8462011815100ec04205b80de01b80e218283c610b82c600e85161a9838213a83660db840500ec60a010842e02e860a010842e05a80de03885c20f8813217083d60f382c601a806e00e83f6035403b171806e170849e00e82c60d1851213b80fa028442f0f180e20d0411f0da811e0e6c4b20e681c607287ed0e6c39a251442b03883490fec4ba1a884be1a541eb1d383be07a83eb229842e22443bf26488b60e989850dfc3d616e436b14d874206a84fd0d0c342211821e254434308583410d6c8de07b88f90d0c212228432b0fe8a51099c21624e4223099897a07e89b903dc22203d8105099c1e6082898d078c1e225481fa24c41e307b821626341a709f81e1048c12226789aa14e89ad048c122153854226c41230ef89a1041c53e152855627d40f7151855a27b40ef08789b902ec46212084d5024c0ba19d83ea10a809102ec12203b82ba291822e06986220d0839e099824e0928596041835a08980f602e85de17f851e0ca40bb02e814a13b820d0d3c44e192418f083861608040ef048818e03b8455099ca0611040ef0ae8262188870e08b8a4612b875e09985be0da82d203980ea1878a12197834e093837e11680ed115c3420d6c4560d6421b237890e086882d020c42a172808217942b70ad864d14dc9661f681c2248452f1e4877e0e9871d0adc2b618f40f309580f209344d314b81aa070896a134892114bc7da1fe819a13487c913fc19a1f244b325389ca07087f90adc2b619042fb0d883660be852d121c8021fc83a61ec442722885e2229435b05e870d0d0c10208b8a46121824a0d681b903dc2ba08b85be1888a4603d8a060df40f70d086ba0d1409308b82ba098862202486021098a1203d43bf14d89a50e5c7ae22081d62264393226888216d88a50dcc02e12c436f0dc836d0e3c59e13f42eb0e381950a7c46a0ba415b177829d047c3be0e4404f013818604781590bbc57215d84c60e540831848082186427322e89960e989b507fc44a19d40d70bb827102ac0aa0d240d31e881fe1f740cf03388560348805033c0ce03588a9187c4ee0d5851111cc46611c851d0ddc4ee12485f5028c0a228a436f03b86c61b4836e1b543730dc8375012c04a0c1407700280750b1c48e0b144af12b873102fc00202f458f0238a390f1c1ba06f849a17140630f1806218a4587062818611980020604433061818a0028a0d0c5c4320c544ff16185b912cc58a060858e17140c3030866500fc44a00f447713c85f511bc49206e405f18c805e1a3438b19b86720db86690ddc3761af838a1b240630188645030c62e03086710f9c81620983a620a42730d2834610682710eec46e11d42df02d84361bd401b00682dd0e1c29210842eb13f86ae0fd82ea0ee4273285851103dc0f6093413b1688385014c05209c4113045806604e40f703d8249014c3e612c805103fc0fe04445fb22881fa21745bf105841a0a844d701b84d50e5c50a0e544c3122849a16f44ab29d83ff1ae84a502bca420b540ab02a80ad068c1a21f341ff07f87e9028c3f60ff80a1114c45212a8979129c6c229281e624e420308084a6079820a24b44a724d81fa24942030808216130435f0d784a6027836117dc1de175c00606045ab15c84a215e44ab07d886d114c1e6081885d0c8c322079820a08188590efc4aa0118451054c1521b888e1054c15223f819a235415306881ae234411305a806a04f4023057811200881510b2c5d60b2408318780820ef414b077809e0528421022c08a03644d312284d10d6c5960ee432b023820d0c9c71a1e183a61de431f0c7873e07e87290c7c21607b87550b7c0d20c782dd0c8c32208781fa213432321981f625d43030c08892277832627843030c089f20c888a10c0c31e0ca8895026c09a03142df0b7830217d85fa0d6447f16a88610b7c47e0b7475f2868472287475324f81b2245474f22f89bd1d0c7ee0678945197c89627c821a2524657244890614e890d110c3b209183b50f0c23a08f83c110bc3a620843af05d844505fc3ae091842d025c17e025443f19587410b8c1020b843c7016805e1974133) (packedGroup 6 0x378085038c41e0168a0605f849a08f859a060800603382ce0778299033c1de0c84047033852a11a8a361ad82d60ae858601140db0b380cf20b821e07d890e0dd88f9032c452027839e10d842203282061c540cb1da876e052408b022825e05b4077036822e08f837628480ca02a807606f808a0508426087896e033825e1a2407701d8142109821e06a896d036c0ca2978116036841a281834601640db0168a5e0a984162818345032c23e0368092073823a0b3827e0a08286045805a0cb814603240ab08f823a08b85c60df848a06f81322818182000819203680e219d852612180aa0b5827e06a83be07d884902ac22a0248a0608c82ce02a805a0cd8a5e04140ab02a811610e82920278295038c5c61598015036c2d209f8451011c1f201140bb0828265022c9da0878889021c1420e5821e05987fd006c41e006406f0918a7609183fd015c1e2046834100cc032085821e1bc40171718176162825600a80f213384c6132837e09a801616e838e0f685a616885da0b7806e1588086038818a0a7805603b406f08080ba02382ee036401705d858a0058202132824e08d806e15c401705d858a095802a03c84c61328562022808e005810a04880e6044408b0c7837e095813a04985da1ab808905dc4c613285d2062834206f818200d81320d08a0600d834a0c086aa149848606a816f212821e25b4117045898e087885d045c1f6045401f1c9801d034c0d21a4816e06887bd05bc1ca1d4416707589f903dc0f619f40a70298321058c48e057c4ee14440a3296836901cc072028414f0af8299051c4360f040d31a481c6034407f03981d101cc20608288a1012c65619f402728181be009807e0128071050c9d2087888104fc4ce17b41270fd8749048c52a046c08e17a8255034c1ae07587b9033c9fe16d89f902ec4f21388201029c4f215b409302e80a6046800600b8a0a034839e024860e104840e1d682aa08f81f61c180ce1bb411b29a80a5034c03e029c0a608e80a60e78092183823e14b40cf0e98711029c78a104840e0298a120aa40a70298122091821e03340a7048811a03480a5046c1221ce83ce0f4826e104840e10283f204f8142051825a194821e1bb812604641470878701050c21e1bf413f08786f9048c02e104840e0e883ca0f482aa0488a12023846a00581ba0218055048c4121038a360aa40a70e7809218380a5024ca0602440ef0238015037c48a0ea40d312681b9033c5e21c440a702e8326029821e1c440bb0e78675029c32608786ee0e98705024c3ca0c281be0c140671ae80cd016c0de01980ee0b3805a297845d019c0ee019805a07d80ba029809211c851a159818a25f898a06b895902ec0ee0898519029c69a0298635019c05a034851a019855e114406703b80d2016806614680de0b3822602e851e0608002001812213a85660a6823e0e484e6050814e1cd834e204412304384f9040c2ce11440ef034805a11440bb124806701680d202e405b03780d213b80ee058815e040813e146851e124848204884fa0e48a0a0d5865a18e805a1c980661e8413f13b848e147410313b851e123848212480de03b816203482c6040869d03bc01a14680ee13b813e157837a159809e0d980d2147848e0b181020d3869e204413f0348a75040c392084894625585b625340ef13b851e034851a0898121037c0de13b851e12480d222140df03486ea20b40d31ad86ba12980b60398359033c75a07b8745018c1020ed404724088ea011806206681be23640cb0378675011c046240406324088ea06a87b5011c8ea06b890900fc49228c40331c282121cf400f0038445006c4ee124851d003c00e006816605d841e00f803213b85ce147813e120857500fc17610780b60038451006c17610780b6059832200c857216a84f21738531003c00e159817610780b60d08172003844a07f856615882ce05d841e02d816600f83ee06f848a0b2818216b806209888520ad8046034801a07d80cd018c18200d85b217d82621668046006821e27389c20e988c1006c87a21f880a21c87a20068875011c30209e8276198400f0b3817605c80ca03b8a0605f8676011800e004823a00d814617f82a1011c376011847615a40472818a120dd846a12681de1c9816e0118312018416f280852616d81b225c40ef032817610780b605c85b2112834228280120bc40cb05d841e02d817216c80ca281817e03b85fa0ee846e1b383120188a021e9411707e88a103bc1f6189827a25f40cb05d841e02d8a7102ec98221740a303b886d01ac06a02880b9030c41e02d409b03280c101dc80217887fd00cc41e00c405f0f78116026836100cc03202780b6112835e19d82fe0bd8446117809a05c836613c8522001801201d82e605b82ce1578a2e067823e0c0805e121419f02d834105bc0b615e851e048c49229d4033027835e0bf809a0d984f2158803212285f500cc122083818e02d80320c5412313b8482147411b1b686de108406f128806d))) (q (packedGroup 5 0x3c0061ac8002003807e088800f1ad80070008006089800e03980ea0d08a7213b815e1818356034400f0008006089800e10f821a12d8049003c2d6000800608980160d6400b0eb8001001c4aa0064003000800a078800e027800a0008056001834202380b628d85ea17f859a092839e0ba84360e1400f002841e003400b016841e00282da00885660b582ba007800229c8432054402300282d6007800229c801709f8162093400b007802208a801e008801613b800601680021438566077839a00284961c9807a0b8857d008c00229d4017005801f00086ba0d6801e0008006016833a0cf80220ed82f1008c01e1ae805a000833a0cf85ea02f802204b812a047819601980a1008c17a004814e09083b1007c05a0cf845d006c01a02e86e5006c0ba26e40170008a71003c0b60034007001822a0018002005801a08382c6057401b005800202385ea0b4827e092401700084a5001c00200182d200581a609f82820a180fe08084520cc8059005c24a093806e083802a0634007001805a14282c604e400f0008341001c0020d0800200182be0088156013801e0da40070008342001800203e808e0784007000800602f81560618369001c03206d80060ae805202b4007025843201a40032818046003802600180920b381ce0f1837200680aa0dd85be28b835200b813e005849a09185f606084f6076815a0008a4e29880c604d805e18b809a0e2880e08788ad00bc0260038372021401b01180060b38026003801a08a801608f8a2e117400700b848a06080260018a0a162807100bc026003802e00d837600f40370cd85c612681820018036033403f02985c6033849a175403713c80f500bc6b2009c00e0dc8046009810200b4027009841e016402f02a8299009c00e0dc8115003c02e030802e281817e19d800e00d8026281832200f840207a4037011802e05c8a0605f800e006822a19d8a0601880d600d8012060846a0334063126859a0608006033402f003804600b807601880870cd822a01c4063040829900bc6b61638222009c22a003c00e00984921ad80760ea80261ad80460dd810204340270118026126852a00b83220b3810d00bc0261268182001800e14a823e0118a0617d85fe1668a4e05e806228b82ce01c402700982221638071009c00e0118a060b3802600b80b60ca80b1009c0460b380760ea8252037829a11a81de0028496021400f0118a0605f8172107800e19d869e009805a02d80e20fa823a) (q (packedGroup 2 0x283360368451002c01a14080160028006003800201d803a089850a114828a0a38a0a0328012094858201080160b082b20208681006c0060038169005c0160028006003807616f829a28b801a0cd8a060d4401b28f8001005c00a001800e01d829a2848a06016826205083020228685) (packedGroup 0 0x800e0058006016807208982ce19f850619b40070058006003801a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10111 : (runProg 5 (evenMask 217) (s10111,get4 s10111 0) p10111).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 524288 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  intro h16 h23 h30 h62 h64 h78 h84 h87 h92 h93 h104 h108 h126 h128
  have zu := m.upC
  have zl := m.lowC
  have zp := m.poolC
  have zb := m.bitC
  have zi := m.pinC
  have zs := m.sepC
  have zc := m.conC
  have Xaa:=zu 35 0 [33,39,3] (by decide)
  have Xab:=zu 25 1 [24,9,57] (by decide)
  have Xac:=zl 37 1 [36,39,33,45,53] (by decide)
  have Xad:=zu 39 0 [38,47,55] (by decide)
  have Xae:=zu 30 1 [31,28,62] (by decide)
  have Xaf:=zl 35 1 [33,39,43,51,3] (by decide)
  have Xag:=zl 25 1 [24,27,29,9,57] (by decide)
  have Xah:=zl 37 1 [36,33,45,53,5] (by decide)
  have Xai:=zu 39 0 [35,47,55] (by decide)
  have Xaj:=zl 31 1 [30,29,27,23,63] (by decide)
  have Xal:=zs 23 (by decide)
  have Xam:=zu 37 0 [39,33,5] (by decide)
  have Xan:=zl 26 1 [27,24,30,18,10] (by decide)
  have Xao:=zl 38 1 [39,36,34,46,6] (by decide)
  have Xap:=zl 28 1 [29,30,24,12,60] (by decide)
  have Xar:=zu 33 1 [35,37,41] (by decide)
  have Xat:=zu 24 1 [25,28,8] (by decide)
  have Xau:=zl 26 1 [27,30,18,10,58] (by decide)
  have Xav:=zu 39 0 [38,37,47] (by decide)
  have Xaw:=zs 30 (by decide)
  have Xax:=zl 41 1 [40,43,45,33,57] (by decide)
  have Xay:=zl 33 1 [32,37,41,49,1] (by decide)
  have XaA:=zl 35 1 [34,33,39,43,51] (by decide)
  have XaB:=zu 25 1 [17,9,57] (by decide)
  have XaC:=zl 37 1 [36,39,33,45,5] (by decide)
  have XaD:=zu 39 0 [37,35,47] (by decide)
  have XaE:=zu 30 1 [31,26,14] (by decide)
  have XaH:=zl 25 1 [27,29,17,9,57] (by decide)
  have XaI:=zl 37 1 [39,33,45,53,5] (by decide)
  have XaJ:=zl 31 1 [30,29,27,15,63] (by decide)
  have XaL:=zu 23 1 [31,7,55] (by decide)
  have XaM:=zu 37 0 [39,53,5] (by decide)
  have XaN:=zl 26 1 [27,24,30,18,58] (by decide)
  have XaO:=zl 38 1 [39,36,46,54,6] (by decide)
  have XaP:=zl 28 1 [29,30,20,12,60] (by decide)
  have XaQ:=zu 41 0 [33,57,9] (by decide)
  have XaR:=zl 33 1 [32,35,37,41,1] (by decide)
  have XaS:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have XaT:=zu 24 1 [25,28,56] (by decide)
  have XaU:=zu 37 1 [33,45,53] (by decide)
  have XaV:=zu 27 0 [26,19,59] (by decide)
  have XaW:=zu 39 0 [38,37,55] (by decide)
  have XaX:=zu 30 0 [26,14,62] (by decide)
  have XaY:=zl 41 1 [40,43,45,33,9] (by decide)
  have Xbb:=zl 35 1 [34,33,39,43,3] (by decide)
  have Xbc:=zl 25 1 [24,27,29,17,9] (by decide)
  have Xbd:=zl 37 1 [36,39,33,53,5] (by decide)
  have Xbe:=zu 28 1 [30,20,12] (by decide)
  have Xbf:=zu 39 0 [37,35,55] (by decide)
  have Xbg:=zu 30 1 [28,26,14] (by decide)
  have Xbj:=zu 26 0 [27,24,18] (by decide)
  have Xbk:=zu 38 0 [39,54,6] (by decide)
  have Xbl:=zl 28 1 [29,30,24,20,12] (by decide)
  have Xbn:=zl 31 1 [29,27,23,15,63] (by decide)
  have Xbp:=zl 23 1 [22,21,19,7,55] (by decide)
  have Xbq:=zu 37 0 [33,53,5] (by decide)
  have Xbr:=zl 26 1 [27,24,30,10,58] (by decide)
  have Xbs:=zl 38 1 [36,34,46,54,6] (by decide)
  have Xbt:=zl 28 1 [29,24,20,12,60] (by decide)
  have Xbu:=zl 41 0 [40,43,45,57,9] (by decide)
  have Xbv:=zl 33 1 [32,35,37,49,1] (by decide)
  have Xbx:=zu 25 1 [24,17,9] (by decide)
  have Xby:=zu 37 1 [33,53,5] (by decide)
  have Xbz:=zu 27 0 [19,11,59] (by decide)
  have XbA:=zu 39 0 [38,35,47] (by decide)
  have XbB:=zu 30 1 [31,28,26] (by decide)
  have XbC:=zl 41 1 [40,43,45,57,9] (by decide)
  have XbF:=zl 35 1 [34,33,43,51,3] (by decide)
  have XbG:=zl 25 1 [24,27,29,17,57] (by decide)
  have XbH:=zl 37 1 [36,39,45,53,5] (by decide)
  have XbI:=zu 28 1 [30,20,60] (by decide)
  have XbJ:=zu 39 0 [37,47,55] (by decide)
  have XbK:=zu 31 1 [30,23,15] (by decide)
  have XbM:=zu 37 0 [39,33,53] (by decide)
  have XbN:=zu 26 0 [27,30,18] (by decide)
  have XbO:=zl 38 1 [39,36,34,46,54] (by decide)
  have XbP:=zl 28 1 [29,30,24,20,60] (by decide)
  have XbR:=zl 33 0 [32,35,37,49,1] (by decide)
  have XbT:=zu 24 1 [25,26,28] (by decide)
  have XbU:=zu 37 1 [36,33,53] (by decide)
  have XbV:=zl 26 1 [27,24,18,10,58] (by decide)
  have XbW:=zu 39 0 [38,37,35] (by decide)
  have XbX:=zl 28 1 [30,24,20,12,60] (by decide)
  have XbY:=zu 41 1 [33,57,9] (by decide)
  have XbZ:=zl 33 1 [32,35,41,49,1] (by decide)
  have Xcb:=zu 25 1 [24,17,57] (by decide)
  have Xcc:=zu 28 1 [30,24,20] (by decide)
  have Xcd:=zu 39 0 [38,35,55] (by decide)
  have Xce:=zu 30 1 [31,28,14] (by decide)
  have Xcf:=zl 41 1 [40,43,33,57,9] (by decide)
  have Xci:=zl 17 1 [16,19,21,1,49] (by decide)
  have Xcj:=zu 19 0 [17,27,3] (by decide)
  have Xck:=zl 18 1 [16,22,26,2,50] (by decide)
  have Xcl:=zu 19 0 [23,27,51] (by decide)
  have Xcm:=zu 15 1 [14,7,31] (by decide)
  have Xcn:=zu 19 0 [18,17,51] (by decide)
  have Xco:=zu 15 1 [11,31,47] (by decide)
  have Xcp:=zu 19 0 [18,3,51] (by decide)
  have Xcq:=zl 18 1 [19,16,22,26,2] (by decide)
  have Xcr:=zu 19 0 [17,27,51] (by decide)
  have Xcs:=zu 19 0 [18,17,23] (by decide)
  have Xct:=zu 19 0 [27,3,51] (by decide)
  have Xcu:=zu 15 1 [14,31,47] (by decide)
  have Xcv:=zu 19 0 [18,23,27] (by decide)
  have Xcw:=zu 15 1 [7,31,47] (by decide)
  have Xcx:=zu 19 0 [17,23,27] (by decide)
  have Xcy:=zc 10 (by decide)
  have Xcz:=zl 18 1 [19,16,22,26,50] (by decide)
  have XcA:=zu 19 0 [17,3,51] (by decide)
  have XcB:=zu 19 0 [18,17,27] (by decide)
  have XcC:=zu 15 1 [11,7,31] (by decide)
  have XcD:=zu 19 0 [18,27,3] (by decide)
  have XcE:=zl 15 1 [14,13,11,7,47] (by decide)
  have XcF:=zu 19 0 [17,23,3] (by decide)
  have XcG:=zc 2 (by decide)
  have XcH:=zl 18 1 [19,16,22,2,50] (by decide)
  have XcI:=zu 19 0 [23,27,3] (by decide)
  have XcJ:=zu 15 1 [14,11,31] (by decide)
  have XcK:=zu 19 0 [18,17,3] (by decide)
  have XcL:=zl 20 1 [21,22,16,4,52] (by decide)
  have XcM:=zu 15 1 [11,7,47] (by decide)
  have XcN:=zu 19 0 [18,27,51] (by decide)
  have XcO:=zs 17 (by decide)
  have XcP:=zu 19 0 [17,23,51] (by decide)
  have XcS:=zu 9 1 [11,25,41] (by decide)
  have XcT:=zs 53 (by decide)
  have XcW:=zu 12 1 [14,28,44] (by decide)
  have XcX:=zu 55 0 [54,51,39] (by decide)
  have XcY:=zl 3 1 [1,7,11,19,35] (by decide)
  have Xda:=zs 57 (by decide)
  have Xdb:=zu 6 0 [7,14,38] (by decide)
  have Xdc:=zu 51 0 [59,35,19] (by decide)
  have Xdd:=zl 59 1 [58,63,51,43,27] (by decide)
  have Xdh:=zl 53 1 [52,55,49,61,21] (by decide)
  have Xdk:=zl 14 1 [15,12,10,30,46] (by decide)
  have Xdl:=zu 55 0 [53,51,23] (by decide)
  have Xdo:=zu 57 1 [59,41,25] (by decide)
  have Xdp:=zu 7 0 [6,3,39] (by decide)
  have Xdq:=zl 51 1 [50,49,55,59,19] (by decide)
  have Xdt:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Xdv:=zl 53 1 [55,49,61,37,21] (by decide)
  have Xdw:=zu 3 0 [11,19,35] (by decide)
  have Xdx:=zl 47 1 [46,43,39,63,15] (by decide)
  have Xdy:=zu 55 1 [54,51,23] (by decide)
  have Xdz:=zl 4 1 [5,6,12,20,36] (by decide)
  have XdC:=zu 7 1 [5,3,23] (by decide)
  have XdE:=zu 61 0 [57,53,29] (by decide)
  have XdH:=zl 11 1 [10,9,15,27,43] (by decide)
  have XdI:=zl 54 1 [52,50,62,38,22] (by decide)
  have XdJ:=zl 3 1 [2,1,7,11,19] (by decide)
  have XdL:=zl 55 1 [54,53,63,39,23] (by decide)
  have XdM:=zl 5 1 [4,7,1,13,21] (by decide)
  have XdO:=zs 59 (by decide)
  have XdR:=zl 62 1 [63,60,54,46,30] (by decide)
  have XdU:=zu 9 1 [1,25,41] (by decide)
  have XdX:=zu 12 1 [8,28,44] (by decide)
  have XdY:=zu 55 0 [54,51,23] (by decide)
  have Xeb:=zu 57 1 [56,59,41] (by decide)
  have Xec:=zl 6 1 [7,4,2,14,22] (by decide)
  have Xed:=zu 51 1 [50,55,59] (by decide)
  have Xee:=zl 59 1 [57,63,51,43,27] (by decide)
  have Xef:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Xei:=zl 2 1 [3,6,10,18,34] (by decide)
  have Xej:=zs 47 (by decide)
  have Xek:=zl 14 1 [15,10,6,30,46] (by decide)
  have Xel:=zu 55 0 [53,39,23] (by decide)
  have Xeo:=zu 57 1 [49,41,25] (by decide)
  have Xep:=zu 7 0 [5,3,39] (by decide)
  have Xeq:=zl 51 1 [50,49,55,35,19] (by decide)
  have Xer:=zu 60 1 [62,44,28] (by decide)
  have Xeu:=zu 11 0 [9,3,27] (by decide)
  have Xev:=zu 54 1 [55,52,62] (by decide)
  have Xew:=zu 3 1 [2,7,11] (by decide)
  have Xey:=zu 55 1 [53,51,23] (by decide)
  have XeB:=zu 7 1 [5,15,23] (by decide)
  have XeD:=zl 61 0 [60,63,57,53,45] (by decide)
  have XeG:=zl 11 1 [10,9,3,27,43] (by decide)
  have XeH:=zu 55 0 [54,53,51] (by decide)
  have XeI:=zl 3 1 [2,1,7,11,35] (by decide)
  have XeK:=zl 55 1 [54,51,63,39,23] (by decide)
  have XeL:=zl 5 1 [4,7,13,21,37] (by decide)
  have XeN:=zu 59 0 [57,51,27] (by decide)
  have XeO:=zs 9 (by decide)
  have XeS:=zl 9 1 [8,11,13,1,41] (by decide)
  have XeV:=zu 12 1 [4,28,44] (by decide)
  have XeW:=zu 55 0 [54,39,23] (by decide)
  have XeZ:=zu 57 1 [56,59,25] (by decide)
  have Xfa:=zs 7 (by decide)
  have Xfb:=zu 51 1 [49,55,59] (by decide)
  have Xfg:=zl 53 1 [52,55,61,37,21] (by decide)
  have Xfh:=zu 3 0 [7,11,19] (by decide)
  have Xfi:=zl 47 0 [46,45,43,63,15] (by decide)
  have Xfj:=zl 14 1 [12,10,6,30,46] (by decide)
  have Xfk:=zu 55 0 [51,39,23] (by decide)
  have Xfn:=zl 57 1 [56,59,61,49,41] (by decide)
  have Xfo:=zu 7 1 [6,5,23] (by decide)
  have Xfp:=zl 51 1 [50,55,59,35,19] (by decide)
  have Xfq:=zu 60 1 [56,44,28] (by decide)
  have Xft:=zu 11 1 [10,9,15] (by decide)
  have Xfu:=zu 54 1 [55,50,62] (by decide)
  have Xfv:=zu 3 1 [1,7,11] (by decide)
  have Xfx:=zl 55 1 [54,53,51,63,39] (by decide)
  have Xfy:=zu 5 1 [4,7,37] (by decide)
  have XfB:=zu 7 1 [3,15,23] (by decide)
  have XfD:=zl 62 0 [63,60,58,46,30] (by decide)
  have XfF:=zl 45 1 [47,41,37,61,13] (by decide)
  have XfG:=zl 11 1 [10,15,3,27,43] (by decide)
  have XfH:=zu 55 0 [54,53,39] (by decide)
  have XfI:=zl 3 1 [2,1,7,19,35] (by decide)
  have XfJ:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have XfK:=zl 55 1 [53,51,63,39,23] (by decide)
  have XfL:=zl 5 1 [4,1,13,21,37] (by decide)
  have XfM:=zu 51 0 [55,59,19] (by decide)
  have XfN:=zl 59 1 [58,57,63,43,27] (by decide)
  have XfO:=zu 9 1 [8,11,25] (by decide)
  have XfT:=zu 53 1 [55,49,37] (by decide)
  have XfW:=zu 55 0 [53,51,39] (by decide)
  have XfZ:=zu 57 1 [59,49,25] (by decide)
  have Xga:=zu 7 0 [6,5,3] (by decide)
  have Xgb:=zu 51 1 [55,59,35] (by decide)
  have Xgg:=zl 53 1 [52,49,61,37,21] (by decide)
  have Xgh:=zu 3 0 [7,19,35] (by decide)
  have Xgi:=zl 47 1 [46,45,43,39,63] (by decide)
  have Xgj:=zu 55 1 [54,53,23] (by decide)
  have Xgn:=zu 7 1 [6,3,23] (by decide)
  have Xgo:=zl 51 1 [49,55,59,35,19] (by decide)
  have Xgp:=zu 60 1 [52,44,28] (by decide)
  have Xgs:=zu 11 1 [9,15,3] (by decide)
  have Xgt:=zl 54 1 [55,52,50,62,22] (by decide)
  have Xgu:=zu 3 1 [7,11,35] (by decide)
  have Xgw:=zl 55 1 [54,53,51,63,23] (by decide)
  have Xgx:=zu 5 1 [7,1,37] (by decide)
  have XgC:=zl 62 1 [63,60,58,46,30] (by decide)
  have XgF:=zl 11 1 [9,15,3,27,43] (by decide)
  have XgG:=zu 55 0 [54,53,23] (by decide)
  have XgH:=zl 3 1 [2,7,11,19,35] (by decide)
  have XgK:=zl 5 1 [7,1,13,21,37] (by decide)
  have XgL:=zu 51 0 [55,35,19] (by decide)
  have XgM:=zl 59 1 [58,57,51,43,27] (by decide)
  have XgN:=zu 9 1 [11,1,25] (by decide)
  have XgO:=zl 52 1 [53,54,60,36,20] (by decide)
  have XgP:=zc 3 (by decide)
  have XgQ:=zc 0 (by decide)
  have XgR:=zc 5 (by decide)
  have XgS:=zc 11 (by decide)
  have XgT:=zc 4 (by decide)
  have XgU:=zu 21 0 [23,17,29] (by decide)
  have XgV:=zu 28 1 [30,24,12] (by decide)
  have XgW:=zl 41 1 [40,45,33,57,9] (by decide)
  have XgX:=zu 21 0 [17,29,5] (by decide)
  have XgY:=zu 28 1 [24,20,12] (by decide)
  have XgZ:=zu 37 1 [36,53,5] (by decide)
  have Xha:=zu 21 0 [23,29,5] (by decide)
  have Xhb:=zu 28 1 [30,24,60] (by decide)
  have Xhc:=zu 21 0 [17,29,53] (by decide)
  have Xhd:=zu 28 1 [24,20,60] (by decide)
  have Xhe:=zl 39 0 [38,37,35,55,7] (by decide)
  have Xhf:=zu 21 0 [23,29,53] (by decide)
  have Xhg:=zu 21 0 [17,5,53] (by decide)
  have Xhh:=zu 21 0 [23,5,53] (by decide)
  have Xhi:=zu 21 0 [29,5,53] (by decide)
  have Xhj:=zu 37 1 [45,53,5] (by decide)
  have Xhk:=zu 33 0 [35,41,49] (by decide)
  have Xhn:=zs 40 (by decide)
  have Xho:=zu 27 0 [25,31,11] (by decide)
  have Xhp:=zl 33 1 [32,35,37,41,49] (by decide)
  have Xhr:=zs 20 (by decide)
  have Xhs:=zu 25 0 [27,9,57] (by decide)
  have Xht:=zu 41 1 [45,57,9] (by decide)
  have Xhw:=zu 35 0 [34,33,39] (by decide)
  have Xhy:=zu 21 1 [23,5,53] (by decide)
  have Xhz:=zu 38 0 [34,54,6] (by decide)
  have XhA:=zu 57 0 [61,49,41] (by decide)
  have XhC:=zu 35 1 [33,51,3] (by decide)
  have XhD:=zl 23 0 [21,19,31,7,55] (by decide)
  have XhE:=zu 54 1 [52,62,38] (by decide)
  have XhH:=zl 31 1 [30,29,27,23,15] (by decide)
  have XhJ:=zl 33 0 [32,35,41,49,1] (by decide)
  have XhK:=zs 49 (by decide)
  have XhL:=zu 37 0 [36,33,53] (by decide)
  have XhN:=zu 24 1 [28,8,56] (by decide)
  have XhO:=zl 55 0 [54,53,51,63,23] (by decide)
  have XhP:=zu 27 0 [25,11,59] (by decide)
  have XhQ:=zl 59 0 [58,57,51,43,27] (by decide)
  have XhR:=zl 20 0 [21,16,28,4,52] (by decide)
  have XhS:=zu 53 0 [52,61,37] (by decide)
  have XhU:=zu 29 0 [31,25,61] (by decide)
  have XhX:=zu 35 0 [33,39,51] (by decide)
  have XhY:=zl 21 1 [20,23,29,5,53] (by decide)
  have XhZ:=zl 38 0 [39,34,46,54,6] (by decide)
  have Xia:=zs 54 (by decide)
  have Xib:=zu 26 0 [30,18,10] (by decide)
  have Xic:=zu 30 1 [31,14,62] (by decide)
  have Xid:=zu 62 1 [58,54,30] (by decide)
  have Xie:=zl 18 0 [19,16,22,2,50] (by decide)
  have Xif:=zl 35 1 [34,39,43,51,3] (by decide)
  have Xig:=zl 51 0 [50,49,55,35,19] (by decide)
  have Xih:=zu 39 0 [38,47,7] (by decide)
  have Xii:=zl 54 1 [55,52,50,38,22] (by decide)
  have Xij:=zl 26 1 [24,30,18,10,58] (by decide)
  have Xim:=zl 31 1 [30,27,23,15,63] (by decide)
  have Xin:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Xio:=zu 33 1 [35,37,1] (by decide)
  have Xiq:=zu 37 0 [39,45,53] (by decide)
  have Xir:=zu 25 0 [24,29,17] (by decide)
  have Xis:=zs 41 (by decide)
  have Xit:=zu 55 1 [54,53,51] (by decide)
  have Xiu:=zl 59 1 [58,57,63,51,43] (by decide)
  have Xiv:=zl 49 1 [51,53,57,33,17] (by decide)
  have Xiw:=zu 21 1 [20,23,17] (by decide)
  have Xix:=zl 53 0 [52,55,49,37,21] (by decide)
  have Xiz:=zl 56 1 [57,58,60,40,24] (by decide)
  have XiA:=zu 61 0 [60,57,29] (by decide)
  have XiB:=zl 35 0 [34,33,39,43,51] (by decide)
  have XiC:=zu 23 0 [19,31,7] (by decide)
  have XiD:=zu 54 0 [52,62,38] (by decide)
  have XiE:=zl 26 0 [27,24,30,10,58] (by decide)
  have XiF:=zu 30 1 [26,14,62] (by decide)
  have XiG:=zl 62 1 [63,58,54,46,30] (by decide)
  have XiI:=zs 24 (by decide)
  have XiJ:=zu 39 0 [37,35,7] (by decide)
  have XiK:=zs 55 (by decide)
  have XiL:=zu 27 0 [26,25,59] (by decide)
  have XiP:=zb 3 2 (by decide)
  have XiQ:=zu 33 1 [37,41,49] (by decide)
  have XiS:=zl 37 0 [36,39,33,45,5] (by decide)
  have XiU:=zu 25 0 [27,29,17] (by decide)
  have XiV:=zl 41 0 [40,43,45,33,9] (by decide)
  have XiX:=zu 21 1 [20,17,53] (by decide)
  have XiY:=zu 53 1 [55,49,21] (by decide)
  have Xja:=zu 57 0 [59,61,49] (by decide)
  have Xjb:=zs 46 (by decide)
  have Xjc:=zl 17 0 [16,21,25,1,49] (by decide)
  have Xjd:=zl 35 0 [33,39,43,51,3] (by decide)
  have Xje:=zu 51 0 [50,55,59] (by decide)
  have Xjf:=zl 23 0 [22,21,19,31,7] (by decide)
  have Xjg:=zu 54 1 [55,52,38] (by decide)
  have Xjh:=zu 26 1 [24,30,10] (by decide)
  have Xjj:=zl 57 1 [56,59,61,41,25] (by decide)
  have Xjk:=zu 31 0 [30,29,23] (by decide)
  have Xjl:=zl 47 1 [46,45,43,39,15] (by decide)
  have Xjm:=zb 0 1 (by decide)
  have Xjn:=zl 51 1 [50,49,55,59,35] (by decide)
  have Xjo:=zu 27 0 [26,19,11] (by decide)
  have Xjt:=zb 5 2 (by decide)
  have Xju:=zu 33 0 [35,41,1] (by decide)
  have Xjw:=zu 19 0 [18,23,3] (by decide)
  have Xjx:=zl 36 1 [37,38,32,52,4] (by decide)
  have Xjy:=zu 24 1 [25,8,56] (by decide)
  have Xjz:=zu 27 0 [25,31,59] (by decide)
  have XjA:=zl 59 0 [58,57,63,51,43] (by decide)
  have XjB:=zu 15 1 [14,11,7] (by decide)
  have XjC:=zl 20 0 [21,22,16,28,4] (by decide)
  have XjD:=zu 37 1 [36,33,5] (by decide)
  have XjE:=zu 25 0 [29,17,9] (by decide)
  have XjI:=zu 35 0 [34,33,51] (by decide)
  have XjJ:=zu 21 1 [17,5,53] (by decide)
  have XjK:=zl 38 0 [39,36,34,46,54] (by decide)
  have XjL:=zu 26 0 [27,30,10] (by decide)
  have XjM:=zu 57 0 [61,41,25] (by decide)
  have XjN:=zl 62 0 [63,60,54,46,30] (by decide)
  have XjO:=zl 17 1 [16,19,25,1,49] (by decide)
  have XjP:=zu 23 1 [21,31,7] (by decide)
  have XjQ:=zu 54 1 [50,62,38] (by decide)
  have XjU:=zb 0 4 (by decide)
  have XjV:=zl 33 0 [32,37,41,49,1] (by decide)
  have XjX:=zu 37 0 [36,33,5] (by decide)
  have XjZ:=zl 24 1 [25,26,16,8,56] (by decide)
  have Xkb:=zl 55 0 [54,53,63,39,23] (by decide)
  have Xkc:=zu 27 0 [31,19,11] (by decide)
  have Xkd:=zl 59 0 [58,63,51,43,27] (by decide)
  have Xke:=zu 15 1 [14,7,47] (by decide)
  have Xkf:=zs 34 (by decide)
  have Xkg:=zu 20 1 [21,28,4] (by decide)
  have Xkh:=zu 53 0 [55,49,61] (by decide)
  have Xkj:=zu 29 0 [31,13,61] (by decide)
  have Xkn:=zl 21 1 [20,17,29,5,53] (by decide)
  have Xko:=zu 38 1 [36,54,6] (by decide)
  have Xkp:=zu 54 0 [55,52,62] (by decide)
  have Xkq:=zu 26 0 [30,18,58] (by decide)
  have Xks:=zu 57 1 [56,41,25] (by decide)
  have Xkt:=zl 62 1 [63,60,58,54,46] (by decide)
  have Xku:=zl 18 0 [19,16,26,2,50] (by decide)
  have Xkv:=zl 23 1 [22,21,19,31,55] (by decide)
  have Xkw:=zu 39 0 [38,55,7] (by decide)
  have Xkx:=zl 54 1 [55,52,62,38,22] (by decide)
  have Xky:=zu 27 0 [26,25,31] (by decide)
  have XkA:=zu 33 1 [35,41,49] (by decide)
  have XkB:=zu 25 0 [24,29,9] (by decide)
  have XkC:=zu 41 0 [43,33,57] (by decide)
  have XkD:=zl 27 0 [25,31,19,11,59] (by decide)
  have XkF:=zs 50 (by decide)
  have XkG:=zu 21 1 [20,23,5] (by decide)
  have XkH:=zu 53 1 [52,55,21] (by decide)
  have XkJ:=zu 30 0 [31,26,14] (by decide)
  have XkK:=zu 61 0 [60,53,29] (by decide)
  have XkL:=zl 17 0 [16,19,21,25,1] (by decide)
  have XkM:=zl 35 0 [34,33,39,43,3] (by decide)
  have XkN:=zu 23 0 [19,31,55] (by decide)
  have XkO:=zu 54 0 [50,62,38] (by decide)
  have XkP:=zl 26 0 [27,24,18,10,58] (by decide)
  have XkQ:=zl 30 1 [31,26,22,14,62] (by decide)
  have XkR:=zl 47 0 [46,45,39,63,15] (by decide)
  have XkS:=zl 62 1 [60,58,54,46,30] (by decide)
  have XkU:=zu 51 1 [49,55,35] (by decide)
  have XkV:=zl 24 0 [25,26,28,16,8] (by decide)
  have XkW:=zu 27 0 [26,31,19] (by decide)
  have Xla:=zb 3 4 (by decide)
  have Xlb:=zu 33 1 [37,41,1] (by decide)
  have Xld:=zl 37 0 [36,39,33,53,5] (by decide)
  have Xlf:=zu 25 0 [27,29,9] (by decide)
  have Xlg:=zs 45 (by decide)
  have Xlh:=zs 60 (by decide)
  have Xli:=zl 15 1 [14,13,11,31,47] (by decide)
  have Xll:=zu 21 1 [20,5,53] (by decide)
  have Xlm:=zu 38 0 [36,34,54] (by decide)
  have Xln:=zu 53 1 [55,37,21] (by decide)
  have Xlo:=zs 26 (by decide)
  have Xlq:=zu 57 0 [59,61,41] (by decide)
  have Xlr:=zl 30 0 [31,28,26,22,14] (by decide)
  have Xls:=zs 62 (by decide)
  have Xlt:=zu 17 1 [21,25,1] (by decide)
  have Xlu:=zu 35 1 [34,33,51] (by decide)
  have Xlv:=zu 51 0 [50,59,19] (by decide)
  have Xlw:=zl 23 0 [22,21,19,31,55] (by decide)
  have Xlx:=zu 26 1 [24,30,58] (by decide)
  have Xlz:=zl 57 1 [56,61,49,41,25] (by decide)
  have XlA:=zu 31 0 [29,27,23] (by decide)
  have XlB:=zl 47 1 [46,45,43,63,15] (by decide)
  have XlC:=zb 0 2 (by decide)
  have XlD:=zu 24 1 [25,26,8] (by decide)
  have XlE:=zu 39 0 [35,47,7] (by decide)
  have XlH:=zs 33 (by decide)
  have XlJ:=zb 5 4 (by decide)
  have XlK:=zu 33 0 [37,41,1] (by decide)
  have XlM:=zu 19 0 [18,23,51] (by decide)
  have XlN:=zs 37 (by decide)
  have XlO:=zs 52 (by decide)
  have XlP:=zu 24 1 [26,28,8] (by decide)
  have XlR:=zu 27 0 [25,19,11] (by decide)
  have XlS:=zl 59 0 [58,57,63,51,27] (by decide)
  have XlT:=zl 20 0 [21,22,16,28,52] (by decide)
  have XlU:=zu 25 0 [29,17,57] (by decide)
  have XlZ:=zu 35 0 [34,33,3] (by decide)
  have Xmb:=zl 21 1 [20,23,17,29,5] (by decide)
  have Xmc:=zl 38 0 [39,36,34,46,6] (by decide)
  have Xmd:=zu 26 0 [27,30,58] (by decide)
  have Xme:=zl 57 0 [56,59,49,41,25] (by decide)
  have Xmf:=zl 62 0 [63,58,54,46,30] (by decide)
  have Xmg:=zl 18 0 [19,16,22,26,2] (by decide)
  have Xmh:=zu 23 1 [21,31,55] (by decide)
  have Xmi:=zu 39 0 [38,35,7] (by decide)
  have Xmj:=zl 54 1 [55,52,50,62,38] (by decide)
  have Xmp:=zs 25 (by decide)
  have Xmr:=zl 55 0 [54,51,63,39,23] (by decide)
  have Xms:=zu 27 0 [31,19,59] (by decide)
  have Xmt:=zl 59 0 [57,63,51,43,27] (by decide)
  have Xmv:=zu 20 1 [21,28,52] (by decide)
  have Xmw:=zu 53 0 [55,61,37] (by decide)
  have Xmy:=zu 29 0 [25,13,61] (by decide)
  have XmB:=zu 35 0 [33,51,3] (by decide)
  have XmD:=zl 21 1 [23,17,29,5,53] (by decide)
  have XmE:=zu 38 1 [34,54,6] (by decide)
  have XmF:=zu 54 0 [55,50,62] (by decide)
  have XmG:=zl 26 0 [27,24,30,18,10] (by decide)
  have XmH:=zu 57 1 [59,49,41] (by decide)
  have XmI:=zu 30 1 [28,26,62] (by decide)
  have XmJ:=zl 47 0 [46,45,43,39,63] (by decide)
  have XmK:=zu 18 1 [26,2,50] (by decide)
  have XmL:=zs 36 (by decide)
  have XmM:=zu 51 1 [50,55,35] (by decide)
  have XmN:=zl 54 1 [55,50,62,38,22] (by decide)
  have XmO:=zu 27 0 [26,25,19] (by decide)
  have XmR:=zs 32 (by decide)
  have XmS:=zu 33 1 [35,41,1] (by decide)
  have XmU:=zu 25 0 [24,29,57] (by decide)
  have XmX:=zu 21 1 [20,23,53] (by decide)
  have XmY:=zu 53 1 [52,37,21] (by decide)
  have Xna:=zu 57 0 [56,59,61] (by decide)
  have Xnb:=zu 30 0 [31,26,62] (by decide)
  have Xnc:=zl 17 0 [16,19,21,25,49] (by decide)
  have Xnd:=zl 35 0 [34,33,43,51,3] (by decide)
  have Xne:=zl 50 1 [51,54,58,34,18] (by decide)
  have Xnf:=zu 23 0 [19,7,55] (by decide)
  have Xng:=zl 38 1 [39,34,46,54,6] (by decide)
  have Xnh:=zl 54 0 [55,52,50,38,22] (by decide)
  have Xni:=zl 26 0 [27,30,18,10,58] (by decide)
  have Xnj:=zs 31 (by decide)
  have Xnk:=zl 47 0 [46,43,39,63,15] (by decide)
  have Xnl:=zb 0 0 (by decide)
  have Xnm:=zl 18 1 [19,16,26,2,50] (by decide)
  have Xno:=zu 51 1 [49,59,35] (by decide)
  have Xnp:=zl 24 0 [25,26,28,16,56] (by decide)
  have Xnq:=zu 39 0 [37,47,7] (by decide)
  have Xnr:=zu 27 0 [26,31,11] (by decide)
  have Xnv:=zb 5 0 (by decide)
  have Xnw:=zu 33 1 [37,49,1] (by decide)
  have Xnx:=zu 19 0 [23,3,51] (by decide)
  have Xny:=zl 37 0 [36,39,45,53,5] (by decide)
  have Xnz:=zu 25 0 [27,29,57] (by decide)
  have XnA:=zu 41 1 [45,33,57] (by decide)
  have XnB:=zl 55 1 [54,53,51,39,23] (by decide)
  have XnC:=zl 15 1 [14,13,7,31,47] (by decide)
  have XnD:=zl 34 1 [35,32,38,50,2] (by decide)
  have XnF:=zu 21 1 [23,17,5] (by decide)
  have XnG:=zu 38 0 [36,34,6] (by decide)
  have XnH:=zu 53 1 [49,37,21] (by decide)
  have XnI:=zu 26 0 [27,24,30] (by decide)
  have XnK:=zu 57 0 [59,61,25] (by decide)
  have XnL:=zl 30 0 [31,28,26,22,62] (by decide)
  have XnN:=zu 62 0 [58,54,30] (by decide)
  have XnO:=zu 17 1 [21,25,49] (by decide)
  have XnP:=zu 35 1 [34,33,3] (by decide)
  have XnQ:=zu 51 0 [49,55,59] (by decide)
  have XnR:=zl 23 0 [22,21,19,7,55] (by decide)
  have XnS:=zu 54 1 [55,50,38] (by decide)
  have XnT:=zu 26 1 [30,18,58] (by decide)
  have XnV:=zl 57 1 [59,61,49,41,25] (by decide)
  have XnW:=zl 31 0 [30,27,23,15,63] (by decide)
  have XnY:=zu 24 1 [25,26,56] (by decide)
  have XnZ:=zu 39 0 [35,55,7] (by decide)
  have Xoa:=zu 27 0 [26,11,59] (by decide)
  have Xob:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Xoc:=zl 58 1 [59,56,62,50,26] (by decide)
  have Xod:=zu 33 0 [35,37,41] (by decide)
  have Xoe:=zb 6 0 (by decide)
  have Xof:=zu 37 0 [36,39,53] (by decide)
  have Xoh:=zu 24 1 [26,28,56] (by decide)
  have Xoj:=zl 55 0 [54,53,51,63,39] (by decide)
  have Xok:=zu 27 0 [25,19,59] (by decide)
  have Xol:=zl 59 0 [58,57,63,43,27] (by decide)
  have Xom:=zu 15 1 [14,11,47] (by decide)
  have Xoo:=zl 20 0 [21,22,16,4,52] (by decide)
  have Xop:=zu 37 1 [33,45,5] (by decide)
  have Xoq:=zu 53 0 [52,55,61] (by decide)
  have Xor:=zu 25 0 [29,9,57] (by decide)
  have Xos:=zl 56 0 [57,58,60,40,24] (by decide)
  have Xot:=zu 29 0 [31,25,13] (by decide)
  have Xow:=zu 35 0 [34,51,3] (by decide)
  have Xox:=zl 21 1 [20,23,17,29,53] (by decide)
  have Xoy:=zl 38 0 [39,36,46,54,6] (by decide)
  have Xoz:=zu 26 0 [24,30,10] (by decide)
  have XoB:=zu 30 1 [31,26,62] (by decide)
  have XoC:=zu 62 1 [60,54,30] (by decide)
  have XoD:=zl 18 0 [19,16,22,26,50] (by decide)
  have XoE:=zl 51 0 [50,49,55,59,19] (by decide)
  have XoF:=zu 23 1 [21,7,55] (by decide)
  have XoI:=zl 31 1 [30,29,23,15,63] (by decide)
  have XoK:=zb 0 5 (by decide)
  have XoL:=zu 33 1 [35,37,49] (by decide)
  have XoO:=zu 25 0 [24,27,29] (by decide)
  have XoP:=zl 55 0 [53,51,63,39,23] (by decide)
  have XoQ:=zu 27 0 [31,11,59] (by decide)
  have XoR:=zu 59 1 [58,57,51] (by decide)
  have XoS:=zl 34 0 [35,32,38,50,2] (by decide)
  have XoT:=zu 53 0 [49,61,37] (by decide)
  have XoV:=zl 29 0 [28,31,25,21,13] (by decide)
  have XoY:=zu 35 0 [39,51,3] (by decide)
  have XoZ:=zu 54 0 [55,62,38] (by decide)
  have Xpa:=zl 26 0 [27,24,30,18,58] (by decide)
  have Xpb:=zu 30 1 [28,14,62] (by decide)
  have Xpc:=zl 47 0 [46,45,43,39,15] (by decide)
  have Xpe:=zu 51 1 [50,59,35] (by decide)
  have Xpf:=zl 23 1 [22,19,31,7,55] (by decide)
  have Xpg:=zu 27 0 [26,25,11] (by decide)
  have Xpj:=zb 3 1 (by decide)
  have Xpk:=zu 33 1 [35,49,1] (by decide)
  have Xpm:=zl 37 0 [36,39,33,45,53] (by decide)
  have Xpn:=zu 25 0 [24,9,57] (by decide)
  have Xpo:=zl 41 0 [40,43,45,33,57] (by decide)
  have Xpp:=zl 15 1 [14,13,11,7,31] (by decide)
  have Xpr:=zu 21 1 [20,17,5] (by decide)
  have Xps:=zs 38 (by decide)
  have Xpt:=zl 25 1 [24,29,17,9,57] (by decide)
  have Xpv:=zu 57 0 [56,61,41] (by decide)
  have Xpw:=zu 30 0 [31,14,62] (by decide)
  have Xpx:=zu 61 0 [57,45,29] (by decide)
  have Xpy:=zl 17 0 [16,19,21,1,49] (by decide)
  have Xpz:=zl 35 0 [34,39,43,51,3] (by decide)
  have XpA:=zs 51 (by decide)
  have XpB:=zu 23 0 [31,7,55] (by decide)
  have XpC:=zu 26 1 [24,30,18] (by decide)
  have XpE:=zl 57 1 [56,59,61,49,25] (by decide)
  have XpF:=zu 31 0 [30,29,27] (by decide)
  have XpG:=zl 36 0 [37,38,32,52,4] (by decide)
  have XpH:=zl 24 0 [25,28,16,8,56] (by decide)
  have XpI:=zu 39 0 [37,55,7] (by decide)
  have XpJ:=zu 27 0 [26,31,59] (by decide)
  have XpN:=zb 5 1 (by decide)
  have XpO:=zu 33 1 [41,49,1] (by decide)
  have XpP:=zl 37 0 [39,33,45,53,5] (by decide)
  have XpQ:=zu 25 0 [27,17,9] (by decide)
  have XpR:=zu 41 1 [45,33,9] (by decide)
  have XpU:=zl 15 1 [13,11,7,31,47] (by decide)
  have XpV:=zs 35 (by decide)
  have XpX:=zu 21 1 [23,17,53] (by decide)
  have XpY:=zu 38 0 [36,54,6] (by decide)
  have XpZ:=zl 53 1 [52,55,49,61,37] (by decide)
  have Xqa:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Xqb:=zu 57 0 [59,41,25] (by decide)
  have Xqc:=zl 62 0 [63,60,58,54,46] (by decide)
  have Xqd:=zl 17 1 [16,19,21,25,49] (by decide)
  have Xqe:=zu 35 1 [34,51,3] (by decide)
  have Xqf:=zu 51 0 [55,59,35] (by decide)
  have Xqg:=zl 23 0 [22,21,31,7,55] (by decide)
  have Xqh:=zu 39 0 [38,37,7] (by decide)
  have Xqi:=zu 54 1 [55,62,38] (by decide)
  have Xqk:=zs 58 (by decide)
  have Xqm:=zb 0 3 (by decide)
  have Xqo:=zl 51 1 [50,49,59,35,19] (by decide)
  have Xqp:=zu 39 0 [47,55,7] (by decide)
  have Xqq:=zu 27 0 [25,31,19] (by decide)
  have Xqr:=zu 33 0 [35,37,49] (by decide)
  have Xqt:=zb 7 0 (by decide)
  have Xqu:=zp true [13,22] [16] 1 0 (by decide)
  have Xqv:=zp true [13,22] [32] 0 0 (by decide)
  have Xqw:=zp true [13,22] [32] 0 1 (by decide)
  have Xqx:=zp true [13,19,22] [] 0 0 (by decide)
  have Xqy:=zp true [13,22,25] [] 0 0 (by decide)
  have Xqz:=zp true [13,22,31] [] 0 0 (by decide)
  have XqA:=zp false [3,57,63] [] 0 0 (by decide)
  have XqB:=zp false [15,27,53] [] 0 0 (by decide)
  have XqC:=zb 47 1 (by decide)
  have XqD:=zp false [5,27] [40] 1 0 (by decide)
  have XqE:=zp false [17,27,53] [] 0 0 (by decide)
  have XqF:=zp true [7,22,26] [] 0 0 (by decide)
  have XqG:=zp false [5,27,63] [] 0 0 (by decide)
  have XqH:=zp true [13,22,62] [] 0 0 (by decide)
  have XqI:=zp false [39,63] [40] 1 0 (by decide)
  have XqJ:=zp false [27,33,53] [] 0 0 (by decide)
  have XqK:=zp false [3,17,51] [] 0 0 (by decide)
  have XqL:=zp false [5,6,63] [] 0 0 (by decide)
  have XqM:=zp false [15,54,63] [] 0 0 (by decide)
  have XqN:=zb 61 0 (by decide)
  have XqO:=zp false [5,57] [40] 1 0 (by decide)
  have XqP:=zp true [11,13,26] [] 0 0 (by decide)
  have XqQ:=zp false [18,27] [46] 0 1 (by decide)
  have XqR:=zp false [5,33,63] [] 0 0 (by decide)
  have XqS:=zp false [57,63] [40] 1 0 (by decide)
  have XqT:=zp false [15,17,27] [] 0 0 (by decide)
  have XqU:=zp false [27,53,63] [] 0 0 (by decide)
  have XqV:=zp false [3,18,51] [] 0 0 (by decide)
  have XqW:=zp false [5,9,63] [] 0 0 (by decide)
  have XqX:=zp false [17,18,63] [] 0 0 (by decide)
  have XqY:=zc 6 (by decide)
  have XqZ:=zp false [15,63] [46] 0 1 (by decide)
  have Xra:=zp false [23,27] [46] 0 1 (by decide)
  have Xrb:=zp false [5,53,63] [] 0 0 (by decide)
  have Xrc:=zp false [23,39,53] [] 0 0 (by decide)
  have Xrd:=zp true [13,55,59] [] 0 0 (by decide)
  have Xre:=zp false [3,5,27] [] 0 0 (by decide)
  have Xrf:=zp false [15,18,27] [] 0 0 (by decide)
  have Xrg:=zu 21 0 [20,23,17] (by decide)
  have Xrh:=zp false [33,53,63] [] 0 0 (by decide)
  have Xri:=zp false [3,17] [46] 0 1 (by decide)
  have Xrj:=zp true [7,13,37] [] 0 0 (by decide)
  have Xrk:=zp false [17,23] [46] 0 1 (by decide)
  have Xrl:=zp false [5,27,33] [] 0 0 (by decide)
  have Xrm:=zp false [18,57,63] [] 0 0 (by decide)
  have Xrn:=zp true [13,22,38] [] 0 0 (by decide)
  have Xro:=zp false [27,51] [46] 0 1 (by decide)
  have Xrp:=zp false [23,53,54] [] 0 0 (by decide)
  have Xrq:=zp false [3,9,63] [] 0 0 (by decide)
  have Xrr:=zu 21 0 [20,17,53] (by decide)
  have Xrs:=zp false [39,53,63] [] 0 0 (by decide)
  have Xrt:=zp false [3,33,63] [] 0 0 (by decide)
  have Xru:=zp false [15,39,63] [] 0 0 (by decide)
  have Xrv:=zb 47 4 (by decide)
  have Xrw:=zp false [5,33] [40] 1 0 (by decide)
  have Xrx:=zp false [5,17,63] [] 0 0 (by decide)
  have Xry:=zp false [17,27,63] [] 0 0 (by decide)
  have Xrz:=zp true [7,22,35] [] 0 0 (by decide)
  have XrA:=zp false [17,63] [40] 1 0 (by decide)
  have XrB:=zp true [13,26,37] [] 0 0 (by decide)
  have XrC:=zp false [53,57] [40] 1 0 (by decide)
  have XrD:=zp false [9,27,63] [] 0 0 (by decide)
  have XrE:=zp false [27,33,63] [] 0 0 (by decide)
  have XrF:=zp true [35,47,55] [] 0 0 (by decide)
  have XrG:=zp false [17,18,27] [] 0 0 (by decide)
  have XrH:=zc 7 (by decide)
  have XrI:=zp false [5,63] [46] 0 1 (by decide)
  have XrJ:=zp false [17,57,63] [] 0 0 (by decide)
  have XrK:=zp true [11,13,37] [] 0 0 (by decide)
  have XrL:=zp false [5,39,63] [] 0 0 (by decide)
  have XrM:=zp true [13,35,59] [] 0 0 (by decide)
  have XrN:=zp false [57,63] [46] 0 1 (by decide)
  have XrO:=zp false [15,17,51] [] 0 0 (by decide)
  have XrP:=zp false [27,57,63] [] 0 0 (by decide)
  have XrQ:=zp false [5,15,33] [] 0 0 (by decide)
  have XrR:=zp true [7,11,13] [] 0 0 (by decide)
  have XrS:=zp false [17,18] [46] 0 1 (by decide)
  have XrT:=zp false [18,27,63] [] 0 0 (by decide)
  have XrU:=zp true [13,14,22] [] 0 0 (by decide)
  have XrV:=zp false [23,51] [46] 0 1 (by decide)
  have XrW:=zu 5 0 [7,21,37] (by decide)
  have XrX:=zp false [23,39,54] [] 0 0 (by decide)
  have XrY:=zp true [14,22,59] [] 0 0 (by decide)
  have XrZ:=zp false [15,18,51] [] 0 0 (by decide)
  have Xsa:=zu 21 0 [20,23,29] (by decide)
  have Xsb:=zp false [39,51,53] [] 0 0 (by decide)
  have Xsc:=zp false [3,23] [46] 0 1 (by decide)
  have Xsd:=zp false [3,27,51] [] 0 0 (by decide)
  have Xse:=zp false [17,23,53] [] 0 0 (by decide)
  have Xsf:=zp true [7,13,47] [] 0 0 (by decide)
  have Xsg:=zp false [17,27] [46] 0 1 (by decide)
  have Xsh:=zp false [5,27,39] [] 0 0 (by decide)
  have Xsi:=zp true [13,22,41] [] 0 0 (by decide)
  have Xsj:=zp false [30,63] [46] 0 1 (by decide)
  have Xsk:=zu 21 0 [20,29,5] (by decide)
  have Xsl:=zb 33 2 (by decide)
  have Xsm:=zp false [51,53,54] [] 0 0 (by decide)
  have Xsn:=zp false [5,6,27] [] 0 0 (by decide)
  have Xso:=zp false [5,53] [40] 1 0 (by decide)
  have Xsp:=zp false [5,18,63] [] 0 0 (by decide)
  have Xsq:=zp false [17,39,63] [] 0 0 (by decide)
  have Xsr:=zp true [7,22,59] [] 0 0 (by decide)
  have Xss:=zp false [17,63] [46] 0 1 (by decide)
  have Xst:=zp false [5,30,63] [] 0 0 (by decide)
  have Xsu:=zp true [13,26,59] [] 0 0 (by decide)
  have Xsv:=zp false [53,63] [40] 1 0 (by decide)
  have Xsw:=zp false [15,17,18] [] 0 0 (by decide)
  have Xsx:=zp false [27,51,63] [] 0 0 (by decide)
  have Xsy:=zp false [3,17,63] [] 0 0 (by decide)
  have Xsz:=zp false [17,18,51] [] 0 0 (by decide)
  have XsA:=zb 61 4 (by decide)
  have XsB:=zp false [9,53] [40] 1 0 (by decide)
  have XsC:=zp false [18,20,63] [] 0 0 (by decide)
  have XsD:=zp true [11,13,59] [] 0 0 (by decide)
  have XsE:=zp false [20,63] [40] 1 0 (by decide)
  have XsF:=zp false [5,51,63] [] 0 0 (by decide)
  have XsG:=zp false [23,33,63] [] 0 0 (by decide)
  have XsH:=zp true [13,37,47] [] 0 0 (by decide)
  have XsI:=zp false [3,5,17] [] 0 0 (by decide)
  have XsJ:=zu 20 1 [28,4,52] (by decide)
  have XsK:=zp false [30,53,63] [] 0 0 (by decide)
  have XsL:=zp false [3,18,63] [] 0 0 (by decide)
  have XsM:=zp true [7,11,22] [] 0 0 (by decide)
  have XsN:=zp true [13,22,35] [] 0 0 (by decide)
  have XsO:=zp false [23,63] [40] 1 0 (by decide)
  have XsP:=zp false [23,51,53] [] 0 0 (by decide)
  have XsQ:=zp true [22,37,41] [] 0 0 (by decide)
  have XsR:=zu 21 0 [20,23,5] (by decide)
  have XsS:=zp false [39,51,54] [] 0 0 (by decide)
  have XsT:=zp false [3,27] [46] 0 1 (by decide)
  have XsU:=zp false [5,17,27] [] 0 0 (by decide)
  have XsV:=zp false [17,23,63] [] 0 0 (by decide)
  have XsW:=zp true [7,13,59] [] 0 0 (by decide)
  have XsX:=zp false [17,51] [46] 0 1 (by decide)
  have XsY:=zp false [5,27,53] [] 0 0 (by decide)
  have XsZ:=zp true [13,22,47] [] 0 0 (by decide)
  have Xta:=zp false [33,53] [40] 1 0 (by decide)
  have Xtb:=zp false [23,53,63] [] 0 0 (by decide)
  have Xtc:=zp false [3,17,18] [] 0 0 (by decide)
  have Xtd:=zp false [15,20,63] [] 0 0 (by decide)
  have Xte:=zu 21 0 [20,29,53] (by decide)
  have Xtf:=zp false [51,53,63] [] 0 0 (by decide)
  have Xtg:=zp false [5,18] [40] 1 0 (by decide)
  have Xth:=zp false [3,51,63] [] 0 0 (by decide)
  have Xti:=zp false [5,6,39] [] 0 0 (by decide)
  have Xtj:=zp false [15,53,63] [] 0 0 (by decide)
  have Xtk:=zu 14 1 [15,12,6] (by decide)
  have Xtl:=zp false [17,51,63] [] 0 0 (by decide)
  have Xtm:=zp true [7,22,62] [] 0 0 (by decide)
  have Xtn:=zp false [18,23] [46] 0 1 (by decide)
  have Xto:=zp false [53,63] [46] 0 1 (by decide)
  have Xtp:=zp false [3,18,27] [] 0 0 (by decide)
  have Xtq:=zb 62 0 (by decide)
  have Xtr:=zp false [9,63] [40] 1 0 (by decide)
  have Xts:=zp false [18,27,51] [] 0 0 (by decide)
  have Xtt:=zp true [11,22,35] [] 0 0 (by decide)
  have Xtu:=zp false [20,63] [46] 0 1 (by decide)
  have Xtv:=zp false [23,39,51] [] 0 0 (by decide)
  have Xtw:=zp true [13,37,59] [] 0 0 (by decide)
  have Xtx:=zp false [15,17,63] [] 0 0 (by decide)
  have Xty:=zp false [33,39,63] [] 0 0 (by decide)
  have Xtz:=zp false [3,5] [46] 0 1 (by decide)
  have XtA:=zp false [5,15,63] [] 0 0 (by decide)
  have XtB:=zp true [7,13,22] [] 0 0 (by decide)
  have XtC:=zp false [5,23,63] [] 0 0 (by decide)
  have XtD:=zp false [18,53,63] [] 0 0 (by decide)
  have XtE:=zp true [13,22,37] [] 0 0 (by decide)
  have XtF:=zp false [23,63] [46] 0 1 (by decide)
  have XtG:=zp false [6,39,53] [] 0 0 (by decide)
  have XtH:=zp false [23,51,54] [] 0 0 (by decide)
  have XtI:=zp true [22,38,59] [] 0 0 (by decide)
  have XtJ:=zp false [3,5,63] [] 0 0 (by decide)
  have XtK:=zu 21 0 [20,17,29] (by decide)
  have XtL:=zp false [39,53,54] [] 0 0 (by decide)
  have XtM:=zp false [5,9] [40] 1 0 (by decide)
  have XtN:=zp false [3,27,63] [] 0 0 (by decide)
  have XtO:=zp false [5,17,39] [] 0 0 (by decide)
  have XtP:=zp false [17,27,51] [] 0 0 (by decide)
  have XtQ:=zp true [7,14,22] [] 0 0 (by decide)
  have XtR:=zp false [17,53] [40] 1 0 (by decide)
  have XtS:=zp true [13,22,55] [] 0 0 (by decide)
  have XtT:=zp false [33,63] [40] 1 0 (by decide)
  have XtU:=zp false [3,17,27] [] 0 0 (by decide)
  have XtV:=zp false [15,27,51] [] 0 0 (by decide)
  have XtW:=zu 21 0 [20,5,53] (by decide)
  have XtX:=zb 41 1 (by decide)
  have XtY:=zp false [53,57,63] [] 0 0 (by decide)
  have XtZ:=zp false [3,53,63] [] 0 0 (by decide)
  have Xub:=zl 13 0 [12,15,9,5,45] (by decide)
  have Xuc:=zu 3 0 [1,11,35] (by decide)
  have Xud:=zl 6 0 [7,4,2,14,22] (by decide)
  have Xue:=zl 9 0 [8,13,1,25,41] (by decide)
  have Xuj:=zu 5 1 [7,1,21] (by decide)
  have Xuk:=zl 8 0 [9,10,12,24,40] (by decide)
  have Xum:=zl 14 0 [15,12,10,30,46] (by decide)
  have Xun:=zu 6 1 [7,2,14] (by decide)
  have Xuo:=zu 9 1 [8,25,41] (by decide)
  have Xup:=zl 3 1 [2,1,11,19,35] (by decide)
  have Xur:=zs 5 (by decide)
  have Xus:=zu 7 1 [5,3,15] (by decide)
  have Xut:=zl 11 0 [10,9,15,3,27] (by decide)
  have Xux:=zu 14 1 [15,10,6] (by decide)
  have Xuy:=zl 3 0 [2,1,7,19,35] (by decide)
  have Xuz:=zu 6 1 [2,14,38] (by decide)
  have XuC:=zu 7 0 [5,23,39] (by decide)
  have XuD:=zl 5 0 [4,7,1,13,21] (by decide)
  have XuE:=zl 7 1 [6,5,3,15,39] (by decide)
  have XuF:=zl 11 0 [9,15,3,27,43] (by decide)
  have XuG:=zu 9 0 [11,13,1] (by decide)
  have XuI:=zl 14 1 [15,12,10,6,46] (by decide)
  have XuJ:=zu 3 1 [2,11,35] (by decide)
  have XuK:=zl 6 1 [7,4,14,22,38] (by decide)
  have XuL:=zl 9 1 [8,13,1,25,41] (by decide)
  have XuN:=zl 7 0 [6,3,15,23,39] (by decide)
  have XuQ:=zl 5 0 [7,1,13,21,37] (by decide)
  have XuR:=zl 7 1 [5,3,15,23,39] (by decide)
  have XuS:=zu 6 0 [7,2,14] (by decide)
  have XuT:=zu 9 0 [13,1,41] (by decide)
  have XuV:=zs 14 (by decide)
  have XuW:=zu 3 0 [1,19,35] (by decide)
  have XuX:=zl 6 0 [7,4,2,22,38] (by decide)
  have XuY:=zl 9 0 [11,13,1,25,41] (by decide)
  have Xva:=zu 7 0 [6,5,23] (by decide)
  have Xvd:=zu 7 1 [6,3,15] (by decide)
  have Xve:=zl 10 1 [11,8,14,2,26] (by decide)
  have Xvg:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Xvh:=zl 14 0 [15,12,6,30,46] (by decide)
  have Xvi:=zu 6 1 [7,2,38] (by decide)
  have Xvj:=zs 1 (by decide)
  have Xvk:=zu 7 0 [6,23,39] (by decide)
  have Xvm:=zu 5 0 [4,7,13] (by decide)
  have Xvn:=zl 11 0 [10,9,15,3,43] (by decide)
  have Xvo:=zl 5 1 [4,7,1,13,37] (by decide)
  have Xvp:=zu 9 0 [8,11,13] (by decide)
  have Xvs:=zu 14 1 [15,10,30] (by decide)
  have Xvt:=zl 3 0 [2,1,11,19,35] (by decide)
  have Xvu:=zl 9 1 [8,11,13,1,25] (by decide)
  have Xvw:=zu 7 0 [3,23,39] (by decide)
  have Xvx:=zl 5 0 [4,7,1,21,37] (by decide)
  have Xvy:=zl 7 1 [6,5,3,23,39] (by decide)
  have XvA:=zu 9 0 [11,13,25] (by decide)
  have XvD:=zl 6 1 [7,2,14,22,38] (by decide)
  have XvE:=zl 9 1 [11,13,1,25,41] (by decide)
  have XvG:=zl 7 0 [5,3,15,23,39] (by decide)
  have XvJ:=zu 5 1 [4,7,21] (by decide)
  have XvL:=zl 11 1 [10,9,15,3,43] (by decide)
  have XvM:=zs 3 (by decide)
  have XvN:=zu 9 0 [13,25,41] (by decide)
  have XvO:=zu 13 0 [12,9,29] (by decide)
  have XvQ:=zu 14 0 [10,6,30] (by decide)
  have XvR:=zu 6 1 [7,4,14] (by decide)
  have XvT:=zu 7 0 [6,5,39] (by decide)
  have XvV:=zs 11 (by decide)
  have XvX:=zu 5 1 [7,21,37] (by decide)
  have XvY:=zs 12 (by decide)
  have XvZ:=zl 14 0 [15,10,6,30,46] (by decide)
  have Xwa:=zl 3 0 [2,1,7,11,19] (by decide)
  have Xwb:=zu 6 1 [7,14,38] (by decide)
  have Xwc:=zu 9 1 [11,1,41] (by decide)
  have Xwe:=zu 7 0 [5,3,23] (by decide)
  have Xwg:=zu 5 0 [7,1,13] (by decide)
  have Xwh:=zl 11 0 [10,9,15,27,43] (by decide)
  have Xwi:=zl 5 1 [4,7,1,21,37] (by decide)
  have Xwj:=zu 9 0 [8,11,41] (by decide)
  have Xwm:=zu 14 1 [15,6,30] (by decide)
  have Xwn:=zl 6 1 [7,4,2,14,38] (by decide)
  have Xwq:=zl 7 0 [6,5,3,15,39] (by decide)
  have Xwr:=zl 1 1 [3,5,9,17,33] (by decide)
  have Xws:=zl 5 0 [4,7,13,21,37] (by decide)
  have Xwt:=zl 7 1 [6,5,15,23,39] (by decide)
  have Xwu:=zu 11 1 [10,9,3] (by decide)
  have Xww:=zs 6 (by decide)
  have Xwx:=zu 9 0 [11,13,41] (by decide)
  have Xwz:=zl 14 1 [15,12,6,30,46] (by decide)
  have XwA:=zu 3 1 [1,7,35] (by decide)
  have XwB:=zl 6 1 [4,2,14,22,38] (by decide)
  have XwC:=zs 10 (by decide)
  have XwE:=zu 7 1 [6,5,3] (by decide)
  have XwH:=zu 3 0 [2,7,11] (by decide)
  have XwI:=zu 6 0 [4,14,38] (by decide)
  have XwJ:=zl 9 0 [8,11,13,1,25] (by decide)
  have XwK:=zu 13 0 [12,5,29] (by decide)
  have XwM:=zl 14 0 [15,12,10,6,46] (by decide)
  have XwN:=zu 3 0 [7,11,35] (by decide)
  have XwO:=zu 6 1 [7,4,38] (by decide)
  have XwP:=zu 9 1 [8,11,41] (by decide)
  have XwR:=zu 7 0 [6,3,23] (by decide)
  have XwU:=zu 7 1 [6,15,23] (by decide)
  have XwV:=zu 5 1 [1,21,37] (by decide)
  have XwW:=zl 8 1 [9,10,12,24,40] (by decide)
  have XwY:=zl 14 0 [12,10,6,30,46] (by decide)
  have XwZ:=zl 3 0 [2,1,7,11,35] (by decide)
  have Xxa:=zu 6 1 [4,14,38] (by decide)
  have Xxe:=zu 5 0 [7,13,37] (by decide)
  have Xxf:=zl 11 0 [10,15,3,27,43] (by decide)
  have Xxh:=zu 9 0 [8,13,41] (by decide)
  have Xxj:=zu 14 1 [10,6,30] (by decide)
  have Xxk:=zu 3 1 [2,7,35] (by decide)
  have Xxl:=zl 6 1 [7,4,2,22,38] (by decide)
  have Xxm:=zl 9 1 [8,11,13,25,41] (by decide)
  have Xxo:=zl 7 0 [6,5,15,23,39] (by decide)
  have Xxp:=zs 2 (by decide)
  have Xxq:=zl 5 0 [4,1,13,21,37] (by decide)
  have Xxr:=zl 7 1 [6,3,15,23,39] (by decide)
  have Xxs:=zu 11 1 [10,15,3] (by decide)
  have Xxt:=zu 6 0 [7,4,14] (by decide)
  have Xxu:=zu 9 0 [11,25,41] (by decide)
  have Xxv:=zu 3 1 [1,11,35] (by decide)
  have Xxy:=zu 7 1 [6,5,15] (by decide)
  have XxA:=zu 5 1 [4,21,37] (by decide)
  have XxC:=zu 3 0 [1,7,11] (by decide)
  have XxD:=zu 6 0 [2,14,38] (by decide)
  have XxE:=zl 9 0 [8,11,13,25,41] (by decide)
  have XxF:=zu 13 0 [9,5,29] (by decide)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (zi 0 0 (by decide))
  have u65 := (zi 0 1 (by decide))
  have u94 := (R u30 (zs 29 (by decide)) 30)
  have u43 := (zi 42 0 (by decide))
  have u107 := (zi 42 1 (by decide))
  have u45 := (zi 44 0 (by decide))
  have u109 := (zi 44 1 (by decide))
  have u49 := (zi 48 0 (by decide))
  have u113 := (zi 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have Xak:=bk107.1.2.2.1.1
  have Xaq:=bk107.1.2.1.2.1.2
  have Xas:=bk107.2.1.1.2.1.2
  have Xaz:=bk109.1.2.2.2.2.1
  have XaF:=bk43.2.1.1.1.1
  have XaG:=bk109.1.1.2.1.1
  have XaK:=bk107.2.1.1.2.1.1
  have XaZ:=bk107.1.1.2.1.2.2
  have Xba:=bk109.1.2.2.2.1
  have Xbh:=bk107.1.2.2.1.2.1
  have Xbi:=bk109.1.1.2.2.1
  have Xbm:=bk43.1.2.1.1.2.1
  have Xbo:=bk107.1.2.1.2.2.2
  have Xbw:=bk43.2.1.2.1.2.2
  have XbD:=bk107.1.1.2.2.2.2
  have XbE:=bk109.2.1.1.1.1
  have XbL:=bk107.1.2.2.1.2.2
  have XbQ:=bk107.1.2.1.1.2.1
  have XbS:=bk107.1.2.1.2.2.1
  have Xca:=bk109.1.2.2.2.2.2
  have Xcg:=bk107.1.1.2.2.2.1
  have Xch:=bk109.1.2.2.1.2
  have XcQ:=bk65.1.1.1.1.2.1
  have XcR:=bk109.2.1.1.2.2.2
  have XcU:=bk65.2.1.2.1.2.2
  have XcV:=bk43.2.2.1.2.1.1
  have XcZ:=bk113.1.2.2.1.1
  have Xde:=bk65.1.1.2.2.2.1
  have Xdf:=bk109.1.2.1.2.2.1
  have Xdg:=bk107.1.1.1.1.1
  have Xdi:=bk65.2.1.1.1.2.2
  have Xdj:=bk107.2.2.1.1.2.1
  have Xdm:=bk65.2.2.1.2.1.1
  have Xdn:=bk113.1.2.2.1.2.2
  have Xdr:=bk109.2.2.2.2.2.1
  have Xds:=bk65.1.2.1.2.2.1
  have Xdu:=bk107.1.1.1.2.2.1
  have XdA:=bk113.2.1.2.1.2.2
  have XdB:=bk107.2.2.2.1.2.2
  have XdD:=bk113.2.2.1.2.1
  have XdF:=bk65.1.2.2.1.1
  have XdG:=bk109.2.1.2.2.2.2
  have XdK:=bk113.1.1.2.1.2.2
  have XdN:=bk113.2.1.1.2.2.2
  have XdP:=bk65.2.2.2.2.1.2
  have XdQ:=bk113.2.2.1.2.2.1
  have XdS:=bk65.1.1.1.2.1
  have XdT:=bk109.2.1.1.1.2
  have XdV:=bk65.2.1.2.1.1
  have XdW:=bk107.2.2.1.2.1.2
  have XdZ:=bk65.2.2.1.2.1.2
  have Xea:=bk113.1.2.2.1.2.1
  have Xeg:=bk109.1.2.1.2.1
  have Xeh:=bk107.1.1.1.1.2.1
  have Xem:=bk65.2.2.1.2.2.1
  have Xen:=bk113.2.1.1.1.1
  have Xes:=bk65.1.2.1.1.2.2
  have Xet:=bk45.2.2.1.1.2.1
  have Xex:=bk113.1.1.1.2.1
  have Xez:=bk113.2.1.2.1.2.1
  have XeA:=bk107.2.2.2.1.2.1
  have XeC:=bk113.2.2.1.1.2.2
  have XeE:=bk65.1.2.2.1.2.2
  have XeF:=bk109.2.1.2.2.1
  have XeJ:=bk113.1.2.1.1.1
  have XeM:=bk113.2.1.1.1.2.1
  have XeP:=bk113.2.1.2.2.2.2
  have XeQ:=bk65.1.1.2.1.2.1
  have XeR:=bk109.1.2.1.2.2.2
  have XeT:=bk65.2.1.2.1.2.1
  have XeU:=bk107.2.2.1.1.2.2
  have XeX:=bk65.2.2.1.1.2.1
  have XeY:=bk113.1.2.1.2.2.1
  have Xfc:=bk45.2.2.2.2.1.1
  have Xfd:=bk1.1.2.1.2.1.1
  have Xfe:=bk109.1.2.1.1.2
  have Xff:=bk107.1.1.1.1.2.2
  have Xfl:=bk65.2.2.1.2.2.2
  have Xfm:=bk113.1.2.2.2.2.2
  have Xfr:=bk65.1.2.2.1.2.1
  have Xfs:=bk45.2.2.1.1.2.2
  have Xfw:=bk113.1.1.1.2.2.1
  have Xfz:=bk113.2.1.2.1.1
  have XfA:=bk107.2.2.2.1.1
  have XfC:=bk113.2.2.1.1.2.1
  have XfE:=bk65.1.2.2.2.1.1
  have XfP:=bk113.2.1.2.2.2.1
  have XfQ:=bk65.1.1.2.1.2.2
  have XfR:=bk109.1.2.2.1.1
  have XfS:=bk107.1.1.1.2.1.1
  have XfU:=bk65.2.1.1.2.1.2
  have XfV:=bk107.2.2.1.2.1.1
  have XfX:=bk65.2.2.1.1.2.2
  have XfY:=bk113.1.2.2.2.2.1
  have Xgc:=bk109.2.2.2.2.2.2
  have Xgd:=bk65.1.2.1.2.1.2
  have Xge:=bk109.2.1.2.1.1
  have Xgf:=bk107.1.1.1.2.1.2
  have Xgk:=bk65.2.2.1.1.1
  have Xgl:=bk113.1.2.1.2.1
  have Xgm:=bk107.2.2.2.2.1.1
  have Xgq:=bk65.1.2.1.2.2.2
  have Xgr:=bk109.2.2.1.1.1
  have Xgv:=bk113.1.1.1.2.2.2
  have Xgy:=bk113.2.1.1.1.2.2
  have Xgz:=bk107.2.2.2.2.2.2
  have XgA:=bk65.2.2.2.2.2.2
  have XgB:=bk113.2.2.1.1.1
  have XgD:=bk65.1.2.1.1.2.1
  have XgE:=bk43.2.2.1.2.1.2
  have XgI:=bk49.1.2.2.1.2.2
  have XgJ:=bk113.2.2.2.1.2.1
  have Xhl:=bk113.1.1.2.2.2.1
  have Xhm:=bk109.1.1.2.2.2.1
  have Xhq:=bk113.1.2.1.2.2.2
  have Xhu:=bk45.2.2.2.1.2.1
  have Xhv:=bk1.1.2.2.2.1.2
  have Xhx:=bk49.2.1.1.1.1
  have XhB:=bk43.2.2.1.1.2.1
  have XhF:=bk43.2.1.2.2.1.2
  have XhG:=bk43.2.2.2.2.1.2
  have XhI:=bk49.1.1.1.2.1
  have XhM:=bk49.2.2.1.1.1
  have XhT:=bk113.2.2.2.1.2.2
  have XhV:=bk45.2.1.2.1.2.2
  have XhW:=bk65.1.2.2.2.1.2
  have Xik:=bk45.1.2.2.2.1
  have Xil:=bk43.2.2.2.2.2.1
  have Xip:=bk49.1.2.1.2.1
  have Xiy:=bk43.1.2.2.2.1.1
  have XiH:=bk45.1.1.2.2.2.2
  have XiM:=bk45.1.2.2.1.1
  have XiN:=bk1.2.1.2.2.1.2
  have XiO:=bk113.1.1.1.1.2.2
  have XiR:=bk49.1.2.2.2.2.1
  have XiT:=bk113.2.2.2.1.1
  have XiW:=bk49.2.1.1.2.2.2
  have XiZ:=bk43.1.2.1.2.2.2
  have Xji:=bk43.2.1.2.2.1.1
  have Xjp:=bk45.1.2.1.2.1
  have Xjq:=bk107.2.2.2.2.2.1
  have Xjr:=bk65.2.1.2.2.2.1
  have Xjs:=bk113.1.1.2.1.2.1
  have Xjv:=bk113.1.2.1.1.2.2
  have XjF:=bk45.2.1.2.2.2.2
  have XjG:=bk45.2.2.2.2.2.2
  have XjH:=bk1.1.2.2.2.2.1
  have XjR:=bk43.2.1.1.2.2.2
  have XjS:=bk43.2.2.2.1.2.1
  have XjT:=bk49.1.1.1.2.2.1
  have XjW:=bk49.1.2.1.2.2.2
  have XjY:=bk49.2.1.2.2.2.2
  have Xka:=bk107.1.2.1.1.2.2
  have Xki:=bk113.2.2.2.2.1.1
  have Xkk:=bk45.2.1.2.1.2.1
  have Xkl:=bk65.1.2.2.2.2.1
  have Xkm:=bk113.2.1.1.2.2.1
  have Xkr:=bk107.2.1.1.1.2.1
  have Xkz:=bk45.2.1.1.1.1
  have XkE:=bk107.1.1.2.2.1.2
  have XkI:=bk43.1.2.2.1.2.1
  have XkT:=bk45.1.2.1.1.2.1
  have XkX:=bk45.1.2.2.1.2.1
  have XkY:=bk1.2.1.2.2.2.1
  have XkZ:=bk113.1.1.1.1.2.1
  have Xlc:=bk49.1.2.1.1.2.2
  have Xle:=bk113.2.2.1.2.2.2
  have Xlj:=bk107.1.2.1.1.1
  have Xlk:=bk49.2.1.1.2.1
  have Xlp:=bk43.1.2.1.2.2.1
  have Xly:=bk43.2.1.2.1.1
  have XlF:=bk45.2.1.1.2.2.2
  have XlG:=bk107.2.2.1.2.2.1
  have XlI:=bk113.1.1.2.1.1
  have XlL:=bk113.1.2.1.1.2.1
  have XlQ:=bk43.1.2.1.2.1.1
  have XlV:=bk49.2.2.2.1.1
  have XlW:=bk45.2.1.2.2.1
  have XlX:=bk45.2.2.2.2.2.1
  have XlY:=bk1.1.2.2.2.2.2
  have Xma:=bk113.2.1.2.2.1
  have Xmk:=bk43.2.1.1.2.2.1
  have Xml:=bk43.2.2.2.1.1
  have Xmm:=bk49.1.1.2.1.2.1
  have Xmn:=bk49.1.2.2.1.1
  have Xmo:=bk49.2.2.1.2.2.1
  have Xmq:=bk107.1.2.1.2.1.1
  have Xmu:=bk43.1.1.2.1.2.2
  have Xmx:=bk43.1.2.2.2.1.2
  have Xmz:=bk45.2.1.2.1.1
  have XmA:=bk65.1.2.2.2.2.2
  have XmC:=bk113.2.1.1.2.1
  have XmP:=bk45.1.2.2.1.2.2
  have XmQ:=bk107.2.2.2.2.1.2
  have XmT:=bk49.1.2.2.1.2.1
  have XmV:=bk107.1.1.2.2.1.1
  have XmW:=bk49.2.1.2.1.2.1
  have XmZ:=bk43.2.1.1.1.2.2
  have Xnn:=bk45.1.2.1.1.1
  have Xns:=bk45.1.2.1.2.2.2
  have Xnt:=bk107.2.2.1.2.2.2
  have Xnu:=bk65.2.1.2.2.1.1
  have XnE:=bk49.2.1.1.1.2.2
  have XnJ:=bk43.2.1.1.2.1.2
  have XnM:=bk43.2.2.1.1.2.2
  have XnU:=bk43.2.1.2.2.2.1
  have XnX:=bk109.1.1.2.1.2
  have Xog:=bk49.2.2.1.1.2.2
  have Xoi:=bk43.1.2.1.2.1.2
  have Xon:=bk113.1.2.2.2.1
  have Xou:=bk45.2.1.2.2.2.1
  have Xov:=bk1.2.1.1.1.1
  have XoA:=bk107.2.1.1.1.2.2
  have XoG:=bk43.2.2.1.1.1
  have XoH:=bk43.2.2.2.2.2.2
  have XoJ:=bk49.1.1.2.2.2.2
  have XoM:=bk49.1.2.1.2.2.1
  have XoN:=bk49.2.2.1.2.1
  have XoU:=bk113.2.2.2.2.1.2
  have XoW:=bk45.2.2.1.2.1
  have XoX:=bk65.2.1.1.1.1
  have Xpd:=bk45.1.1.2.2.1
  have Xph:=bk45.2.1.1.1.2.2
  have Xpi:=bk1.2.1.2.2.1.1
  have Xpl:=bk49.1.2.2.2.2.2
  have Xpq:=bk49.2.1.2.1.1
  have Xpu:=bk43.2.1.1.1.2.1
  have XpD:=bk43.2.1.2.1.2.1
  have XpK:=bk45.1.2.1.2.2.1
  have XpL:=bk65.2.1.2.2.1.2
  have XpM:=bk113.1.1.2.2.1
  have XpS:=bk45.2.2.1.1.1
  have XpT:=bk45.2.2.2.1.2.2
  have XpW:=bk49.2.1.1.1.2.1
  have Xqj:=bk43.2.1.2.2.2.2
  have Xql:=bk49.1.1.1.1.2.2
  have Xqn:=bk109.1.1.2.2.2.2
  have Xqs:=bk113.1.1.2.2.2.2
  by_cases h22 : (∃ i, (z i).2.val=21 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0)
  · have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
    have u86 := (R u22 (zs 21 (by decide)) 22)
    have u32 := (R u62 (R u30 (R u22 (zu 29 0 [31,21,61] (by decide)) 22) 30) 62)
    have u26 := (R u62 (R u30 (R u22 (zu 29 0 [25,21,61] (by decide)) 22) 30) 62)
    have u14 := (R u62 (R u30 (R u22 (zu 29 0 [21,13,61] (by decide)) 22) 30) 62)
    have u81 := (R (R (R (R Xqu u14 14) u23 23) u78 78) u87 87)
    have u33 := (R (R (R (R Xqv u14 14) u23 23) u78 78) u87 87)
    have u97 := (R (R (R (R Xqw u14 14) u23 23) u78 78) u87 87)
    have u20 := (R (R (R (R (R Xqx u14 14) u23 23) u78 78) u84 84) u87 87)
    have u90 := (R (R (R (R (R Xqy u14 14) u23 23) u26 26) u78 78) u87 87)
    have u96 := (R (R (R (R (R Xqz u14 14) u23 23) u32 32) u78 78) u87 87)
    have good : Claims4 f s10111 := ⟨⟨⟨⟨⟨XcQ,XcR,(R (R XqA u64 64) u128 128),XcQ⟩,⟨(R u90 XcS 90),XcT,(R (R XqB u16 16) u92 92),(R u90 XcS 90)⟩,⟨(R u30 (R u22 XgU 22) 30),XqC,(R u30 (R u22 XgU 22) 30),(R u30 (R u22 XgU 22) 30)⟩,⟨Xaa,(R XqD u92 92),Xaa,Xaa⟩⟩,⟨⟨XcU,(R u45 XcV 45),(zp false [5,17,53] [] 0 0 (by decide)),XcU⟩,⟨(R u109 (R u93 XcW 93) 109),XcX,(R XqE u92 92),(R u109 (R u93 XcW 93) 109)⟩,⟨(R u90 Xab 90),(R (R XqF u23 23) u87 87),(R u90 Xab 90),(R u90 Xab 90)⟩,⟨(R Xac u104 104),(zp false [17,53] [46] 0 1 (by decide)),(R Xac u104 104),(R Xac u104 104)⟩⟩,⟨⟨(R XcY u84 84),XcZ,(R (R (R XqG u64 64) u92 92) u128 128),(R XcY u84 84)⟩,⟨(R (R (R Xci u81 81) u84 84) u86 86),Xda,(zp false [20,30,53] [] 0 0 (by decide)),(R (R (R Xci u81 81) u84 84) u86 86)⟩,⟨(R u93 XgV 93),(R (R (R (R XqH u14 14) u23 23) u78 78) u87 87),(R u93 XgV 93),(R u93 XgV 93)⟩,⟨Xad,(R (R (R XqI u64 64) u104 104) u128 128),Xad,Xad⟩⟩,⟨⟨Xdb,(R u20 Xdc 20),(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),Xdb⟩,⟨(R u20 Xcj 20),(R (R (R Xdd u92 92) u108 108) u128 128),(R XqJ u92 92),(R u20 Xcj 20)⟩,⟨(R u96 (R u93 Xae 93) 96),(zp true [35,38,55] [] 0 0 (by decide)),(R u96 (R u93 Xae 93) 96),(R u96 (R u93 Xae 93) 96)⟩,⟨XgW,XqK,XgW,XgW⟩⟩⟩,⟨⟨⟨Xde,Xdf,(R (R XqL u64 64) u128 128),Xde⟩,⟨Xdg,(R (R Xdh u86 86) u126 126),(R (R (R XqM u16 16) u64 64) u128 128),Xdg⟩,⟨(R u30 (R u22 XgX 22) 30),XqN,(R u30 (R u22 XgX 22) 30),(R u30 (R u22 XgX 22) 30)⟩,⟨(R (R Xaf u104 104) u108 108),XqO,(R (R Xaf u104 104) u108 108),(R (R Xaf u104 104) u108 108)⟩⟩,⟨⟨Xdi,(R u109 Xdj 109),(zp false [5,20,30] [] 0 0 (by decide)),Xdi⟩,⟨Xdk,Xdl,(R (R (zp false [17,53,63] [] 0 0 (by decide)) u64 64) u128 128),Xdk⟩,⟨(R (R (R u90 Xag 90) u92 92) u94 94),(R (R XqP u14 14) u78 78),(R (R (R u90 Xag 90) u92 92) u94 94),(R (R (R u90 Xag 90) u92 92) u94 94)⟩,⟨Xah,(R XqQ u92 92),Xah,Xah⟩⟩,⟨⟨Xdm,Xdn,(R (R XqR u64 64) u128 128),Xdm⟩,⟨(R (R Xck u81 81) u87 87),(R u90 Xdo 90),(R (R (zp false [20,57,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R Xck u81 81) u87 87)⟩,⟨(R u93 XgY 93),(R (R (zp true [13,35,55] [] 0 0 (by decide)) u14 14) u78 78),(R u93 XgY 93),(R u93 XgY 93)⟩,⟨Xai,(R (R XqS u64 64) u128 128),Xai,Xai⟩⟩,⟨⟨Xdp,(R Xdq u84 84),(R (R XqT u16 16) u92 92),Xdp⟩,⟨(R u20 Xcl 20),Xdr,(R (R (R XqU u64 64) u92 92) u128 128),(R u20 Xcl 20)⟩,⟨(R (R u96 (R (R Xaj u92 92) u94 94) 96) u128 128),(zp true [37,47,55] [] 0 0 (by decide)),(R (R u96 (R (R Xaj u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Xaj u92 92) u94 94) 96) u128 128)⟩,⟨Xak,XqV,Xak,Xak⟩⟩⟩,⟨⟨⟨Xds,(R u109 Xdt 109),(R (R XqW u64 64) u128 128),Xds⟩,⟨Xdu,(R (R Xdv u86 86) u126 126),(R (R XqX u64 64) u128 128),Xdu⟩,⟨Xal,XqY,Xal,Xal⟩,⟨Xam,(R (R (R XqZ u16 16) u64 64) u128 128),Xam,Xam⟩⟩,⟨⟨(R u20 Xdw 20),(R (R (R Xdx u104 104) u108 108) u128 128),(zp false [5,23,33] [] 0 0 (by decide)),(R u20 Xdw 20)⟩,⟨(R u96 Xcm 96),Xdy,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),(R u96 Xcm 96)⟩,⟨(R Xan u92 92),(zp true [11,26,37] [] 0 0 (by decide)),(R Xan u92 92),(R Xan u92 92)⟩,⟨(R Xao u104 104),(R Xra u92 92),(R Xao u104 104),(R Xao u104 104)⟩⟩,⟨⟨Xdz,XdA,(R (R Xrb u64 64) u128 128),Xdz⟩,⟨(R u20 Xcn 20),XdB,(R Xrc u104 104),(R u20 Xcn 20)⟩,⟨(R (R u93 Xap 93) u94 94),(R (R Xrd u14 14) u78 78),(R (R u93 Xap 93) u94 94),(R (R u93 Xap 93) u94 94)⟩,⟨(R u109 Xaq 109),(R Xre u92 92),(R u109 Xaq 109),(R u109 Xaq 109)⟩⟩,⟨⟨XdC,XdD,(R (R Xrf u16 16) u92 92),XdC⟩,⟨(R u22 Xrg 22),(R u62 (R u30 XdE 30) 62),(R (R Xrh u64 64) u128 128),(R u22 Xrg 22)⟩,⟨Xar,Xri,Xar,Xar⟩,⟨Xas,(zp false [3,20,51] [] 0 0 (by decide)),Xas,Xas⟩⟩⟩,⟨⟨⟨XdF,XdG,(zp false [5,17,18] [] 0 0 (by decide)),XdF⟩,⟨(R (R XdH u92 92) u108 108),(R XdI u87 87),(R (R (zp false [17,20,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R XdH u92 92) u108 108)⟩,⟨(R u93 (R u90 Xat 90) 93),(R (R Xrj u14 14) u78 78),(R u93 (R u90 Xat 90) 93),(R u93 (R u90 Xat 90) 93)⟩,⟨XgZ,Xrk,XgZ,XgZ⟩⟩,⟨⟨(R XdJ u84 84),XdK,(R Xrl u92 92),(R XdJ u84 84)⟩,⟨(R u96 Xco 96),(R (R XdL u104 104) u128 128),(R (R Xrm u64 64) u128 128),(R u96 Xco 96)⟩,⟨(R Xau u92 92),(R (R (R (R Xrn u14 14) u23 23) u78 78) u87 87),(R Xau u92 92),(R Xau u92 92)⟩,⟨Xav,(R Xro u92 92),Xav,Xav⟩⟩,⟨⟨(R (R XdM u78 78) u86 86),XdN,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R (R XdM u78 78) u86 86)⟩,⟨(R u20 Xcp 20),XdO,Xrp,(R u20 Xcp 20)⟩,⟨Xaw,(zp true [35,37,38] [] 0 0 (by decide)),Xaw,Xaw⟩,⟨(R Xax u108 108),(R (R Xrq u64 64) u128 128),(R Xax u108 108),(R Xax u108 108)⟩⟩,⟨⟨XdP,XdQ,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),XdP⟩,⟨(R u22 Xrr 22),(R XdR u128 128),(R (R (R Xrs u64 64) u104 104) u128 128),(R u22 Xrr 22)⟩,⟨(R Xay u97 97),(zp false [5,17] [40] 1 0 (by decide)),(R Xay u97 97),(R Xay u97 97)⟩,⟨Xaz,(R (R Xrt u64 64) u128 128),Xaz,Xaz⟩⟩⟩⟩,⟨⟨⟨⟨XdS,XdT,(zp false [5,6,20] [] 0 0 (by decide)),XdS⟩,⟨(R u90 XdU 90),(R u22 (zu 53 0 [55,37,21] (by decide)) 22),(R (R (R (R Xru u16 16) u64 64) u104 104) u128 128),(R u90 XdU 90)⟩,⟨(R u30 (R u22 Xha 22) 30),Xrv,(R u30 (R u22 Xha 22) 30),(R u30 (R u22 Xha 22) 30)⟩,⟨(R (R XaA u104 104) u108 108),Xrw,(R (R XaA u104 104) u108 108),(R (R XaA u104 104) u108 108)⟩⟩,⟨⟨XdV,(R u109 XdW 109),(R (R Xrx u64 64) u128 128),XdV⟩,⟨(R u109 (R u93 XdX 93) 109),XdY,(R (R (R Xry u64 64) u92 92) u128 128),(R u109 (R u93 XdX 93) 109)⟩,⟨(R u90 XaB 90),(R (R Xrz u23 23) u87 87),(R u90 XaB 90),(R u90 XaB 90)⟩,⟨(R XaC u104 104),(R (R XrA u64 64) u128 128),(R XaC u104 104),(R XaC u104 104)⟩⟩,⟨⟨XdZ,Xea,(zp false [5,30,53] [] 0 0 (by decide)),XdZ⟩,⟨(R (R (R Xcq u81 81) u84 84) u87 87),Xeb,(R (R (zp false [20,33,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R (R Xcq u81 81) u84 84) u87 87)⟩,⟨(R u93 Xhb 93),(R (R XrB u14 14) u78 78),(R u93 Xhb 93),(R u93 Xhb 93)⟩,⟨XaD,XrC,XaD,XaD⟩⟩,⟨⟨(R Xec u87 87),Xed,(R (R (R XrD u64 64) u92 92) u128 128),(R Xec u87 87)⟩,⟨(R u20 Xcr 20),(R (R (R Xee u92 92) u108 108) u128 128),(R (R (R XrE u64 64) u92 92) u128 128),(R u20 Xcr 20)⟩,⟨(R u96 XaE 96),XrF,(R u96 XaE 96),(R u96 XaE 96)⟩,⟨XaF,(zp false [3,17,53] [] 0 0 (by decide)),XaF,XaF⟩⟩⟩,⟨⟨⟨(R (R (R u65 Xef 65) u81 81) u97 97),Xeg,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),(R (R (R u65 Xef 65) u81 81) u97 97)⟩,⟨Xeh,(R (zl 53 1 [52,55,49,37,21] (by decide)) u86 86),(R XrG u92 92),Xeh⟩,⟨(R u30 (R u22 Xhc 22) 30),XrH,(R u30 (R u22 Xhc 22) 30),(R u30 (R u22 Xhc 22) 30)⟩,⟨XaG,(R (R XrI u64 64) u128 128),XaG,XaG⟩⟩,⟨⟨Xei,Xej,(R (zp false [5,20,39] [] 0 0 (by decide)) u104 104),Xei⟩,⟨Xek,Xel,(R (R XrJ u64 64) u128 128),Xek⟩,⟨(R (R (R u90 XaH 90) u92 92) u94 94),(R (R XrK u14 14) u78 78),(R (R (R u90 XaH 90) u92 92) u94 94),(R (R (R u90 XaH 90) u92 92) u94 94)⟩,⟨(R XaI u104 104),(zp false [20,53] [40] 1 0 (by decide)),(R XaI u104 104),(R XaI u104 104)⟩⟩,⟨⟨Xem,Xen,(R (R (R XrL u64 64) u104 104) u128 128),Xem⟩,⟨(R u20 Xcs 20),(R u90 Xeo 90),(zp false [23,33,53] [] 0 0 (by decide)),(R u20 Xcs 20)⟩,⟨(R u93 Xhd 93),(R (R XrM u14 14) u78 78),(R u93 Xhd 93),(R u93 Xhd 93)⟩,⟨Xhe,(R (R XrN u64 64) u128 128),Xhe,Xhe⟩⟩,⟨⟨Xep,(R Xeq u84 84),(R XrO u16 16),Xep⟩,⟨(R u20 Xct 20),(R u109 (R u93 Xer 93) 109),(R (R (R XrP u64 64) u92 92) u128 128),(R u20 Xct 20)⟩,⟨(R (R u96 (R (R XaJ u92 92) u94 94) 96) u128 128),(zp true [38,47,55] [] 0 0 (by decide)),(R (R u96 (R (R XaJ u92 92) u94 94) 96) u128 128),(R (R u96 (R (R XaJ u92 92) u94 94) 96) u128 128)⟩,⟨XaK,(zp false [3,18,53] [] 0 0 (by decide)),XaK,XaK⟩⟩⟩,⟨⟨⟨Xes,Xet,(R XrQ u16 16),Xes⟩,⟨Xeu,Xev,(zp false [17,20,23] [] 0 0 (by decide)),Xeu⟩,⟨(R u96 XaL 96),(R (R XrR u14 14) u78 78),(R u96 XaL 96),(R u96 XaL 96)⟩,⟨XaM,XrS,XaM,XaM⟩⟩,⟨⟨Xew,Xex,(zp false [5,23,53] [] 0 0 (by decide)),Xew⟩,⟨(R u96 Xcu 96),Xey,(R (R (R XrT u64 64) u92 92) u128 128),(R u96 Xcu 96)⟩,⟨(R XaN u92 92),(R (R (R (R XrU u14 14) u23 23) u78 78) u87 87),(R XaN u92 92),(R XaN u92 92)⟩,⟨(R XaO u104 104),XrV,(R XaO u104 104),(R XaO u104 104)⟩⟩,⟨⟨(R u22 XrW 22),Xez,(R (R (zp false [5,57,63] [] 0 0 (by decide)) u64 64) u128 128),(R u22 XrW 22)⟩,⟨(R u20 Xcv 20),XeA,(R XrX u104 104),(R u20 Xcv 20)⟩,⟨(R (R u93 XaP 93) u94 94),(R (R XrY u23 23) u87 87),(R (R u93 XaP 93) u94 94),(R (R u93 XaP 93) u94 94)⟩,⟨XaQ,(zp false [3,5,51] [] 0 0 (by decide)),XaQ,XaQ⟩⟩,⟨⟨XeB,XeC,(R XrZ u16 16),XeB⟩,⟨(R u30 (R u22 Xsa 22) 30),(R (R u62 XeD 62) u64 64),(R Xsb u104 104),(R u30 (R u22 Xsa 22) 30)⟩,⟨(R XaR u97 97),Xsc,(R XaR u97 97),(R XaR u97 97)⟩,⟨(R (R u107 XaS 107) u108 108),(R Xsd u92 92),(R (R u107 XaS 107) u108 108),(R (R u107 XaS 107) u108 108)⟩⟩⟩,⟨⟨⟨XeE,XeF,(zp false [5,17,20] [] 0 0 (by decide)),XeE⟩,⟨(R (R XeG u92 92) u108 108),XeH,Xse,(R (R XeG u92 92) u108 108)⟩,⟨(R u93 (R u90 XaT 90) 93),(R (R Xsf u14 14) u78 78),(R u93 (R u90 XaT 90) 93),(R u93 (R u90 XaT 90) 93)⟩,⟨XaU,(R Xsg u92 92),XaU,XaU⟩⟩,⟨⟨XeI,XeJ,(R (R Xsh u92 92) u104 104),XeI⟩,⟨(R u96 Xcw 96),(R (R XeK u104 104) u128 128),(zp false [20,23,53] [] 0 0 (by decide)),(R u96 Xcw 96)⟩,⟨(R u20 XaV 20),(R (R (R (R Xsi u14 14) u23 23) u78 78) u87 87),(R u20 XaV 20),(R u20 XaV 20)⟩,⟨XaW,(R (R Xsj u64 64) u128 128),XaW,XaW⟩⟩,⟨⟨(R (R XeL u78 78) u86 86),XeM,(R (R (zp false [9,20,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R XeL u78 78) u86 86)⟩,⟨(R u20 Xcx 20),XeN,(zp false [23,53,57] [] 0 0 (by decide)),(R u20 Xcx 20)⟩,⟨XaX,(zp true [35,37,47] [] 0 0 (by decide)),XaX,XaX⟩,⟨(R XaY u108 108),(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),(R XaY u108 108),(R XaY u108 108)⟩⟩,⟨⟨XeO,XeP,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),XeO⟩,⟨(R u30 (R u22 Xsk 22) 30),Xsl,Xsm,(R u30 (R u22 Xsk 22) 30)⟩,⟨XaZ,(zp false [5,17] [46] 0 1 (by decide)),XaZ,XaZ⟩,⟨Xba,(zp false [3,51,53] [] 0 0 (by decide)),Xba,Xba⟩⟩⟩⟩,⟨⟨⟨⟨XeQ,XeR,(R Xsn u92 92),XeQ⟩,⟨(R XeS u78 78),(zu 53 1 [52,55,37] (by decide)),(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),(R XeS u78 78)⟩,⟨(R u30 (R u22 Xhf 22) 30),Xcy,(R u30 (R u22 Xhf 22) 30),(R u30 (R u22 Xhf 22) 30)⟩,⟨(R (R Xbb u104 104) u108 108),Xso,(R (R Xbb u104 104) u108 108),(R (R Xbb u104 104) u108 108)⟩⟩,⟨⟨XeT,(R u109 XeU 109),(R (R Xsp u64 64) u128 128),XeT⟩,⟨(R u109 (R u93 XeV 93) 109),XeW,(R (R (R Xsq u64 64) u104 104) u128 128),(R u109 (R u93 XeV 93) 109)⟩,⟨(R (R (R u90 Xbc 90) u92 92) u94 94),(R (R Xsr u23 23) u87 87),(R (R (R u90 Xbc 90) u92 92) u94 94),(R (R (R u90 Xbc 90) u92 92) u94 94)⟩,⟨(R Xbd u104 104),(R (R Xss u64 64) u128 128),(R Xbd u104 104),(R Xbd u104 104)⟩⟩,⟨⟨XeX,XeY,(R (R Xst u64 64) u128 128),XeX⟩,⟨(R (R (R Xcz u81 81) u84 84) u87 87),(R u90 XeZ 90),(R (R (zp false [20,51,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R (R Xcz u81 81) u84 84) u87 87)⟩,⟨(R u93 Xbe 93),(R (R Xsu u14 14) u78 78),(R u93 Xbe 93),(R u93 Xbe 93)⟩,⟨Xbf,(R (R Xsv u64 64) u128 128),Xbf,Xbf⟩⟩,⟨⟨Xfa,Xfb,(R Xsw u16 16),Xfa⟩,⟨(R u20 XcA 20),(R u62 Xfc 62),(R (R (R Xsx u64 64) u92 92) u128 128),(R u20 XcA 20)⟩,⟨(R u93 Xbg 93),(zp true [37,38,47] [] 0 0 (by decide)),(R u93 Xbg 93),(R u93 Xbg 93)⟩,⟨Xbh,(R (R Xsy u64 64) u128 128),Xbh,Xbh⟩⟩⟩,⟨⟨⟨Xfd,Xfe,(zp false [5,9,23] [] 0 0 (by decide)),Xfd⟩,⟨Xff,(R (R Xfg u86 86) u126 126),Xsz,Xff⟩,⟨(R u22 Xhg 22),XsA,(R u22 Xhg 22),(R u22 Xhg 22)⟩,⟨Xbi,XsB,Xbi,Xbi⟩⟩,⟨⟨(R u20 Xfh 20),(R (R Xfi u16 16) u64 64),(zp false [5,20,53] [] 0 0 (by decide)),(R u20 Xfh 20)⟩,⟨Xfj,Xfk,(R (R XsC u64 64) u128 128),Xfj⟩,⟨Xbj,(R (R XsD u14 14) u78 78),Xbj,Xbj⟩,⟨Xbk,(R (R XsE u64 64) u128 128),Xbk,Xbk⟩⟩,⟨⟨Xfl,Xfm,(R (R XsF u64 64) u128 128),Xfl⟩,⟨(R u20 XcB 20),(R Xfn u126 126),(R (R XsG u64 64) u128 128),(R u20 XcB 20)⟩,⟨(R (R u93 Xbl 93) u94 94),(R (R XsH u14 14) u78 78),(R (R u93 Xbl 93) u94 94),(R (R u93 Xbl 93) u94 94)⟩,⟨(R u45 Xbm 45),XsI,(R u45 Xbm 45),(R u45 Xbm 45)⟩⟩,⟨⟨Xfo,(R Xfp u84 84),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Xfo⟩,⟨(R u93 XsJ 93),(R u109 (R u93 Xfq 93) 109),(R (R XsK u64 64) u128 128),(R u93 XsJ 93)⟩,⟨(R (R u96 (R (R Xbn u92 92) u94 94) 96) u128 128),(zp false [3,5] [40] 1 0 (by decide)),(R (R u96 (R (R Xbn u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Xbn u92 92) u94 94) 96) u128 128)⟩,⟨Xbo,(R (R XsL u64 64) u128 128),Xbo,Xbo⟩⟩⟩,⟨⟨⟨Xfr,(R u62 Xfs 62),(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),Xfr⟩,⟨Xft,Xfu,(R (zp false [17,20,39] [] 0 0 (by decide)) u104 104),Xft⟩,⟨(R (R (R Xbp u84 84) u86 86) u87 87),(R (R XsM u23 23) u87 87),(R (R (R Xbp u84 84) u86 86) u87 87),(R (R (R Xbp u84 84) u86 86) u87 87)⟩,⟨Xbq,(zp false [17,20] [40] 1 0 (by decide)),Xbq,Xbq⟩⟩,⟨⟨Xfv,Xfw,(zp false [5,23,57] [] 0 0 (by decide)),Xfv⟩,⟨(R u96 XcC 96),(R (R Xfx u104 104) u128 128),(R (R (zp false [18,51,63] [] 0 0 (by decide)) u64 64) u128 128),(R u96 XcC 96)⟩,⟨(R Xbr u92 92),(R (R (R (R XsN u14 14) u23 23) u78 78) u87 87),(R Xbr u92 92),(R Xbr u92 92)⟩,⟨Xbs,(R (R XsO u64 64) u128 128),Xbs,Xbs⟩⟩,⟨⟨Xfy,Xfz,(R (zp false [6,20,39] [] 0 0 (by decide)) u104 104),Xfy⟩,⟨(R u20 XcD 20),XfA,XsP,(R u20 XcD 20)⟩,⟨(R (R u93 Xbt 93) u94 94),(R (R XsQ u23 23) u87 87),(R (R u93 Xbt 93) u94 94),(R (R u93 Xbt 93) u94 94)⟩,⟨Xbu,(zp false [3,5,53] [] 0 0 (by decide)),Xbu,Xbu⟩⟩,⟨⟨XfB,XfC,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),XfB⟩,⟨(R u22 XsR 22),(R XfD u64 64),(R XsS u104 104),(R u22 XsR 22)⟩,⟨(R Xbv u97 97),(R XsT u92 92),(R Xbv u97 97),(R Xbv u97 97)⟩,⟨Xbw,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),Xbw,Xbw⟩⟩⟩,⟨⟨⟨XfE,(R (R XfF u78 78) u126 126),(R XsU u92 92),XfE⟩,⟨(R (R XfG u92 92) u108 108),XfH,(R (R XsV u64 64) u128 128),(R (R XfG u92 92) u108 108)⟩,⟨(R u90 Xbx 90),(R (R XsW u14 14) u78 78),(R u90 Xbx 90),(R u90 Xbx 90)⟩,⟨Xby,XsX,Xby,Xby⟩⟩,⟨⟨(R XfI u84 84),(R u113 (R (R XfJ u81 81) u97 97) 113),(R XsY u92 92),(R XfI u84 84)⟩,⟨(R XcE u78 78),(R (R XfK u104 104) u128 128),(R (R (zp false [20,23,63] [] 0 0 (by decide)) u64 64) u128 128),(R XcE u78 78)⟩,⟨(R u20 Xbz 20),(R (R (R (R XsZ u14 14) u23 23) u78 78) u87 87),(R u20 Xbz 20),(R u20 Xbz 20)⟩,⟨XbA,Xta,XbA,XbA⟩⟩,⟨⟨(R (R XfL u78 78) u86 86),(R u20 XfM 20),(zp false [9,23,53] [] 0 0 (by decide)),(R (R XfL u78 78) u86 86)⟩,⟨(R u20 XcF 20),(R (R (R XfN u92 92) u108 108) u128 128),(R (R Xtb u64 64) u128 128),(R u20 XcF 20)⟩,⟨(R u96 (R u93 XbB 93) 96),(zp true [35,37,55] [] 0 0 (by decide)),(R u96 (R u93 XbB 93) 96),(R u96 (R u93 XbB 93) 96)⟩,⟨(R XbC u108 108),Xtc,(R XbC u108 108),(R XbC u108 108)⟩⟩,⟨⟨(R u90 XfO 90),XfP,(R (R (R Xtd u16 16) u64 64) u128 128),(R u90 XfO 90)⟩,⟨(R u30 (R u22 Xte 22) 30),(zb 39 2 (by decide)),(R (R Xtf u64 64) u128 128),(R u30 (R u22 Xte 22) 30)⟩,⟨XbD,Xtg,XbD,XbD⟩,⟨XbE,(R (R Xth u64 64) u128 128),XbE,XbE⟩⟩⟩⟩,⟨⟨⟨⟨XfQ,XfR,(R Xti u104 104),XfQ⟩,⟨XfS,XfT,(R (R (R Xtj u16 16) u64 64) u128 128),XfS⟩,⟨(R u22 Xhh 22),XcG,(R u22 Xhh 22),(R u22 Xhh 22)⟩,⟨(R XbF u108 108),(zp false [5,53] [46] 0 1 (by decide)),(R XbF u108 108),(R XbF u108 108)⟩⟩,⟨⟨XfU,(R u109 XfV 109),(zp false [5,20,23] [] 0 0 (by decide)),XfU⟩,⟨Xtk,XfW,(R (R Xtl u64 64) u128 128),Xtk⟩,⟨(R (R (R u90 XbG 90) u92 92) u94 94),(R (R Xtm u23 23) u87 87),(R (R (R u90 XbG 90) u92 92) u94 94),(R (R (R u90 XbG 90) u92 92) u94 94)⟩,⟨(R XbH u104 104),Xtn,(R XbH u104 104),(R XbH u104 104)⟩⟩,⟨⟨XfX,XfY,(zp false [5,33,53] [] 0 0 (by decide)),XfX⟩,⟨(R (R (R XcH u81 81) u84 84) u87 87),(R u90 XfZ 90),(R (R (zp false [20,53,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R (R XcH u81 81) u84 84) u87 87)⟩,⟨(R u93 XbI 93),(R (R (zp true [13,35,37] [] 0 0 (by decide)) u14 14) u78 78),(R u93 XbI 93),(R u93 XbI 93)⟩,⟨XbJ,(R (R Xto u64 64) u128 128),XbJ,XbJ⟩⟩,⟨⟨Xga,Xgb,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Xga⟩,⟨(R u20 XcI 20),Xgc,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),(R u20 XcI 20)⟩,⟨(R u96 XbK 96),(zp true [37,38,55] [] 0 0 (by decide)),(R u96 XbK 96),(R u96 XbK 96)⟩,⟨XbL,(R Xtp u92 92),XbL,XbL⟩⟩⟩,⟨⟨⟨Xgd,Xge,(zp false [5,9,53] [] 0 0 (by decide)),Xgd⟩,⟨Xgf,(R (R Xgg u86 86) u126 126),(zp false [17,18,53] [] 0 0 (by decide)),Xgf⟩,⟨(R u30 (R u22 Xhi 22) 30),Xtq,(R u30 (R u22 Xhi 22) 30),(R u30 (R u22 Xhi 22) 30)⟩,⟨XbM,(R (R Xtr u64 64) u128 128),XbM,XbM⟩⟩,⟨⟨(R u20 Xgh 20),(R (R (R Xgi u104 104) u108 108) u128 128),(R (R (zp false [5,20,63] [] 0 0 (by decide)) u64 64) u128 128),(R u20 Xgh 20)⟩,⟨(R u96 XcJ 96),Xgj,(R Xts u92 92),(R u96 XcJ 96)⟩,⟨XbN,(R (R Xtt u23 23) u87 87),XbN,XbN⟩,⟨(R XbO u104 104),(R (R Xtu u64 64) u128 128),(R XbO u104 104),(R XbO u104 104)⟩⟩,⟨⟨Xgk,Xgl,(zp false [5,53,57] [] 0 0 (by decide)),Xgk⟩,⟨(R u20 XcK 20),Xgm,(R Xtv u104 104),(R u20 XcK 20)⟩,⟨(R (R u93 XbP 93) u94 94),(R (R Xtw u14 14) u78 78),(R (R u93 XbP 93) u94 94),(R (R u93 XbP 93) u94 94)⟩,⟨(R u109 XbQ 109),(zp false [3,5,18] [] 0 0 (by decide)),(R u109 XbQ 109),(R u109 XbQ 109)⟩⟩,⟨⟨Xgn,(R Xgo u84 84),(R (R (R Xtx u16 16) u64 64) u128 128),Xgn⟩,⟨(R (R (R XcL u81 81) u86 86) u87 87),(R u109 (R u93 Xgp 93) 109),(R (R (R Xty u64 64) u104 104) u128 128),(R (R (R XcL u81 81) u86 86) u87 87)⟩,⟨(R XbR u33 33),Xtz,(R XbR u33 33),(R XbR u33 33)⟩,⟨XbS,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),XbS,XbS⟩⟩⟩,⟨⟨⟨Xgq,Xgr,(R (R (R XtA u16 16) u64 64) u128 128),Xgq⟩,⟨Xgs,(R Xgt u87 87),(zp false [17,20,53] [] 0 0 (by decide)),Xgs⟩,⟨(R u93 (R u90 XbT 90) 93),(R (R (R (R XtB u14 14) u23 23) u78 78) u87 87),(R u93 (R u90 XbT 90) 93),(R u93 (R u90 XbT 90) 93)⟩,⟨XbU,(zp false [17,23] [40] 1 0 (by decide)),XbU,XbU⟩⟩,⟨⟨Xgu,Xgv,(R (R XtC u64 64) u128 128),Xgu⟩,⟨XcM,(R Xgw u128 128),(R (R XtD u64 64) u128 128),XcM⟩,⟨(R XbV u92 92),(R (R (R (R XtE u14 14) u23 23) u78 78) u87 87),(R XbV u92 92),(R XbV u92 92)⟩,⟨XbW,(R (R XtF u64 64) u128 128),XbW,XbW⟩⟩,⟨⟨Xgx,Xgy,(R XtG u104 104),Xgx⟩,⟨(R u20 XcN 20),Xgz,XtH,(R u20 XcN 20)⟩,⟨(R u93 XbX 93),(R (R XtI u23 23) u87 87),(R u93 XbX 93),(R u93 XbX 93)⟩,⟨XbY,(R (R XtJ u64 64) u128 128),XbY,XbY⟩⟩,⟨⟨XgA,XgB,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),XgA⟩,⟨(R u30 (R u22 XtK 22) 30),(R XgC u128 128),(R XtL u104 104),(R u30 (R u22 XtK 22) 30)⟩,⟨(R XbZ u97 97),XtM,(R XbZ u97 97),(R XbZ u97 97)⟩,⟨Xca,(R (R (R XtN u64 64) u92 92) u128 128),Xca,Xca⟩⟩⟩,⟨⟨⟨XgD,(R u45 XgE 45),(R XtO u104 104),XgD⟩,⟨(R (R XgF u92 92) u108 108),XgG,(R XtP u92 92),(R (R XgF u92 92) u108 108)⟩,⟨(R u90 Xcb 90),(R (R XtQ u23 23) u87 87),(R u90 Xcb 90),(R u90 Xcb 90)⟩,⟨Xhj,XtR,Xhj,Xhj⟩⟩,⟨⟨(R XgH u84 84),XgI,(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),(R XgH u84 84)⟩,⟨XcO,XgJ,(R (R (R (zp false [20,27,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),XcO⟩,⟨(R u93 Xcc 93),(R (R (R (R XtS u14 14) u23 23) u78 78) u87 87),(R u93 Xcc 93),(R u93 Xcc 93)⟩,⟨Xcd,(R (R XtT u64 64) u128 128),Xcd,Xcd⟩⟩,⟨⟨(R (R XgK u78 78) u86 86),(R u20 XgL 20),(R (R (zp false [9,23,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R XgK u78 78) u86 86)⟩,⟨(R u20 XcP 20),(R (R XgM u92 92) u108 108),(R (R (zp false [23,57,63] [] 0 0 (by decide)) u64 64) u128 128),(R u20 XcP 20)⟩,⟨(R u96 (R u93 Xce 93) 96),(zp true [35,38,47] [] 0 0 (by decide)),(R u96 (R u93 Xce 93) 96),(R u96 (R u93 Xce 93) 96)⟩,⟨(R Xcf u108 108),(R XtU u92 92),(R Xcf u108 108),(R Xcf u108 108)⟩⟩,⟨⟨(R u90 XgN 90),XgO,(R (R XtV u16 16) u92 92),(R u90 XgN 90)⟩,⟨(R u22 XtW 22),XtX,(R (R XtY u64 64) u128 128),(R u22 XtW 22)⟩,⟨Xcg,(zp false [5,24] [40] 1 0 (by decide)),Xcg,Xcg⟩,⟨Xch,(R (R XtZ u64 64) u128 128),Xch,Xch⟩⟩⟩⟩⟩
    exact refute (finish_target 5 217 (init4 good) p10111 ok10111)
  · have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
    have u29 := (R u93 (zs 28 (by decide)) 93)
    have good : Claims4 f s36844 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 7 1 (by decide)),(zp false [3,5,6] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨(R Xub u16 16),(R (R (zp true [22,26] [32] 0 1 (by decide)) u23 23) u87 87),(R (R (R Xty u64 64) u104 104) u128 128),(R Xub u16 16)⟩,⟨Xhk,(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),Xhk,Xhk⟩,⟨Xhl,(zp true [26,59,62] [] 0 0 (by decide)),Xhl,Xhl⟩⟩,⟨⟨Xuc,(zb 30 5 (by decide)),(R (R (R XtA u16 16) u64 64) u128 128),Xuc⟩,⟨Xcv,(R (R (zp true [7,13,21] [] 0 0 (by decide)) u22 22) u78 78),Xcv,Xcv⟩,⟨Xhm,(zp true [14,26,41] [] 0 0 (by decide)),Xhm,Xhm⟩,⟨(R Xfp u84 84),(R (R (zp false [3,63] [40] 0 0 (by decide)) u64 64) u128 128),(R Xfp u84 84),(R Xfp u84 84)⟩⟩,⟨⟨(R Xud u23 23),(zb 53 4 (by decide)),(R (zp false [9,39,53] [] 0 0 (by decide)) u104 104),(R Xud u23 23)⟩,⟨(R u93 XaT 93),(R (R (zp true [11,13,21] [] 0 0 (by decide)) u22 22) u78 78),(R u93 XaT 93),(R u93 XaT 93)⟩,⟨Xhn,(R (zp true [19,37,62] [] 0 0 (by decide)) u84 84),Xhn,Xhn⟩,⟨Xdl,(R (R (zp false [9,63] [46] 0 1 (by decide)) u64 64) u128 128),Xdl,Xdl⟩⟩,⟨⟨Xue,(zp true [11,62] [32] 0 1 (by decide)),(R (R (R Xry u64 64) u92 92) u128 128),Xue⟩,⟨Xho,(zp true [11,31,55] [] 0 0 (by decide)),Xho,Xho⟩,⟨Xaz,(R (R (zp true [22,31,41] [] 0 0 (by decide)) u23 23) u87 87),Xaz,Xaz⟩,⟨XeN,(R (zp false [23,39] [46] 0 1 (by decide)) u104 104),XeN,XeN⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 13 0 (by decide)),(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.1.1⟩,⟨Xfj,(zp true [25,26] [16] 0 0 (by decide)),(R (R (zp false [54,57,63] [] 0 0 (by decide)) u64 64) u128 128),Xfj⟩,⟨Xhp,(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),Xhp,Xhp⟩,⟨Xhq,(zp true [31,41,47] [] 0 0 (by decide)),Xhq,Xhq⟩⟩,⟨⟨Xgu,(zb 35 2 (by decide)),(R (R Xst u64 64) u128 128),Xgu⟩,⟨Xhr,(R (zp true [7,19,26] [] 0 0 (by decide)) u84 84),Xhr,Xhr⟩,⟨XbU,(zp true [14,41,59] [] 0 0 (by decide)),XbU,XbU⟩,⟨XfP,(zp false [5,51] [46] 0 1 (by decide)),XfP,XfP⟩⟩,⟨⟨Xga,(zc 8 (by decide)),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Xga⟩,⟨Xhs,(zp true [11,14,26] [] 0 0 (by decide)),Xhs,Xhs⟩,⟨Xht,(R (R (R (zp true [21,22,62] [] 0 0 (by decide)) u22 22) u23 23) u87 87),Xht,Xht⟩,⟨(R (R XeK u104 104) u128 128),(R (R (R (zp false [15,63] [40] 0 0 (by decide)) u16 16) u64 64) u128 128),(R (R XeK u104 104) u128 128),(R (R XeK u104 104) u128 128)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R (R (zp false [18,33,63] [] 0 0 (by decide)) u64 64) u128 128),bk43.1.1.1.1.1⟩,⟨(R (R u93 XaP 93) u94 94),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R (R u93 XaP 93) u94 94),(R (R u93 XaP 93) u94 94)⟩,⟨(R u62 Xfs 62),(R (R (zp true [22,38,41] [] 0 0 (by decide)) u23 23) u87 87),(R u62 Xfs 62),(R u62 Xfs 62)⟩,⟨(R u62 Xhu 62),(R (R (zp false [27,39] [40] 1 0 (by decide)) u92 92) u104 104),(R u62 Xhu 62),(R u62 Xhu 62)⟩⟩⟩,⟨⟨⟨Xgd,(zb 18 1 (by decide)),(zp false [3,23,51] [] 0 0 (by decide)),Xgd⟩,⟨(R u49 Xhv 49),(zp true [31,37] [16] 1 0 (by decide)),(R u49 Xhv 49),(R u49 Xhv 49)⟩,⟨Xhw,(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),Xhw,Xhw⟩,⟨Xhx,(zp true [41,55,62] [] 0 0 (by decide)),Xhx,Xhx⟩⟩,⟨⟨Xfl,XtX,(R (R (zp false [6,18,63] [] 0 0 (by decide)) u64 64) u128 128),Xfl⟩,⟨Xhy,(R (R XqF u23 23) u87 87),Xhy,Xhy⟩,⟨Xhz,(R (R (R (zp true [19,22,47] [] 0 0 (by decide)) u23 23) u84 84) u87 87),Xhz,Xhz⟩,⟨(R Xdh u126 126),(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),(R Xdh u126 126),(R Xdh u126 126)⟩⟩,⟨⟨Xfo,(zb 62 4 (by decide)),(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),Xfo⟩,⟨XbN,(R (zp true [11,21,25] [] 0 0 (by decide)) u22 22),XbN,XbN⟩,⟨Xbh,(R (zp true [21,37,55] [] 0 0 (by decide)) u22 22),Xbh,Xbh⟩,⟨(R u62 XhA 62),XtR,(R u62 XhA 62),(R u62 XhA 62)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [14,55] [32] 0 1 (by decide)),(R (R XsG u64 64) u128 128),bk107.1.1.1.2.2.2⟩,⟨(R u93 Xce 93),(R (R (zp true [13,21,25] [] 0 0 (by decide)) u22 22) u78 78),(R u93 Xce 93),(R u93 Xce 93)⟩,⟨(R u45 XhB 45),(zp true [25,26,47] [] 0 0 (by decide)),(R u45 XhB 45),(R u45 XhB 45)⟩,⟨(R XfD u64 64),Xta,(R XfD u64 64),(R XfD u64 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 24 2 (by decide)),(R (R XqA u64 64) u128 128),bk1.2.1.1.2.2.1⟩,⟨(R Xci u84 84),(zp true [37,62] [32] 0 1 (by decide)),(R Xci u84 84),(R Xci u84 84)⟩,⟨XhC,(R (R (zp true [14,22,31] [] 0 0 (by decide)) u23 23) u87 87),XhC,XhC⟩,⟨XfM,Xsc,XfM,XfM⟩⟩,⟨⟨Xuj,Xrv,(R (R (R (zp false [9,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xuj⟩,⟨(R XhD u22 22),(zp true [7,26,31] [] 0 0 (by decide)),(R XhD u22 22),(R XhD u22 22)⟩,⟨XbA,(R (zp true [19,31,35] [] 0 0 (by decide)) u84 84),XbA,XbA⟩,⟨XhE,(zp false [9,23] [46] 0 1 (by decide)),XhE,XhE⟩⟩,⟨⟨Xuk,(zp true [7,55] [32] 0 1 (by decide)),(R XrG u92 92),Xuk⟩,⟨(R XaN u92 92),(R (R (zp true [11,22,59] [] 0 0 (by decide)) u23 23) u87 87),(R XaN u92 92),(R XaN u92 92)⟩,⟨XhF,(R (R (zp true [22,25,47] [] 0 0 (by decide)) u23 23) u87 87),XhF,XhF⟩,⟨XhG,(R (R (zp false [18,63] [40] 1 0 (by decide)) u64 64) u128 128),XhG,XhG⟩⟩,⟨⟨(R (R XfG u92 92) u108 108),(R (R (R (zp true [21,22] [16] 0 0 (by decide)) u22 22) u23 23) u87 87),(R (R (zp false [27,33,39] [] 0 0 (by decide)) u92 92) u104 104),(R (R XfG u92 92) u108 108)⟩,⟨(R (R XhH u92 92) u94 94),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R (R XhH u92 92) u94 94),(R (R XhH u92 92) u94 94)⟩,⟨XhI,(zp true [25,59,62] [] 0 0 (by decide)),XhI,XhI⟩,⟨XgP,(zp false [51,54] [40] 1 0 (by decide)),XgP,XgP⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 8 1 (by decide)),(zp false [3,5,33] [] 0 0 (by decide)),bk1.1.2.1.1.1⟩,⟨(R Xum u16 16),(R (R (zp true [22,31] [32] 0 1 (by decide)) u23 23) u87 87),(R XsS u104 104),(R Xum u16 16)⟩,⟨XhJ,(R (zp true [13,31,55] [] 0 0 (by decide)) u78 78),XhJ,XhJ⟩,⟨XhK,(zp true [31,35,47] [] 0 0 (by decide)),XhK,XhK⟩⟩,⟨⟨Xgh,(zb 31 5 (by decide)),(R (R Xrx u64 64) u128 128),Xgh⟩,⟨XcN,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),XcN,XcN⟩,⟨XhL,(zp true [14,31,35] [] 0 0 (by decide)),XhL,XhL⟩,⟨XhM,XtM,XhM,XhM⟩⟩,⟨⟨Xun,(zb 55 3 (by decide)),(R (R (zp false [9,57,63] [] 0 0 (by decide)) u64 64) u128 128),Xun⟩,⟨(R u93 XhN 93),(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),(R u93 XhN 93),(R u93 XhN 93)⟩,⟨(R u109 XbQ 109),(R (zp true [19,41,55] [] 0 0 (by decide)) u84 84),(R u109 XbQ 109),(R u109 XbQ 109)⟩,⟨(R XhO u64 64),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R XhO u64 64),(R XhO u64 64)⟩⟩,⟨⟨Xuo,(R (R (R (zp true [13,22] [16] 0 0 (by decide)) u23 23) u78 78) u87 87),(R (R (R Xsq u64 64) u104 104) u128 128),Xuo⟩,⟨XhP,(zp true [11,41,47] [] 0 0 (by decide)),XhP,XhP⟩,⟨XcR,(R (R (zp true [22,31,62] [] 0 0 (by decide)) u23 23) u87 87),XcR,XcR⟩,⟨XhQ,(zp false [23,57] [40] 1 0 (by decide)),XhQ,XhQ⟩⟩⟩,⟨⟨⟨(R u65 Xef 65),(zb 14 0 (by decide)),(R XtU u92 92),(R u65 Xef 65)⟩,⟨Xcm,(zp true [25,59] [16] 0 0 (by decide)),Xcm,Xcm⟩,⟨Xay,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Xay,Xay⟩,⟨Xdn,(zp true [31,47,55] [] 0 0 (by decide)),Xdn,Xdn⟩⟩,⟨⟨(R Xup u84 84),(zb 36 5 (by decide)),(R (zp false [5,39,53] [] 0 0 (by decide)) u104 104),(R Xup u84 84)⟩,⟨(R (R XhR u22 22) u29 29),(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),(R (R XhR u22 22) u29 29),(R (R XhR u22 22) u29 29)⟩,⟨Xby,(zp true [14,55,59] [] 0 0 (by decide)),Xby,Xby⟩,⟨(R u62 XhS 62),XqO,(R u62 XhS 62),(R u62 XhS 62)⟩⟩,⟨⟨Xdp,XgQ,(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),Xdp⟩,⟨Xbx,(zp true [11,14,55] [] 0 0 (by decide)),Xbx,Xbx⟩,⟨(R XbC u108 108),(R (zp true [21,25,59] [] 0 0 (by decide)) u22 22),(R XbC u108 108),(R XbC u108 108)⟩,⟨XhT,XrS,XhT,XhT⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(R (R XtD u64 64) u128 128),bk43.1.1.2.1.2.1⟩,⟨(R u62 (R u30 XhU 30) 62),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R u62 (R u30 XhU 30) 62),(R u62 (R u30 XhU 30) 62)⟩,⟨XhV,(R (R (zp true [22,41,47] [] 0 0 (by decide)) u23 23) u87 87),XhV,XhV⟩,⟨Xdr,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),Xdr,Xdr⟩⟩⟩,⟨⟨⟨Xfr,(zb 20 1 (by decide)),(R (zp false [3,27,54] [] 0 0 (by decide)) u92 92),Xfr⟩,⟨(R u113 XhW 113),(zp true [31,55] [32] 0 1 (by decide)),(R u113 XhW 113),(R u113 XhW 113)⟩,⟨XhX,(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),XhX,XhX⟩,⟨Xfz,(zp false [3,5] [40] 0 0 (by decide)),Xfz,Xfz⟩⟩,⟨⟨Xur,(zb 41 5 (by decide)),(R (R (zp false [6,27,39] [] 0 0 (by decide)) u92 92) u104 104),Xur⟩,⟨(R XhY u94 94),(R (R (zp true [7,22,41] [] 0 0 (by decide)) u23 23) u87 87),(R XhY u94 94),(R XhY u94 94)⟩,⟨XhZ,(R (zp true [19,25,26] [] 0 0 (by decide)) u84 84),XhZ,XhZ⟩,⟨Xia,(zp false [6,53] [46] 0 1 (by decide)),Xia,Xia⟩⟩,⟨⟨Xus,(zp true [26] [16,32] 0 1 (by decide)),(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),Xus⟩,⟨Xib,(R (zp true [11,21,47] [] 0 0 (by decide)) u22 22),Xib,Xib⟩,⟨XaK,(R (zp true [21,41,55] [] 0 0 (by decide)) u22 22),XaK,XaK⟩,⟨XeZ,Xtn,XeZ,XeZ⟩⟩,⟨⟨(R Xut u16 16),(R (R (R (zp true [19,22] [32] 0 0 (by decide)) u23 23) u84 84) u87 87),(R (R (R (zp false [23,39,63] [] 0 0 (by decide)) u64 64) u104 104) u128 128),(R Xut u16 16)⟩,⟨Xic,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u22 22) u78 78),Xic,Xic⟩,⟨(R u109 Xdj 109),(zp true [25,31,35] [] 0 0 (by decide)),(R u109 Xdj 109),(R u109 Xdj 109)⟩,⟨Xid,(R (R XtT u64 64) u128 128),Xid,Xid⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 26 0 (by decide)),(R Xti u104 104),bk65.2.1.1.2.2.2⟩,⟨(R Xie u23 23),(zp true [47,55] [32] 0 1 (by decide)),(R Xie u23 23),(R Xie u23 23)⟩,⟨(R (R Xif u104 104) u108 108),(R (R (zp true [14,22,41] [] 0 0 (by decide)) u23 23) u87 87),(R (R Xif u104 104) u108 108),(R (R Xif u104 104) u108 108)⟩,⟨Xig,(zp false [3,30] [40] 1 0 (by decide)),Xig,Xig⟩⟩,⟨⟨(R XdM u78 78),(zb 48 1 (by decide)),(R (R (zp false [9,17,63] [] 0 0 (by decide)) u64 64) u128 128),(R XdM u78 78)⟩,⟨XaL,(zp true [7,26,62] [] 0 0 (by decide)),XaL,XaL⟩,⟨Xih,(R (zp true [19,31,47] [] 0 0 (by decide)) u84 84),Xih,Xih⟩,⟨(R Xii u87 87),(zp false [9,30] [40] 1 0 (by decide)),(R Xii u87 87),(R Xii u87 87)⟩⟩,⟨⟨XeO,(R (zp true [11,19] [32] 0 1 (by decide)) u84 84),(R (R XqX u64 64) u128 128),XeO⟩,⟨Xij,(zp true [11,25,59] [] 0 0 (by decide)),Xij,Xij⟩,⟨Xik,(R (R (zp true [22,26,31] [] 0 0 (by decide)) u23 23) u87 87),Xik,Xik⟩,⟨Xil,(R (zp false [20,39] [46] 0 1 (by decide)) u104 104),Xil,Xil⟩⟩,⟨⟨bk45.1.1.1.2.1,(R (zp true [21,26] [16] 0 0 (by decide)) u22 22),(R (R (zp false [27,39,54] [] 0 0 (by decide)) u92 92) u104 104),bk45.1.1.1.2.1⟩,⟨(R (R Xim u92 92) u128 128),(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),(R (R Xim u92 92) u128 128),(R (R Xim u92 92) u128 128)⟩,⟨(R u49 Xin 49),(zp true [26,31,41] [] 0 0 (by decide)),(R u49 Xin 49),(R u49 Xin 49)⟩,⟨XgR,(R (R (zp false [51,63] [46] 0 1 (by decide)) u64 64) u128 128),XgR,XgR⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 9 4 (by decide)),(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),bk65.1.1.1.2.2.1⟩,⟨Xux,(R (R (zp true [22,38] [32] 0 1 (by decide)) u23 23) u87 87),(R (R (R (zp false [39,54,63] [] 0 0 (by decide)) u64 64) u104 104) u128 128),Xux⟩,⟨Xio,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Xio,Xio⟩,⟨Xip,(zp true [31,37,41] [] 0 0 (by decide)),Xip,Xip⟩⟩,⟨⟨Xuy,(zb 33 3 (by decide)),(R (zp false [5,23,39] [] 0 0 (by decide)) u104 104),Xuy⟩,⟨XcP,(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),XcP,XcP⟩,⟨Xiq,(zp true [14,31,55] [] 0 0 (by decide)),Xiq,Xiq⟩,⟨XdD,Xtg,XdD,XdD⟩⟩,⟨⟨Xuz,(zb 56 1 (by decide)),(R (R XqT u16 16) u92 92),Xuz⟩,⟨(R u30 Xir 30),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R u30 Xir 30),(R u30 Xir 30)⟩,⟨Xis,(R (R (R (zp true [21,22,25] [] 0 0 (by decide)) u22 22) u23 23) u87 87),Xis,Xis⟩,⟨Xit,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),Xit,Xit⟩⟩,⟨⟨XdU,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),XdU⟩,⟨Xbz,(zp true [11,55,59] [] 0 0 (by decide)),Xbz,Xbz⟩,⟨Xdf,(R (R (zp true [22,35,59] [] 0 0 (by decide)) u23 23) u87 87),Xdf,Xdf⟩,⟨(R (R Xiu u108 108) u128 128),(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),(R (R Xiu u108 108) u128 128),(R (R Xiu u108 108) u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 14 4 (by decide)),(zp false [3,18,23] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨XcM,(zp true [26,31] [16] 1 0 (by decide)),XcM,XcM⟩,⟨XaZ,(R Xrd u78 78),XaZ,XaZ⟩,⟨Xiv,(zp true [31,55,62] [] 0 0 (by decide)),Xiv,Xiv⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 37 3 (by decide)),(R (R Xrb u64 64) u128 128),bk1.2.2.1.1.2.2⟩,⟨Xiw,(R (zp true [7,19,62] [] 0 0 (by decide)) u84 84),Xiw,Xiw⟩,⟨(R XbH u104 104),(R (R (zp true [19,21,59] [] 0 0 (by decide)) u22 22) u84 84),(R XbH u104 104),(R XbH u104 104)⟩,⟨(R Xix u22 22),(zp false [6,9] [40] 1 0 (by decide)),(R Xix u22 22),(R Xix u22 22)⟩⟩,⟨⟨XuC,XrH,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),XuC⟩,⟨(R (R Xbc u92 92) u94 94),(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),(R (R Xbc u92 92) u94 94),(R (R Xbc u92 92) u94 94)⟩,⟨Xiy,(R (zp true [21,26,47] [] 0 0 (by decide)) u22 22),Xiy,Xiy⟩,⟨Xiz,(zp false [17,30] [40] 1 0 (by decide)),Xiz,Xiz⟩⟩,⟨⟨XfS,(R (R (zp true [14,22] [16] 1 0 (by decide)) u23 23) u87 87),(R (R (zp false [23,24,63] [] 0 0 (by decide)) u64 64) u128 128),XfS⟩,⟨Xaw,(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u84 84),Xaw,Xaw⟩,⟨Xgr,(R (R (zp true [22,47,55] [] 0 0 (by decide)) u23 23) u87 87),Xgr,Xgr⟩,⟨(R u62 (R u30 XiA 30) 62),(R (R (R (zp false [27,63] [40] 0 0 (by decide)) u64 64) u92 92) u128 128),(R u62 (R u30 XiA 30) 62),(R u62 (R u30 XiA 30) 62)⟩⟩⟩,⟨⟨⟨XfE,(zb 20 5 (by decide)),(R (R Xrt u64 64) u128 128),XfE⟩,⟨XcO,(zp true [35,37] [32] 0 1 (by decide)),XcO,XcO⟩,⟨XiB,(R (zp true [14,21,35] [] 0 0 (by decide)) u22 22),XiB,XiB⟩,⟨XdN,(zp false [3,9] [46] 0 1 (by decide)),XdN,XdN⟩⟩,⟨⟨(R XuD u22 22),(zb 44 0 (by decide)),(R (R (R (zp false [6,39,63] [] 0 0 (by decide)) u64 64) u104 104) u128 128),(R XuD u22 22)⟩,⟨XiC,(R (R Xtm u23 23) u87 87),XiC,XiC⟩,⟨(R Xao u104 104),(R (zp true [19,25,59] [] 0 0 (by decide)) u84 84),(R Xao u104 104),(R Xao u104 104)⟩,⟨XiD,(R (R (zp false [6,63] [46] 0 1 (by decide)) u64 64) u128 128),XiD,XiD⟩⟩,⟨⟨(R XuE u104 104),(R (zp true [7,19] [32] 0 1 (by decide)) u84 84),(R (R (zp false [15,39,57] [] 0 0 (by decide)) u16 16) u104 104),(R XuE u104 104)⟩,⟨XiE,(R (R (zp true [11,22,26] [] 0 0 (by decide)) u23 23) u87 87),XiE,XiE⟩,⟨Xas,(R (zp true [21,55,59] [] 0 0 (by decide)) u22 22),Xas,Xas⟩,⟨Xdo,(R (zp false [18,39] [40] 1 0 (by decide)) u104 104),Xdo,Xdo⟩⟩,⟨⟨(R XuF u16 16),(R (zp true [19,31] [16] 1 0 (by decide)) u84 84),Xrp,(R XuF u16 16)⟩,⟨XiF,(R (R (R XsN u23 23) u78 78) u87 87),XiF,XiF⟩,⟨(R (R Xfi u16 16) u64 64),(zp true [25,31,55] [] 0 0 (by decide)),(R (R Xfi u16 16) u64 64),(R (R Xfi u16 16) u64 64)⟩,⟨(R XiG u128 128),(R (zp false [39,54] [40] 1 0 (by decide)) u104 104),(R XiG u128 128),(R XiG u128 128)⟩⟩⟩,⟨⟨⟨XfU,(zb 29 0 (by decide)),(R (R XqW u64 64) u128 128),XfU⟩,⟨(R (R Xcz u84 84) u87 87),(R (zp true [7,11,19] [] 0 0 (by decide)) u84 84),(R (R Xcz u84 84) u87 87),(R (R Xcz u84 84) u87 87)⟩,⟨XiH,(R (R (zp true [14,22,62] [] 0 0 (by decide)) u23 23) u87 87),XiH,XiH⟩,⟨Xfb,(zp false [3,51] [40] 1 0 (by decide)),Xfb,Xfb⟩⟩,⟨⟨(R XfL u78 78),(zb 48 5 (by decide)),(R (R (zp false [9,24,63] [] 0 0 (by decide)) u64 64) u128 128),(R XfL u78 78)⟩,⟨XiI,(zp true [7,31,59] [] 0 0 (by decide)),XiI,XiI⟩,⟨XiJ,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),XiJ,XiJ⟩,⟨XiK,(R (zp false [9,39] [40] 1 0 (by decide)) u104 104),XiK,XiK⟩⟩,⟨⟨XuG,(R (R (zp true [11,22] [32] 0 1 (by decide)) u23 23) u87 87),Xse,XuG⟩,⟨XiL,(zp true [11,26,47] [] 0 0 (by decide)),XiL,XiL⟩,⟨XiM,(R (R (zp true [22,26,41] [] 0 0 (by decide)) u23 23) u87 87),XiM,XiM⟩,⟨XeA,(R (R Xtu u64 64) u128 128),XeA,XeA⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [21,59] [16] 0 0 (by decide)) u22 22),(R (R (R XqU u64 64) u92 92) u128 128),bk109.1.1.1.2.1⟩,⟨(R u49 XiN 49),(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),(R u49 XiN 49),(R u49 XiN 49)⟩,⟨XiO,(zp true [26,31,62] [] 0 0 (by decide)),XiO,XiO⟩,⟨XiP,(zp false [53,57] [46] 0 1 (by decide)),XiP,XiP⟩⟩⟩⟩,⟨⟨⟨⟨XfQ,(zb 11 2 (by decide)),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),XfQ⟩,⟨XuI,(R (R (zp true [22,47] [32] 0 1 (by decide)) u23 23) u87 87),(R (R (zp false [51,54,63] [] 0 0 (by decide)) u64 64) u128 128),XuI⟩,⟨XiQ,(R XsH u78 78),XiQ,XiQ⟩,⟨XiR,(zp true [31,37,62] [] 0 0 (by decide)),XiR,XiR⟩⟩,⟨⟨XuJ,(zb 34 4 (by decide)),(R XsY u92 92),XuJ⟩,⟨XcI,(R (R XtQ u23 23) u87 87),XcI,XcI⟩,⟨XiS,(zp true [14,35,59] [] 0 0 (by decide)),XiS,XiS⟩,⟨XiT,Xrw,XiT,XiT⟩⟩,⟨⟨(R XuK u87 87),XcG,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),(R XuK u87 87)⟩,⟨(R u30 XiU 30),(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),(R u30 XiU 30),(R u30 XiU 30)⟩,⟨XiV,(R (R (R (zp true [21,22,38] [] 0 0 (by decide)) u22 22) u23 23) u87 87),XiV,XiV⟩,⟨(R (R Xfx u104 104) u128 128),(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),(R (R Xfx u104 104) u128 128),(R (R Xfx u104 104) u128 128)⟩⟩,⟨⟨(R XuL u78 78),(R (zp true [13,35] [16] 0 0 (by decide)) u78 78),(R Xts u92 92),(R XuL u78 78)⟩,⟨(R u93 XbI 93),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R u93 XbI 93),(R u93 XbI 93)⟩,⟨(R u109 Xdt 109),(R (R (zp true [22,37,47] [] 0 0 (by decide)) u23 23) u87 87),(R u109 Xdt 109),(R u109 Xdt 109)⟩,⟨(R (R (R Xee u92 92) u108 108) u128 128),(R (R (zp false [24,63] [40] 1 0 (by decide)) u64 64) u128 128),(R (R (R Xee u92 92) u108 108) u128 128),(R (R (R Xee u92 92) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 17 2 (by decide)),(R (R XsL u64 64) u128 128),bk1.1.2.2.1.1⟩,⟨(R XcE u78 78),(zp true [26,41] [32] 0 1 (by decide)),(R XcE u78 78),(R XcE u78 78)⟩,⟨Xcg,(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),Xcg,Xcg⟩,⟨XiW,(zp true [38,41,47] [] 0 0 (by decide)),XiW,XiW⟩⟩,⟨⟨XeX,(zb 38 3 (by decide)),(R (R (zp false [6,15,39] [] 0 0 (by decide)) u16 16) u104 104),XeX⟩,⟨XiX,(R (zp true [7,21,55] [] 0 0 (by decide)) u22 22),XiX,XiX⟩,⟨Xbk,(R (R (R (zp true [19,22,35] [] 0 0 (by decide)) u23 23) u84 84) u87 87),Xbk,Xbk⟩,⟨XiY,(zp false [6,17] [46] 0 1 (by decide)),XiY,XiY⟩⟩,⟨⟨(R XuN u16 16),XqY,(R (R (R (zp false [15,24,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R XuN u16 16)⟩,⟨(R (R XaH u92 92) u94 94),(R (zp true [11,19,55] [] 0 0 (by decide)) u84 84),(R (R XaH u92 92) u94 94),(R (R XaH u92 92) u94 94)⟩,⟨XiZ,(R (zp true [21,35,55] [] 0 0 (by decide)) u22 22),XiZ,XiZ⟩,⟨(R u62 Xja 62),(R (zp false [17,39] [40] 1 0 (by decide)) u104 104),(R u62 Xja 62),(R u62 Xja 62)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [14,31] [32] 0 1 (by decide)),(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),bk107.1.1.2.1.1⟩,⟨XaX,(R (R (zp true [13,19,55] [] 0 0 (by decide)) u78 78) u84 84),XaX,XaX⟩,⟨Xjb,(R (R (zp true [22,55,62] [] 0 0 (by decide)) u23 23) u87 87),Xjb,Xjb⟩,⟨(R (R u62 XeD 62) u64 64),(zp false [30,57] [46] 0 1 (by decide)),(R (R u62 XeD 62) u64 64),(R (R u62 XeD 62) u64 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 23 3 (by decide)),(R (R (R (zp false [3,39,63] [] 0 0 (by decide)) u64 64) u104 104) u128 128),bk1.2.1.2.1.2.2⟩,⟨(R Xjc u22 22),(zp true [37,38] [32] 0 1 (by decide)),(R Xjc u22 22),(R Xjc u22 22)⟩,⟨Xjd,(R (zp true [14,21,59] [] 0 0 (by decide)) u22 22),Xjd,Xjd⟩,⟨Xje,Xri,Xje,Xje⟩⟩,⟨⟨(R XuQ u22 22),(zb 47 0 (by decide)),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R XuQ u22 22)⟩,⟨(R (R Xjf u22 22) u23 23),(zp true [7,25,37] [] 0 0 (by decide)),(R (R Xjf u22 22) u23 23),(R (R Xjf u22 22) u23 23)⟩,⟨XbW,(R (zp true [19,26,41] [] 0 0 (by decide)) u84 84),XbW,XbW⟩,⟨Xjg,(zp false [9,17] [46] 0 1 (by decide)),Xjg,Xjg⟩⟩,⟨⟨(R XuR u104 104),(zp true [7,31] [32] 0 1 (by decide)),(R (R (R Xtj u16 16) u64 64) u128 128),(R XuR u104 104)⟩,⟨Xjh,(R (R (zp true [11,22,38] [] 0 0 (by decide)) u23 23) u87 87),Xjh,Xjh⟩,⟨Xji,(R (R (zp true [22,25,35] [] 0 0 (by decide)) u23 23) u87 87),Xji,Xji⟩,⟨(R Xjj u126 126),(zp false [18,53] [40] 1 0 (by decide)),(R Xjj u126 126),(R Xjj u126 126)⟩⟩,⟨⟨Xgs,(R (zp true [19,41] [32] 0 1 (by decide)) u84 84),(R (R (zp false [24,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xgs⟩,⟨(R u30 Xjk 30),(R (R (R XsZ u23 23) u78 78) u87 87),(R u30 Xjk 30),(R u30 Xjk 30)⟩,⟨(R (R Xjl u104 104) u108 108),(zp true [25,35,59] [] 0 0 (by decide)),(R (R Xjl u104 104) u108 108),(R (R Xjl u104 104) u108 108)⟩,⟨Xjm,(R (R (R XqI u64 64) u104 104) u128 128),Xjm,Xjm⟩⟩⟩,⟨⟨⟨Xei,(zb 29 4 (by decide)),(R XrQ u16 16),Xei⟩,⟨Xcs,(zp true [7,11,41] [] 0 0 (by decide)),Xcs,Xcs⟩,⟨XaG,(zp true [14,25,62] [] 0 0 (by decide)),XaG,XaG⟩,⟨Xjn,(zp false [3,54] [40] 1 0 (by decide)),Xjn,Xjn⟩⟩,⟨⟨XuS,(zb 51 5 (by decide)),(R (R (R XrD u64 64) u92 92) u128 128),XuS⟩,⟨(R u93 XbT 93),(zp true [7,41,59] [] 0 0 (by decide)),(R u93 XbT 93),(R u93 XbT 93)⟩,⟨Xai,(R (zp true [19,37,38] [] 0 0 (by decide)) u84 84),Xai,Xai⟩,⟨XcX,(zp false [9,53] [46] 0 1 (by decide)),XcX,XcX⟩⟩,⟨⟨XuT,(zp true [11,37] [32] 0 1 (by decide)),(R XtP u92 92),XuT⟩,⟨Xjo,(zp true [11,31,37] [] 0 0 (by decide)),Xjo,Xjo⟩,⟨Xjp,(R (R (zp true [22,26,62] [] 0 0 (by decide)) u23 23) u87 87),Xjp,Xjp⟩,⟨Xjq,(R Xra u92 92),Xjq,Xjq⟩⟩,⟨⟨(R u109 (R u93 XeV 93) 109),(R (R (zp true [22,25] [32] 0 0 (by decide)) u23 23) u87 87),(R (R (R (zp false [30,39,63] [] 0 0 (by decide)) u64 64) u104 104) u128 128),(R u109 (R u93 XeV 93) 109)⟩,⟨(R u113 Xjr 113),(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),(R u113 Xjr 113),(R u113 Xjr 113)⟩,⟨Xjs,(zp true [26,35,62] [] 0 0 (by decide)),Xjs,Xjs⟩,⟨Xjt,(R (R (zp false [54,63] [40] 1 0 (by decide)) u64 64) u128 128),Xjt,Xjt⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 7 3 (by decide)),XsI,bk1.1.1.1.2.2.1⟩,⟨XuV,(R (R (zp true [22,31] [16] 0 0 (by decide)) u23 23) u87 87),(R (R (zp false [33,51,63] [] 0 0 (by decide)) u64 64) u128 128),XuV⟩,⟨Xju,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Xju,Xju⟩,⟨Xjv,(zp true [31,35,37] [] 0 0 (by decide)),Xjv,Xjv⟩⟩,⟨⟨XuW,XgR,(R XsU u92 92),XuW⟩,⟨Xjw,(R (R (R XtB u23 23) u78 78) u87 87),Xjw,Xjw⟩,⟨Xjx,(zp true [14,26,47] [] 0 0 (by decide)),Xjx,Xjx⟩,⟨(R Xgo u84 84),(R (R (zp false [3,63] [40] 1 0 (by decide)) u64 64) u128 128),(R Xgo u84 84),(R Xgo u84 84)⟩⟩,⟨⟨(R XuX u23 23),(zb 54 0 (by decide)),(R (R (R (zp false [9,39,63] [] 0 0 (by decide)) u64 64) u104 104) u128 128),(R XuX u23 23)⟩,⟨Xjy,(R (R (R (zp true [11,13,22] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Xjy,Xjy⟩,⟨(R u45 Xbm 45),(R (zp true [19,38,55] [] 0 0 (by decide)) u84 84),(R u45 Xbm 45),(R u45 Xbm 45)⟩,⟨Xel,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Xel,Xel⟩⟩,⟨⟨XuY,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R (R (zp false [17,33,63] [] 0 0 (by decide)) u64 64) u128 128),XuY⟩,⟨Xjz,(zp true [11,31,59] [] 0 0 (by decide)),Xjz,Xjz⟩,⟨Xba,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u23 23) u87 87),Xba,Xba⟩,⟨(R XjA u64 64),XrV,(R XjA u64 64),(R XjA u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 13 1 (by decide)),(R (R (R (zp false [3,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),bk65.1.1.2.2.1.2⟩,⟨XjB,(zp true [25,26] [32] 0 0 (by decide)),XjB,XjB⟩,⟨XaR,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),XaR,XaR⟩,⟨XeY,(zp true [31,41,55] [] 0 0 (by decide)),XeY,XeY⟩⟩,⟨⟨(R XdJ u84 84),(zb 35 3 (by decide)),(R (zp false [5,33,39] [] 0 0 (by decide)) u104 104),(R XdJ u84 84)⟩,⟨(R (R (R XjC u22 22) u23 23) u29 29),(R (zp true [7,19,31] [] 0 0 (by decide)) u84 84),(R (R (R XjC u22 22) u23 23) u29 29),(R (R (R XjC u22 22) u23 23) u29 29)⟩,⟨XjD,(zp true [14,41,62] [] 0 0 (by decide)),XjD,XjD⟩,⟨XgO,Xso,XgO,XgO⟩⟩,⟨⟨Xva,(zb 59 3 (by decide)),(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),Xva⟩,⟨(R u30 XjE 30),(zp true [11,14,31] [] 0 0 (by decide)),(R u30 XjE 30),(R u30 XjE 30)⟩,⟨XbY,(R (zp true [21,25,26] [] 0 0 (by decide)) u22 22),XbY,XbY⟩,⟨(R (R XfK u104 104) u128 128),(R (R (R (zp false [15,63] [40] 1 0 (by decide)) u16 16) u64 64) u128 128),(R (R XfK u104 104) u128 128),(R (R XfK u104 104) u128 128)⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(R (zp false [18,39,51] [] 0 0 (by decide)) u104 104),bk43.1.1.1.1.2.1⟩,⟨(R (R u93 Xbt 93) u94 94),(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),(R (R u93 Xbt 93) u94 94),(R (R u93 Xbt 93) u94 94)⟩,⟨XjF,(R (R (zp true [22,38,47] [] 0 0 (by decide)) u23 23) u87 87),XjF,XjF⟩,⟨XjG,(R (R (zp false [27,39] [46] 0 1 (by decide)) u92 92) u104 104),XjG,XjG⟩⟩⟩,⟨⟨⟨Xds,(zb 18 2 (by decide)),(zp false [3,23,53] [] 0 0 (by decide)),Xds⟩,⟨(R u49 XjH 49),(zp true [31,37] [32] 0 1 (by decide)),(R u49 XjH 49),(R u49 XjH 49)⟩,⟨XjI,(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),XjI,XjI⟩,⟨XdA,(zp true [47,59,62] [] 0 0 (by decide)),XdA,XdA⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 41 2 (by decide)),(R (zp false [6,23,27] [] 0 0 (by decide)) u92 92),bk65.2.2.2.1.1⟩,⟨XjJ,(R (R (zp true [7,22,31] [] 0 0 (by decide)) u23 23) u87 87),XjJ,XjJ⟩,⟨XjK,(R (R (R (zp true [19,22,55] [] 0 0 (by decide)) u23 23) u84 84) u87 87),XjK,XjK⟩,⟨(R Xfg u126 126),(zp false [6,30] [46] 0 1 (by decide)),(R Xfg u126 126),(R Xfg u126 126)⟩⟩,⟨⟨Xvd,(zb 62 5 (by decide)),(R (R (R (R (zp false [15,27,63] [] 0 0 (by decide)) u16 16) u64 64) u92 92) u128 128),Xvd⟩,⟨XjL,(R (zp true [11,21,26] [] 0 0 (by decide)) u22 22),XjL,XjL⟩,⟨XbL,(R (zp true [21,37,59] [] 0 0 (by decide)) u22 22),XbL,XbL⟩,⟨(R u62 XjM 62),(zp false [17,57] [40] 1 0 (by decide)),(R u62 XjM 62),(R u62 XjM 62)⟩⟩,⟨⟨Xve,(zp true [14,62] [32] 0 1 (by decide)),(R Xtv u104 104),Xve⟩,⟨(R u93 Xae 93),(R (R (zp true [13,21,35] [] 0 0 (by decide)) u22 22) u78 78),(R u93 Xae 93),(R u93 Xae 93)⟩,⟨(R u109 XdW 109),(zp true [25,26,55] [] 0 0 (by decide)),(R u109 XdW 109),(R u109 XdW 109)⟩,⟨(R XjN u64 64),(zp false [33,53] [46] 0 1 (by decide)),(R XjN u64 64),(R XjN u64 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 24 3 (by decide)),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk1.2.1.1.1.2.1⟩,⟨(R XjO u84 84),(zp true [41,47] [32] 0 1 (by decide)),(R XjO u84 84),(R XjO u84 84)⟩,⟨(R (R XaA u104 104) u108 108),(R (R (zp true [14,22,35] [] 0 0 (by decide)) u23 23) u87 87),(R (R XaA u104 104) u108 108),(R (R XaA u104 104) u108 108)⟩,⟨XgL,(zp false [3,24] [40] 1 0 (by decide)),XgL,XgL⟩⟩,⟨⟨Xgx,Xcy,(zp false [9,17,24] [] 0 0 (by decide)),Xgx⟩,⟨XjP,(zp true [7,26,35] [] 0 0 (by decide)),XjP,XjP⟩,⟨Xcd,(R (zp true [19,31,37] [] 0 0 (by decide)) u84 84),Xcd,Xcd⟩,⟨XjQ,(zp false [9,24] [40] 1 0 (by decide)),XjQ,XjQ⟩⟩,⟨⟨XgA,(zp true [7,62] [32] 0 1 (by decide)),(R (zp false [17,18,39] [] 0 0 (by decide)) u104 104),XgA⟩,⟨(R Xbr u92 92),(R (R (zp true [11,22,62] [] 0 0 (by decide)) u23 23) u87 87),(R Xbr u92 92),(R Xbr u92 92)⟩,⟨XjR,(R (R (zp true [22,25,55] [] 0 0 (by decide)) u23 23) u87 87),XjR,XjR⟩,⟨XjS,(R (R (zp false [18,63] [46] 0 1 (by decide)) u64 64) u128 128),XjS,XjS⟩⟩,⟨⟨(R (R XgF u92 92) u108 108),(R (R (R (zp true [21,22] [16] 1 0 (by decide)) u22 22) u23 23) u87 87),(R XqJ u92 92),(R (R XgF u92 92) u108 108)⟩,⟨(R (R (R Xaj u92 92) u94 94) u128 128),(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),(R (R (R Xaj u92 92) u94 94) u128 128),(R (R (R Xaj u92 92) u94 94) u128 128)⟩,⟨XjT,(zp true [26,31,35] [] 0 0 (by decide)),XjT,XjT⟩,⟨XjU,(zp false [51,57] [40] 1 0 (by decide)),XjU,XjU⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Xvg 1),(zb 9 0 (by decide)),(R (R XtJ u64 64) u128 128),(R u1 Xvg 1)⟩,⟨(R Xvh u16 16),(R (R (zp true [22,35] [16] 0 0 (by decide)) u23 23) u87 87),(R (R (R (zp false [39,51,63] [] 0 0 (by decide)) u64 64) u104 104) u128 128),(R Xvh u16 16)⟩,⟨XjV,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),XjV,XjV⟩,⟨XjW,(zp true [31,35,59] [] 0 0 (by decide)),XjW,XjW⟩⟩,⟨⟨Xdw,XgS,(R (R Xsp u64 64) u128 128),Xdw⟩,⟨Xcp,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Xcp,Xcp⟩,⟨XjX,(zp true [14,31,37] [] 0 0 (by decide)),XjX,XjX⟩,⟨XjY,(zp false [5,9] [46] 0 1 (by decide)),XjY,XjY⟩⟩,⟨⟨Xvi,(zc 9 (by decide)),(R Xsw u16 16),Xvi⟩,⟨XjZ,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),XjZ,XjZ⟩,⟨(R u109 Xka 109),(R (zp true [19,41,62] [] 0 0 (by decide)) u84 84),(R u109 Xka 109),(R u109 Xka 109)⟩,⟨(R Xkb u64 64),(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),(R Xkb u64 64),(R Xkb u64 64)⟩⟩,⟨⟨XgN,(R (R (R Xqu u23 23) u78 78) u87 87),(R (R Xtl u64 64) u128 128),XgN⟩,⟨Xkc,(zp true [11,41,59] [] 0 0 (by decide)),Xkc,Xkc⟩,⟨XdT,(R (R (zp true [22,35,37] [] 0 0 (by decide)) u23 23) u87 87),XdT,XdT⟩,⟨(R Xkd u64 64),(zp false [23,57] [46] 0 1 (by decide)),(R Xkd u64 64),(R Xkd u64 64)⟩⟩⟩,⟨⟨⟨Xvj,(zb 14 1 (by decide)),XqK,Xvj⟩,⟨Xke,(zp true [25,59] [16] 1 0 (by decide)),Xke,Xke⟩,⟨Xkf,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Xkf,Xkf⟩,⟨Xen,(zp true [31,47,59] [] 0 0 (by decide)),Xen,Xen⟩⟩,⟨⟨(R XgH u84 84),(zb 37 0 (by decide)),(R (zp false [5,39,54] [] 0 0 (by decide)) u104 104),(R XgH u84 84)⟩,⟨(R u93 Xkg 93),(R (zp true [7,19,41] [] 0 0 (by decide)) u84 84),(R u93 Xkg 93),(R u93 Xkg 93)⟩,⟨(R Xac u104 104),(zp true [14,55,62] [] 0 0 (by decide)),(R Xac u104 104),(R Xac u104 104)⟩,⟨(R u62 Xkh 62),(zp false [5,57] [46] 0 1 (by decide)),(R u62 Xkh 62),(R u62 Xkh 62)⟩⟩,⟨⟨Xvk,(zc 1 (by decide)),(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u104 104),Xvk⟩,⟨Xcb,(zp true [11,14,59] [] 0 0 (by decide)),Xcb,Xcb⟩,⟨(R Xcf u108 108),(R (zp true [21,25,62] [] 0 0 (by decide)) u22 22),(R Xcf u108 108),(R Xcf u108 108)⟩,⟨Xki,Xrk,Xki,Xki⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(R (zp true [14,19] [32] 0 1 (by decide)) u84 84),(R (R (zp false [18,54,63] [] 0 0 (by decide)) u64 64) u128 128),bk43.1.1.1.2.1.2⟩,⟨(R u62 (R u30 Xkj 30) 62),(R (R (R (R Xqx u23 23) u78 78) u84 84) u87 87),(R u62 (R u30 Xkj 30) 62),(R u62 (R u30 Xkj 30) 62)⟩,⟨(R u62 Xkk 62),(R (R (zp true [22,41,55] [] 0 0 (by decide)) u23 23) u87 87),(R u62 Xkk 62),(R u62 Xkk 62)⟩,⟨(R u109 (R u93 Xer 93) 109),(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),(R u109 (R u93 Xer 93) 109),(R u109 (R u93 Xer 93) 109)⟩⟩⟩,⟨⟨⟨Xgq,(zb 20 2 (by decide)),(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),Xgq⟩,⟨(R u113 Xkl 113),(zp true [31,62] [16] 0 0 (by decide)),(R u113 Xkl 113),(R u113 Xkl 113)⟩,⟨Xaa,(R (R (R (zp true [14,21,22] [] 0 0 (by decide)) u22 22) u23 23) u87 87),Xaa,Xaa⟩,⟨Xkm,Xtz,Xkm,Xkm⟩⟩,⟨⟨Xvm,(zb 42 0 (by decide)),(R (R (R (zp false [6,27,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),Xvm⟩,⟨(R Xkn u94 94),(R (R (zp true [7,22,47] [] 0 0 (by decide)) u23 23) u87 87),(R Xkn u94 94),(R Xkn u94 94)⟩,⟨Xko,(R (zp true [19,25,31] [] 0 0 (by decide)) u84 84),Xko,Xko⟩,⟨Xkp,(zp false [6,54] [46] 0 1 (by decide)),Xkp,Xkp⟩⟩,⟨⟨XdC,(zp true [31] [16,32] 0 1 (by decide)),(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),XdC⟩,⟨Xkq,(R (zp true [11,21,59] [] 0 0 (by decide)) u22 22),Xkq,Xkq⟩,⟨Xkr,(R (zp true [21,47,55] [] 0 0 (by decide)) u22 22),Xkr,Xkr⟩,⟨Xks,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),Xks,Xks⟩⟩,⟨⟨(R Xvn u16 16),(R (R (R (zp true [19,22] [32] 0 1 (by decide)) u23 23) u84 84) u87 87),XsP,(R Xvn u16 16)⟩,⟨(R u93 Xbg 93),(R (R (R Xqy u23 23) u78 78) u87 87),(R u93 Xbg 93),(R u93 Xbg 93)⟩,⟨Xej,(zp true [25,31,37] [] 0 0 (by decide)),Xej,Xej⟩,⟨(R Xkt u128 128),(R (zp false [39,51] [40] 1 0 (by decide)) u104 104),(R Xkt u128 128),(R Xkt u128 128)⟩⟩⟩,⟨⟨⟨XdV,(zb 26 2 (by decide)),(R (R XqL u64 64) u128 128),XdV⟩,⟨Xku,(zp true [47,62] [32] 0 1 (by decide)),Xku,Xku⟩,⟨(R (R Xaf u104 104) u108 108),(R (R (zp true [14,22,47] [] 0 0 (by decide)) u23 23) u87 87),(R (R Xaf u104 104) u108 108),(R (R Xaf u104 104) u108 108)⟩,⟨Xed,(zp false [3,30] [46] 0 1 (by decide)),Xed,Xed⟩⟩,⟨⟨(R Xvo u78 78),(zb 48 2 (by decide)),(zp false [9,18,23] [] 0 0 (by decide)),(R Xvo u78 78)⟩,⟨(R (R Xkv u84 84) u87 87),(zp true [7,31,35] [] 0 0 (by decide)),(R (R Xkv u84 84) u87 87),(R (R Xkv u84 84) u87 87)⟩,⟨Xkw,(R (zp true [19,31,55] [] 0 0 (by decide)) u84 84),Xkw,Xkw⟩,⟨(R Xkx u87 87),(zp false [9,30] [46] 0 1 (by decide)),(R Xkx u87 87),(R Xkx u87 87)⟩⟩,⟨⟨Xvp,(R (zp true [11,21] [16] 0 0 (by decide)) u22 22),(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),Xvp⟩,⟨Xky,(zp true [11,25,62] [] 0 0 (by decide)),Xky,Xky⟩,⟨Xkz,(R (R (zp true [22,26,35] [] 0 0 (by decide)) u23 23) u87 87),Xkz,Xkz⟩,⟨Xgm,(zp false [20,51] [46] 0 1 (by decide)),Xgm,Xgm⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(R (zp true [21,26] [32] 0 1 (by decide)) u22 22),(R (R (R (R (zp false [27,39,63] [] 0 0 (by decide)) u64 64) u92 92) u104 104) u128 128),bk45.1.1.1.1.2.2⟩,⟨(R (R (R Xbn u92 92) u94 94) u128 128),(R (zp true [13,25,47] [] 0 0 (by decide)) u78 78),(R (R (R Xbn u92 92) u94 94) u128 128),(R (R (R Xbn u92 92) u94 94) u128 128)⟩,⟨Xex,(zp true [26,31,47] [] 0 0 (by decide)),Xex,Xex⟩,⟨Xcy,(zp false [53,54] [40] 1 0 (by decide)),Xcy,Xcy⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 9 5 (by decide)),(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.1⟩,⟨Xvs,(R (R (zp true [22,41] [16] 0 0 (by decide)) u23 23) u87 87),(R (R (R (zp false [39,57,63] [] 0 0 (by decide)) u64 64) u104 104) u128 128),Xvs⟩,⟨XkA,(R XrM u78 78),XkA,XkA⟩,⟨XgI,(zp true [31,37,47] [] 0 0 (by decide)),XgI,XgI⟩⟩,⟨⟨Xvt,(zb 33 4 (by decide)),(R (R XtC u64 64) u128 128),Xvt⟩,⟨Xcj,(R XsW u78 78),Xcj,Xcj⟩,⟨XaM,(zp true [14,31,62] [] 0 0 (by decide)),XaM,XaM⟩,⟨XeC,(zp false [5,18] [46] 0 1 (by decide)),XeC,XeC⟩⟩,⟨⟨(R Xec u87 87),(zb 56 2 (by decide)),(R XrO u16 16),(R Xec u87 87)⟩,⟨(R u30 XkB 30),(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),(R u30 XkB 30),(R u30 XkB 30)⟩,⟨XkC,(R (R (R (zp true [21,22,26] [] 0 0 (by decide)) u22 22) u23 23) u87 87),XkC,XkC⟩,⟨Xgj,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),Xgj,Xgj⟩⟩,⟨⟨(R Xvu u78 78),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R (zp false [18,23,39] [] 0 0 (by decide)) u104 104),(R Xvu u78 78)⟩,⟨XkD,(R (R (zp true [13,14,21] [] 0 0 (by decide)) u22 22) u78 78),XkD,XkD⟩,⟨Xeg,(R (R (zp true [22,35,62] [] 0 0 (by decide)) u23 23) u87 87),Xeg,Xeg⟩,⟨(R (R (R XfN u92 92) u108 108) u128 128),(zp false [24,33] [46] 0 1 (by decide)),(R (R (R XfN u92 92) u108 108) u128 128),(R (R (R XfN u92 92) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨Xfd,(zb 14 5 (by decide)),(R Xtp u92 92),Xfd⟩,⟨Xco,(zp true [26,31] [32] 0 1 (by decide)),Xco,Xco⟩,⟨XkE,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),XkE,XkE⟩,⟨XkF,(zp true [31,59,62] [] 0 0 (by decide)),XkF,XkF⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zb 37 4 (by decide)),(R (R (zp false [5,54,63] [] 0 0 (by decide)) u64 64) u128 128),bk1.2.2.1.2.1.1⟩,⟨XkG,(R (R (R (zp true [7,21,22] [] 0 0 (by decide)) u22 22) u23 23) u87 87),XkG,XkG⟩,⟨Xah,(R (R (R (zp true [19,22,25] [] 0 0 (by decide)) u23 23) u84 84) u87 87),Xah,Xah⟩,⟨XkH,(R (zp false [6,15] [40] 1 0 (by decide)) u16 16),XkH,XkH⟩⟩,⟨⟨Xvw,(zb 61 3 (by decide)),(R (R (R (zp false [15,23,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xvw⟩,⟨(R (R XbG u92 92) u94 94),(R (zp true [11,19,31] [] 0 0 (by decide)) u84 84),(R (R XbG u92 92) u94 94),(R (R XbG u92 92) u94 94)⟩,⟨XkI,(R (zp true [21,26,55] [] 0 0 (by decide)) u22 22),XkI,XkI⟩,⟨Xda,(zp false [17,30] [46] 0 1 (by decide)),Xda,Xda⟩⟩,⟨⟨Xdg,(R (R (zp true [14,22] [32] 0 1 (by decide)) u23 23) u87 87),(R (R (zp false [23,27,39] [] 0 0 (by decide)) u92 92) u104 104),Xdg⟩,⟨XkJ,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u84 84),XkJ,XkJ⟩,⟨XdG,(R (R (zp true [22,47,59] [] 0 0 (by decide)) u23 23) u87 87),XdG,XdG⟩,⟨(R u62 (R u30 XkK 30) 62),(R (R (R (zp false [27,63] [40] 1 0 (by decide)) u64 64) u92 92) u128 128),(R u62 (R u30 XkK 30) 62),(R u62 (R u30 XkK 30) 62)⟩⟩⟩,⟨⟨⟨XgD,(zb 23 0 (by decide)),(R (zp false [3,39,51] [] 0 0 (by decide)) u104 104),XgD⟩,⟨(R XkL u22 22),(zp true [35,38] [32] 0 1 (by decide)),(R XkL u22 22),(R XkL u22 22)⟩,⟨XkM,(R (zp true [14,21,37] [] 0 0 (by decide)) u22 22),XkM,XkM⟩,⟨XeM,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),XeM,XeM⟩⟩,⟨⟨(R Xvx u22 22),(zb 44 1 (by decide)),(R (R (zp false [6,53,63] [] 0 0 (by decide)) u64 64) u128 128),(R Xvx u22 22)⟩,⟨XkN,(zp true [7,25,26] [] 0 0 (by decide)),XkN,XkN⟩,⟨(R XaO u104 104),(R (zp true [19,26,31] [] 0 0 (by decide)) u84 84),(R XaO u104 104),(R XaO u104 104)⟩,⟨XkO,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),XkO,XkO⟩⟩,⟨⟨(R Xvy u104 104),(R (R (zp true [7,22] [32] 0 1 (by decide)) u23 23) u87 87),(R (R (R (R Xru u16 16) u64 64) u104 104) u128 128),(R Xvy u104 104)⟩,⟨XkP,(R (R (zp true [11,22,31] [] 0 0 (by decide)) u23 23) u87 87),XkP,XkP⟩,⟨(R (R u107 XaS 107) u108 108),(R (zp true [21,55,62] [] 0 0 (by decide)) u22 22),(R (R u107 XaS 107) u108 108),(R (R u107 XaS 107) u108 108)⟩,⟨Xeo,(R (zp false [18,39] [46] 0 1 (by decide)) u104 104),Xeo,Xeo⟩⟩,⟨⟨Xft,(R (zp true [19,31] [32] 0 1 (by decide)) u84 84),(R (R Xtb u64 64) u128 128),Xft⟩,⟨(R XkQ u87 87),(R (R (R XtE u23 23) u78 78) u87 87),(R XkQ u87 87),(R XkQ u87 87)⟩,⟨(R (R XkR u16 16) u64 64),(zp true [25,31,59] [] 0 0 (by decide)),(R (R XkR u16 16) u64 64),(R (R XkR u16 16) u64 64)⟩,⟨XkS,(R (zp false [39,54] [46] 0 1 (by decide)) u104 104),XkS,XkS⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 29 1 (by decide)),(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),bk65.2.1.1.2.2.1⟩,⟨(R (R XcH u84 84) u87 87),(R (zp true [7,11,21] [] 0 0 (by decide)) u22 22),(R (R XcH u84 84) u87 87),(R (R XcH u84 84) u87 87)⟩,⟨XkT,(zp true [14,25,26] [] 0 0 (by decide)),XkT,XkT⟩,⟨XkU,(zp false [3,51] [46] 0 1 (by decide)),XkU,XkU⟩⟩,⟨⟨(R XgK u78 78),(zb 51 1 (by decide)),(R (zp false [9,27,33] [] 0 0 (by decide)) u92 92),(R XgK u78 78)⟩,⟨(R XkV u29 29),(zp true [7,31,62] [] 0 0 (by decide)),(R XkV u29 29),(R XkV u29 29)⟩,⟨XbJ,(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),XbJ,XbJ⟩,⟨XeH,(zp false [9,51] [40] 1 0 (by decide)),XeH,XeH⟩⟩,⟨⟨XvA,(zp true [11,26] [32] 0 1 (by decide)),(R (R XsV u64 64) u128 128),XvA⟩,⟨XkW,(zp true [11,26,59] [] 0 0 (by decide)),XkW,XkW⟩,⟨XkX,(R (R (zp true [22,26,47] [] 0 0 (by decide)) u23 23) u87 87),XkX,XkX⟩,⟨XfA,(zp false [23,24] [40] 1 0 (by decide)),XfA,XfA⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [21,59] [32] 0 0 (by decide)) u22 22),(R (R (R XrP u64 64) u92 92) u128 128),bk109.1.1.1.1.2⟩,⟨(R u49 XkY 49),(R XrB u78 78),(R u49 XkY 49),(R u49 XkY 49)⟩,⟨XkZ,(zp true [26,35,41] [] 0 0 (by decide)),XkZ,XkZ⟩,⟨Xla,(R (R Xsv u64 64) u128 128),Xla,Xla⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 11 3 (by decide)),(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),bk65.1.1.1.2.2.2⟩,⟨Xdk,(R (R (zp true [22,55] [32] 0 1 (by decide)) u23 23) u87 87),(R (R (zp false [51,57,63] [] 0 0 (by decide)) u64 64) u128 128),Xdk⟩,⟨Xlb,(R Xtw u78 78),Xlb,Xlb⟩,⟨Xlc,(zp true [31,38,41] [] 0 0 (by decide)),Xlc,Xlc⟩⟩,⟨⟨Xfv,(zb 34 5 (by decide)),(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),Xfv⟩,⟨Xcl,(zp true [7,14,35] [] 0 0 (by decide)),Xcl,Xcl⟩,⟨Xld,(zp true [14,35,62] [] 0 0 (by decide)),Xld,Xld⟩,⟨Xle,(zp false [5,33] [46] 0 1 (by decide)),Xle,Xle⟩⟩,⟨⟨(R XvD u87 87),(zb 59 0 (by decide)),(R (R Xrf u16 16) u92 92),(R XvD u87 87)⟩,⟨(R u30 Xlf 30),(R (zp true [11,14,21] [] 0 0 (by decide)) u22 22),(R u30 Xlf 30),(R u30 Xlf 30)⟩,⟨Xbu,(R (R (R (zp true [21,22,41] [] 0 0 (by decide)) u22 22) u23 23) u87 87),Xbu,Xbu⟩,⟨(R Xgw u128 128),(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),(R Xgw u128 128),(R Xgw u128 128)⟩⟩,⟨⟨(R XvE u78 78),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R (zp false [18,27,54] [] 0 0 (by decide)) u92 92),(R XvE u78 78)⟩,⟨(R (R u93 Xbl 93) u94 94),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R (R u93 Xbl 93) u94 94),(R (R u93 Xbl 93) u94 94)⟩,⟨Xlg,(R (R (zp true [22,37,55] [] 0 0 (by decide)) u23 23) u87 87),Xlg,Xlg⟩,⟨Xlh,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),Xlh,Xlh⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 17 3 (by decide)),(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),bk1.1.2.2.1.2.2⟩,⟨(R Xli u78 78),(zp true [26,47] [32] 0 1 (by decide)),(R Xli u78 78),(R Xli u78 78)⟩,⟨Xlj,(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),Xlj,Xlj⟩,⟨Xlk,(zp true [38,41,62] [] 0 0 (by decide)),Xlk,Xlk⟩⟩,⟨⟨XfX,(zb 38 4 (by decide)),(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),XfX⟩,⟨Xll,(R (zp true [7,21,59] [] 0 0 (by decide)) u22 22),Xll,Xll⟩,⟨Xlm,(R (R (R (zp true [19,22,37] [] 0 0 (by decide)) u23 23) u84 84) u87 87),Xlm,Xlm⟩,⟨Xln,(zp false [6,18] [40] 1 0 (by decide)),Xln,Xln⟩⟩,⟨⟨(R XvG u16 16),(zb 62 1 (by decide)),(R (R XtV u16 16) u92 92),(R XvG u16 16)⟩,⟨Xlo,(R (zp true [11,19,59] [] 0 0 (by decide)) u84 84),Xlo,Xlo⟩,⟨Xlp,(R (zp true [21,35,59] [] 0 0 (by decide)) u22 22),Xlp,Xlp⟩,⟨(R u62 Xlq 62),(R (zp false [17,39] [46] 0 1 (by decide)) u104 104),(R u62 Xlq 62),(R u62 Xlq 62)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [14,35] [32] 0 1 (by decide)),(R (R (R (zp false [23,27,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),bk107.1.1.2.1.2.1⟩,⟨(R (R Xlr u23 23) u29 29),(R (R (zp true [13,19,59] [] 0 0 (by decide)) u78 78) u84 84),(R (R Xlr u23 23) u29 29),(R (R Xlr u23 23) u29 29)⟩,⟨(R u45 XgE 45),(R (R (zp true [22,59,62] [] 0 0 (by decide)) u23 23) u87 87),(R u45 XgE 45),(R u45 XgE 45)⟩,⟨Xls,(R (R (zp false [30,63] [40] 1 0 (by decide)) u64 64) u128 128),Xls,Xls⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 23 4 (by decide)),(R (R Xth u64 64) u128 128),bk1.2.1.2.1.1⟩,⟨Xlt,(zp true [37,41] [32] 0 1 (by decide)),Xlt,Xlt⟩,⟨Xlu,(R (zp true [14,21,62] [] 0 0 (by decide)) u22 22),Xlu,Xlu⟩,⟨Xlv,(zp false [3,18] [40] 1 0 (by decide)),Xlv,Xlv⟩⟩,⟨⟨XvJ,XqC,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),XvJ⟩,⟨(R (R Xlw u22 22) u23 23),(zp true [7,25,55] [] 0 0 (by decide)),(R (R Xlw u22 22) u23 23),(R (R Xlw u22 22) u23 23)⟩,⟨Xav,(R (zp true [19,26,47] [] 0 0 (by decide)) u84 84),Xav,Xav⟩,⟨Xfu,(zp false [9,18] [40] 1 0 (by decide)),Xfu,Xfu⟩⟩,⟨⟨bk1.2.2.2.2.2.2,(zp true [7,35] [32] 0 1 (by decide)),(R (R (R XqM u16 16) u64 64) u128 128),bk1.2.2.2.2.2.2⟩,⟨Xlx,(R (R (zp true [11,22,41] [] 0 0 (by decide)) u23 23) u87 87),Xlx,Xlx⟩,⟨Xly,(R (R (zp true [22,25,37] [] 0 0 (by decide)) u23 23) u87 87),Xly,Xly⟩,⟨(R Xlz u126 126),(zp false [18,53] [46] 0 1 (by decide)),(R Xlz u126 126),(R Xlz u126 126)⟩⟩,⟨⟨(R XvL u108 108),(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),(R (R (zp false [24,57,63] [] 0 0 (by decide)) u64 64) u128 128),(R XvL u108 108)⟩,⟨(R u30 XlA 30),(R (R (R XtS u23 23) u78 78) u87 87),(R u30 XlA 30),(R u30 XlA 30)⟩,⟨(R (R XlB u108 108) u128 128),(zp true [25,41,59] [] 0 0 (by decide)),(R (R XlB u108 108) u128 128),(R (R XlB u108 108) u128 128)⟩,⟨XlC,(R (R (R (zp false [39,63] [46] 0 1 (by decide)) u64 64) u104 104) u128 128),XlC,XlC⟩⟩⟩,⟨⟨⟨XvM,(zb 30 0 (by decide)),(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u104 104),XvM⟩,⟨XcB,(zp true [7,11,59] [] 0 0 (by decide)),XcB,XcB⟩,⟨Xbi,(zp true [14,26,31] [] 0 0 (by decide)),Xbi,Xbi⟩,⟨(R Xdq u84 84),(zp false [3,54] [46] 0 1 (by decide)),(R Xdq u84 84),(R Xdq u84 84)⟩⟩,⟨⟨Xdb,(zb 53 0 (by decide)),(R (zp false [9,33,39] [] 0 0 (by decide)) u104 104),Xdb⟩,⟨XlD,(zp true [7,59,62] [] 0 0 (by decide)),XlD,XlD⟩,⟨XlE,(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),XlE,XlE⟩,⟨XdY,(zp false [9,54] [40] 1 0 (by decide)),XdY,XdY⟩⟩,⟨⟨XvN,(zp true [11,41] [32] 0 1 (by decide)),(R XqE u92 92),XvN⟩,⟨XaV,(zp true [11,31,38] [] 0 0 (by decide)),XaV,XaV⟩,⟨XlF,(R (R (zp true [22,31,35] [] 0 0 (by decide)) u23 23) u87 87),XlF,XlF⟩,⟨XlG,(zp false [23,30] [46] 0 1 (by decide)),XlG,XlG⟩⟩,⟨⟨(R u30 XvO 30),(R (R (zp true [22,25] [32] 0 1 (by decide)) u23 23) u87 87),(R (R XsK u64 64) u128 128),(R u30 XvO 30)⟩,⟨XlH,(R Xsu u78 78),XlH,XlH⟩,⟨XlI,(zp true [26,38,59] [] 0 0 (by decide)),XlI,XlI⟩,⟨XlJ,(R (R (zp false [54,63] [46] 0 1 (by decide)) u64 64) u128 128),XlJ,XlJ⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 7 5 (by decide)),(zp false [3,5,23] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨XvQ,(R (R (zp true [22,31] [16] 1 0 (by decide)) u23 23) u87 87),(R (R Xrh u64 64) u128 128),XvQ⟩,⟨XlK,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),XlK,XlK⟩,⟨XlL,(zp true [31,35,38] [] 0 0 (by decide)),XlL,XlL⟩⟩,⟨⟨Xfh,(zb 31 0 (by decide)),(R XtO u104 104),Xfh⟩,⟨XlM,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),XlM,XlM⟩,⟨XlN,(zp true [14,26,59] [] 0 0 (by decide)),XlN,XlN⟩,⟨XlO,(R (R (zp false [3,63] [46] 0 1 (by decide)) u64 64) u128 128),XlO,XlO⟩⟩,⟨⟨XvR,XgP,(R (R (zp false [9,51,63] [] 0 0 (by decide)) u64 64) u128 128),XvR⟩,⟨(R u93 XlP 93),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R u93 XlP 93),(R u93 XlP 93)⟩,⟨(R u45 XlQ 45),(R (zp true [19,38,59] [] 0 0 (by decide)) u84 84),(R u45 XlQ 45),(R u45 XlQ 45)⟩,⟨Xfk,(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),Xfk,Xfk⟩⟩,⟨⟨XfO,(R (R (zp true [13,19] [32] 0 1 (by decide)) u78 78) u84 84),(R (zp false [17,39,51] [] 0 0 (by decide)) u104 104),XfO⟩,⟨XlR,(zp true [11,31,62] [] 0 0 (by decide)),XlR,XlR⟩,⟨XbE,(R (R (zp true [22,31,55] [] 0 0 (by decide)) u23 23) u87 87),XbE,XbE⟩,⟨(R XlS u64 64),(zp false [23,53] [40] 1 0 (by decide)),(R XlS u64 64),(R XlS u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 13 2 (by decide)),Xtc,bk65.1.1.2.2.2.2⟩,⟨XcJ,(zp true [25,31] [32] 0 1 (by decide)),XcJ,XcJ⟩,⟨Xbv,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Xbv,Xbv⟩,⟨XfY,(zp true [31,41,59] [] 0 0 (by decide)),XfY,XfY⟩⟩,⟨⟨XeI,(zb 35 4 (by decide)),(R (R XqR u64 64) u128 128),XeI⟩,⟨(R (R (R XlT u22 22) u23 23) u29 29),(R (zp true [7,19,35] [] 0 0 (by decide)) u84 84),(R (R (R XlT u22 22) u23 23) u29 29),(R (R (R XlT u22 22) u23 23) u29 29)⟩,⟨XaU,(zp true [14,47,55] [] 0 0 (by decide)),XaU,XaU⟩,⟨XcT,(zp false [5,54] [40] 1 0 (by decide)),XcT,XcT⟩⟩,⟨⟨XvT,(zb 59 4 (by decide)),(R (R (R Xtd u16 16) u64 64) u128 128),XvT⟩,⟨(R u30 XlU 30),(zp true [11,14,35] [] 0 0 (by decide)),(R u30 XlU 30),(R u30 XlU 30)⟩,⟨(R Xax u108 108),(R (zp true [21,25,47] [] 0 0 (by decide)) u22 22),(R Xax u108 108),(R Xax u108 108)⟩,⟨XlV,(R (R (R XqZ u16 16) u64 64) u128 128),XlV,XlV⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),(R (zp false [18,39,54] [] 0 0 (by decide)) u104 104),bk43.1.1.1.1.2.2⟩,⟨(R u93 XbX 93),(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),(R u93 XbX 93),(R u93 XbX 93)⟩,⟨XlW,(R (R XtI u23 23) u87 87),XlW,XlW⟩,⟨XlX,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),XlX,XlX⟩⟩⟩,⟨⟨⟨Xes,(zb 18 4 (by decide)),(R (R (zp false [3,23,63] [] 0 0 (by decide)) u64 64) u128 128),Xes⟩,⟨(R u49 XlY 49),(zp true [31,41] [32] 0 1 (by decide)),(R u49 XlY 49),(R u49 XlY 49)⟩,⟨XlZ,(R (zp true [14,19,55] [] 0 0 (by decide)) u84 84),XlZ,XlZ⟩,⟨Xma,(zp false [3] [40,46] 1 0 (by decide)),Xma,Xma⟩⟩,⟨⟨Xgk,(zb 41 3 (by decide)),(R (zp false [6,23,39] [] 0 0 (by decide)) u104 104),Xgk⟩,⟨(R Xmb u94 94),(R (R Xrz u23 23) u87 87),(R Xmb u94 94),(R Xmb u94 94)⟩,⟨Xmc,(R (R (R (zp true [19,22,59] [] 0 0 (by decide)) u23 23) u84 84) u87 87),Xmc,Xmc⟩,⟨(R Xgg u126 126),(R (zp false [6,39] [46] 0 1 (by decide)) u104 104),(R Xgg u126 126),(R Xgg u126 126)⟩⟩,⟨⟨Xgn,(R (zp true [19] [16,32] 0 1 (by decide)) u84 84),(R (R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xgn⟩,⟨Xmd,(R (zp true [11,21,37] [] 0 0 (by decide)) u22 22),Xmd,Xmd⟩,⟨Xak,(R (zp true [21,37,62] [] 0 0 (by decide)) u22 22),Xak,Xak⟩,⟨Xme,(R (R XrA u64 64) u128 128),Xme,Xme⟩⟩,⟨⟨XvV,(R (R (R (zp true [19,22] [16] 0 0 (by decide)) u23 23) u84 84) u87 87),(R Xrc u104 104),XvV⟩,⟨XaE,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u22 22) u78 78),XaE,XaE⟩,⟨(R u109 XeU 109),(zp true [25,26,59] [] 0 0 (by decide)),(R u109 XeU 109),(R u109 XeU 109)⟩,⟨(R Xmf u64 64),(zp false [33,57] [40] 1 0 (by decide)),(R Xmf u64 64),(R Xmf u64 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 24 4 (by decide)),(zp false [5,6,23] [] 0 0 (by decide)),bk1.2.1.1.1.2.2⟩,⟨(R Xmg u23 23),(zp true [41,55] [32] 0 1 (by decide)),(R Xmg u23 23),(R Xmg u23 23)⟩,⟨(R (R Xbb u104 104) u108 108),(R (R (zp true [14,22,37] [] 0 0 (by decide)) u23 23) u87 87),(R (R Xbb u104 104) u108 108),(R (R Xbb u104 104) u108 108)⟩,⟨Xdc,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),Xdc,Xdc⟩⟩,⟨⟨XvX,(zb 47 5 (by decide)),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),XvX⟩,⟨Xmh,(zp true [7,26,37] [] 0 0 (by decide)),Xmh,Xmh⟩,⟨Xmi,(R (zp true [19,31,38] [] 0 0 (by decide)) u84 84),Xmi,Xmi⟩,⟨Xmj,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Xmj,Xmj⟩⟩,⟨⟨XdP,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Xsz,XdP⟩,⟨(R XbV u92 92),(zp true [11,25,26] [] 0 0 (by decide)),(R XbV u92 92),(R XbV u92 92)⟩,⟨Xmk,(R (R (zp true [22,25,59] [] 0 0 (by decide)) u23 23) u87 87),Xmk,Xmk⟩,⟨Xml,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),Xml,Xml⟩⟩,⟨⟨XvY,(R (R (R (zp true [21,22] [32] 0 0 (by decide)) u22 22) u23 23) u87 87),(R (R (R XrE u64 64) u92 92) u128 128),XvY⟩,⟨(R (R (R XaJ u92 92) u94 94) u128 128),(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),(R (R (R XaJ u92 92) u94 94) u128 128),(R (R (R XaJ u92 92) u94 94) u128 128)⟩,⟨Xmm,(zp true [26,31,37] [] 0 0 (by decide)),Xmm,Xmm⟩,⟨XgT,(zp false [51,57] [46] 0 1 (by decide)),XgT,XgT⟩⟩⟩⟩,⟨⟨⟨⟨XcQ,(zb 9 2 (by decide)),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),XcQ⟩,⟨(R XvZ u16 16),(R (R (zp true [22,35] [32] 0 1 (by decide)) u23 23) u87 87),(R XtL u104 104),(R XvZ u16 16)⟩,⟨Xar,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Xar,Xar⟩,⟨Xmn,(zp true [31,35,62] [] 0 0 (by decide)),Xmn,Xmn⟩⟩,⟨⟨Xwa,(zb 33 0 (by decide)),(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),Xwa⟩,⟨Xcx,(R Xrj u78 78),Xcx,Xcx⟩,⟨XbM,(zp true [14,31,38] [] 0 0 (by decide)),XbM,XbM⟩,⟨Xmo,(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),Xmo,Xmo⟩⟩,⟨⟨Xwb,(zb 55 4 (by decide)),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Xwb⟩,⟨Xmp,(R XrK u78 78),Xmp,Xmp⟩,⟨(R u109 Xmq 109),(R (zp true [19,47,62] [] 0 0 (by decide)) u84 84),(R u109 Xmq 109),(R u109 Xmq 109)⟩,⟨(R Xmr u64 64),(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),(R Xmr u64 64),(R Xmr u64 64)⟩⟩,⟨⟨Xwc,(R (R (R Xqv u23 23) u78 78) u87 87),(R (R XrJ u64 64) u128 128),Xwc⟩,⟨Xms,(zp true [11,47,59] [] 0 0 (by decide)),Xms,Xms⟩,⟨XeR,(R (R (zp true [22,35,41] [] 0 0 (by decide)) u23 23) u87 87),XeR,XeR⟩,⟨(R Xmt u64 64),(R (R XsO u64 64) u128 128),(R Xmt u64 64),(R Xmt u64 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 14 2 (by decide)),(zp false [3,17,54] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Xcu,(zp true [25,59] [32] 0 1 (by decide)),Xcu,Xcu⟩,⟨Xmu,(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),Xmu,Xmu⟩,⟨Xfm,(zp true [31,47,62] [] 0 0 (by decide)),Xfm,Xfm⟩⟩,⟨⟨(R XcY u84 84),(zb 37 1 (by decide)),(R (R (R XrL u64 64) u104 104) u128 128),(R XcY u84 84)⟩,⟨(R u93 Xmv 93),(R (zp true [7,19,47] [] 0 0 (by decide)) u84 84),(R u93 Xmv 93),(R u93 Xmv 93)⟩,⟨(R XaC u104 104),(zp true [14,59,62] [] 0 0 (by decide)),(R XaC u104 104),(R XaC u104 104)⟩,⟨(R u62 Xmw 62),(R (R (zp false [5,63] [40] 1 0 (by decide)) u64 64) u128 128),(R u62 Xmw 62),(R u62 Xmw 62)⟩⟩,⟨⟨Xwe,XqN,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),Xwe⟩,⟨Xab,(zp true [11,14,62] [] 0 0 (by decide)),Xab,Xab⟩,⟨Xmx,(R (zp true [21,26,35] [] 0 0 (by decide)) u22 22),Xmx,Xmx⟩,⟨XgJ,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),XgJ,XgJ⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [14,21] [16] 1 0 (by decide)) u22 22),(R (R Xrm u64 64) u128 128),bk43.1.1.1.2.2.1⟩,⟨(R u62 (R u30 Xmy 30) 62),(R (R (zp true [13,19,26] [] 0 0 (by decide)) u78 78) u84 84),(R u62 (R u30 Xmy 30) 62),(R u62 (R u30 Xmy 30) 62)⟩,⟨Xmz,(R (R (zp true [22,41,59] [] 0 0 (by decide)) u23 23) u87 87),Xmz,Xmz⟩,⟨(R u109 (R u93 Xfq 93) 109),(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),(R u109 (R u93 Xfq 93) 109),(R u109 (R u93 Xfq 93) 109)⟩⟩⟩,⟨⟨⟨XdF,(zb 20 3 (by decide)),(R (R (R XtN u64 64) u92 92) u128 128),XdF⟩,⟨(R u113 XmA 113),(zp true [31,62] [16] 1 0 (by decide)),(R u113 XmA 113),(R u113 XmA 113)⟩,⟨XmB,(R (zp true [14,21,25] [] 0 0 (by decide)) u22 22),XmB,XmB⟩,⟨XmC,(zp false [3,6] [46] 0 1 (by decide)),XmC,XmC⟩⟩,⟨⟨Xwg,(zb 42 1 (by decide)),(R (R (zp false [6,33,63] [] 0 0 (by decide)) u64 64) u128 128),Xwg⟩,⟨(R XmD u94 94),(R (R (zp true [7,22,55] [] 0 0 (by decide)) u23 23) u87 87),(R XmD u94 94),(R XmD u94 94)⟩,⟨XmE,(R (zp true [19,25,35] [] 0 0 (by decide)) u84 84),XmE,XmE⟩,⟨XmF,(zp false [6,57] [40] 1 0 (by decide)),XmF,XmF⟩⟩,⟨⟨XeB,(zp true [7,11] [32] 0 1 (by decide)),(R (R (R (zp false [15,33,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),XeB⟩,⟨XmG,(R (zp true [11,21,62] [] 0 0 (by decide)) u22 22),XmG,XmG⟩,⟨Xbo,(R (zp true [21,47,59] [] 0 0 (by decide)) u22 22),Xbo,Xbo⟩,⟨XmH,(R XqQ u92 92),XmH,XmH⟩⟩,⟨⟨(R Xwh u16 16),(R (zp true [19,25] [32] 0 1 (by decide)) u84 84),XtH,(R Xwh u16 16)⟩,⟨(R u93 XmI 93),(R (R (R (zp true [13,22,26] [] 0 0 (by decide)) u23 23) u78 78) u87 87),(R u93 XmI 93),(R u93 XmI 93)⟩,⟨(R XmJ u64 64),(zp true [25,31,41] [] 0 0 (by decide)),(R XmJ u64 64),(R XmJ u64 64)⟩,⟨(R XgC u128 128),(R (zp false [39,53] [40] 1 0 (by decide)) u104 104),(R XgC u128 128),(R XgC u128 128)⟩⟩⟩,⟨⟨⟨XeT,(zb 26 4 (by decide)),(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),XeT⟩,⟨XmK,(zp true [55,62] [32] 0 1 (by decide)),XmK,XmK⟩,⟨XmL,(R (R (zp true [14,22,55] [] 0 0 (by decide)) u23 23) u87 87),XmL,XmL⟩,⟨XmM,(zp false [3,33] [40] 1 0 (by decide)),XmM,XmM⟩⟩,⟨⟨Xwi,(zb 48 3 (by decide)),(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),Xwi⟩,⟨(R (R Xbp u84 84) u87 87),(zp true [7,31,37] [] 0 0 (by decide)),(R (R Xbp u84 84) u87 87),(R (R Xbp u84 84) u87 87)⟩,⟨XaD,(R (zp true [19,31,59] [] 0 0 (by decide)) u84 84),XaD,XaD⟩,⟨(R XmN u87 87),(zp false [9,33] [40] 1 0 (by decide)),(R XmN u87 87),(R XmN u87 87)⟩⟩,⟨⟨Xwj,(R (zp true [11,21] [16] 1 0 (by decide)) u22 22),(R (zp false [17,23,39] [] 0 0 (by decide)) u104 104),Xwj⟩,⟨XmO,(zp true [11,26,31] [] 0 0 (by decide)),XmO,XmO⟩,⟨XmP,(R (R (zp true [22,26,37] [] 0 0 (by decide)) u23 23) u87 87),XmP,XmP⟩,⟨XmQ,(zp false [20,57] [46] 0 1 (by decide)),XmQ,XmQ⟩⟩,⟨⟨bk45.1.1.2.1.1,(R (zp true [21,37] [32] 0 1 (by decide)) u22 22),(R (zp false [27,51,57] [] 0 0 (by decide)) u92 92),bk45.1.1.2.1.1⟩,⟨XmR,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),XmR,XmR⟩,⟨Xfw,(zp true [26,31,55] [] 0 0 (by decide)),Xfw,Xfw⟩,⟨XgS,(zp false [53,54] [46] 0 1 (by decide)),XgS,XgS⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 11 0 (by decide)),(zp false [3,9,54] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Xwm,(R (R (zp true [22,41] [32] 0 0 (by decide)) u23 23) u87 87),Xsm,Xwm⟩,⟨XmS,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),XmS,XmS⟩,⟨XmT,(zp true [31,37,55] [] 0 0 (by decide)),XmT,XmT⟩⟩,⟨⟨Xew,(zb 33 5 (by decide)),(R Xrl u92 92),Xew⟩,⟨Xcr,(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),Xcr,Xcr⟩,⟨Xbq,(zp true [14,35,41] [] 0 0 (by decide)),Xbq,Xbq⟩,⟨XfC,(zp false [5,23] [40] 1 0 (by decide)),XfC,XfC⟩⟩,⟨⟨Xwn,(zb 57 2 (by decide)),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Xwn⟩,⟨(R u30 XmU 30),(R XsD u78 78),(R u30 XmU 30),(R u30 XmU 30)⟩,⟨XaQ,(R (R (R (zp true [21,22,31] [] 0 0 (by decide)) u22 22) u23 23) u87 87),XaQ,XaQ⟩,⟨Xdy,(R (R (zp false [15,39] [40] 1 0 (by decide)) u16 16) u104 104),Xdy,Xdy⟩⟩,⟨⟨(R XeS u78 78),(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),(zp false [18,23,51] [] 0 0 (by decide)),(R XeS u78 78)⟩,⟨(R u93 Xcc 93),(R (R (R XrU u23 23) u78 78) u87 87),(R u93 Xcc 93),(R u93 Xcc 93)⟩,⟨Xfe,(R (R (zp true [22,37,38] [] 0 0 (by decide)) u23 23) u87 87),Xfe,Xfe⟩,⟨(R (R XgM u92 92) u108 108),(R (zp false [24,39] [40] 1 0 (by decide)) u104 104),(R (R XgM u92 92) u108 108),(R (R XgM u92 92) u108 108)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 17 0 (by decide)),XqV,bk1.1.2.2.1.2.1⟩,⟨Xcw,(zp true [26,35] [32] 0 1 (by decide)),Xcw,Xcw⟩,⟨XmV,(R (R (R (zp true [14,19,22] [] 0 0 (by decide)) u23 23) u84 84) u87 87),XmV,XmV⟩,⟨XmW,(zp true [35,41,62] [] 0 0 (by decide)),XmW,XmW⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 38 0 (by decide)),(R (R (zp false [6,9,63] [] 0 0 (by decide)) u64 64) u128 128),bk1.2.2.1.2.2.2⟩,⟨XmX,(R (zp true [7,21,26] [] 0 0 (by decide)) u22 22),XmX,XmX⟩,⟨(R XaI u104 104),(R (R (R (zp true [19,22,26] [] 0 0 (by decide)) u23 23) u84 84) u87 87),(R XaI u104 104),(R XaI u104 104)⟩,⟨XmY,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),XmY,XmY⟩⟩,⟨⟨(R Xwq u16 16),XsA,(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),(R Xwq u16 16)⟩,⟨(R (R Xag u92 92) u94 94),(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),(R (R Xag u92 92) u94 94),(R (R Xag u92 92) u94 94)⟩,⟨XmZ,(R (zp true [21,26,59] [] 0 0 (by decide)) u22 22),XmZ,XmZ⟩,⟨(R u62 Xna 62),(zp false [17,33] [40] 1 0 (by decide)),(R u62 Xna 62),(R u62 Xna 62)⟩⟩,⟨⟨Xeh,(zp true [14,26] [16] 1 0 (by decide)),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),Xeh⟩,⟨Xnb,(R (R (zp true [13,19,41] [] 0 0 (by decide)) u78 78) u84 84),Xnb,Xnb⟩,⟨XeF,(R (R (zp true [22,47,62] [] 0 0 (by decide)) u23 23) u87 87),XeF,XeF⟩,⟨(R u62 (R u30 XdE 30) 62),(R (R (R (zp false [27,63] [46] 0 1 (by decide)) u64 64) u92 92) u128 128),(R u62 (R u30 XdE 30) 62),(R u62 (R u30 XdE 30) 62)⟩⟩⟩,⟨⟨⟨Xwr,(zb 23 1 (by decide)),(R (zp false [3,39,53] [] 0 0 (by decide)) u104 104),Xwr⟩,⟨(R Xnc u22 22),(zp true [35,41] [32] 0 1 (by decide)),(R Xnc u22 22),(R Xnc u22 22)⟩,⟨Xnd,(R (zp true [14,21,47] [] 0 0 (by decide)) u22 22),Xnd,Xnd⟩,⟨Xne,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),Xne,Xne⟩⟩,⟨⟨(R Xws u22 22),(zb 44 2 (by decide)),(R (R (zp false [6,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R Xws u22 22)⟩,⟨Xnf,(zp true [7,25,31] [] 0 0 (by decide)),Xnf,Xnf⟩,⟨(R Xng u104 104),(R (zp true [19,26,37] [] 0 0 (by decide)) u84 84),(R Xng u104 104),(R Xng u104 104)⟩,⟨(R Xnh u23 23),(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),(R Xnh u23 23),(R Xnh u23 23)⟩⟩,⟨⟨(R Xwt u104 104),(zp true [7,25] [16] 0 0 (by decide)),(R (R (R (zp false [15,51,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R Xwt u104 104)⟩,⟨Xni,(R (R Xtt u23 23) u87 87),Xni,Xni⟩,⟨Xbw,(R (R (zp true [22,25,26] [] 0 0 (by decide)) u23 23) u87 87),Xbw,Xbw⟩,⟨(R Xfn u126 126),(zp false [18,51] [40] 1 0 (by decide)),(R Xfn u126 126),(R Xfn u126 126)⟩⟩,⟨⟨Xwu,(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),(R (R (zp false [23,54,63] [] 0 0 (by decide)) u64 64) u128 128),Xwu⟩,⟨Xnj,(R (R (R Xrn u23 23) u78 78) u87 87),Xnj,Xnj⟩,⟨(R (R Xnk u16 16) u64 64),(zp true [25,31,62] [] 0 0 (by decide)),(R (R Xnk u16 16) u64 64),(R (R Xnk u16 16) u64 64)⟩,⟨Xnl,(R (zp false [39,57] [40] 1 0 (by decide)) u104 104),Xnl,Xnl⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 29 2 (by decide)),(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),bk65.2.1.1.1.2.1⟩,⟨(R Xnm u84 84),(R (R XsM u23 23) u87 87),(R Xnm u84 84),(R Xnm u84 84)⟩,⟨Xnn,(zp true [14,25,47] [] 0 0 (by decide)),Xnn,Xnn⟩,⟨Xno,(zp false [3,53] [40] 1 0 (by decide)),Xno,Xno⟩⟩,⟨⟨Xww,(zb 51 2 (by decide)),(R (R (zp false [9,27,39] [] 0 0 (by decide)) u92 92) u104 104),Xww⟩,⟨(R Xnp u29 29),(zp true [7,35,37] [] 0 0 (by decide)),(R Xnp u29 29),(R Xnp u29 29)⟩,⟨Xnq,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Xnq,Xnq⟩,⟨XfH,(zp false [9,51] [46] 0 1 (by decide)),XfH,XfH⟩⟩,⟨⟨Xwx,(zp true [11,31] [32] 0 1 (by decide)),(zp false [17,24,57] [] 0 0 (by decide)),Xwx⟩,⟨Xnr,(zp true [11,26,62] [] 0 0 (by decide)),Xnr,Xnr⟩,⟨Xns,(R (R (zp true [22,26,55] [] 0 0 (by decide)) u23 23) u87 87),Xns,Xns⟩,⟨Xnt,(zp false [23,24] [46] 0 1 (by decide)),Xnt,Xnt⟩⟩,⟨⟨(R u109 (R u93 XcW 93) 109),(R (R (zp true [22,25] [16] 0 0 (by decide)) u23 23) u87 87),(R (zp false [30,33,39] [] 0 0 (by decide)) u104 104),(R u109 (R u93 XcW 93) 109)⟩,⟨(R u113 Xnu 113),(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),(R u113 Xnu 113),(R u113 Xnu 113)⟩,⟨XdK,(zp true [26,35,47] [] 0 0 (by decide)),XdK,XdK⟩,⟨Xnv,(R (R Xto u64 64) u128 128),Xnv,Xnv⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 11 4 (by decide)),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),bk65.1.1.2.1.1⟩,⟨Xwz,(R (R (zp true [22,59] [32] 0 1 (by decide)) u23 23) u87 87),(R (R (zp false [53,54,63] [] 0 0 (by decide)) u64 64) u128 128),Xwz⟩,⟨Xnw,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Xnw,Xnw⟩,⟨XcZ,(zp true [31,38,47] [] 0 0 (by decide)),XcZ,XcZ⟩⟩,⟨⟨XwA,(zb 35 0 (by decide)),(R (R (R XqG u64 64) u92 92) u128 128),XwA⟩,⟨Xnx,(zp true [7,14,37] [] 0 0 (by decide)),Xnx,Xnx⟩,⟨Xny,(zp true [14,37,62] [] 0 0 (by decide)),Xny,Xny⟩,⟨XdQ,(R (zp false [5,39] [40] 1 0 (by decide)) u104 104),XdQ,XdQ⟩⟩,⟨⟨(R XwB u87 87),(zb 59 1 (by decide)),(R XrZ u16 16),(R XwB u87 87)⟩,⟨(R u30 Xnz 30),(R (R (zp true [11,14,22] [] 0 0 (by decide)) u23 23) u87 87),(R u30 Xnz 30),(R u30 Xnz 30)⟩,⟨XnA,(R (R (R (zp true [21,22,47] [] 0 0 (by decide)) u22 22) u23 23) u87 87),XnA,XnA⟩,⟨(R XnB u104 104),(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),(R XnB u104 104),(R XnB u104 104)⟩⟩,⟨⟨XwC,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),XwC⟩,⟨(R (R u93 XbP 93) u94 94),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R (R u93 XbP 93) u94 94),(R (R u93 XbP 93) u94 94)⟩,⟨Xet,(R (R (zp true [22,37,59] [] 0 0 (by decide)) u23 23) u87 87),Xet,Xet⟩,⟨(R u62 Xfc 62),(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),(R u62 Xfc 62),(R u62 Xfc 62)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 17 4 (by decide)),(zp false [3,23,30] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨(R XnC u78 78),(zp true [26,62] [32] 0 1 (by decide)),(R XnC u78 78),(R XnC u78 78)⟩,⟨XnD,(R (zp true [14,19,37] [] 0 0 (by decide)) u84 84),XnD,XnD⟩,⟨XnE,(zp true [41,47,59] [] 0 0 (by decide)),XnE,XnE⟩⟩,⟨⟨Xdm,(zb 38 5 (by decide)),(R (R (R (zp false [6,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xdm⟩,⟨XnF,(R (zp true [7,21,62] [] 0 0 (by decide)) u22 22),XnF,XnF⟩,⟨XnG,(R (R (R (zp true [19,22,38] [] 0 0 (by decide)) u23 23) u84 84) u87 87),XnG,XnG⟩,⟨XnH,(zp false [6,23] [46] 0 1 (by decide)),XnH,XnH⟩⟩,⟨⟨XwE,(zb 62 2 (by decide)),(R (R XqB u16 16) u92 92),XwE⟩,⟨XnI,(R (zp true [11,19,62] [] 0 0 (by decide)) u84 84),XnI,XnI⟩,⟨XnJ,(R (zp true [21,35,62] [] 0 0 (by decide)) u22 22),XnJ,XnJ⟩,⟨(R u62 XnK 62),(zp false [17,51] [40] 1 0 (by decide)),(R u62 XnK 62),(R u62 XnK 62)⟩⟩,⟨⟨Xgf,(zp true [14,37] [32] 0 1 (by decide)),(R (zp false [23,30,39] [] 0 0 (by decide)) u104 104),Xgf⟩,⟨(R (R XnL u23 23) u29 29),(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u84 84),(R (R XnL u23 23) u29 29),(R (R XnL u23 23) u29 29)⟩,⟨(R u45 XnM 45),(zp true [25,26,31] [] 0 0 (by decide)),(R u45 XnM 45),(R u45 XnM 45)⟩,⟨XnN,(R (R Xsj u64 64) u128 128),XnN,XnN⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 24 0 (by decide)),(R (R XtZ u64 64) u128 128),bk1.2.1.2.1.2.1⟩,⟨XnO,(zp true [37,47] [32] 0 1 (by decide)),XnO,XnO⟩,⟨XnP,(R (R (zp true [14,22,25] [] 0 0 (by decide)) u23 23) u87 87),XnP,XnP⟩,⟨XnQ,(zp false [3,18] [46] 0 1 (by decide)),XnQ,XnQ⟩⟩,⟨⟨Xfy,(zb 47 2 (by decide)),(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),Xfy⟩,⟨(R (R XnR u22 22) u23 23),(zp true [7,25,59] [] 0 0 (by decide)),(R (R XnR u22 22) u23 23),(R (R XnR u22 22) u23 23)⟩,⟨XaW,(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),XaW,XaW⟩,⟨XnS,(zp false [9,20] [46] 0 1 (by decide)),XnS,XnS⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [7,37] [32] 0 1 (by decide)),(R (R (R (zp false [15,57,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),bk1.2.2.2.2.1.2⟩,⟨XnT,(R (R (zp true [11,22,47] [] 0 0 (by decide)) u23 23) u87 87),XnT,XnT⟩,⟨XnU,(R (R (zp true [22,25,38] [] 0 0 (by decide)) u23 23) u87 87),XnU,XnU⟩,⟨(R XnV u126 126),(zp false [18,54] [40] 1 0 (by decide)),(R XnV u126 126),(R XnV u126 126)⟩⟩,⟨⟨(R (R XdH u92 92) u108 108),(R (zp true [19,55] [32] 0 1 (by decide)) u84 84),(R (R (zp false [27,30,39] [] 0 0 (by decide)) u92 92) u104 104),(R (R XdH u92 92) u108 108)⟩,⟨(R (R XnW u16 16) u64 64),(R (R (R (zp true [13,22,59] [] 0 0 (by decide)) u23 23) u78 78) u87 87),(R (R XnW u16 16) u64 64),(R (R XnW u16 16) u64 64)⟩,⟨(R (R (R Xdx u104 104) u108 108) u128 128),(zp true [25,47,62] [] 0 0 (by decide)),(R (R (R Xdx u104 104) u108 108) u128 128),(R (R (R Xdx u104 104) u108 108) u128 128)⟩,⟨XcG,(zp false [51,53] [40] 1 0 (by decide)),XcG,XcG⟩⟩⟩,⟨⟨⟨XwH,(zb 30 1 (by decide)),(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),XwH⟩,⟨XcK,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),XcK,XcK⟩,⟨XnX,(zp true [14,26,35] [] 0 0 (by decide)),XnX,XnX⟩,⟨(R Xeq u84 84),(zp false [3,57] [40] 1 0 (by decide)),(R Xeq u84 84),(R Xeq u84 84)⟩⟩,⟨⟨XwI,(zb 53 1 (by decide)),(zp false [9,33,53] [] 0 0 (by decide)),XwI⟩,⟨XnY,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),XnY,XnY⟩,⟨XnZ,(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),XnZ,XnZ⟩,⟨XeW,(zp false [9,57] [40] 1 0 (by decide)),XeW,XeW⟩⟩,⟨⟨XwJ,(zp true [11,47] [32] 0 1 (by decide)),(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),XwJ⟩,⟨Xoa,(zp true [11,31,41] [] 0 0 (by decide)),Xoa,Xoa⟩,⟨(R u45 Xob 45),(R (R (zp true [22,31,37] [] 0 0 (by decide)) u23 23) u87 87),(R u45 Xob 45),(R u45 Xob 45)⟩,⟨Xoc,(zp false [23,33] [40] 1 0 (by decide)),Xoc,Xoc⟩⟩,⟨⟨(R u30 XwK 30),(R (R (zp true [22,26] [16] 0 0 (by decide)) u23 23) u87 87),(R (R (zp false [30,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R u30 XwK 30)⟩,⟨Xod,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Xod,Xod⟩,⟨XeJ,(zp true [26,47,59] [] 0 0 (by decide)),XeJ,XeJ⟩,⟨Xoe,(R (R XqS u64 64) u128 128),Xoe,Xoe⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 8 0 (by decide)),(R Xre u92 92),bk1.1.1.2.2.2.1⟩,⟨(R XwM u16 16),(R (R (zp true [22,31] [32] 0 0 (by decide)) u23 23) u87 87),(R Xsb u104 104),(R XwM u16 16)⟩,⟨XbR,(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),XbR,XbR⟩,⟨(R u113 XfJ 113),(zp true [31,35,41] [] 0 0 (by decide)),(R u113 XfJ 113),(R u113 XfJ 113)⟩⟩,⟨⟨XwN,(zb 31 2 (by decide)),(zp false [5,17,57] [] 0 0 (by decide)),XwN⟩,⟨XcD,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),XcD,XcD⟩,⟨Xof,(zp true [14,26,62] [] 0 0 (by decide)),Xof,Xof⟩,⟨Xog,(zp false [5,6] [46] 0 1 (by decide)),Xog,Xog⟩⟩,⟨⟨XwO,(zb 55 0 (by decide)),(R (R (zp false [9,54,63] [] 0 0 (by decide)) u64 64) u128 128),XwO⟩,⟨(R u93 Xoh 93),(R XqP u78 78),(R u93 Xoh 93),(R u93 Xoh 93)⟩,⟨(R u45 Xoi 45),(R (zp true [19,38,62] [] 0 0 (by decide)) u84 84),(R u45 Xoi 45),(R u45 Xoi 45)⟩,⟨(R Xoj u64 64),(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),(R Xoj u64 64),(R Xoj u64 64)⟩⟩,⟨⟨XwP,(R (R (zp true [13,21] [32] 0 1 (by decide)) u22 22) u78 78),(R (zp false [17,39,53] [] 0 0 (by decide)) u104 104),XwP⟩,⟨Xok,(zp true [11,35,41] [] 0 0 (by decide)),Xok,Xok⟩,⟨Xch,(R (R (zp true [22,31,59] [] 0 0 (by decide)) u23 23) u87 87),Xch,Xch⟩,⟨(R Xol u64 64),(zp false [23,53] [46] 0 1 (by decide)),(R Xol u64 64),(R Xol u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 13 5 (by decide)),(zp false [3,17,23] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Xom,(zp true [25,41] [32] 0 1 (by decide)),Xom,Xom⟩,⟨XbZ,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),XbZ,XbZ⟩,⟨Xon,(zp true [31,41,62] [] 0 0 (by decide)),Xon,Xon⟩⟩,⟨⟨(R XfI u84 84),(zb 36 0 (by decide)),(R (zp false [5,39,51] [] 0 0 (by decide)) u104 104),(R XfI u84 84)⟩,⟨(R (R Xoo u22 22) u23 23),(R (zp true [7,19,37] [] 0 0 (by decide)) u84 84),(R (R Xoo u22 22) u23 23),(R (R Xoo u22 22) u23 23)⟩,⟨Xop,(zp true [14,47,59] [] 0 0 (by decide)),Xop,Xop⟩,⟨(R u62 Xoq 62),(zp false [5,54] [46] 0 1 (by decide)),(R u62 Xoq 62),(R u62 Xoq 62)⟩⟩,⟨⟨XwR,(zb 59 5 (by decide)),(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),XwR⟩,⟨(R u30 Xor 30),(zp true [11,14,47] [] 0 0 (by decide)),(R u30 Xor 30),(R u30 Xor 30)⟩,⟨(R XaY u108 108),(R (zp true [21,25,55] [] 0 0 (by decide)) u22 22),(R XaY u108 108),(R XaY u108 108)⟩,⟨Xos,(zp false [17,18] [40] 1 0 (by decide)),Xos,Xos⟩⟩,⟨⟨bk43.1.1.2.1.1,(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),(R (R (R (zp false [18,39,63] [] 0 0 (by decide)) u64 64) u104 104) u128 128),bk43.1.1.2.1.1⟩,⟨(R u30 Xot 30),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R u30 Xot 30),(R u30 Xot 30)⟩,⟨(R u62 Xou 62),(R (R (zp true [22,38,62] [] 0 0 (by decide)) u23 23) u87 87),(R u62 Xou 62),(R u62 Xou 62)⟩,⟨Xgc,(R Xro u92 92),Xgc,Xgc⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 20 0 (by decide)),(R Xsd u92 92),bk65.1.2.1.2.1.1⟩,⟨(R u49 Xov 49),(zp true [31,47] [32] 0 1 (by decide)),(R u49 Xov 49),(R u49 Xov 49)⟩,⟨Xow,(R (zp true [14,19,59] [] 0 0 (by decide)) u84 84),Xow,Xow⟩,⟨Xez,(zp false [6] [40,46] 0 1 (by decide)),Xez,Xez⟩⟩,⟨⟨Xdz,(zb 41 4 (by decide)),(R (R (zp false [6,23,63] [] 0 0 (by decide)) u64 64) u128 128),Xdz⟩,⟨(R Xox u94 94),(R (R (zp true [7,22,37] [] 0 0 (by decide)) u23 23) u87 87),(R Xox u94 94),(R Xox u94 94)⟩,⟨Xoy,(R (R (R (zp true [19,22,62] [] 0 0 (by decide)) u23 23) u84 84) u87 87),Xoy,Xoy⟩,⟨(R Xdv u126 126),(zp false [6,51] [46] 0 1 (by decide)),(R Xdv u126 126),(R Xdv u126 126)⟩⟩,⟨⟨XwU,(R (R (zp true [22] [16,32] 0 1 (by decide)) u23 23) u87 87),(R (R (zp false [15,33,39] [] 0 0 (by decide)) u16 16) u104 104),XwU⟩,⟨Xoz,(R (zp true [11,21,41] [] 0 0 (by decide)) u22 22),Xoz,Xoz⟩,⟨XoA,(R (zp true [21,41,47] [] 0 0 (by decide)) u22 22),XoA,XoA⟩,⟨Xeb,(R (R Xss u64 64) u128 128),Xeb,Xeb⟩⟩,⟨⟨Xeu,(R (R (R (zp true [19,22] [16] 1 0 (by decide)) u23 23) u84 84) u87 87),(R XrX u104 104),Xeu⟩,⟨XoB,(R (R (zp true [13,21,59] [] 0 0 (by decide)) u22 22) u78 78),XoB,XoB⟩,⟨(R u109 XfV 109),(zp true [25,26,62] [] 0 0 (by decide)),(R u109 XfV 109),(R u109 XfV 109)⟩,⟨XoC,(zp false [33,57] [46] 0 1 (by decide)),XoC,XoC⟩⟩⟩,⟨⟨⟨XcU,(zb 24 5 (by decide)),(R Xsn u92 92),XcU⟩,⟨(R XoD u23 23),(zp true [41,62] [32] 0 1 (by decide)),(R XoD u23 23),(R XoD u23 23)⟩,⟨(R XbF u108 108),(R (R (zp true [14,22,38] [] 0 0 (by decide)) u23 23) u87 87),(R XbF u108 108),(R XbF u108 108)⟩,⟨XoE,(R XsT u92 92),XoE,XoE⟩⟩,⟨⟨XwV,(zb 48 0 (by decide)),(zp false [9,17,57] [] 0 0 (by decide)),XwV⟩,⟨XoF,(zp true [7,26,59] [] 0 0 (by decide)),XoF,XoF⟩,⟨Xad,(R (zp true [19,31,41] [] 0 0 (by decide)) u84 84),Xad,Xad⟩,⟨(R Xgt u87 87),(R (zp false [9,27] [46] 0 1 (by decide)) u92 92),(R Xgt u87 87),(R Xgt u87 87)⟩⟩,⟨⟨XwW,(zp true [11,14] [32] 0 1 (by decide)),(zp false [17,18,54] [] 0 0 (by decide)),XwW⟩,⟨(R Xau u92 92),(zp true [11,25,31] [] 0 0 (by decide)),(R Xau u92 92),(R Xau u92 92)⟩,⟨XoG,(R (R (zp true [22,25,62] [] 0 0 (by decide)) u23 23) u87 87),XoG,XoG⟩,⟨XoH,(zp false [20,33] [46] 0 1 (by decide)),XoH,XoH⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (R (R (zp true [21,22] [32] 0 1 (by decide)) u22 22) u23 23) u87 87),(R (R (zp false [27,39,53] [] 0 0 (by decide)) u92 92) u104 104),bk45.1.1.1.1.1⟩,⟨(R (R XoI u94 94) u128 128),(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),(R (R XoI u94 94) u128 128),(R (R XoI u94 94) u128 128)⟩,⟨XoJ,(zp true [26,31,38] [] 0 0 (by decide)),XoJ,XoJ⟩,⟨XoK,(R (R (zp false [51,63] [40] 1 0 (by decide)) u64 64) u128 128),XoK,XoK⟩⟩⟩⟩,⟨⟨⟨⟨XdS,(zb 9 3 (by decide)),(zp false [3,6,23] [] 0 0 (by decide)),XdS⟩,⟨XwY,(R (R (zp true [22,37] [32] 0 1 (by decide)) u23 23) u87 87),(R (R (R Xrs u64 64) u104 104) u128 128),XwY⟩,⟨XoL,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),XoL,XoL⟩,⟨XoM,(zp true [31,37,38] [] 0 0 (by decide)),XoM,XoM⟩⟩,⟨⟨XwZ,Xsl,(zp false [5,23,30] [] 0 0 (by decide)),XwZ⟩,⟨XcF,(R Xsf u78 78),XcF,XcF⟩,⟨Xam,(zp true [14,31,41] [] 0 0 (by decide)),Xam,Xam⟩,⟨XoN,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),XoN,XoN⟩⟩,⟨⟨Xxa,(zb 56 0 (by decide)),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Xxa⟩,⟨(R u30 XoO 30),(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),(R u30 XoO 30),(R u30 XoO 30)⟩,⟨(R u109 Xaq 109),(R (zp true [19,55,59] [] 0 0 (by decide)) u84 84),(R u109 Xaq 109),(R u109 Xaq 109)⟩,⟨(R XoP u64 64),(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u92 92),(R XoP u64 64),(R XoP u64 64)⟩⟩,⟨⟨XcS,(R (R (R Xqw u23 23) u78 78) u87 87),(R (R XsC u64 64) u128 128),XcS⟩,⟨XoQ,(zp true [11,47,62] [] 0 0 (by decide)),XoQ,XoQ⟩,⟨XfR,(R (R (zp true [22,35,55] [] 0 0 (by decide)) u23 23) u87 87),XfR,XfR⟩,⟨XoR,(R (R XtF u64 64) u128 128),XoR,XoR⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 14 3 (by decide)),(R (R Xsy u64 64) u128 128),bk1.1.2.1.2.2.1⟩,⟨XcC,(zp true [25,62] [32] 0 1 (by decide)),XcC,XcC⟩,⟨XoS,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),XoS,XoS⟩,⟨Xgl,(zp true [31,55,59] [] 0 0 (by decide)),Xgl,Xgl⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 37 2 (by decide)),(R (R XsF u64 64) u128 128),bk1.2.2.1.2.1.2⟩,⟨(R XcL u87 87),(R (zp true [7,19,55] [] 0 0 (by decide)) u84 84),(R XcL u87 87),(R XcL u87 87)⟩,⟨(R Xbd u104 104),(R (R (R (R (zp true [19,21,22] [] 0 0 (by decide)) u22 22) u23 23) u84 84) u87 87),(R Xbd u104 104),(R Xbd u104 104)⟩,⟨(R u62 XoT 62),(R (R XrI u64 64) u128 128),(R u62 XoT 62),(R u62 XoT 62)⟩⟩,⟨⟨Xep,(zb 61 1 (by decide)),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),Xep⟩,⟨XaB,(R (R (R (zp true [11,19,22] [] 0 0 (by decide)) u23 23) u84 84) u87 87),XaB,XaB⟩,⟨XaF,(R (zp true [21,26,37] [] 0 0 (by decide)) u22 22),XaF,XaF⟩,⟨XoU,(R Xsg u92 92),XoU,XoU⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (zp true [14,21] [32] 0 1 (by decide)) u22 22),(R (zp false [20,39,51] [] 0 0 (by decide)) u104 104),bk43.1.1.1.2.2.2⟩,⟨(R u30 (R (R XoV u22 22) u29 29) 30),(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u84 84),(R u30 (R (R XoV u22 22) u29 29) 30),(R u30 (R (R XoV u22 22) u29 29) 30)⟩,⟨(R u62 XoW 62),(R (R (zp true [22,41,62] [] 0 0 (by decide)) u23 23) u87 87),(R u62 XoW 62),(R u62 XoW 62)⟩,⟨(R u109 (R u93 Xgp 93) 109),(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),(R u109 (R u93 Xgp 93) 109),(R u109 (R u93 Xgp 93) 109)⟩⟩⟩,⟨⟨⟨XeE,(zb 20 4 (by decide)),(R (R (zp false [3,30,63] [] 0 0 (by decide)) u64 64) u128 128),XeE⟩,⟨(R u113 XoX 113),(zp true [31,62] [32] 0 1 (by decide)),(R u113 XoX 113),(R u113 XoX 113)⟩,⟨XoY,(R (zp true [14,21,26] [] 0 0 (by decide)) u22 22),XoY,XoY⟩,⟨Xgy,(zp false [3,9] [40] 1 0 (by decide)),Xgy,Xgy⟩⟩,⟨⟨Xxe,(zb 42 2 (by decide)),(R XtG u104 104),Xxe⟩,⟨Xal,(R (R Xsr u23 23) u87 87),Xal,Xal⟩,⟨(R XbO u104 104),(R (zp true [19,25,55] [] 0 0 (by decide)) u84 84),(R XbO u104 104),(R XbO u104 104)⟩,⟨XoZ,(R (R (zp false [6,63] [40] 1 0 (by decide)) u64 64) u128 128),XoZ,XoZ⟩⟩,⟨⟨XfB,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(R (R (zp false [15,39,53] [] 0 0 (by decide)) u16 16) u104 104),XfB⟩,⟨Xpa,(R (R (zp true [11,22,25] [] 0 0 (by decide)) u23 23) u87 87),Xpa,Xpa⟩,⟨XbS,(R (zp true [21,47,62] [] 0 0 (by decide)) u22 22),XbS,XbS⟩,⟨XfZ,(zp false [18,33] [40] 1 0 (by decide)),XfZ,XfZ⟩⟩,⟨⟨(R Xxf u16 16),(R (zp true [19,26] [32] 0 1 (by decide)) u84 84),(R (R (zp false [23,51,63] [] 0 0 (by decide)) u64 64) u128 128),(R Xxf u16 16)⟩,⟨(R u93 Xpb 93),(R (R (R Xqz u23 23) u78 78) u87 87),(R u93 Xpb 93),(R u93 Xpb 93)⟩,⟨(R Xpc u16 16),(zp true [25,31,47] [] 0 0 (by decide)),(R Xpc u16 16),(R Xpc u16 16)⟩,⟨(R XdR u128 128),(R (zp false [39,53] [46] 0 1 (by decide)) u104 104),(R XdR u128 128),(R XdR u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 27 2 (by decide)),(zp false [5,9,33] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨(R (R Xcq u84 84) u87 87),(R XrR u78 78),(R (R Xcq u84 84) u87 87),(R (R Xcq u84 84) u87 87)⟩,⟨Xpd,(R (R XrY u23 23) u87 87),Xpd,Xpd⟩,⟨Xpe,(R (zp false [3,39] [40] 1 0 (by decide)) u104 104),Xpe,Xpe⟩⟩,⟨⟨(R XeL u78 78),(zb 48 4 (by decide)),(zp false [9,24,57] [] 0 0 (by decide)),(R XeL u78 78)⟩,⟨(R (R Xpf u84 84) u87 87),(zp true [7,31,38] [] 0 0 (by decide)),(R (R Xpf u84 84) u87 87),(R (R Xpf u84 84) u87 87)⟩,⟨Xbf,(R (zp true [19,31,62] [] 0 0 (by decide)) u84 84),Xbf,Xbf⟩,⟨(R XdI u87 87),(zp false [9,33] [46] 0 1 (by decide)),(R XdI u87 87),(R XdI u87 87)⟩⟩,⟨⟨Xxh,(R (zp true [11,21] [32] 0 0 (by decide)) u22 22),(zp false [17,23,51] [] 0 0 (by decide)),Xxh⟩,⟨Xpg,(zp true [11,26,41] [] 0 0 (by decide)),Xpg,Xpg⟩,⟨Xph,(R (R (zp true [22,26,38] [] 0 0 (by decide)) u23 23) u87 87),Xph,Xph⟩,⟨XdB,(R (R XsE u64 64) u128 128),XdB,XdB⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(R (zp true [21,47] [32] 0 1 (by decide)) u22 22),(R (R (R Xsx u64 64) u92 92) u128 128),bk45.1.1.1.2.2.2⟩,⟨(R u49 Xpi 49),(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),(R u49 Xpi 49),(R u49 Xpi 49)⟩,⟨Xgv,(zp true [26,31,59] [] 0 0 (by decide)),Xgv,Xgv⟩,⟨Xpj,XrC,Xpj,Xpj⟩⟩⟩⟩,⟨⟨⟨⟨XeQ,(zb 11 1 (by decide)),(R (R Xrq u64 64) u128 128),XeQ⟩,⟨Xxj,(R (R (zp true [22,41] [32] 0 1 (by decide)) u23 23) u87 87),(R (R Xtf u64 64) u128 128),Xxj⟩,⟨Xpk,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Xpk,Xpk⟩,⟨Xpl,(zp true [31,37,59] [] 0 0 (by decide)),Xpl,Xpl⟩⟩,⟨⟨Xxk,(zb 34 1 (by decide)),(R (R Xsh u92 92) u104 104),Xxk⟩,⟨XcA,(R (zp true [7,14,21] [] 0 0 (by decide)) u22 22),XcA,XcA⟩,⟨Xpm,(zp true [14,35,55] [] 0 0 (by decide)),Xpm,Xpm⟩,⟨XgB,(R XqD u92 92),XgB,XgB⟩⟩,⟨⟨(R Xxl u87 87),(zb 57 3 (by decide)),(R (R (R Xtx u16 16) u64 64) u128 128),(R Xxl u87 87)⟩,⟨Xpn,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Xpn,Xpn⟩,⟨Xpo,(R (R (R (zp true [21,22,35] [] 0 0 (by decide)) u22 22) u23 23) u87 87),Xpo,Xpo⟩,⟨Xey,(R (R (zp false [15,39] [46] 0 1 (by decide)) u16 16) u104 104),Xey,Xey⟩⟩,⟨⟨(R Xxm u78 78),(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(R (R (zp false [18,23,63] [] 0 0 (by decide)) u64 64) u128 128),(R Xxm u78 78)⟩,⟨(R u93 Xbe 93),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R u93 Xbe 93),(R u93 Xbe 93)⟩,⟨Xge,(R (R XsQ u23 23) u87 87),Xge,Xge⟩,⟨(R (R (R Xdd u92 92) u108 108) u128 128),(zp false [24,53] [40] 1 0 (by decide)),(R (R (R Xdd u92 92) u108 108) u128 128),(R (R (R Xdd u92 92) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 17 1 (by decide)),(zp false [3,18,54] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨(R Xpp u78 78),(zp true [26,37] [32] 0 1 (by decide)),(R Xpp u78 78),(R Xpp u78 78)⟩,⟨XbD,(R (zp true [14,19,25] [] 0 0 (by decide)) u84 84),XbD,XbD⟩,⟨Xpq,XrF,Xpq,Xpq⟩⟩,⟨⟨XdZ,(zb 38 1 (by decide)),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),XdZ⟩,⟨Xpr,(R (zp true [7,21,35] [] 0 0 (by decide)) u22 22),Xpr,Xpr⟩,⟨Xps,(R (R (R (zp true [19,22,31] [] 0 0 (by decide)) u23 23) u84 84) u87 87),Xps,Xps⟩,⟨XfT,(zp false [6,17] [40] 1 0 (by decide)),XfT,XfT⟩⟩,⟨⟨(R Xxo u16 16),Xtq,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),(R Xxo u16 16)⟩,⟨(R Xpt u94 94),(R (zp true [11,19,47] [] 0 0 (by decide)) u84 84),(R Xpt u94 94),(R Xpt u94 94)⟩,⟨Xpu,(R (zp true [21,26,62] [] 0 0 (by decide)) u22 22),Xpu,Xpu⟩,⟨(R u62 Xpv 62),(zp false [17,33] [46] 0 1 (by decide)),(R u62 Xpv 62),(R u62 Xpv 62)⟩⟩,⟨⟨Xff,(zp true [14,26] [32] 0 1 (by decide)),(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),Xff⟩,⟨Xpw,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u84 84),Xpw,Xpw⟩,⟨(R (R XfF u78 78) u126 126),(R (R (zp true [22,55,59] [] 0 0 (by decide)) u23 23) u87 87),(R (R XfF u78 78) u126 126),(R (R XfF u78 78) u126 126)⟩,⟨(R u62 (R u30 Xpx 30) 62),(zp false [30,53] [46] 0 1 (by decide)),(R u62 (R u30 Xpx 30) 62),(R u62 (R u30 Xpx 30) 62)⟩⟩⟩,⟨⟨⟨Xxp,(zb 23 2 (by decide)),(R (zp false [3,39,54] [] 0 0 (by decide)) u104 104),Xxp⟩,⟨(R Xpy u22 22),(zp true [35,62] [32] 0 1 (by decide)),(R Xpy u22 22),(R Xpy u22 22)⟩,⟨Xpz,(R (zp true [14,21,55] [] 0 0 (by decide)) u22 22),Xpz,Xpz⟩,⟨XpA,(zp false [3,17] [40] 1 0 (by decide)),XpA,XpA⟩⟩,⟨⟨(R Xxq u22 22),XgT,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),(R Xxq u22 22)⟩,⟨XpB,(zp true [7,25,35] [] 0 0 (by decide)),XpB,XpB⟩,⟨Xbs,(R (zp true [19,26,38] [] 0 0 (by decide)) u84 84),Xbs,Xbs⟩,⟨Xev,(zp false [9,17] [40] 1 0 (by decide)),Xev,Xev⟩⟩,⟨⟨(R Xxr u104 104),(zp true [7,26] [32] 0 1 (by decide)),(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),(R Xxr u104 104)⟩,⟨XpC,(R (R (zp true [11,22,37] [] 0 0 (by decide)) u23 23) u87 87),XpC,XpC⟩,⟨XpD,(R (R (zp true [22,25,31] [] 0 0 (by decide)) u23 23) u87 87),XpD,XpD⟩,⟨(R XpE u126 126),(zp false [18,51] [46] 0 1 (by decide)),(R XpE u126 126),(R XpE u126 126)⟩⟩,⟨⟨Xxs,(R (zp true [19,37] [32] 0 1 (by decide)) u84 84),(R (R (R (zp false [24,27,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),Xxs⟩,⟨(R u30 XpF 30),(R (R (R Xsi u23 23) u78 78) u87 87),(R u30 XpF 30),(R u30 XpF 30)⟩,⟨(R (R (R Xgi u104 104) u108 108) u128 128),(zp true [25,35,55] [] 0 0 (by decide)),(R (R (R Xgi u104 104) u108 108) u128 128),(R (R (R Xgi u104 104) u108 108) u128 128)⟩,⟨XgQ,(R (R (R (zp false [39,63] [40] 0 0 (by decide)) u64 64) u104 104) u128 128),XgQ,XgQ⟩⟩⟩,⟨⟨⟨Xdi,(zb 29 3 (by decide)),(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),Xdi⟩,⟨(R Xck u87 87),(zp true [7,11,26] [] 0 0 (by decide)),(R Xck u87 87),(R Xck u87 87)⟩,⟨XpG,(zp true [14,25,59] [] 0 0 (by decide)),XpG,XpG⟩,⟨Xgb,(zp false [3,53] [46] 0 1 (by decide)),Xgb,Xgb⟩⟩,⟨⟨Xxt,(zb 51 4 (by decide)),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Xxt⟩,⟨(R XpH u29 29),(zp true [7,35,41] [] 0 0 (by decide)),(R XpH u29 29),(R XpH u29 29)⟩,⟨XpI,(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),XpI,XpI⟩,⟨XgG,XsB,XgG,XgG⟩⟩,⟨⟨Xxu,(zp true [11,35] [32] 0 1 (by decide)),(R (R (zp false [17,24,63] [] 0 0 (by decide)) u64 64) u128 128),Xxu⟩,⟨XpJ,(zp true [11,31,35] [] 0 0 (by decide)),XpJ,XpJ⟩,⟨XpK,(R (R (zp true [22,26,59] [] 0 0 (by decide)) u23 23) u87 87),XpK,XpK⟩,⟨Xgz,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),Xgz,Xgz⟩⟩,⟨⟨(R u109 (R u93 XdX 93) 109),(R (R (zp true [22,25] [16] 1 0 (by decide)) u23 23) u87 87),(R (R (zp false [30,33,63] [] 0 0 (by decide)) u64 64) u128 128),(R u109 (R u93 XdX 93) 109)⟩,⟨(R u113 XpL 113),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R u113 XpL 113),(R u113 XpL 113)⟩,⟨XpM,(zp true [26,35,59] [] 0 0 (by decide)),XpM,XpM⟩,⟨XpN,(R (R (zp false [54,63] [40] 0 0 (by decide)) u64 64) u128 128),XpN,XpN⟩⟩⟩⟩,⟨⟨⟨⟨Xde,(zb 11 5 (by decide)),(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),Xde⟩,⟨Xek,(R (R (zp true [22,62] [32] 0 1 (by decide)) u23 23) u87 87),(R (R XtY u64 64) u128 128),Xek⟩,⟨XpO,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),XpO,XpO⟩,⟨Xea,(zp true [31,38,62] [] 0 0 (by decide)),Xea,Xea⟩⟩,⟨⟨Xxv,(zb 35 1 (by decide)),(R (zp false [5,30,39] [] 0 0 (by decide)) u104 104),Xxv⟩,⟨Xct,(R (R (R (zp true [7,19,22] [] 0 0 (by decide)) u23 23) u84 84) u87 87),Xct,Xct⟩,⟨XpP,(zp true [14,41,55] [] 0 0 (by decide)),XpP,XpP⟩,⟨XeP,(zp false [5,51] [40] 1 0 (by decide)),XeP,XeP⟩⟩,⟨⟨Xfa,(zb 59 2 (by decide)),(R (R (R (zp false [15,18,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xfa⟩,⟨XpQ,(zp true [11,14,25] [] 0 0 (by decide)),XpQ,XpQ⟩,⟨XpR,(R (R (R (zp true [21,22,59] [] 0 0 (by decide)) u22 22) u23 23) u87 87),XpR,XpR⟩,⟨(R (R XdL u104 104) u128 128),(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),(R (R XdL u104 104) u128 128),(R (R XdL u104 104) u128 128)⟩⟩,⟨⟨bk43.1.1.1.2.1.1,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),(R (R (R XrT u64 64) u92 92) u128 128),bk43.1.1.1.2.1.1⟩,⟨(R (R u93 Xap 93) u94 94),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R (R u93 Xap 93) u94 94),(R (R u93 Xap 93) u94 94)⟩,⟨XpS,(R (R (zp true [22,37,62] [] 0 0 (by decide)) u23 23) u87 87),XpS,XpS⟩,⟨(R u62 XpT 62),(R (R (zp false [27,39] [40] 0 0 (by decide)) u92 92) u104 104),(R u62 XpT 62),(R u62 XpT 62)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 18 0 (by decide)),(R (zp false [3,23,39] [] 0 0 (by decide)) u104 104),bk1.1.2.1.1.2.1⟩,⟨(R XpU u78 78),(zp true [31,35] [32] 0 1 (by decide)),(R XpU u78 78),(R XpU u78 78)⟩,⟨XpV,(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),XpV,XpV⟩,⟨XpW,(zp true [41,55,59] [] 0 0 (by decide)),XpW,XpW⟩⟩,⟨⟨Xem,(zb 41 0 (by decide)),(R (R (zp false [6,17,63] [] 0 0 (by decide)) u64 64) u128 128),Xem⟩,⟨XpX,(R (R (zp true [7,22,25] [] 0 0 (by decide)) u23 23) u87 87),XpX,XpX⟩,⟨XpY,(R (R (R (zp true [19,22,41] [] 0 0 (by decide)) u23 23) u84 84) u87 87),XpY,XpY⟩,⟨(R XpZ u126 126),(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),(R XpZ u126 126),(R XpZ u126 126)⟩⟩,⟨⟨Xxy,(zb 62 3 (by decide)),(R (R (zp false [15,27,54] [] 0 0 (by decide)) u16 16) u92 92),Xxy⟩,⟨Xbj,(R (R (R (zp true [11,21,22] [] 0 0 (by decide)) u22 22) u23 23) u87 87),Xbj,Xbj⟩,⟨(R u43 Xqa 43),(R (zp true [21,37,41] [] 0 0 (by decide)) u22 22),(R u43 Xqa 43),(R u43 Xqa 43)⟩,⟨Xqb,XsX,Xqb,Xqb⟩⟩,⟨⟨Xdu,(zp true [14,41] [32] 0 1 (by decide)),(R (R (zp false [23,30,63] [] 0 0 (by decide)) u64 64) u128 128),Xdu⟩,⟨(R u93 XbB 93),(R (R (R (R (zp true [13,21,22] [] 0 0 (by decide)) u22 22) u23 23) u78 78) u87 87),(R u93 XbB 93),(R u93 XbB 93)⟩,⟨(R u45 XcV 45),(zp true [25,26,41] [] 0 0 (by decide)),(R u45 XcV 45),(R u45 XcV 45)⟩,⟨(R Xqc u64 64),(R (zp false [33,39] [40] 1 0 (by decide)) u104 104),(R Xqc u64 64),(R Xqc u64 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 24 1 (by decide)),(R (R (zp false [3,54,63] [] 0 0 (by decide)) u64 64) u128 128),bk1.2.1.1.2.1.2⟩,⟨(R Xqd u84 84),(zp true [37,55] [32] 0 1 (by decide)),(R Xqd u84 84),(R Xqd u84 84)⟩,⟨Xqe,(R (R (zp true [14,22,26] [] 0 0 (by decide)) u23 23) u87 87),Xqe,Xqe⟩,⟨Xqf,(zp false [3,20] [46] 0 1 (by decide)),Xqf,Xqf⟩⟩,⟨⟨XxA,(zb 47 3 (by decide)),(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),XxA⟩,⟨(R (R Xqg u22 22) u23 23),(zp true [7,25,62] [] 0 0 (by decide)),(R (R Xqg u22 22) u23 23),(R (R Xqg u22 22) u23 23)⟩,⟨Xqh,(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),Xqh,Xqh⟩,⟨Xqi,(zp false [9,23] [40] 1 0 (by decide)),Xqi,Xqi⟩⟩,⟨⟨bk1.2.2.2.1.2.1,(zp true [7,47] [32] 0 1 (by decide)),(zp false [17,18,23] [] 0 0 (by decide)),bk1.2.2.2.1.2.1⟩,⟨(R Xan u92 92),(R (R (zp true [11,22,55] [] 0 0 (by decide)) u23 23) u87 87),(R Xan u92 92),(R Xan u92 92)⟩,⟨Xqj,(R (R (zp true [22,25,41] [] 0 0 (by decide)) u23 23) u87 87),Xqj,Xqj⟩,⟨Xqk,(zp false [18,57] [40] 1 0 (by decide)),Xqk,Xqk⟩⟩,⟨⟨(R (R XeG u92 92) u108 108),(R (zp true [19,62] [32] 0 1 (by decide)) u84 84),(R (R (R (zp false [27,30,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),(R (R XeG u92 92) u108 108)⟩,⟨XbK,(R (R (R XqH u23 23) u78 78) u87 87),XbK,XbK⟩,⟨Xql,(zp true [25,55,59] [] 0 0 (by decide)),Xql,Xql⟩,⟨Xqm,(zp false [51,53] [46] 0 1 (by decide)),Xqm,Xqm⟩⟩⟩,⟨⟨⟨XxC,(zb 30 2 (by decide)),(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),XxC⟩,⟨Xcn,(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),Xcn,Xcn⟩,⟨Xqn,(zp true [14,26,37] [] 0 0 (by decide)),Xqn,Xqn⟩,⟨(R Xqo u84 84),(zp false [3,57] [46] 0 1 (by decide)),(R Xqo u84 84),(R Xqo u84 84)⟩⟩,⟨⟨XxD,(zb 53 2 (by decide)),(zp false [9,33,57] [] 0 0 (by decide)),XxD⟩,⟨(R u93 Xat 93),(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),(R u93 Xat 93),(R u93 Xat 93)⟩,⟨Xqp,(R (zp true [19,37,59] [] 0 0 (by decide)) u84 84),Xqp,Xqp⟩,⟨XfW,(R (R Xtr u64 64) u128 128),XfW,XfW⟩⟩,⟨⟨XxE,(zp true [11,55] [32] 0 1 (by decide)),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),XxE⟩,⟨Xqq,(zp true [11,31,47] [] 0 0 (by decide)),Xqq,Xqq⟩,⟨Xca,(R (R (zp true [22,31,38] [] 0 0 (by decide)) u23 23) u87 87),Xca,Xca⟩,⟨XdO,(zp false [23,33] [46] 0 1 (by decide)),XdO,XdO⟩⟩,⟨⟨(R u30 XxF 30),(R (R (zp true [22,26] [32] 0 0 (by decide)) u23 23) u87 87),(R (zp false [33,39,53] [] 0 0 (by decide)) u104 104),(R u30 XxF 30)⟩,⟨Xqr,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Xqr,Xqr⟩,⟨Xqs,(zp true [26,47,62] [] 0 0 (by decide)),Xqs,Xqs⟩,⟨Xqt,(R (R XrN u64 64) u128 128),Xqt,Xqt⟩⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
