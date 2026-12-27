import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s33491 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162411) (lf 57349) (lf 57349)) (node (lf 57727112241161) (lf 1135030264486920288) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769540) (lf 139649252048936) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807456308923179341512744) (lf 9002947933666353479692) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 756683911430455428) (lf 3342691) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1581201) (lf 136349106503696) (lf 1581201) (lf 1581201)) (node (lf 53331750412361) (lf 8855337974269622157364) (lf 53331750412361) (lf 53331750412361)) (node (lf 110621361578709332567834702) (lf 882808893406216248) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 44531361898509) (lf 1008913528579162128) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825639465) (lf 864790088797028380) (lf 3825639465) (lf 3825639465)) (node (lf 1777863) (lf 7379562422871689527354) (lf 1777863) (lf 1777863)) (lf 2023543)) (node (node (lf 12550627475) (lf 1144021519816441908) (lf 12550627475) (lf 12550627475)) (node (lf 21475369022) (lf 900814494077878302) (lf 21475369022) (lf 21475369022)) (node (lf 1585320401457315920) (lf 9298167931624653324364) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1148555359906676926))) (node (node (node (lf 1597587) (lf 3375425) (lf 1597587) (lf 1597587)) (node (lf 15637881001) (lf 900799095143366672) (lf 15637881001) (lf 15637881001)) (node (lf 8634004080183119200394) (lf 13691617356) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150634525732254580904) (lf 846774596413046804) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 15944059559947) (lf 3408241) (lf 15944059559947) (lf 15944059559947)) (node (lf 11289920815357093109794) (lf 7527172381168909221904) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 114912858317001) (lf 9298276004821570879540) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856946281) (lf 15839232108) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10805715085) (lf 123158389325852) (lf 10805715085) (lf 10805715085)) (node (lf 1531963) (lf 864793387331960860) (lf 1531963) (lf 1531963)) (node (lf 1777865) (lf 9298086856935755857978) (lf 1777865) (lf 1777865)) (lf 13872496543863466033208)) (node (node (lf 105014166282383) (lf 15033720928) (lf 105014166282383) (lf 105014166282383)) (node (lf 1663171) (lf 9371756724247253647390) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 1826976) (lf 1990887) (lf 1990887)) (lf 3227913))) (node (node (node (lf 13221568645) (lf 3457353) (lf 13221568645) (lf 13221568645)) (node (lf 15906218155) (lf 9297870661063897497616) (lf 15906218155) (lf 15906218155)) (node (lf 130305886871693) (lf 1144024268058640456) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930667) (lf 855785095008075832) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 112711552835717) (lf 3187075) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638464533) (lf 9372026932528314974224) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085524113) (lf 131954281152576) (lf 123709085524113) (lf 123709085524113)) (lf 1085498367919587536)) (node (node (lf 1946329107) (lf 1080971123556745246) (lf 1946329107) (lf 1946329107)) (node (lf 103916399665325) (lf 1008916274136809500) (lf 103916399665325) (lf 103916399665325)) (node (lf 2056413) (lf 9150503900445091135552) (lf 2056413) (lf 2056413)) (lf 17114833147)) (node (node (lf 319523) (lf 17047249022) (lf 319523) (lf 319523)) (node (lf 4899528711) (lf 7527136360068471586846) (lf 4899528711) (lf 4899528711)) (node (lf 15906709733) (lf 828750301493657608) (lf 15906709733) (lf 15906709733)) (lf 3490065))) (node (node (node (lf 11208417415) (lf 3424599) (lf 11208417415) (lf 11208417415)) (node (lf 1564839) (lf 1144008873016803344) (lf 1564839) (lf 1564839)) (node (lf 100948774286038799349235726) (lf 112162266251316) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057627309) (lf 16375873652) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9961593097067773902854) (lf 1597475) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 103916265447589) (lf 11274616860) (lf 103916265447589) (lf 103916265447589)) (node (lf 134155184308372) (lf 139651667968076) (lf 134155184308372) (lf 134155184308372)) (lf 139104933028083)) (node (node (lf 1261056275651919880) (lf 136350985551907) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1432179870104240158) (lf 1135030259721961500) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 16980386013) (lf 8265060189303468556360) (lf 16980386013) (lf 16980386013)) (lf 1711436585663037532)) (node (node (lf 8412490009117514285188) (lf 1117002666804314179) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135754527527676485877828) (lf 9298239963929923944478) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257831) (lf 10738565132) (lf 15638257831) (lf 15638257831)) (lf 3408159)))) (node (node (node (node (lf 1138821) (lf 3326251) (lf 1138821) (lf 1138821)) (node (lf 57728185999369) (lf 1135039060579942512) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443769480) (lf 8265006128515753967656) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108608430249) (lf 130851279847436) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 900812294115631236) (lf 3309929) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11611218065) (lf 7379535378184181071888) (lf 11611218065) (lf 11611218065)) (node (lf 53331750412305) (lf 8855355988668131672116) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192058063) (lf 104465953177656) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1225023080250851340) (lf 1135014318145765392) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 8120705081) (lf 1116991671687872540) (lf 8120705081) (lf 8120705081)) (node (lf 2023647) (lf 9298023806540972556346) (lf 2023647) (lf 2023647)) (lf 8523800679)) (node (node (lf 10478164980977407000588) (lf 13087752250) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575609) (lf 1080958479173025822) (lf 12953575609) (lf 12953575609)) (node (lf 1013431976714764448) (lf 9298239990318203011150) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3187075))) (node (node (node (lf 1409359877) (lf 3506497) (lf 1409359877) (lf 1409359877)) (node (lf 1342130966965346338) (lf 1080943082922541072) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 44535388872717) (lf 16644407416) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742795) (lf 9002866873271107174420) (lf 7315742795) (lf 7315742795))) (node (node (lf 42333143965709) (lf 3506545) (lf 42333143965709) (lf 42333143965709)) (node (lf 837768498751226002) (lf 9150485859658302554128) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123709085573321) (lf 109963645616186) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488510992464) (lf 114362363281476) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 114909770817673) (lf 131954482479132) (lf 114909770817673) (lf 114909770817673)) (node (lf 11585104749883086422042) (lf 1116994970222805020) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16711885001) (lf 9298239979323086733370) (lf 16711885001) (lf 16711885001)) (lf 136904835801273)) (node (node (lf 8191210140627843072142) (lf 16107462768) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11953940559313576148996) (lf 112160789856286) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925315) (lf 13154017348) (lf 1925315) (lf 1925315)) (lf 3195149))) (node (node (node (lf 11074183301) (lf 3375437) (lf 11074183301) (lf 11074183301)) (node (lf 11611185293) (lf 7527028265980833103888) (lf 11611185293) (lf 11611185293)) (node (lf 130306960629957) (lf 1008919577772163150) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016824881924623630630988) (lf 104466222415934) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 918828891648401546) (lf 3416479) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11363716797751741530132) (lf 94568603435036) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8265082710607389065360) (lf 112163608428616) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16443662515)) (node (node (lf 12147925125) (lf 13087604776) (lf 12147925125) (lf 12147925125)) (node (lf 139101174472885) (lf 927853678659469340) (lf 139101174472885) (lf 139101174472885)) (node (lf 1663131) (lf 8855365002464456196160) (lf 1663131) (lf 1663131)) (lf 17114816755)) (node (node (lf 1368227) (lf 1080971125435793466) (lf 1368227) (lf 1368227)) (node (lf 13893181639) (lf 9371810767442782191646) (lf 13893181639) (lf 13893181639)) (node (lf 16443613413) (lf 1044938476770623496) (lf 16443613413) (lf 16443613413)) (lf 3408153))) (node (node (node (lf 1140924423) (lf 3318163) (lf 1140924423) (lf 1140924423)) (node (lf 1958079) (lf 7527082309176361648144) (lf 1958079) (lf 1958079)) (node (lf 131405666967695) (lf 136351522422836) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127393965) (lf 101166076067876) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 113809185431687) (lf 107212047613968) (lf 113809185431687) (lf 113809185431687)) (node (lf 134702591025317) (lf 1008898681950502940) (lf 134702591025317) (lf 134702591025317)) (node (lf 729159) (lf 138552290541646) (lf 729159) (lf 729159)) (lf 139104664576181)) (node (node (lf 1261056277933621256) (lf 139651064365182) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 140200686117051) (lf 1135043453861691420) (lf 140200686117051) (lf 140200686117051)) (node (lf 794719) (lf 9150512912042392404040) (lf 794719) (lf 794719)) (lf 1139548160517701820)) (node (node (lf 1324080283297005574) (lf 1008918479804039244) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 99135754527527676485861384) (lf 11544100904) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15503777959) (lf 93467883945996) (lf 15503777959) (lf 15503777959)) (lf 3522847)))) (node (node (node (node (lf 1138823) (lf 3309875) (lf 1138823) (lf 1138823)) (node (lf 12416524455) (lf 1144052856904466556) (lf 12416524455) (lf 12416524455)) (node (lf 7181279307) (lf 12081004596) (lf 7181279307) (lf 7181279307)) (node (lf 128108474212521) (lf 10738581518) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9597722763) (lf 3244397) (lf 9597722763) (lf 9597722763)) (node (lf 16174653585) (lf 7379562399781945344016) (lf 16174653585) (lf 16174653585)) (node (lf 44535388905489) (lf 9298086853637220974644) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203773485263) (lf 134152767569976) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9731956877) (lf 286748) (lf 9731956877) (lf 9731956877)) (node (lf 136901614280873) (lf 13422362652) (lf 136901614280873) (lf 136901614280873)) (node (lf 1108007568620961942) (lf 9150485882748046737466) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 17114783987)) (node (node (lf 1279072873654419468) (lf 13087801408) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12953526433) (lf 6862999530218191224862) (lf 12953526433) (lf 12953526433)) (node (lf 876647) (lf 9372081032898448162936) (lf 876647) (lf 876647)) (lf 3285391))) (node (node (node (lf 2483134469) (lf 3195205) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431499) (lf 774706006990241808) (lf 102815948431499) (lf 102815948431499)) (node (lf 100344237589254090412032012) (lf 918836590108311610) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846266603) (lf 11007164452) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887797105876965343236) (lf 3252619) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1089973376418857106) (lf 8265060158517142978576) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709085573265) (lf 131953878499386) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192107241) (lf 129756331606096) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 82814444134824463330082835) (lf 756694358199435294) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9224227824150620029098) (lf 918839882200645660) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 680011) (lf 7527172407557188288576) (lf 680011) (lf 680011)) (lf 9187586568371679461560)) (node (node (lf 123708011454623) (lf 16644333688) (lf 123708011454623) (lf 123708011454623)) (node (lf 112713432342661) (lf 136350046027806) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315726437) (lf 15570108499) (lf 7315726437) (lf 7315726437)) (lf 3162383))) (node (node (node (lf 1006706695) (lf 3539277) (lf 1006706695) (lf 1006706695)) (node (lf 15906218125) (lf 11543904272) (lf 15906218125) (lf 15906218125)) (node (lf 8707800064226900869260) (lf 1117015864433901664) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091627) (lf 1098982773421408318) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 17043571204107) (lf 3539325) (lf 17043571204107) (lf 17043571204107)) (node (lf 101716973740181) (lf 900806791724777500) (lf 101716973740181) (lf 101716973740181)) (node (lf 8855446076609772716176) (lf 136352864600136) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 2007157)) (node (node (lf 253975) (lf 1409187) (lf 253975) (lf 253975)) (node (lf 1135012671898730676) (lf 1144026463994478620) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 6510321741) (lf 8855446067257749012544) (lf 6510321741) (lf 6510321741)) (lf 16846250171)) (node (node (lf 10773348921001831055364) (lf 1008913531800387648) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893165191) (lf 8265060166213724373022) (lf 13893165191) (lf 13893165191)) (node (lf 16443547813) (lf 114358336749576) (lf 16443547813) (lf 16443547813)) (lf 3522841))) (node (node (node (lf 4899086345) (lf 3473761) (lf 4899086345) (lf 4899086345)) (node (lf 1071961176328683662) (lf 9371756716550672252944) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8781650092566125297806) (lf 7600896326860307644468) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298240007368015970476) (lf 12617826342) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10671480971) (lf 10939924496) (lf 10671480971) (lf 10671480971)) (node (lf 9002857885867424759972) (lf 102266124582940) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 974931) (lf 138553498501216) (lf 974931) (lf 974931)) (lf 16712114405)) (node (node (lf 1946378251) (lf 13087703092) (lf 1946378251) (lf 1946378251)) (node (lf 12819325087) (lf 6862945487022662680606) (lf 12819325087) (lf 12819325087)) (node (lf 1843423) (lf 9298239987019668127816) (lf 1843423) (lf 1843423)) (lf 14093884496544902529118)) (node (node (lf 11342766215) (lf 1144026466477916236) (lf 11342766215) (lf 11342766215)) (node (lf 128106595147913) (lf 102265856147496) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642341) (lf 101164465455116) (lf 66528037642341) (lf 66528037642341)) (lf 3309861)))) (node (node (node (node (lf 1204363) (lf 3391803) (lf 1204363) (lf 1204363)) (node (lf 11342749833) (lf 810727101253779472) (lf 11342749833) (lf 11342749833)) (node (lf 15772262603) (lf 1144013272942362676) (lf 15772262603) (lf 15772262603)) (node (lf 136904835670185) (lf 114358739402766) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13624270987) (lf 3244399) (lf 13624270987) (lf 13624270987)) (node (lf 16174817425) (lf 8855301925681393827856) (lf 16174817425) (lf 16174817425)) (node (lf 62128917192777) (lf 9371954894725486215220) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911055) (lf 1098992670905106512) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715087) (lf 102265520603164) (lf 10805715087) (lf 10805715087)) (node (lf 136352328261812) (lf 16107044892) (lf 136352328261812) (lf 136352328261812)) (node (lf 8120901705) (lf 9298077849736501100602) (lf 8120901705) (lf 8120901705)) (lf 66528440295481)) (node (node (lf 10551960982613777399822) (lf 13690830915) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 581699) (lf 7600869293167915466782) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 1062926485121818636) (lf 1990885) (lf 1990885)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 3342661) (lf 4630814725) (lf 4630814725)) (node (lf 8633913990596238000266) (lf 7084261372214724771856) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100344827939109294114897932) (lf 1144016571477246010) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943819) (lf 103366039699506) (lf 16040943819) (lf 16040943819))) (node (node (lf 112709673787531) (lf 3449251) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325255864371) (lf 8855364976076177129488) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912724066449) (lf 109964048269376) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175194321) (lf 134155988795496) (lf 16175194321) (lf 16175194321))) (node (node (lf 12013723795) (lf 13087522846) (lf 12013723795) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 1116998268757737500) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 614427) (lf 9150485886046581620800) (lf 614427) (lf 614427)) (lf 8523849851)) (node (node (lf 123158188531870) (lf 16913031292) (lf 123158188531870) (lf 123158188531870)) (node (lf 13758931077) (lf 8855274911780210950174) (lf 13758931077) (lf 13758931077)) (node (lf 7315693637) (lf 7674476113383164837896) (lf 7315693637) (lf 7315693637)) (lf 3375377))) (node (node (node (lf 9597689991) (lf 3457359) (lf 9597689991) (lf 9597689991)) (node (lf 1400999) (lf 927836090902626320) (lf 1400999) (lf 1400999)) (node (lf 1695823) (lf 1144050656337707128) (lf 1695823) (lf 1695823)) (node (lf 139104396091621) (lf 13959954512) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 43432789794827) (lf 3441023) (lf 43432789794827) (lf 43432789794827)) (node (lf 134702859460787) (lf 1080950779503951900) (lf 134702859460787) (lf 134702859460787)) (node (lf 16443449541) (lf 123158993305676) (lf 16443449541) (lf 16443449541)) (lf 68727597867061)) (node (node (lf 86871553228934) (lf 112163273670732) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356244511) (lf 1135020364117164060) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241755165) (lf 9298276011418640646208) (lf 6241755165) (lf 6241755165)) (lf 1711436586065756268)) (node (node (lf 125906229469349) (lf 918844288233209928) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874309) (lf 8855364983772758523934) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 78074720927756) (lf 7449927719) (lf 7449927719)) (lf 3473693))) (node (node (node (lf 110510650499207) (lf 3162467) (lf 110510650499207) (lf 110510650499207)) (node (lf 1974445) (lf 112159850332176) (lf 1974445) (lf 1974445)) (node (lf 44535523156041) (lf 8855301945472603127860) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856897103) (lf 114360618450986) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 13892837519) (lf 864780748316999696) (lf 13892837519) (lf 13892837519)) (node (lf 1515577) (lf 131952938975260) (lf 1515577) (lf 1515577)) (node (lf 581655) (lf 139654083887216) (lf 581655) (lf 581655)) (lf 139104664461493)) (node (node (lf 3959676955) (lf 1116999922052169780) (lf 3959676955) (lf 3959676955)) (node (lf 1144019871287689374) (lf 9150341752166807830558) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1843297) (lf 8265069198701746569292) (lf 1843297) (lf 1843297)) (lf 140204578889967)) (node (node (lf 22542605918217) (lf 1080987066810892384) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595131529) (lf 123156577386536) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 104463000387596) (lf 62129453998121) (lf 62129453998121)) (lf 3227943))))) (node (node (node (node (node (lf 90119) (lf 3195179) (lf 90119) (lf 90119)) (node (lf 31338833158153) (lf 1144037463741677664) (lf 31338833158153) (lf 31338833158153)) (node (lf 7969930299079227113608) (lf 7600896320263237877800) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803303) (lf 114358605185036) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 900799099506311300) (lf 3178857) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1974465) (lf 138548129792016) (lf 1974465) (lf 1974465)) (node (lf 62127843434569) (lf 9150485879449511854132) (lf 62127843434569) (lf 62127843434569)) (node (lf 13503521126143666995278) (lf 1062952878501363768) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 44531361898505) (lf 1080971122617221136) (lf 44531361898505) (lf 44531361898505)) (node (lf 8120639541) (lf 900818886352863260) (lf 8120639541) (lf 8120639541)) (node (lf 2023641) (lf 7527136375461634375738) (lf 2023641) (lf 2023641)) (lf 8523817079)) (node (node (lf 12550627467) (lf 12482723875) (lf 12550627467) (lf 12550627467)) (node (lf 175926223028280) (lf 918828892587393054) (lf 175926223028280) (lf 175926223028280)) (node (lf 123709622460577) (lf 9372062994310682837068) (lf 123709622460577) (lf 123709622460577)) (lf 1148553160883421374))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749897) (lf 918813493921284112) (lf 15637749897) (lf 15637749897)) (node (lf 1679437) (lf 13825835086) (lf 1679437) (lf 1679437)) (node (lf 9150666052579047833768) (lf 9002812830075578630164) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 42332338626571) (lf 3441009) (lf 42332338626571) (lf 42332338626571)) (node (lf 11289920812058490978322) (lf 7600959357463881646096) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 123709085573325) (lf 9372062981116543303732) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856946257) (lf 15973449838) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114909770817677) (lf 131948911812636) (lf 114909770817677) (lf 114909770817677)) (node (lf 34638576115755) (lf 900822184887795740) (lf 34638576115755) (lf 34638576115755)) (node (lf 2040025) (lf 9371873833230728282170) (lf 2040025) (lf 2040025)) (lf 13872496543862660726840)) (node (node (lf 8191075032088930599054) (lf 15033172035) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1613893) (lf 102265185058846) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 12348710968) (lf 1892547) (lf 1892547)) (lf 3293449))) (node (node (node (lf 10000375941) (lf 3490121) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 9371657637358869921808) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323589) (lf 1008918478260535372) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792478797) (lf 1044936279357980728) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 774698310208405636) (lf 3219847) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64325255864357) (lf 9298275985030361579536) (lf 64325255864357) (lf 64325255864357)) (node (lf 132505178546321) (lf 136352327729216) (lf 132505178546321) (lf 132505178546321)) (lf 1990771)) (node (node (lf 1946329093) (lf 1134996726899245086) (lf 1946329093) (lf 1946329093)) (node (lf 139100906021045) (lf 1080973869248479260) (lf 139100906021045) (lf 139100906021045)) (node (lf 1810587) (lf 9298077853035035983936) (lf 1810587) (lf 1810587)) (lf 16980599027)) (node (node (lf 352291) (lf 918841538850160698) (lf 352291) (lf 352291)) (node (lf 6912860231) (lf 8265006123018195828766) (lf 6912860231) (lf 6912860231)) (node (lf 16443580645) (lf 936836692550746120) (lf 16443580645) (lf 16443580645)) (lf 3522833))) (node (node (node (lf 13356032135) (lf 3359067) (lf 13356032135) (lf 13356032135)) (node (lf 1368207) (lf 98965710602256) (lf 1368207) (lf 1368207)) (node (lf 100949364644900102929465358) (lf 113261777895476) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590605) (lf 97867541135396) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 87420906365067) (lf 136352529055779) (lf 87420906365067) (lf 87420906365067)) (node (lf 103916265447573) (lf 864783491727163420) (lf 103916265447573) (lf 103916265447573)) (node (lf 134154915709076) (lf 123159127523406) (lf 134154915709076) (lf 134154915709076)) (lf 16712114419)) (node (node (lf 1261056277933637652) (lf 136350985551939) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1432213955031851066) (lf 1117024657037197340) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1810637) (lf 8855355999663247949896) (lf 1810637) (lf 1810637)) (lf 1139548161054703836)) (node (node (lf 8412526037914533249156) (lf 1117002671837872200) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 99135164195684672269221896) (lf 9372026940224896368670) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577847527) (lf 7674584201973245181964) (lf 16577847527) (lf 16577847527)) (lf 3440927)))) (node (node (node (node (lf 1204357) (lf 3162419) (lf 1204357) (lf 1204357)) (node (lf 10920940896786378440712) (lf 1144046259834699888) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8560262142083443753096) (lf 8855301938875533361192) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803301) (lf 134149814779916) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1006739467) (lf 3342697) (lf 1006739467) (lf 1006739467)) (node (lf 16174653609) (lf 9150422809263519252496) (lf 16174653609) (lf 16174653609)) (node (lf 62127843434513) (lf 9150503893848021368884) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203907735759) (lf 114361557975096) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1225023080250851336) (lf 1144021517400522768) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 8120639529) (lf 1144013269854748700) (lf 8120639529) (lf 8120639529)) (node (lf 2023623) (lf 9371810782835944980538) (lf 2023623) (lf 2023623)) (lf 16712130803)) (node (node (lf 1279072873654468628) (lf 12885426211) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 106115691389089) (lf 1116987276192055326) (lf 106115691389089) (lf 106115691389089)) (node (lf 1013431976714698912) (lf 9298276019115222040654) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3195139))) (node (node (node (lf 2483101701) (lf 3522881) (lf 2483101701) (lf 2483101701)) (node (lf 1342130965958639626) (lf 1116971880478375952) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 59928820162573) (lf 16912842876) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742763) (lf 130851816718356) (lf 7315742763) (lf 7315742763))) (node (node (lf 42333143932933) (lf 3539313) (lf 42333143932933) (lf 42333143932933)) (node (lf 1089973376486105250) (lf 9298059812248247402512) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 132505178595529) (lf 112162668904506) (lf 132505178595529) (lf 132505178595529)) (node (lf 1657386792662171728) (lf 129755526299716) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 14026940553) (lf 136352529055772) (lf 14026940553) (lf 14026940553)) (node (lf 105016045559987) (lf 1135009369000722460) (lf 105016045559987) (lf 105016045559987)) (node (lf 761931) (lf 9298276008120105762874) (lf 761931) (lf 761931)) (lf 1121531563521933528)) (node (node (lf 8191210140077751713934) (lf 16107044931) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953940561512599404548) (lf 113260301500446) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990851) (lf 1062963868517163088) (lf 1990851) (lf 1990851)) (lf 3244301))) (node (node (node (lf 13221666949) (lf 3391821) (lf 13221666949) (lf 13221666949)) (node (lf 15906218149) (lf 8855193839290336739344) (lf 15906218149) (lf 15906218149)) (node (lf 130305886822541) (lf 1117005968829251662) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429788193594314408036) (lf 114361827065936) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 918828891447050372) (lf 3441021) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11363716797751741415444) (lf 10603446300) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 8855378520966094717072) (lf 113263120072776) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16577880243)) (node (node (lf 98966046916740) (lf 900827139132686376) (lf 98966046916740) (lf 98966046916740)) (node (lf 139101174472877) (lf 1008918473160097820) (lf 139101174472877) (lf 139101174472877)) (node (lf 2056347) (lf 9150512907644345892928) (lf 2056347) (lf 2056347)) (lf 17114816747)) (node (node (lf 1400995) (lf 1135009371618508858) (lf 1400995) (lf 1400995)) (node (lf 15503794375) (lf 8855337962174994251806) (lf 15503794375) (lf 15503794375)) (node (lf 15906676933) (lf 1098981672299167752) (lf 15906676933) (lf 15906676933)) (lf 3424537))) (node (node (node (lf 4899020807) (lf 3375457) (lf 4899020807) (lf 4899020807)) (node (lf 1958031) (lf 7600869285471334072336) (lf 1958031) (lf 1958031)) (node (lf 131405532717199) (lf 138550545711156) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298240007368016167116) (lf 12617809956) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10671497359) (lf 94568939913232) (lf 10671497359) (lf 10671497359)) (node (lf 134702591025301) (lf 1080956277062172700) (lf 134702591025301) (lf 134702591025301)) (node (lf 974937) (lf 139651802185806) (lf 974937) (lf 974937)) (lf 16443662517)) (node (node (lf 1269787) (lf 12080021539) (lf 1269787) (lf 1269787)) (node (lf 12953575583) (lf 1144050653250650140) (lf 12953575583) (lf 12953575583)) (node (lf 778319) (lf 9298086864632337252424) (lf 778319) (lf 778319)) (lf 9335178535360133824700)) (node (node (lf 1324114368224616482) (lf 1080976073842098252) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 128106595147973) (lf 98967321215016) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 97865930522636) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178789)))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 1204359) (lf 1204359)) (node (lf 11342766217) (lf 711647907975233552) (lf 11342766217) (lf 11342766217)) (node (lf 5167996939) (lf 837768498280611892) (lf 5167996939) (lf 5167996939)) (node (lf 136905372803273) (lf 12617629710) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10403029131) (lf 3309933) (lf 10403029131) (lf 10403029131)) (node (lf 12953395345) (lf 7527136352371890192400) (lf 12953395345) (lf 12953395345)) (node (lf 62128917192781) (lf 9371873829932193398836) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718443) (lf 12752224318) (lf 17114718443) (lf 17114718443))) (node (node (lf 88520417992841) (lf 1335324) (lf 88520417992841) (lf 88520417992841)) (node (lf 136902151184553) (lf 13690830876) (lf 136902151184553) (lf 136902151184553)) (node (lf 6510288969) (lf 9298059835337991585850) (lf 6510288969) (lf 6510288969)) (lf 17114783975)) (node (node (lf 1302559) (lf 13423370312) (lf 1302559) (lf 1302559)) (node (lf 869299194305118368) (lf 7084360459103108497438) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 106994141370981130044981282) (lf 630578720192692232) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293443))) (node (node (node (lf 4630618117) (lf 3227973) (lf 4630618117) (lf 4630618117)) (node (lf 129205167038635) (lf 6641539514444890226704) (lf 129205167038635) (lf 129205167038635)) (node (lf 100344827885064449117683724) (lf 1008908582655885370) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726091) (lf 11141382182) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887797112474236461066) (lf 3375481) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1482805) (lf 8855355968876922372112) (lf 1482805) (lf 1482805)) (node (lf 132505178595473) (lf 136351925076026) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194349) (lf 130855843250256) (lf 16175194349) (lf 16175194349))) (node (node (lf 10134659219) (lf 10603487262) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029082) (lf 927847081589604380) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1007699) (lf 7600959383852160712768) (lf 1007699) (lf 1007699)) (lf 1121531562716496056)) (node (node (lf 123708011454609) (lf 16643981379) (lf 123708011454609) (lf 123708011454609)) (node (lf 15369576645) (lf 138549069316126) (lf 15369576645) (lf 15369576645)) (node (lf 7047258181) (lf 720652915320127496) (lf 7047258181) (lf 7047258181)) (lf 3211535))) (node (node (node (lf 2617319431) (lf 3359055) (lf 2617319431) (lf 2617319431)) (node (lf 130304812884133) (lf 837764098355052560) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132620) (lf 1144037462198173792) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127639757) (lf 12751994942) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 43431850270731) (lf 3359103) (lf 43431850270731) (lf 43431850270731)) (node (lf 134702591025331) (lf 918821190502694940) (lf 134702591025331) (lf 134702591025331)) (node (lf 680003) (lf 138551887888456) (lf 680003) (lf 680003)) (lf 68727597867123)) (node (node (lf 188423) (lf 1597612) (lf 188423) (lf 188423)) (node (lf 1135012671898730668) (lf 1008919572671741980) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 8389402717) (lf 9150666030031676768320) (lf 8389402717) (lf 8389402717)) (lf 9372081034555501134010)) (node (node (lf 88255274414891845003001860) (lf 1135012670153392192) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486430125394151096454) (lf 8855355976573503766558) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 127552476479496) (lf 15369543845) (lf 15369543845)) (lf 3375389))) (node (node (node (lf 40134926016521) (lf 3490145) (lf 40134926016521) (lf 40134926016521)) (node (lf 1417385) (lf 102264245534736) (lf 1417385) (lf 1417385)) (node (lf 8781650092566125265038) (lf 8855274923874838855732) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298226494919463764140) (lf 7674674290458467172394) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 113810124955787) (lf 9664225296) (lf 113810124955787) (lf 113810124955787)) (node (lf 9002857885867424759956) (lf 112161729380380) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 679959) (lf 139653010145376) (lf 679959) (lf 679959)) (lf 136905641205941)) (node (node (lf 3959660571) (lf 900827139937992756) (lf 3959660571) (lf 3959660571)) (node (lf 17114325179) (lf 7379454321087469649950) (lf 17114325179) (lf 17114325179)) (node (lf 1827023) (lf 9372026963314640552008) (lf 1827023) (lf 1827023)) (lf 14093884496544902398014)) (node (node (lf 1035920284480454790) (lf 1144026468625399884) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107132035269) (lf 105564391079976) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129454227529) (lf 1098981672567603212) (lf 62129454227529) (lf 62129454227529)) (lf 3326245)))) (node (node (node (node (lf 1335435) (lf 3162431) (lf 1335435) (lf 1335435)) (node (lf 15637749925) (lf 9663905808) (lf 15637749925) (lf 15637749925)) (node (lf 13758980235) (lf 12483657786) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579048063176) (lf 10738630676) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13624500363) (lf 3285391) (lf 13624500363) (lf 13624500363)) (node (lf 1080969475229286544) (lf 9150449830861283524624) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 53331750363153) (lf 9150666023434607001652) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718415) (lf 13960183888) (lf 17114718415) (lf 17114718415))) (node (node (lf 14026940559) (lf 109964249595932) (lf 14026940559) (lf 14026940559)) (node (lf 136351858458792) (lf 16643981340) (lf 136351858458792) (lf 136351858458792)) (node (lf 729161) (lf 9371864826031473524794) (lf 729161) (lf 729161)) (lf 66528306077753)) (node (node (lf 10551960982613777367054) (lf 13691805772) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 614467) (lf 8855247890182446678046) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 9395920908) (lf 1876163) (lf 1876163)) (lf 3547567))) (node (node (node (lf 9463472261) (lf 3293511) (lf 9463472261) (lf 9463472261)) (node (lf 11611234469) (lf 7526983229984559317008) (lf 11611234469) (lf 11611234469)) (node (lf 114912724082885) (lf 1008916279237279816) (lf 114912724082885) (lf 114912724082885)) (node (lf 15772246187) (lf 855781796473192498) (lf 15772246187) (lf 15772246187))) (node (node (lf 112711552835723) (lf 3473785) (lf 112711552835723) (lf 112711552835723)) (node (lf 29140480991253) (lf 9298086833846011674640) (lf 29140480991253) (lf 29140480991253)) (node (lf 132506252353741) (lf 112163071557696) (lf 132506252353741) (lf 132506252353741)) (lf 16175177961)) (node (node (lf 12013756563) (lf 878304192522305566) (lf 12013756563) (lf 12013756563)) (node (lf 106115557187765) (lf 1135012667535654940) (lf 106115557187765) (lf 106115557187765)) (node (lf 1007643) (lf 9298059838636526469184) (lf 1007643) (lf 1007643)) (lf 8389615723)) (node (node (lf 1008911880453079184) (lf 17046683683) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412634141899923931268) (lf 9150422816960100646942) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 8559919828922833928200) (lf 7315693605) (lf 7315693605)) (lf 3408145))) (node (node (node (lf 10134560903) (lf 3490127) (lf 10134560903) (lf 10134560903)) (node (lf 1564843) (lf 1008900884195442704) (lf 1564843) (lf 1564843)) (node (lf 61028331806735) (lf 102266661453876) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057823949) (lf 15570567272) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 43432789794823) (lf 3473791) (lf 43432789794823) (lf 43432789794823)) (node (lf 99517816152213) (lf 1116979577059786780) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443285653) (lf 131955086458956) (lf 16443285653) (lf 16443285653)) (lf 68727329300533)) (node (node (lf 3825393673) (lf 123156846370912) (lf 3825393673) (lf 3825393673)) (node (lf 69823350956091) (lf 1144027563506122780) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389369885) (lf 9372062987713613070400) (lf 8389369885) (lf 8389369885)) (lf 1711436586065756252)) (node (node (lf 125906229502117) (lf 1008916280780783688) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 9150512888952648220702) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 7674512144379207122956) (lf 16040927463) (lf 16040927463)) (lf 3490077))) (node (node (node (lf 110512261111943) (lf 3195235) (lf 110512261111943) (lf 110512261111943)) (node (lf 1581225) (lf 113259361976336) (lf 1581225) (lf 1581225)) (node (lf 53331750412365) (lf 9298023803242437673012) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574799) (lf 101167015591986) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7600770206283894702214) (lf 878307490117713936) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35737953542185) (lf 136350985551900) (lf 35737953542185) (lf 35737953542185)) (node (lf 974871) (lf 138555109113976) (lf 974871) (lf 974871)) (lf 16980549813)) (node (node (lf 10671579283) (lf 1135014320561684532) (lf 10671579283) (lf 10671579283)) (node (lf 1581121) (lf 810742501530304542) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 8855365009061525962828) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 140204578824383)) (node (node (lf 57727112241189) (lf 1080987068958376032) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668971721) (lf 131952670539816) (lf 128107668971721) (lf 128107668971721)) (node (lf 66527500509225) (lf 7674728317161321299980) (lf 66527500509225) (lf 66527500509225)) (lf 3309863))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244331) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 1117024662070427760) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560226109437932765320) (lf 9297996775047603634216) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835915977) (lf 127552744914956) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7379454313395251101828) (lf 3211625) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1974417) (lf 139647641436176) (lf 1974417) (lf 1974417)) (node (lf 44535523123217) (lf 9298059832039456702516) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203907735787) (lf 1098981675520393272) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 44531361882121) (lf 1116999919636250640) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362543145) (lf 927840484519739420) (lf 4362543145) (lf 4362543145)) (node (lf 1777815) (lf 8855301948771138011194) (lf 1777815) (lf 1777815)) (lf 8121147495)) (node (node (lf 837756402512576650) (lf 12483584058) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 21475369016) (lf 927836091842150430) (lf 21475369016) (lf 21475369016)) (node (lf 1013431976714764496) (lf 9372081008709192351820) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 9408965512754617893054))) (node (node (node (lf 1089541) (lf 3440961) (lf 1089541) (lf 1089541)) (node (lf 8560118005452542083208) (lf 927820693310242832) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928551710733) (lf 15033794656) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150666052578913616040) (lf 101165002326036) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 15944059559941) (lf 3457393) (lf 15944059559941) (lf 15944059559941)) (node (lf 102816485367955) (lf 8265042144118633463824) (lf 102816485367955) (lf 102816485367955)) (node (lf 132505178595533) (lf 9372080995515052818484) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856913489) (lf 16376103028) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14026940557) (lf 131952334995484) (lf 14026940557) (lf 14026940557)) (node (lf 11585104751532957909018) (lf 927843783054671900) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101272265) (lf 9150593969139103825978) (lf 15101272265) (lf 15101272265)) (lf 13872496542763149099064)) (node (node (lf 8191210140627843104918) (lf 15033983072) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55530505183301) (lf 105563719991326) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892515) (lf 1540179) (lf 1892515) (lf 1892515)) (lf 3326217))) (node (node (node (lf 11074117765) (lf 3539273) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125925) (lf 92368640737296) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724033677) (lf 1117004869317623884) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930637) (lf 1098979474886524984) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918813498284261508) (lf 3375485) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64325255864341) (lf 9372062961325334003728) (lf 64325255864341) (lf 64325255864341)) (node (lf 132506252353681) (lf 138551351017536) (lf 132506252353681) (lf 132506252353681)) (lf 7852679219)) (node (node (lf 3557007381) (lf 1135014319085289502) (lf 3557007381) (lf 3557007381)) (node (lf 139100906021037) (lf 1135017065582231580) (lf 139100906021037) (lf 139100906021037)) (node (lf 2056415) (lf 9371864829330008408128) (lf 2056415) (lf 2056415)) (lf 16980599019)) (node (node (lf 417827) (lf 927843788759089210) (lf 417827) (lf 417827)) (node (lf 5302181895) (lf 9150449838557864919070) (lf 5302181895) (lf 5302181895)) (node (lf 15638241477) (lf 10738532360) (lf 15638241477) (lf 15638241477)) (lf 3424531))) (node (node (node (lf 7305658333200028598407) (lf 3391835) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1958055) (lf 6862999522521609830416) (lf 1958055) (lf 1958055)) (node (lf 100949364644900102929432590) (lf 123157382692916) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127590573) (lf 846777896021721124) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9731956875) (lf 89619861569552) (lf 9731956875) (lf 9731956875)) (node (lf 134702859493557) (lf 900812289282998300) (lf 134702859493557) (lf 134702859493557)) (node (lf 134155184144532) (lf 131955220676686) (lf 134155184144532) (lf 134155184144532)) (lf 136905641320629)) (node (node (lf 10330573028832359645192) (lf 136352529481848) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 12953575611) (lf 1135039055815114780) (lf 12953575611) (lf 12953575611)) (node (lf 2072797) (lf 9298077857433082495048) (lf 2072797) (lf 2072797)) (lf 1139548161054703804)) (node (node (lf 8412526040113556504708) (lf 1135017070347386952) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135754527523827993837576) (lf 9372062969021915398174) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040911047) (lf 90169349013516) (lf 16040911047) (lf 16040911047)) (lf 3473695)))) (node (node (node (node (lf 1335429) (lf 3227955) (lf 1335429) (lf 1335429)) (node (lf 10920940896786378424328) (lf 1135043458626453624) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1663051) (lf 9371846801737359360040) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 846758103335731214) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 2885787659) (lf 3178861) (lf 2885787659) (lf 2885787659)) (node (lf 12953428113) (lf 9297996761853464100880) (lf 12953428113) (lf 12953428113)) (node (lf 53331750395977) (lf 9371864822732938641460) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114734831) (lf 127555697705016) (lf 17114734831) (lf 17114734831))) (node (node (lf 1225023080250834952) (lf 89620801110044) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 106115288703145) (lf 12482723868) (lf 106115288703145) (lf 106115288703145)) (node (lf 1630359) (lf 7527172404258653405242) (lf 1630359) (lf 1630359)) (lf 17114800375)) (node (node (lf 1279072873654468620) (lf 12886237248) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 106115557171361) (lf 1144008873956327454) (lf 106115557171361) (lf 106115557171361)) (node (lf 1013431976446263456) (lf 9372081019704308629600) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3227907))) (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (node (lf 10994736881380117200906) (lf 1134986279256293392) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928551661581) (lf 17047060606) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 855774099891798052) (lf 7449960491) (lf 7449960491))) (node (node (lf 9887580933094851559428) (lf 3178869) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1089970077883973778) (lf 9371846788543219826704) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 114912858284177) (lf 113262180548666) (lf 114912858284177) (lf 114912858284177)) (node (lf 1657386792662138960) (lf 130855037943876) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14027071633) (lf 138551552344092) (lf 14027071633) (lf 14027071633)) (node (lf 103916399648923) (lf 1144016568389681180) (lf 103916399648923) (lf 103916399648923)) (node (lf 1007709) (lf 9372062984415078187066) (lf 1007709) (lf 1007709)) (lf 1121531563521933496)) (node (node (lf 106113677910161) (lf 16107724912) (lf 106113677910161) (lf 106113677910161)) (node (lf 13758963909) (lf 123155906297886) (lf 13758963909) (lf 13758963909)) (node (lf 1990819) (lf 13959323728) (lf 1990819) (lf 1990819)) (lf 3293453))) (node (node (node (lf 13221798021) (lf 3457357) (lf 13221798021) (lf 13221798021)) (node (lf 12684992653) (lf 9297915697060171284496) (lf 12684992653) (lf 12684992653)) (node (lf 8707854109071898132676) (lf 1144027566593523790) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429734148749317144652) (lf 130854501482606) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 918828891648401540) (lf 3473789) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103916265447603) (lf 837756396002066460) (lf 103916265447603) (lf 103916265447603)) (node (lf 8855446076609906966672) (lf 123158724870216) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16846315699)) (node (node (lf 1237015) (lf 1080971124227833896) (lf 1237015) (lf 1237015)) (node (lf 139100905971885) (lf 1080976068271767580) (lf 139100905971885) (lf 139100905971885)) (node (lf 1126021967398912154) (lf 9298086860234290741312) (lf 1126021967398912154) (lf 1126021967398912154)) (lf 17114816699)) (node (node (lf 1466531) (lf 1135014320964337722) (lf 1466531) (lf 1466531)) (node (lf 13490512007) (lf 9150485867354883948574) (lf 13490512007) (lf 13490512007)) (node (lf 15906676901) (lf 12617580552) (lf 15906676901) (lf 15906676901)) (lf 3473689))) (node (node (node (lf 1140924421) (lf 3408225) (lf 1140924421) (lf 1140924421)) (node (lf 16040419471) (lf 8855247882485865283600) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092566125297862) (lf 139650057355316) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298240007368016167084) (lf 114360215797796) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 113810124972175) (lf 107213927612432) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702859460757) (lf 98967589650460) (lf 134702859460757) (lf 134702859460757)) (node (lf 729111) (lf 131956428636256) (lf 729111) (lf 729111)) (lf 16980582645)) (node (node (lf 2080612379) (lf 12080930868) (lf 2080612379) (lf 2080612379)) (node (lf 17114341567) (lf 1144052852273938460) (lf 17114341567) (lf 17114341567)) (node (lf 1040479) (lf 9371873840927309676616) (lf 1040479) (lf 1040479)) (lf 1139544861982818492)) (node (node (lf 10847144904496058220550) (lf 1117004870861127756) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107132035271) (lf 7379508369780556333096) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 846777894411108364) (lf 1908841) (lf 1908841)) (lf 3195173)))) (node (node (node (node (lf 1335431) (lf 3506485) (lf 1335431) (lf 1335431)) (node (lf 15637749927) (lf 756683904920027152) (lf 15637749927) (lf 15637749927)) (node (lf 99740291179273090748661770) (lf 1008905284121002036) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803241) (lf 8707800029585975410702) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11476770955) (lf 3342701) (lf 11476770955) (lf 11476770955)) (node (lf 16174817449) (lf 7600923328666862616592) (lf 16174817449) (lf 16174817449)) (node (lf 53331750395921) (lf 8855446060660679245876) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203773452495) (lf 13154877508) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 9731956873) (lf 548892) (lf 9731956873) (lf 9731956873)) (node (lf 105565532881064) (lf 13825064988) (lf 105565532881064) (lf 105565532881064)) (node (lf 8120967257) (lf 9371846811632964010042) (lf 8120967257) (lf 8120967257)) (lf 1144050661371822310)) (node (node (lf 10551960965571011592206) (lf 13690830883) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1597507) (lf 7379508364282998194206) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 882782498349154316) (lf 1892581) (lf 1892581)) (lf 3326211))) (node (node (node (lf 2483200005) (lf 3260741) (lf 2483200005) (lf 2483200005)) (node (lf 12550758539) (lf 86871082516496) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114947084) (lf 1080966176693944378) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 103365502828586) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887797112474035109892) (lf 3408249) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 31339638579237) (lf 9298077826646756917264) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085556937) (lf 138550948364346) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074449) (lf 129757942218856) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10403094675) (lf 10940039198) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150619963546) (lf 1008911876090232860) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 679963) (lf 8265042170506912530496) (lf 679963) (lf 679963)) (lf 1121530463204868280)) (node (node (lf 105563922088080) (lf 16644595832) (lf 105563922088080) (lf 105563922088080)) (node (lf 13490495621) (lf 139648580960286) (lf 13490495621) (lf 13490495621)) (node (lf 7047258149) (lf 6789032397843495747592) (lf 7047258149) (lf 7047258149)) (lf 3293455))) (node (node (node (lf 4764803079) (lf 3408207) (lf 4764803079) (lf 4764803079)) (node (lf 130303739076749) (lf 900814493138354192) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 1117024660526923888) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639725) (lf 936856485370658884) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 17043571204103) (lf 3383707) (lf 17043571204103) (lf 17043571204103)) (node (lf 103915996995749) (lf 927828389891653660) (lf 103915996995749) (lf 103915996995749)) (node (lf 942163) (lf 139651399532616) (lf 942163) (lf 942163)) (lf 68727329415221)) (node (node (lf 10671546515) (lf 102266125443130) (lf 10671546515) (lf 10671546515)) (node (lf 1135012671898681516) (lf 1080977167783411740) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6510321693) (lf 9298239982621621616704) (lf 6510321693) (lf 6510321693)) (lf 2072701)) (node (node (lf 10773348927598900822020) (lf 1144021520621748288) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1646665) (lf 9150503881753393463326) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 130851011411976) (lf 7449944167) (lf 7449944167)) (lf 3391773))) (node (node (node (lf 4899282953) (lf 3514795) (lf 4899282953) (lf 4899282953)) (node (lf 1581229) (lf 105562780467216) (lf 1581229) (lf 1581229)) (node (lf 8781650092016033906830) (lf 9371783757939645825076) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007367613317292) (lf 101166478721066) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10671480967) (lf 13087408144) (lf 10671480967) (lf 10671480967)) (node (lf 9002839869819446395028) (lf 113261241024540) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778263) (lf 136355548954736) (lf 778263) (lf 778263)) (lf 16712114357)) (node (node (lf 2080595987) (lf 1008913530995081268) (lf 2080595987) (lf 2080595987)) (node (lf 140200551866527) (lf 7527028273677414498334) (lf 140200551866527) (lf 140200551866527)) (node (lf 2089183) (lf 9298276015816687157320) (lf 2089183) (lf 2089183)) (lf 14093884496544365527102)) (node (node (lf 1384489) (lf 1008919579315667022) (lf 1384489) (lf 1384489)) (node (lf 114912455598217) (lf 109962437656616) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642313) (lf 12617613324) (lf 66528037642313) (lf 66528037642313)) (lf 3162407)))) (node (node (node (node (lf 1597579) (lf 3244351) (lf 1597579) (lf 1597579)) (node (lf 128104447385737) (lf 837748699420655632) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772278987) (lf 12886310976) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052579048063144) (lf 846770198366470164) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7453250302387237781643) (lf 3342703) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 9298023783451228373008) (lf 1466419) (lf 1466419)) (node (lf 62127843385361) (lf 9298239976024551850036) (lf 62127843385361) (lf 62127843385361)) (node (lf 9372026984762366017742) (lf 1099005865044639848) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 9731940489) (lf 112161125400604) (lf 9731940489) (lf 9731940489)) (node (lf 136352328261800) (lf 16912449564) (lf 136352328261800) (lf 136352328261800)) (node (lf 991321) (lf 8265069188806141919290) (lf 991321) (lf 991321)) (lf 13872496543863466164312)) (node (node (lf 105014166282395) (lf 13826023502) (lf 105014166282395) (lf 105014166282395)) (node (lf 1614019) (lf 9150395795362336374814) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 12617777235) (lf 1876131) (lf 1876131)) (lf 3178761))) (node (node (node (lf 10000343173) (lf 3408201) (lf 10000343173) (lf 10000343173)) (node (lf 12684992683) (lf 8855148803294062952464) (lf 12684992683) (lf 12684992683)) (node (lf 130305886871749) (lf 1080973873275338824) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 11946688562) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112709673787525) (lf 3506553) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987412517) (lf 8855446040869469945872) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709085556881) (lf 113262583201856) (lf 123709085556881) (lf 123709085556881)) (lf 16175177937)) (node (node (lf 801725406134829203) (lf 918841536971112478) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 106115557187757) (lf 1144019866924613660) (lf 106115557187757) (lf 106115557187757)) (node (lf 104576584825608356753915930) (lf 8265060184905422045248) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8389615675)) (node (node (lf 123158188531856) (lf 17046986878) (lf 123158188531856) (lf 123158188531856)) (node (lf 1630279) (lf 9297996769550045495326) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 76974940848136) (lf 7852564549) (lf 7852564549)) (lf 3440913))) (node (node (node (lf 11208302727) (lf 3539279) (lf 11208302727) (lf 11208302727)) (node (lf 1400975) (lf 1080958478233501712) (lf 1400975) (lf 1400975)) (node (lf 61028197556295) (lf 105565196386356) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091597) (lf 15839002732) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9961376916589078724614) (lf 3506559) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 134702322573477) (lf 1134993975837704220) (lf 134702322573477) (lf 134702322573477)) (node (lf 134155184308420) (lf 136353133035596) (lf 134155184308420) (lf 134155184308420)) (lf 13724918087124272316468)) (node (node (lf 3825377289) (lf 123158389948512) (lf 3825377289) (lf 3825377289)) (node (lf 69823350956063) (lf 1080987063388209180) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843421) (lf 9372081002112122585152) (lf 1843421) (lf 1843421)) (lf 1711436586065690716)) (node (node (lf 6641602578041397330052) (lf 1080973874818842696) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259970569) (lf 9298086841542593069086) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 81373255860236) (lf 16577798375) (lf 16577798375)) (lf 3522845))) (node (node (node (lf 110512261111941) (lf 3260771) (lf 110512261111941) (lf 110512261111941)) (node (lf 1384593) (lf 123154966773776) (lf 1384593) (lf 1384593)) (node (lf 62127843434573) (lf 9371810779537410097204) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826438324303) (lf 12617924658) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187857) (lf 900827137522073616) (lf 1187857) (lf 1187857)) (node (lf 4362543157) (lf 139649520484380) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038938879508502) (lf 139654620758136) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16443547829)) (node (node (lf 10671579275) (lf 1144013269854748707) (lf 10671579275) (lf 10671579275)) (node (lf 175926223028280) (lf 11544018974) (lf 175926223028280) (lf 175926223028280)) (node (lf 12986944728738600517712) (lf 9298086866831360507980) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1148555360443678942)) (node (node (lf 31338833174537) (lf 1117015863829921888) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035209) (lf 136350717116456) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751488355205487820872) (lf 107761535320076) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3326247))))) (node (node (node (node (node (lf 1106053) (lf 3309867) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 1135039058432458864) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262138234951729288) (lf 7527136365566029725736) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835915945) (lf 129751768203276) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 900812294115631238) (lf 3228009) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 12953428137) (lf 7084387473004291375120) (lf 12953428137) (lf 12953428137)) (node (lf 62128917192783) (lf 9371846808334429126708) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735783) (lf 12617973816) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10035389073414974177288) (lf 1134996725959720976) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 66524816023593) (lf 1080962874132037660) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827015) (lf 9150449853951027707962) (lf 1827015) (lf 1827015)) (lf 8523800691)) (node (node (lf 1279038238836817932) (lf 12482797626) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691421857) (lf 1008900885134966814) (lf 106115691421857) (lf 106115691421857)) (node (lf 8302034753247350751392) (lf 8855446074954330406990) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3162371))) (node (node (node (lf 872488965) (lf 3473729) (lf 872488965) (lf 872488965)) (node (lf 1342104577679573002) (lf 1008885487810871312) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 59928820162629) (lf 16107536496) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 12617678868) (lf 7449976939) (lf 7449976939))) (node (node (lf 42332338626565) (lf 3482023) (lf 42332338626565) (lf 42332338626565)) (node (lf 133603213615283) (lf 8855337954478412857360) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912858316945) (lf 105565599039546) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129722695761) (lf 114361960628286) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10805715081) (lf 131948912074780) (lf 10805715081) (lf 10805715081)) (node (lf 11585104751532957843482) (lf 1080966172666970140) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16711950553) (lf 9298167921729048674362) (lf 16711950553) (lf 16711950553)) (lf 136905775456441)) (node (node (lf 8191210140627843104910) (lf 16107044899) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 97926681079912863791333380) (lf 109961766567966) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 1827004) (lf 1990891) (lf 1990891)) (lf 3178765))) (node (node (node (lf 13221601413) (lf 3342667) (lf 13221601413) (lf 13221601413)) (node (lf 12684992677) (lf 7084306408210998558736) (lf 12684992677) (lf 12684992677)) (node (lf 130306155323533) (lf 1144026467081896012) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792429645) (lf 12349341752) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 7527046280383705464964) (lf 3391869) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64324987297813) (lf 9372080975723843518480) (lf 64324987297813) (lf 64324987297813)) (node (lf 8855446076609906966728) (lf 139650862661696) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 7986896947)) (node (node (lf 12147925139) (lf 11275624488) (lf 12147925139) (lf 12147925139)) (node (lf 106115557138605) (lf 1144024264971190300) (lf 106115557138605) (lf 106115557138605)) (node (lf 2056395) (lf 8265069192104676802624) (lf 2056395) (lf 2056395)) (lf 16980598971)) (node (node (lf 1351843) (lf 1008908582051905594) (lf 1351843) (lf 1351843)) (node (lf 98531217785703672605851654) (lf 9298023791147809767454) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241445) (lf 101164197019656) (lf 15638241445) (lf 15638241445)) (lf 3375385))) (node (node (node (lf 1122313) (lf 3490139) (lf 1122313) (lf 1122313)) (node (lf 1564815) (lf 7379508356586416799760) (lf 1564815) (lf 1564815)) (node (lf 131405666967751) (lf 131953475846196) (lf 131405666967751) (lf 131405666967751)) (node (lf 130307497500845) (lf 7674674287159932289060) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 87420906365063) (lf 79169333723152) (lf 87420906365063) (lf 87420906365063)) (node (lf 101716973625493) (lf 918826688060915740) (lf 101716973625493) (lf 101716973625493)) (node (lf 729171) (lf 136353267253326) (lf 729171) (lf 729171)) (lf 16980549875)) (node (node (lf 1261056277933637640) (lf 138551552737404) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 106115691405471) (lf 1144046255204073500) (lf 106115691405471) (lf 106115691405471)) (node (lf 16980353229) (lf 8855365006862502707272) (lf 16980353229) (lf 16980353229)) (lf 1139548161054572732)) (node (node (lf 1368103) (lf 1144024269602144328) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877768) (lf 9372080983420424912926) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781927) (lf 91268860657676) (lf 16577781927) (lf 16577781927)) (lf 3490079)))) (node (node (node (node (lf 1597573) (lf 3277107) (lf 1597573) (lf 1597573)) (node (lf 11342766245) (lf 1144050657881211000) (lf 11342766245) (lf 11342766245)) (node (lf 5302231115) (lf 9371864816135868874792) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899561) (lf 936836692953399310) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 2885804043) (lf 3195245) (lf 2885804043) (lf 2885804043)) (node (lf 16174817453) (lf 9371783738148436525072) (lf 16174817453) (lf 16174817453)) (node (lf 62127843418185) (lf 9150512901047276126260) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194319) (lf 129754720993336) (lf 16175194319) (lf 16175194319))) (node (node (lf 79724190736521) (lf 107212987154460) (lf 79724190736521) (lf 79724190736521)) (node (lf 136902151184565) (lf 12885426204) (lf 136902151184565) (lf 136902151184565)) (node (lf 2023575) (lf 7600959380553625829434) (lf 2023575) (lf 2023575)) (lf 16712130791)) (node (node (lf 10478164980977407000588) (lf 12885450816) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559201) (lf 98966650126366) (lf 12953559201) (lf 12953559201)) (node (lf 942181) (lf 9298276037806919712880) (lf 942181) (lf 942181)) (lf 3252619))) (node (node (node (lf 1409392645) (lf 3178821) (lf 1409392645) (lf 1409392645)) (node (lf 12550774955) (lf 1143993478645252112) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939109294114947140) (lf 900822191598796858) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 936838893184614436) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000833945388945089052676) (lf 3277173) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8929061900174174208146) (lf 7600977371862391160848) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 132506252353743) (lf 123157785346106) (lf 132506252353743) (lf 132506252353743)) (node (lf 1657386792527921232) (lf 127557308317776) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 3422724115) (lf 139651063988252) (lf 3422724115) (lf 3422724115)) (node (lf 7010609527555859234970) (lf 900825483422728220) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 761883) (lf 9372080998813587701818) (lf 761883) (lf 761883)) (lf 1121531563521802424)) (node (node (lf 123705863954577) (lf 16643981347) (lf 123705863954577) (lf 123705863954577)) (node (lf 125907840344261) (lf 131951999451166) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 14966980688) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326221))) (node (node (node (lf 7231862348606289805445) (lf 3490125) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15906349229) (lf 9371702673355143708688) (lf 15906349229) (lf 15906349229)) (node (lf 8117504253868195217548) (lf 1080987067414872160) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13429788191944845590604) (lf 1540256) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1171471) (lf 3506557) (lf 1171471) (lf 1171471)) (node (lf 101716973740197) (lf 864777994168942620) (lf 101716973740197) (lf 101716973740197)) (node (lf 8855446076609906933904) (lf 131954818023496) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1126035163149394098)) (node (node (lf 188435) (lf 98967590559796) (lf 188435) (lf 188435)) (node (lf 864795044787683500) (lf 1117004865827602460) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1810525) (lf 9371873836529263165504) (lf 1810525) (lf 1810525)) (lf 16846315707)) (node (node (lf 1351717) (lf 918839888039215168) (lf 1351717) (lf 1351717)) (node (lf 15503843527) (lf 9371846796239801221150) (lf 15503843527) (lf 15503843527)) (node (lf 16443547845) (lf 9002947931467330224136) (lf 16443547845) (lf 16443547845)) (lf 3490073))) (node (node (node (lf 2751602697) (lf 3440993) (lf 2751602697) (lf 2751602697)) (node (lf 16040386703) (lf 9150395787665754980368) (lf 16040386703) (lf 16040386703)) (node (lf 8191291231262545068174) (lf 7379535397975390371892) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8855504637150434525356) (lf 134151425392676) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13892722831) (lf 9663963152) (lf 13892722831) (lf 13892722831)) (node (lf 134702322458773) (lf 1409052) (lf 134702322458773) (lf 134702322458773)) (node (lf 680007) (lf 136354475212896) (lf 680007) (lf 680007)) (lf 139104933028021)) (node (node (lf 1946378259) (lf 12080144436) (lf 1946378259) (lf 1946378259)) (node (lf 140200686117023) (lf 92369580261406) (lf 140200686117023) (lf 140200686117023)) (node (lf 778271) (lf 8855446071655795523656) (lf 778271) (lf 778271)) (lf 2089087)) (node (node (lf 10847144904496058220550) (lf 1135019269370642508) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912455614601) (lf 8855247895680004816936) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642343) (lf 7674674273965792755724) (lf 66528037642343) (lf 66528037642343)) (lf 3227941)))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 1597575) (lf 1597575)) (node (lf 12416524453) (lf 94567663894544) (lf 12416524453) (lf 12416524453)) (node (lf 13893214411) (lf 1116991675178090548) (lf 13893214411) (lf 13893214411)) (node (lf 132506789159081) (lf 8781587005880947834894) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13624254603) (lf 3162479) (lf 13624254603) (lf 13624254603)) (node (lf 16174620817) (lf 8265006115321614434320) (lf 16174620817) (lf 16174620817)) (node (lf 62127843418129) (lf 9298167918430513791028) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718439) (lf 1044949475376562256) (lf 17114718439) (lf 17114718439))) (node (node (lf 114908697059465) (lf 1597468) (lf 114908697059465) (lf 114908697059465)) (node (lf 1116998273120764072) (lf 15033171996) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 794713) (lf 7600977394952135344186) (lf 794713) (lf 794713)) (lf 2039929)) (node (node (lf 10551960982613777399830) (lf 13691543628) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 565315) (lf 7527082316872943042590) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 936825693877698572) (lf 1925349) (lf 1925349)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 3293509) (lf 4630683653) (lf 4630683653)) (node (lf 15772115115) (lf 6862900443329807499280) (lf 15772115115) (lf 15772115115)) (node (lf 100344827939107644646129676) (lf 1116994973712973882) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16846282987) (lf 11409817642) (lf 16846282987) (lf 16846282987))) (node (node (lf 9887797112474236461060) (lf 3424633) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 31339638579221) (lf 8265069165716397735952) (lf 31339638579221) (lf 31339638579221)) (node (lf 132505178579145) (lf 139650460008506) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194345) (lf 130857453863016) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013707411) (lf 10603749406) (lf 12013707411) (lf 12013707411)) (node (lf 9224218816401005428890) (lf 1080969471201902620) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1007691) (lf 8855337980866691924032) (lf 1007691) (lf 1007691)) (lf 2056315)) (node (node (lf 123156108132496) (lf 16912769148) (lf 123156108132496) (lf 123156108132496)) (node (lf 15369609413) (lf 7379535385880762466334) (lf 15369609413) (lf 15369609413)) (node (lf 7852630117) (lf 846753704886501384) (lf 7852630117) (lf 7852630117)) (lf 3326223))) (node (node (node (lf 2617368583) (lf 3440975) (lf 2617368583) (lf 2617368583)) (node (lf 8707709974640019669132) (lf 918828891647868944) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898083468) (lf 1144046258291196016) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307900154029) (lf 1044949473497514064) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 43432789811215) (lf 3408255) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915996995733) (lf 1008893184392282140) (lf 103915996995733) (lf 103915996995733)) (node (lf 679955) (lf 113263388508236) (lf 679955) (lf 679955)) (lf 68727597867109)) (node (node (lf 10671546503) (lf 107214867365946) (lf 10671546503) (lf 10671546503)) (node (lf 1564735) (lf 1117005965339246620) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 9372026958916594040896) (lf 8389369933) (lf 8389369933)) (lf 14020088513050675347548)) (node (node (lf 99517413531813) (lf 918844280247222307) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259986953) (lf 9298077834343338311710) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274535) (lf 134149546344456) (lf 7047274535) (lf 7047274535)) (lf 3440925))) (node (node (node (lf 79791760605864921497911300) (lf 3539297) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417361) (lf 109960827043856) (lf 1417361) (lf 1417361)) (node (lf 1712209) (lf 7527136372163099492404) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 12617859114) (lf 1957999) (lf 1957999))) (node (node (lf 113810124955783) (lf 837759150552727568) (lf 113810124955783) (lf 113810124955783)) (node (lf 9002857885867424645268) (lf 123156845821980) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 974919) (lf 138554572243056) (lf 974919) (lf 974919)) (lf 16980549861)) (node (node (lf 2080595979) (lf 1080971125033140276) (lf 2080595979) (lf 2080595979)) (node (lf 17114325151) (lf 8855193846986918133790) (lf 17114325151) (lf 17114325151)) (node (lf 1826975) (lf 9372081006510169096264) (lf 1826975) (lf 1826975)) (lf 14093884494345342271550)) (node (node (lf 31338833174565) (lf 1135020366734786638) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668906181) (lf 112161460944936) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642281) (lf 7674701295563557027852) (lf 66528037642281) (lf 66528037642281)) (lf 3211559)))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 12416524425) (lf 864770297587531792) (lf 12416524425) (lf 12416524425)) (node (lf 13893197963) (lf 13423181896) (lf 13893197963) (lf 13893197963)) (node (lf 8855486620552901755048) (lf 9002776801278559600660) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1155085) (lf 3375473) (lf 1155085) (lf 1155085)) (node (lf 11289668610479358230546) (lf 9371810759746200797200) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 62128917192721) (lf 9372026952319524274228) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 15570796648) (lf 1974385) (lf 1974385))) (node (node (lf 114908697043081) (lf 112163272884252) (lf 114908697043081) (lf 114908697043081)) (node (lf 1116998273120764072) (lf 17046683676) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1843417) (lf 9150512904345811009594) (lf 1843417) (lf 1843417)) (lf 13872496543863466164280)) (node (node (lf 105014166282391) (lf 15033172003) (lf 105014166282391) (lf 105014166282391)) (node (lf 1630403) (lf 9297969747952281223198) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 1310803) (lf 1925351) (lf 1925351)) (lf 3211529))) (node (node (node (lf 11074084997) (lf 3424585) (lf 11074084997) (lf 11074084997)) (node (lf 11611234445) (lf 9150296708473952649232) (lf 11611234445) (lf 11611234445)) (node (lf 112713566560397) (lf 1117002670294368328) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 103366442352696) (lf 1941613) (lf 1941613))) (node (node (lf 112711552868493) (lf 3539321) (lf 112711552868493) (lf 112711552868493)) (node (lf 64324987412501) (lf 9298239956233342550032) (lf 64324987412501) (lf 64324987412501)) (node (lf 132506252353737) (lf 123158187999296) (lf 132506252353737) (lf 132506252353737)) (lf 16175145169)) (node (node (lf 1220629) (lf 1008913529518686238) (lf 1220629) (lf 1220629)) (node (lf 139101174472891) (lf 918844280247222300) (lf 139101174472891) (lf 139101174472891)) (node (lf 1810635) (lf 8855355995265201438784) (lf 1810635) (lf 1810635)) (lf 8523833403)) (node (node (lf 303139) (lf 17046683715) (lf 303139) (lf 303139)) (node (lf 5302198343) (lf 9371783745845017919518) (lf 5302198343) (lf 5302198343)) (node (lf 6778560549) (lf 8781289765007005958152) (lf 6778560549) (lf 6778560549)) (lf 3457297))) (node (node (node (lf 11208351879) (lf 3359063) (lf 11208351879) (lf 11208351879)) (node (lf 1958059) (lf 1116987275252531216) (lf 1958059) (lf 1958059)) (node (lf 100949364644900102929465414) (lf 109963242962996) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091565) (lf 15973220462) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9961593089371192508422) (lf 3539327) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 134702322573461) (lf 1144001175226662940) (lf 134702322573461) (lf 134702322573461)) (node (lf 120960776175764) (lf 138552156323916) (lf 120960776175764) (lf 120960776175764)) (lf 13724936103172250566708)) (node (node (lf 1261038683465875464) (lf 131954482970736) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 69823216705567) (lf 1117015860944044060) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305037) (lf 7600977402648716738632) (lf 15101305037) (lf 15101305037)) (lf 14020088513050675347548)) (node (node (lf 8412526040113757855906) (lf 1117002666804314147) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729796874249) (lf 9150666011339979096094) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 936836692819181580) (lf 15638257863) (lf 15638257863)) (lf 3359007))) (node (node (node (lf 110512261177481) (lf 3309923) (lf 110512261177481) (lf 110512261177481)) (node (lf 1974441) (lf 131951059927056) (lf 1974441) (lf 1974441)) (node (lf 44535523155985) (lf 7527172400960118521908) (lf 44535523155985) (lf 44535523155985)) (node (lf 69826438291535) (lf 134152364916786) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9346855575561) (lf 918841536031588368) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524816023605) (lf 12080021532) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827033) (lf 139654889193596) (lf 1827033) (lf 1827033)) (lf 9298276040563618513076)) (node (node (lf 12550660251) (lf 1144013269854871604) (lf 12550660251) (lf 12550660251)) (node (lf 175926223028280) (lf 837764099294576670) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457348696) (lf 8855446073854818779212) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1148555360443547838)) (node (node (lf 57728185999399) (lf 1117015865977405536) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906121) (lf 138549740404776) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807751488355205487820840) (lf 8707800028486463782924) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3424553))))))
set_option maxRecDepth 524288 in
private def p33491 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x144c24d857ca04b0d9c76450238aca1382810c5551f71407e07581bc9faf208441488d510ea1f7c4398fd7032d40767dc815110ee065c3f4c82d0fd1406e2af84bd0b0d40662a58766a02f155428b8fb902c64056437901391721f2a808c70f0e1616ba807c8c9118e1d72806c7470ecd402e410882911aa21d43ef8873032e14bc2bf4f7f9efe065a7bdcf7b11a540261ad90078ada3fbe2aa8feea00b15d41b781a50a961dfa7e2cfc50fbd400e3a587490b5d40063a486ce9fff15d43a683750f093ff62b184e09ff70eb426e4ff98b8219b27fbc87510e53fd62b38ff38c5e1ac47af4ff1826e0aa27f7c5171f8215fa7f6c17303153fae0c58fe99f0e1f227bbc16d02a23ddc0cb4fe79db6058a7f2c1511f513f8e2ba83770d1a1e0a044c157079a1442043c087000e02227f0c57506ee1dfa7efc5610ecd3e3e3058f8e9fbb1f7c46a882107011cd62ed85c10e693f6e0648fd9815237d27ebc4ed0afd3f5637186f11fa71a4c7e8c6970b5d3f3e03883e29f9b1b9437985ae9f971a343be4fc98e7a1d6a7e3c6850d0e16ba7cfc56d1f3d3f1646a886a9f3f15fc43588d50fbe234c7cf4fa58ada3e927d0c55b1f413ede2b88fb69f8721d43ed818a9f830dfc7dfc87310ea20a27dec86b1f7723544694fa186ba3e827dcc5170afd3ede291855d0b113ed63b988d31f6723547d8c82106fd3e962a98f791f4a231c27588c910da15fa7d7c5711f2d3eb61e484089f5723244634fa98ade0d640bc81969f4f232441e4fa58ada1ce47bc87731f47231c46488d69f4315b439c8f79118e23243f088d71f3f065c27d87729f3b0dcc3bf4f9b8e9a1c347ccc57506d21dfa7cbc5271f093e563eb818a9f27176c3be4f918eb615fc778cef1118d3e3e38685750c0616bc3a586850ef93e3637886370b5d3e2e29d875a9f131b443ad47e790ea1f9a7c3c8c90fa93e162b085889f071cec3ae4f8190e621d445e4f7f86fe3df63ef8f7b91aa20827bcc7390eb53dde0c587df11aa1f4a338c5710ce13dd63868f738dea3dc6291872e9edf0efc1f141d1807207427b6c563075a137a7b5c3090a3a059a3fac41f1dcd17a603b87f511821e722f3c5e90bce1442031c1c90bd2018a7b4c8bd1ecf21d43e74f65845e0d527b1c5c10c393d862e1861c9ebf17043374f5d8222030a066c5c90ecd0326064800901993d6e35d85c10bc2085430e4f598b9e1bfa7abc62d1ea92f2e280850317953d56047822a9ea715742704f518a521864398443f8a9a024c21f80ca9e9f115c3f54f4d839a0b4c36482ac906f21a441b4f4b9e6a1faa327c62b0c9d192e350864a9e930f340114f47811a02d21d4c39707513af60e68ebc8c97189c3254f458a42144239ac6b10c3d018e03181f28e5b1cb42818734910f22c44434f438306060401147a991861ea27a0c5670ecd3cfe40287f903d91e1e3c380048f171e2c0024f3d8b9a19b279dc8b111213ce61cb85bd0755112629084e0887b112421e854c901723044054f3782ce1e6e3cd87d09e2b151c229476d901a22c440247658eca15043b648af80c6144244dc5db0c3920d641a889b115d1e3e046822b100a1e3c40682a28f1318ac0e1878890032004460882e8f1302342168788912b071c78a47898c9a22343c4880104551e5e3cb88949e6b23043fa4f33838e01342e981e28ff31e3c3fc4f31901222062c98797110108a631582289e5f19ac796c6310c661532795c08d044d203e3fb88039186200a14fc12f053d1e463c8880e9e53115c3d34f27873a01342e983ba9e4b148c27141eb838207aa22bc8c11001114622b853f08a13c8e05a8f2191261eb643487ac9e3f1eac78ec8b110653c6e36482ae9e33071c02685d303c13c5e44887ef91621fba01ac5bb006a075278ac5d10d920abc00581e48ceb2004460888c8ce3157428f85868b2f19c42cb867483db070c02b81ec9e2323543ef4d678b961d8a6afcd5f1e2a3c4424784791571357e6af8f11154e11f45514d5f9abe358c23f8d669abf125c2458d5e9e2b127424884851af53c4e537807119053c465578ab309062a82205c05308153c3e04d854c979715c42c1877d0a8e11b2312c62516e62f342fb8bca9e1b229c4204b798ae21494260858696ef2e545ce85f5173518963128b790bea2dda312c5f90bf62f7a311c6250b2a188a785c5710a3e1442784c5710a4e1622783c5710946105c2374f058ae63ba2781c095047e030a780c3f707d6144277fc6370d393bf63a8874f0b5d18e676a81ab02fb05f4011440b8bae07ba202c40b0a02101231bc6390c6e153277dc41d0a9a18dc23a4ef982fa027277bc8b90fad3bd62aa81890afa3bce3ea8ef1919221b2777c40f0861216e387870b0e8a16ba3ccc79910b513d627d84f50ee53bb62b983c9082e12842374eeb8e8e08bc1a283349dd30f242394ee787923b962b884a908dd3b8e3a687809dc315c425a855f0b093b7e3a3876a9dbb059c76dc7df11aa1f1a76cc7730fce21d446e433182e60c92197c3310a960cba76bc5d50c5a1a0a76ac15502f606aa769c5c30c353b4617f837e9d9f194c33185ae9d9b125c05481089d97195433285ae9d9305fc0d24ec799860bf46344ec58aa212542184ec38ad2127c28b85809d8315442b484951d7f145c2bd40938126025c2a64ebd826e0ab275dc1bf03a1) (ReplayFast.packedGroup 6 0x42b488a8c3b18662e1c76dc51b00ea05440b38edb1f5142b63a090ad21e230fa3efd0090fbe441488ac56121cd1f7e61b8c390fbe2dfa6ddd1091b75444e2b0903e9b772fa40b48c1d201215dc85e9113220a15842c2903f0976021c0648dbb14be311403780a9063a36d26ddc0c920ce310486480750bf61afc6dd5105a20a30ea889cbe9201215dc6178c3300ea15842c2903f21ff12ec0438a53019243e46185009a17a43fc889900918b1444e2b4851520861b1c439886f188221d445c80750bf622f43e590e3a1c6059a87fd0ff185d44468868c24a21f30a4856c5690e8215d48564ee98d1e3ba2886c56120ad442e3a0878ea2131d04869510785c60d3a833c56d0e7e419a882cc5118a617ec28c83070e061cfc1ad91038e4622cc469c8d50ada234c3b951018ae23e12856c307208621cc43a8829215a0dfa878c5690a261e3c3808c29060e410c2fd90faa1a715d434690f08f1f15d47e546c782e615542b4873f06b615fc435886d10e623544648875102e234c3ea8829064a0c9c3b987751fda063486981c5025e1b1c316878e901b22c440650ff8a2615a461b8c39060e410c2fd90fd8e0643ee7c08722a1f302a46de50f78e8215d43868fcaa1eb155439f90f382e60d7c7cfcf9f09da13ac76c503f8ae206bc81f50f186ee1e02774c5771dd143be05e80229dd303e477450ed89ba3fec1d9866ea1d705147d9d0b3070905a67d981690326158428f85710b121614874c12d0369439e2b885890b0a439626281b4a1c713ec39150e19f0e208a86fc3bf07cd41ee2ac907aa1af22e44514fb39f663092861c163212b04fc7fac52320453ece28b8169183a43740b68fb317d2430c86b8747185a42641ab8ff50a5215bc60f8075060a054484a81669feb1d1c38685750efa1cbc3958315068642fc7fa8764a1bb0d7486a50db838e0bc286cc70d0e5d435e3778c10a187430c3a38c2d06e64262861c55502da15bc1ae8fd721a5425e17890c305e53ece84b8c248fbf0d7438183070ade05447d987de8f2700144348792a19b1d1c8665097a12e30a286ac55502da40762b7901ca1a70bec1bf50d182a2058a867c35d06fd430620d854ca12f30740b4856f208621cc43a88bd0e8e2fa486090cf0aea0c1c28a8c270bee425c39183570e021dfa867c307185a0d7484b50c182d230740c990c1050a06ea866c373216d42b61ab90aca1832fa41838e4721820c7a865c06f02cd432653080a9188d431e52880a91841431643688c90faa0632861c04903c143061a18e4e8f773e1c3dd50bb9e1a1f32261c8b7117242820b4c4c302d22df2854c55921511f0e41687c282d32fa460e830502d13e5e0af87bda0261ef2429c8d510a505a62b08169217e15c47cb81af17d20c5485d8a50a17f1d1c1a186ef0ecd05a660e8be902d242f61838c2882d30dc40b481af217942ee85d829aa17b294418e829b17d2158485dd057010e01bc6e341698ac215c476485050b11057e0b484ed02bd130e2618b7ca17304fc85a50b78aea42b285ac53b0a5a062a15fc2bf031542ce0b190b1a026209284ec82b0709130e2618c1d06862fa46088c2506e215a417d909d029a051480b50af8ad2410c7df8ed0a15b1a343c050ab914e2292854c0a90321429e282850f0e5d180e38786030e554296288872b0c260f4a84fc5670ec5130e261909f16f9425e2b49096a1470ecc26e50a1904a0e1284fc3750aea1d1c84e850f0efd42662ba870d0efd11262b286fb0891130e61684c3183a42645be50238dda408a84cc371184a2fa461483050ada426484ec17f0aee3b2480f81aaa13314140a69017027e051460886ef2045130e6168be90ada3074183909909862e1c84d904289871d1c0bf84c30669426e439887510520e12261c17f0aee2fa418387030ada309428a904310e621bc43a88b9117a1f2c39185ed0bee17ec6138c1f213606f407584c3035614140a6850d02ce019c204509b8aee09740d3509986e22df284bcfc12085425676d8196a12705447bfc56f1efd424607f818ca11f1c84839d073118d3df61ac815106fe3df47d4508d9f56208a845c55b2113051481690879fd2058a842c35f1db315b476c50758a3a41d277bc1610ab202a43e58ef703113ed62b68fb4a10705240a38022a1031b6482f507f8bea0f9a83ec173205941ee0548188a0f3105c2a650778dce16ba820c5690aa61ce482047df8fbe234c0cb853b0ee541d60b18f690e41393633d8e4ca0e7232445a50718fb621d4467506f8e7a41b636c875aa0d740cc38e4ed99db2065a827c575209d41a637d84e0a0cf1c0c1ad8fb4a0cb3dec1c05063827e062a830c8c90faa062a82fc5690a2a154c7c848199192206282ec69320b5217e46a885f09f9416e38887130b5d41663688720a0af15c425f85250b0920ae416882aa0ab236c42cc8a710b1414e76290518a720632827c7410efd41360388166a0971bec2b28766a09302a40388db4a08f1b6439050458df6408a821c5150aaa15fa820c7731f7a15fa81fc4c50b1540f62bb83751d9140ee28c85f50e450b1616281608af7144c24c857aa073178430f5037893601c46e85035896611ca819c4f707cd40c62af84bb0b0940be30586510b5d403619f900ca05b05140c5502b80e20582328c6510e8a1d8a814c5c703bd40962bb9024a04f)) (q (ReplayFast.packedGroup 6 0x1e323d0c8b10f4120ee461883a8f17230c3c54831918620c23f6c8c30fd921a6461888e909b229c42647bf914e1efa27ec8b909f904c645c81308fff22e43ff484b917222da409c8b910251e564648794903f232442547c591aa1f1240bc8d5102d105640f841490cf207c44e4865903e222a41cc81f10710f1e43483c68f6b21a43da47a390d21e8a430c8c110c11e1e460878690c7230444b481b9182206a3d8c8c10f61164e43e859290c321e42c9484790fe164a41dc87b0b2514f6433853c8f8b218c29e479590ca14f227ec86109f910564238414878f20ec1e341318f8a04c2002c79500091e363c68004a10b1c0c822c73f02f242120f7c1c103dd15ee2b4857a832f15bc0cb457d8a2e0b4e2b4857c82730b4c364813905593fee29085631ff51dde2b68776a03715948224f938aea3e4a7f8c57120353ba62558ee89f0b07347f84f578aea3e1279cc0371e713c6e0e18f569dc7073478d489585ba22520f9c5751dc507960e381e483c7071c0f141df838e077a0f0c1c703c107760e381dc839307240f9458b8ae2162a2c4c5710b11161e2b885868b0b15c42c24421874210821ddc39d077511be2b9846e8b1b15c42c643d3873e0f4a11cc1cb047111c62b9847088db15cc23644738ae611ca23ac57308e91e162ba87848efb15d43be47818aea1e02157c1cd055d0ac60e682b0855b073415642a9839a0aa2155c1cd055506a62bb81a8834715dc0d14ec98aee3b220d2c5770349069e2bb81a68eff15d43bf47838aea1e0a818c5252061438e3a09098a0031c448004ee18a4a3b8276ac5771da940be397872d0c061c2c81741ab8aee06aa86bc4930c8a3ac280ac1950a72118275fc5170ad2059c80a8ebe9e6f3cdc43b50c98a52430e309872aa17b00ec04050ad8252021a834c5a10c39411637b90a29f271c4c7c943e58bf60f92818c5710abe12d42c34f3b8ab63ee2419cf3b106540a62ad8fec907f1ab486b883ea047233c427c875109d40862b890309f4f0efc77783e31f4e212a7dcc16d03153e762e3861e9f231c344204db78e72156c3ad48738ad23e42372c72f0e661b947c748418aea1d347ce47cb8ad23ee4439886f10ea22e445e87cb20451f3e2b4902087cb01d428e830b1b6e13ec27b81670f9a1f3c4538875108222f41f2872501cf0e8c36884dc81c7038c0738022a047147418580750bf6438a2bfc5690afd402639e905e9fdf3fac0af4db78a3a0c2c2fd8db70e4613e445d88bd114e21d442087cf07ca057c7b4c3a3027e137a6dbc51d061601d42fd8c5782ce3da43914b8b863a391a463c7030e72156c36c8721116a229646488c70eb51b1e45a871c82d305a429181690d8e1d0438686ed0aca408c397876709ff0b8c18a41699b6e1b1c27f8c1d17d242f40b488a517160e1441288b9116e40225c5c51f18a1229628f8c4e82d330745f490bd02d213fc3638db7114a05cc62b83852052209445c88b70aea40246288b8b1fde3e12814c15106b23dfa804cbe9217a1d042ba85f70a3a1c8c380877f04d21df27f7cdb718a213fc0d7829a9f9715bc0a8819698af2fa40b48c1d09fe1b1c6db88a5217a15d462785611f0a161462b829a914b42f43a08575186e30d461985f70a3a15841c288a508ee147c2c248a58aea209441388b9114e22dc45287230d5a1c0433b877c9b6f1b1c60e8be90e8236dc84c83571f530c1476dc5691fdd36ee24090de9b6f42f43ea4c17838e40a25c3c6ef0e5d1b1e27f8c1d02d22fa4363852317d230741828c1d17d205a427f86c7170e30b439f835b182d315e0d784c117123b6c61e4c2fa026059a60bc37d1f6a209427d84eb11721f2c8614b87970e1b1c61983050ae215842c28385104a22e43e58fcb02be01bc03a8a53098230ba3eac5690fa92e1e2b483050fab426c81046c7a17a1b1c3ea8c170a3e2e1a60bcc330a4a36ea3eac52120111b1e85e87d50d8e2e1c2b08c1718b2315c2fb851d070a209445c88b70f961c8c39284fb0da2058c6dac13f09c1305e2b090bd0e7e0d6c833837d1f6a209427d84eb117243ac3e58c1702c604fc83446c7a17a30dc28e84c30d8d30e63a287430b5d1b1e61a8c390bee1c0c39144ff89fe148c3634c3b917220fa3efd01502bd1b1e27f90f7183a05a45f486c7221a309418287de8d8f13fc60e816917d20c143638fa91876310462980750ae215842c291152226408c25d8087019243246da91071b6d30ee60e84ff17d20d6c61d91150ac230745f483050aee1614889847709762944037837d104e229c3df90c7021930ee1ad8305187601d4811813f02be1f2c45c882506fd3ea660e84ff17d205a418286c7185e30cc03a85710ac2161488a911321fd1b1e82285550d8e310403a9023027e3ea2363c35b0d8d41162b48c2f060a01d4810886f11721f2c0af8fcb827e408a3efcc1b0fbe1b1c61647df86b630b2363c73f0d8e13ac7da44ff983a05a45f487df09fe140c82287411f9520b6870837c8fa31f441f1882d108941162909044970f2e1c62947dd905a1f72822d0091b76147c8824fa982be3fa47f64dbba012147c61947df983a05a45f487df2222443c88690bd0faa314c6198b87a0ce31423eacc1b217a1f5462c85170d8d1f562aa85692086419c43688c90faa3fb483e813f208a30623efcbe9183a42f40b48dbb0fbe) (ReplayFast.packedGroup 6 0x157c932526d8962162a802d26d0b12140c2829004a4df0be40b1526d8a8615041b7919324d70dbc3bf5269828a386a91ec55f2479163629284c10b19490619e9240a4cf05b47e55265897a162a930c64524c1498e05485590319498639e875ca4bf169c337525d8db2402229ec53d119d45461df9150a4b71d2c3c252598fde1eaa92bc70319fd4956099815883cb01242e881e49fcf05447f38fcaa2a301c48a852538a5a15fa928c3fb07da14422efc5df0bba1442927c81f0869487e2e1921ea49b3a9473e82bd1cd548be91782d2a49741cc7bc52498e423e0416952478a3a212c809872309f6058a922c1511761490e257858aa4830d9491fc22f066948f625d858aa47714942c4523982e6156c0c644ab879212ac2045237893e15f27dcc5551f7148d6458837ea42f155490b887aa467051445b46758c5616dc3268675045548c60b9818ca45f234c435522d80de057a915c0f91dd948a60378fee875f0ebc32d844ca44f0e9c002c8390009489602280c2a44701ec01152218dde1cb290fc5c10ec92206440806900093cc63848f30a43b21844174f3d8c6a3cf290dd02924333bcc3e7521790da3e1c7dc52158a7e1612909d01302c148460b08167056e0c92865c30b219542f602e90bca41f0e842a651a38db2468a906c68d0f05482e1b492098d1a07ca903c8770f86042a902c68b08d9480e1b6869b0f0548062ed9002a3ff143c0d551fd8efe1e0c86c87330e961d242ed85c30b5d47ee0bc835f0e7e3e7a308c7030e41182630486110b5d47e61b6877ea3ef01bc1858ebea3eb211c41b83a6a3e71d3419951ad81ae46b423151f1846e0cd28f7c0d7020d47b606b8194a33705e48cd51eb8c8a2bca8f4c1e10bc2001c0e451e790721fca34ac6150e591a4634a86910b5d47962e583baa3c705b40cb51e187a614428efc7d31e22214c8d7d1af032916862e18ed30b421bfa8eec3571d91476e779857ea3b33fdc2bf51d78122030a8eac74d0f09474e39b8762a3a30f2423651cf9d9e473661c8762a39721b4892cf871f5644928e4c537086943fe4258c3b21fd471e4678ff70af9471620787c4a3870efc82151c1835646fe07880f5004546f62528417226546ee3a383430ed518a631487c4a0d701cc2fd906aa3731c3439946e58e1a1b92032c1f100c946de3a091b58e1a1df220ac415000946ce30785aea363216443851af89f211828d6c539032946ae1e484cca35318bc33751a7a2ca1f228d2c50b08e945960549164a3470c0c39051a1875a3d528cfc5470ed5467633b8770a3370d7c7e55199808e0eea8cbc45f20aa1dc28a8c15101ae05848099150a32b13ec75f51938a1e06928c8c3bf01ae45448c7cc3b07cd463661d83e2a29f146c36884e507460fa48a783e2a31713e40b350a38a421bc48515189813e11528c3c1510a3a103c06b81950fc61f94425901310b2058c230813f09ee41642705185886a460e42687d8a3031d047f0517f8c32183c1dd517d8e72459e3819166a2f7020c8bcc013029545de37a83110e5d45d61bb91738e9a1dfa8b8c8590fc945be61c854ca2db0c0c0b1916b89f61c828b4c73922cf19ec3b851658ab23e1c40f818922c714e421851618086030a8afc5370ee1457629d8772a2b708d419a407d80fa0ed420148c98a3e2322463c51d0606231a8acc73922af1c0c3b8515582fe06aa8a9c03d0105006600c814aa2a31f8c42b88c08f331e64467514f89f21c6c0b3514d8a463fd4376813f09ba05841d1914b89f20f8a8a4c7030ee536d63688db488d718dc2358420a28f0f242375145877e11828a1cefb010545062fa906aa27f1724336513d8832153289dc5270b1944e62938584a26f03bc238513582a205b40ca51338d1e11c2898c5550afe05b44358f1103293ef67de857ea25f21b4169512d88be1aa43cc88a8a0ff0efc83f512b82aa008a894c703224f1ce43b95125a16a1d6a891c6450d5544861bb90e2a23f1bec272511d8b9e0eea88dc41708d9446629c8460827b055409e51178e821e023c9c793108d44562e283baa223156c7e4510586420d4a87fd1050e3943c642590f121fe0e8c36884e4a21f01342e981e4a20b13dc1f050ff8bea1c92878cc3b109617d41f084f70e4543ae3a0877ca087103c22f50359f0e223a816c5550af9409e291872d09ba1384307900aa02f137427081490775405621785370eb9402e02583ba9eef3ddc0584fd7882e11ba7c6c67b08bd3dde3c687aa9eab0f242004f2b827e3ff277dc03d0082137a77ac3b709b9235609f84e2919315742c248c38dc63e32460c56b202922e617e90ea916f15a480b48b18ad2402a453c56f1eed22762b48fd68c7315dc31c48978ad23bd2447c55b2059222e2b98efa90ff15cc81a487d8ad2409a0e8c5bf03a121ee2b49042811315dc044464b8b62192a43cc1c11ea90a7e0e2829e88170804205487583863caa114c1c3045100d60df8034833315bc0cc41e9838207a22c0c5690b010a8e0e282a285430714150422b838608aa113c1c3044d08b60e1822c874f0e5c1d343ab872e0eaa0eac1bf03a911862b584608ee715b43b941958ade06520cdc56f03351dd62b687748ee315b43b844658ad6119222fc56b08bd118e2b5846283a706fc0e9453d90ea14f23e0c8750f811f6e43a87da908721d4421478d9162))) (q (q (ReplayFast.packedGroup 6 0x391a97cc5230aca1bb426e46898d120f3c23652f78ac6105c252865b25eb0edc226516f8ace45ba8f7c47f23dd4bce2e085c90e554bc6289848105a5461e2899186a363144c2c050ff8a3217d487f48db890e19ec46d877109d613dc16991b108bd236e46d88dd10b23fdc22f84e905a53f062aa8fc10afd4bbe3078730a5db01042e283f90775090e121804501954bae49485f512354ba61ea861a97df09d45f445cf8b96173c3b24bed97de17d45f652e785ee4b9609b82b0a5c71d043c08693209e416c3a0904f0a06359a970c6b11ec52bc65298af1015230c24edc9ff0bea276a959c5cd03c106460c892b30e82412a96fc9f525be277424989d8a5bf126424689ea93eb27ec4ed848313e906462b28190a18f431c57752dd864639da96dc7c310ed4b66054810c83234acc82787410f021da4317819104ea254296bc4a30b094b562fa8e9ea5a7487c30e52d180aa0c6a0c8c5030e8215946b38190a2c3024c8b04d678aca1bdc6b384dca5670d2c1a487410f02413c4a9895125654a463e48f87030d0646948801d032144be7c3912ea59f0c8c71b52cd856a38c2959c693252315943a0905b0dee4b343b150fb8a2a17dc87d857ea10f155490c907c9f8708640ee48158a2e421a164c6d105923f0c40a41918a060644959905b002e4a42966c503255a13742e592b3803e008482d41df8b9a077a0c8c00d001e416a0c3c1870a5e064294ec5dd0e294a460a58023073a137a93ac5650cb21bdc3b151fb8a560b4a8d0c13f20b946562818fe2a0b31e043c187132005414e1ab92a880ab01549484f6d8aa20b4a02ac30d052601545314617808e0fa604880c480ab0fa495987cf10da207c7c3855507220154189830d05f231a45c78617232a31840548f6d0aaa1f3c436886f12d625bc8ca8c6120a604fc43b87c3109641642a1856518d6468462f8071254e3afc067814d034546863e7886f2026212c28b852109c61b443928721201217b427d8c5b02ce40940339294a0a702a47c3905322c946563e7886f202630ec42585550a2e465230bc477093e125424d848918ce318462f861718c546562b1919520b204fc963815f09f601c43908c5f0da23fea8cac51707460eb462f807122963afa82cc51709be139429086d118be1c840389194a0a7404c9638189248e057c0a7815302e216cc03680710009406e05487cf10da207c7c3855520a53db61d19052800b00141d445ad8092013426f44ab8b3a00342d6814b0dfe13821e3c3570cee07ca02ad1a103260fa4959830d05f207d493a92cf18be01547b68c6080ab317c290819324ea25bc4b5851505f215441e38c6b0afe21ac436886f1f76212c80992c702ce019c966901b18da1c0c39c87210e461dc436b86d30bda175402a8c670c0212ac441929d18c5406e09f85510a2a15fc437884b10da3eac4358c5f0a4225b44b8896f12d6406c62d874d03e61dfc38087110e421c8c36886d70da6138c1d98fc718ce17bc02a501b92da25c4954926118cd0f1e2a8852105f2159480d905918da0db43a0896d12e20f1c82750598a2a1c0c8fd857f18b621bc806884b20b14b3e1868aff061a0fa4959819324ea468428a82f90f9e21bc809816700e20a4c53152cd86ae435457f52cb86ae43527b6c5211eda04fc45b8afea49f493c43651a186260c3463451878aa60b4a30bc6170a4246821f4c313061a31a496281b1061a2e3c18683e902da2bfa1f4c55d0a3e4b2c09f84df07464b140d981b1061a0be41f445318fca21643f1856f0a610fa646484770a3e157457f8a630a3a49d41f48c6720ae40842578c5f18c2318c03880a90ab23e9a1f4c8c908ee147c2ae83e918be3b842548c61230e318a1f4c51d0bea01c40b390bb07d14b2e96288c9036606c418682f915fe2e3c5319275258e05b43e387c91e223e1c0ca907b01ae31842518c628a63035c1df84fd0a621182964c69b03e54b1e28e8162a58b147c2ae8588a577155c95d52c38a6e117a960d03118bd4afe425903aa5771ce4322851f0aba19c423b840f22fa235c40f8fab257610ba95ec8db10b23e3295dc0e70ead4ac628f855d255e1b2475e92b0a573172437f52b78a3e1574956c4dd255a138295ac38d0b114ace1868c64a5631bfc2e784dea55f138426e8137255b012c0a552ab8a82150c19a52a98d1a1e0c3c085030e26150426f84e10b9e400a953c0a90922041a952c4cf20ba133220fced5083e06ac31c854907a211ba20fc50d02ae11bc20f8022a54711cc238850d254315240d5505d8a423db2021c043008e137a071d28f01c605f694781a9034e055c0be4f83a006211e3bf83c7a0ba1e0202ac0291f56207c2a985690c8a124c02a842f075220bc7c1886080ab14c4207841110be211c02a83c6a53f145c2bf529d8cfa21827ccc74d1f314a6e30088650fe54a662a3844ca52f05fc0d352958a0a1434203529390de40b2074c3d101d211ba948c30d15fd4a3e0bd815503494a368f383a6827b05ec09e528b86ce069a944c15520494a1e39090730ec142260b69088a50b054445b52838cd21152940c86d0f9d421e0a28555210e41f293fc469099949f62078462a4f714748b65051a0a210d293cc22f065d49de2a38780a4eb05445c746cd8d9a0ab2895c157225549ce038815e9f1b123c20783bf1f1949c607581a6a4cb) (ReplayFast.packedGroup 6 0x512e77e854ca8930d748945447909645aaa22c67723a922864509122a88711fc2304437a86210da904c37324113d4e28f8f52a88314941e484a908053d261cf8f4887af0f5c27e543f860631727e7c4911f9d50f628f804327f950ee33b9042a8730c6472353bb8e064eea6a7c4af1a9d1c963d4879e81cf212c61d872501ce0f82a1bc5ed1f5950d618494058a3a1c0c1ae9404a0db41b445a524384e630725e5c68b095e490c5e58584a77b15bc9de543389de1e529dec40f01ae11fc9de819509de1e543f040e9896203a2a18c3a3285f1b449bf542d874610baa15c7390e7a342aa14c5c10c35509e1ae8cf28bd3102c02985e8a84b11f482154238df21ba47e954218aae4f0aa0fc4ad1e09507620788530f8a13bc821541b82a201d40b35419808a4f7aa0bc3091ef950562cd85ab0dfd504e2f381c8a823166c2d1861ca7e316549f847158b4616ac38a93b08ea716ac2d483a10ea5503e2cd85a30c3550362ef861aa81708649a452d39f264b4a3dec7bd0215502617394078092078aa02c72111663c447dd915d1f95315e0378c56a8070ff431152e7a5ce0bc2a00c5f71c850abe09b82aea7ff0794793937ea7fb147c7a9911d26b5497e1fa8efb07750f361e68f448873166492f42398c6a08e2219c4330a5610e29fdccaf06be33ca9fcc5f51d5d4e169c288cca7ef1a7c2fb8beca22b0fcc88a53f5826e0b4415653f38c8a3a3a9f8c59f0cd54fbe0a89074a7db035c23045a78b4e4ae29f5ca8506be29ca9f4c05901014d262e8824926914f9e1258596a7c308fc9f053e582a247b22d3c5990b4e19aa8b6c6d922d94f8e23d8f6ca7c3025406353df8ba2078a259c4b308e14f761e88474a7b71d043b453d98e06411289bc4b30d1e44da906c50324194f5e1b481f2a0a7414c9a353d599a601c454153d3995201c453953d19de23f22235c46b24194f3e1b6920ca79b1c0c67c516d8a2a15fc437884b202645b29e5c9a9135a008a8d5c407235610129e4c69b0f0a151c97ec47108ea0f24268525ba5fa496c3354f0f8aea1d347878334954f01c48a7448d891a2a9a876c52121d94f1e0ec82f6a78b0c0c633504582a241129ccc359196d4c969929399177d4f0e1bf8f7f104614ec836cfab20d94f068468380a77f1cdc3c24fad8a4a12a47d653bd881e035c0ca917108c1488e1ae922322933c447dd9148a7770d747bf853b1f6947263ae852d2391488e1848fb08c13182429284a907921004204804124454ee636c93b78c8a1d628a4c35d229214ec7e553b58a3a0c243914c578a3a315a626cb8d189a035c53053b38e06331a9d8c39f0a214ebe2ba85650e82024a9d6cf630b824cfa032c3cd00c94e661ac9398a757016401d8084956f125c249847d156d1e4648b89130045164e3c885928e3f1c7c2758724a75324d449c8022a74f0d6453953a59286251401153a386e24a5a8c0c5032301451e2569146a25b19142fa848f081e0efc89653a186b62c7a9cfc0ef0d3611ca9cec47d0d554e6e25885870a021414237854903454e661ad8bb4a4c3155c93050cb8a3a432a9b1c63526c54e5e01e808080fb148403e51778a4645da098c4d702613e860b68fa0a72b0d244b350bd842642f2970c5db25c14b5e2af92d6848702541214fc3807e3f0a9c9c52721b107460df81d0a6b7147c9ad5005836240120f2c2ef03c94e462b09138a71f1cfc1ad9148a71b1d1c1a1904aa7170a9c80053898cf64b0c3ba4f9f8e720d747cf53878af612644389385a1561aba235c7130e22400c7e387808133153404c846aa70705fc2bb87470ace1532980c40f26014e061b6819092cf1bbc3b2495f92ce2564322895ea6ff147c2ae84dca6fb0e741d0855f097a113203fc39d073e168c2cd852509821004201807f0c391d4e3a9854ca6f708640f053798a961da24edc9db13f54dde1af93758ee64dce27d81969d7f01bc75f53718626078a9b7c7470a994db61ce83a10ace197422a536b87420e7c90253698cbe0d343b2534b84364d2a9b3c52309bd4d968168ef320f94d8e120866ea6c30c24963535f8682075c178535da5fa19ac318877ca247125c891535b8aba137a9acc0a917054d5e92a8133000e052a8d9c607236547f629387618e1a47f23acc7590a5a1d829aac52d0a7640729a9c35f18354d4600880c6a69f086c0f0534d839a072c19b440b8382102a85ec11d21794ace02292b2a697171c9a4c04503c107ae0f58804a64f4c9c6d0534782f23f2a9a2c5c7043a00fc0f0532786f64c9a9a1c7a30fe14d0630f933f8b3e19ba99ec6bb05354cee1fe8084a6733ca478d5337998e4cd61af8ca6a6671fbc01a533188ae3c6a3c4c5b90f114cbe02e81c8a65b18ac1154c5782a2315a995c6270c994ca622d8ed6970f0c3c5c353278ae215dc0dc532586ba0d6c5d15323a4b202b20f5c7f903d543ce2ad873d21e54c860299312a63f023c115531d80a607ba98dc62d04554c662ea8600a62f03f4062531580ae4c4e2ec81ee8caf195c2d7418982da15540c4531190ca1ff27a7cf4f04554c3e01983a71e3e02ba986c02b1d754c2e2dd930726133c5c326529b8baa16d494d930780623aea982c3f51e4d4c0e03b88390f4949c61b59270a6030efc2408460a4e306b493852ff8d920ab21f4c03b021e0fa297ec62f0cd54bee70d8e310582)) (q (ReplayFast.packedGroup 6 0x22128d6c4892359538606b94dca9bf0c2c87d514180e24502a6ed1ad29b713e423254d98d36535e20b84a123a15356038810aa897173c61c51fb8fca3c4442c886b23f6118297bd2f7289546be20780d7235d481620b84a524094bc61a28c1ca31b12048c692f0a70f17d49c341898aaa476c0c454d3879e1442354c5ed0d51456e7a1915b0045534633d8b32a99f003400f814aa9934abc8004b8b97165322a49c34d18392e2e5c594928b1f04fc27085030efd0a862c782a0a9932e2c38b831d2992391a27ec48f1f1a19ec20783bf10ae465c29984fca99b138427285211e4d532e1dc84e4878b0f143c954c986162fcaa63cfb5297352e41bf5429827e52ca849c16d21253b4e7c994291da61d8a5c5c27d171553161a29278a987491c41254c1845e38d2a5fc4990b011ff643387fca29304fc7f65103a3b220a2459c70322051c8e1ac835d165915be1ac8b0c87af0c240a885190ade1c0c8a4835d1db222cc3e38fcb0a661c8c7b583d70fc52e2e1848b8a9f8b0d647e29346a97b371471881f91c6552ee83184e0a973208c7c390b4a7330d749cc54b7913a0dfaa5ac16d1efd52ce37d8f52a9630dcc7ab8503209d52be3688f52a95b17dc35654ab87924e7aa54c1cd03960cba5c5c7171715529e2a0877ea94b0efc23c83e2a947172c2e484dca94304fc7dc416582ca42ec86f549f84ee3072a4ec85d0fd20652a4dc645197552668148fe921a1525e2a0878ea92b41c43ae4fd7894e3f5aa49c289183952461488c1ca8f3486491c501d90961c7276ec3b9089d390e0a88edd0329370625c83ad089d1f9e2a9901c8b27164c15142bf870243840c6429f853e1f9c15f876f06f6064c1ae8e5306f251e461547e7a82e0a7c3f3830717fe09cc61547e78fce0a7c67f949124120a7c15f837b185652241398cf70e2e0c745ff85f704ee390c541862300de14946e083fd0b0d524614f8cb4a91f218445647e78fce512614f8cf08fcf0a7c67f8515053e0c24a2487e71639512614f83090a2a0afca24887b10de212c65a815121aa22dc3a68357027e1dfc28187010e421b4427094891855512614f8b1c91bb0a7419247e786b23f0214fd2c5053e512446e8ff719322c5ca2488dd0fce0d749335447a88e0dfaa46cf210c9952261b99458853f0afca448309053d522e7fe8cd8a9134b1458b9489163e0afc28a947510de404c18490d1027e1454a3a886f109621041b985030e021c8436884e115de51661a09458a9130c247be8b0ca90f105c2538452a90b04fc923548385f23ed2a40c4a919c94f2e1ac83809c8b26a44d68e45279551fe06490c71bc151f63228c26a8f30d04727547386e65012a33cb1108f22c52a02c34124f1472602180c4a38710bca1887569fbb0ed477d80430b5a013a4b8c34115f1065e7ee819688db2f2c34584af0a7e1504236850b0ef90b86322855b0152125c0c687d90fba213446891c8853f0acc1bd87170a3a3df44b881431c9e391c16682e505c238f47308e31053e1b5c40587eb03a607d418e518388f2470a79dc40f230610c24b8d0d11fd23cea15fc2bf12e231aa9aac51506ba1c0c0a8914926aa21aca3c8ed892e30afc4b892c5289223747fb8c6519331454a3a497192e20afc9628c990aa6519c58542bfa58a51fc1ae947328fa0d7472982ff20ce1c0c6938b6102da3b4472794051f6a208c195852d1f0e0afc71e547f92e233fca39c971258a0bfca398515213651d2a39d427278501e61d685211e9201e420154218ff24c4a4b8d47312e231aa860c3091fcd25c6a398971282e316a722cf43218125c64b883731ca525c63a6947328420d5c72286d118c225c44b685631082140c26e83b7108d3916722947318ca1454a3a884110de1c04425906186121c82722c74d28e615d4a108e450da23184818855f0ce2147c9bf8ffd2412317c23b84a3074610ec09f8c670a3217d4631854d077e05ac1f08aff107a156c83044ab803e12aa960c3b726fd3916a3992c107aa482463385f5061248241bd8717063239142d08e42a58351cca1092c118c146368c6886ea8fb42bc58e547b883208dc31e54798a5e15faa3bc73720bd51d62a9857ea8e70bfc1bd87172871492628a9248a8e317d465453c38db20bfc1bf8825109645ac9e1852f1efd45ae276916aa88f511c7bf546fa8be42823b6c2a30eda08aaa35c37b28d551b61ac8cb49eb3137c7ac84e0a8430deca10946b86a2393aa33c16d18ca3e7c6365421a8ce508457f5467a842519c2ab816d258a319428a857f10da3e1c0c680a928d6298c1488c10a8d7393c6338c110c8a093c72e50158aae4052a34c537085d514e838818ca843519c2ab942105fe145484d857ea843519ca109453258a509aa29d4670db20bfc2ab94690a2a15fc437884b28a61c82a34d46705fe4b14a348b16a3bf035c20791df0319508636c82ff2842511c1bf546982da054428e908aa88f20942769446a8cf31aca338b1d242f051490b5467a58a33c2a32c55901520634a31d0e1070951863ee885ca8bf17d428c884b01ce13dc81d406b80d61e4a8c2c0a9230a498aa2ecfeb26c1516e3228b5ca8b308bc955545786b2316a31dc63b0a9951561838bf8a8a71c0442046f98df21ba42d75451895e2322a27c5251e1f12a42c2463b8e9a3c3c19a84218c761082a26c47f1ddd) (q (ReplayFast.packedGroup 6 0xddc07c87850a8e152c23a850d03551f7e3ef857eab4b0d2437d8565296623249bf87650ece05242e584430e8a0eec82b866eab471bbcad0c3110d29567e2668ffb099d567609f8f529f17214442687dd119a3e2c0c6559b86b232caaccc0312b2f18ac04680b52b2b3ca41155593839a072c19c559186b232c278fcf1f0169563e1ee930eab1b13ec7bf4c578bee0c2c62b45dd8bba177c78085230c4507de7438e6b03ee39c2ac5cea50e363a7a969c74125a5562610d8c16ab0f0da40c8558589165382ac1c02b263a3d2c75d4fc3848e3f0aac0c5bb260d4a2e0d8928aa0ab19ec82a917ca0a3156c05494f5119e1f6c4279050913f19ec24587392246227c821c8531f76410c27b8770aaff1474459557d8a4e0c3c2b08349272a1bbcab395729de33bc47b6521b828a486aabdc55b1ea90cc639e8330a2bb05fc8ae5103a2060e028ecc4eb23b1523e17e948f0db955e63688db6aaef444409f829d0da20bd2abad13d0b5d45761b88eea9f7b03e4238c4a308e1227628a8fbd271d13d641084f5113a3eec275915caae71d9c396872f0bba30e2ab8c70306123ed2ab7c30920cd55b63a383450ed155ae7d594f4a31b144c1df918caad3157477d93fcaacf1bccab2c5c10e59558e0d2901f035547d61cb91f49e7f3cfc43c55618e1a1e0a36fc5bd0dbd4c7e315931eaabf109c1ed83a6906b112c9b146df875220d436f46c38d860ea441a86dcaabb14140304e359c920c8c71a41c9811a018e315822c80c3018c0e480610a213c5e78b81d4aab700440048084aab300440048080aaaf1a8c9955555823a00ec78143fb8e520fec31155538d8a0a8a9a1c02d268601da001c1ef000608aaaa8c54b0355553e07c92a2aa9b0d74453554b898255262928584a09b146c826554786de0642807c6450ab61ce47c6900f10a946be4298f1102da46ba79dc5591ea64dfc09f83a31e76061a0d1c4b103454b3e72992cf1c79551635d86228577386c15d8e3caa7b54f48d584d0aa8739ac71382bb1cf955066e683dd1d2954fe16f8ebcaa7b14a429384d0aa77107423a5539885a4c2aa9bc07f134954d633d9526a6874d0c0e84d818ab2156c6c055338aae493a9fbc5152261493e207847b0c8a493c2be4b79835e2de296dd2db02113e267c48f5283d707ac1134f819de640a22bdc5150bea15ec7c0871ca4eb171c0f14beda7ee2fb42fd8c80a0ab4154232512f8aae02a48979238a0ef159493a90770ec5501e1779406aa63014401380ff00ed54be2d885d707be1a9c300552d8b66102ca95c3a72a5320c43fb51ffa1063d4a31dc37502fe1d342ba863a813302648ff43e789da13e41f3415b8a3613e40ad83e69fbb14847ee552790a63eec8af50618a3a4182a92c55b1f0e3eac81494af1f91548e3e988c520524444a57c13f295d18d631a8631066954869b386fea7bf0ba49ef551f811602c2a8ec5e723c13f7e3a08fdeaa370dec1848ec69eab05144534967869a259a250c4a11ea9546644f88a910a63fdc2be85810a5613a422f55178ad615448e254fd8aca1d043b154d5826a052a968c49b29a91e56968831888bb13bc22e8794a2bf119423184f722bd4e6e3e7887710560d6c1c041a381da4e6c0d7853f0a8611bc28681a2a93b1224a70886b293a53f2a8ac0270b6210b46a8c3dd074d34d607e94e91a6a12746a855138aca1bb4806551182da065aa87c4c52275543684d9236aa170d7417e837eaa1315542bf5507827e54160ae914e8c1b18343029002a9c3214c78894e0a9fb15f42c0852b29f9540e2a9857ca9bb035c788885303360d5c3c1867729b906660cd886b03313bd637885231de9019603d8064a7570bf47be5325a7324c929cdc1af273542de1b690b6821f043c9d550a58c0642928a6c565229943c628c90f0a0d714648354f9f8aa63e7a298c4850a613e9e23c8fa6aa031c349e751a5a34a1e0a9e8c55327a251d2a7fc6ed1ff546761de84f7233a11d29f6c55329c54dde0bc8fbb1e221cfc9bb51fb86ba19ec3bb517186e6438a0ccc0d7091247ec2c0852f0a5613a40cc917127d953f62769372a93b14bc2be537381ae527423151ad81ae12248fd857d06ae21ac3c28f1110a619dc8d651fb891215f40cd886a8d331a6423a51439ba20f448a145358a6a217a460c48901ae144c43e83bf10d647ec42988c0a4a746cc11248b186e64752452c8a51045185630a87328eef3c447dd87750eee14ec9b944f586ba208441488b11f763fdc92984f4a9f701cc2fc8dd2a233136c88c4c0d80e23032a7cc74f0ea246cc77e870f0e6153de1d0839d08a953d639c875c858b0b140b354f38d36129a9c4c77709ee4e22a78c41b29df08d404e54ed9dda09aca6b53dd882e4f729e3c30d278d44fe2918ffca23344fc22a419b90a63c4406b819b033213e488c54ab82a2066aa16c69b1959311e24f8c469f7f18fca164c479f7e1602256c4ad2955303e62381d7181d1d5e39b8756a9d353a4548849f1a6d53ae22a8451082e133aa74c49b09322a62a73c5531ef1129e07784a708e3105c238476b8cd21daa8cfc45108a6136c8cf54e582a24d82a71cef10eb94bde24f848919c9411e17f9046894b105c25284528d1315cc20b84a50d124bda83cc57320f1536e1dc84dea90b14542fa94bf093221bca4290f0a35b536c8d648859062) (ReplayFast.packedGroup 6 0xe8c2718ee5827e061a1e8d2631631017e58c8a7f00be2ebc0a8816d24a60f447728ced0aaa40b4435886d1e223e1c84881949dcb29fc1e88071199e494c02f8baf0da239147708cda9c8b2c64054855902da05449bf8f53074604fc8b2907b0fc21f647b78195109a33940678431081a3b9a1e8d2531632017c5d7816d02a21b4453f83d119b615640548e4526fe3d4c1d1813f22ca41ec3f0883d0f921f647b7819502c2213467280cf0a3610c47e78ccf081a3b92722ca7f16320f4466d80a90ab2494c02f8baf02da33b4862902c87a329fc02f8baf24a605443688b191ff6333c28d83d102c204fc7a98e4519da30ec94943d194fe017c5d792530da23fec58c816d02a21f1c8098f1110de47b40ca902d19ca033c6768f0709463d4c1e8928ba2a63742929ca7f0da211dc8ff9227919233b28cfc70d1ea1225e3dd8186826b041c44b806d00e201a40b78171244d017e09a80cf00be03e48cf51ff89361254ae1519f99da1b4458c8a7f19ca4bdcacf902d10ee1f0c8948cdb1ff64b446675129963240b443b87c310da207c43588530152103ca2694432602041c1d183bd199e019c29084029c8b1b447fd8563227e333c67a80712b9510ee07b908280bf1b449bf8f53027e0e8c09a8b1914fe017c0c38f6f01f2339202fc6d11ea604fc9bf83a30aba147c09a8b1914fe26a44d680a919b63fec667807100be1f5c7b7901319ca057c07980f7094647fc2c38c6703620bf4660405f8da229fc58c80a919b63fec6678f53027e147c09a857700be32c40b99029031633dc2958419198256dc8cf830919e910660d8910080bf29fc3688b1926fe3d4c025813f0aba04d42bb89a9135a05fc21d8cf70ab6062c29c805f198206c494491be80bf29fc2bb855d0da24dfc7a9817f087633dc58c80a919b63fec66792c1184e012c09f851f026a26a44d6912919ea467c17c82fd060a319c5fd814703ae4d7ca7c82a70a9a391420c805900be494a8cfca7f00e2033c0af87c710a603e46728485228944a6368937f1ea6012c09a89a9135a1b646339071828e46fa09ac6d1163229fc4d489ad026a4dfc7a983a3027e467467a851d225232c40bf928b19820c2483881870152336c7fd95cf199e33940388485077e1f463e8815ea0e344a4658817f251633047a9813f0fae404c838936088771d1c2a68b19013e02a46138cdb068a10ec21e919ea2534dfc7a9804b0aba147c58c912919820c248338cf9286e33dca7e85850886479423b8cdb095202a479d8ce4a86f0c2458c81731ea604fc9bf83a30ab640a47f787d71ede019c038924719ca50dc66751298a3e26a44d681b1200a44040be8cf919ee0d5c894519d94fe467465895d11982574e0d88fb6aba34dfc7a9804b027e0e8c2ae851f0aee56dc3eb8f6f2026339496b858509524454667872d00e20be40af55b796320dec0b9937f1ea6012c09f855d135226b4814907b19ee336c9c892c1184e110c4b3876329aa30e438795b6a33b3d4c09f937f0746157458c8a7f135226b40bf919d030e02a466d8ffb2b9e333c672851b00e212141df83e3107a21143cd95c52b7d46760bf937f1ea6012c1d1855d0aee29fc4d489ad0fa61f5c3ec8fbb187621347b78ce52b9e336c8ce847706e2107a8cecb19015215642188537081a1534773874d199e33e428d8071233a0f8a7e7c3bd0792333c28d8fceab9f1574960847120f23c1c2f28efc9edf1f6442687d718762c64a268cdb1ff6333c28d8071090a3dbaa26c55901525132ae6c70d22e941c60a695be826b33b453f90711632155428b82d310de404c61d886d1f0e1b4409a8cb123ee572466d8ffb199e01c4ae58cf5227e453409f902919ed572e8a7813f02be058438d815aab932c642aa851705a621b47c395bb82e6498a8fbc517163215942b18cf7225e336a09aca7f19da41c458c85552b7633041b39155029a04d467a91f72b8f09ec5fd55c5829a141458c84dd09c20e8c09f816122ca01c4ae1ccdb1ff6333aae0d08309c104d6676814d14fe41c458c85550da204d485355bb99da29fc8388b190aaa145c169886f202630ec4368f8706f606f4add93a3196156ee3688b1902e63fb4931813f19b63fec89f8563199e2a9c67a4f9f82da3e7a2bfc7d31f0e3eec436877309d615fa894d1291f7656eaadfc37122a941c6adf849b199d234e3e9870111a5063e838818eab7f125497b8eed19b54bfe197833503024bfa96dd2db0af956f62af8584ab77548c58c51df82da02a423f91deab7346bc3e9506b8d361e0237ccc9910de30ec425886d1f0e2c642aa818d0152336c6138ffd20ba1b44667849b20d60a1c5fd463d8c7a1be2adbcff525f2012c37685230e5e1cac18a85c50c0e45fc61c843d0ec556d631b91b2aad755ac411540781d64e8a75fc63f0c7937060bc83590fcd0ec60bc87e6826b0be475f9406817b17143954079817a15242a184b920ba370409a94d5017201e484140bd8a92150c25c83b1017a113a941c5672505501e660831317f50b762e89407065e4aac16e86c91e665482ad9c5d1280d56c638694a71e1135462d98d50ab5f05fc3a683750669000e2ec862d0005164679a845703da164443c45078a0e140428685df04460fc430f55ad8442187a0f7c1ef262217fa721c16d01ae390aad5c65f2ad956a62e0866aab4f))))) (q (q (q (ReplayFast.packedGroup 6 0x41e02a8cc1061229fc58c80f719b602a40838c67028a069a083c05519820c2453f8b1901ee336c0548011020e069e948815e820f0c2409f851f0aba23247a9935b0dfa497c6e382e51b9903de02a8cc10022017c53f8ee1199e146c038851f25ae33941df80f719ea0c24083904d02be04fc9ad83a307c63c3445d916a820f015466083092026428207bc0111dc2333c28f92d719ca0efc53f80710a36157c068805f163203dc0838c67028a057c3e487cd1f0e3eac78683e307464be467b8db7205233e4ae68cb0820f146c37a823109ba04fc1d187d081ef00440688055198226a44d682fd18ce1bd4118919d01e7052483840d180aa004403ec1b5258901560088b1914fe0154658817300fa069c0688ce51dc223246678071258a06c42c18baf02a247b429891911c861c042f6871905f21ccc67a40d18946232203ecb1900aa32c40b9801100be29fc66d80a900fa147c07987d30fb21f7478887bf11a2041c06880cf175e03dc7e5919b19ca0d5c67c815b8d3604d693b91a481e72c64054855902e641ec83e9239027e319ca598cf680fb2c6453f80551962336c0548559002201f409f814518ce52cc67b873d24721f744688f8880fb004453f8071199e149458c805f00aa32c40b98cdb20f61f7446880d1175e03cc03e40d1963210648888cf680ab015400880d1175e147c0a881a702b604d43f18c3b2026058409f935b20ba0e8c66783e3077e4b5c672415b94fe01c40ad41a78a36056e7708cce826b004458c8a7f0aba147c0b6815123da065467280cf09463bb48a18f0680ab2c6453f80d1175e05b40a8801119b602a402a8ccf0a3601c477b855d0a3e04fcab4943d1b79015653f8b1919b602a42ac80d1175e004402a833f067a477c67b80c90b2e51f467284a91bfd01560688baf14fe336c58c80110aba147c02a80f71e1e339207bc0a9235e1ee48f7405581a22ebc0798a7f163201bc5fd807d028a015407b407d94fe01bc5fd806719b62c640088e45015205b483d87d3235e339425487f528820f2403e80c509b6376a07bca7f00de2fec66d8b190152057414380c91bd903ce53f8b1919b602a42ac816d02a2004406781950fc21f947c3881f0f7e41ec083813f028a01bc0ae935b18ce2fec1d18617061a3bbca408dee81a300448028cf903624094282841919ee055c1b3817f034e4a2458c89a9135a15747db8cf5118e319c06880f3237e05247ee40f394fe2c6466d80a90ce215744d489ad199e132c03880f3210655a4a1e8db281a33edc67a855d2062333c1f295c68023017c58c8a7f1356269c6768555205a21b47c38fab0022336c06881d301ee319c0a29365196205fc1b38135199e3fec82e90b5184e0cf40ad875b19ed056e37387471d7a0cca09ad02d10ee1f0c43790131876145c038816102be053427c814f02a6056c8aa83e30b66033c09a80a5046702843c3882f075503de0e980d100be2c646768517205a21b40088cdb0ac621bc8098f8714fe26a44d6823319620cec1b380f7027e42d41b095c51d324554acf80f308750d8602f86f50df633d482f8cf681ef074c6768b19205a21b47c3805f0aaa004466d823319620cec2b18fab14fe41741188cf501ee1bec67b905f0eb214ec31f818d0df2027c26c94ea81ef29fc0088cdb00be2c646768517205a21b482e8ccf00e203440e983670ac621bc80995c509ca372c74c91550772020c07b959e84672c642aa805f14fe05cc0c5813f20ba309c667834700e208c467a900919ee1bec14380871b9508c637a913e83a7034402f8b1919da1554816886d1f5633040de81d318ce03541188cb1184e0d347e48cf684630d0461341d3963240b443b882b10de404c28b8555028a4d9465882fd02c605348ee837c81ab06f472740d18022336c58c8ced205a21bc809886b1e22145c53f89ab134e2ebc0db815102da3f2c8f6819519ca033c06a80d11dda333c0388161028a05040a18c670f1a2014613827519823f94ac8822706825302008cb1919da40b44368f8714fe00440b6926280232c64676902d10da3e1c53f80112b7632c2008cb1919da40b44368a7f01523e1c0c38baf02fe074c008857707a22c644d489ad027e051463384490dfa309c1a0836106ea1d34ad78333046208cc895905b1e8a0a947a4436199ee33b458c902d10da3eac02f8db719f1074e0088baf14fe2c640548ced205a21b47c383a5196205fc0e980cf10363f742a08361184d206e7728b18874b2c64816886d1f0e05cc8fb907b027e3f720e9cced175e29fc58c902d10ee1f0c054810700ce01bc5fd805f0a2e004429083b5084646ac30c8cf50bda21bc425817f03a60dc426680f90356143c9e493cd0e390d869d192410379074e29084030a1a0f246729129019e56fa008cbaf084629fc66784d100e200440e9803b1ba1074e5d78011004a2c646768a7f199e01c421184d10152377c6dc81bd010e00f4020803f06f657240fa8ddb1bf6378c6588145074a074c1b387eb1bee206c1b0401194fe2c64054842309a233b481688770f86333c03892a70022033c4d489ad018a44ac6ef81bd2b9232c41b39154802329fc6678071002200240418dd087a329fc58c80a9084633b402f83d1199e13440388e011b9e00ec041801101890f4658c902d10da148453f80a9103e3e1c1e885391d8a) (ReplayFast.packedGroup 6 0x4e4429381eb183e01c423b895112a64be43768ff5042e0e8c813813f1842459417c87c902bd085e97c86ed1dea085c22186072399085e97c86ed1dea110c395885b0ec507ae1088c29272230749628aef02d207d40d78a51221a186477084a9184e431c0648c231c0a4484616867b1c1209ac12f826904ca37646f48df91bce034c1ad85d703d5084660e92c515de05a40fa81af061236cc60f8ee1218e03246f882170422087c1108de51bce36f48c88e049b67307496283090e2e06bc5288aef07aa01c46d99109185a55bc60d938d18220c640a28dc7212238926d9cc2722be36cc380870306ae413c616515f861222ea811cfdd03263f2c9624fdd98564b145be915f036647fc28f8a5115de30440a8816d028a3f74614851d060643443e387c91e223e1c8f6907b18464b5c6104fdd9fba147c810910d036647fc7fa95130dda3c3c7c293ff071a49327eec1b323fe158446485711fea4be43768f0f00960e347ee90230ec9457e61592c516fa06d460e856115de05a49298c292722552c25e8c1f0a364be43768ff522be04fc02582f91ebe4794a7e9226a4a725444a983090a3a3df460d9253185a489ca1a94af1ebd494e1b992e2a217442c873522786ba30b290cc379264a394a885c50322153b4e3a08ed2a40305140e95157877e120c33d92c322ad22f607c91bc917701c42fa849d207622ec45e8f0d1ece0f9a8ffd5a5036947de0b683d6a3df0bf4a5a51e78e7e41928efc3e517d1477631f9188a16342c476051d781523b047798186a3a3012c88a46158a4e18527a5cf4b264146be37a8f52a3573eec429867b09164e228d2c47d0c8a1ce4a7a867b208623128cec7390e0611f4207917d0cf646748cb453d8a7a49828ced43311ad4146322849720a146462eb85b52b05419683287749e973d2c986517b983e45ec2c68a50a2f740c407e947ea2db06bca87515f8dda4be439683f3204d450e0b695b920f540ae28d902a9fd305142ac818b1fd25392457c8af2a3944a639681492229439600694cf27f943161ab957aa17323247a9937f0b8a012c88a83f30976187a858cef324c53d06364953e9e1f159497c86ed1fea1cb47b8839d0b8a012ca6785090e1e1c2ca6a85af18723c3a005d2e505620bdc005934e88731d0c7a08438a12300f48bd502f8aca148c376902e9aa300b46a850718df653f2831c017004205649d850398e1a14a43068732a05b1c34ab092010efd408e22191e49fbb4be43768ff5076a1d94a6a8f2d21d91a262b186889f9f00740108185241d3f2e0d88b7c9f8306cc9364f8b897623227b7c16d02a2422a7afc16d1fcd3d7696290e511911ef603887bd20993d2625f88c89e1f3cb43b14ef7a0960b8ca5946b18b821ac43364ed986560b341554ec58c5e1acc337443f808e10fa75ec5c52331373e6e7952e90cf175c4334dcf9b9e220a74cc5d70402219e300931103d91ede35185d908b6037c34188670f6d1e1e0e1808f00a21e1a72dc8630d05391608e80c89c8700ec08e91d69c033cd498e4dff80b602026fdc215207137de0488f5c9be71aec7af41ef8bae07ba6f6c21f063d378e01f937a9bbf01048f241df85d2085c0ef4ddb8f3a373e79a840a9b97398472d871b1c8d36e650c86d9145936ce0388309093a17d41c18cf9904a30ec80983e787ce413231cd1bf0c7133de17e923299eb148c2704859ab9645aa3bbc35d0eed1f963f488df0fca216406b867b22bd33b629284a9242a4742672c35b1f81336e2df83a91103479c0e8406d80da2202667c16d032e0e0427d882110463eec7c390b50ee533062b386692ad932c62b28ff50dda4be43b1804b087a4792633c1b917152fee0d992c4963306bc9624a7f8ab255324d5c3572ac526a690c8fec934f15547f6481b819e44c2409c70d22e51f8e0d98f088fa30bf484540bd8aba147c37a937f017a405a3dcc15102da0d7476c472f897a232238cd0230eb910de3ec87dd109a23443ae87590a6e10da37cc13f053a075c17a46178ab605148b64583800a09dc6134531a0c608c226cc54b2ac50f4629186f5061e43621d2c13f04610d86395872f00bf46cc18a40059632001445e8ff70f9e0d82002c05f18ce00141b0c3d119d90b2e184916b26c100160028b1914fe126c24a87cf199e336c4368f8723fe417485c836080bf001423b8b1914fe05141d281870152041466d805f202621bc165405f96320514002847700be29fc93d815f19ea0c045fd83d119da126c97b8ccf079214a430c843b875a10021e8c00508ee23221d2cb19000a11dc7c3886d05971f3c91340d1828a0bf4068810503a70e14858815e81ef22fc415805585fa0e12002c05519822c6453f80f719b602a40028c67020f051417e80d1a8c6061a034c823070900462b090be800b00440028cf50a4e29fc58c80f719b602a4068805f0aba232437a84e109ba46740a48617222a37cc171872c800b29fc58c80f719b602a42ac801100be041c0388ccf000a319c034813f119211249ad84a919ee0e8c6728f8b289901a653f805519820c2458c80f719b602a402f81870fae212c809916b258d001653f810700e2333c034806d00aa33041848b1901ee336c054801100be26ac4d38145030e1f4c3eb87d91192214c4099013109a12a416592c719ca13e40a7840f289a510c2df80d30009)) (q (ReplayFast.packedGroup 6 0x21b47c38fed027e3eac0b9839d0a42417427186d12222242493189ee92e70e741d089b913364a0c4a9492b8ab640a4471c7dd11a23f22226c8e309b9034e2be899d073a034c6ca844d0aca25dc4b989ff13c6121c28994bf10da3e1c495855526ca3fb44ec897892e715f44c880d31b2a11342b2940f06420e744b989db12ea15d43a08fcf134e460426f49a7861204fc92390a092e726742be89770a2a121c2c0899d0afa25dc243886d1f0e25cc09f8565061252144d3891a92e721bc2b2839d09ca1b4437d830921e221bc809884b0aca0b2c48d814512e525de2b2839d13ba28144fd8519090216044368f87125215549b28fed12ee276609f911e92eb16a42d189fb133a280c34e867b1d6d25962be89b4889b365406989910b0615f44ce839d074225d44ff89e3141a121c8c3873d0aa621b47d592610eba27b431f89650ac653dc22680bf099d25d62be940f073a365c4ec856312ea1cf46cd89db1d3e0c246cc89731d1a0b9417184e49b37156c43d900910da1b447c3914909c927660b9857d281e267426392df1b5a3abc4ed85f513ca276439e92769b2f15f4a078d969b33503c15986d9282a3ae482f89da92eb0c24500948513c925ce1848975290a25ca6cbc309133a248448d92eb09023abca428563098d36562be8991073a003c01089b526b64dfc0a58d9385d60bb4507c3091d0d24161ce800f00424d6c9bf88e38df6052a29ec73d0ad6103c29e48b3810601c46e944d781ae242a069c9910afa26749b68993239a135c069485b8e823f3a26bc4c51191034e0b9856b001e007400b88b3018a034c26b89ed120a103c2ac885b0152498c50687d30e7a1f1404180711b25135e1ce84d726b604fc47a855902e611e242dc5710642216a26bc8b31335034e4598d9701a6135cab789f289af23d42ac8173073a4d6c09f8479861201c47f740d3801e00740628173077e15ac1ce8395002e238c4f68905141e103c23c85590152498c39f87d310a61f14a0e846109aa135c6cc8d950cfe19f404180d30b7201b46c94d97916605cc31f8d9708ee366c4f68905081e15648c24d9b9166266c207863f001e007445980c50ad6366c3aa865f02d1366e2ac817325224e3c4858a110152498c6cd87d2a71f15640b9938f11ae3e1c7d592630eba24226cbc8b30b52166c6cb86731f471d540b44d978c7e22cc0b9865f25223e8c007801d018a27b46cb89049f474a44007801d018a05cc9d285591b2e242c4848fa3271d365e2ac840f0ad6121493180a90fa6365c3e253a599c227bc9c7855b1f473e8ca7a48b3873a003c1d0801d1165366e39e8d9b0f894db64c9899d134a4db48e6851327c621b47c3817324c623d41488952a6db266c4ce89a50902144c8e681730aaa16044368f871f56063404f936d1372155439e875d0c7e158ca7b537b8aca137a932c1af24c94d7e26281af0ce107969ad81e526fd49b62bc81b88d8f1d6c7d586c69167157c25d844d089e1984061485b8e8215848848fce8edb01c44c9457d8afa0e7497c89b88afb4d7c2a9899d26f6216c3b6830f09120c8400785ab0042007400b857d10da3e1c7d582b10f2240a48888953027e1b44459476d8eda2642792c07113c925ee4ce85a90b461a7c33d869d099a3aca42dc99d23224dec42d800f004249b40a589a5091215f44368fab073a3c947e4485ba32226944ce919126f6122442d897b24da4d94496538982f24f92935c00f004249ac1e8814aa4d71c342ba839d0a46137c2a0926b20c54dee3b68991050223d29bcc39d001e008400e801725f24e92936d26d1242156c8e5535fa3222692936c55324d94d3e134877ea63b05e40b9890ea6231b447e452e582a24ef2968d3930da24442961c73d0ab648e4814875d005e0234953c0b125273ca499652918e7e1cf45085289801e008400e8017275149de23d951710d6540a936c55524a51f9e2b0852721cd1db63f3876c99cb149c81049a98e7e19ec3ba476da39a26a40b9920f0e7e46448e5851719ca1f3c2aa82fd10da3e1c7f6818d02821db2907c39d25f228423b6c86b1f76205c0b9835b064a0c9c3ba8773011a18b4383876ca3970e7493649a9a322003c010801d002e1e441ce855b135226944e0813f06b63c947d247e7a3961f9c487885b128a483c43687cf232224fa907c39d1f0e3eac90747e7873a0d643f3922724a64354936d2f91401494e1ce92f91259489e38685750a4e418a3f3d19102f20d643f38fe50fc23eac7c3839d1242483e8149111027e3c963688f249fc71c347f151ff860a0e124d4c00f0042007400b89a513521e428e6c00f0042007400b8790a3971c34291857527620e7497c837b0642003c01091cd02960d448e584dea39b148c38686f51eea45dc26e84e309fe472e2a08e4f033e1dfa8c8c39d001e00849ad937f22bf1bd40a550fb8da20b2a7f5c16d1fd6434286dc1b9053d425e2bb817f241d15162a285109b77144c6dd504f8a864de2813c55526c9408e28e83031edd37e62b284dc8f6f048c06440dd8c4e1eda000c7ad0f6a02c400080dc9bd31d541a94de78a4e1caa6ecc55521f613ec45b4db38f9e05148e54c278476378a459c34705e5216e1ce92f8842f19ec72f400b8016436c84b4211835e501a0f5c5f5116505a67ee8c2b0ac2408c96281af15de29440b482111852) (ReplayFast.packedGroup 6 0x61406981230a2a26744d684870b0221ac8fd8990830b034c0c981850af20a040db41858b52168c4a595870d3a06b40c28905140506b648289fa830b252c4ce867b067e3a8a069c0d3131206b40919289030a11749624551a6b60bac9bf45338a1e45d222ec50f02fe24f40cf853322e626e44e083090a3a0e740078021003a005c3c8942f12890616944817f127a048c2cd845d200a0dd43a69155212e157c0f99209030a09b48d4895f2b5e0ce41aa82cd13220c2474745338362264222ec1230e2e4a242bb851f0e2906b60d689a4872b215c46c9156835b4a241ca894b0a6606b422e857902461c5c4ce85a30b3609ec14186210bf6133c4808eae89bf137417784de8a9f50540a584e48a670d9c0918717073a409494b850512f20f0c19d85510a9e137222ec94b02461c5c4bc852107860d9c0bf8533252e49c4290845d0aa30cec1ce854f09be0b7c12e832e8a9f09749554533824625e4290836702fe15dc4ce839d001e008400e8017035a1174299905d09be153c3c889b911ea266c054924f12a60a3c2c1453386761c5c09f82df06661d3438a814d122e22dc185827b12911176290839d001e008400e80171ff6138c09f879111ea475c4cd43c3873a003c010814b282a138a1cad289129626442be89c112f215f4091899d0a6614841ca886b193221ec49643959f760e544dc917d02510e567dd87030af21c5c28a85770ad606f46cf8715029a217c4dc83c30a2a15ac1ca800f0042007400b85530e7251d48ac886d10de19f43c888f511c23eac22e90131b6e3dac0b781710da61b5c03645338af2003c00b853311ea06f4041876d1b8914ce4c9899d024612048d8886b077e14542bc8fbb0e0605fc2b583712ac6053442f85330aa21dc22bec57d12a525361ba817f1082143cab149458e06423c6db494186d24f5c12f832e91d34df44b988e8927b15c41d0856126dd24ee24587e48247048c4d291911369247e1bb95b08d53155c8d2466b8abe06bc78445518cf604a614285828247247c4cd80d3131226d448f85510cd6160c091870d133a45c445886771372191423d95190d55048e2c185a90b461a744e0899d0cf615e44ce847b073a0e7ca8c8e5f1d5a3acc0948123098e3824294842d0d52101a335c2850aa3247c4da8959129a15420ccc35d033115464ce88f50aa21d5433580d726f119ae2bc84cd002e007407d899d134e23d22a8c579099a005c00e80fb133a23d424480d30b52166c335893b12ca1c343a689771c2a24f44a089eb0aa246b249ec489127a0664a4e8357288924f649e8645128925de24480d7127a25044a288b10cee546489149658b3616a43358579099a005c00e80fb133a12244b2897721ae386406b89409277166c2d4866b1386273449d89c901ae191470a49a7891238624c0d241185525ee0de93a292b3252c4ac8979a2ba254a4acc91f12b125de508897b141125964f5897b13e525662cd85a9129a19ac2bc84cd133a23d4244839d001e00747548eb1018a380c216899a929b09e44a9491f923e26d24a5c0d3131124be2fc90de923f0e7400780210a46158c26e915f0ac64d9a0c2c22f06e61d342ba83a10b5600842a69459030923a61ce83a1097a157c22748b3a06a21b23a9c0711b79161e037810a8afb1d3484b837502fe16ac0109459045e0616156833881a725948e6899d0642034c0c2851502e615542c3848705a621ac4368fbb1f0e1c742be907d0aaa0e740c5813f0aca1d4c27286fb130115f64ce818501a6161c2aa8515090e0b4c4368fab0afa22cc930827512b122ce2be85550a2a121c169886d1f0e05cc4f7926312120a34615485b861637622bec5550a2a121c169886d1f0e05cc2be818b0ac6155428a848705a621bc61d91a113ca17d46dd815d290915f62b181730e7a15f23a9c57510b51c7639f91668b0f252c2c1457d8f9e25344364185934a252c2c1894b01a615f4190899d0a3a25dc482892d0e7a061480292c5263a243c45981b3123e23a42ab92e4830b24b41ce937f0da2157428f85710042007449787530e0645f40c288d90362212c2c392bb0e3a247c25a92ea92ef25dc48289b892ef0e744bad35b26fe246e09f86d1125522ce00780171dc2503c48d92eb09063abc25e88b311d125ce05f866c929b156c1ce83a11f0e3eac0c691dd0eb9216eaa3885a889b15941ce800f0899252e14180d28bf7252c2fa85fb1299252e4ee85f7129524a606b83dd11f9248604f897280ff240c03f89fa92031224243890281a7259406989010a4224848e6817310f615544368f87031604fc1ce84df09c615943689009137124867a489a492032594069800f0042007400b89010f2215540b9887b10da3e1c0c5813f1f560e742c1852120ba137c4cd856524c226e2480c57d01a654dc4ba896501a626442be8901124225dc48f8423073a4dfc9ad89290b5216ac2cd8905125a19ac37f864505d60bb41848e8292ef14941ce839f096a10042018223282124064ba896501a626442be899d001e00744bb897913f62404500848b134e1b447fd959f13d203140548e02934f05cc888892b119e04fc3ed905d24c627a24bcc39d0b56166c9ad937f1b261bfa4bbc0d3001e14841ce8565089b137c010844c92eb2594069839d239a21ec2aa886d1f0e3fb409f89750a424dea4bac55510f6))) (q (q (ReplayFast.packedGroup 6 0x217c2a592ad0266558c565921b175928063a0874d06f60d443a482ab00be28040e58913299e051471083231c39280637885411402280e010800f073a052c9b34a0186ae1d247e9956093ff533caa149f589c21374480839d0b8a533c81648a5914a0e1202fc85f0e9a1cdc02f85230a3e32cc8408cae80bf1d341ab89e717461d343a0837b06a2017c3a6898513121d243a589f50de23f44ab049f585fa0dec26cc3191d0d017e3a6874106f60d4442f82fd130a262426c805f19660c6436c8e8480bf1d243a591fd00be240226cc54106f64ab4270813309b1279e17e89e710bd27be2ad87370a823e1c7d5818b1b6a1d6a4f6cfd30f05279e3a68359161a064c1bd85411ede408c28b851b2b3632bc6548f091373552c0da485f8e821d344ff874d13720dec4f581b9036a217c29385410b0a12f4aa58a0105f2279c3a089ef13da27d47aa41659a5230146898d21028a054403a85f902c928063a6874106f60d4450082fd1c7d28061bd89b910be15040dc81b50a4e269a4ffd46d13dd27ee024927490bf26e43a0885f17661d043a6946c90bf1d0467d89e7137227cc0b6885e93eb156468c49f38e822eca42fc14510bd27be3a089b9176527b60a283591eaa3d7c2ac851b1ac926e61bb89b893d33b8468c49b98e9a1d244f3874106f60d443a5854b13da26dc4dc89ef06320c548d989f313d233c24f9c741137226dc4808fd52ac127be17e8e8693d30dec2bc89e92ac527b63a68741196927ae3a6874128d527a60a682fd1029279e3a08b1c93cb19149c2926093c705cc29e49dd86e247024edc73f06b627661bf8fb523b220a24eac5bb1e2e193201ac5bb261200d24e8cde902d1272618892ee9387523405b49b586823072442c8850c01044e08993e8935b0f54043493d87ba24f24d3c12d0b09037608080dc8ffb176498a87fd0d05267624d849f1ac5266e4cd849709262a924cdcaa1093e35824c9c9931bfa3aa42158eaa9327264c75884291c0d264e213842d1c0525de1c18f7b0ee925ce0d681ba901f18b4990880f04552596013810500ed037602b808b01b9257e1ec85a88b034fb42c0495982fe47ca4a5c16914ba191452b46df8d7249fa27ac35d09e900de01b86de9283143caae493d805a54b2496c495225d16a601c85a89253156ca7a4921832649b2485c03919b5242628f9568920716e4aaf464f8b76193a1d5c5bf075509161228f3c92031c346f346b18c5e1ac247fc5551b010a7e3aa829e91fb09249a5425584aa4aca210c09b084123ee2b18ef491eb4dac00240e78a32039a474c0052149238628c914091b3146c8a644fd8ada13f20b2c51b02c9217e28e90c08fcb15aca0e476d8a3a468a38ac55d2879197e1ae93348c430d2482543ab80720eaa2fdc5590bf614e429b949524c517ee2ac80a9086a4614426853b119a1d722d5c0a90aae3e1c7d59263030e14ec09f8f88832f065c1c084ed188d16a62df928d03a10cb602482e703b904ee16c832d02763b8a2d1c56329b515f623d8ab889f316ec986445d8b3241a2203c69b2b4d0b2e40b8f871f560c9c0c2d2612585048e1bb869b01f204d2069c08b01b63dda002c123239a0b2c069899d030a00140b6887b10d63c440c9926d17160a7c9f288fa859706144dc80051322048c06991cd0ab60614002840702da0e749ad937f027e1b440c587d71096404c16544078326436c4e84005800a100e1418582833315546d940058d3e00140c281230e2e0e7400783a10b520e7c00e8281033214842039411050e088c0618403099a4a94acf85632231101e0c28521000a0e7400783a10b520e7c00e8017080e100404084cd254a567c2b18287018644620ccc0d3032606dc00b801d01f61a7c0918717133a0e740078083281e133c0cc8dc31cae383c4948e5483331a7c4ce848713e901fe0a0878c800b0a042d581850b36048c38b857d0dfe0e749ad82df027e252c19d86d101a6064c4ce85a9003a168c00b80fb0506250434e807f11ea035c002848b1c2e19ec4e0407f8b52168c34e91cd01a6005c0c9801d01f615e40b6818502462674007847700fe12d4041819911fa240c48585190bea0e54381901c8333035c27c819908ba19ec7928dbe833306644ee44f993ce066628c819888bb035c82a87e509f247b203fc477239a034c0b6818502462674265815100fe47b48a187e913de11744f988df22b101fe38b856b00fe242447f890b0ab646722bec39d26fd135e2d4859b11d111764f5867b13e506662429150830b252c0c281991322254c19f87470cbe413c9204199830a252c3aa80d3032606647ee82178ac256aa0d6c561036a162a0ccc199134a048c0699355138106664a590cd030b160c4a581992b0e06b40698193030a048c5c58017003a03ec4ce88f501ae122c70784cd0846122c06b8755001e008400e8017134a1e442aa892125b506660d6818501a6064c091899d0b5200742d180170d3a11741bd8b8b01f60664708821709ad06664fd8a0b120624040cc445d8b0616a42d1869d030a267422e821713a911764ce894b030a16a42d1869d067e39344e041ad830a16a42d181ad0d3a26b44ce8217138106b60c294b1129506160c28905134906162c181ad030a15e40698193024606ec4a5899d13820dcc0f986770a2a121c2c08871215652b413e8948835b) (ReplayFast.packedGroup 6 0x623cdc79b08ce05941d7805f1986156c83788cf0fb641f23cdc05f18b91a46471818a875f0ebc43e45c380e2069a1d7c5c3075e160a2e1d5010b85177629188148b87170c0b284670bba1e6a2e1c79b02ca1d3439b90812a0232ca1d7c79b10fa119c3e681652af61d340b28467075e1c343e685410b861f8c293858508ee23dc0c9922706ae47f4ab0831306ae47f417c854108ce05b40b2855b0e921d340a2888f1ede3fbc3e9851b0d222a248518fd28d23149c2a0858508ee1c343a4874d00de537460188150d2123de0b688f7111e1f4ca6e92031389170e1d784670f9a05b40b2874d0b86271c29188bf93de4a022e1c3af0e1a170c90180048b87119c1d781650f9a1a7c2ad8145114e0d5c2e195608f9b1f3445f874d195d170e7ea85c2917f21f43a69005174520560d986f10e55067e2a0819f1e111f3602f88150f9921f602f87cc902b0ebc23381650a8206643688815299e33d240ac16508ce0ebc34f855b1b661b442e143af80be0ebc3e6c74d194d0ebe1d7879b8e9a316a1d7c16508ce0ebc2eec55b0e6e17743bcc6d90eb6233c4658f671096051493d45dd8e9a151c6928145200a2eec0b68151111e1f4c3eb8f11202606540678bfb1516035c8158d1f1dce34421d7c74d075e32ca169d4e305a5119e02f8467161d170e38685410aea49ac2918f7109c2137439592ad062618340d981330bba187a233c4670e1a480c1b69561122614ae2918697000a1c343a4854b0a8215d47e988c313ea1382233caff08ce170c2959005162d14ae2338b1716362b2c181851d02ca1b642e188c908ee15043a0874910be04fc5fd874d0a8e43443e387cd0f363c4478688bf0a5652ac9a380cf143a1de406b88e1164a3b9c5914779943a2c9c06b846d164914ae1ab85410e821d2442f813f0606170c28e90d10f8e05440b286d9119211dc5fd874d20ea1c043c1852b143a537434d8b248a57170c1ab81510a821d043a4885f027e059436c830320ea1c043c1867709ee147486887c91f561f1c42988c908ee41bc295845f24062c522e1c05f161d119e57f816516360ebe36c94768717141495641658e82059458e41b38b8a170c26e416583660ebc0b289e7071615540a2874106ae229c5d9438b8e82558450387410e9a15540a287cf116e21b40a88f8720fa2ef20d9c74108ce33c49628165075e279c0a281b32ac20e2c1c3819f1c4d06ce0d981450e8233ec28e830306da27cc0b6815121a21f1c7888195019e04d467491ed15050ebe02f83af200a279c3bc88148ef70edc22a47798e821d342a2c55525023e1c83e8cb489033bcc43e446780be0ebe3a08cc482cb1de433b89e700be1d043a68145075e119c6848d27200a2ef40a89203279e348469481651a5612043e38bfb2b0a2a320b2c7410e9a34848028bbd139627343bd85410a4e1f8c8fe83130b0a2a3417c8477228627a40b24467875e20543bc89e700be1d243a085410aea147c464890710be250c2ca94a313ee151423392d7076e28322a2c8c917f612c46a64467828a1de43a08a030ab241f43eb901308ce362c28e83031a9a43448028bdc88cf12a42338545029a1204561902b1ae9280e34d8d7c93ef150428f89070e821d2442f89432946165496289f70ef219dc4f3805f0e6e15d422c89f509b6282c5068d43200a06cc5014a0d8a3e151c2a08ee108aa010c0a5801302664782501cbd714062ad2505c1730ab21f943e9907c940705440b994e126e61f4c295907c93eb16542a092ad09ba004c09983b323c1250e2a0874109560f0c3bc87490dfe400c95685e502661512483c8c90a3e1dec3a487410a82280c4fa86f10d22241c674469189521a4425190e4920f116496289e7141606cc80285410ef6147c4fa86f1140605143a487411fa6005400d94cf1286241c07d80d7071e3832505c5410ef6147c4fa8a0300be1d044e98fd4940f0c0c67d49f7875e11dc46488158e8233c2240c303258d0ebe4f383af0d1a1a6c3bd87410e9a282c65a80050e82409c40a89f705f20c0c6c48a071b1e120481c8d7094171d043a6854b029a05440d58be1177a27dc81343af8e821d341d78a0b13ee1a342c149f78a2e15543a0874d090e283469043af875e145c2aa87410e9a27dc506d1db20f927de0678517151a03b45de815122610ebe34d87490e82151c2a08005141a11dc24d8489092a127c6c48d6b13ee35f41d78fc6941b1d043a68a0ba04e32d2502c50b0f0527aea6c8c9090fb155443e49e78e8231aa02fc74100be31ac4f3874d00be0dec2a58c5b18ca2bfc3e7817310d621b47888fe5171e0ddcab1850513dd279e3a6874106f60d444f383090e2e13624f3c9e70e9a1d24155805f0e820dec1a88e7d13d60ddcab08e93140a316a504c3772ac128161918a0184be39da4f5c5410a4e1614784837b21d1279e02f8c68856f06e4727405f8e821d341bd835100be3a4c1bd89eb056e0ddc0da42b786f60adc13e8314856f1d343a482ab0e821d341bd835113d6279c0cf8e7d1d0e0adc713419f8e1a1d243a585410aea533c2918a031ee21bc42d787330bbe40b40cf935693cf1d043a6837b06a213641bd8ec70e821d341bd835105fe136242fc51f1eb1063e2ad8173031e444202fc05f0e821d341bd83510632546c743405f86ae017c4f38a010a82148c4fa84e106f6)) (q (ReplayFast.packedGroup 6 0x4ed427d870500da3daa0a9c5f10bde1e4c03681531ed508ce299903c82ef1d3404c414f870a209c3df8825202601c4601904d02be04344fe85f3029e054c0a1823282eb4afc1ca409982fe15dc1ba9175013207ca014c15106ba1ce4a8586d50db60bf44108823104a3ed47bf8f110eee3eac80984eb0e1205d40bb94ab29ea0b14868862700a200a43c947078e7255c42a985171f4a51d4820886b10da21dc38387091f763eac415877529ea0dfc2db8627291d30161c08fb5104a13ec2758c2e91bf4564184909d11bd300e0388cf9070913f628c84fc89bf3c9c26f45a18aba147c2d081b31405212633d87390aae19142079043109223148e1492f8a3601d44974bf58a3e169ca518a029197517c46593b897c301c417e8f9702192f762af9078910322041d542079b9a39ac1038e9e97af07ec7384bcd8a2e1f7a15cc2b91cf6398c1618e7e8cbb1594ab642b9857239a415e8e908cb3196432e92f92022012c86491e496f71d1c19b49ff861e48824a7c1cd13fe253a561d4cf15852bb660a8c1915da304c87a8b7a958730e483b417da37e05f2259c0ed096529366728582826f04dc01e814a949700fc0ee47138d2e1c4c4584a49893e481c761476b949629243228a4c8d9b0cbc3668334855f159c3b541e380920abc2cc81e28a571c34295877e8d9f0a9c3674ab98ac6148c26e418982a21f3c898818910de03fc9094947928e2dba4a4c55324c2124c8e3494795722b845fc8bfd17e23264804886b10da3c447c39029027e2b0c2c190f31802251c4a4905295873264437901318761b4428a819f17ee3fec2b189c517e92ae655c8ae117f22fc48798c010e1a2b0c87983d118012e2e3868ac380be47e255ccae117f22fc45f9835921a90aae24b864505551cee0d78fae8c531cec314875c956b149c96b4aa58ab65172545c74d0671213e05487db109e458c9314a6f8ab6125c05486450556498a15cc2b5057239ba51fc30513d928460bc8359296d2836294870d218518de31b9010940f156c8924a03a6fe402c7a949fd8a3630ec809918b07c525661ba895893ef1a8499549f58b7200cc1d349f399de2c6c6349027196527b65f9830917f927a65568d6d01ae2f3a4f3c4690995272e2da82071d75217e02981f900ed20562ca933e8e9308042f44719811a07e440746918dc21b3a2f4c0270bd116962e28f010a22148c30d454f8b8e086c30f44678b8e086c30e444f8ace113a21ac1f926850ebe0028f830d390aae29c853b0e3210d20c7c17305c1059637e84e080bf1cdc0b28467031e153c02f8123075e420415543af831e119c0b283af243614ac2a78cee80bf14ac2a7818f075e119c0b2805f243633bc155d0231759017e002869105561d243a0852b2572169402f836d0a82136c3c185cb0a061372155c6910a96017c93880050a56153c0c785a506da20542338165075e1d243a0874d0a820aac26d87830a06143c0d28f5902e6156c2a0813f03161f744688fc90da2567c26e885f0ba60ecc9268d5f071a3a2c1618e6c90bf151c2a092f48d2309ac34847cd860633ba348c54b00be0db476a81ab0a0a1d24295846702ca0ebc0b9855b0e8215047ac92ad027e1b44348452b80be0db42d2852a8a9f169402f836d0a56017c802818f06da119c0b283af02e6156c2a087cd1f821a6c09a8ced019e153c09f818b0fa61f5c3ee8f11202623448379245032a28fc8158bcc8f9b017c2d2836d102a119c0b283af02e6156c00284db0a9e04fc5fd88c903161f7446893110dff4dfc96083b30995153e3a487410a82217a0c7c5a500be0db40c7852b8e1a5584901852a89b71d243a589ca831f017c40a83af08ce05943a487410a821f34634851d031e3254802885f173604fc9e29498831f1f342338165075e1d243a08541031e318493088cf0fb640a409f885f18c9063e3e6818f0a3e31920c7c16508ce0ebc3a487410a8e15047ac813f0a9e1b4437f85c909b646240c7454f8e9215043a0854f0b4a017c1b6874b09ba0edc4e5d05b13d91f3640a846702ca0ebc2c1855b0f9e21b47d581731f0e40a409f8fc910de404c61d88bf0a42150463489cb18bd16964b6846702ca0ebc90d8165075e017ca67846706da072c2ce81cd0e921d042a081450b4a1bfc42f87cd0db227f22d2c05f299e1504386852326ce480c4f387331342007c2d280150a8215d4802858502b20fcc8f049e780be150429189a1072216224e6c13f14de299c4e5c4992a0a52124e3c49b154d271624c95072909250e0b9855b28a64442483c5d71e7d23de28f92ac91c738d471c487d9d264b7473e48158506017a2a7c021001e0e742a747cd9c52387c1918e228f37001c8bc44e7828a0c04914419f89263bc4930405f80be317402f819f197e0594233921b075d067e3cd846702ca0ebc0b9888f0fba2344968805f0f36059423383af02e61504784919109ce0514293870d0ab615d417c8fef033e14444c690030bca0f2cab08cb906ae01c4abd8a75035e2e920cfc2f900be1e6c0b28467075e05cc2a085270b0a0534845851b19723b84aa584a9197629d40cf8cbc89cf1e6c2a085270e1a20520cfc46702ca0ebc0b992630fb221343eb90130fa602a42a085270e1a20542c284770ab61d243a087370ad6513479d840f074654843e2813f033e139c93740198012) (q (ReplayFast.packedGroup 6 0x23fe7428caf18ca1cfc47f418399e23a142b6855b0e7232bc0b9812918920dfc05c8fb51042208c09f84f10f8a3e1c7d58231246224a42128cd88253156c37a837b062245dc380912711ae3e1c0c140ed8112247c291837b01da04a42b286ed1d723fd2094c0ed0f9e21b47d5881f1f0e145c291837b01d60dc46dd8ed5029a33dc63594e70da24ab42b18c611b2604a2011c9790686008a076c7cf10ee20ac1bd8dbb0a1e03b41c2443da97202e2011c6f502fe15dc3a380230aca4be421e8ede923f09dc61248ff828a0bf405ccfb506fe13ec27590b281130dec05c808922da1cec0d181af123e338410888ff06a2367467f8559196e278c2c148ff8172022448f873b042245b40d7855d0b1a068c00285270dea405c7a9859d0292038c1ab8cff01fa32dc37cc2cb0b050b46a518f2e811302e437c808911fd026e7fa86ed0aca15dc0bf87470efa1d9c3b183451e5a196487640898eaa483c67980891fea04fc75b40899fea1bb42b2852306f63ae4011c74702fe0d0c9a685770aca05fc3a3854d1fea4be402586ed0a460d0c73691bb028e479479694a3202216bc044860500461cc404d82d116f523fe14280b90df233cc47f8ce10a46235667f85830f9e124c4368f87103e3eac77146f9a2421be20bdc7410a4615943768ff525f243643b3839d05c605ea37ccfe32b9a02e437c870d06ee101c29188d514161f3c28b886d1f0e207c7d585831b2615162a28c6a9b27364c6584a0b8e1a017c3c2858319e219dc6328ce3195e11f439e8a0a91ab3364630908719551be6386840706ee23542c186f90f9e21b47d5881f1f0e145c37a85231962347613b8c2a8df323fc66f85830f9e21dc415886d1f563e1c43588170dea03f48ff8cab17ee3fb46d683110df2308246accd90b0633c437a852311fe1c3432288d5104647fc6578ce317f205cc23e853d062227247a8925b098e36aa46acf87103e3eac46a926108fa3472771d3b70da2235632288d50eb93b3e23780049963124c322858111ab405485a83a311a930e66248c39185531261828bf89873313c3228385104e42ac9ce8c48817319ac05c49678e8a3fd43768523255a533c0998c392022177c39546698cd2259a3bec57702fe1d1c658417ba99e017c38691751f0a1df429185771ee21cac9569001062a05ecada40b9850a02e248dd05d12363fea766d08718d93ade2aa87cf10da3e1c75b4eb9a55a04cc6dd4155827e1b4489f40b98172055467985550f9e21b47c38eb7027e05141188c6c9d6f3fb465b4eaf85fa31b20aac0eb02a937f6118813f21063fb44c2415591f6148c1bb870d1c1214ac34b86f522ee1cac7fd861e817302e413b8c2c81db0be47b940b986f636ec28680ed000a05540ab8371017203ac0bf874d1bfa564c01183b987723f5455c4ead86b632ca755ccfb0b06414466e456b8ad64712748c54320313a2e1ae8bb0977705b40b98bba9d0b0d6c657418390323eac0c14e83892a122466b482d99c242a4542466397ee38d453c4331905a3fb20c1c1830662075c1a9418382e61cfc1ad81831fd9194e73686ef0ace46ec3318ecf0ca640443038730981b01bc6064e7fa35620820c1c13f030539be1ad8a729cdb1d1c38582a70d21398e3aa8d889caf3bac5be40c18946446a05dc0bb0182395689591c09c9b12742458c5f2456318a71cc6770cf629ec251954e9c6b0c1403781d29c530d6c62d4e2382fe0dc491f4e2184ba39da70fc823070138765d181a3035e32b47f891a51955278e4f18cea9c2f171430f4e15829a33da707c34116f936ee0bf83712ac5366e2b38d9b069e1d9a44bc0a9112e3b32333cf87103236ea32bc6670cad1ba6374938a8c7b508c31e41a986ee06a4947800502f906a61bb840701f2143c0d44dd38a0614146e94dfd9bfa3ffa706d0eb0caa416a1bac37503e538263c187810a1e5542701d1751bfb0dd428791549bd30dd40bf83389bcf00ecaad80c49bb3081c5f44dd38efe152c0d247b38f66200c1154dc38d3600147e94dbf868229426ddcfab066136d6a128cd89b5b05cc0c2873d06510b2e39e8173070220841658822923f06bc48f4d9b8cd2427a076c0ed1fad366614e8d97a5860ca2497c483125d365625e95bc9b271b449db4331866255dc81442178eaa085c0b447798ab61de24dcc9b92475363e07c92a11dcd362e0b994649b1345740b44d81a16a459a6bec0f91e0d29be1c290e114dd142e1b984b10d364e7c28591d49aeb12741ca8c3b1ac935c624e814e9adb064c0da829e9ad717dc86584fb2769359628e807120fd358e27b918e9ac33fdc7604d5f86da41aa3f2c47f0fc934ae979935c9a4f063c2c14d25860248b268fc30f272a559c9b14d11a5fa13322fdc645092e17ea684c13f116d33e629f8cdb8a8e1d9a660c19f0b0532563aa8c91998205a23ddc1870f760432623c30f0a550b4e2a9873d05a530be1ad8706982b155491b4c0380be42da4fec0712319237638194de8f27554c194418391ba0bca072c05f236902e605c841b03060394a774775a2ba3072384c2ff0709054e1ab8153031517ce0a890888be3432c27d94de8bdf121ca93407f828601fa299c0b921dd0b16286915482a705acab1406d86120e1441290131096208c7d58f870ab61cf445286d31fda48e43ae81430282028432081530dae) (ReplayFast.packedGroup 6 0x33c1de83d30bbe1cc417c838503a62084411807110a61634665848b08c1120604e86f51ea604fc2c190510902198c1398c2089031bd47a981470292464409f837101e246fc0bf8ffb2b9e1202078c1cd01e112061b89155029a247c1c281d31f66208403884eb1f7645a4665409d813a156c8c8855d02fe298c2c188f1028a0bf421e8357090229e48d2864514f653d407c88d122aa3b540b1882b0a1a23dc28d91ff11161b8c53b8a450fea1822240ca63028a15740bf85270aee3b8471c8a770a36058c06780f914f6120c1df846482c715748aa8ed5029a23dc0b186d1140e1f22232c73908ca549c42a87c70b1a058c27d9196813b156c8c8817f0dea3d4c0a481470b0623c44ee91bf0a1e44ac04e8a79234a29ec3fa80bc813b08d41b888f102fe106c04e80bb14a10b16251841706e203e4162846e804b00944b7855d2b9a12046729057025232946c28d77028a0bf42e141298aba44e4257905719ca156c2c0813f028a4d6c6438c8d19260e8c09445818aba415c2c08eaf02be33943e48f8710591206ae68481194a051417e83852402208c0388f871aee061c77080a91b091206ae684810b06156c0768ce08b8702a42e14481ab9a3b842118eaf09023abc0e9858180e23352240c14512fe25f464f8d71190d00962ae919102fe1bd47a98149028e00941e5cce520ae02f4501850f077316744ee4129815201c428d8fa6804b25bc8c8817f2b9a15dc37a8f53027e15742938cff137a160c2ad8e3501da3004670831111f6179439894f90c0e1b3c31b40238aba428c1b8919102fe573429385771ea623dc95781330672363c17087511dfa40442ef83cb0bce17aa003c089000e008c012860f11fe29f4377875523963fd409f81491d0a32bc21e89a11fea04fc97c852305f2312481785830702234c41294ff1876404c6668071093a2362012c023000e0224012896b06f606f41dc8129196a05cc2bf90b1027e08c466f41298a461554068848106b615fc4ed8129027e0c141188bf68903260c4c38985131232ac383823106ae05240a3817c87732a0c73788ef11e61c1a0c1c2fd028a10f2012c0230306001a011c02300490346760901b23ae21b41d1813f1f5655e42714025800e0224068802506f606f44db8a831b76053424082ad99ee31aa0b3c06f060a059a012c08906f6001c06883711b76053401281cd19ee25b4078d40512a10096044800701a20dec0de8dbb029a0ee49d180f9000a033c1b8928f01e2148c0bf912b004a120467b873918c6145c3e784890b0221ac4368853103e3eac6088db7045e1b442db92ad0a82158c19c8c61055a4c04361944c89034e8c07c8005019e03d407885550a461bd40bd908304623a0c86392da87734e8c07c80050a4623c467b8a630dea05ec52840d186f606f453e89a513420ee4632814505fa034421e835712f63b2407880cf029a44ac71a92010f7a2fe40338ccd0c320ed494a443b8a461caa1dcc37b037a1bd44d089a50a4630940bdc371274603c407a94592b81001e044837b0876001c0bd83b925f20e8c3768523150a406c65b848119c10ee61bd817b19e50aa64b38d9a800f10ec04480070552148c54283b902e642c467f8ce109021b4449593d1027e144c82e8cd4890315547fe8ffb027e33542408fec877310ec0038cb6855310ec679800781120aa41bd81bd0aaa1c342918fe3080e160c1dc92f7246e21b47c3800702e63fb4931950d027e0be49528e4b06a60d4412382730dea08c4717873109c64bb45fb82031ba1001e7f185830aaa48dc43b882b10da3e1c3868407000a261465a81a901da0e14003800919560bf46fe8c5a87731c3420380051fc6160c1bb852314e62a0c4788173129206a445f8a7907721e12154c0891fc60dec0de8caf0cd60d44386837700be1e1494782a904be238a335c5230dea26840d486130292522a21dc43b00474be47fa804b004625e41bd94cf003244ac6dd443b81125734335843b12de125405485550a463b048eb886d027e3e1c40f8fab24c614e429d84310746138c368875b19fd25beae68a8488771554ae6852302fe15dc1bd81bd138233fc54289bd19c21f3c47d856310d621b42f288530b1a25bc34493a319d6033c2448461228a0ef421d8cd492df160ca8682f905fa3dcc636466bab9a33ca31bc8fb0ac63bf4aba46138ab2160c53e80ed19e110ee30984b70875179638790111dfa44f22c6c539081a27bc2a642e18c6e3bfc2f28510859741e43a88efd2022534a155c3b509c503b605482ab05c1022604480ed042219ac0d781a30e7645b429381930b1a160c1658cb519d2337c669835b257a26a2165c0fd0ab638741ad82ca8aff0d6c2aa873f0afe3fb248fc2f9214d03b604480ed123d183e3e7886d1f0e15547fa813f1fda148c37689e306f6183c4d585170aaa440a307c9851fea4be4025813f0a4611343768577029a143c89588b705f20c143988bf10c0e183c8bf841b22dd25ae3e7886d1f0e15544b5814505fa062c803816b13f125ae62d896f12d630bc63549f986f60d5c7148e152ac5247e48f939b04ee306a4f1c54302d652ea48fc91f030524a67fa92f900961bb42b2831122ee568c396870f0e1627e42e291cf22fd247e7fa813f1d0a10f448f8c4891a71cfc66c917f0ab21cc44698fec923f0a2461241838306)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e8c90d8b8e87a7160c291870d0aea418c45883d3126a3f521e9c71306e6148c386857520c6155402f85170f9e21b47c3881f1f5632c44f19593175215d42918563299218da1decbad077a0f2e63293ab195d0ef66788bad02c705b438685750a46418c4d0858302a222c47ea869b0cee3194671888f05fa422c3e984e90a36214c6668ffb1b69050e0b1800702860cc41be83a5a1ba33fa1becf9f0aaa148c3e7886d11aa3e1c67083a51f710cc61de8bb30b06155437a85230f9e21b47c389e310ee20ac7d5881f0a2e4c9c65891ff16de45dc387870b127224d431b8ba88287001c0b1837d06621c3437a852302860636a3690d4828703f40b685550a2e05443e790d5117e44c4436835706b2160c4c189871f0e207c7d587850d3632c47dc818d195a050c0a080d286630aa499387cf10ee20ac19891ff17fd0cc6188833085531c3437a85230a2e1f3c2c1886d10ee3e1c40f8fab10563ee465891ff027e3ff42708bf713920aa21bec37d077b2ecc37a85230a2e1f3c4368f87103e3eac1de8cb10b050ef63e7886d1f0e15545d18ba9074a3fb21becbb30e1a0dcc3898523264e418c37a938b0e9a0ef4188837c877b1c341b987130a464c9c83186f527161d34198837d8b06155429185170f9e21b443b8f87103e3eac41589e3196247fcac9863716e90cc6291870d0dea1cc4458869b0d261c4c831938b1392467c8d982a9002a007c26e815907a616920b1c00702c601aa154c5430a820dccac9810882c70dec0dc8163284e394c1bc8e4f068230920b1c16319e2069e37a85230ab632bc1ac8fe51efa229c3f08c49027e3ff427182f90cce467c79341638e1a1bd429189a11162042433b869b11f6272466c8277187104269c580899b8622c2035c0071759004e0a88cf6800f0dec044800700264e442b086ed1fea4be4025802500d6339482b911514061cb42ce85cf02120d3c14584fe80d700947fa92f900960e8c09f837b02c61bb4482939108ee1584293857700d6052c78782f9013644543958701034e0aa4198835b298d0cc6655916500d10aa62c182a919c2156444b8331019e0d5c76a42a988ee31d468d80a91e762f8469184a91a29069e54281299cde531a04dc6ed11f60aa2035c025013601aa084cff525f2012c37689050ac24e442938109222a1cac396870f1dee0c4427f944a81373fd497c804b027e1bb448293910a4e0dec04e91150e561cb4387870b05f23bdc18884ff0e6e1d142e785af01720d6c4c2406b82c6009404d806a82134be47fa86ed11f619a422187650ec6441c3a290111ee5026e7fa92f900960e8c09f837b02c61bb4482939108ee149c04d809d222a1cac39682f91dee0c4427f837d0e8a173c411901122ca27c204dcff5028e4be402581630dda24149c8852706ae26f404d809d8eaa19a40b4409ba22a1cac396850f1dee152c8e0406b950a39bc7fa92f9009604fc376939114e6160c21e91e705f219ec3968a7b09464452012cff5120a0044a67809a8027022400380130212058c0128a8319fe157482b8ce5196a0d6c39f809d0aba415c672806a804b058c67f9191196a0d6c012818318d5009637a8f53028e05241ad8025136e160c8df91e70cee19ec2388ce88213001c044801302c6042409481a687731b4479d412982520ef413c8c1a8253156c65b81730252157482b913919ca1bd47a9937f2b4204fc0a491150e5a0be46068fee834f058c00981a70b0641441de83cb18b605141dc43cb995608c409f83b8877b0d6ca928e1e877338d45f882731835069e0d38cb72a4a208c02a8c6c834f1bd47a9813f1c6a30b41398c008213001c0b185270112069c08483b880d71bd403543b999ca156c542873914e639bca92952314f229ec0b988d70ad6074e2789126834f001c0b18089150a29cc73786f882c71c341bb852b2ac21bd48bb869721722402084c4af01f2485489941078ab6008e07685828027004c01140bd84f205a204ecc6b19be4f540a282fd0152069a011c0231506027466f8c6b0152041a04ecc6b1dc20bf49ea9200804746442ae817f0dea3d4c0a481470796464437a8f53028e052409f937f004600967a9813f26fe2a0c66f85830152125c71a87bb1e762ffc03393d519d245fc7d64023875a05fc54189b70b06334c9ea91bf13ba12743dd912b013e53c2009c0250046004a035c55d0a4e280c0d985dd0e5a1c04a4140238a4e33942ae9057227211dc2579191004601ac1bd809d0da236dc46788d10f8220ac2ae913908ee339405e80cf04f2431c08440bd86e24554287838505f20c1417e861517d502762ae905719ca149c50181b30e5a09fc18a406b8aba05fc2bb8a6314f229dc53d88ef11e6051417e851b081e0efc21e835702c6033c8a2846510aa215c33e867f1f0e281c809888f030e1b6c36a815f02e205bc055806a8047157482b8ce502fe149c37a80bd1ea6405c2878149028e0ee2009c025013a160c8288481002604fc0a2935b1ea6318472683a3075a1b4462f8db700e2146c46788430f820f8c08583bd077e033c7838c628027009404e858320a2120439c855b002631844cb8999132a308417e8d71045e229466486d10045004e71a83710ab6004c36888a505fa2fac1398c10802723ec8c8855d02fe149c2bb8f5311ee3feca67801302663b542f28f0b0596) (ReplayFast.packedGroup 6 0x26cc211814311923b8423b8cd1029e28fc1398c28827b0dc40bf855d0a3e15c43a681f10a9a15ac20d912b2382051c09e4253831a050c07e837b00f9058e7dd95228287050c0038163150104f6152813c83e34ac42294163963206320a1c163028606320b1c16307a606341bd825329660ef409f81f1000e337453f8cfc84a706342ae851f000e0dec763837d0ab207c46348c291efa3d540a28cb3034f0d5c164416387a6001c540818d000e160c1ac855b02c6232425881a708ca33f20d3c43d17c9058e1ac85830666063428582530ab606340038cdd08fa103c0b18c291046069a1e9c0070aee2a02199c359031a001c0f883d3196501e682e8ffb1e820bb4a548079066514ce17185328aef1cbc0c644538e9a0dcc5458f650665094e0038ce681630dcc19084bd08463a1c1aa822f017e2a2c7398def0a9221d40468453100e094c3d68e67006202c22b5c1490b4514ce1728f528a1b250c274c47f0771136e07c868f095e4a8a240c0a9092e15641c2882310523e1c4278f69030d0b26a628eeb053a4abc0b582c888cb156caa694af1f4110f65ea91a517b5074e39c856d0ab65494a9188d703a61f121e9d5250fc23f92074c4bd0aba105c5ee80e9030214cc76e8f428797156c7c38fab1dca3e221dec6fb26fe52cc0a4856120e226e48f243a5874646321bec00719b90d660038cfa866314e4447432b86ee4b8a154c4db108d089600389b083e3001c5d8418d831a1f3c43b882b000e30a40d3d1ff04e62ff20cbc5030a1e278cab1418d800e33ba0c4c6ed1fea159432887470cb21d8a0b1c645103e3eac2178159a8624eda0a1c37b1eb904261ab843c803f05340b04007803e001c1bd807ba58a43a4464401f800e007c03d81430212155497c839d1fea04fc29186ed0c061594328837b0372056406894cf0cb241dc3a39325114d050e084855525f20e7429186ed0c0615943288ff506f606e40ac80d1299e3c3c957865905f241dc56187370e8e174c1bc9325028627645d0415986f64e3487b92188287394471682bd1c75042697c839d0a461bb430185650ca23fd41bd81b9175a042406894cf255e509c32c907715861d1c2e983791ca238b471d82bd18c904261bd81b925f20e747fa869f12524e3487b8c4927f60de472082e31c9101ee003801f00f604240688ff525f2012c09f94d5028643742864143976a15fc5c782fd1db62e8c1ab8e56821303447fa8bad19e6509c09f843d05fa3192068d2f9073a3fd437685650a461c3487191b70e8253f42ee872b0ece18bc7c980d10d22533c2d740d186563e1203dc10901a201ec0a18ff5027e437460083052509050e0a18fa916dd050e7fa813f028e0524291844d0aca1554377932706ae4c943a38343237624d45b7915b2946145c18287df116e01d40a68ba7079a2df432a901080f701ec7fa813f21aa0d7428b818904fa2a1203dc523089a01ec5da85831fea04fc2bf831125f20e8c0a48523089a15942aa86ef126a2e8c32985170f9e46ec8bf8ba910da18fc3988493103e1c04a34922e80f70c447fa814925f2159429186ef06ae4c943a38343237652a4a518653202e45fc9b1832f066a0b6c7a1807b03e20892084c0d1175a509c7fa813f199e33ca068c7411fea412c1718f7480d71b44795401f800e050c00f806b01a20ef4965852a81a30ef43868841079501ae0358bad0aaa03945c78bb3176a36cc36880d080d701ac084876f07790426291806b02da04242aa85830ad61c3402f8159032e48dc24f950d06ae21c417c8785215619dc35685ed0e621b8c378870d05fa1194240415982da2a0c53181510a2e1f42084c06b19e20f2c0b18cf280d72eb42aa8a350b062e3c17e950c803f001c0a1806b003e042486e876f0aed042600f86f517660346291876f175a15543e78939126e24cc49a8a3510da1c1c0688f87264a2ea44f18ffb15721a245d383a313fa2eaa00fc109031a155400f858119fd007e37a8523264e1c3483185a50c060f4c00a801f02b223a434591b52ac215041ab84e1027e229a0c6ccf30dea148c993870d20c6169430189a107a504261bd81bb176a1bd429193270e1a283483185a522ee180c043806109d20f4a035c007028601ac08481a7031a0e9438685550e9a22c434d8a83235a33a20d3c10906fa0aa419882f9034d0cc608486f50a461c341548731034e0cc430c8305128d0cc6386852321aa15540b6835706b24e9c6548151117e2304a168784834f155450885832a1a29ca084ccf10dea26842bb81a70e1a042447d861319b101ae003833100d5169629186f10c161caa2c6c15105fa3dfa1dec56b077916060b685550dea148c7cf87cf10da3e1c0c5813f21aa13841ab939928b230b20a1c285028515de2c08c49284e05b4ac685768b0345dc380857799e233cc39c87b881cb1a3407244e9838e52f449843d3a0061e3a156c379264a3a4a0a1c143000e0ab41e984e90ad715ac86e815119ee32922b5cf9f0a1b054467b8c6c89d31f3c43b882b00aa2e3a1e9cbad077b05441de8d8d192e0d748f743bd98ca509cabd42ad8286001c1de83d3055a12060a890d519ee515a156c48102a20ab2240c5830e1a148c28b81510f9e33dc4368f87103e3eac7dc8d93027e318447d913f0dc611964b6808887a70ef45d983d308c911c68438b9a88cb)) (q (ReplayFast.packedGroup 6 0x4134242885882af008c1848823104a54944259013151e16ac67081570da23d4c7fd813f24e634520abc0230612281c8b5813f209a417468a414381521432078c06906f63d74011806902ca1474184817f064a1ce44a295710da20d5c9bf8f53073a04fc0a3814902ae136c0a1854701e205fc01191bf238205348959361046a3be43e4809f0795055e011851d061225143688f530292051c09f937f073a1ce4ab883570e0615b40bf81af09763fec45e827902ae29ec4788a77077e47040a69361154a14d43e341578292051c0bf80f1183e308c8e08071090a055c945432580d2005413c8c2c85df31d4a0b8ba0857f008c28e816d286a0d74368959d1fcd07c61b884da817b02f4034416580460c2438b837b063201a413c83551d0d026622d87fc802b0264034837b1eba15747a4851f2042137c46484c508da00140a780150b3a00340418a0327fa09fc13c86bf05da376204cc02300d2017c28f90210aba1c5c1bd8f5d01320d4418c8a0e81d3008c2ae851f28dd01a6034858280f306cca06406980d201e4074816503e2008c184956f1efa33845f38d8b035e2b1a0f8c16500460c242ae851f1a3234bc0f88481151907c601181af2a962ef48fb8d1282cb008c18488c908ee157428f8d951dc24b5c0b2956f28de35da0b2ca8d1a4234bc6ba8d1281d3008c07482bf02ca55bca0b8bb5035e2a120b2c2bf064a008c184932521262e8a074c023119211dc28f8d951dc24b5c074956f2a4a33ac41e8a851aca3352074c1f1196d01a62c1802300d20c2407481651b160e14412884b202602c42fa8cdf19a641747fd813f21f505960748079196903a6011830900d201e4537838510465494655802306120e1441280b10bea208ca92822500f2316c0748ca880d305940d78a83004601e40b281af061201a45394165804601e41778023061201e4193816500d35494034416580460c242ae851f174605b40a88f7f154a26144c48357027e05941544327804608941939417171d0c9e1128c5a864b06bc53942ef996a505c5d940e980460c24211905d075a3fec09f82ef0aa20bb41928e8111023992058c84b248e52bc38f407980f202c42c1832701d2008c28f855d0612120466f432781d2160c15fc55b01da33840f8c0230e06156c184838511be208c4128fab109653d435093b481d3160c07480231dc20c2492b88bb19a504f6a2f839481d3160c011851f25ae3b8446484770aba0c241c28821104a3eeca2f8cd522fa332a058c37b00f203f40da80230e2e07c409e81b480f308dc541837b00f208dc0da82bf0b06232425485710a3e15740bf80e905a202c42ae851f00460c2428e8327128a1b447a9901703660ccc7508e9f0c8a17d4550433386820b8c4a58e8e8163008c38b85a10162089475a85f514cd0afe2c1837b004601e44648237036a03a42b8851f0aba05fc16884770612147411282bf064e25143688f53027e0c946df8ea10ed609cc4a5432799c21914750834114c10afe5358a69109229c2074c0230a3e3b8496b82bf157e2aec5638aab061203a215fc5830a3e008c96b8ee1119211dc18483850aba147c41088251f76517c556917d154503a60748394846f04b4464407980461c5c1bd8079036a04f40f840b1844a29b43228a6881130b6ca664079835e02c403c8d1d06e61d3428581430a9205ac002855b0046157428f83090a3a0afc0a88aa5027e3d4c0b286d10dd603c4389874d1fa602242d78701046e3afc94342bf835e09dc5be40e98aba147c241945e80f30d6425e84d70046160c3a6855d0a3e1c5c38983730a1601e430d80e9057e334c1f28bff04e605a215fc55b02da0dcc1ac8023061214740a88aa5027e3d4c36886eb01e21c4c3a68fd3011216bc380947b0c7e4a1a074c02317562e9c2fa84831c1e3a5a058c023057e05b405880e919be3fa463540e980461c5c1bd83190612008c2c1816d0e2e408c0a88c61154a04fc7a985a727e502c615f80b118d605140a880230a3a0c247d940b18a3e1574011871709560f0c3a680e906f6160c1848319256205b42ae802306f6408c0a88c63154a04fc82e80b10906317a15fc1af057e2eca192c3090bee530c8ff42bf835e2e3c112c02306121b643bc81450a76281c55288b522d5074e37d92c50aba147c2b8874120e23f7c6b3834d0cde46a4796819d0f0106361bb82a8829f0ddc34692a901e638220a1c55d0ae21534210833905ae0cd2011c023029e074c0a1800719ba33f4659855901523ab40b982be8047008c0a1818d0a3e3d5c07e800706f6113411281b484a7232437d907108864dfa112c9b10655074e011818d03a61d540038cfd1b12001c5d892451d1654420e9c0230e8e063428f8d670e260dcc90481f30d361a4c11283ae8047001c67d80230ab6001c129814f028606344d989af19ba33f465980a90e723ab40b995232472250c0e988171f7610dc2088413064a0c9c89386470d8a3cc41154023800e06340a1814f04a6157466e8023196602a45e5894309d2339a16cc47f1e75008e2ad802319b9094e1bd8007031a094c0a781f1028633f41998eaa83e305fc2ae85710e9a048c0f8854d0c7610846f482d785ae0b647a943598dfa4b0209ec37102fe15743a690972b2604f20a7c007029e160c199c27918510b2613c8354829f001c1bd818d135e) (ReplayFast.packedGroup 6 0xbbe00a8c64857f0d0c1b994a9219a1ba438989a50b063094765827328e652248dd945517f23d847a6940084a718f48dd4233a8922eb210bc015184908460bf89dc83a7005467941a7836618720c1c67b0bdd04a600a837b037203c2084c563299503de1bd8309287103a676992d481c71c0c45d40b1835e08ca032c4c30e410056011830901c60df415f81831746060c2ae851f002a02c4a59813f0976038c1be86fb09ba0e8c0a38149120a03a47fd8b7900460c244c28cab14e6125c8b291bf104622d43e48383258e35ac1ab814d17e2019431c40e981c6008c18480b1002a52cc0a4813f0df6241407b8a030b3a04240c180230976038c1be8703061203a207bc183004612ec071837d0e060c2493280e9995222ec53940e380460c2400a80b106f6038c09480e91efa2ed2074c0150306038c1bd80b10252008c28e8309296604fc5df93991ebd038e0c1802309760c2405880152966052409f86fb042e241428f855d01ee03a46708559034e2de40d790170ce2167423b80e306ae0e0c41188251f0e517c7f68d14834f005410b80b101ee03a46708183150a008c1848d8b196d03a600a8217016203dc37d8ffb24ca12ec0118309150a03a466a418381624e3400a4109835e0424071415780e212448d3815e8253094c1de40f784a6074a058c0b101ee0dec2ae89b881ef03dc05884790a3e15740118b79061212ec286812902ae0df462d4129802a11e405880f700460c242ae8b790a3e001c1bd831918c2298c0548df1275e472207bc0b10aba0dec4dc802305fe02c423c855d16f212ec0a280f7034e1c0c094802303060d5c1be81450a3a0bfc28f855d09020e1445c8821104605346c78fbb1f0e360468b41a781ee008c25d855d01622de417f8015120a147c0d38481042223c419542118a3e157401182ff090215640a28a8f1fda3e1c4118708834f051401182ff08f20054482800706f6338418c84d681ef15740588b79002a11e401182ff000e0dec18c915d0192431c6f840b180460c240588211034e03dc1be82bf172103de10b80b101ee08440d38453002a157400382ef1da61042229c0230612001c5bb85f51efa31ba208c0230612001c3ca8e8c85df0bbc0114211804603dc05883090a1a08443b7870306fa104445d903b14ca212c0d1839518e1084605880150a3e08440d78f5718d9084610b8479016203dc0118309002a147c2ae800706f611940ab8ed3063237c474685f518fe02a45334157991a120453840f78162008c1848217002a147c2ae837b01ee2e6c15f8c9f1eae43a42c240f78162085c011830908f2439400a890501ee0cac25540f7842e02c423c821119023224232848314da02a43a940b180460c2428f855d01ee12ec058922306fa069c5db815701d209f451b41a780460c2400a8755000e0dec0b4834509b102c601184bb01ee05141848479002a147c2ae84e90162269c7ab40b1804612ec07b8145061211e4670855901621f5c0d3907d031605b45df40b18a3a404c05890d10bea2f3a0d3c02308f233842ac8145061200543aa851f0aba209422981a702d113a601180150a3e15741bd81b50ce23d5c23b8ce10ab212045218aad02da517c7ca40f7802a147c07b81af220112161a2816881ef008c25d830908f2147c2ae80f709d20df4286848515121204686448580460c2425d80f70a1a03a4242450d9cc6005207bc023061211e400a851f0e82359c50186d101ed13a60118309002a1d5428f855d19c215642408aad0bea02c43eb907d02d2457454744df8bea3a3226bce25299e0caa25dc2170b0511e67708478882331bc2088c868957327c2088c7281d312740744479800e0dec18c80230612108c10b80150a3e15742c28477097611e43a08d9b0da2001c769802306f63a3407b8e8717da0d3c0fa8e87070a091c4128e691102160c87f8c5e81ef008c28e80f722d622e223cc02308f212ac85044bb992a0052255c0b10b0617d466a44798822316c011870301ee4ed4a388582842f008c184801506f63d74884837b002a085c7ae935f08f212165398411150911e600a875508f21bec9b4816888f30dec00a82170a3e15747ae935f2042415c2328478890742444844479800e0dec18c8df1015233842088caa88cb147c2ae8043018a006438a44539da2008a21ec6f3139110e62d889f6886f0dec51f442182361b7a20dc6a52651104e100952e8823419c01142db8e9a37a20f1c2db03c50f4e01589ca878710b44fa43af8e9e1b3a0efc24b03bd0df6ab78022805b00b44814339a15e008a199c87b0045001e38b8006864f1464ae54325893a238216cc945004506ae21c876481e303c40114015802a4b120b2cbd31772050c5ec4157976e0f945b840f18e2e0dec18c83091c7d02f60768ba88107024c8e44069a0ba0bb47fd4015817a059400a8069004603c4041815708ca55bc5d14157804632dca0b8bb48107008c28e8309035e055c4a286d11ea6051c0a480230e7255c41ab84db061214744a286d126fe0e74ab7855b14e632b44c291bf010632ac05482d88107136c6568f53027e008c25d8ffb19524f4c23c84851ba205ac041805b0355055e011830902ae0dfc1ab84db064a338465b8a85028633aa192c0230612055c1bf835709b614742ae8cb72a4a246c45a883d0f922a146758cd500e2))) (q (q (ReplayFast.packedGroup 6 0x1c00a8cbf000e03ac07b8133027e05147fa8c7a826705b40c98007198a15847d793910fce26e40da84b10b0632e425e8cbd197615647c69461031503de07585270ae205b40c980070ab61ce462e898d132255ec44783570cbe1f4c3ee855d1eba08bc78888d10b0644d46db875d019e1b4432288f709c24dfc65d813303020edc16583ad0bca0b84457827081d7001c62e80f7000e05140cb8cc3198a157428f851d27b24ecc9f78f5f01d6329a07bc00718ba408c66140eb8da20d5c95794c4817b3c3ca898ff525f21bb41898f851e66493204dc007197101e60768d0280474ddca914019817a008c00c8c65017a008c00c8c250696051404d80791c4d026e3e6834b1d0e0a1c18d40198eaa05a400c80f7171d00663aa816906960514713801900f3544c012d2f90dda3c3c7c2804b0b9e4dc492640198eaa05a41a5851f08320514713879b00322fec2b09255146a00948e48fd9175100965d8851f0ac240847708baf00f22e9a011c225017a03ac0038c1d0046059418c802502ca0c6439d8145000e29d4003899106324e4423b82f90ac215c404d92f90dda32ec1d180a902ae3cec65c944f197905960b28f0f1d0e065e1818ec682cb065c1a28145000e04a410b81eb068a0594191823d1ce9085e0038e8903d70c0c7878cc2832f0d1400a8561000e0d5c0cb873b22262de42c18ca70e7e330c65c851d060607aa0cbc34504e6001c094817314ea2fcc180806f09ce156465d8ee1010e371a0a9c13f227d02f60a980bd04ea30920bdc3911c9d05967128f851cf503ee8a5902a817b05ecae98b8f02f6574c5d9817b2ba62ed405e8bfb146902f62ad8233017a2e240768b831dc22ad45c08217170902f65fd855d028a149c0cb8ee1289e02f419e8e2700321e6c8e480fb1bea384c07f8dcd007a0a1c04040bd8aba513c770855b017a05920cbcbfb028a0afc19e819700e201bc1438b72857f0afc55a8ba31a4e2ea215fc583174e085c5d5423397f615746729057090611941478b8126b21d4a0bdc0bf02f62e7c5d08b9d0e061ce42ad851d0aba147c5fd8a330466415c5cd80ed172e3fec1d6905d0da204fc50386c711ae17b48be84a1173108ce5fd8a330a3e2e742ad8b9500e208cc5cd80ed1aea2e5c96b8b9884672fec519851f204208cc5cb417b817e05ec5d942338906119487c417b817e05ac5d8415382a603ac011817b044b001c62e4217877e085a0bdc17b00d9085e24e81450cf6085c27d902b0f8e1f244298f870662117a10bc739232e1dc429c903511ad05ee00a855d000e05ec10b82250b0608cc5bc8a748467001c1198a911a62068c699825388fa2122119c0070466068c53a4233800e32f4003900f19750896003926514e9085e003916d14e905ee00a855b000e085c0bd858301da32ea0bdc015042e001c60e822504660d440bd891b194d05ee0038cb901fa01c412986d102f63d4a129c145000e24ac65342339dc20b140038cb9028a001c65e807101fa19ec0bf855d0a4e15c41198eff0bc6176c3998273062908ce71590911ba908962c1821781fa1ce42ad855d028a001c672913920ae11dc257848308ca074c05481871b7a1f7403888d11a660ee43ad41d3800e32ea0cbce2702f742446e6416b8db2051450388b50f9249ea0a9c00718ba001c00a8cc3118e331203cc57107aa17d403c8e9e8253001c65340f7869606c472740eb800e32fa05fc1b1258901b60038cc48047001c5d24015800e331a009c3092135001e003802306121f52003c21700460c243ea8015000e008ca0b8013175a0df467989a1134a0caa009c00702e60054011837b002633c411989a51342267c4d1855b044a0ddc63282790b06063403685950b321bf453e80eb1c121a6c67180f7029a13ccab1853d0a86152466c80bf0cae1dea07bc377002a008c1bd8aa502d604fcab185050a1e03c6a5384e080270df40e9400782f603dc00380f10026104462d40138026054c5d140f18046147400a837b045e0d141b9915d1dd64aaca5481b90a9203c437482530b360e7c00289391b8611d40a8881a800f03dc0bd80230a3a0054003837b195e0dcc8ae81291dd606e40a88181057e22e417741298e820054117834506e645749558335295224fc2a481290dd2094a07bc17b00461474184801506f60ce4199886f109603dc65a89850c2e3b6c62d835708a6065c0dc829f1745065e01183091db60d5c199886d1f0e155400a837b05b2065c3bf44538da21bac37e872120be370c38093be81ef0ccc437884b004608bc42083730e9a140c38090610da203dc1a08335066621b47c3855513c503de003837b002a25340dc80f700450ce61bd8caf129a08ca16cc01506f615042a583392ac505ae011854302d6152c2c78aa482f7008c28e830902f60b64199886f1096114c65b93550c222e8c368815318b60d34748802306120ccc437884b0a3a1844368801506f6159419c956306ae3b6a19cc023061214140a68d0909c1054e199886d1f0e15540118309002a0dec9198339028a05340a94453868a45749c6812885b3008c00a8cf3195e45749118bac82f7008c18487d500461474184801506f633c467989a5134232bc119822505b236ec63286d10a0a09dc0de817a88231d041a6904a84670dec0dc8232877b25242c142538e261d1c1178ecb04a5) (ReplayFast.packedGroup 6 0x10fc2024165844e3a843b4816480eb01d4031832f824e393a114c42b08523a846ef8e9482b71aec74f4075844e37d4031807515ee373401380fd02b5089e03188c903b704b4727415b864208bc73b808d044e3ca4056406380c6056c57b8f4903b507ae7108e1283b7076c031827f010d076e0ad80c91bea2bdc03180751b9a07ac8869057097e150c74d81db020a3a8435986bb1d4633b42028a250b96116c3398e1304ce18d20f5c15b15ee018c0f58ea10d7a23220f5cdcd02b603246fa806303b63a6c35f827f06be10b474a8f191bb1056e13c806281d310ac2168e9b014f0fd474a40a38496081a031c0750642018c5ae8b4b144e2bdc24b8e9b09a20f540748ae902b60fd41fe8e951d3e16cc0f5824104a2092c73b8df51cd6028c05381fb1ce20994751862d045a08164028f1d075107ae5ae8ae90bee2d7c5a58ea102ca10b435087650dde37d4751941904ca2f5c735415b95d237340ad8251049637d473580ff03f2075670981a184c639c20adc0751d4219740b240e980c609cc57b406380c63e8c0f540638aba056c6e680e90a4a018c1288df5049639ac01882411cee023413980750642161413a83f507fa089c74a8e9f100a16fc3f7930703aa08140d0415b80c6092c73582511bea090473b807502b64aac13482610451056e074852500c609446fa824b1cd600c41208e77011a01d41908585044e201440387ef0f5a0f4c0f28e9f1c260fcc1318e951ce207e40e840e980c609446fa824b1cd6090473b8273010e37340748aeb142a056c07f8e9b1c26279c16ec26304533a8c38c8e7081d33734735820703f217046fd8e70811328540388ae480c709cc03a83211d420df473b80e907aa0eb46e68063049239ac04492ab04d209841148ea31ce2201402981f92841022603a827306fa03a41ea83ad1b9a018c1248e6b0a4a39dc75083211b4e161411488050fde13e410381f904060fb47388e8704c209942f08941065e07cc28887270d964a72031ce771d420c846fa8257011a009c0318805100e3c743d683c303ca3a547098f330aba4e34133832f05ba02221d6c3d500ea0c841d6803b2ab203121d6ce771d4237d412b808d00c6201478e83c31d2a4c1446440e986fa39dc750827300ea0c8413a8229100a201c3f787ad01d10186393806086fb08bc03a435f94462b9c0398b3e83b710ac0ed433f9d4239dc31581f5044608641098e9f04ae39c41f485d71e7e384a0f2c08b01fe02b20adc15b03b7041451140e9810e37340748e6b0b7613e4015820303aa068674382b3062903a61248f271bea3a540468027085a02d2048c0911c2500a60148f79211a542a070c37f0eee208203ac0e901c22c5c0ed8e4f036209e413f80c91bea2bc403a8e1304d609741318ea31cee39c40d080871b9a1c647358f1903c906860d08e93019237d40d89057097e150474d90d3067e37340828a1f06b628ba19fc11300823a542148af280eb0cfc0438dcd01fe01d219fd057097e3ba42a08e9b21a6040450f8a15145e2894182835b0e7e116c4bb4075944201d450a42cb80be434a158c1f917d1038607480e1162d076e0d78e4e81c3160c72781b101c2068407c826304d600140ed4217a9a22cf20edce9304b61e04ab082cb00be1d040f5827303b6085c571831d03ed038672781b11c26064c15880e11d26096e58793a116190386134825b04c23a8c73b8e71011e015c19f80e10cf62c7a19fc62d0f650ac61bb8ed51c12097c34d800505961664158887d16190ce62a1854106ee464c3bf415b892e123c51040e981d2056c7ae8b16866744dc077868f10fe14fc28090e686372c8459c93d916790ab62a090e6842f10dc18e8e8682b70a0c074c15b042e0adc074831b05590cc65968b29164655c429d83d685df2b3456f8adb05de0d6c39f83092afd0c6e074856113720c6c191d0e304d246da18dc5611da63a7c177831b164e505c5b1431b86362ca42fa8b228637505c58d42ef95b22b6c2fa8ad081d315844dc8acf05de15847ef86ed165e2cdc0748b3885df0de499b8e92842f056c10b8b1705de2b2c2b0831b289e2c7c58681510ac21f8c0bc873f26ee41148cd835f1226245c50d8b110f8e13ac3f0957d00e220649088afe863715843f18b1f161a466c2c18a1b12762c52177c21705dd0c065b1867b16ad0bbe5658151163e2c348428b1a85c3099473842d98e462c841af8b3c85970aa40e681cb10fa246215fca1f01ae2cca10bd38102b72b2c10b8b17163a160c5898b0d02a2191475082bf0aae36946d3817924c214f44628f11268e06541ab80cf02b60b2c2a0854b0e963cbcad485cd0b963a7c7358e950bee17d448542cb8f021a6c58a415b82b62d5a0f5c59703d63a8215fc70d0a4e34aa15cc55729e908ce10a8e70842f085c58e8b130aae2c7ca7a88c515964ddc58642178b062c743228b1283d72be48f58168832f09940fb416596c2516c5a54157800e15642ad8d4282674a648b0845081f701c428d8c3b202603ea090c1211c9d03de0038bf281d7127465c4019803203ac07b8c110266309205ec33f017904ce0038c1d02da05a444787dd0aba147c4688db70da24dfc957910f249a4ad415c40f7800e30740a8816d0326314c60c8169028a223c3e987d70aba2fec788901314c244d48158c4d289e3102075c2750032)) (q (ReplayFast.packedGroup 6 0x10620eacdcd043a3a6c03a8df5020a07ac0ea8e6a81971aec2e08dfb26c605947388e770e323a8c7f982890e6901d610e8e9b1b9a39ac015802d04a2032407e81111c26014403a83d5044e3a7c103840500ee011c2e5879d01963b1443180951d46106c73b42279c263a6c01680630d763fcc7518f0508b62d242498b5480eb00b412880c9043a3a6c6e6806300ea2cfc2498b430d760a5c1038ae4843b3734735802b005a06fc6fa821d075a3a542df82dc843b00b435e80630af2076c26841d580564c8c1e941bf824a094406440e99e4e3a5421483db167d031e579847b15e9025e0e88e94805b025c74d802d1bea3a842158b12816f04647274097805a37d475080630af2025c09583fb1d3e02dc7358219260a3a54216808707aa117a05bc0630af2025c1fd8e9f005a37d475080b707aa03a41fa845f1d2902de2bc83fb1d3e04ac23b837d0d3e1ae475180b703ea021a05bc5d50c4e06fc2d880672b024a6c98595390fd61fcc2898e950f2e21947b68041223a192c2ff886f1d4a30ec36983e30732218204bc1db012e00b46fa8dcd004e3a8406383d5016e384c07f88e7144610b474a83f31d3e07540fa82091e323ccc743823b05ce0b3c0f28e771c4e39f43d3812f0f0d075601395310f3e1ea40f240b79b9a02dc74f81d5040206820eac0c707aa3a8405b8e9f0b62018c2bc84211d460f5c44188630baa1a8431381d5099a116434141d584f209fc5f440c7805a37d475080630af20d7c26840b7812e37340168df51d42018c10d86bf044e0fcc74a842d144601bc5734097805a37d46e68ea100c6025c1af81db044d025e0168df51d420f5405b84111d29024635a821c805b3a840318091024a044408e8e9b1c2637340168243049223f473b8e9f0b621a9c1ef8e991ce2083c78c8e95080a109c59f40919d42018c2bc80c9047e092473b8e6b03aa0fa401d833f018a379c04b80911d36031c2408e9f03f60b8422e44819d36018c97683f11d2a11bc2138b490912288a063ca15092a2b9a048c0c70121075606482491cd608fc73b85791b9a00b474d813509f21fac22b81d50192092473584f90fd6115c79a823f1cee10847518003034111762da8e9b1c263a8c352845b0c5a3b5c44c888708ba07d4aac445d8baa1ff43008e7107aa084caad44138132384a063c3fb1d3e07ec85e8e70812300ec08e93e11cee16ec31583fb1d3e02441ea83f51d2a10fc0e88ea30fe621941eb409187f63a7c01d811d27c239dc1be86b91d461754048810f010a384c02e8f3f1ce1024601d811d27c239dc109828b1ce2031c79f809087f71afc1fe837c823f00ec08f933a82cb05941fbc49513390fae2be8ab284c307e412c8e70826b39ac6e68da703ea081c0fc82030d7e39c474384cd09a2098c2f083fb12820f24288872708ba4a74132826102690f5e350931883ab4c7c709402d9cd637346d3802d1d2a011c0ea81f5040e07e41018ebd0b8a0fdc1f58e711d0e17844a08f450e4e1874a09828504f24d420eac0470b76373401584f90fe21fcc3d1879710ca0f5c0ea85c51d3e0f7c35384130c0239c42ea847883ab37348cc83d500ee014402981d487af03f424a849f27c20f5c326402d9cd616ec6e683db084e00b42d4883703f2224c738955708f3099475140ad815a125405a43ad9cd637d46e680270b960f541d681051d360b741f985b51d3d0eb66fa81eb1cd6009c05687ab0f4e1fbc3d0845707a63a7c1d68e1304c6217c73843ad8d764d8c73b8e6b1bea54c478d81f9075911a6046862b1c4e19340178f22875b0b8475140b79cd6373401383d500c615e405b8e9b07e63a7c10383d30fe21eb40f28e1308423a8c350929a816f39ac2dd8dcd004e369c082842b075a02dc75187ab0fde3aec0fa820703f2065c2e286b71136176c73889410e4e3c02232c5cd0496378a22fc3c3106e224c2dc80630af210dc21c808b1d461084709445388a607ec0d044538c5a3d3c0e8443f884209947098e7103f616443f581d0886f00cc78f83a6883b092c0f58dcd07460f5474d840508321aec10d95890b7a4f9c9d686ef1d490b760f580630af20b7474f83d30fd61fc422b87ad03ca384c210825d1d464c6c73b42dd8d7a07ac03185791b4e17049b18e7705ba02b43d587ef261a07d40fc82031ce23a1c7ad85e112821c9c92842dd81fa03fc2668e1308d20b7220cc10508524c3a208ce6b1b9a00cc21683c30b5220e40fc87af1ce207941f6c2631c25045e08b808487bb0f641d3421d8bb608747ce43d78c5639da0b2c165092612321dcc26b1c250eb605b8f212aad0df609584d086bf1a7c6e680630af20d7c74d86bf0d723a7c751837d08b2132407e8291052e046c709808b075a3a547938dd8875b16c4216958e86fb189c74f85d51b9a018c1be8e951e4e39ac10384f91cb61faa1bec6270baa16c4013842d07ba54544eb882f106e47d4431889311121a0432486010bfa1c0c2a982090da649221afc10508560d7c1428aa086bf10ac082869f004e0f7c1ed8e9f1d2a1adc7938ea31cd6189c2dd89c283d7023404581ea844f15e42688e9b020a10ac0b2cab309322a8203ac3df07b63a7c75e8e9480c7089c031807505222bda03ac07500c6049474d811d0222089c5a58da716ba123c23e8b4116a6451c29f85470a9210740b282511be6) (q (ReplayFast.packedGroup 6 0x2ba065c5d51b9a108c223844b1d363a54aa086a50b6622146a8407580123a7c001809708ca3734125802d0846083c12a8f191bea3a54aa081eb0b664c3c07f83ec8013000c04b84651b9a17341258ea3005a108c47e821b182e37d40f08f1903d6009c0248e951c4e0e5c0048e77038618b403a8e710bb2014c06187f7264207f474381df059e3a9473e85bd0195030e0e18397100620c43c5822d1e7204bc1908ea5112a39f203ac0970006092c2e6821b23d1002604b80030496173410d81e1001223f46fa8c170d7611946e6802d0846097412c82450472384c73885670e8e42fc06187672a8a077c1ea8e8703fa01d20adc5b50846111c2258e9b1d2a00e41ee40c78b7e00e40fc805307b654ac98940c381fe04046e68e9b1c9e088c1fe90ac816b014408180de812f39ac001802d0846025c74f85b503aa39dc05a8e7103f6030c6fa811f24b24c1a061c423088e112c0638e9a816b000c05a8dcd1d4618b40e0802d0846056c22382630076047422e80c2816b00b421183d30fe21eb441b811f1aa202d20eace6b012e3a7c2da80031d4600b412e8e1304b239c40fd93150fee1fb40e89307016b3a542258df4812f39ac0e080031d4600b421186bb016a39dc316809703ea075473881f703f237340f4815b9bea07ac0ad41e9823a0a6c721838904e1075600185c10d763a8c016842304c637ec70983d51e3620144038f1d0f5a047c6fa844b1d2a00e42df83a6812f39dc7518be9044608546e68e710e324c846fa87f708961fb404b40b5800639ac751802d0846097470981d504b239c402b95551bea07ac01880b50f561e9c3d881e51d2a110c74d845b0202037a0f2cf1d0755075673581c104ba384c7518dcd005607546fa81e50f561fe41308be9262a08ca0eac00304ba384c028802d088e112c12c8e9b1d2a39c408183db086907060018ea3005a108c12882411bea39dc0f5862d02b7565408f40b39d2a0e5c7508ea31d3e3a94211932f1ce202cc02b8e431c25043e0ff8e87065a0b3c0878e268167070435085d50c4e4c4c0f787f710d220ec369864880b3015c313842326261fdc0598e9500b211143518e9a816720c41d54059888a09742098e9a80073a8c750802d0846016474f8439111a224422b8f1d000602cc6e6815b1ce2075473b8f1b2636384c0468df50492390a0eac219184e08ec2e885d317d23a9474a81ff1e723a1c1968e2682b7096473b8f1b07d902ce0018ea3005a108c21c88930f5a224478e888d1e6a354474a80b3081639c2059c02d0846083c12c8f191cee09246fa808d004e02d2001cea3005a108c21c888d08ae3cd473580b31cee3c6c70982631ce207ec001411f80623d1a059c02d084610e444887ef1cd60f4c6e6888d1e6a096473881fb2b024c546fa8e13047e390a02ccea11d4600b4211805911fa171c10d8df5023e37346138e77011a4c6c40387ad016a02cc01980fd1d2a0fe4043411f91fa37d4751802d0846009c08f821b0b8e189c12c823b1ce2078460b8be91e3207042ec804903fa3a547138e87072e16e417482cf1d4a043e73e80cb9e721b1490e40599d423a8c01684231cd6032c6e680591bea00c4087811fab2e39da08bd2930169043e0168ea31d42032c6e680591bea088c12c8e7104ba384c06e8e9b025603a202cc2231cd616ec211811d022e39dc02c8e131e3620243cb955701d23a6a02cc5bb00b2043c08f83d507f23a6c74a9557007220cc1d341179cd616ec313842304ba09647098e710bb2045c74d86a32aae116c72d888c822f047411180e987fa021a065ce6b0b763a8c01580e91bea032c738826304b2384c73b933903c903a62dd8ea3005a045c73b80e90b76108c1318e131e3620144048f1d0f2e555c74d844507563a5208bc5bb04b203a673880cb83f23d2a063c95f1d2902b602c811681230ff40484075804e022ca988725015d018e02981e8805b00b403a8465015a03a474d815b07aa39ac0168075019637d40f58063018e2bcc0ea83c9092a124c74a8a1707662be408a8ec510fd02b60748e9b02b60f54735802d00ea032c6fa803103d6018c12080ad1cee1eac3d387ef10c6075474a92ed1d3e16d498381fb1ce20994751841b07d907562df8429086d056e0168075019637d40318ddf04523a5459f849907b2056c5a640e99cd601d409580e9142e39ac074807500c615e401686bd06fa0fd474a83ef07f63a7c09584cd08ee032c6fa81eb0c7e2be457981d50cee1aac6b088a883ab165c75181d508ea54ec29f8547019a19ba0eac25d08a639da074c07500c615e401686bd06fa0fd474a83fb1d3e16d41ea80cb1bea00c40f582411cee10fc75184531c26081478d40cb84a2391203ac02d1b9a01d412580991bea032c74d810501d20f5420e8e951e32086c1078e9f0e9239c2065c02d00ea173412586bd27ce19bc31881d503b6032a0ead04b221d032e01686bd00ea173412580630af24f9c40a80372a7a01d401685cd04964f9c40a80371d3e018c2bc8af915f617dc7278be904f606f201bc7550436153cac4846703c23c641ea82b30e2e1bbc0248e951d4a00dc71340998b9a092c7628ea30486011412a88fd037e39dc6fb81f5041e3a7c74d862d1c2639c4352809880eb373401680631cd6087474d80751bea07ac0ea8e9f01960f541d68e950b7e) (ReplayFast.packedGroup 6 0x18ac13a8dcd0006001c6058c09148e02a460a849f180e21dc74d87c3010a042c4838e9e80c709d400180070536291c11d80a101fe39dc709880f04d63a8a02bce71000200ec6fa8ea11cd62fa412b95810fd63cd412e806300ae384a031c25f26263a8a01fc00104f22fa2000c03b1bea39c475080630166022c6e680c1065e02b47508df50116373401f8e87012a07fc11d8e9f1cee02440468e9b0856393c9968807022606dc709819302020002060cea11ce200ec6fa808b1b9a07dc19780ac811707f40138e871c9e02b407e812d02323a6c709842b01160374751825f254e39da059c063007637d47388ea10182373419780b31ce2043c74f81ff1d0e0354147830f149503066fa8ea1040207f474f8e870d7e1adc74d8ea301ba384c7278391023206f2031c03b1bea39c475080c100c639c405981171b9a0cbc059811d1ce1045e0e382011d3e1afc35b85c71d3623d4751905901ba099c70940c1807637d47388ea10182018e08b8063065e3732031c1f9040239ac74f80631d46393c09681191d3603747094117807637d47388ea1022a373406a8117023e3a7c0ff812582f63a1a090c79b0101047e2e3940300c6188c6138e9b1d460fe473b86a30f123a5208bc11701a904560fe8114818300ec6fa8ea1050a02cc73880c11b9a04760878e9f03fe04560568e86821f09e49a240c18006001c10081fd1d3e3a1c35f8e9b020a393c1c88a9b153e2a5c28a90fd10f502ce7388e6b03ee07e40fd8dcd1d3e1afc35b8e9b1d4603747098115015b393c1c881bc81230fec042c03f01220ff42678085015a4f7204acde3268a174439640598a823c52022c70d269e46d201dc0c1008a02cc1408ea104be3a8c7388095047e3c0c0649225007609747358dcd1c2607e402c40b3847e048414d4045808a0444092811d1d4239c473b8e131d36373403a828d056239ac47e8f191d3e16c410086a72a82219a03ac003000e527a022c0c101aa09d473880c9008a39ac03a8e4317d207e46e64045884639c475088fd008a4d2478c8e9f03c23a542d8893d021e16546e680b303d207fc74340759ce239ac5f481f703f60e2474f807504e103060608e71050a092478c8e9511fa3a7c75080c9244a108c087893d0d82373425b955a818303041478be9022f05ec0fb40c184f2000c0038c1c815f12744cd40a78f42226204bc6e31ee1018e2e3889a80c3030428092d68073009c03b40378bc21ca4030403387aa132a016c5bb261213e2004c3d50775000e00180330d6618bc0048465049617346e6866d006e3a7c016820105c100b600180330d66002412585cd0c5e19b401b8e9f08ca37340168423007237d40f5802704ca39c4029806308863a6c08283df015e1c9403b4063805a108c00180330012092c2328dcd0d661734317866d006e3a7c13281e51ce100de2ed8036807311946e68423089623f412a8e951d3e083c6a88e71105e175c7004009800600cc359802d0846369c735800903ea065c0188dcd04ca39c40fd8e9f0b82141c39a92e107aa0ffc1fc87271d2a14440e080390b7e0e9c73b88390f5e018c08f8df480c700ec08e8dfe806339ac0fc82e0801339ac0198003005a108c0048dcd00c6070473b80971bea00c408f87ab0fde3aec0e885b51d2a3a7c11183f90e69025e1328e711cd61104128811d04d6384c04b8e9f0bae056ca9481ec812f18bc35985c10bb6088c99e86b10a0e4e04237869c80c700cc001802d0846110c2238e951bea097c73b811f24b20742004ce6b000600cc0168423001239c404b8e9b038239dc0538df5023e1eac3fc8062814f014c015842308963a542df83db074e20e43d2807702060ee204bce6b006600b42118443088e3a546fa85bf038239dc08f9259261900ce001802d08463a8408b8e9f0b62043c6fa8097025e07d40e18dcd04ca39c40ff8e8700663a6c22886a70ba6309ca0484691ced00ce00181c31b9a04bc0fa802d1d42045c74f810f1bea108c095826b04be384c73b808b265a201c3d68f470066029c043412f80063a8408b812f1d3d070e08b8e9f001239c401680031d42043c6fa80270846070c709808b01fe02bc3d587f90815070e1358002812f045c74f80031cd6025c0fd82e0812f00b40018ea1022e3a7c08780971be9043e2d8842304be39dc0e1862b03aa39ac022824903c607d49a481dd1e323a9474a839704ca39c42eb810e83c70754735825f1cee18ac21181ef1b9a099473885d70492086478c8e9528163a941328e7104be39dc72182691c26023c0f687f7100620c41168f39064221f40f18e2683df099473881ef1b9e3a6a0f7c423088a079649e8e9483ab099473881fb025f099473885d704be39dc3158f3f0771045e7508003005a1adc2ed80091ce201d46fa81d50a9e04bc001825f1cee02340168423004e045a0eac02d0006002473880751bea3a842118e6b0382566473b41c184be000a097cdcd01220fe42284097884656043f887ad023e280203ac5db0d6e3a8421188fd1cd6097c73b862b012e07d40fc8dcd04d6384c43c880503ca01d474a409791fa39ac12f8e770bb61adc1358e130b221fac27c81d11b9a3a54111807587f2385a004c265000700b42118ea30006025c2328dcd00123a7c03a8e710402032c6fa81eb004e24f49908e950fee110c3d48e9b020a))))) (q (q (q (ReplayFast.packedGroup 6 0x4f2c56540cd892e033208bc11500560c241c24115800e2c344118fab000e49845894029800e2bfc5658915122200a2089c007124e248c583802915b1000e003800282230b1439c800700aa286c57f8b151042209417e867b1f76404c3b88ee109f6413458841038cf62c5206fc25b000e419433b867b1f7a2c5206ec1a3000e1aa458a40c7800e0dec12d80070702208c0638b1280ab001c02a8afe819b19147d58159103e3eac80a402986ba00a2065c6450571031e3228fab057100a6014852f0b19030e2459534816f001c58940b5965a2c8c592870302e902ce0038b1f0612001c8338b0c814f001c5b39067164d028e0038a2f20ce287204cc00706f60bbc16c8f7d0661025618485f500e212741f3405d8e060064580805d1661023e00c8b0e80ef1ce4381906d208d01d60038aca80bb1b643b685572495014e0038a1a80a3001c5098a1906ba4f0a024c007163d011e0038aee8077001c0188b1f000e1ce4001957080630c240038b6d15ba05449dd402d948e0f94548402b800e2c6a013c0071639000e1ae8aca800300dc6e6803b0006097473b802b1d3e009c75180010536098c0888e71018637d2000c0271d460004001825d1cee3734128824b1bea39ac38c81a080570004001825d1cee00ec01b8dcd04c639c40138ea300563a6c0238df50e3239ac12580b7267900ae0138ea30006098c738800104ba39dc01d80371b9a046408d8df505361c641258e6a804f09ac001c0371b9a000c0038e13004e3a6c0168e9f07be00ac751845b0d4a0122015c05104ca097c7388e77040200aa016c0271d3637347098051006e000c00380311d46116c0168a97152a3c14a74402d804e3a6c70980311d46116c000803b006e000c0038277005a32f2018cdcd1c26014401d80370006001c0008053049609dc0188a4680af124c54940538bb61cd431786b11fe653b402e869c804f37347098051007600dc00180070002009c0ed829b0146291a013cdcd0002000c08c8df5004e384c028803b006e001c0298ea303b60a6c5238241049604d473b84231e363ca4a8f4053807600dc6e68003000e0004029829b148e092c01840538e6a18bc25c82771be501460298000809334dc7828d4880570f7c2eb8051000207b42f481130ff637d404c87a31cd600ac03b403b80ea00de141803b04c637340008e1300a600ec12c8e770092373401b80951d3d00de13d803b1b9a369c00085c11eb6015c7358203006d015e13a91e88093373401d827b1c2602cc75180571d3e01440248e9b07be106c0538116809309ec13a8dcd0076384c0598ea300ae3a7c00081191bea009c140804880af014400085c11bf60f5412c8e77011e031c74d845b022e015c05a40c787aa000408c8df52a624cc43ce40b384ca00ea029c10301fe3a6c08c8df4809337347098051000202cc21184431d2a550406e4037806e3a1a01dc2831ce23734000827b00763a7c10080491d46014c709825d1cee030c6fa811104a2032c06440c3840207ac40740538402014c98a81250ff63a6c3d1810307be045a024c26b1b9a08040298e1300923a6c08183df1bb6045a024c001023237d40f58dcd01fe08040298001081617a43fd83d52a821ed422180df08b2131a01dc27b1b9a39c402980010b82033412e8e7704d63a8c316803b1d36011c6fa81eb004e1c64735824b03c23c640248e951c4e10a40618e4f0fee0e4499081fd1d0d011e000811104aa09446fb80c91cd6011c21180c71d2900ee000825d1cee170408c8df50e3239ac12581e10092389c72783910075033600085c104f639c46e68e13023e3a8c08a8e9b025607e40fe811d1cd63a1c7b1824b11fa077c2cf8df31ff23c64066412b88b6040c029800126421fec3d187b5022e037c1ed808f03d63a5473b88351be90456000812503f2047473581151ec6188c12584b91029049600081191bea03fc0f5805326421fec3d187b52a62037c1ea84591c9e04b4267411f8002170413d8735023e3bb413a8ec4823f176c317869d04ea4e04358411d800207e40fe8e6b1d0e092c18795888233111c0df41178002259403b8df500560954735411388460f7c0298001081624f43fd8e950f46112c4b28df4816702cc2cb410f87d62af2085cd53000e2d8a06ed3031aa103561cf83a11d9d03362b38cdb089d02ce68880b30a7e151c06640c18dc206aa059c66f0c663442056c5c92ac902463328e0c80bb0c8c969402d8b82129ca0f9340800300b412c8000805b01740168e771d4200040488478812b082409240918d3e18ac35086a31d3e3a6c2f0826311fa153c7098df507aa0fcc0478e950456022e40083c280bb000402e8ea1042a3a7c01686a108f100b60008091041e02440458ea11cee18ac0008e6b03ea000c109828705260a546e68a5d005a108c7ed40919d4239dc045805d05062fbc0bd82751d0e3c6474a80911d3e08246e68de3012a1744ac58c54812323f43c48df480bb39dc735808b000211e4750800117de05ec743820304c60a046e68e1300ba4e5c78d8e27100a0b04999408b8006001c60e808584ee0352031ca23000e2a4a000c06304f6000203ac003000e490a031c003000e490c00040578f621e7201fca29000e2a6201dc15d1d0d0006000828100e9000601f8001007637d47388ea100ae2fa411d80631cee) (ReplayFast.packedGroup 6 0x2c2c5b38b4702d6232a02ec0610af2017408981df03b901465118a13145e287c50c835d0e06014417f8a2d0ac206b423b80a31f6a0dfc3a3853b0a5a14dc4119447103e1b449bf8fbf0ec502ce03b8b19143500ee58d807700760d1c5fd8a1680770464059806111924b140da84b10982131401d8b3103ca2cdc599912d165d00ee3aa803a823302cc018834302320c6c5674119823615844dc830920ce2b341ae8330806300c459d40b380ee4b140d781b1143e0c240518341142d023e2ae80610a3e23246f8808f1c160bb437e935b1bba497c0ae8dbc80ef038c03b408f91921b4438d937f1ea64744702407980c22c4a03bc0b3198601dc059857900f20d3404740798166307203bc0770166046403c8b3d1aba342c2ac80ed1aae23240a18d4e80f31c0c08c80770166018403c8cc5285623242ae8477194e04740f1807103d6057c59b41eb8aae14742fa92610d8e233c7b38843064d078e2ab8b2f01da34da08ec4770aba50ac257811d00e22c3c0afc0a912860f2c41e87c9064d047659781431a6501e66628079119212fc254811d031e227c599411d966e050c6a44079964201e47a48d048233047c059c0b3005503ae9bf8f53074604fc07594a4816702cc03bc077198601dc0308579023a046402e80191679047e0308cba823b01dc2bc811900324bc459d4119936a01de015807700c204741848118823b12140134077823a001c03b810b28a22d5a03bc11d000e03f4030811f1ada14740f1834100ee2d6ca288b6680ef001c0af88c90aae01dc58384af1609078e0038afd0e72001cab8835715f22bd426d8ac882bf2d3456981f11691047e08e8007090a2d64a28811e823b07a40f1800700c204745a78b6b0d52057a08ec00706120e144108fbb004e04748be8b5083c707a403081e3025e0b220f4c7550909078e0038b6316ce2d345b2851d0aae01dc4b88b0683c3066c1e3958483ab0d0457741c1869a3e8a030c72f00c105d61a689d082c700ac59c415f96d2001c6ac413d96b2001c6a6411f9aaa001c5b240df978e001c56e409d8e1a149c48082e50e6501862af80610a4e16241c7855f00c2149c2c481b5013a037c386855f0a4e4b5c002898d0bba0632088d5cd194d037e030809d0abe149c2c28589036a11dc96b8ce51dc2448400395cd000a149c1a8858302562c5406f86771411037e003870d122606340ba843d15c1027604e80e701bd03ae85d815e81cf15e400c40df961e037c2af80610a4e16240da92d71dc229343be825b01cd037e04e85790032157c03085270b1206d404e8a4d161e0d4458f81111639027606f809d00c1039e50d8b1f070239fc58a40df80c2037c0038a75149a001c0738ca7000e08c437a813f01d5039e00389b481bf0184293855f0b1206d458e80e7163e2c3c0ea834101bd039e526806180c2038e1c792c4814f00641a38a5e80cb1d541a5816880c3157c030806509464b5c2c589730a0235f2032c07d00ca001403080a7000e263419540a780ca0184003857929260062032cb0f00fa232423b851f000a3e2c030855f1dc201945148a2b11ca068c51285f506120efc0738395065628ba032cf8b00c200ac77088c9162211dc28f855f061201943a08d6728de0014492818c80cb3b84588875519220c240538065093a35d409e406586122d540718b5a80c30194030807d00ca047c0b1835106b200140dfc98d0319058e032855f02c606d42c485031081058e0e08064823f019408f80618d36018208fc02b023e0d440b18005000e01940138d6d03c206fc472835903190786184851d03c201c42c1849d070a22ec2fa8d63104907860038ee11621047e0038b1b00ca058c0138d6d004e001c0e0811f15b10706701837504da0b6c16b92b082c7019491e9021232a06d2032c55f03c2019466381e91f16019477081e319863b840f581ed038200fc0b18a9483db160c0f68d75197907b66808d3302c7058c38e41e980ca331c7c580650af207b40f48b3883db3b842bc81e903d72cbc50f8b331aea2cda0f4c9b50031079610b8b3683c72a746ac8d551a9a35d469d40658abe01940f0c4a325ae162c2808d7d036901967c580071dc207844648477027a1ce403281e3061202d600380a720ce02d20f1c00716520c041ad9064827b001c5a38b6b145e2d6c5b38d65061242744224065919211dc77080071f16078401587030a3e001c2af8ee1061204bc2c18065034604f451240658612147400388bb16061b6403241e196ca2da45b68b45145a35d45ac411b95be505c5964055800e286c08880b70236015206fc739000e037c06341df832600a20eec00715a61aa456a41db8056330a0eac047161d01e6003855b00f107460038b0c8387273c003891c83832a1c0038a1c837f28e40038a128357286c0038a7483472a440038a2083432a349ec8a40832f50fc763417d8616330a075c579003201a4075937f074633148148cb901f61f5a0bac5f9107e24ba0b5c3031615056e0b58b9282b34a3c0be41358c8a155c003851d15fe1b649dc850b250e231458a870109ee214c23e943b116104be1a080468257001c5884125800e2bfa08fc00706f635b4509800706f60c240da8d6d070a40c44128ad11876404c04a40cd819a228208ec385023703344114119800e0e1441180cd1625045608a8b0d000e)) (q (ReplayFast.packedGroup 6 0x574819857a80a33264804849b00e221bc61d9013064d00fe193832480630d1c011cc250023038c0088051004603440188051000e018401f92c5035e065c62e81d30ab2330c003851d028a3fac5d2403f80fa00c402880230022147c02f844d1ace001c0df402380620044028803f00c20d440118f910162001c0cb8319119215742608bf500aa330c0ab805d00ca4fcc0038c7b0a3a17ca032c00718ee408c6a1405d800e35548118c7880ab001c5e2815b01bd008e018800714ea0154011805d00c200c40ab80ec80bb01b40184055807e160a028c07b258a00fc008806100a20d3402a405180c24b140d7803f0062055c011806d0b06001c0768a74807f004401f805f216e3d7402880230062001c008803f00be01842b8805d0632065c28f855d1e924d7c0418d391536120c824405d802200fc02f95cd00ba0d42028c0230062001c008803f00be01842b887170a3e15747a48f5d26be020c241809b0632065c003904914e900fe071803f03263d7201fc03f1eba0044018800708da32f4008803108da001c60e834d00a2232423b806102ae0d040328f3b05da4d6c1d18eef10a21f7491c8ca680cb0044018846d000e4d7c00280a911f2053a028c005000e274c0a7403f8062001c0308bc100c2004423681c3000a053a011c023006300fc5fd805100ca00c4068801080cb2c3c018803f00a21584aa5806500223b4c18c803b0b062c4426f8b1a80cb00fc0288561002240fc885405180c20044018803f06a2482458e8b130b06023c5878309026900fe008803f00a200c45c58b1a80a3004401f805100ca2c6c0da8fae80cb448458d405da36a1ae49c84051802200c401f83511f22058a01fc03f00ca286c0188011007e4014030805100ba2c4c02f8b1d15962bfc2c18b0d0aae1cf40bc93b9118a357c1b68b150f0219dc3f2405d80620044601803e80a300fc19e8aee807f286c5878031007e0d3c1a882790ac201440d684770612160c1c288251876404c02e8b15289e0254588405d870a2084565856f03350146018803f06a200441bb8051000a244c971403f83d2286c008803100c2017404c803f06e601dc0f980890cee027459b8b01159e2cec15f8b3327721e6493e409d86e607cc33b807701120c2404e8583019a0e1409e81e11041027656e80cd15b1026605b8b30811f3e4458d4089892e11fc5aa403180624b1203cc33b136900c611b803080ef0dcc9644031871e00c40c981b480bb4824008403180622b2c00883770672374c2c44031806206bc5654031838200c202ac7410ac215c428f90711ace46a43379117033a3cb2028c3770d36445a018c01100aa02742f6852700a201e402e8add159a243c4868a1300622b6424b89e480bb004404e8079163a017438680770a823f8203bc5ed0a4e161423b8b0d13ca160a02ecfe30021015602a805d159e0d1c564405d802240145874055963a01445658b1b00c201542a081170022434c2c1405594360c2428e801100aa160c23690570a6601e40308b11162a01c40758dc705da242202ac061022d01465658061002200fe2ae817680631b947c782e5059a4002016c34718410046962838f002100a639e81730f89008e003811e802300442bc801900461bd4014852700c21574299901703661cb2014c023119214cc9bf83f30e59004658f802d004600a49c884b10a4e1cec2b090e72a9601840088b31159e2cbc0f28b330a36460c42b885d20261fa48cd8b210686425486882f91e1d00460118029005a4e4425885270e76158487380110076000c7d88acb0eee040c2c14011804600a4008817480532c7c587803f005200c40308b1d022a160a01fc031005200b40308b1306f2000c2628f491d4e0ccca334029806204bc0148b1c8063008c016916d00f22c7406e8582805b2c7c5878023005a4e442b087550a4e018401881e9069e494c97c86ed1fea3c3c025813f299e0be488a872b0e1e1c2c12d8ecb23a602e2018c1c1005b2c7c587807d005a0d44018858300aa2c72018ca1b005a0d547a4803b05160c5404380311b8d00ee17e8afe806301bc044402d83aa00b41a9803b0062286a01dc1d500c22c74063858280633d2412d8b1100e23014182828b15c100b639c873f1655008e0168bfb004601dc01680310af2029a016c0230062001c03b8061153635046ad802d0ac2552c69c88c9258a131425881af0216352c5e28f8d10ba1fa48cd8c1d068a341a016c0230062001c6ad80611a8201dc54d8d591192130426284b10216352c8078d38804700c42bc80190382008c464812d2589008e2bc8031003201dc016834714c201840188579003200b41a380c9067601dc9628533036206840478af1004628c2016c031000e01dc0308a9f15262a744648477005a00fc12980cb0c8a2a5446684a92156068c2fa86ae805b23242ae851f097e09fc016403180ee00ec0188a2b16d62c2446492c5098a12c40d7830115b601445fd8b3880a30bf41ae80e0806300c40328031007601dc0308bfb144628bc50c8db9145a155c3818f7920e61db2018c03b00ee0184059805100621d542b0954b11923d74258805d167a05ac242809880bb3d74030870300ba2cc45678b2f166e2ccc0a884fc80bb1d541848485016900c60308077007602cc02880311192147c2ae847709621314260805d19c2) (ReplayFast.packedGroup 6 0x1d1c19a93831a3d00d6527855510b61f2c09f84491559007e8aa8153003d001601a8005069a011a01ac0050692524a018c35d00d900160188007000a2c72018c00501663312002c011000a2c5c002803100f900b656f80071791004e0238c1c800b00141a080470025001600281d1002701e400280b1194d00162a98005005a004c01a800715be3f1494f4035800a004c059802d00ca2f22009c02d00260d6c04d402d805a0014024802d01660014663402d8aa600b405c8013802202cc04e81bd0aa6004c34f851728ea21b47d594f5161e145c9e885b728ea21b47d5886b1b3e154c2b482b302e651e405a80290c520504212864d006a022205cc89d005502760098291017100b601680c70166145c5878a7502e602d4858813f0139031e016871701661cf42a9856900260acc28b93d128ea1b44435886d1f763eaca7a85b7161e262c4c79479016a04fc291823109c232ec29f8643084a00a427884d50ee21b7433b88ad0966218433f8cbc81734414059c2830025019628b947510d63c447f28cc680472f0c0038ad68027004c032801300fa0d1c009802280db208427a8f111f7614bc29693748027004c059806d163902ce0098347185501a640b85170aa615a403a8173016a06141948141038a164a009c01300d2001c0ea8b0c80d3004c0028049005b0d6c2a985172205004e009802d00d2004e00980b30b060d1c57783470a2e1bd405a819f02a6308205acf8128e902ce0098583161e05cc2a985170f9e067c4368cbb1f0e14c2058c3471835029e57c90f51711017657790f516f9004e009802d00d2004e00280130aa6160c02e8347185a028e5f488dd185101765f98cc711ba330a009c51704fa160c0cf827318522944610805d28e9001600980950009026e00383b11595004e0028047000a001c0098b1d068207440038dc11595004e009800506f6026cae683528137001413b8013000e2c747f18553000e286c2c1950d060a09cc5704013800a001c0098b1a805b0d1c19d8c1a800b00141e8802c811f154c4394005802232fc66280050136023c587851728ea21ac78880a3194e204c1ab92671749028e28b947510da3eac7c385530e1a40a47e4878f027e1b442a08cf4811f2c3c04d80690a2e51d44368f87205204fc047409d846232ea002c00501361c3437a843a811f08c428b8cc1197500160028111013501a64da8ca6800b027419083530136023c6628fe3161e1c34203800506ee148c37a801102e61f3c45f886d0f0a3e1c2ed9029027e138c2e2861f00d2028c0e681c705e9028e13b81bd02b1027604d808f05ca13fc394870d06ee03c204dc0131985023e921830d1eea00b203dc071064d01d61cd84d30051004e38b801300ea009c38b801300ea023a009c013012a01ea009c07b0026009a041caa7183d004e03d8013193101ee38b80830e2e00b46628717005a307413b8341002206f46538b0f0aa632644368fab1f921b447c3851502e6062c09f8a75131a24b40d48109197501d6016807b012a01d404cc921053d0256003806480f700b404a801100f62e9204ac02d183a020c1a08ca7193221b47d585531f922e9464c886f202630ec4368f8710d63c4428a8b0f14ea3ee491c892d271244d409f80ff020232ec65e94d90ac6453c65c408f805a331203ec00700f9020e016807d802232fa03dc19318cd00b6016834715dd01a629082aa80cb004458b402d850200b2030d4e3193100b61a3833b005a108c0648c2b0ab2018401185690a2e1f3c435886d1f0e3eac0328a5311da23ac52f817320121cf491c875d085a10943e28d9f1b520e341c38da308d61c6c2e28db080cb02a48eb892d1bc204fc4ab8955070e4aa2030c01100c2145c3e7886d1f56019452e926114a501962ac80ed125a30d2030ca5b1866063c627402d868e30ac2ad802d067600440308a5b14ae294c47688eb14be1f3c804873d10da1b447c38fab1ff6158c91c90290eba295404f813f0c7e1f2c27284a517d20e8c1db8a59061a4634235815d070e391a030c3471856156c016833b0022023c0308c51186e1f3c39e886d1f0e3eac91c902922221d7404f813f0da218fc034856309ca129461f83a313fa312a030c34700c2019403d835706de43545be407b868e0cec03d800500fa07340e592cf12a901961a380610f9e21b47c3833b070e306c80490290da204fc0324061868e00444ad895d01060d1c008895d12b60182047c3471856156c016869f06760acc0088c45188630c464c856902e6402439e886b10da1b5c7c38fab247240a43ae80a502820e3c6cf86290c9a2754044c88d1c62202c16a95531c79020e1b6807d8ac60d1c2ba846b0cb61bf41db84dd09ca140c17181330f061ad46e5407b8d1628149024065a41a3ff2030c14f036d00b61a3833b002200b4615806118aa297461a8c4f19324024436886f1f0e30ec80980690ac640a461e813f138d01861a3833b0022018452d8a5314be21ec804886d10de3e1c61d901300d2158c81489c514a901862ad83470676004401885690a2e127c761886b10da21bc7c38c3b00c2258c4b08c3702e61cf41699239205218fc320809f014202940a080690ac630fca758071074646341f184ef078210543e24061868e00c4761805d90de01a42b18c1f007f1274038884b1876404c01f4055938a))) (q (q (ReplayFast.packedGroup 6 0x940de800b0106037ca1c408380f2051400a8007004a1f3c843886d0b0629d4653849f183a020c6628747068a1bb497c82af0746459465d40838f9e21bc0a28007033217ec368807b99762ae47fd83a3021632e203cc0dd004b002c012805f00f605fcaa3898100f20094005836f0a56017c03d817f0c2e4904614407b801600941b7852b2a8e025c005802500be42dc00580252a8e160c07887cf10da3eac62d8c6b24c2318202cc7cf18b631ac48d80eb18d50096012805922ba1f3c437901300f60514425802500b2002c05e8c2924f61b442b2900c80f7009402c915d00163042012c059002a002c2aa87cf10da21bc425901300f205148438a7318360d2c0128cb3060649ec5e686d127a63fec2908cab1bf20e8c24a916480f3002c13a8c1080b30a0c3e7805900f205fc1b5886b001630ac19e822f19fe160c3668ed5019e03e40c18ce880b30a0c03c817f06d61f3c4368fab1f0e21ac00a800b0aaa15e403d8083028a0664447818723ae42d43ae86d10db61b5429c817102de027c052863f0b06127c320808900b2455476a838a80b3160c42980cf01f20164061846308c226fc4dd8679078902262a085632482431a02cd59f19ae308c02c833d1c45020e03c87cf10d6002c0bf836b0b06304419e822f0d9a3b5406780f9010501ee00a827514a101e600585450f9e21bc809886d1f563e1c005855500f602240508145210e349404b807902122fc2050c07b0112145c00580a3020604540058c5b028204fc39c869f0f9e21b47d58f8710d63eec40b85170aaa05cc49692392222028436894f50b6e03d48ac86270c9a223422b880b265a1e4a07ac0150016322c07a891b1e2503d62aa8c8b117a246c2b18c8f19060e9427240a38112145c0058c5b022202d2044c101002a002c531407b81ea01ec0a290870332475c368809706d61f3c4368f8710d6005400585550af2148c2c18cab227e158c7fd92ad1daa022403c407b81ea1f3c4368fab10de145c005811318ea028c64f892d2222328c24f807b1919044e00581130b061f3c4368fab0196316c630891b01d5044e28b800b0226045605a8c5a822703d400581118f9e21b47d5851718b624b4888815518c103d600a800b01ea1f3c4379013187621b47d5851714ca29b405a911124c21b4453481531236158c4e6407b8ac6404c61d86d11ff601ec643410b893603ea084c3132af21a52081c103210e185c69641038f9e21b47d58f870a2e155463a892d016a48e48888c8d027e306404f86d10ac6246c2728661094a321c1d189fd1925040600a80f5a10e29ca051c7cf10da3eac28b8c75194a24b405a911102aa3232012c0251fe900560518281001615e4003801501be03ce8439233029a36ec653401581460a0400a8007210e0442078d54718d603c448d8c5a81e31f3c1b7852b01d721bc8098c3b10da3e1c6348c5b18be40248148563138900561408015000e5242051c00b0502089200ac281000e00542c180dd210e028c653877519890376005822481471f3c0a2886d1f563e1c2aa8007111e1ce40658539030e53d465d88db013e18fc2b194871979025e8438cb30c2e32d2042c7cf10da3e1c843888f1a51020e636818318c501e6636907d196d00d60028e4e801700d400580050af2021203ac6f5012e1cb49a280ea80db1d0406e4035800e3074005c2830015007e28b855502e61cf449693d10f9e02d4a3c86d110d621b409f80a101a6205c7d5829d0eba19d4194400b8b0609d4005806d003e01d42aa8c1510de404c2f8836f000a2fa41868c1b295205fc4ac95af054a0a9c4a9803480eb002c1e88c28806b1c4c03282350b5e076437e80d10292395200fc06d182a21bc8098c3b10da3eac7c3886b00160f4424f836f03221554615818f0e7a48e481491110eba027c05280a1027e18fc3208141003e308448d85630105007e28b85690aaa01d407e857912c2311448d8563187e53ac03883a3231a0f8c27783c1082a00a2005c58304ea00d400f807904f61f3c43790130016155467e85f1180101e613d801f001615540514035803e00d41468a85003e00d4146800b0aaa0a1c03c40298ab600a2030c55300c103b60088e9e81d7001497340e380223a1a06ac0d5083d00ee003803a81c30c140be40dfaa36065a057c0fd015d025e385809681bb001482540d3800a0bca068c00505ed033600282f0819300141a840c7800a3f0a060c0111fbd02e606b80d28167071c4a740b186da1d8203ec6ff2b3d00d6005807d006a0a4c5424035850200d4562407d801601f41498a5080fb15541408078803f1f3c437901300da09d4059801f04f6155462c85f117d1007e036807d04ea02cc37a836b12d2007c0588be881671554059827b014502ce03e806d0dea0dac00f8be912a602c6291830f000a0dac0bf8065295202c4287901122aa03cc9e340b1875e46cc398401f893e1f3c43b87c310de404c28b806f14924b64067801f1841027613d8be880fb09d403e409b99f617c45ff4089819e03d407c80c322a6133c81b8d0e80fb01b43e7886f2026155403e827b17d217c4614407d98561bd41408c1b0f9e21b47c394792052054c863406d84ea01b203cca8111ba2912036c28114a101963a891f08017001418786ef13fe09ec90f806504ea03040054065800a1bbc67c836702fe) (ReplayFast.packedGroup 6 0x5a45778007183a004c7db937f0da24d6c09f892b0dea06c47cd805f21322dfc8628c1280bb039c577401380263094577800b16fa2bbc02e8c29242e304202ec013184a0166577800b000e30745be90d500b201b461693530e8e188202cc007003e3072009c0131851011e1b68c470161004e0098047183a2fec5284013802601748bd80591f95017602c805d002640145be405d80b201740308b8900b2147c2ae8011258a40842c287b717063f645644061817e004a02ec059258a017438188bb06123f2c60e405d971a06c460e800715f9016602c8047183a30b4381805d0b06315c04e405d983a147c2ae8f4904f6477c60f4059808e307402c828315de306c0238c1d06da05a44ba839d12a2160c15485fb076e308202ccc1d06d23e649eb920b0a3e15742c280110e2252a43a680fd00ee370c03e86fd04be4bfa02ac2c31cc101460b680ea807f421c050402980520fdc0578d6f092235fa01cc6f51ee61cb438790b8806f002c00c402f85ce5332014c16514f900965a88b670c8a2db200fc555003e0be4014401f803e0d942bc800b050206dc01240298052019c28b81511e6e4a7a014c579000a00da00fc28300b2007c67d82810aaa21ec43785831506404c13d809a803f007c0288038803f00e400f802f00aa001464c886d1f0e48e42b4886b0e7a018401f84251b4a00a202ac039003e0164017800b17aa25241418bde8073002c5d1801f8072007c028c059005e014492e8c611292100a028c283077a337201cc051003f001402c802f001615e400f80391c9e0a640db40398af21cf4159800b0aaa145c0a887cf27a2160c435886d10de25247c38fab2026337461082870eba1b5c36989470c82432ca6f870500d1007e14187cf005e32ac00f805502a221bc809800b0af200e413d8947219629ca01cc58301fa43543b782b30aaa001c322898713060d8c40e9387007232a42568cac80ab016465940398f4219144358f11226a054428b886f20261554a9980d901b6015403f8161270e00e202acf1d101a1914249886b1e2244d40a8886f187621b440f816d0aaa103ca99892f01b2036c21780ab00fe1e341d482a10261007e002817b000a01540b68059005e007c4a490b1050615e48798001065e2b0200fd0f30e7a05b42aa8d830a2e40243e780b50da221ac436886f027e034c06888171f0e3eac809829d06524b0c00f85f1181d015602c8cb300aa43549f5828d18350166080803480a302840b680f4806b00d413a8c1a806b00d406680bd006b00d487a800b0af2023c7664035805e00d40b990b1007f002c5d44035806a00fc2bc8005061e00dc1478074806b00d401fd087018500d637a830f0e7a05cc00585170f9e02d4435886d027e205c7c38fab01a60a741948185147a2f8c14680a6805f00bc65a802f00a205b401a80f4805f00d40178c0300d500be01a806b00ba0164028802f210e158c64e8ca102a200fc9fb8c8501ae27aa035c05d00b2014401a90f500f2364202ec05900a200d45c580cc80b301740288035005e0164879809702050166843803500ba01642c1405d80a200d4017852321e605b407e800b123601ac02e84ed0a261f8443691e3032a30541ab80cf0a5635cc8de89e880a302840058051176501767c38fab205205548884051806a00bc2b1800b1236037402e925d00a22e5201fcc15007e21ba02ec00b210e2e7202ac87b10de404c2bc800b02a2432c13d8946806b15e4005802f01fa00d2017c283005e32d4042805d005e29cc43d886f202630ec4368f870ac615540518ca900aa160a051c00b0af241742c1813f10b60a4c4a3408580162e8c017c05d0a2a0214a84886d10de3e1c61d9013005e160c0518cd329424172051c5630aaa015602a8fb8805f021402e85152a1221ac788886d1f563e1c40b817308461cf491c925d201202d401786d3226a05049618329054620443d6951e810b002c0428bb280ab12642fa94850a2a0152042c05d0a2a158c00580a5014621ec92e891b010a4022052c00500ba145438b84230016246c80480b50da204fc052829d01a60c3431186251d3d02960b9887b10da3e1c7d5886b102e1cf46cb4085816a21bc5ca8c3b2026271202ec05d010a025e0058c030af2023e0028e4f006e049c0db408580ba0404659805d020202940478085012e421c65040979236025c2bc849913e5025e05c8aa8810b002c5dd80851935023e02e8101014a33ec540800b177615e448d808f01720be41868513128e542443790132835023e39e80b9011e1cf421180b90a26542405a886b10da04fc40b8f871f56025a05cc42313c2277ca79851702a251e46b480b5226200bc0a080b882030f445c5406ba7a201ac05a408f8da2144c04740f581d6316a02ec27500b903ce317869c81bb145c05a815527a1017661680dd00b903c639c8517011d03ae45987ce80bb002c5bf800b00b9037e61680dda1ea306a066d0f519fd030e0058b8e817b002c5d94035836e00d2052c00b1761028e00584708143002c5d140979b32034a02bc49f00ad02262448d48810707340e380cc80f74b3471e407998da497467f4025800a0e4a00ac2632979002e0058015004a037c03c8579000e03ca00ac08300f200540038025028a1f3c843886f131a264453a8ca7031233140cc86d123ae01ea041c579002a)) (q (ReplayFast.packedGroup 6 0x39740e488050fde0054ac0400f803a01dc05a8de1000a37140078e1101fe06aa007c755017202ec72e80051b8a02cc71b80b51bc238c40078e5f0022108c32788910fde560413794bc802300146e280b51bc200442108e59020a10ac031400f8e32098c7194005816a031c007801b1be201d40028de505820ad46ee81371bd5006e00e8005043e0c52007c00500420074013821f001e02646f68da10035003e01480c7004e087c011801d004201d400280110376007c3648ed9001e0c5a014c027043e00840028029007a0482014c0270046004400e8021037a0224063802a804f007401080c700ea009c04c807a804f00740108011037a008c06380751e824bea011c01d004e0014014821f00460c7a014c01d0042031c03a809900a9009e010809f00a2004405d8223004e1adc2ed80e9010e09ac1ea83ff07f20fc4228806d005201ac237853f0a92069c04784dc805302ec0598030804f02bc01480b3013e02ec111801d004203a404383d507f211444c98027006300dc73c40278022015c035802701f22f4c51d849f006100de0468eb11d52022c99640298166027c05d82230042004405780e9010e0f541fc80291d623acc75483c31e3a39e44028f1b1c3100b601081bc801f0014295800e80470014022401b807a0074040808700b60f34386800f801e0014291802300ee3fd4376804b005a3b541ab856501761d8c3a187450e6e3c3c17c801b000e01a43808fb5163d00b601180770dda3fd400285230096003c0168267251d00b6008901e8047003c0088023203e001400d803b1c8e017418a4023801e0044010897a8037001401b800f8036017400881b900ea018405c8e31001e386c16380230059006e02e809d000a003c4fd95b30089003e008807501423d04007801a814300440dc8075000a0c5402a40618a4601d400286ed0aca4be49578f3300c1027600881b924d201d204dc579001a0062022c3150e5900a623b84510051006e0dc807a801f01741758314801b149c028800f0036003402880450a82017c78486f3013501660088058813702ac0da40598ac24f6a00dc52700b2006c2c24059825a006c784400d801a006e2a08044801b003429389a71e11003600d939312021c34293805925e6171402285410a8e152c7848391036a149c2c28051001a0ddc0919561099609ac22a8ed5014d01669c989010036014400680a12b5a0e247c983770a8206d4784401b9202014404e8044801b039402c801d0036034c006401b803640148b688e5000e23e202cc52701360c3c02c80d38e1a1314a4b913880b33f8c006401b9fc603f438680e5279e0036293800d055a46d2006c6870d0a1acc00686b5036a44ea006cf8b0a4e004448091b905d2025c00d800d03960162029c053003a29d2068cf8b0b05033602e8f32805311dc0358f050051032600e812518b9011e0288046818b03844f640c3803a06d204cc011037900b60088b35167a03c459d40238022001c0138023005a03c456e407b80f6391a044c1390d9204ec76c81a4810700740de4077803a032202bc08300ae01da041c083152e125c2c14083892a124c54c40578132020ca6b80571a7d020e0418089153102662c18d3d29ae020a04ac0071629020e0418d4709162a5a041c49f090e2a52018c01117a2009c69e402b803e01d2013c027275601d2013c1d1012a009c03a82fd00620122013c02706f6026406183570e9a426401540278106009a061c0750a2e054417e923480eb0074061800700e9030e0028c5c817f148c1684013a4f2004a053c0a7002502f671180128123024400940bb849e004a05cc247002502d61268012816708f400940b183ae004a057c279002502b600885cf0dee4dfa052d15d0025011e0528730801f003c02340ab801e0632053c00f017502460078090814b003c80840a3801e0842050c00f20590276007860c8137003c3724097801e3f32047c00f118502160078efc8097052c0258df881070d14009407f8566006203ec5832936331203cc0f715c101dea748d35152d00de01b8b0e80ab391c02a8e3080eb001457f406d8ae613346d7806b80da01ac03a847f091235fa03ac10f00db2adc036848709162ac2036cab7155e127c6bc406b9b0e0fac24a8d7a80d3003c028836080c338c471e82bd1cc10146028801d13190176139801280b3031401a4051800e244a01fc00f0eca02b42b085272ae5008613b8012801f003c00ec2750025005e1178012801f003c010801d002e26440038790806b095c00940318062433a00fc2bb1c61004e02e8c2500b22bbc0038c1d0026007ca898c2b001601a200fcaef000e307400981010a46007c1ce80350dda159401f8005061e2e1c9ca85cf1d22020c2848f2d202100fe5778007183a004c080800b00ba2bb406f803e803f018400992f915de001c60e800b003e304400992f918562bbc005805080d33044028c05116f9007e00f8b7c80c3309402ec01315de15e40308aef000e3074009805d1dc22ad446484771f6e06c45fd81690af20e8c0348019061e46bc37a813f0e5a17b45be855b02da307c0c587d7187601ac07d8a5880d70efc28d83e080d32bbc0038c1d0202004a02ec01315de001c60e91910a4e0044034806b0166011c02e406b91920c3c8d786f5225101a657780130af201869bf86f50032) (q (ReplayFast.packedGroup 6 0x1ffc45487c10002008c02e805b00de161c027820b041a043406781e7039e027c00b803504e200bc05d800e80770c14035402380ba008a015c063005a0012011c0090022008c000805b00de0c142a4854700120e1407188270f7e42ac00b802b021a006c167809f00d1008e064803b015e009c04c401d802200040048023002701d4184805d0039000600480010026016c01980750612009e071822101d9004e00080090066009a000c009009a004c02d803d05f20bec00080c9008e00fc031403d8026016c1ad873f070620844128fbb20261dcc27d84eb02cd004e026835b0e7e0024028838310423eec3b984fb104a404c4bb803d0012301482680950172004a028c2f905fa032401f8063008e0012026d56f00e9009e03a830703ea007604080e30011003e013800e8003000400e404b81e2003a01cc00f000200e2003c001000e003a024c0cb001d011e4f2800e808b227c007402f801e00040174043a4c2003a01ec67b001d00b6322800e804b17e4007401b8d5e003a00cc0010119004e0338071016d00460078497000b023c000c01101a2157c0008019004200b4ade806d00490006002800f00320084000801b0abe12740164005801e006401080b50042003c00c80d92b7a001403280128033008400c80c50011009e34f80f28047008c013402b8056009a01cc69f017d001e34f800680031a7c00040378146009a018c03d004d00be34f93f08053060401340258a4e01d200ac05d0029008e7d780a500a5005602d801901c2037c00a80448033008c0104015819a004400a80b1003215740178038803b0c1402b40198162006402d80bd005100660588080802b00442e9804d0162147c00a8011001602c402d830501c5004600e8010802b4f7ca048ffc8027006c24f848b0111001e00380248017001c030400981060042003c00b000e01d4004809a800f002438b803700be002c0038f8b0a3e160c2af802d0bea00540d98f9325d1001e0038009001615e400986e70dee0064028800b00b2370c0484013800e0024005857901820062003c00b0aba147c0048571000e018c050803101a6004c2c18645008601d404393b9003e233c16885a70fb6278a021c009001615e4003800d011601fc129807a802700dc0098009059500de00480c901aa002a018c00700ae002ca28858300c600240038645010e00dc00594510b06018c2ae851f0012039400f80750b4e4fc4a5186d90bea4ba4018403780c6001c021803700ad010e00580b9001215e407580c70d36006201bc00b28a2041a019c00d00910026010800900a601f2009c09d0015002601080b3011e003c0058009015602cc34f8571092e00cc0318645031e009c0bf855d00860b4401b80550ea21d3c02e8371002600f49fa82df1d1e4dfc05380dd008e036c04240378016157403180a90ab215c49ad8f5307461b442198e07109a4c5c4668757012500ce0059429001e002424b800b00660e8c03b4033815215640058007014a009c0b9907b0fb22134a2684310116103407c80ba801300cc368800f0166002c28f855d09c24dfc0a4800b0a3e157400481b300ba016c06194fa806702cc0078033004e002c01b86fb29664dfc0a480ad001100de0b9806301421cf401b875f119e1f6c931808e806f1a7c03c4033801e1a7c02a805d0a8e016c06180330bf200da019c371007a05fc025800f093a02cc34f805b018601cc6e8803301f2035c04b8dd680270dc400940b38166008e02e805b0186008a059c0b3001501f6962800a802f005c013403781d200da032c0f900c901e6003807c801701e4005800480f3001c03c40e5801a03562bc807e815f0bf4071402d818a00b2032c41701dd010605780f901ce019402080d4809f3d9c42183e68087010c0a48efb0b5a039402740f19096404c6b540c7815e11ca05bc0c7016e02bc03240ef815e11ba019c0fd0065030e07e89ac810703f4041405381fa030a010c02100a503ae077805281d30f54311406588120192073c40100c903961da806481c30fcc03240df87ea019206ec3b300c9036e302806481b30ffc03240b78a520192047c0b700ad0236046800716a10126024808e81af0f3c34c402b802e00aa069c00700ad031e30c8064818b12d403240bd861601d2031cb1d000e018a05dcee700c902e62548064812b025404540b5893a006a044c089000e2d4a059cee100c900be174802e815f0f2403240ab8a4a0192016d54900c9007600e802c814f0074062407d803a01f2050c01d02ad027600e8f5c8133007418a408f803a331a046c01d1a89022e00e8cbc811300746a34087803a3172040c01d063901ee00e8c7c80f3007465f403780e600da03bc6fb26fd01d600e81da80db12749fc4027803a009a035c05d00b501a631f8034807f1bbc028803e80cb04ac00e8cb880c700746624061803a2c3a011c0730045001600e800480b7007403c4057803a32ea002c005056d015600280bc807f001401f4013800a004a025c00500c901160028206807b0014a544035800a00d201bc0051b9100c60028e9c8057001419b4029800a3a1a013c1291619008e0028dcc803f0014750401b800a3a6a00ac0051d3d00460028e4e80030004002c021003a0012007c0af0b05001604c80b5000a02cc6f08e371b8a003c190805301fe384405c8e310176) (ReplayFast.packedGroup 3 0x210016000400480330025000600780630012004c29380010bda0014022800d00220d5c018800700b6009404a800301720102003c011001e018c00085ed0026001c002800d00120c441ab80310a4e46bc37a814702921cc4001850f006d00460078063000a00b42ab956b07010036021835b2781001e00780630026002406482fd070a208c7d5800700920012003c063001a15c40038019003e1d642ae804300721b4401492b6801f004c0049391002a4be2000c00100ea0c240048027070a016c02588248003002400e8011001a00ac00d88ab105600ec1c183571146)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33491 : (runProg 6 (evenMask 217) (s33491,get4 s33491 0) p33491).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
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
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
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
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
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
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h22 h27 h30 h64 h76 h78 h87 h88 h91 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s33491 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3517,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z999,Z4704,Z999,Z999⟩,⟨Z1884,(R (R Z5362 u27 27) u91 91),Z1884,Z1884⟩,⟨Z2651,Z7025,Z2651,Z2651⟩⟩,⟨⟨(R Z188 u76 76),Z3774,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u88 (R u87 Z1235 87) 88),(R (R Z4846 u27 27) u91 91),(R u88 (R u87 Z1235 87) 88),(R u88 (R u87 Z1235 87) 88)⟩,⟨Z2054,Z5621,Z2054,Z2054⟩,⟨Z2808,(R Z7734 u30 30),Z2808,Z2808⟩⟩,⟨⟨Z357,Z4032,Z357,Z357⟩,⟨(R u12 Z1427 12),(R Z5117 u78 78),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u107 Z2228 107),Z5708,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2999⟩,⟨⟨(R u109 Z663 109),Z4468,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R Z5213 u22 22),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5830,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1033 88),(R Z4759 u78 78),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1939,(R (R (R Z5446 u22 22) u27 27) u91 91),Z1939,Z1939⟩,⟨Z2678,(R Z7239 u30 30),Z2678,Z2678⟩⟩,⟨⟨Z249,Z3827,Z249,Z249⟩,⟨(R Z1276 u27 27),Z4868,(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2076,Z5650,Z2076,Z2076⟩,⟨Z2841,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u88 Z393 88),(R Z4172 u78 78),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1466,(R Z5138 u78 78),Z1466,Z1466⟩,⟨(R u107 (R u106 Z2270 106) 107),Z5736,(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,(R Z3075 u64 64)⟩,⟨⟨Z758,(R (R Z4494 u27 27) u91 91),Z758,Z758⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5246,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2512 113),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3656,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1125 88),Z4782,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1979,(R Z5480 u22 22),Z1979,Z1979⟩,⟨Z2736,(R Z7354 u16 16),Z2736,Z2736⟩⟩,⟨⟨Z292,Z3866,Z292,Z292⟩,⟨Z1321,Z4900,Z1321,Z1321⟩,⟨Z2093,(R (R Z5668 u27 27) u91 91),Z2093,Z2093⟩,(R Z2887 u128 128)⟩,⟨⟨(R u12 Z460 12),Z4240,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1550,(R Z5160 u78 78),Z1550,Z1550⟩,⟨(R u109 Z2316 109),Z5765,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4512 u27 27) u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1793 43),Z5269,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2549 113),(R Z6769 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u87 Z1179 87) 88),(R Z4812 u22 22),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z2018,(R (R Z5590 u27 27) u91 91),Z2018,Z2018⟩,⟨Z2776,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R Z326 u23 23),(R (R Z3926 u27 27) u91 91),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1344,(R (R (R Z5076 u27 27) u78 78) u91 91),Z1344,Z1344⟩,⟨(R u106 (R Z2204 u105 105) 106),(R (R Z5686 u27 27) u91 91),(R u106 (R Z2204 u105 105) 106),(R u106 (R Z2204 u105 105) 106)⟩,Z2973⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4357 u22 22),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R (R Z1593 u23 23) u27 27),(R Z5185 u78 78),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u109 Z2358 109),Z5791,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z932,Z4611,Z932,Z932⟩,⟨Z1858,Z5308,Z1858,Z1858⟩,⟨(R u113 Z2605 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3525,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1009,Z4716,Z1009,Z1009⟩,⟨Z1888,Z5377,Z1888,Z1888⟩,⟨Z2664,(R (R Z7035 u64 64) u128 128),Z2664,Z2664⟩⟩,⟨⟨(R Z193 u76 76),Z3799,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u88 Z1239 88),Z4850,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2058,Z5628,Z2058,Z2058⟩,⟨Z2819,(R (R Z7747 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4044,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u12 Z1432 12),(R Z5124 u78 78),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u107 Z2236 107),Z5715,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u43 Z3016 43)⟩,⟨⟨(R Z693 u16 16),(R (R Z4472 u27 27) u91 91),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u88 Z1656 88),(R Z5218 u22 22),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R Z2484 u128 128),Z5848,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z4764 u78 78),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1956,(R (R (R Z5451 u22 22) u27 27) u91 91),Z1956,Z1956⟩,⟨(R u49 Z2687 49),Z7270,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z262,Z3831,Z262,Z262⟩,⟨(R Z1301 u91 91),Z4873,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2080,(R (R Z5654 u27 27) u91 91),Z2080,Z2080⟩,⟨(R Z2861 u64 64),(R (R Z7822 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z397,(R Z4176 u78 78),Z397,Z397⟩,⟨(R Z1491 u30 30),(R Z5145 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2276 107),Z5748,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3098⟩,⟨⟨Z775,(R (R Z4498 u27 27) u91 91),Z775,Z775⟩,⟨(R Z1755 u42 42),(R (R Z5250 u27 27) u91 91),(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨(R u113 Z2516 113),(R (R Z6649 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3671,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1133 88),Z4791,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1986,(R Z5489 u22 22),Z1986,Z1986⟩,⟨Z2755,(R (R Z7362 u16 16) u30 30),Z2755,Z2755⟩⟩,⟨⟨(R Z297 u78 78),Z3875,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1330 u30 30),(R (R Z5058 u22 22) u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2097,(R (R Z5672 u27 27) u91 91),Z2097,Z2097⟩,(R u113 Z2928 113)⟩,⟨⟨(R u106 Z505 106),(R (R Z4268 u27 27) u91 91),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1558,(R Z5165 u78 78),Z1558,Z1558⟩,⟨(R u109 Z2326 109),Z5770,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4540,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1815 107),Z5276,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2553 113),(R Z6851 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3756,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u88 (R u87 Z1183 87) 88),Z4830,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2032,(R (R Z5595 u27 27) u91 91),Z2032,Z2032⟩,⟨Z2780,(R (R Z7452 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨Z333,(R Z3980 u78 78),Z333,Z333⟩,⟨Z1348,(R Z5083 u78 78),Z1348,Z1348⟩,⟨(R u43 Z2212 43),(R (R Z5691 u27 27) u91 91),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2979⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4368 u22 22),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1602,(R Z5190 u78 78),Z1602,Z1602⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5799,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R Z957 u23 23) u27 27),Z4632,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1863,(R (R (R Z5315 u22 22) u27 27) u91 91),Z1863,Z1863⟩,⟨(R u113 Z2617 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3560,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1020 88),Z4732,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u45 Z1898 45),(R (R (R Z5431 u22 22) u27 27) u91 91),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2670,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z221 65),Z3813,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1243 88),Z4859,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2062,Z5636,Z2062,Z2062⟩,⟨Z2827,(R (R Z7768 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u88 Z382 88),(R (R (R Z4141 u27 27) u78 78) u91 91),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1454,(R (R (R Z5129 u27 27) u78 78) u91 91),Z1454,Z1454⟩,⟨(R u107 (R Z2241 u105 105) 107),Z5722,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4476 u27 27) u91 91),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u88 Z1668 88),Z5236,(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨(R u49 Z2495 49),Z5872,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,(R Z4769 u22 22),Z1076,Z1076⟩,⟨Z1965,(R Z5456 u22 22),Z1965,Z1965⟩,⟨(R u113 Z2712 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3854,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1306 u91 91),Z4878,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2084,(R (R Z5659 u27 27) u91 91),Z2084,Z2084⟩,⟨Z2867,(R (R Z7839 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z429,Z4190,Z429,Z429⟩,⟨Z1514,(R Z5149 u78 78),Z1514,Z1514⟩,⟨(R u45 Z2306 45),Z5753,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3102⟩,⟨⟨Z813,(R (R Z4502 u27 27) u91 91),Z813,Z813⟩,⟨Z1770,(R (R Z5255 u27 27) u91 91),Z1770,Z1770⟩,⟨(R u49 Z2523 49),(R (R Z6685 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3679,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1137 88),(R (R (R Z4801 u22 22) u27 27) u91 91),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1992,(R Z5500 u22 22),Z1992,Z1992⟩,⟨Z2762,(R Z7375 u16 16),Z2762,Z2762⟩⟩,⟨⟨Z302,Z3879,Z302,Z302⟩,⟨Z1336,(R Z5064 u78 78),Z1336,Z1336⟩,⟨Z2101,(R (R Z5677 u27 27) u91 91),Z2101,Z2101⟩,Z2946⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R (R (R Z4322 u22 22) u27 27) u91 91),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R Z1568 u78 78),(R Z5171 u78 78),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u45 Z2331 45),Z5779,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z906 u22 22),Z4572,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u107 Z1828 107),Z5287,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2557 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3761,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u87 Z1200 87),Z4837,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2046,Z5601,Z2046,Z2046⟩,⟨Z2784,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4002 u27 27) u91 91),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1355,(R (R Z5091 u22 22) u78 78),Z1355,Z1355⟩,⟨(R u43 Z2217 43),(R (R Z5700 u27 27) u91 91),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u106 Z2986 106)⟩,⟨⟨(R u45 Z627 45),(R (R Z4424 u27 27) u91 91),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u87 Z1612 87),Z5197,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5812,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u87 Z968 87),Z4646,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1873,(R (R Z5352 u27 27) u91 91),Z1873,Z1873⟩,⟨Z2639,(R (R Z7000 u64 64) u128 128),Z2639,Z2639⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3591,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1027 88),(R Z4755 u78 78),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u109 Z1924 109),(R Z5442 u22 22),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2674,(R (R Z7162 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z233 65),Z3821,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1247 88),Z4864,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2066,Z5646,Z2066,Z2066⟩,⟨(R u87 Z2832 87),(R Z7785 u30 30),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u88 Z387 88),(R Z4146 u78 78),(R u88 Z387 88),(R u88 Z387 88)⟩,⟨(R (R Z1462 u76 76) u91 91),(R (R (R Z5134 u27 27) u78 78) u91 91),(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,⟨(R u43 Z2250 43),Z5730,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3061⟩,⟨⟨(R Z748 u16 16),(R (R Z4483 u27 27) u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5240,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2508 113),Z6085,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1093,Z4774,Z1093,Z1093⟩,⟨Z1969,(R Z5463 u22 22),Z1969,Z1969⟩,⟨(R u113 Z2719 113),(R (R Z7344 u16 16) u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z277,Z3861,Z277,Z277⟩,⟨Z1311,Z4885,Z1311,Z1311⟩,⟨Z2088,(R (R Z5663 u27 27) u91 91),Z2088,Z2088⟩,⟨(R u88 Z2876 88),(R (R Z7848 u64 64) u128 128),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4208 u27 27) u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1518,(R Z5154 u78 78),Z1518,Z1518⟩,⟨(R u45 Z2310 45),Z5758,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R Z4508 u27 27) u91 91),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R u106 Z1775 106),Z5264,(R u106 Z1775 106),(R u106 Z1775 106)⟩,⟨(R u49 Z2528 49),Z6725,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3684,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R Z4806 u22 22),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z1996,(R Z5507 u22 22),Z1996,Z1996⟩,⟨Z2771,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z315,Z3883,Z315,Z315⟩,⟨Z1340,(R Z5069 u78 78),Z1340,Z1340⟩,⟨(R u106 Z2195 106),(R (R Z5682 u27 27) u91 91),(R u106 Z2195 106),(R u106 Z2195 106)⟩,Z2959⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z4340 u22 22),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1575,(R Z5176 u78 78),Z1575,Z1575⟩,⟨(R u45 Z2338 45),Z5786,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z924,Z4592,Z924,Z924⟩,⟨Z1849,Z5294,Z1849,Z1849⟩,⟨(R u49 Z2588 49),(R (R Z6900 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3455⟩⟩,⟨⟨⟨Z174,Z3765,Z174,Z174⟩,⟨(R u88 (R u87 Z1231 87) 88),(R (R Z4841 u27 27) u91 91),(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨Z2050,Z5613,Z2050,Z2050⟩,⟨Z2793,(R (R Z7622 u64 64) u128 128),Z2793,Z2793⟩⟩,⟨⟨(R u87 Z346 87),Z4010,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1413,(R (R Z5098 u22 22) u78 78),Z1413,Z1413⟩,⟨(R u43 Z2223 43),(R (R Z5704 u27 27) u91 91),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2990⟩,⟨⟨(R u45 Z634 45),Z4460,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1621 u91 91),Z5205,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨Z2435,Z5818,Z2435,Z2435⟩,Z3248⟩,⟨⟨Z992,Z4694,Z992,Z992⟩,⟨Z1879,(R (R Z5358 u27 27) u91 91),Z1879,Z1879⟩,⟨Z2647,(R (R Z7015 u64 64) u128 128),Z2647,Z2647⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3519,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1003,Z4708,Z1003,Z1003⟩,⟨Z1885,Z5366,Z1885,Z1885⟩,⟨Z2659,(R (R Z7026 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R Z189 u76 76),Z3793,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 (R u87 Z1236 87) 88),(R (R Z4847 u27 27) u91 91),(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,⟨Z2055,Z5622,Z2055,Z2055⟩,⟨(R Z2810 u23 23),(R Z7737 u30 30),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z360,Z4036,Z360,Z360⟩,⟨(R u12 Z1429 12),(R Z5118 u78 78),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u107 Z2229 107),Z5709,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u109 Z664 109),(R (R Z4469 u27 27) u91 91),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z5214 u22 22),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨Z2479,Z5836,Z2479,Z2479⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1034 88),(R Z4760 u78 78),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1943,(R (R (R Z5447 u22 22) u27 27) u91 91),Z1943,Z1943⟩,⟨Z2679,Z7246,Z2679,Z2679⟩⟩,⟨⟨Z251,Z3828,Z251,Z251⟩,⟨(R Z1278 u27 27),Z4869,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2077,Z5651,Z2077,Z2077⟩,⟨Z2843,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z394,(R Z4173 u78 78),Z394,Z394⟩,⟨Z1477,(R Z5139 u78 78),Z1477,Z1477⟩,⟨(R u107 (R u106 Z2271 106) 107),Z5737,(R u107 (R u106 Z2271 106) 107),(R u107 (R u106 Z2271 106) 107)⟩,(R Z3077 u64 64)⟩,⟨⟨Z772,(R (R Z4495 u27 27) u91 91),Z772,Z772⟩,⟨Z1731,(R (R Z5247 u27 27) u91 91),Z1731,Z1731⟩,⟨(R u113 Z2513 113),(R (R Z6565 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3658,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1127,Z4783,Z1127,Z1127⟩,⟨Z1981,(R Z5483 u22 22),Z1981,Z1981⟩,⟨Z2742,(R Z7357 u16 16),Z2742,Z2742⟩⟩,⟨⟨(R Z294 u78 78),Z3868,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1322,Z4901,Z1322,Z1322⟩,⟨Z2094,(R (R Z5669 u27 27) u91 91),Z2094,Z2094⟩,Z2893⟩,⟨⟨(R u12 Z470 12),Z4246,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1552,(R Z5161 u78 78),Z1552,Z1552⟩,⟨(R u109 Z2317 109),Z5766,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4524,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1801 43),Z5272,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2550 113),(R Z6773 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R (R Z4826 u27 27) u91 91),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2020,(R (R Z5591 u27 27) u91 91),Z2020,Z2020⟩,⟨Z2777,(R (R Z7443 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨Z328,Z3962,Z328,Z328⟩,⟨Z1345,(R Z5078 u78 78),Z1345,Z1345⟩,⟨(R u106 (R Z2205 u105 105) 106),(R (R Z5688 u27 27) u91 91),(R u106 (R Z2205 u105 105) 106),(R u106 (R Z2205 u105 105) 106)⟩,(R u106 Z2975 106)⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4359 u22 22),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R (R Z1594 u23 23) u27 27),(R Z5187 u78 78),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5792,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,(R Z3205 u128 128)⟩,⟨⟨Z933,Z4612,Z933,Z933⟩,⟨Z1859,Z5309,Z1859,Z1859⟩,⟨(R u113 Z2612 113),Z6940,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3553,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1014 u24 24),Z4720,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1889,Z5378,Z1889,Z1889⟩,⟨Z2665,(R (R Z7036 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z195 1),Z3800,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1240 88),Z4856,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2059,Z5629,Z2059,Z2059⟩,⟨Z2821,(R (R Z7758 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4048,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u12 Z1433 12),(R Z5126 u78 78),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u107 Z2238 107),Z5716,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4473 u27 27) u91 91),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1657,(R Z5219 u22 22),Z1657,Z1657⟩,⟨(R Z2485 u128 128),Z5850,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z4765 u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1959,(R (R (R Z5452 u22 22) u27 27) u91 91),Z1959,Z1959⟩,⟨(R u49 Z2688 49),(R (R Z7291 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z265,Z3832,Z265,Z265⟩,⟨(R Z1302 u91 91),Z4874,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2081,(R (R Z5655 u27 27) u91 91),Z2081,Z2081⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7829 u64 64) u128 128),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u88 Z398 88),(R Z4180 u78 78),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1493,(R Z5146 u78 78),Z1493,Z1493⟩,⟨(R u45 Z2299 45),Z5750,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3099 u128 128)⟩,⟨⟨Z776,(R (R Z4499 u27 27) u91 91),Z776,Z776⟩,⟨(R Z1756 u42 42),(R (R Z5251 u27 27) u91 91),(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨(R u113 Z2518 113),Z6657,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1134 88),Z4795,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1988,(R Z5491 u22 22),Z1988,Z1988⟩,⟨(R Z2756 u22 22),(R (R Z7364 u16 16) u30 30),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R Z298 u78 78),Z3876,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1333 u30 30),(R (R (R Z5061 u27 27) u78 78) u91 91),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2098,(R (R Z5673 u27 27) u91 91),Z2098,Z2098⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4280,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1560,(R Z5167 u78 78),Z1560,Z1560⟩,⟨(R u109 Z2327 109),Z5771,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4546,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1818 107),Z5281,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2554 113),(R Z6854 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3758,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u88 (R u87 Z1184 87) 88),Z4831,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2038,(R (R Z5596 u27 27) u91 91),Z2038,Z2038⟩,⟨Z2781,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R u87 Z334 87),(R Z3990 u22 22),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1349,(R Z5084 u78 78),Z1349,Z1349⟩,⟨(R u43 Z2213 43),(R (R Z5692 u27 27) u91 91),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u106 Z2982 106)⟩,⟨⟨Z618,(R (R Z4421 u27 27) u91 91),Z618,Z618⟩,⟨(R u87 Z1606 87),(R Z5191 u78 78),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5800,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3209⟩,⟨⟨(R (R Z958 u23 23) u27 27),Z4636,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1866,(R (R Z5340 u27 27) u91 91),Z1866,Z1866⟩,⟨Z2626,(R (R Z6991 u64 64) u128 128),Z2626,Z2626⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1021 88),(R Z4751 u78 78),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u45 Z1899 45),(R Z5432 u22 22),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2671,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z225 65),Z3816,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1244 88),Z4860,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2063,Z5637,Z2063,Z2063⟩,⟨(R u87 Z2828 87),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z384,(R (R (R Z4142 u27 27) u78 78) u91 91),Z384,Z384⟩,⟨Z1457,(R (R (R Z5130 u27 27) u78 78) u91 91),Z1457,Z1457⟩,⟨(R u43 Z2247 43),Z5723,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3042 107)⟩,⟨⟨Z724,(R (R Z4480 u27 27) u91 91),Z724,Z724⟩,⟨(R Z1674 u128 128),Z5237,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u49 Z2505 49),Z5953,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1077,Z4771,Z1077,Z1077⟩,⟨Z1966,(R Z5459 u22 22),Z1966,Z1966⟩,⟨(R u113 Z2713 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3858,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1307,Z4879,Z1307,Z1307⟩,⟨Z2085,(R (R Z5660 u27 27) u91 91),Z2085,Z2085⟩,⟨(R u88 Z2870 88),(R (R Z7841 u64 64) u128 128),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4205 u27 27) u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1515,(R Z5150 u78 78),Z1515,Z1515⟩,⟨(R u45 Z2307 45),Z5754,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3103 u128 128)⟩,⟨⟨Z823,(R (R Z4503 u27 27) u91 91),Z823,Z823⟩,⟨(R u106 Z1771 106),(R (R Z5256 u27 27) u91 91),(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨(R u49 Z2525 49),(R Z6715 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1139,(R Z4802 u22 22),Z1139,Z1139⟩,⟨Z1993,(R Z5502 u22 22),Z1993,Z1993⟩,⟨Z2768,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨Z304,Z3880,Z304,Z304⟩,⟨Z1337,(R Z5065 u78 78),Z1337,Z1337⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z5678 u27 27) u91 91),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,Z2947⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R (R (R Z4324 u22 22) u27 27) u91 91),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R Z1569 u78 78),(R Z5173 u78 78),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u45 Z2332 45),Z5783,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3153⟩,⟨⟨Z907,Z4582,Z907,Z907⟩,⟨Z1833,Z5288,Z1833,Z1833⟩,⟨(R u113 Z2558 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3451⟩⟩,⟨⟨⟨Z160,Z3762,Z160,Z160⟩,⟨(R u88 (R u87 Z1228 87) 88),(R (R Z4838 u27 27) u91 91),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z2047,Z5604,Z2047,Z2047⟩,⟨Z2785,Z7591,Z2785,Z2785⟩⟩,⟨⟨Z341,(R (R Z4003 u27 27) u91 91),Z341,Z341⟩,⟨Z1356,(R (R Z5094 u22 22) u78 78),Z1356,Z1356⟩,⟨(R u43 Z2218 43),(R (R Z5701 u27 27) u91 91),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2987⟩,⟨⟨(R u45 Z628 45),Z4436,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u87 Z1613 87),Z5199,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5813,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z986 u91 91),Z4648,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1875,(R (R Z5353 u27 27) u91 91),Z1875,Z1875⟩,⟨Z2640,(R Z7007 u30 30),Z2640,Z2640⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3606,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1028 88),(R (R (R Z4756 u27 27) u78 78) u91 91),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u109 Z1925 109),(R (R (R Z5443 u22 22) u27 27) u91 91),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2675,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z239 65),Z3823,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1253 88),Z4865,(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z2067,Z5647,Z2067,Z2067⟩,⟨(R u87 Z2833 87),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u88 Z389 88),(R Z4156 u78 78),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R (R Z1463 u76 76) u91 91),(R (R (R Z5135 u27 27) u78 78) u91 91),(R (R Z1463 u76 76) u91 91),(R (R Z1463 u76 76) u91 91)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z5731,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,Z3067⟩,⟨⟨(R Z749 u16 16),(R (R Z4484 u27 27) u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5243,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2509 113),(R (R Z6097 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1122 88),Z4776,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1970,(R Z5476 u22 22),Z1970,Z1970⟩,⟨(R u113 Z2726 113),(R Z7345 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z283,Z3862,Z283,Z283⟩,⟨Z1315,Z4887,Z1315,Z1315⟩,⟨Z2089,(R (R Z5664 u27 27) u91 91),Z2089,Z2089⟩,(R u88 Z2879 88)⟩,⟨⟨(R u65 Z449 65),Z4212,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1546,(R Z5155 u78 78),Z1546,Z1546⟩,⟨(R u45 Z2311 45),Z5759,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u45 Z3113 45)⟩,⟨⟨(R Z827 u78 78),(R (R Z4509 u27 27) u91 91),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1780,Z5265,Z1780,Z1780⟩,⟨(R u49 Z2529 49),Z6726,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3686,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R Z4808 u22 22),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z2006,(R (R Z5587 u27 27) u91 91),Z2006,Z2006⟩,⟨Z2772,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨Z318,Z3884,Z318,Z318⟩,⟨Z1341,(R Z5070 u78 78),Z1341,Z1341⟩,⟨(R u106 Z2201 106),(R (R Z5683 u27 27) u91 91),(R u106 Z2201 106),(R u106 Z2201 106)⟩,Z2964⟩,⟨⟨(R u12 Z573 12),(R Z4350 u22 22),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1576,(R Z5177 u78 78),Z1576,Z1576⟩,⟨(R u45 Z2339 45),Z5787,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z927,Z4604,Z927,Z927⟩,⟨Z1850,Z5295,Z1850,Z1850⟩,⟨(R u113 Z2602 113),Z6911,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3456⟩⟩,⟨⟨⟨Z177,Z3767,Z177,Z177⟩,⟨(R u88 (R u87 Z1232 87) 88),(R (R Z4842 u27 27) u91 91),(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨Z2051,Z5615,Z2051,Z2051⟩,⟨Z2795,(R (R Z7696 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨Z348,Z4012,Z348,Z348⟩,⟨Z1424,(R (R Z5099 u22 22) u78 78),Z1424,Z1424⟩,⟨(R u43 Z2224 43),(R (R Z5705 u27 27) u91 91),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u106 Z2991 106)⟩,⟨⟨(R u109 Z657 109),Z4464,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1625,(R Z5209 u22 22),Z1625,Z1625⟩,⟨(R Z2456 u64 64),Z5819,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3252⟩,⟨⟨Z993,Z4696,Z993,Z993⟩,⟨Z1880,(R (R Z5359 u27 27) u91 91),Z1880,Z1880⟩,⟨Z2648,Z7016,Z2648,Z2648⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3521,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1004,Z4712,Z1004,Z1004⟩,⟨Z1886,Z5371,Z1886,Z1886⟩,⟨Z2662,(R (R Z7030 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨Z190,Z3794,Z190,Z190⟩,⟨(R u88 (R u87 Z1237 87) 88),(R (R Z4848 u27 27) u91 91),(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨Z2056,Z5623,Z2056,Z2056⟩,⟨Z2815,(R Z7739 u30 30),Z2815,Z2815⟩⟩,⟨⟨Z366,Z4040,Z366,Z366⟩,⟨(R u12 Z1430 12),(R Z5120 u78 78),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u107 Z2230 107),Z5713,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u43 Z3007 43)⟩,⟨⟨(R Z665 u78 78),(R (R Z4470 u27 27) u91 91),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R Z5215 u22 22),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R Z2482 u128 128),Z5837,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3263⟩⟩,⟨⟨⟨Z35,Z3616,Z35,Z35⟩,⟨Z1039,(R Z4761 u78 78),Z1039,Z1039⟩,⟨Z1953,(R (R (R Z5449 u22 22) u27 27) u91 91),Z1953,Z1953⟩,⟨Z2680,(R (R Z7256 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨Z258,Z3829,Z258,Z258⟩,⟨Z1286,Z4871,Z1286,Z1286⟩,⟨Z2078,Z5652,Z2078,Z2078⟩,⟨Z2846,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u88 Z395 88),(R Z4174 u78 78),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R Z1489 u30 30),(R Z5141 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2273 107),Z5744,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3078 u64 64)⟩,⟨⟨Z773,(R (R Z4496 u27 27) u91 91),Z773,Z773⟩,⟨Z1743,(R (R Z5248 u27 27) u91 91),Z1743,Z1743⟩,⟨(R u113 Z2514 113),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3660,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1128,(R (R Z4787 u27 27) u91 91),Z1128,Z1128⟩,⟨Z1982,(R Z5485 u22 22),Z1982,Z1982⟩,⟨Z2748,(R Z7360 u16 16),Z2748,Z2748⟩⟩,⟨⟨(R Z295 u78 78),Z3873,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1323,Z4902,Z1323,Z1323⟩,⟨Z2095,(R (R Z5670 u27 27) u91 91),Z2095,Z2095⟩,(R u49 Z2902 49)⟩,⟨⟨(R u12 Z471 12),Z4248,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1554,(R Z5163 u78 78),Z1554,Z1554⟩,⟨(R u109 Z2320 109),Z5767,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4526,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1802 43),Z5274,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2551 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3405⟩⟩,⟨⟨⟨Z139,Z3735,Z139,Z139⟩,⟨(R u88 (R u87 Z1181 87) 88),Z4827,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2021,(R (R Z5593 u27 27) u91 91),Z2021,Z2021⟩,⟨Z2778,(R Z7444 u30 30),Z2778,Z2778⟩⟩,⟨⟨(R u87 Z329 87),(R Z3978 u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1346,(R Z5079 u78 78),Z1346,Z1346⟩,⟨(R u106 (R Z2206 u105 105) 106),(R (R Z5689 u27 27) u91 91),(R u106 (R Z2206 u105 105) 106),(R u106 (R Z2206 u105 105) 106)⟩,Z2976⟩,⟨⟨(R u12 Z589 12),(R Z4360 u22 22),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u87 Z1600 87),(R Z5188 u78 78),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5794,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,(R Z3206 u128 128)⟩,⟨⟨Z934,Z4616,Z934,Z934⟩,⟨Z1861,Z5311,Z1861,Z1861⟩,⟨(R u113 Z2613 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3557,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1015 u24 24),Z4724,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1890,Z5389,Z1890,Z1890⟩,⟨Z2668,(R Z7044 u30 30),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z200 1),Z3810,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1241 88),Z4857,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2060,Z5631,Z2060,Z2060⟩,⟨(R u87 Z2822 87),(R (R Z7762 u64 64) u128 128),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4122 u78 78),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1450,(R (R (R Z5127 u27 27) u78 78) u91 91),Z1450,Z1450⟩,⟨(R u107 Z2239 107),Z5717,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u107 Z3031 107)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4474 u27 27) u91 91),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1663,(R Z5221 u22 22),Z1663,Z1663⟩,⟨(R Z2486 u128 128),Z5868,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1068 u23 23),(R Z4766 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1962,(R (R (R Z5453 u22 22) u27 27) u91 91),Z1962,Z1962⟩,⟨(R u49 Z2694 49),(R Z7299 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3842,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1304 u91 91),Z4875,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2082,(R (R Z5656 u27 27) u91 91),Z2082,Z2082⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7831 u64 64) u128 128),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u88 Z399 88),(R Z4184 u78 78),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1498,(R Z5147 u78 78),Z1498,Z1498⟩,⟨(R u45 Z2300 45),Z5751,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3100 u128 128)⟩,⟨⟨Z811,(R (R Z4500 u27 27) u91 91),Z811,Z811⟩,⟨(R u106 Z1768 106),(R (R Z5253 u27 27) u91 91),(R u106 Z1768 106),(R u106 Z1768 106)⟩,⟨(R u113 Z2519 113),(R (R Z6669 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1135 88),Z4797,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1990,(R Z5493 u22 22),Z1990,Z1990⟩,⟨(R Z2757 u22 22),(R (R Z7367 u16 16) u30 30),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R Z299 u78 78),Z3877,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1334,(R Z5062 u78 78),Z1334,Z1334⟩,⟨Z2099,(R (R Z5675 u27 27) u91 91),Z2099,Z2099⟩,(R u113 Z2937 113)⟩,⟨⟨Z512,Z4300,Z512,Z512⟩,⟨Z1563,(R Z5168 u78 78),Z1563,Z1563⟩,⟨(R u109 (R Z2328 u105 105) 109),Z5772,(R u109 (R Z2328 u105 105) 109),(R u109 (R Z2328 u105 105) 109)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4548,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1819 107),Z5282,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2555 113),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3436⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3759,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u87 Z1190 87),Z4834,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2043,(R (R Z5597 u27 27) u91 91),Z2043,Z2043⟩,⟨Z2782,(R (R Z7478 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨Z335,(R Z3992 u22 22),Z335,Z335⟩,⟨Z1352,(R (R Z5089 u22 22) u78 78),Z1352,Z1352⟩,⟨(R u43 Z2214 43),(R (R Z5698 u27 27) u91 91),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u106 Z2984 106)⟩,⟨⟨(R u45 Z622 45),(R (R Z4422 u27 27) u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u87 Z1607 87),(R Z5192 u78 78),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5801,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3210 u128 128)⟩,⟨⟨(R Z959 u23 23),Z4640,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1869,Z5343,Z1869,Z1869⟩,⟨Z2628,(R Z6992 u30 30),Z2628,Z2628⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3569,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1022 88),(R Z4752 u78 78),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1913,(R Z5438 u22 22),Z1913,Z1913⟩,⟨Z2672,Z7159,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z226 65),Z3817,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1245 88),Z4861,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2064,Z5643,Z2064,Z2064⟩,⟨Z2830,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R u88 Z385 88),(R (R (R Z4143 u27 27) u78 78) u91 91),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R Z1460 u76 76) u91 91),(R (R (R Z5131 u27 27) u78 78) u91 91),(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,⟨(R u43 Z2248 43),Z5724,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3047 u91 91)⟩,⟨⟨(R Z746 u16 16),(R (R Z4481 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1678,Z5238,Z1678,Z1678⟩,⟨(R u113 Z2506 113),Z6073,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3637,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1082 87),(R (R Z4772 u27 27) u91 91),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1967,(R Z5460 u22 22),Z1967,Z1967⟩,⟨(R u113 Z2714 113),(R (R Z7323 u16 16) u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3859,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1309,Z4881,Z1309,Z1309⟩,⟨Z2086,(R (R Z5661 u27 27) u91 91),Z2086,Z2086⟩,⟨Z2872,(R (R Z7845 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4206 u27 27) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1516,(R Z5152 u78 78),Z1516,Z1516⟩,⟨(R u45 Z2308 45),Z5756,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3104 u128 128)⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R (R Z4504 u27 27) u91 91),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R u106 Z1772 106),(R (R Z5257 u27 27) u91 91),(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨(R u49 Z2526 49),Z6721,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3682,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1140,(R Z4804 u22 22),Z1140,Z1140⟩,⟨Z1994,(R Z5503 u22 22),Z1994,Z1994⟩,⟨Z2769,(R Z7377 u16 16),Z2769,Z2769⟩⟩,⟨⟨Z305,Z3881,Z305,Z305⟩,⟨Z1338,(R Z5066 u78 78),Z1338,Z1338⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5679 u27 27) u91 91),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2953⟩,⟨⟨(R u107 Z551 107),(R Z4326 u22 22),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1571 u78 78),(R Z5174 u78 78),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u45 Z2333 45),Z5784,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3158⟩,⟨⟨(R Z908 u22 22),Z4588,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1837,Z5289,Z1837,Z1837⟩,⟨(R u49 Z2576 49),(R (R Z6882 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3763,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u88 (R u87 Z1229 87) 88),(R (R Z4839 u27 27) u91 91),(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨Z2048,Z5607,Z2048,Z2048⟩,⟨Z2786,(R (R Z7596 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4004 u27 27) u91 91),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1357,(R (R Z5095 u22 22) u78 78),Z1357,Z1357⟩,⟨(R u43 Z2221 43),(R (R Z5702 u27 27) u91 91),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u106 Z2988 106)⟩,⟨⟨(R u45 Z631 45),Z4452,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1614,Z5200,Z1614,Z1614⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5814,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z989,Z4656,Z989,Z989⟩,⟨Z1876,(R (R Z5354 u27 27) u91 91),Z1876,Z1876⟩,⟨Z2645,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2645,Z2645⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3609,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1031,(R Z4757 u78 78),Z1031,Z1031⟩,⟨(R u109 Z1930 109),(R (R (R Z5444 u22 22) u27 27) u91 91),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2676,(R Z7218 u30 30),Z2676,Z2676⟩⟩,⟨⟨Z244,Z3825,Z244,Z244⟩,⟨Z1254,Z4866,Z1254,Z1254⟩,⟨Z2068,Z5648,Z2068,Z2068⟩,⟨Z2834,(R Z7789 u30 30),Z2834,Z2834⟩⟩,⟨⟨(R u88 Z391 88),(R Z4158 u78 78),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R (R Z1464 u76 76) u91 91),(R (R (R Z5136 u27 27) u78 78) u91 91),(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z5733,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,(R Z3073 u64 64)⟩,⟨⟨Z753,(R (R Z4488 u27 27) u91 91),Z753,Z753⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5244,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2510 113),(R (R Z6257 u16 16) u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3653,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1123 88),Z4780,(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1975,(R Z5477 u22 22),Z1975,Z1975⟩,⟨Z2731,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨Z286,Z3863,Z286,Z286⟩,⟨Z1316,Z4894,Z1316,Z1316⟩,⟨Z2090,(R (R Z5665 u27 27) u91 91),Z2090,Z2090⟩,(R u88 Z2882 88)⟩,⟨⟨(R Z455 u105 105),Z4224,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1547,(R Z5156 u78 78),Z1547,Z1547⟩,⟨(R u45 Z2312 45),Z5763,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u45 Z3115 45)⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R Z4510 u27 27) u91 91),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1784,Z5266,Z1784,Z1784⟩,⟨(R u49 Z2530 49),(R (R Z6730 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3688,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R Z4809 u22 22),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2008,(R (R Z5588 u27 27) u91 91),Z2008,Z2008⟩,⟨Z2774,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R Z321 u23 23),Z3885,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1342,(R Z5071 u78 78),Z1342,Z1342⟩,⟨(R u106 (R Z2202 u105 105) 106),(R (R Z5684 u27 27) u91 91),(R u106 (R Z2202 u105 105) 106),(R u106 (R Z2202 u105 105) 106)⟩,(R Z2970 u42 42)⟩,⟨⟨(R u12 Z579 12),(R Z4352 u22 22),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1582,(R Z5183 u78 78),Z1582,Z1582⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5788,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z930,Z4608,Z930,Z930⟩,⟨Z1853,Z5296,Z1853,Z1853⟩,⟨(R u113 Z2603 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3458⟩⟩,⟨⟨⟨Z183,Z3771,Z183,Z183⟩,⟨(R u88 (R u87 Z1233 87) 88),(R (R Z4844 u27 27) u91 91),(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨Z2052,Z5616,Z2052,Z2052⟩,⟨Z2801,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨Z353,Z4016,Z353,Z353⟩,⟨(R u12 Z1425 12),(R (R Z5101 u22 22) u78 78),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u43 Z2225 43),(R (R Z5706 u27 27) u91 91),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u106 Z2992 106)⟩,⟨⟨(R u109 Z659 109),Z4465,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z5210 u22 22) u27 27) u91 91),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R Z2457 u16 16),Z5821,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3258 u128 128)⟩,⟨⟨Z997,Z4698,Z997,Z997⟩,⟨Z1882,(R (R Z5360 u27 27) u91 91),Z1882,Z1882⟩,⟨Z2649,(R (R Z7021 u64 64) u128 128),Z2649,Z2649⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3524,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,Z4714,Z1005,Z1005⟩,⟨Z1887,Z5374,Z1887,Z1887⟩,⟨Z2663,(R (R Z7033 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R Z192 u76 76),Z3795,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u88 Z1238 88),Z4849,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2057,Z5624,Z2057,Z2057⟩,⟨Z2818,(R (R (R Z7740 u30 30) u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R Z375 u16 16),Z4042,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1431,(R Z5123 u78 78),Z1431,Z1431⟩,⟨(R u107 Z2235 107),Z5714,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4471 u27 27) u91 91),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1654,(R Z5217 u22 22),Z1654,Z1654⟩,⟨Z2483,Z5843,Z2483,Z2483⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3617,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z4763 u78 78),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1955,(R (R (R Z5450 u22 22) u27 27) u91 91),Z1955,Z1955⟩,⟨(R u49 Z2682 49),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z260,Z3830,Z260,Z260⟩,⟨Z1287,Z4872,Z1287,Z1287⟩,⟨Z2079,(R (R Z5653 u27 27) u91 91),Z2079,Z2079⟩,⟨Z2852,(R (R Z7807 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u88 Z396 88),(R Z4175 u78 78),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1490 u30 30),(R Z5144 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2274 107),Z5745,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3087⟩,⟨⟨Z774,(R (R Z4497 u27 27) u91 91),Z774,Z774⟩,⟨Z1754,(R (R Z5249 u27 27) u91 91),Z1754,Z1754⟩,⟨(R u113 Z2515 113),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3670,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1132 88),Z4789,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1985,(R Z5487 u22 22),Z1985,Z1985⟩,⟨Z2751,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2751,Z2751⟩⟩,⟨⟨Z296,Z3874,Z296,Z296⟩,⟨Z1327,Z4903,Z1327,Z1327⟩,⟨Z2096,(R (R Z5671 u27 27) u91 91),Z2096,Z2096⟩,(R u49 Z2908 49)⟩,⟨⟨(R u106 Z495 106),(R (R Z4266 u27 27) u91 91),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1556,(R Z5164 u78 78),Z1556,Z1556⟩,⟨(R u109 Z2325 109),Z5769,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4534,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1807,Z5275,Z1807,Z1807⟩,⟨(R u113 Z2552 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3432⟩⟩,⟨⟨⟨Z141,Z3739,Z141,Z141⟩,⟨(R u88 (R u87 Z1182 87) 88),Z4829,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z2028,(R (R Z5594 u27 27) u91 91),Z2028,Z2028⟩,⟨Z2779,Z7447,Z2779,Z2779⟩⟩,⟨⟨Z331,(R Z3979 u78 78),Z331,Z331⟩,⟨Z1347,(R Z5080 u78 78),Z1347,Z1347⟩,⟨(R u43 Z2210 43),(R (R Z5690 u27 27) u91 91),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u106 Z2978 106)⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4364 u22 22),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1601,(R Z5189 u78 78),Z1601,Z1601⟩,⟨(R u109 Z2363 109),Z5798,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3207 u128 128)⟩,⟨⟨Z936,Z4620,Z936,Z936⟩,⟨Z1862,Z5312,Z1862,Z1862⟩,⟨(R u113 Z2616 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3559,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1016 88),Z4728,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u45 Z1892 45),Z5396,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2669,(R Z7062 u16 16),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z206 1),Z3811,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1242 88),Z4858,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2061,Z5635,Z2061,Z2061⟩,⟨(R u87 Z2823 87),(R (R Z7765 u64 64) u128 128),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z380,(R Z4124 u78 78),Z380,Z380⟩,⟨Z1452,(R (R (R Z5128 u27 27) u78 78) u91 91),Z1452,Z1452⟩,⟨(R u107 Z2240 107),Z5718,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R Z696 u30 30),(R (R Z4475 u27 27) u91 91),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u88 Z1665 88),(R (R Z5235 u27 27) u91 91),(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u49 Z2492 49),Z5869,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1070 87),(R Z4767 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1964,(R Z5455 u22 22),Z1964,Z1964⟩,⟨(R u113 Z2708 113),(R Z7301 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z269,Z3847,Z269,Z269⟩,⟨Z1305,Z4876,Z1305,Z1305⟩,⟨Z2083,(R (R Z5658 u27 27) u91 91),Z2083,Z2083⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7836 u64 64) u128 128),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4188 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1513,(R Z5148 u78 78),Z1513,Z1513⟩,⟨(R u45 Z2301 45),Z5752,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3101 u128 128)⟩,⟨⟨Z812,(R (R Z4501 u27 27) u91 91),Z812,Z812⟩,⟨Z1769,(R (R Z5254 u27 27) u91 91),Z1769,Z1769⟩,⟨(R u113 Z2521 113),(R (R Z6672 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3380⟩⟩,⟨⟨⟨Z87,Z3677,Z87,Z87⟩,⟨(R u88 Z1136 88),Z4798,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1991,(R Z5499 u22 22),Z1991,Z1991⟩,⟨(R Z2759 u22 22),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z300,Z3878,Z300,Z300⟩,⟨Z1335,(R Z5063 u78 78),Z1335,Z1335⟩,⟨Z2100,(R (R Z5676 u27 27) u91 91),Z2100,Z2100⟩,(R Z2942 u105 105)⟩,⟨⟨(R u43 (R u12 Z516 12) 43),(R Z4318 u22 22),(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R Z1566 u78 78),(R Z5169 u78 78),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨Z2329,Z5773,Z2329,Z2329⟩,(R u109 Z3150 109)⟩,⟨⟨Z883,Z4558,Z883,Z883⟩,⟨(R u107 Z1827 107),Z5284,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2556 113),Z6872,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3760,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u87 Z1193 87),Z4835,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2044,Z5599,Z2044,Z2044⟩,⟨Z2783,(R (R Z7488 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4001 u27 27) u91 91),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1353,(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),Z1353,Z1353⟩,⟨(R u43 Z2216 43),(R (R Z5699 u27 27) u91 91),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2985⟩,⟨⟨(R u45 Z625 45),(R (R Z4423 u27 27) u91 91),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1608,(R (R Z5196 u27 27) u91 91),Z1608,Z1608⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5807,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3211⟩,⟨⟨(R Z960 u27 27),Z4644,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1870,Z5348,Z1870,Z1870⟩,⟨Z2633,Z6995,Z2633,Z2633⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1026 88),(R (R Z4753 u22 22) u78 78),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u109 Z1918 109),(R Z5440 u22 22),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2673,Z7160,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z227 65),Z3818,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1246 88),Z4863,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2065,Z5645,Z2065,Z2065⟩,⟨(R u87 Z2831 87),(R Z7782 u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z386,(R (R (R Z4144 u27 27) u78 78) u91 91),Z386,Z386⟩,⟨(R Z1461 u91 91),(R (R (R Z5133 u27 27) u78 78) u91 91),(R Z1461 u91 91),(R Z1461 u91 91)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z5725,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,Z3052⟩,⟨⟨(R Z747 u16 16),(R (R Z4482 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5239,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2507 113),Z6077,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1083 87),Z4773,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1968,(R Z5461 u22 22),Z1968,Z1968⟩,⟨(R u113 Z2718 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3860,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1310,Z4884,Z1310,Z1310⟩,⟨Z2087,(R (R Z5662 u27 27) u91 91),Z2087,Z2087⟩,⟨(R u88 Z2873 88),(R (R Z7847 u64 64) u128 128),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4207 u27 27) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1517,(R Z5153 u78 78),Z1517,Z1517⟩,⟨(R u45 Z2309 45),Z5757,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3105⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R Z4506 u27 27) u91 91),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u106 Z1774 106),Z5259,(R u106 Z1774 106),(R u106 Z1774 106)⟩,⟨(R u49 Z2527 49),(R Z6722 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3683,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1146,(R Z4805 u22 22),Z1146,Z1146⟩,⟨Z1995,(R Z5505 u22 22),Z1995,Z1995⟩,⟨Z2770,(R Z7383 u16 16),Z2770,Z2770⟩⟩,⟨⟨Z309,Z3882,Z309,Z309⟩,⟨Z1339,(R Z5068 u78 78),Z1339,Z1339⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5680 u27 27) u91 91),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2957⟩,⟨⟨(R u107 Z556 107),(R Z4328 u22 22),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1572,(R Z5175 u78 78),Z1572,Z1572⟩,⟨(R u45 Z2337 45),Z5785,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3179 u64 64)⟩,⟨⟨Z920,Z4589,Z920,Z920⟩,⟨Z1847,Z5290,Z1847,Z1847⟩,⟨(R u49 Z2579 49),(R (R Z6883 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3454⟩⟩,⟨⟨⟨Z164,Z3764,Z164,Z164⟩,⟨(R u88 (R u87 Z1230 87) 88),(R (R Z4840 u27 27) u91 91),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨Z2049,Z5609,Z2049,Z2049⟩,⟨Z2787,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z344,Z4006,Z344,Z344⟩,⟨Z1359,(R (R Z5097 u22 22) u78 78),Z1359,Z1359⟩,⟨(R u43 Z2222 43),(R (R Z5703 u27 27) u91 91),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u106 Z2989 106)⟩,⟨⟨(R u45 Z633 45),Z4456,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u87 Z1618 87),Z5204,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5816,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3236 u64 64)⟩,⟨⟨Z991,Z4666,Z991,Z991⟩,⟨Z1877,(R (R Z5355 u27 27) u91 91),Z1877,Z1877⟩,⟨Z2646,Z7010,Z2646,Z2646⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3613,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1032 88),(R Z4758 u78 78),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u109 Z1931 109),(R (R (R Z5445 u22 22) u27 27) u91 91),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2677,Z7225,Z2677,Z2677⟩⟩,⟨⟨Z247,Z3826,Z247,Z247⟩,⟨(R Z1275 u27 27),Z4867,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2069,Z5649,Z2069,Z2069⟩,⟨Z2840,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z392,(R Z4160 u78 78),Z392,Z392⟩,⟨(R Z1465 u76 76),(R (R (R Z5137 u27 27) u78 78) u91 91),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u107 (R u106 Z2269 106) 107),Z5735,(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,(R Z3074 u64 64)⟩,⟨⟨Z756,(R (R Z4493 u27 27) u91 91),Z756,Z756⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5245,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2511 113),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3654,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1124 88),Z4781,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1976,(R Z5478 u22 22),Z1976,Z1976⟩,⟨Z2734,(R (R Z7353 u16 16) u30 30),Z2734,Z2734⟩⟩,⟨⟨Z289,Z3864,Z289,Z289⟩,⟨Z1317,Z4899,Z1317,Z1317⟩,⟨Z2092,(R (R Z5667 u27 27) u91 91),Z2092,Z2092⟩,(R u88 Z2885 88)⟩,⟨⟨Z459,Z4236,Z459,Z459⟩,⟨Z1549,(R Z5157 u78 78),Z1549,Z1549⟩,⟨(R u109 Z2315 109),Z5764,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4511 u27 27) u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1789 43),Z5267,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2532 49),Z6745,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R Z4810 u22 22),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z2017,(R (R Z5589 u27 27) u91 91),Z2017,Z2017⟩,⟨Z2775,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R Z323 u23 23),Z3886,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1343,(R Z5072 u78 78),Z1343,Z1343⟩,⟨(R u106 (R Z2203 u105 105) 106),(R (R Z5685 u27 27) u91 91),(R u106 (R Z2203 u105 105) 106),(R u106 (R Z2203 u105 105) 106)⟩,(R Z2972 u42 42)⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4356 u22 22),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1588,(R Z5184 u78 78),Z1588,Z1588⟩,⟨(R u109 Z2357 109),Z5789,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3183 u30 30)⟩,⟨⟨Z931,Z4609,Z931,Z931⟩,⟨Z1856,Z5307,Z1856,Z1856⟩,⟨(R u113 Z2604 113),(R Z6926 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3460⟩⟩,⟨⟨⟨Z186,Z3773,Z186,Z186⟩,⟨(R u88 (R u87 Z1234 87) 88),(R (R Z4845 u27 27) u91 91),(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z2053,Z5617,Z2053,Z2053⟩,⟨Z2804,(R (R Z7732 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨Z354,Z4020,Z354,Z354⟩,⟨Z1426,(R (R (R Z5115 u27 27) u78 78) u91 91),Z1426,Z1426⟩,⟨(R u107 Z2227 107),(R (R Z5707 u27 27) u91 91),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2994⟩,⟨⟨(R u109 Z660 109),Z4467,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5211 u22 22),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5828,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3260 u128 128)⟩,⟨⟨Z998,Z4700,Z998,Z998⟩,⟨Z1883,(R (R Z5361 u27 27) u91 91),Z1883,Z1883⟩,⟨Z2650,Z7023,Z2650,Z2650⟩,Z3510⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33491 ok33491)
