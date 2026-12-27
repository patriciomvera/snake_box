import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s29965 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 141304359002305) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 1144001175226662936) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120437257) (lf 9127485448) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 1153025969620500522) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739467) (lf 3547567) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 927851479636181016) (lf 1466419) (lf 1466419)) (node (lf 100948774286038799349235726) (lf 8560036922513145774088) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127639757) (lf 140753326932024) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 44531361882121) (lf 3277173) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107986125593821334) (lf 927828391100006430) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 134705007206549) (lf 9529917454) (lf 134705007206549) (lf 134705007206549)) (lf 7852679219)) (node (node (lf 105014032031887) (lf 131954482479200) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638307647519) (lf 9150449851752004452406) (lf 34638307647519) (lf 34638307647519)) (node (lf 1728667) (lf 104464611000356) (lf 1728667) (lf 1728667)) (lf 141303956300009))) (node (node (node (lf 2483134469) (lf 3350935) (lf 2483134469) (lf 2483134469)) (node (lf 32438747488267) (lf 954858784151683096) (lf 32438747488267) (lf 32438747488267)) (node (lf 8560262142083443769480) (lf 1099000915631702052) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642341) (lf 13959299132) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5167521805) (lf 3408207) (lf 5167521805) (lf 5167521805)) (node (lf 31339638579221) (lf 1080977167783411736) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750412365) (lf 936823494652952584) (lf 53331750412365) (lf 53331750412365)) (node (lf 110621361578709332567834670) (lf 1153049061109858372) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10403111059) (lf 3539325) (lf 10403111059) (lf 10403111059)) (node (lf 66524279119897) (lf 864783493874843688) (lf 66524279119897) (lf 66524279119897)) (node (lf 1777875) (lf 9002749779680795328532) (lf 1777875) (lf 1777875)) (lf 68727329169461)) (node (node (lf 794649) (lf 1080943082922508304) (lf 794649) (lf 794649)) (node (lf 1144019871287656606) (lf 136347495694394) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 14832804045) (lf 1044925280483246116) (lf 14832804045) (lf 14832804045)) (lf 8255266875))) (node (node (node (lf 1006706695) (lf 3522845) (lf 1006706695) (lf 1006706695)) (node (lf 7315365901) (lf 1135006070465789976) (lf 7315365901) (lf 7315365901)) (node (lf 59928551661581) (lf 15839518828) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899561) (lf 129757942218856) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 43433863536651) (lf 3424599) (lf 43433863536651) (lf 43433863536651)) (node (lf 64325524299797) (lf 1135043453861691416) (lf 64325524299797) (lf 64325524299797)) (node (lf 53331750363153) (lf 93467883945996) (lf 53331750363153) (lf 53331750363153)) (lf 140203773452495)) (node (node (lf 116560313360516) (lf 107214597963800) (lf 116560313360516) (lf 116560313360516)) (node (lf 68723839311931) (lf 864786792409727022) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510288981) (lf 129752305074196) (lf 6510288981) (lf 6510288981)) (lf 139104664461493)) (node (node (lf 98967322140804) (lf 783705506442493968) (lf 98967322140804) (lf 98967322140804)) (node (lf 1630403) (lf 1116998268757999680) (lf 1630403) (lf 1630403)) (node (lf 843843) (lf 1044926379994841126) (lf 843843) (lf 843843)) (lf 139105067245805))) (node (node (node (lf 40133852274697) (lf 3506485) (lf 40133852274697) (lf 40133852274697)) (node (lf 11142328850567594852366) (lf 113254932627480) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306155323533) (lf 5460866824533992112136) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 1071954575231516722) (lf 15906726091) (lf 15906726091))) (node (node (lf 113810124955783) (lf 3211625) (lf 113810124955783) (lf 113810124955783)) (node (lf 1499191) (lf 864777994169171998) (lf 1499191) (lf 1499191)) (node (lf 1080978823360118984) (lf 936825693676208140) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 1657386792662138960)) (node (node (lf 3825410057) (lf 878307491057238046) (lf 3825410057) (lf 3825410057)) (node (lf 35738356244535) (lf 1135006070465839156) (lf 35738356244535) (lf 35738356244535)) (node (lf 761883) (lf 8781505944386189901844) (lf 761883) (lf 761883)) (lf 16712130743)) (node (node (lf 127004935774343) (lf 1134986279256850448) (lf 127004935774343) (lf 127004935774343)) (node (lf 7822338331541218279556) (lf 1144026463994642508) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 127554758180906) (lf 7047258181) (lf 7047258181)) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1597573) (lf 141304224751857) (lf 1597573) (lf 1597573)) (node (lf 10920940896786378440712) (lf 864783491727163416) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 99135164195684672269221896) (lf 14161117196) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040927463) (lf 11945869362) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476770955) (lf 3342661) (lf 11476770955) (lf 11476770955)) (node (lf 92487031301390908245950482) (lf 1117002666804314136) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131405666967695) (lf 9127264264) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127590605) (lf 1071961172301299772) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 79724123619464) (lf 3424633) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339772813353) (lf 1134993975838244894) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002018649834406036) (lf 129751902421006) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16846348531)) (node (node (lf 999903581552427150) (lf 711647907975200784) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115691372719) (lf 954863183003811894) (lf 106115691372719) (lf 106115691372719)) (node (lf 9224371956932425629850) (lf 129753378816036) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141303956185305))) (node (node (node (lf 9463472261) (lf 3293449) (lf 9463472261) (lf 9463472261)) (node (lf 128654538793098) (lf 1135002771930857496) (lf 128654538793098) (lf 128654538793098)) (node (lf 99740291179273090748661770) (lf 14161362986) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500509225) (lf 16375513148) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112709673787531) (lf 3211601) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325524299827) (lf 116554675683352) (lf 64325524299827) (lf 64325524299827)) (node (lf 62127843434569) (lf 8707908112678497615880) (lf 62127843434569) (lf 62127843434569)) (lf 140203907735787)) (node (node (lf 3556974613) (lf 3441023) (lf 3556974613) (lf 3556974613)) (node (lf 66524279021593) (lf 954855486422417448) (lf 66524279021593) (lf 66524279021593)) (node (lf 1777815) (lf 8560036929110215540756) (lf 1777815) (lf 1777815)) (lf 136905641320661)) (node (node (lf 6509764625) (lf 6198817656675055681552) (lf 6509764625) (lf 6509764625)) (node (lf 4362592317) (lf 7527172407557188288576) (lf 4362592317) (lf 4362592317)) (node (lf 794719) (lf 93469628776486) (lf 794719) (lf 794719)) (lf 17114816755))) (node (node (node (lf 4764852231) (lf 3309863) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 900819985864507416) (lf 1433647) (lf 1433647)) (node (lf 100344827939107644646129676) (lf 16376389748) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789159081) (lf 134156257230956) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 87420906365067) (lf 3391835) (lf 87420906365067) (lf 87420906365067)) (node (lf 93091568025196665124454420) (lf 756691605259616286) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 101553901350691461298487312) (lf 9395732492) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 9372026984762366017710)) (node (node (lf 3691241495) (lf 107215269134360) (lf 3691241495) (lf 3691241495)) (node (lf 499771) (lf 927837187193028654) (lf 499771) (lf 499771)) (node (lf 6510288969) (lf 7010564470111323176980) (lf 6510288969) (lf 6510288969)) (lf 9298276040563618513076)) (node (node (lf 125356406513796) (lf 7379562399781945344016) (lf 125356406513796) (lf 125356406513796)) (node (lf 97926681079912863791333380) (lf 918844281589432392) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 936839987327369254) (lf 1925349) (lf 1925349)) (lf 139104664527069))) (node (node (node (lf 79791760533807327459983364) (lf 3522871) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 131403384971431) (lf 136347495383064) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306960629901) (lf 639585917903945736) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943787) (lf 1153049059901898802) (lf 16040943787) (lf 16040943787))) (node (node (lf 7600842263877932630150) (lf 3309933) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 30239992635415) (lf 1144001175226892318) (lf 30239992635415) (lf 30239992635415)) (node (lf 696403) (lf 140746884087820) (lf 696403) (lf 696403)) (lf 132507192107217)) (node (node (lf 483355) (lf 107213658783784) (lf 483355) (lf 483355)) (node (lf 35738356211759) (lf 9298023803242437673012) (lf 35738356211759) (lf 35738356211759)) (node (lf 614427) (lf 8707908119275567382548) (lf 614427) (lf 614427)) (lf 17114783927)) (node (node (lf 819750800968704134) (lf 810734797835190296) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1630279) (lf 1144027563506270286) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 17181261866) (lf 7852564517) (lf 7852564517)) (lf 141304358953199)))) (node (node (node (node (lf 1204363) (lf 1157564759124410608) (lf 1204363) (lf 1204363)) (node (lf 128104447385737) (lf 1144006672784883736) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035269) (lf 14161182740) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 12751192120) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624270987) (lf 3457353) (lf 13624270987) (lf 13624270987)) (node (lf 100067639189650) (lf 954875276826345496) (lf 100067639189650) (lf 100067639189650)) (node (lf 131405532684431) (lf 127552476479496) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135037413930598604) (lf 1044949469739221052) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 114358941237384) (lf 3187075) (lf 114358941237384) (lf 114358941237384)) (node (lf 35737953558553) (lf 783718700582027304) (lf 35737953558553) (lf 35737953558553)) (node (lf 729159) (lf 8781451897892126474254) (lf 729159) (lf 729159)) (lf 2007157)) (node (node (lf 532511) (lf 819734300642705424) (lf 532511) (lf 532511)) (node (lf 140200686117039) (lf 1144014369366736950) (lf 140200686117039) (lf 140200686117039)) (node (lf 8389402717) (lf 801730897383931940) (lf 8389402717) (lf 8389402717)) (lf 1121531563521933528))) (node (node (node (lf 10000375941) (lf 3293455) (lf 10000375941) (lf 10000375941)) (node (lf 2885984269) (lf 864790088797028376) (lf 2885984269) (lf 2885984269)) (node (lf 15772278987) (lf 1826872) (lf 15772278987) (lf 15772278987)) (node (lf 132506789404841) (lf 127556503011396) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 918813498284261508) (lf 3375445) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538930286629) (lf 1144030862041055256) (lf 33538930286629) (lf 33538930286629)) (node (lf 62127843434513) (lf 81373255860236) (lf 62127843434513) (lf 62127843434513)) (lf 132507192058063)) (node (node (lf 5704425477) (lf 107212047581200) (lf 5704425477) (lf 5704425477)) (node (lf 94902964506261946789871642) (lf 810743596881182766) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827015) (lf 6567806583544469602324) (lf 1827015) (lf 1827015)) (lf 134706483601589)) (node (node (lf 352291) (lf 8855148803294062952464) (lf 352291) (lf 352291)) (node (lf 1581246) (lf 7600977398250670227520) (lf 1581246) (lf 1581246)) (node (lf 1827023) (lf 11140530214) (lf 1827023) (lf 1827023)) (lf 68727329366077))) (node (node (node (lf 13355786375) (lf 3391789) (lf 13355786375) (lf 13355786375)) (node (lf 34637770743823) (lf 100062001020952) (lf 34637770743823) (lf 34637770743823)) (node (lf 130305886871749) (lf 14965768248) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855486620552901755048) (lf 97860561862706) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 96216999387271) (lf 3408225) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702322573461) (lf 7600842271570151194654) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912858316945) (lf 127552744914956) (lf 114912858316945) (lf 114912858316945)) (lf 9372022478413690945710)) (node (node (lf 10671546503) (lf 116561319460888) (lf 10671546503) (lf 10671546503)) (node (lf 68723839311925) (lf 1135002771931267118) (lf 68723839311925) (lf 68723839311925)) (node (lf 5973286937) (lf 81367887446036) (lf 5973286937) (lf 5973286937)) (lf 9298276040562678857908)) (node (node (lf 56628540203047) (lf 8855301925681393827856) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713432342661) (lf 1080973869248675912) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990887) (lf 140748628918310) (lf 1990887) (lf 1990887)) (lf 1153060609606910172))) (node (node (node (lf 110512261111943) (lf 3440955) (lf 110512261111943) (lf 110512261111943)) (node (lf 105015105872015) (lf 918839882200645656) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898132620) (lf 90169080578056) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 127550328635448) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 3342703) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 7822284265248361283614) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728659) (lf 81373390077966) (lf 1728659) (lf 1728659)) (lf 132507057856721)) (node (node (lf 86871821664394) (lf 107214464090164) (lf 86871821664394) (lf 86871821664394)) (node (lf 69823350956079) (lf 1116991671688233012) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810643) (lf 8560036937906308562980) (lf 1810643) (lf 1810643)) (lf 66528306077753)) (node (node (lf 1035927981531652230) (lf 900806791724777496) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15503794375) (lf 1144030862041153620) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 9002812842170206535722) (lf 15638241445) (lf 15638241445)) (lf 140204310388927)))) (node (node (node (node (lf 1089541) (lf 1157563659344281792) (lf 1089541) (lf 1089541)) (node (lf 127554691580040) (lf 864786790262095896) (lf 127554691580040) (lf 127554691580040)) (node (lf 8560262142083443769540) (lf 14161313828) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15503777959) (lf 16375513144) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 3391821) (lf 1155085) (lf 1155085)) (node (lf 133053122240658) (lf 1135019264605519896) (lf 133053122240658) (lf 133053122240658)) (node (lf 8781650092566125265038) (lf 74770817679368) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574767) (lf 1099008059235991612) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1812127763) (lf 3416479) (lf 1812127763) (lf 1812127763)) (node (lf 66524279136281) (lf 819747497601056808) (lf 66524279136281) (lf 66524279136281)) (node (lf 974919) (lf 90169885884436) (lf 974919) (lf 974919)) (lf 68727597867093)) (node (node (lf 6509813777) (lf 918813493921251344) (lf 6509813777) (lf 6509813777)) (node (lf 140200551833759) (lf 1144019866924613690) (lf 140200551833759) (lf 140200551833759)) (node (lf 761941) (lf 90163980468260) (lf 761941) (lf 761941)) (lf 8523849851))) (node (node (node (lf 13221666949) (lf 3490073) (lf 13221666949) (lf 13221666949)) (node (lf 7315218445) (lf 954862082686615576) (lf 7315218445) (lf 7315218445)) (node (lf 59928551710733) (lf 14966882372) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803301) (lf 127557308317776) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1171471) (lf 3490133) (lf 1171471) (lf 1171471)) (node (lf 64325255864357) (lf 139646433230872) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192781) (lf 90169349013516) (lf 62128917192781) (lf 62128917192781)) (lf 132507191861423)) (node (node (lf 98966046916740) (lf 107212987154456) (lf 98966046916740) (lf 98966046916740)) (node (lf 94905178115550791936065562) (lf 864786790262194222) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1630359) (lf 97866467393556) (lf 1630359) (lf 1630359)) (lf 136905641205973)) (node (node (lf 88255274414891845003001860) (lf 7084306408210998558736) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 2097345) (lf 8855365002464456196160) (lf 2097345) (lf 2097345)) (node (lf 12986944728738600517712) (lf 129753513033766) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 114852565098911132447113276))) (node (node (node (lf 11208417415) (lf 3162419) (lf 11208417415) (lf 11208417415)) (node (lf 61026049777679) (lf 1144014369366392856) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323589) (lf 134155384815676) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976939) (lf 140749434191922) (lf 7449976939) (lf 7449976939))) (node (node (lf 113811198713999) (lf 3514795) (lf 113811198713999) (lf 113811198713999)) (node (lf 134152566751380) (lf 819741997492781086) (lf 134152566751380) (lf 134152566751380)) (node (lf 132505178579145) (lf 17181016076) (lf 132505178579145) (lf 132505178579145)) (lf 62129856913489)) (node (node (lf 31337759301641) (lf 131954482479128) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389107765) (lf 9150404814656219037748) (lf 8389107765) (lf 8389107765)) (node (lf 16711885001) (lf 1062930883168141332) (lf 16711885001) (lf 16711885001)) (lf 8523800631)) (node (node (lf 96218610196615) (lf 927820694518611984) (lf 96218610196615) (lf 96218610196615)) (node (lf 125908377247941) (lf 954875277631717452) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 11408998442) (lf 1990851) (lf 1990851)) (lf 14093884496544902529118))) (node (node (node (lf 756683911430455428) (lf 3375425) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1071961176664260774) (lf 1080969471201902616) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535523139599) (lf 8560027915313891016712) (lf 44535523139599) (lf 44535523139599)) (node (lf 8389501005) (lf 17180360760) (lf 8389501005) (lf 8389501005))) (node (node (lf 1140973577) (lf 3457393) (lf 1140973577) (lf 1140973577)) (node (lf 135802505322663) (lf 9371810767442782191646) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762089264516544363790356) (lf 747675607495917582) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1085498367919587536)) (node (node (lf 4093812749) (lf 109964249792584) (lf 4093812749) (lf 4093812749)) (node (lf 69823216705591) (lf 100062001053750) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056415) (lf 8707628904894762926116) (lf 2056415) (lf 2056415)) (lf 13872496543862660726840)) (node (node (lf 57727112241189) (lf 86867861291032) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503777927) (lf 1144046255204073568) (lf 15503777927) (lf 15503777927)) (node (lf 16443547845) (lf 855777391849996330) (lf 16443547845) (lf 16443547845)) (lf 9445881518900173848766))))) (node (node (node (node (node (lf 1106053) (lf 141304358969585) (lf 1106053) (lf 1106053)) (node (lf 57728185999397) (lf 783718697226534936) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259970569) (lf 14161084424) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986864231) (lf 8560226092389193351210) (lf 7986864231) (lf 7986864231))) (node (node (lf 5033517067) (lf 3195205) (lf 5033517067) (lf 5033517067)) (node (lf 32439284441139) (lf 954873077803057176) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644900102929465358) (lf 8781397851398063046664) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091621) (lf 140753863868472) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 79724190736521) (lf 3252619) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107989974220062870) (lf 954849988864278558) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 134704470204565) (lf 9529950222) (lf 134704470204565) (lf 134704470204565)) (lf 16577896691)) (node (node (lf 999886538786652302) (lf 136352529055840) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823216672815) (lf 9298023804341949300790) (lf 69823216672815) (lf 69823216672815)) (node (lf 2056395) (lf 107763145932836) (lf 2056395) (lf 2056395)) (lf 141303956283625))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 129204361715851) (lf 95663954444312) (lf 129204361715851) (lf 129204361715851)) (node (lf 8560262142083443753096) (lf 11140751398) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642313) (lf 15570108476) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 106501) (lf 3457359) (lf 106501) (lf 106501)) (node (lf 64325255864371) (lf 1117005965339246616) (lf 64325255864371) (lf 64325255864371)) (node (lf 62127843434573) (lf 1044909887320457224) (lf 62127843434573) (lf 62127843434573)) (node (lf 110620845065368920025317422) (lf 1153052360450097232) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013756563) (lf 3359103) (lf 12013756563) (lf 12013756563)) (node (lf 35737953443865) (lf 8855301938875533361192) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827033) (lf 1153011674492731412) (lf 1827033) (lf 1827033)) (lf 112434528969722038816768052)) (node (node (lf 532497) (lf 1116971880478343184) (lf 532497) (lf 532497)) (node (lf 1144019871287591070) (lf 138546787385402) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 16980353237) (lf 1062939679261163556) (lf 16980353237) (lf 16980353237)) (lf 17114833147))) (node (node (node (lf 2617319431) (lf 3359007) (lf 2617319431) (lf 2617319431)) (node (lf 1351112876378849292) (lf 1144013269854748696) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 100344827939109294114947140) (lf 15973638254) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108474212521) (lf 130857453863016) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 43433863667727) (lf 3473751) (lf 43433863667727) (lf 43433863667727)) (node (lf 64324987297813) (lf 1144050653250650136) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843385361) (lf 765688906493804556) (lf 62127843385361) (lf 62127843385361)) (lf 140203773452463)) (node (node (lf 1237015) (lf 13086703640) (lf 1237015) (lf 1237015)) (node (lf 4094124085) (lf 9371810776238875213870) (lf 4094124085) (lf 4094124085)) (node (lf 5973385289) (lf 134150351650836) (lf 5973385289) (lf 5973385289)) (lf 139104664330421)) (node (node (lf 125356406538405) (lf 810727104206766096) (lf 125356406538405) (lf 125356406538405)) (node (lf 1663171) (lf 1135012667535917120) (lf 1663171) (lf 1663171)) (node (lf 843811) (lf 1071947978161717286) (lf 843811) (lf 843811)) (lf 141304224719085))) (node (node (node (lf 40134926016521) (lf 3359031) (lf 40134926016521) (lf 40134926016521)) (node (lf 91277957943849737030778894) (lf 116553870163992) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306960629957) (lf 76974940848136) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 1098976173398392882) (lf 15906726059) (lf 15906726059))) (node (node (lf 113811198828687) (lf 3309929) (lf 113811198828687) (lf 113811198828687)) (node (lf 34638441930803) (lf 86867861520414) (lf 34638441930803) (lf 34638441930803)) (node (lf 1080978823360118928) (lf 1044912086343712780) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 1657386792527921232)) (node (node (lf 84628054252196339615170568) (lf 918841536971112478) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35738356244527) (lf 7822284277342989189172) (lf 35738356244527) (lf 35738356244527)) (node (lf 680011) (lf 9002866873271107174420) (lf 680011) (lf 680011)) (lf 17114783987)) (node (node (lf 100617059360903) (lf 1143993478645809168) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412634141899923931268) (lf 9372081008709192351820) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 129753781469226) (lf 7852630117) (lf 7852630117)) (lf 141304358985975)))) (node (node (node (node (lf 1138823) (lf 141304224751809) (lf 1138823) (lf 1138823)) (node (lf 92919941079177) (lf 954855485616750616) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527523827993837576) (lf 14966423564) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16577798375) (lf 134152364916786) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 3375433) (lf 13624254603) (lf 13624254603)) (node (lf 100617462112403) (lf 1135017065582231576) (lf 100617462112403) (lf 100617462112403)) (node (lf 131405532717255) (lf 9127297032) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135039063399416036) (lf 936856480001851452) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 936828446616682632) (lf 3449251) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772813337) (lf 1144001175227203614) (lf 31339772813337) (lf 31339772813337)) (node (lf 9002984002601856041108) (lf 134149948997646) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577880243)) (node (node (lf 8191210140077751713934) (lf 756683904919994384) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691372703) (lf 1080963973644025910) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810525) (lf 130852890460196) (lf 1810525) (lf 1810525)) (lf 9445854497302812360920))) (node (node (node (lf 10000343173) (lf 3326217) (lf 10000343173) (lf 10000343173)) (node (lf 15704875146) (lf 1144009971319816216) (lf 15704875146) (lf 15704875146)) (node (lf 13893214411) (lf 14966669354) (lf 13893214411) (lf 13893214411)) (node (lf 108807456308923179341512744) (lf 2097212) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 112709673787525) (lf 3244369) (lf 112709673787525) (lf 112709673787525)) (node (lf 29140480991253) (lf 1080980466318344216) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523123217) (lf 78074720927756) (lf 44535523123217) (lf 44535523123217)) (lf 132507192090831)) (node (node (lf 5704458261) (lf 3473791) (lf 5704458261) (lf 5704458261)) (node (lf 94298575369917379513745432) (lf 1080956277062631464) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1728711) (lf 8707610881700160389140) (lf 1728711) (lf 1728711)) (lf 136905641320629)) (node (node (lf 6510092313) (lf 6641539514444890226704) (lf 6510092313) (lf 6510092313)) (node (lf 4362592313) (lf 7600959383852160712768) (lf 4362592313) (lf 4362592313)) (node (lf 778319) (lf 765703200144965670) (lf 778319) (lf 778319)) (lf 17114816747))) (node (node (node (lf 9597689991) (lf 3326247) (lf 9597689991) (lf 9597689991)) (node (lf 34637770743847) (lf 918834384642424856) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912724082885) (lf 97862105366578) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835670185) (lf 17181802604) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 96216999387275) (lf 3490139) (lf 96216999387275) (lf 96216999387275)) (node (lf 93091568025198314593222676) (lf 6715398556030482104350) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 101553901350691461164236816) (lf 104463000387596) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 8855513644349823500462)) (node (node (lf 3691175943) (lf 109964249595928) (lf 3691175943) (lf 3691175943)) (node (lf 8389107771) (lf 954858784957300782) (lf 8389107771) (lf 8389107771)) (node (lf 8120967257) (lf 8707664924895688933396) (lf 8120967257) (lf 8120967257)) (lf 9298276040563618382004)) (node (node (lf 1368103) (lf 7527136352371890192400) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 8855355999663247949896) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 1044926379994873894) (lf 1990885) (lf 1990885)) (lf 9445872513900345131228))) (node (node (node (lf 79791760605864921497911300) (lf 3178809) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 105015105904783) (lf 138546787074072) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854109071898132676) (lf 81372987424776) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846250155) (lf 9003074055346641010738) (lf 16846250155) (lf 16846250155))) (node (node (lf 7600842271574581174410) (lf 3244399) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 65425170161703) (lf 7379562407478526738462) (lf 65425170161703) (lf 65425170161703)) (node (lf 1745107) (lf 1153035863212032012) (lf 1745107) (lf 1745107)) (lf 141303419363561)) (node (node (lf 3959676955) (lf 95663954444323) (lf 3959676955) (lf 3959676955)) (node (lf 35738356211743) (lf 918833286473154612) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007643) (lf 9003074038853966594068) (lf 1007643) (lf 1007643)) (lf 16577781943)) (node (node (lf 1035927981531660455) (lf 819741997224149016) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 5302198343) (lf 1080980466318442580) (lf 5302198343) (lf 5302198343)) (node (lf 15906709733) (lf 801734195918815274) (lf 15906709733) (lf 15906709733)) (lf 141304358953151)))) (node (node (node (node (lf 1597579) (lf 1157564759124410560) (lf 1597579) (lf 1597579)) (node (lf 92919873962120) (lf 810743593928343576) (lf 92919873962120) (lf 92919873962120)) (node (lf 114912455598217) (lf 14966489108) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 15570108472) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476885643) (lf 3490121) (lf 11476885643) (lf 11476885643)) (node (lf 133053122248883) (lf 112156629106712) (lf 133053122248883) (lf 133053122248883)) (node (lf 8781650092566125297862) (lf 129751499767816) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135039063399366860) (lf 1071971067906097212) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 114358941221000) (lf 3219847) (lf 114358941221000) (lf 114358941221000)) (node (lf 66524816023607) (lf 810740298346299432) (lf 66524816023607) (lf 66524816023607)) (node (lf 974937) (lf 1071934784022183950) (lf 974937) (lf 974937)) (lf 68727597867123)) (node (node (lf 794655) (lf 79168729710608) (lf 794655) (lf 794655)) (node (lf 140200686117023) (lf 9372080996614564446262) (lf 140200686117023) (lf 140200686117023)) (node (lf 794717) (lf 801730897652367396) (lf 794717) (lf 794717)) (lf 1153058410315186392))) (node (node (node (lf 11074117765) (lf 3326223) (lf 11074117765) (lf 11074117765)) (node (lf 7315218469) (lf 900818886352863256) (lf 7315218469) (lf 7315218469)) (node (lf 13893197963) (lf 1728572) (lf 13893197963) (lf 13893197963)) (node (lf 136904835915977) (lf 129755526299716) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112159850864778) (lf 3391829) (lf 112159850864778) (lf 112159850864778)) (node (lf 33538930286613) (lf 131948912312344) (lf 33538930286613) (lf 33538930286613)) (node (lf 53331750395977) (lf 666609714423037964) (lf 53331750395977) (lf 53331750395977)) (lf 132507192058031)) (node (node (lf 5704687637) (lf 878294295977984016) (lf 5704687637) (lf 5704687637)) (node (lf 94905178124558541550665770) (lf 819750793585803310) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2023647) (lf 765693304271880212) (lf 2023647) (lf 2023647)) (lf 139104933028069)) (node (node (lf 417827) (lf 9150296708473952649232) (lf 417827) (lf 417827)) (node (lf 17181450430) (lf 918839883542921280) (lf 17181450430) (lf 17181450430)) (node (lf 2089183) (lf 11140562982) (lf 2089183) (lf 2089183)) (lf 14020088513050675347548))) (node (node (node (lf 10134610055) (lf 3506477) (lf 10134610055) (lf 10134610055)) (node (lf 61027123585067) (lf 1080963973643681816) (lf 61027123585067) (lf 61027123585067)) (node (lf 112713566560397) (lf 104459175182396) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150634525732254580904) (lf 855781789896474674) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113809185431687) (lf 3440993) (lf 113809185431687) (lf 113809185431687)) (node (lf 134702322458773) (lf 7822203200455068467230) (lf 134702322458773) (lf 134702322458773)) (node (lf 132505178595529) (lf 129751768203276) (lf 132505178595529) (lf 132505178595529)) (lf 1974385)) (node (node (lf 12282224791) (lf 6442737688) (lf 12282224791) (lf 12282224791)) (node (lf 532541) (lf 1144009971320225838) (lf 532541) (lf 532541)) (node (lf 8120901657) (lf 1062930883168108564) (lf 8120901657) (lf 8120901657)) (lf 2023543)) (node (node (lf 88859811084653856798556166) (lf 7527172381168909221904) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377215173) (lf 1144024264971386952) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892547) (lf 8560226090190170095654) (lf 1892547) (lf 1892547)) (lf 1139548161054703836))) (node (node (node (lf 92918464454789) (lf 3506491) (lf 92918464454789) (lf 92918464454789)) (node (lf 131403384938639) (lf 927847081589604376) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 738665109437841416) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930637) (lf 129749620326456) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9346855575561) (lf 3375473) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407757334) (lf 864777996316704798) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1744981) (lf 90169483231246) (lf 1744981) (lf 1744981)) (lf 141303419347153)) (node (node (lf 172045) (lf 107214598307894) (lf 172045) (lf 172045)) (node (lf 69823350956063) (lf 1135006070466150452) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810635) (lf 8781397866791225835556) (lf 1810635) (lf 1810635)) (lf 13872496543863466164312)) (node (node (lf 1384489) (lf 918821190502694936) (lf 1384489) (lf 1384489)) (node (lf 13490512007) (lf 9372081013107238862932) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 93462515351594) (lf 16443613413) (lf 16443613413)) (lf 9445881521099734106334)))) (node (node (node (node (lf 872488965) (lf 3195139) (lf 872488965) (lf 872488965)) (node (lf 127554691563656) (lf 900815587817930776) (lf 127554691563656) (lf 127554691563656)) (node (lf 7969930299079227113608) (lf 14966620196) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9076870068535266164902) (lf 2097208) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5167489035) (lf 3457357) (lf 5167489035) (lf 5167489035)) (node (lf 1482805) (lf 1144026463994478616) (lf 1482805) (lf 1482805)) (node (lf 8781650092016033906830) (lf 1044909887320424456) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856700463) (lf 140753326932028) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10134659219) (lf 3441021) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542169) (lf 9150404808059149271080) (lf 35737953542169) (lf 35737953542169)) (node (lf 581655) (lf 6567779561946705330196) (lf 581655) (lf 581655)) (lf 68727597867061)) (node (node (lf 6510092319) (lf 927820693310210064) (lf 6510092319) (lf 6510092319)) (node (lf 140200551768223) (lf 1080973869248479290) (lf 140200551768223) (lf 140200551768223)) (node (lf 8389369933) (lf 1044925280483213348) (lf 8389369933) (lf 8389369933)) (lf 8389615675))) (node (node (node (lf 13221798021) (lf 3375389) (lf 13221798021) (lf 13221798021)) (node (lf 4093943821) (lf 98962489376792) (lf 4093943821) (lf 4093943821)) (node (lf 59928820162629) (lf 14161674320) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388489) (lf 129756331606096) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 25840603766799) (lf 3539285) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325255864341) (lf 1117024657037197336) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395921) (lf 738667308729532428) (lf 53331750395921) (lf 53331750395921)) (lf 140203773485263)) (node (node (lf 116558232961156) (lf 107213658325016) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738222026805) (lf 95663954542638) (lf 35738222026805) (lf 35738222026805)) (node (lf 2023575) (lf 9932570644) (lf 2023575) (lf 2023575)) (lf 136905641205941)) (node (node (lf 99517145063557) (lf 7527028265980833103888) (lf 99517145063557) (lf 99517145063557)) (node (lf 565315) (lf 954868680561950784) (lf 565315) (lf 565315)) (node (lf 843877) (lf 130853024677926) (lf 843877) (lf 843877)) (lf 14020088509751603462204))) (node (node (node (lf 13356032135) (lf 3375413) (lf 13356032135) (lf 13356032135)) (node (lf 61027123585039) (lf 105557411708952) (lf 61027123585039) (lf 61027123585039)) (node (lf 114912724033677) (lf 17181597756) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742763) (lf 855781789896507442) (lf 7315742763) (lf 7315742763))) (node (node (lf 96217938911371) (lf 3162467) (lf 96217938911371) (lf 96217938911371)) (node (lf 1098977826827436180) (lf 7084369466302363254814) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 114912724066449) (lf 140746884055052) (lf 114912724066449) (lf 114912724066449)) (lf 62129722695761)) (node (node (lf 1677893641) (lf 136352529055768) (lf 1677893641) (lf 1677893641)) (node (lf 8389107765) (lf 9371765743541136310324) (lf 8389107765) (lf 8389107765)) (node (lf 136354006204616) (lf 1071938082557100052) (lf 136354006204616) (lf 136354006204616)) (lf 16712130803)) (node (node (lf 127005338443943) (lf 954842292282884112) (lf 127005338443943) (lf 127005338443943)) (node (lf 117111747289221) (lf 1080976068271931468) (lf 117111747289221) (lf 117111747289221)) (node (lf 1089999768121016514) (lf 104465013653546) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 14093884496544902398014))) (node (node (node (lf 900799099506311300) (lf 3408193) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1071952929991475342) (lf 1116998268757737496) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 61028331806735) (lf 9002749773083725561864) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016824881924623630630988) (lf 1071961172301299768) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 44531361898505) (lf 3482023) (lf 44531361898505) (lf 44531361898505)) (node (lf 855784546461073558) (lf 900806793335734302) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 102762974726248130400632852) (lf 8781397854696597929998) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1153054011731837136)) (node (node (lf 10478164998019837231116) (lf 112163273048140) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 34638576082975) (lf 1135007169977466934) (lf 34638576082975) (lf 34638576082975)) (node (lf 1826971) (lf 97867541135396) (lf 1826971) (lf 1826971)) (lf 13872496542763149099064)) (node (node (lf 31338833174537) (lf 1080950779503951896) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486430125394151096454) (lf 1135043453861691488) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547813) (lf 936842186350624810) (lf 16443547813) (lf 16443547813)) (lf 9408965512754617893054))))) (node (node (node (node (node (lf 1138821) (lf 141304358969537) (lf 1138821) (lf 1138821)) (node (lf 57727112224777) (lf 819747494782369816) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 122604673794056) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927751) (lf 1153049059365027882) (lf 7449927751) (lf 7449927751))) (node (node (lf 9597722763) (lf 3227973) (lf 9597722763) (lf 9597722763)) (node (lf 32439284424723) (lf 109957605818392) (lf 32439284424723) (lf 32439284424723)) (node (lf 100949364644900102929432590) (lf 93467615510536) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057823949) (lf 936853181466918972) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 114908697059469) (lf 3375481) (lf 114908697059469) (lf 114908697059469)) (node (lf 9076653868811560468630) (lf 1080950779504492574) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834406084) (lf 107761669537806) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16846332147)) (node (node (lf 999903581552459926) (lf 138551552344160) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823216672799) (lf 9371810780636921724982) (lf 69823216672799) (lf 69823216672799)) (node (lf 1663131) (lf 114360215797796) (lf 1663131) (lf 1663131)) (lf 141303956283609))) (node (node (node (lf 2483200005) (lf 3178761) (lf 2483200005) (lf 2483200005)) (node (lf 11678343306) (lf 1080959575597105176) (lf 11678343306) (lf 11678343306)) (node (lf 1663051) (lf 14161330214) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 15838576700) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5167489029) (lf 3490127) (lf 5167489029) (lf 5167489029)) (node (lf 33538661834789) (lf 1135020364117164056) (lf 33538661834789) (lf 33538661834789)) (node (lf 44535523155985) (lf 1062924286098374664) (lf 44535523155985) (lf 44535523155985)) (lf 110621361578709332567638062)) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023593) (lf 9150449844055423057960) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777863) (lf 747678905762365460) (lf 1777863) (lf 1777863)) (lf 112434676543674628493180980)) (node (node (lf 794641) (lf 1134986279256260624) (lf 794641) (lf 794641)) (node (lf 1144019320927797406) (lf 139646433230906) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 16980353229) (lf 1098968476816998436) (lf 16980353229) (lf 16980353229)) (lf 16980599027))) (node (node (node (lf 1543626759) (lf 3326245) (lf 1543626759) (lf 1543626759)) (node (lf 1351139265865924620) (lf 100059450884120) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 100344237589254090412032012) (lf 15973736558) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803273) (lf 17181769832) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 81605370723237347941498886) (lf 3490135) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93089501971846011145191444) (lf 1144052852273938456) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62128917192721) (lf 8707628891700623392780) (lf 62128917192721) (lf 62128917192721)) (lf 140203773255855)) (node (node (lf 3691192343) (lf 105557411520536) (lf 3691192343) (lf 3691192343)) (node (lf 4094124085) (lf 900815589428756526) (lf 4094124085) (lf 4094124085)) (node (lf 8120901717) (lf 17181081620) (lf 8120901717) (lf 8120901717)) (lf 134705544077493)) (node (node (lf 125355601207428) (lf 819734303461523472) (lf 125355601207428) (lf 125355601207428)) (node (lf 1613893) (lf 1144019866924875840) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 140748628885542) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304224719069))) (node (node (node (lf 40134926082057) (lf 3408183) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015105904807) (lf 6442926104) (lf 105015105904807) (lf 105015105904807)) (node (lf 121509793800333) (lf 630578718649188360) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846282987) (lf 140749434224690) (lf 16846282987) (lf 16846282987))) (node (node (lf 6420178585566483398790) (lf 3342697) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339772796967) (lf 1116979577060016158) (lf 31339772796967) (lf 31339772796967)) (node (lf 1080978823360086160) (lf 1062926485121630220) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 132507192107241)) (node (node (lf 1269787) (lf 107212987695134) (lf 1269787) (lf 1269787)) (node (lf 35738356244511) (lf 864790090944610356) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007699) (lf 1153025968144105492) (lf 1007699) (lf 1007699)) (lf 16577880247)) (node (node (lf 127005875364007) (lf 756691601501437976) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670170696942895236) (lf 954876377143345230) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 130853293113386) (lf 7315693637) (lf 7315693637)) (lf 141304358985967)))) (node (node (node (node (lf 1204359) (lf 141304224686273) (lf 1204359) (lf 1204359)) (node (lf 128104447402149) (lf 92365419511832) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485877768) (lf 140746884276236) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 17181327410) (lf 15638257863) (lf 15638257863))) (node (node (lf 10403045515) (lf 3408201) (lf 10403045515) (lf 10403045515)) (node (lf 133602945179827) (lf 1144024264971190296) (lf 133602945179827) (lf 133602945179827)) (node (lf 113813078204559) (lf 107761266884616) (lf 113813078204559) (lf 113813078204559)) (node (lf 1080994218402152652) (lf 1044942872669356092) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 936828446616682632) (lf 3473785) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 66524279136309) (lf 7084333443002902364200) (lf 66524279136309) (lf 66524279136309)) (node (lf 9003002017000365523092) (lf 17181032462) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16846315699)) (node (node (lf 253977) (lf 783705503086870544) (lf 253977) (lf 253977)) (node (lf 140200686117047) (lf 1116992771199860790) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321749) (lf 134151425392676) (lf 6510321749) (lf 6510321749)) (lf 1153058410315284712))) (node (node (node (lf 11074084997) (lf 3211535) (lf 11074084997) (lf 11074084997)) (node (lf 128654538793098) (lf 819754091852234776) (lf 128654538793098) (lf 128654538793098)) (node (lf 15772262603) (lf 14161428530) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803303) (lf 129755123646526) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 79174300680324) (lf 3293521) (lf 79174300680324) (lf 79174300680324)) (node (lf 64324987412517) (lf 1117009263874179096) (lf 64324987412517) (lf 64324987412517)) (node (lf 62128917192783) (lf 639588116927201292) (lf 62128917192783) (lf 62128917192783)) (lf 132507192090799)) (node (node (lf 46732801155093) (lf 3506559) (lf 46732801155093) (lf 46732801155093)) (node (lf 33539064487979) (lf 1116985074618466344) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023635) (lf 8781397857995132813332) (lf 2023635) (lf 2023635)) (lf 139104664576213)) (node (node (lf 303139) (lf 7084261372214724771856) (lf 303139) (lf 303139)) (node (lf 4362575929) (lf 900825485033406528) (lf 4362575929) (lf 4362575929)) (node (lf 1040479) (lf 7010528451209908797478) (lf 1040479) (lf 1040479)) (lf 1144052860663513322))) (node (node (node (lf 10134560903) (lf 3457321) (lf 10134560903) (lf 10134560903)) (node (lf 25841409253391) (lf 927841584031383576) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323595) (lf 122607492366386) (lf 130306155323595) (lf 130306155323595)) (node (lf 9150666052579048063176) (lf 134156391448686) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 113809185431691) (lf 3318163) (lf 113809185431691) (lf 113809185431691)) (node (lf 99517816152213) (lf 783713200473751582) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912858317001) (lf 107761535320076) (lf 114912858317001) (lf 114912858317001)) (lf 9372026984762365821102)) (node (node (lf 10671546515) (lf 112163272884248) (lf 10671546515) (lf 10671546515)) (node (lf 8389107771) (lf 1080959575597514798) (lf 8389107771) (lf 8389107771)) (node (lf 6510288921) (lf 9002812830075578630164) (lf 6510288921) (lf 6510288921)) (lf 9150688575524852891828)) (node (node (lf 30239724216359) (lf 7600923328666862616592) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747322053) (lf 927851480844189768) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 1062940778772791334) (lf 1876163) (lf 1876163)) (lf 1153060609606975724))) (node (node (node (lf 92918464454791) (lf 3359035) (lf 92918464454791) (lf 92918464454791)) (node (lf 131404458746027) (lf 139646432919576) (lf 131404458746027) (lf 131404458746027)) (node (lf 8117504253868195217548) (lf 666607515668217864) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15772246187) (lf 104457765879864) (lf 15772246187) (lf 15772246187))) (node (node (lf 7600842271574581174406) (lf 3285391) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 93694038668630720082395158) (lf 7527136360068471586846) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728707) (lf 1153049057351761932) (lf 1728707) (lf 1728707)) (lf 141303419363537)) (node (node (lf 10671579283) (lf 95663954616366) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956087) (lf 954862083492184116) (lf 69823350956087) (lf 69823350956087)) (node (lf 104576584825608356753915930) (lf 91270471270436) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9372063017957968363702)) (node (node (lf 1035923583082487942) (lf 86865311154200) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5302181895) (lf 1117009263874277460) (lf 5302181895) (lf 5302181895)) (node (lf 16443580645) (lf 801734196187250730) (lf 16443580645) (lf 16443580645)) (lf 141304358887615)))) (node (node (node (node (lf 1597587) (lf 1157564759124345024) (lf 1597587) (lf 1597587)) (node (lf 127554691580068) (lf 819750793317302296) (lf 127554691580068) (lf 127554691580068)) (node (lf 128106595131529) (lf 122605479100436) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 15838576696) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 3162443) (lf 13624500363) (lf 13624500363)) (node (lf 1089971177462849682) (lf 1080976068271767576) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8191291231262545068174) (lf 130851011411976) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 140751447654460) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 3375485) (lf 1204243) (lf 1204243)) (node (lf 31339772715033) (lf 7084369471799921393704) (lf 31339772715033) (lf 31339772715033)) (node (lf 729111) (lf 855761998687207438) (lf 729111) (lf 729111)) (lf 66528306159669)) (node (node (lf 2080579601) (lf 864770297587499024) (lf 2080579601) (lf 2080579601)) (node (lf 105015642808479) (lf 105559559241786) (lf 105015642808479) (lf 105015642808479)) (node (lf 6241820749) (lf 9002812838871671652388) (lf 6241820749) (lf 6241820749)) (lf 1153058410180968664))) (node (node (node (lf 13221601413) (lf 3408153) (lf 13221601413) (lf 13221601413)) (node (lf 4093992973) (lf 918833285130780696) (lf 4093992973) (lf 4093992973)) (node (lf 8634004080183119200394) (lf 1826876) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835915945) (lf 130855037943876) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 112159649513604) (lf 3424597) (lf 112159649513604) (lf 112159649513604)) (node (lf 64325524332597) (lf 136347495694360) (lf 64325524332597) (lf 64325524332597)) (node (lf 62127843418185) (lf 666609714691473420) (lf 62127843418185) (lf 62127843418185)) (lf 140203907735759)) (node (node (lf 117110136283283) (lf 878307490117713936) (lf 117110136283283) (lf 117110136283283)) (node (lf 94905178124558541550665754) (lf 7084369475098456277038) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826967) (lf 765693304540315668) (lf 1826967) (lf 1826967)) (lf 139104933028053)) (node (node (lf 1351717) (lf 9297870661063897497616) (lf 1351717) (lf 1351717)) (node (lf 17181450430) (lf 8855355995265201438784) (lf 17181450430) (lf 17181450430)) (node (lf 1826975) (lf 114360350015526) (lf 1826975) (lf 1826975)) (lf 14020088513050675216444))) (node (node (node (lf 11208351879) (lf 3359023) (lf 11208351879) (lf 11208351879)) (node (lf 61026049810447) (lf 1116992771199516696) (lf 61026049810447) (lf 61026049810447)) (node (lf 130305886871693) (lf 104459980488764) (lf 130305886871693) (lf 130305886871693)) (node (lf 9150666052579047833768) (lf 1062947375842525234) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 96217938927759) (lf 3473761) (lf 96217938927759) (lf 96217938927759)) (node (lf 99517749035156) (lf 783713203023888414) (lf 99517749035156) (lf 99517749035156)) (node (lf 114912858284177) (lf 130851279847436) (lf 114912858284177) (lf 114912858284177)) (lf 62129856946281)) (node (node (lf 12282159239) (lf 6442999832) (lf 12282159239) (lf 12282159239)) (node (lf 8389140541) (lf 7084369478396991160372) (lf 8389140541) (lf 8389140541)) (node (lf 14564368585) (lf 1098959680723943444) (lf 14564368585) (lf 14564368585)) (lf 8523817079)) (node (node (lf 88859811120682653817520134) (lf 7600977371862391160848) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111478853765) (lf 927853679867445324) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 97867943788586) (lf 1990891) (lf 1990891)) (lf 1153060609204256988))) (node (node (node (lf 110510650499205) (lf 3522875) (lf 110510650499205) (lf 110510650499205)) (node (lf 131404458745999) (lf 954868679756480536) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898083468) (lf 738665109706276872) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389533805) (lf 130849266171960) (lf 8389533805) (lf 8389533805))) (node (node (lf 1140973581) (lf 3408241) (lf 1140973581) (lf 1140973581)) (node (lf 105015642841255) (lf 8855301933377975222302) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135043605) (lf 738668408241160206) (lf 64327135043605) (lf 64327135043605)) (lf 141303419314385)) (node (node (lf 499733) (lf 13087014970) (lf 499733) (lf 499733)) (node (lf 34638576148527) (lf 1144013269855109172) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056413) (lf 93469494558756) (lf 2056413) (lf 2056413)) (lf 13872496543863466164280)) (node (node (lf 31338833174565) (lf 927828389891653656) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503843527) (lf 1117024657037197408) (lf 15503843527) (lf 15503843527)) (node (lf 15906676933) (lf 1071950177184972842) (lf 15906676933) (lf 15906676933)) (lf 9445881521099733975230)))) (node (node (node (node (lf 1409359877) (lf 3227907) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 918829986595848216) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 1004400584444756004) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 12751192124) (lf 1908841) (lf 1908841))) (node (node (lf 139277) (lf 3490125) (lf 139277) (lf 139277)) (node (lf 33538930286643) (lf 954876376337989656) (lf 33538930286643) (lf 33538930286643)) (node (lf 1712209) (lf 1062924286098341896) (lf 1712209) (lf 1712209)) (node (lf 69826438291535) (lf 140753461166140) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10403094675) (lf 3473789) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023605) (lf 900812289283145768) (lf 66524816023605) (lf 66524816023605)) (node (lf 974871) (lf 738671706507608084) (lf 974871) (lf 974871)) (lf 66528306044981)) (node (node (lf 204817) (lf 954842291477086224) (lf 204817) (lf 204817)) (node (lf 864796144030826654) (lf 116554675683386) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 761933) (lf 1098968476816965668) (lf 761933) (lf 761933)) (lf 8523833403))) (node (node (node (lf 7231862348606289805445) (lf 3391773) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7315365925) (lf 1080962874132037656) (lf 7315365925) (lf 7315365925)) (node (lf 44535388872717) (lf 14966980688) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388457) (lf 130855843250256) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 43432789811215) (lf 3359063) (lf 43432789811215) (lf 43432789811215)) (node (lf 33538661720085) (lf 1135039055815114776) (lf 33538661720085) (lf 33538661720085)) (node (lf 62127843418129) (lf 8707601870102859120652) (lf 62127843418129) (lf 62127843418129)) (lf 140203773485231)) (node (node (lf 116560313360530) (lf 107214061027352) (lf 116560313360530) (lf 116560313360530)) (node (lf 4362575931) (lf 1144009971319914542) (lf 4362575931) (lf 4362575931)) (node (lf 9076798002143725928598) (lf 9932603412) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 136905641074869)) (node (node (lf 125906229469349) (lf 756683908678221840) (lf 125906229469349) (lf 125906229469349)) (node (lf 614467) (lf 8855392024062220468288) (lf 614467) (lf 614467)) (node (lf 876647) (lf 17181229094) (lf 876647) (lf 876647)) (lf 141304224768245))) (node (node (node (lf 7305658333200028598407) (lf 3391797) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142112669538808283150) (lf 109955995090968) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130306960662733) (lf 17181696060) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040960235) (lf 936846584397135922) (lf 16040960235) (lf 16040960235))) (node (node (lf 113810124955787) (lf 3309923) (lf 113810124955787) (lf 113810124955787)) (node (lf 1098977826827436180) (lf 819742000042917918) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 132505178579089) (lf 855760899175579660) (lf 132505178579089) (lf 132505178579089)) (lf 13577312605488510992464)) (node (node (lf 3825410069) (lf 138551552344088) (lf 3825410069) (lf 3825410069)) (node (lf 1024061) (lf 864790088797077556) (lf 1024061) (lf 1024061)) (node (lf 761931) (lf 1098959680723976212) (lf 761931) (lf 761931)) (lf 17114800375)) (node (node (lf 100616656707719) (lf 1080943082923098128) (lf 100616656707719) (lf 100616656707719)) (node (lf 125908377182341) (lf 1117004865827766348) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315726437) (lf 107763548586026) (lf 7315726437) (lf 7315726437)) (lf 14093884496544365527102))) (node (node (node (lf 7379454313395251101828) (lf 3440961) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1071961176664260750) (lf 1135012667535654936) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 61028197556239) (lf 91268592222216) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104396091627) (lf 140750642249784) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5435957263) (lf 3506545) (lf 5435957263) (lf 5435957263)) (node (lf 1107989974220161190) (lf 918821191845249054) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 119311307415701) (lf 93468018163726) (lf 119311307415701) (lf 119311307415701)) (lf 1153054011731804368)) (node (node (lf 1302559) (lf 113262784675918) (lf 1302559) (lf 1302559)) (node (lf 69823216705583) (lf 1144014369366425654) (lf 69823216705583) (lf 69823216705583)) (node (lf 1728715) (lf 11006312484) (lf 1728715) (lf 1728715)) (lf 141303956300021)) (node (node (lf 57728185999399) (lf 1116979577059786776) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 1144050653250650208) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 1062942977796046890) (lf 15369543845) (lf 15369543845)) (lf 141304359002361))))) (node (node (node (node (node (lf 1204357) (lf 141304358904001) (lf 1204357) (lf 1204357)) (node (lf 57728185999369) (lf 92362869375000) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485877828) (lf 1004384090159480844) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927719) (lf 11945836594) (lf 7449927719) (lf 7449927719))) (node (node (lf 10403029131) (lf 3260741) (lf 10403029131) (lf 10403029131)) (node (lf 63225878470707) (lf 1080973869248479256) (lf 63225878470707) (lf 63225878470707)) (node (lf 100949364644899552838074382) (lf 7231889363602151653384) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091597) (lf 1062953972912341052) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 114908697043081) (lf 3408249) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737953558581) (lf 1116979577060327454) (lf 35737953558581) (lf 35737953558581)) (node (lf 8117540287063797563540) (lf 114358739402766) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16443662515)) (node (node (lf 999903581552459918) (lf 139651063988320) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823216607263) (lf 918834385984782390) (lf 69823216607263) (lf 69823216607263)) (node (lf 2056347) (lf 127554355527716) (lf 2056347) (lf 2056347)) (lf 136905641238745))) (node (node (node (lf 4630814725) (lf 3211529) (lf 4630814725) (lf 4630814725)) (node (lf 15704899755) (lf 1116988373152940056) (lf 15704899755) (lf 15704899755)) (node (lf 5302231115) (lf 11409186858) (lf 5302231115) (lf 5302231115)) (node (lf 62129453998121) (lf 15972810812) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 630797) (lf 3178833) (lf 630797) (lf 630797)) (node (lf 33538661834773) (lf 1144027563506122776) (lf 33538661834773) (lf 33538661834773)) (node (lf 53331750412361) (lf 8707745983091911983112) (lf 53331750412361) (lf 53331750412361)) (lf 110621361578709332299202606)) (node (node (lf 1220629) (lf 3408255) (lf 1220629) (lf 1220629)) (node (lf 66524816023577) (lf 918826689403387944) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023641) (lf 7674593213570546450452) (lf 2023641) (lf 2023641)) (lf 139104933028083)) (node (node (lf 794689) (lf 1143993478645219344) (lf 794689) (lf 794689)) (node (lf 1581121) (lf 1144052852273938490) (lf 1581121) (lf 1581121)) (node (lf 138553297895628) (lf 140748494700580) (lf 138553297895628) (lf 138553297895628)) (lf 16980599019))) (node (node (node (lf 2617368583) (lf 3162407) (lf 2617368583) (lf 2617368583)) (node (lf 1351139265865875468) (lf 864791188308672536) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 100344827939109294114947084) (lf 16376291444) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803241) (lf 130857722298476) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 81605370723245044590043146) (lf 3359067) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 93091568025198314593337364) (lf 7084306415907579953182) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 101553901283135817486237712) (lf 9395699724) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 9372026984762366017742)) (node (node (lf 3691175955) (lf 105557613084696) (lf 3691175955) (lf 3691175955)) (node (lf 68723570860085) (lf 918829987938271278) (lf 68723570860085) (lf 68723570860085)) (node (lf 5973385241) (lf 801722101559345172) (lf 5973385241) (lf 5973385241)) (lf 9298276040563618513108)) (node (node (lf 1026919682362613892) (lf 79171280125968) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 46734412161093) (lf 7600977402648716738632) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 855775192826740774) (lf 1892581) (lf 1892581)) (lf 141304224653533))) (node (node (node (lf 79790579942186610048679940) (lf 3424567) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218744414351) (lf 131948912001048) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886822541) (lf 78074452492296) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943819) (lf 1153025970157371442) (lf 16040943819) (lf 16040943819))) (node (node (lf 7600770206283894702214) (lf 3195245) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34638441930791) (lf 1134993975837933598) (lf 34638441930791) (lf 34638441930791)) (node (lf 1080978823225868432) (lf 1098955282677465100) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 141303419363565)) (node (node (lf 253979) (lf 1135014319085289502) (lf 253979) (lf 253979)) (node (lf 69823350956091) (lf 9150449850652492824628) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007691) (lf 1153029266679037972) (lf 1007691) (lf 1007691)) (lf 17114783975)) (node (node (lf 127005338427527) (lf 783713199668314136) (lf 127005338427527) (lf 127005338427527)) (node (lf 8412670172895966150788) (lf 1080977167783559246) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564549) (lf 134151828045866) (lf 7852564549) (lf 7852564549)) (lf 141304358985919)))) (node (node (node (node (lf 1597575) (lf 141303956250817) (lf 1597575) (lf 1597575)) (node (lf 128104447402121) (lf 1116985074618007576) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035271) (lf 14966439950) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257831) (lf 491576) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 3424585) (lf 11476787339) (lf 11476787339)) (node (lf 133602810945683) (lf 927853678659469336) (lf 133602810945683) (lf 133602810945683)) (node (lf 131405532717199) (lf 114358336749576) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135039063399416012) (lf 140750642249788) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 114358941237388) (lf 3506553) (lf 114358941237388) (lf 114358941237388)) (node (lf 35737953558569) (lf 7600842277067709333544) (lf 35737953558569) (lf 35737953558569)) (node (lf 729171) (lf 801718803024461838) (lf 729171) (lf 729171)) (lf 9224480056519836713138)) (node (node (lf 253969) (lf 810727101253746704) (lf 253969) (lf 253969)) (node (lf 106115691307167) (lf 1135007169977778230) (lf 106115691307167) (lf 106115691307167)) (node (lf 6510321741) (lf 17181212708) (lf 6510321741) (lf 6510321741)) (lf 1153058410315284696))) (node (node (node (lf 13221568645) (lf 3244303) (lf 13221568645) (lf 13221568645)) (node (lf 4093992997) (lf 98959939239960) (lf 4093992997) (lf 4093992997)) (node (lf 13758980235) (lf 1728568) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404873) (lf 134153170223166) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 918813498284261508) (lf 3342673) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64324987412501) (lf 1135023662652096536) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750412305) (lf 6124985642184786214924) (lf 53331750412305) (lf 53331750412305)) (lf 140203907735783)) (node (node (lf 3556941829) (lf 3539327) (lf 3556941829) (lf 3556941829)) (node (lf 67623924949035) (lf 1144006672785342504) (lf 67623924949035) (lf 67623924949035)) (node (lf 1728663) (lf 93468420816916) (lf 1728663) (lf 1728663)) (lf 139104664576181)) (node (node (lf 319523) (lf 711647912404434960) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 8855337980866691924032) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778271) (lf 8781415882289246978086) (lf 778271) (lf 778271)) (lf 2072701))) (node (node (node (lf 11208302727) (lf 3375405) (lf 11208302727) (lf 11208302727)) (node (lf 61026049810471) (lf 954863182198259736) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724082829) (lf 1099000916571226162) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579048063144) (lf 17181868148) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 87420906365063) (lf 3375457) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702322573477) (lf 7084333437505344225310) (lf 134702322573477) (lf 134702322573477)) (node (lf 132505178595533) (lf 114358605185036) (lf 132505178595533) (lf 132505178595533)) (lf 9372026984762097385646)) (node (node (lf 12282159251) (lf 113262784528408) (lf 12282159251) (lf 12282159251)) (node (lf 4362575925) (lf 1116988373153349678) (lf 4362575925) (lf 4362575925)) (node (lf 8120901705) (lf 1153019371074240532) (lf 8120901705) (lf 8120901705)) (lf 9298262528114529304756)) (node (node (lf 30239724199943) (lf 864770299735310352) (lf 30239724199943) (lf 30239724199943)) (node (lf 125907840344261) (lf 8855365006862502707272) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925351) (lf 1071947978161750054) (lf 1925351) (lf 1925351)) (lf 1153060609606975708))) (node (node (node (lf 110510650499207) (lf 3391803) (lf 110510650499207) (lf 110510650499207)) (node (lf 131403384971407) (lf 900825483422728216) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707800064226900869260) (lf 8707529810309797806088) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224444023324234301610) (lf 114354578489400) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7600842271574514024582) (lf 3309935) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 93696104730989123407855654) (lf 7600923336363444011038) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1990867) (lf 1153055654421626892) (lf 1990867) (lf 1990867)) (lf 141303419347177)) (node (node (lf 10671579275) (lf 107214061436974) (lf 10671579275) (lf 10671579275)) (node (lf 35738356146207) (lf 1080962874132398132) (lf 35738356146207) (lf 35738356146207)) (node (lf 1827037) (lf 747687702123823140) (lf 1827037) (lf 1827037)) (lf 2039929)) (node (node (lf 1035927981128999046) (lf 864777994168942616) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 13893181639) (lf 1135023662652194900) (lf 13893181639) (lf 13893181639)) (node (lf 15638241477) (lf 8781451913285289263146) (lf 15638241477) (lf 15638241477)) (lf 140204578824383)))) (node (node (node (node (lf 873778601320824964) (lf 1157564758855909568) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1044928033423917192) (lf 95661404307480) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107668971721) (lf 11006533668) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577781927) (lf 15972810808) (lf 16577781927) (lf 16577781927))) (node (node (lf 7453250302387237781643) (lf 3195211) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133052988022930) (lf 1117004865827602456) (lf 133052988022930) (lf 133052988022930)) (node (lf 8781650092566125297806) (lf 17180983304) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574799) (lf 140753058463804) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3422724115) (lf 3391869) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136297) (lf 7822239234749645635624) (lf 66524279136297) (lf 66524279136297)) (node (lf 680007) (lf 8560226076996030562318) (lf 680007) (lf 680007)) (lf 68727597867109)) (node (node (lf 6509813785) (lf 900799095143333904) (lf 6509813785) (lf 6509813785)) (node (lf 140200551833775) (lf 1135012667535654970) (lf 140200551833775) (lf 140200551833775)) (node (lf 8389369941) (lf 1153019372147982372) (lf 8389369941) (lf 8389369941)) (lf 2056315))) (node (node (node (lf 11074183301) (lf 3424537) (lf 11074183301) (lf 11074183301)) (node (lf 7315365931) (lf 927840484519739416) (lf 7315365931) (lf 7315365931)) (node (lf 1679437) (lf 14161576004) (lf 1679437) (lf 1679437)) (node (lf 128108608430249) (lf 17181474884) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 112159850864772) (lf 3473749) (lf 112159850864772) (lf 112159850864772)) (node (lf 31339638464533) (lf 138546787385368) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535388905489) (lf 6272631652368769122316) (lf 44535388905489) (lf 44535388905489)) (lf 140203907735727)) (node (node (lf 117110136283269) (lf 107212048171024) (lf 117110136283269) (lf 117110136283269)) (node (lf 94905178124558541550600218) (lf 819750796135940142) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023623) (lf 9002776801278559600660) (lf 2023623) (lf 2023623)) (lf 139104933028021)) (node (node (lf 3557105701) (lf 6420223621556246741008) (lf 3557105701) (lf 3557105701)) (node (lf 17181450430) (lf 927847082797678656) (lf 17181450430) (lf 17181450430)) (node (lf 6510288977) (lf 127554489745446) (lf 6510288977) (lf 6510288977)) (lf 14020088513050138345532))) (node (node (node (lf 13355835527) (lf 3457327) (lf 13355835527) (lf 13355835527)) (node (lf 34637770711055) (lf 1135007169977434136) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510062301381) (lf 122608700391484) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150666052578913616040) (lf 1098976173398360114) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113810124972175) (lf 3490145) (lf 113810124972175) (lf 113810124972175)) (node (lf 134152566751396) (lf 810734800788160542) (lf 134152566751396) (lf 134152566751396)) (node (lf 132505178595473) (lf 134149814779916) (lf 132505178595473) (lf 132505178595473)) (lf 62129856946257)) (node (node (lf 819742003734659206) (lf 13087014936) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 499765) (lf 819754094670823476) (lf 499765) (lf 499765)) (node (lf 16711885013) (lf 140747420925972) (lf 16711885013) (lf 16711885013)) (lf 8121147447)) (node (node (lf 100617059377319) (lf 918813495263854608) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907571875973) (lf 8855365009061525962828) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925315) (lf 11408965674) (lf 1925315) (lf 1925315)) (lf 2089087))) (node (node (node (lf 110512261177481) (lf 3350935) (lf 110512261177481) (lf 110512261177481)) (node (lf 855780147877691534) (lf 105559559241752) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1695823) (lf 7231862342004387381256) (lf 1695823) (lf 1695823)) (node (lf 7584194637) (lf 134148203708472) (lf 7584194637) (lf 7584194637))) (node (node (lf 44531361898509) (lf 3441009) (lf 44531361898509) (lf 44531361898509)) (node (lf 105015642742935) (lf 9150449838557864919070) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400632900) (lf 91268994875406) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1153054011731837160)) (node (node (lf 499725) (lf 107215269396544) (lf 499725) (lf 499725)) (node (lf 34638576148511) (lf 864791188308705334) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810587) (lf 765702100633337892) (lf 1810587) (lf 1810587)) (lf 13872496543863466033208)) (node (node (lf 22542605918217) (lf 954849988058529816) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893165191) (lf 1135039055815114848) (lf 13893165191) (lf 13893165191)) (node (lf 15906676901) (lf 1098971775351849002) (lf 15906676901) (lf 15906676901)) (lf 9445881521099197104318)))) (node (node (node (node (lf 4630585349) (lf 3293443) (lf 4630585349) (lf 4630585349)) (node (lf 3959808043) (lf 927837185984806936) (lf 3959808043) (lf 3959808043)) (node (lf 8560262138234951729288) (lf 122606552842276) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642343) (lf 13153894460) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5167521805) (lf 3359055) (lf 5167521805) (lf 5167521805)) (node (lf 31339638579237) (lf 113256140750872) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535523156041) (lf 882780298319200264) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438094895) (lf 140753863868476) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12013707411) (lf 3506557) (lf 12013707411) (lf 12013707411)) (node (lf 66524279119913) (lf 92365419659304) (lf 66524279119913) (lf 66524279119913)) (node (lf 103367511432038938879508502) (lf 738671706776043540) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 66528305913909)) (node (node (lf 532505) (lf 79171279847440) (lf 532505) (lf 532505)) (node (lf 1144019871287656622) (lf 131948912312378) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1024093) (lf 140748494667812) (lf 1024093) (lf 1024093)) (lf 8255332411))) (node (node (node (lf 1105927) (lf 3490077) (lf 1105927) (lf 1105927)) (node (lf 7315169293) (lf 1116991671687872536) (lf 7315169293) (lf 7315169293)) (node (lf 59928820162573) (lf 15839420524) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835899593) (lf 17181573200) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 43433863553039) (lf 3408215) (lf 43433863553039) (lf 43433863553039)) (node (lf 64325524299813) (lf 1144046255204073496) (lf 64325524299813) (lf 64325524299813)) (node (lf 62128917192777) (lf 91268860657676) (lf 62128917192777) (lf 62128917192777)) (lf 131407411798191)) (node (node (lf 954862087049461892) (lf 107214463729688) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362575931) (lf 7600923345159537033262) (lf 4362575931) (lf 4362575931)) (node (lf 1777753) (lf 104463537258516) (lf 1777753) (lf 1777753)) (lf 139104664461525)) (node (node (lf 125906229436549) (lf 7084333429808762830864) (lf 125906229436549) (lf 125906229436549)) (node (lf 1614019) (lf 1080969471202164800) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 91263492096038) (lf 942183) (lf 942183)) (lf 141304224768237))) (node (node (node (lf 1122313) (lf 3424565) (lf 1122313) (lf 1122313)) (node (lf 11142328850567594852390) (lf 112155286781976) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 121510062301325) (lf 1071984262045827155) (lf 121510062301325) (lf 121510062301325)) (node (lf 16846266603) (lf 1062947375842558002) (lf 16846266603) (lf 16846266603))) (node (node (lf 96217938911367) (lf 3342691) (lf 96217938911367) (lf 96217938911367)) (node (lf 134152566636692) (lf 9371765731446508404766) (lf 134152566636692) (lf 134152566636692)) (node (lf 132505178546321) (lf 882782497342455820) (lf 132505178546321) (lf 132505178546321)) (lf 1657386792662171728)) (node (node (lf 31337759285257) (lf 139651063988248) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564735) (lf 98962489425972) (lf 1564735) (lf 1564735)) (node (lf 1007709) (lf 140747420958740) (lf 1007709) (lf 1007709)) (lf 16712130791)) (node (node (lf 127005875314855) (lf 1116971880478933008) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172896167502018) (lf 1135019264605683788) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852597349) (lf 114360618450986) (lf 7852597349) (lf 7852597349)) (lf 14093884494345342271550))) (node (node (node (lf 900812293645844612) (lf 3522881) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071961176664227982) (lf 1144019866924613656) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100949364644900102929465414) (lf 747672308961034248) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057873101) (lf 1099008059235991608) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1140957193) (lf 3178869) (lf 1140957193) (lf 1140957193)) (node (lf 1107989974220161174) (lf 9371864810638310735902) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 134704738771093) (lf 765690006005432334) (lf 134704738771093) (lf 134704738771093)) (lf 1153054011597586640)) (node (node (lf 86441664369572064459407374) (lf 116561319559252) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216705567) (lf 864791190456238134) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056403) (lf 11006345252) (lf 2056403) (lf 2056403)) (lf 136905775554793)) (node (node (lf 57727112241161) (lf 1134993975837704216) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874309) (lf 1144052852273938528) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 140748897353770) (lf 7449944167) (lf 7449944167)) (lf 141304359002353))))))
set_option maxRecDepth 524288 in
private def p29965 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16b43aa9030a06740bc370501987064062818c6990dc21f7c817cf8b11e5409e2d990268a1313ac284502d8a2a144c179502b89d21514099871f0b3213ea7d8c4eb1f613d7e2758f5ea0530f3c23750278ffe1adc3fb48f991f623e2812c5a50d0e1f2a7e8c5890f963f443438434a0471d7c316878aa04336a467b82551b75407e31287788a0b0f4c282501d8b661ff43ae87f48a131cd42844ebd9b6e081c75e501b8b4a1f4280cc1cd05e5215e47d8856a02f16943e950158eee0bf617e8916a027154c2cf84e902561c6427d8ffb9ff61dda3a2d01105b21cc43a285daa02304dc09a8016a01f188c206500d8b461f4a805c42b0b11402635b881885fb246448342fb85f614ec17e5007907e236448f50058f361c6c801c3470f69400640383b49fcf1da42d988011fcd3ffe274871909f53ff606881109f2b15dc2b78f949ff73b2c4834ff9901a0ee27fbc7551ef13fd61788ff3866a21947f8c91910dd218e49288629fdf1af47f54fed9f16241245ec925117a147a7f5c7630ece176a43fc88110fd3fa649588a391f6228a7f3c7a30fe93f963a185a30f9d3aae3ab830d1d553f8e2a28fe18b3e13a438c87b502ea13ea75cc2831d713f7e2a786230ef13f762a484bf0b713f6e06b8ec29fb31e943e74fd789ae12627eac7610f1d3f4e31c85db1fa319f43d387ca9f9f17c40e14f699ed2248a7b0c5b507163d8402581889ec316d41c58f971ec205b400b45098b4614227e6c0d91d853f2e2c387ce90cf242c4334837921620da7e4c75f0eb6176a7e3c919122e1eda7e2c5b307261fd42c381849f871eac3d485da9f8300c409c8fbf802202d27dec4ef0f521c3a7ddc5eb0ca13be62758ef89f7309547134fb781ae12527dac4eb0b4214227d9c4eb0a113ec61e685049f5f1344215846c9f5b17ac3454fab884a11ca7d4c4eb0a09235e46c88d69e9f169432e86e51e9d3e9e08f82909f4b16cc1cd86b70ff13dc631c8f709f471af436185da9f371cac39d85da8e67200c3ae85b30e4e1ccc3d18f9a9f4320147cfc39307693e761418e5a9f371fcc7ccc6a90d5e176a7cbc5b507163e560a981849f2705bc064818290d322044344f918ab219143c94f8f9eea22ca7c6c8cf1f1724944914f898b4a1a1c3e84f8786aa3daa7c2c5ad0eb20db43ed4e6786ea399a7c1c75906da3de27c0c3ef08413dfe48c89169efb246c7bd84fa916b22d43da890b12353dee48588b49ef316b43cc8f6b0fb63dde48b8f759232249a41ac8b3123220d27b9c6090fe53b1e76389169ee31d742d9862d0bb61eac35487f29edf13ac39c8ecf0bb520f648c883c9edb235c46c890e9ed71e643da4f69924a20ea7b3c75d1ecb1cf47b1c5570f1d3d860b781849ebf16841e685068c2f186430b853c9ebb1da43fa4f298c323ca27adc5d502460a5a7acc04f03d93d5e01880b49073236441c4f5580623a9c0564f538bd6193a7a8c5ed0c9d3d3e2f5868c816f024c2c440b38166001405b4f4d83020e727a5c98b1e9306945064f47834226f27a2c6090d910b4608f82d11dd93d0e3b08f418ab2192c3c84f3f8b123a9c22980b49e7b02d479dc45508d2162279cc3f108413cde08f8f35806204e2799c60b0bb53cc61f980169e5f173c2ea81f1001a0a62796c00b002207c42e882989e57155429e4f2980b607ba3cac70705251e363c685270f293c9e32e868a9d67185402a8eb29e4b175414b4f238baa1b22790c669044d3c7e40583b29e3b099c02a82291e37173c0f8481b9036000278cc5f70d153c5e044822a9e2b022477d49018cd616221f3c3bf08ce0f9a42cc46308a216223eac91110b11f363e685750fa9015e02b853c91db0efc1f3488780b614f2392c6090ca10f2e1dd83cb0e4a221c47689009e27198c0e28f11800a08aa787c03303813c0e02a81ec91bf07a40f5800b1e05211e48888469043171441088de9e1b00cc0e44f0b806e3c262fd81c889230f0402b84910c260fea783c65f0cc21622782c15506053c0e2e782289e030efc01d85fd07c53bfe3f688169dfb0efc01d85fd07c93bee331822a9df3155c2854ef78b4211aa23ac00b045111be23a857308dd3bd62178470910b240c4424ef3807617f40e24ef1806602b2777c66d012a08aa776c707052d3bae14b8693800e0722347c68f0b921a4a0d8c1b1008e09340e94843924a210a774c6090c9903b62f7864c81d703ac00580ec940b0c94189832714093b9e18b8329148d3b96021860103a53b8e0478ee18cc608b276fc909121621f276ec90d112323ec44846578dea195632b85c70ca93b6e2d88ec09db309a476bc6690d953b5675a818b1da705bc00b442387e20fcc0f8441d8846149420e4ed18fd6205a767c6670cca1622766c8d11d9724644594ec982de025a763c91911a13b162138444914b10cc24d482390462292761c5b107de10ac26684949d830fbc24c4ebf885611aa75ecc7d191207f464846cf8cd208b2366c6cf0b9e1b3275dc76907453ae60b4834506693ade049822a899710041e484cb1106244c4544eb5829a05b40c54eb384e607c2758c5ed0c993abe34086890bb53ab618383611d570a0c178433b85060cec1634ea98aa60c643bb4b67830a05b409c4b599d522d645c0830b16cd3aa653d8a55060e28fa5acc31b06222d62753c08701161622752c0370391) (ReplayFast.packedGroup 6 0x443e3ac90a28c8319042ed510d8bfa23b2885c8a311a944262508fd2a20f18743b951058cba1a32881c04f042943962aa85a30d0e13647af83cd21c944061cc81849ff73fec27d50ff806a0f8a7f4c47f1fd21f6287ec53b030943ee0a9876907320bfa87cc58308e543de0ef876b0c3543d63b483990ff543a63aa90e8a1e7003409c50f1a0d61622877c6990fb943b63cc87d8a1d714743bb50e98d2e1f62873c5370f254396235846f085e438e01880aca1c310b42ed50df872a41d286eceaf085a11aa86dc765051a1c3a86cc5670fb1435e1ea841aa1ab176c21886ab0925434e4938f7f20f143462a9832120d9433e3cc90cd8eaa1f62865c011027143262e88746824b053c09250c7801601ea862c79d21871d543ed448f9d9e123c21a505186324142860c3ef0929408e811906b0f9d42fe217846ca17b14a40c550bb8be61a2a85cc0770c92044c088841d006a42de04280b49223055448850b580ee15643259092a167061c29d85870ff542c67f4847e993b056c64e50af87364072856c4f91d9623442dc50ab8ada24b247ec47f0dba208e41188fca1530fac80750a7829a005a852c75521471e643ed4f878ab2192c7c3841e824b0a2c09250a18e2219c43dc509f8856124a3a8c3eb09051d2e3a885cb0e9542760a68124a13722f445848c58c2a07c240fc81f118942063b487f4a0f717bc1f150798b3e1e6c1a687b4a0eb075c1814f0583ba3c1282ac0890169413e334822aa03300ec2fe81c89fc31e8c3f94fd7a1021fca7e9c42708fd3eae32584211f0f14dc3c84f719f523ecc09b83e29edf10ac24a4f618d320e0c3ef4ee7889a1622772c64b08393b563b0879096cf0fbc20c4925805600bc283405180a214f248cc3d91f51244e01b850a9223053c00b490b8f5e41ea484c5ab1f55240e3168fd291f71ca47b744cb900641d21ddc3bb099523c62c88fe091cf413c82a45e782a63d821e5c5e7079523962da8ed491bb16d45b348db8eb2406246cc8031ee10cee183833a919b0b0483c48818b623f5a3f0c59f1f0d0c961928ee6851307fc77241b383660a220e9c1af03a50f261dd83c8890316ac24044fb89d213ea27bc4e909ed16e62d485b88fb716b43ed417f8b5e05fa3eec5ad0fb91f662d687d8890f16b43f044858b56121a241c5ab090911fe2d5847e837316ac24141ad835a06e243ac88110e915b646c856c912f236444b483f91b220fa449c8d9112500064818000903b244c40e481b9226206a441c9131105232e48988e6913723ec44d484d91f6213245fc90b117d2326485890890bf242c42f48c19232230244cc9191131217648c885c90a3246442848c3924a230a436c92510d92156492885490ef21dc47848c790ee2392457c877115d222643b8888915b23344564831919a20c2414c8cd1051171648885c48853244421445c591b61712462c8dd0b8915b6465856c9187231c2b648c1919215b228fc8c30a3d22fe460851e912f231428f4895917e147a214c8950851207644b84288003207400041d5835e07527eec5a91fb93ec62aa85a11f611f7e2d687de9d531d5c75445058b4614127b9c5b31ee5409e3d190269db3185476c48a58b6222921efc3bf07bd0f961df83e48e1f13bc387412589e20492286c4eb0a19141e27585068a1713ac2854435878610d21f0c3bf07c10f8e1df83e2892b16c424a43fb87820fea24bc5b1092d124e2d88492893316c424c449b8b62126a3fdc5b30ff51fce2d987f28fef16cc3fb41898b6a06220c1c5b5030506162da81848feb16cc3fa47f98b661fe280ec7a320393f9e1c68fe69f7b1d8c7de4eb58b6a3ad284cc78f0f1a408c3ad8fd2a12f1eac3d486af1ee23e6c3c6418b8b6a062a84ac3f10a79424e1f784d5084142462ac8809211f19143c5508d8f461ff43e741878b6a061a845cfed0eed42260148078a10f0e647ca508589b6106a841c5d10c9d1416275873f0a093dce3b38f72a1031cfc3968f98a0ff19f47f5507d8b620fbc29e507b8fae1e6440a87b50c8a1c443c8507985760b0c6cc4f938b6a3e4a823c3c50835311e27a8c469efb1c847be488f8dc2411c447489d91b222727bec4e90b3e0d6c7be50779172247a7bec7b502663df283ac78f0f261cac7b850738192033c00b5071883a106c2f6860d0c9d3f862a58fe0a0df0c5c3ab8776a0db1d543cc859f06b61c6c7f0d0150f69245e483877291671d543cc85450e321ddc48389191166245c7f04edf9dbe0eba835c7a70f4a176a834c4d108d5419e2bb85870fa54196485888ea077202481d878ca0c71a0c831484191022102831c67d0bb541863d1839b204d417e39787411f3141763bc8905124724942d689230fb5416e39b878e9eeb1e742d683790eb21f6a437cf7510dd41663ce83791d71415e39b878c9f571b7423f86711f5541562d986b50fe61fdc29b8769073a03647eb4fb78b6a0fbc26a8fb6a0a70c5c828c7570ef13d762da83991eb9413e2da86b501ae1fcc29b8fd69d8316d4760504d8156005a760c0e31d8113e627484f8a0970fac20650498dc62424823c90b11ed14262ab85089e9f3d3c3e650458ffa410e3ae878ea08300dc09d503f85ae40e416c481f8002233440f503d89be044281dc6e50f9940e601b81c49173236445c489f924a227a81bc7370f9d40d601480aca063)) (q (ReplayFast.packedGroup 6 0x14642dc910b08fd49f6495892d1146235c23f85110b7149ee2a484bf124549e66648d7f047e389293bc66324eb17dc3465273806602d2938c1a113d5479e0d08a009b8306844fd4d9b9ae2479c5834d71832606844fe4c8186162e3263ccc811b3635c40fd8c78990337040fa82011901370664d81f71b8124ce4998969035224ea476c5a30b4a23b2937c5f50bf21f32927d24f040a07e463e524fa49e31c2936cd8f04763362935ce2324d3361c1178de0a2d719a48b54dfd9c46334411d8d869b47169434487d09af300ac03f4d7785be331608f8298997733146bb8cc3046632ea6bbc2391aed33166728da3046237f265eccbd046a08ec6bc4cbd998a08bc65e5267800a004409d52658006003409d52638a9612e48c7526183f235fa92fc013001202d292ec9830c4625e292dcddb1b0208bc70e52598bee071292bc98112f212a44be52558bf6070a6bbc23f1aed38363348f169a8b383470d82a305420a7c7278d451e16363a929ceb70b11313e6278778a4a34834089524f83fe35b2926c1a11429492e753920d015949264e0819d1445491e40083b6a48b00547f55243a3a6035c36552418bee070a91fc031027d48f62ce80a702f548ee305876ca34f1f5c62691a6a47329a438d8a6aa3e747cc2dc522f8a7205340a8922f092948de2c785b8a46b0e4c83952338b1e12e42dc523181c248be06e8016a45b00dc286522b806e00ec2835229879a46ca7ebc7d11fae1f3a2b1c56308fd489e0c485850a72126a912c5f30e9148867d492211f65488e7d98fa9023e488601c8138a43f137c3248420a43b137c780521b8c2e07c290cc53902a212542198016a42f16140c54f5f8aaa3d7a90ac5550841484e2e7864ca42315dc0c2520f900e3e7a906c031006a141a858c69f07d6109c8588486a0e747a4839520ba14e060a83fcc8502b634ba7ebc7a320fe3f5a904c21f1bb1481e0ec8276a0e741cc769d1e90312061c0a88ed2a40b3fac3fc52038196034400b520180e601b400b51ff806646728fec79b0f6947ee04280e8a3f3119c08951f79f863fbe3fa8fef0fed47d603b8110a3e73f7425c84c5095a28cc51a898f1fb628da8f8c79d124547be2c1846aa3db14a429c841ea3d70fdc0698494a36701dc8d951e982da05340c2509d82da42728e0c16b068e1e6c8e047bb8eee0bf43dd51e7831a2ad28f2c19d13bd238e52b828314d520a6315806b80d620a447150b989be42e28f1d05910de3dd28f0c16d0b11477e24484e2a3bb12848edc427037127160ce81a1138947660d08a4ea3af06740d089daa14f054485351d581aa061a8e0c28306ee3fcc8e051d3871e03540c451d18a4e14a47e2513fa27e1de28e7c3930fe9473635b86f6a3971e6c33987b6a393038c0c351c1829247028e3c5d50d1947161418377068e396a8e1c7211ac547061bb8eaaa37f164480a51bd8ada247a8ddc375043e3802137c225045609bc8dcc7ab0ff5218627d8861058d46de1378224a36b19e43db51b38c92137c20e50158e3640528d8c71b0e322db28d7d1af2362376411d8cc0a36308bc1188cc8a35f35fc65c82351ae946b611782331c4946ae7148cd7046a379a20bc54b082d46a606c8110a34f1d6452a51a59fda1de27c6c7df1f1a16e220bc5450aa62aa2207c417081e14f28d1c60d0c1614f22a1c5410a8e150c542454d955a15345f6519b9566466c58251778bda45da8d0c199032e263a8cfc22f1bd1248e49185b8a33b17dc0e4519b832a27728ccc0d70305465e4e18ad7032a28ea8cac5b50b660e928c9d0771ed5422e38d879921161f6a8c8c8d70b71463e3bb8c4f9eda16e2626c7550eae2962610c7550eae2e4260fc0050451307660e8c59183e0ab46264c1d9842313c15f8c1c98430aa41528c2090d321a44974861917221828c6c71f0e362aba80ad0152009462e3a087cca3131adc3fc4ebf8d0e3afa8c3c79906fe41e47bb87daa30b1adc3fb49239246233a0a0c5a50d0e11aa09ec141000e04f28c1c7190eed46062ac86450831425e3ae87f5212e1fe28bfc00500f545f61c483b2a2f71a643ef5179811e005a78ec08f1e3945de2f587cca2eb038c24d51738f323df28b8c6631e3145be3ce837d0fb545b64648ea8a2d702241145169899e125a8b3c3c30b111d4644f8750a2cb17ec3a35163901e3e428b0c6b50925457e3909002a2bb0e4436287f8a2b71d84402914b071a1e4c3fa87f90e7618247e151598fea1fe48a591578f261eac3d486090bda176a8aac37d21dd454e0478228a2a3075c10a46438c6e190c2ed514f8be619742ed514d83ae08628a5c8052085400e3cd9002a29309cc36551478c961e4a360ce3709ea351235dc6c10d76176a8a2c5f507c5450e0b780dd030545061fd853ca27f225c487513d8ba21d2289dc5f907bd248619a887590ea248289cc7050e9144de04280aca26b0c343bb513389aa44c61f78492a25f159c223507f8d0641fa896c427118544ae3ad870ea2531a1c26e86fe87c300d41f051278b0a11c282bc64720ad449601a85f907c9448e1f58fd2a243191c3c950ad8b1a150425983c72159447e0698016a23b191c3c6509987ca17d423840df9012426206dc0db01be005a88dc62920a5446606b81109d7f133c75f5117900644563ae879289971d7426551138ffa1e8c888c75d0fe5) (ReplayFast.packedGroup 6 0x16229ccc5b31dde02242c487ab04554e5e0eb8276a72b1c1c9b053938be617d42864c9d993a354a9c8c38d07614e3e21384a10d3e49f43ef43f387e610829c6c663044d4e2e2509236a23f201c1dc40d381a60442066c0cd223d4e269c4837f070e2cea9c4cba506f62d4a845c75521152c4e1908329162545b68b6891aa70f135c24b53858be61d1a9c1c3190eae23244338ea905e24e06388828105b14dfe1fb849aa6fb1ae406c84969e5716c41f78f2aa6f7023c13f5379843e37a2881d103043526ae0d489aaa6ef0fc430d5371a6e60d2c10f9370a6eb0df449153738f364daa881d10300f54dc643a8336a6df0dfc862536d871a40029b5c34b2369028633c80a1088d4da62508bb8a6cf0e4c06b8186a6cb0e4c408536387de10ca89ac75722694d862fd8748a6bf125c24d83ef09cd4d762aa907ca6b70e44923434386864d6610f8336a55717ec3e9477585fa1dd25bec36b06ca2df256fd2ab15be2ba29abc69b23b541268248778a25f157c8974305852e0c129aac6310c7a3f0a9a9cd89235a378a9a8c3c109da14f29a7cd8d1c9208cc6f34cd799ae13d4658534d8b92173c329534b9c3e360c11e8e32a5ef0fcc97b4e83a482070c2fd87ca9c23387c71484f51a790eae70d83ad1c550ea61d483ad075638721d4ce110752383a73ece831aae13d473e4adf86ca2b7a9a4c9271fe20cd23bdc4e90b2a23023bac7750a261dea9a3c2df05aa1c1c14c496792ce005a9a2c0d92687135486053418eaa1e7434b8fe8a67f0cf41d7533d82a60e540c4533b81b21b1424c51f589be47d299cc58503052b7e1b0836715bd4cde068806d0211472e2cd91ca84df023c1374535871214d2965c19125954aa61b692a897972f1c5e5528f895a4a3a94ac20325293d863ac8f60a0af05340c142b385760aca2a6c4170a9941462a990508853202482b43bd877a10a240ec3bd10392d9e2c68b669f0b1e647c25273811249ca880c15322011c2e38585d50ba21b2c38687fa9e170b4c78545058aaa141299ac79d06ce430a999cfdd097e235447c86e2a6631d9c3b18fc31f321fda795c4eb1e55123e25383eb08fd02462c48091091d4cbe16f82d50e0e1d1a1a0c34123954cb624d84e0a657202c39b87cca653203c1dc48b58e4222d28c8d191123d22d645a84fa8f67249c7bf87b2a64f0e2413f5325900a0e441db53238eaa47c2990c6c909354c7e3ab830d24c7163c931525da4ba260273ac1931ce94c763238218a63706344b25319833a24da98bc009002602b405a814189ba050298ac19d12ad4c4e0da8cbb047a32f20a0c3bf07860502988c4d726194c3e1df83c30b4a1a1c239530d87860f048b05181877e0f048c0530b8aae141a984c1a11291493e0cf89569ceb06344ab4dcf9cea0b946e74433819a10cc24a4c79900644425b3c5410b7115ae2698b668667493c63c4331866615ac19846418c6a1902983c6090cca176a8abc7f922ae1fd28dbc08f236d14d60eb8534981f30ac6228255181d4c169718c411e2a306e61a8c1b045e30aa962c00b015931662f687830ca5310661a8c1b047a31021f3c0350bea0f9a62bc9cf176612dc5d646ad8d661ab42ed4c15982a316427a8c56986330c496253038b6216d4980c003000a03ba97fc80f1b354bf60d28988a5f70894113800525dd4be60448ee0833727dc0cd8aa88513041c37c41af835e0a2297bc1d900b94bd608380aca5e708ac2eb8016a5e300cc92c52ef8b920712976c08904494bae2f892e980660712973c19f034e27e2972c60f03d54b8e6058c1b047630d2970c5b310264b7e3238814a5bb17c410892bd805a0712107c20f25794b6e2e7868ca5b31bd408852d78c1e3d4a603c17702ea301a96ac1a113fd4b4e0c98ab6a5a32c240c68ab69ea71bbc7a952cf87120ec2966c97703262582962d2c5259706340c98a76a593174c0f38016a58f183c0f74c31986230d2962c5b525872bcc0d089eea5832bc41e38aeaa54f4a9c57c52bf86fe2dda95ec60f2577013c0f752b9834229f295bc61503d514d6299853506054ad602a81e8967f0e1c5cc4ad18d2e2b4205ecb3f017a26fa959c60f03d94ac62b78523059a0b3c7d952af86be0ec2956c1a7034626ba955c37306da0d9c56c4ac783262b1a954c38506f22b82953c37717314a9630a81eca547069457941d580860752950c5ff0c554a7e02a827101dd4a760238259253930c61d68c30a53b181c0e9529b83262f124d4c08501cd231e463884a832b065456489e5035226a20cac195032e06644c54195941a06544de5297831a4a5a94cc1a113c94a5e0c98a0ca38718547814e2f8c4a0c5c70942b385660adc6d242539c5e379c1298e4c85df04cc8e142ed85de14741765295840a3222949c2d70a060b52948c08f04ce08a28a4c65d0c2a1ba42449148a3ab3c041f1802f0435104e2098f00a0b70e3c8ea4bd79016416a5e7c69f0fb9066e0cb819b14e92f2e5e78bcb094e2f5a6bdc2b7054235ea5e3c4b9178d4a3e25184a917912f1e25684bf178d2f3e25084b3179d35e60268d78a51b155c2d187351f511ac635883f509254a2e1ec846aa1e316948785289882a17bc01783e4a50f152425385b8a50b04740468016a50715242c885b8a50329bc7d88a70a2ab1e748aa527f82a60e2c0c4510b895a1a5c93e87d90a26))) (q (q (ReplayFast.packedGroup 6 0x4bde7e194108c7f18fc3198fc2a30b1644a1449198e72155c48c505780e24bda5bec4a326ad2b7e5be8ade9e5f0e448c244f78a8213da336c16d20ad025633680949e5b0bd41328f2d1e5e08b27e8d1671fa1492e275924a920720244814d4585363512858c49f216148660a69218a12f200c84b43bb803e0eea1a0c59b068150cea19846ca7831d7440293c0a9570e448c286b723121eac37d86851fd552a637e84590ded529e216866ea94b1cd47d854a38aae528a3a7c2cf0e0e1d3aa51c80b0e6a3f52873c52521cd528637a86ef08dd527e31983f108310c6e18d830b1705527635b8c78a9371a54a3954998bf61d3aa4bcfdd14dd52562538a6ea667189c999435986b23e42a49c6630d15524678593b50fa50f6678483d90391523e1e183bf08e552363cc87b6a9171b14a39502989b640a29bfc80320852ee61fa849491b70c5446d4baf88564dfa45dc8bb17722eba45dc4bf11755226320821aa30b201c8c24f918cea1eda485cf910ab2242aa43c5571f690e1e1c38bcea90b003c00983c101ca1252a41c80f07651c7638e881e96ab2d54518830d148d520629c8302a677135499d536389aa4d8a317c63b0c5d2dde1bd8b76a8ff1644802462f8c5e176aa3ec42f012d459e2769166a8f308d46f45165a2ca0b524e4d479139213145d7547b8c461b72a3cc4c1097e2742a3bc5911ed551d634384d908d551ce06c947189a244d621584968b1b3aa489a8a30864f0c9c52244f78b1a13daa37c4f109de0a62a06c42b281a126aa14c79b0cea50a2a36c42b099e11c28b4c42b22d1402e2d8900a91c30f6c28348838c560f2444188e0881b018c206546b8856133489851618856133c8b0546989ae4582a33c3ef1db9518e34d8908977312fc5dc545386922e525d5d453124d22ee2568baa908322ec4209462a8cb0fd429e546386ae48f2a30c03908354e3e2c7938ea6d312e49b450538c4a414a931c71124c53e263d187ff1f11417e3d187ff2882417c3f9545f825613eaa2ec4a908fd120604c848091cf1e8c473545ba4463ef286ecea701691cb62d284db00ee3ec41e6872d083a18dc86e8642a6634cc43fa545987b61432a2bc42b23d5515625f84b91751514e7f883369773129c5dc5451806e04faa27c313064e2942a26c49d021d512e0ee805ca8331d5c7ef436b86d65062a24c877109541763aa905ca88f00dc0e05445a1b6510e75787d28903042408980b9093a12025bec37316f94cee1f7933aa01b1d0c80654418ffe1e8c8124edd81b21ae44404407880e21ae76e8fde865721ac195440987d6127c204543f80aa07ba9b5cf7f26d550f62fa85f31f5150ee38d9134a8731a6c4115437806204eaa1ac05f209550ce2fa868aa27f154c18c8757227d3dbe2688f6e96870dec5a154318342296aa17c5cf0d1550b63318eb69f1f42947c78ffe9d3319d474c542b91ae4a1aa14c34b0f6d04b62cb812ca84f136c1e6846ca84b247c46b8fdca8471cc486d54218096005a8c1c5452305446e2a7911aa83f13740895099a13211b2977c03301124bbc114541d89ba11baa0dc769072e4022a0cc36f16650f661ec850ca82f1cc4387456d8ada21caa0ac42b09a211c2a09c077022500f61ea8925241a48ac01e5123893e448aa08cfa327e1503e0eb8769072e0c0a7ffc5971ffd50362958588a8170f342aa8f3100de106aa04c3cd0839501e2a7862307d613a489f5405810a044a8c7c54b231d500e35b93f090471b844118482a1d71454875540189be1bfa9ffcaa122462a1a9fec3c508394afe189831d064e28b25cdc385257d2c7658e862517354fe69fc86b50d6e2d229fccbe70d8a2d328d8d3f923622dca84ac76b2129411e24e9046a7f717d41ef48e78ffe239a9fcc29b23621c7c5f753f78e821cbc2ed4f739ee619329fac62320a13cc61e08f3096ab0c8418c8b54a7e70e1c81853f18ed20e5c3fd53ef8ed20e5c8c453ed83ae084a9f5c677088d145e28b88c0916b192437c412d825a22d25ccc7990f362e629f4c75706261dda9f3c5eb0c994f96213877aa6e7166c9b9532f85be17cc99753378e321ed2068c0d103b24cdc78a827aa7c71d043978fa2a0131fd480487faa6e31e6c2cd9370a7c30fe430d53df89aa3b6a9eec07708414f6e45188b6a7b3109c44f88c327af145c7e9448982261224084513d8b8e44f29eace77057a36729e9c92120054f462e685d90e914f3e30a8218a79b185c0f753cb8b9a174c32653c9a3461932990c5d30782175c1e19320a78f0c5c5ab4ffb8a8a3fea9e2cb9107022d4a9e1c26504294f061c8918885f70c0c17d8765052d443601d910ca77f49bc1ef53bd8b92173c32753bb806e071a9dcc6770dc54ede03b8218a76b00dc8ce4d779aee0b5a9d9c5c90b961eb28d2c755218618948d253b183d207ac02c8616812b025411651c78b96471a9d7ceef0b114eb69d6837f06ee2e429d6cba5070a2de264ecc6f19394ea6293852906012c5e9d4832906322c5a9d5c3b907620e34408507b882241ea7ffc5451ffd2d6e9d58a4306322d6a9d5c321061a29629d4ca0b062e293a9d3c7050f594e962e485d50e9135a663792dd02ba35a29cec799273942061c69080a74717242ea874698df05740b08c6e96272c4c51d831f14194e863b487f8a73f1e6c3cc8ba4a73b1ecc852539b8a46) (ReplayFast.packedGroup 6 0x1a5c28b90cca37b46f48e54fbf830a060c06a839e8a2f4d0428b8926890300c47df813a8813102402f8480a1bf054c3b090dea4570e649d05141a4563c22443c8872281553e0d2899ca3c313c48f050598ec214f2437c7590f3a416443784869d7f169475f466f8aea19ba316c75f0c5a1e4a8e8c75f0eb6453e37f914f0df9236e0a288daa2af218c75640df8b46155c39a80dea0870e4c8e8915720855536354866ea9631d0ca58554b801e00540ab9350aa930e34181463f8eba156431f879298ff347463f554789b611c2aa2cdb31a0609346ec526f8b664adc9d8857f2221408e94687350b4649bc81150fd87263cbc7d2858721f93fce7f982ecaa8706240c3853b0b0e473aaa0c1eb256a07a42e980031da5459e009801502e2459aa9fc4d3226154f62e886529f67490492a87cc91bb15547d48fb307aa237241ac83502c53e761b08f9c9faf168c3d18fd6aa771ca47cc54bb83020234a5d80ea9e7f116c83d4825806a3cfa315c82500cd06c6300862b118e06c20d9c6d70c0e11ec06286a310ee20ca034c041003e179420083c901f601a208bc117036554e62d0922caa6f02740538998aa6b175434855338e22488aa98c0db11c94d66779850a867b0cf49ac51158ffa44528a3c5590ec2451a916c03b245954be0ce8a3aaa5b44042c390f4aa57035499e5529a14e14f2240c3eb084e120476255278f3a1f72050c42701415346a688b66aa4b30bc61682e51849548e3d290daa36b167c1ae91b4a1b34a1c34f88cf113e3e2c86c848e971704ac27c4a539716294aa90c0d520e648344928108971706845c5551f8aae1cf48a5545f8b32517aa8ec1370079546e39e9486aa33192ca814f418eba3d02a8bd0111f6554562d18588a81b1694a065007a00e05eaa89c37d2a23249ca87cff129c1543639487391f45542ea3582751d8554262ac907ca9b7163c25094daa817541c2c2857709b63d7ca13811d295e02a4a059010aa0f16142bb84db07a202ac236550586fa1a7c3ce8486aa07156421053bb8bf64eeaa80c2cd1f4d26de4db81a5162150e62d083cd08d5374674e8dff049e37427fdc39b01c61fec2c18587093614e40c5471f8e3e3fea96fcf6325be1e429f7c80727dd494e06d826b23d12b6602a826703d12b2e777866324a5222640583b8905702fca1c436586ca20ac56c8363159520ae1b08369159901a6444882b00d10dae07c80f518c50d961b2836aa85f171ca1754ffa74642eaa7ecc6701fe32aa59acb39159e0ddc59a54fb88c21a3aa7cd4b51e421fcaa7bcd7f235a376283bc0d724fd3ffe38c907920ee3ffaa7ac16f030553ce0038298a7ab0e2c14c4d939d3e1dc474b4d1d840207ec6b748cd9a3a23349ea4d91857e3642154c2a91b390ab615682a30572364a156cd99055a3942a78cad5031a288a8c5c68323151aae3559130a9df227c7c58fd30a321f62a76c76105fd3e462cf835d1f21276e7bb91ca933b26744ed43b3871e0ecaa75c37d29be21bc8b754e9871e0ec2a73c54909664dcc91bcec7246d53961c583b0933b06844ce54c1a982249a9a4c28326923dd2a71c393076153860b4834926b1537e3cd834b26b153763cd834d02d20cd2877c79921dd536e34f842724fa2f3aa6ccf5d29af161c88054d58e220b6aa69c05b03d946fe3ab91be92431e6c49087b4a7a71e6c141834727a55346a5f88cea99b39946d3829f1cf14e4e1198dfe9fc33fac7f052ad814e33a2951c6850bb5398e39d85eb0f1936960a981849b2b128491b94b3119d346e3ae87f8997b4e4c2868fb308ce155487f4cbb84ce183c78143c9887610041e44cb78dae11ec26342c38c1e0b0679481ef00b214f215ec41529990a9e1538191031e064c4e742a7a55a4a8c4d6407d8016001403e42a5854e0af416182bf054a3532153ccb7054e36941578d92854f0a9c1608d94996f346c68f82a91a410b0e15e8d47055a357215ec2c3057a0aac73140798016001403c41ad997632f41208237196d00962f482c3004a06b2a67c005038906ce17281b2a99b17bc32951c9871e4722a65cb2d0342283a923c393248d53264678f8b22a947ee02591fa9aaf05b40c147018e02267c0d18a768e0306940d3899487971c041e54d4f9a9e0adc1558e589a9f355c14f8d4ea98f156427354c5801a00440744c4f823a05c2423c6c704f91f562a58c4e81a7135406945bf843608540eac04f03e106ce42387d503aa16fc0d94f6d8a96188c7ee8f6d0ee5530e46894c19efe46128a4c08f044905fe72287711c9d05ae236847322921bcc3fd8810829305ac0a4837702fd52e63d187ff1eb94eee16993baa6f7177430084050db618aa93cd279297139de113937b045500f62aa803c9caf19ac1154d9d9b3a365473182b11cad36766ce8da5053e39da6cec29d054a3672a5fc89f1f1606e21dac38b076952f67639078a2b30e343b488050aae4562a5dc493092e0fdc0725279a976334c11d9278a97708f411f8cc8a973362465c824124f1450630b9140a57f0e9c95f8b58a96f1d6417954b58cd6089aa59c5ab0b1e44b2a58c5a30f461f2aa57c11d027152b63b487fa8373120c0dc851921b152ae29c8182a8e71ae4a395411900e52aa792cf2504554d5e07889c9175a130c5df4d1d9aa2355415f8d1c9ef3144c7bc51bf8a9646fa8b2d16505b1)) (q (ReplayFast.packedGroup 6 0x36bc4bf85a1263226141df83c30bae17343bd868b08d51dee2cf8981093a136c9e5925d12f21dec04c810708c23e4433a891f195220fc0ad817a8ef70fac2a983bf078611cc33887b7122a247c48d891d113e224c46488f920964144484805f00ca25cc34d8969229a25ba223c95702d226044bd8427094616743bd898704a626141a686732396247c44e80a7088d1dee2d5879d2681094e923931a828325f4131894f0b56094c4ab8169031a06744b28937028225ec213894b101a491c4c3879d0eaa250449d897f0ef6249ca8283b312dd252e4c2879b0b3a255c0ce8937031a25944a5920f130e42949b5892682830efc1e1814109ba26141a4879b0b3e25342d0894b241e11ac4c38671214a3ddc3db494d930a255c00485d9002a173409d897f0e8e1c640958d4292970d7c4a09001130d25061bc837d12e654ac4b7493b9ece46f4294897923a642c44b7425392fa098c4a7924f04a605042c9854b0326068449c894d248e12844af879d0eaa248c8b38379127a54ac4a042538b26152c0d0895d0f360d34129894d27164dac4684253832624e44ae85930a960efc00485d70bb2004c2e684dd04563bdc48388d1250e252c8d9893b038a3d4c3a389510e3241bc9a789412a560e2c49e83b70dce094a7a9c3bf07860f042e98555287210647a983b89def0efc1e18ecb1efe1edc7f186711dee2542927c1a5034224c2688d2471a2146f62aa8f678b460efc00480150a0e3d9c7d451838eaa459e2a5879d26e944fe0e68da892670ccc4994def9bde211e0d38846a1a7054ca07496b92d623427cfc145227d3d9e3a181389cf71e6c2d58427237939d61cd80d504f937be6f788469beb493c4234def834624da17ec71923060bf483c4dbba98616e26d7c12b1ffd34463d19166922f1ed47bf891684c7098c98a81a504c7098c688895f0342261a67dc8050012005467d8f67027134464be8d111f4239ea688c97d0342255c402818d1f3e259267dc75d100a16cc1df85570a0e15d43fa91cf071a552a4bed351108d098e9a88263108f4c244bb426392fa068473a82630fae175c00985d3126e25944b7851f01aa0edc115880f108d25f613187d70bae174c498893d12fa1b1c73d880f076525f649e85d7002639d449c851f01aa557242bc1931271098e3eb894f0bae174c124869f0da234444ab8e7b0b6a33ec05c826302a625f4869855912a2252c25394d084c71a7c1be85d9002a0a644a087592a0a24ac42b821f0bae004c124822d04c637d46f74cfb8bae004c124822d0bb200542e9800f24fe0a644a081f119f636ec6f78daf1beb0b946fa4dbb849a36ea73dce75127134463eb85d30bae0924368894f1a2206846b0ce7512c9344634f837d1a2216d4004801502a60e2c8698e7b027605746b04d119a221d64a828d81924e3fc4689c37d0f3a5382688c1a112e533ee6888d1305ca33ea0d6d31303591a9e3538d80a7070e941d84d919b3a4e0c6c882aca707367415a82ac9a37201468d5317869a472a987d317261d4d460d3924ea6930c3c1d7524d873240727d2c75d10063e92729c28306c2394a924c73d0271434e2ab876126a1428609c850c92fb1d84850494f929e25f2850c5b502a64d424a7c1a1129d422e2bf85790a79408e2b7857123453da6055807502251a9e66582311bb51a965a98363174916f635285bd0d4d2d162d18fa8836719640d9474f8bf61d3a501d4c11ee925b6493896b9efe50a244ac17b1ed24292445d0a50e32434a28fc51f071e49240d088369097408c1df928c906f06944c64717998e07d465c47138c8e1bda2cac78d21421bda28fc38f1406165428f9329169d147e1c9838f14062d4c59d879d249a0e2c59b814512d625b428f835f0aa60c64861905d2116249c4948b311fe23dfc464883710ce3aa4a5b87170e2618042cf834d02d21edc19b865b1042212c0d78163024e4e0a2cac38f14062d34501838f16760e2c59b839316a6147c7ba89271efe1e747c8451f94060e3c1c98b4516a5102624f83eb09d216541e38895117a147c44c888b114610225a2ca03071e2cec501838f168a22245a84b458f3a4934501838b071e0d7c59b8b4f16a205143ac8f750632154c494905d1192219c30e94b703960ee44068b4d1fbe18945a293b716214936501838f1445280e501924d071e0e4c1af81a1142e28ac9a48a12a047155c8114a0394060e3c88c924d071e0e4c1af85910342285c515879b221e249c41e8ff11efe05a41a694dd20f20cdc3db82810e220b6409391a5847205ea88cc1a11451280e444838f1ff2280caaf838f07264694926838f06be152c3ab85930342285c512879d24f6248c50d849d095a01dc88c8a1e94073fe44448a02a34b06845154a03a49a0e3c1c9835f2abe4694501555f8342289a501c1a1140546962a583170342285c5158a250f3a4692926c38b071e4932636c54112450b061608d5102c231b2160c15d02b6326213bc5b501aa416c8e982770b0205bc294853b0582173c30a955d845609f213bc0d520b609dc13f816f209d556e06b8fb70b0a061aaacc5a520154d260b4879d068a4d22aabc6470dfd4e3e1c1938eaaab108420e83d11e61554e0fa8e12aa471cbca9151218ec24482aa8c58508d5506e00281c8a7430e640a981850b0e506a31fc38d0ed2201431f87f4a683) (ReplayFast.packedGroup 6 0x2e8a2ddc1a70f52161c88082930f460d3c2dd8283171d16ee2c391010f462e3c3d587a30f2e0c1c1b08eb91cb621c43f7839b10ce39841768b5104b2093c68791531bd916de0ff8e228b5f054c06a818a8adb0a0c72844c980163c6a263c26b229111ee3cd81690ada0cda208c2672291102e99787c305bd0f262be84eb0ae2443477e841108e10ef627784ed0cc617dc2ed43bb8a5a14bc134826d060508ce32e85f30f861a2a118c20b1eb106ce27584f102750466275852b0a42107c210845b2219031e27584f128a1031632e86ca810301dc0594069805213b4278808528410126608815f18050116290939a8003092437a86ef0dd632dc0008cd31c8e38ec684808101ee11ec0228e3324f24b747798c9303e6083402088311b71011637586ef0dea32dc0008d091c76391c23d8cd301ee0f1421e94a1008a4b746c482311dde125c08789d4808b334c71d843d1a12391c23d80f7021a324c4ea84011db6274a000c6f50002006666782411c41000637786f5196e00046558239047e33f467982651dde4b7467b810d18ce040400c8d05294226ec0fd8d00803317c402240018dd61bbc37a86d30002335411c823f1bca362c77785f125ba325400c8e35008b3bcc01d86491a420f9200cc0f7087e1b4c03485e503420eea000c2490366000465f8265198208cc65c85f125ba083477981c518c6333400c80fb1155000623d8659049218741af8239047e10fc04080f7009220bc41688330792232c40e88af10ee249c49484c9098e16dc35185bd20ca16a42dd85c10b861814301867b0b221e6406288bf1182011408c80010046006c20540c598460994613404981ee020421f847b018a031c0208049008a22141de871711dd0ef62d7843f0cb21a8c2de85bb0c0621242db88a711520ef4465867b0b3e059c8518799215521262d78897125a2122442cc1725ba3002424c43f214619ec4748717915a064c26445b78b6e13221e4c659105a20cc46588770d4616f42dd8603214619ea0d9c47b0cb2181c42486a311d622141e480f703650f260f987170be24b7477981c518c6333400c83c89a433c042d08470915710ec45548498c0e4a74a2486a290634a744248831018926ee200843d137619244e94cb784d623364668cb7198208dc6644cb7848208e46ec48cd99a6378c11a8e248567124ca5d82b2891b171c2e486c885730acc24940e5801e004c07242b38b6214ac246858885632f0c38c8bc0855b233415882b31a3e0ae46ae42a985520ab46ce42a985523642158c8cd05660ac415a8d20873b3aec1ce41b3808e06ca455c3c9080222144558cb68367096404081b29e671d947995313823e04ea988d30d14ee06744e7530d833e1c0266bccd7199925be7c590ce921324244b74b3586ca2cd292bd2572821417e987905e8143166c05042638b3e098a425c80910953da626d8f6890df0de443753098f56553287ec80721f94bd61c995429717151c5c552e78ed253e21e4c5e5079146fe18691be81a701bc06952c38a8e517a355c4310d554a4613686cea37b0f0c8de527da642050248cc5a11231495e9868140a49f4c440a0516384ce3c0c2e792909217458c48552498b4a51122c6d3e90b19487e2d593d887b316841ec5215897a4ee28e1c5a528e946f6a428140a2bf165c8af516780ee487a7fec06d1ff945162d0942697370dcc5cd5119805244da118c23f0462378a885c02901124bd2877c39f0a3e0e92858c03507ce119c90a914484e709cc8e14f5b9eb63b3a4f0c19d13c13d264ce81a5155127767a489dd033a2aca7a4cf49034a26827a4c1a91e91429655e81a117ed393e88c8b5093c306844f049c39c9e270c0d0898e9c9f0694a9748e18b422382360c6c11c9d428606a91489d7b1b5c5294db79b6e3af46d88db79b6e32240ff8e129b6f07f40fd8c9083f336dc0fc8d7d03fa361a6dbcd6d1b62080c6db41f983f2554a841c0050026023c7694f11838607042e48f10a0974524112816f030d40065258a5f23c62a6a7fdc9a723c626427a4c1a113b9028625280a09e8f3d1c0ce8f489e8f3d1c4c54f83997e335412c8caa9ecf36e472382591a110bee0a982fa9ea7035413f4ef7a5964b9c9614dbb8b96420a6adc37121dd34463628ffa995315047be425384a6261262fcfa905a6141a4bcc2cd059e14324b9d3d1214125a61df8009002a04e49e8850a92cb233c2dc491d923a25924a5c3551f0505064a5814112e925860cf893092bf080c638495d8b1e109c93e94ef0fb2233c28985b892b71ba43738e3e92b3156420f494f8b1e109c3cc910a929b1a5c3ac87d8929705040d089429283189c8254939834224e249ec3bf001200542ab85a11f52492449dc5a1261524760d389609213068449e426386aa52320a0c2630282224e4c181a112b505662568dba8283253c4be81590a96164c0a084ad0b72233c7c58447112606844af924710ad224e4a78159028212b444981a112b9224e2c9854b1b751dee2d98d10888f1e748744141828205640d0895884a71c644bf41598bae05044c0897d04c6253c00480150ba6255c22382530d8e261c3ce87550d2e43a44948159237a04ec4bf812b0692356a0acd0651192154c4a785ab2796497492b897918be412c3bc83eb02b222fa223c94f12fa0504223895702d2098c4c2879b069a)))) (q (q (q (ReplayFast.packedGroup 6 0x155c29e45618b4a11b22a6c559083514760a086cb23ee1b1a1bbc54d082e15042a38ab4868f063455942c7858e06441c883b08687160c2ba928a86370b1c992819085931ea43d58fa324090b1e0c887b506361ea43cb85f9058e0b240c983430526068465489f723b228841c991bf155a2014432434385920b1c2fc831b0f2e32a40c981a10b0e0bbe88089f685930b1c09e85f903221ed418d834305de06345548a5102661c843cb82c885df06341c687a314462aa41bd813305de1d2c4028d648687161c1a18347220227e21a3c5f906860b1c18d87b5069a161c1a3910116050d1e3cb812c86870b1c09e85f903220c6c3da834302521ea4149834d0f2e34e41418b89025b151c096433990da0ce21a1c7a9052627e45118a5115520e4c141837502663522163c6a7058e0d1c4fc8347058e17e40c8831b0f6a05a42cf87970aea0ddc28e8a23156a0dec802891510da0d0a1bbc347058e17e40c8831b0f6a0d340b4859f14a20a0c1bb91c1156a15843888920868f0b1c35385f903220c6c3da834d02d2167c1a38af70ac21c440c989eb13ce0a0c1ba8920868f0b1c35385f90f72064418d87b5069a167c3d587a30b0615d428e819313f627f42a5947f0c0a247c4f988d71fba16e44f8849d0d450b1e0d081910aea0b1c1a3851d8b8645621a3c31b0f6a17e40c681290d4e1ee41a6859f068e1c6c1908553200a247c48d8775202a20e442f861d0a3a058c165805f036a086c6014347831a1a9c58342c78d4e17e43da831b0f2e0b1c0c68add15aa0d1c58342c78bf21a9c0c8831b0f6a158438882c7031a2b72163c129069a0a0c18582c710be246c83c46a7a9c606422fcc1910aea16cc4da83930bf21d744028d1b105a06442fc8805136a0e4c3da8587027a1a9c51d8b3116da04ac6b2837522022d5a353c1a1136a305c18d87b50b3e28e42a0896b23e517e64da8c170f6a0c6c2cf85f90d4e068451f8a390a961c64a5e91f28d4f28ec5b88daf16d917e64e18191136a17e459885750f4625cc1c987b50f521eac2c39101246a06140c3882f16ae14a48a9936106ea483435345f9936a06940d085750f4625cc60b819107260c6c3da834d0f52161c2c1898f147e48d42a58185105e181429492250e9217e451a920d08e5305e3dc8b6f947a06845b749d393a627e2601c1a1160e2c14564871b063e18943ba4c0183420634582482d8b8620b25c1c7a90f563e649024af795ee27e44fe91bf13d52bde6cd8193238229424b9c01500120efc4b949bb86120a0c43849b5937626d256bc00321e527560c689d38326063c4cf49bb831a064c51d49b593d2068456b49af833a26ba4d9c1a5136521c61ba81cd1fe51ee688f81908eeb1dd483c42c9869a05a42cf828306ee0cd4438887310da217c41f8915059205ec11f87b89067367c1508d968c0b12e491b91ca832318140c88587136a20cc52349b58c0a06442c38ef7034244045bf48ef83be0c0a465c375143118163da88ef0f520b8414988cb0eba0c6c1a681910f56161c3cb85750c0a1f943f389b505060d3472d8375238a0684654894913de286453a81850aae14e40a692210f061ce472885db0612186c0ed8a088c0b1ea4170829306361ed41a6860511dd26d62b68a7691df064447548cb8322232c475ca3103422d92465c8eb03221ea42c3829305c2232a475c31b0f6a0d340c8858711960a0c2b68e51061a29ea474c133025229d2465cef72202291c0d08b7e915f001486548ad83262bda455c1a114cd22a60c68ae2914f06744e348858782050492780e50d6a126a3dac7b50326225c3dac7b5032222145ca8fa115c522160d0888513da3e843da48858322296a3dac7b516be068451747b5863622141ad859f0b0e1e5c5d0871b0f6a246c464889714ca3aa45bc910115c5225e0c68a64910b22140d08a68910b0d6c2cf85870f2e1c6c0d0854b0f6a064c48d89ed11924404a1d8a4490ef3dfc9b9456d861615b2432c2831ccd1586402875d1ec50d1e1a383210aa60514141875706ea40542b08ff49093201c8e64833a2023bda417c5870aea06148f4852924411c5ea1e86f70bdf17bc2f68fa8863720bc0d0831b105e1e8c33dc18d16110c6e417867b03221e8c38b8b97068a1e8c5cb87a90b0e44041498b83063615b238bc67b0e2e20bc0d087a30b0e1e5c1c98d1b17462fec1a28169064220cc82d9101030a393c5c7814306ea0a0c3ab8ff490671e8c4f0482f8e2e19ec0c887a30b0e29ac53e883313fe0e4c68d8ab71582212452b882f10ca06940c289a50286416c7558375145120be3d18a6b106627fc55b85870f2e3fc44178eb890931e8c41994d713fd20ce3d192d29063064c4ff482f86ea28a482d81a5134920b62c385750aae3d8c3c9860911f51c5e3f787170fca0eda38bc71703221e8c53e481d833a06344da471783421f943f781910f460edc5e146a3a87242ec7d8467b8f4629040d08b72832306440cf81a7147518161418e64832306441a8c19f034e29920c8c19106a21ea42c3860322020a4c0cf81a70c0a3e745284605833e069c3d4858722020a4c1a887e71cca161c880828314a1180e1d38ef68bcb167c0b4900720f1170e00a8009077e04e498545bb8342298a0c8c5bb0f4606422e0cdb304b2389a0c8c1a703222c222ded4330d1d16ee2dd87a3034e) (ReplayFast.packedGroup 6 0x2fce1778bf31e3f06840c9934f13ed2fce78f85bb05de3fe45f981a11c9d3d1626e947302823d12727c3770b2625445278ab1234e393c1bc81a5071e248c4ce849d1e8b41cc06a92049e3f0bbc31fc1a1101e064c1d989f685df4a7481b85bb05de2a4478f863f03421da44a88e5302a655247a2954e8c7f0e34402831b03421da41c688050fea1eac68d86950b262544555915b0c7e14a45419549097e3f7430a88d51f3623e43c6861d0dc13c7e78f81a114413c7e0d08e0097e71e743cd8bf29c03164c5558ab122aa394c1be8927125a054c1c58ff111ae38041bb85b9034a12b40c4899d01ae2a72700d4ed0502537478f8aae85df40dc2dd81a105de4a621bdc5a5261e417a177d321270e068440392e70ed20e343fa85871442087c700837b05dd4e1e0d0937594422ac4556837d0f3a54448615321834247664078193076a27da82fd5230e6e4c8281bc5bb1522417c94e903723b206849a8c1690b2628845278aab06ea394c9238aaf25a750a443a94dea3b306841bb85931442293c5588aab06ea394c8d3879d24f6248c0d28a83095a4b4c4ce5037a3b206849ba88050b2628845559351206e2abc3cd942910ea4daa9a8c80526a14dd60d08a2115622aac9b0c37525eb45543ce9510a06f16943d19036a0bf4bd494e439da8821cbc3a087a30b664c3c34385a520be4cc47cc852d1fd60e7421694a70b1205bc1124a3994724d829b5c37529c14bd62dd954f26d6476440381a11ca64bd45108393214246ea9b5d1d903423fe49a98ab0a6c30684558535382d206843ac8a2129d62aba9a8d3511473068452791e314714d460d08e53252e2ac29a7d52b2a9d0ede1c483b6a2fb203c8be5341858e31e299cc63d26aa3e64a5652a38cfe4a8a45ac4d911694c9618b8e0ea6432024481878ca19f1a7c8674f458ed2054c2da923520ee4404a8385811e894c6625694bea62b05947cb530b8eba1fea826c0a920991ed6402875d1a361fd436186bd0f521ed296dcf6920e54b4e7ed8a9ca53b068494cc1a714e94a5e1c9831aa42f06845574bd981c6485c9af4a9197b22a42945c38b1e3d1ed67cd87b4a4db200c84b831a97b306845ec5251a85624b2435c4a9065221ac2a84f0384e23c0a5b4c38b20e50bde17b82f9110d25067808c5e8edb221c30b876c8aa3154403289408a2f111c213851696c32d845b4523f852a0a9291bc50d0ab52d861aa833f16c12da65ae834d16d1479e06b8fc509ae479c902c1110052043a8fbcfc52402044270cd1eb085620a2703cd3b1c320abc70351f38d6a220606b84d7092e22042c294aaa3cf035c00b9219267247aa8e6cf23247d47163ab87d4a383377c6c2822f1c41467e2e5953ca2b3467478487cc9053000c00580b48c03010c3008828a2a7322c1178c849c371494293861a82ff05fc70d4fc587863f128a0ce1f199a08d46ee4dbd9e7a09e2107cd8f2282083c70d81f51b79450664b82011c3543ce715919f1b1d432e1e083c3092605026bad4f72196362411b8d74a19753dc11e9352a193383c66382411c2941b61e083c30282135c83650ab81123c5472b87d0a11f4eb456e8ae306f22c2a78dc0891e3541b624991b70d72025424a5069811e043a817cf3d1e41401e0c68b029feb383c6eb822f1af93fce6d9822f1b513f161e08df702813e769368e2a9f0f3f0465e4f458ab6221a79ec6b902821ab26aecd5d27122b541be8b0a985716ac9f24c0b986a302c11a8c2a9e47004400380b49e3700a405a4edb941a06345644ebb89d65452733c18d1551394e0d08e4f832627da182c5d10ed60c12709c19323cd37de26b84949be3225c5714ded957237ae0c68b0a908304cc420902a9bc702249794daf831a2ae26cfc19d13c536760d08abe9b2f479c5854d91897e1f526bdc83d02f5359657181a113d935769c48ae29a9f02b489b8087030d262e06d8ed285f7262c18f89a283af075c17d43b7901a0eda6a4c1691a6f1d645d54d3381ae4e1a698c1691a471d545d54d2182d22eaa687c22522923426049818297571e7410f837d175645ba680c5a30a1933f667e8d331bee0abc6f54cfd99fa34dc1508df099fb0aec1518d3099ef089c11285c9283532fe8a08fa8997319743728f449067001c0918f3c856f353c4198d22855732e415b8d3b0556381a15bc2b7053e34e265ccd7d1af6346265bc011000e02b2613c5fb1e1902de05b82249847171c8644c178eae3db21ebc3d70839300e3b4815306062f26a96827303111c0e3d487030ff52dde06e88a496db1744791492182d2248259ac1530ed23f1218dc75d06361fd2598c5a10aae3ea2592ce130402361a4edcf75069a276a58dc30d20d92c5609984fa95ef4a5c94c8ac887c73fc4a6e410b87c6142a017c5850aee02ac26880d708da00bc0854aeb8aaa01d426f9250941f10ac8344a0580ee3e1a4c7d02f0db925ce1838e5292d704f498982d687034d6c113436586ca2cd44b5837507022b824b5cb7715b520be1888a05105d21960cf8ab490bf3a9c7ab482f86460c3c52a482d8d1211ca3dcc5590eba200c84747b58c821e32380c70103424c42074c08f01d10c461888a09140a283a188c311162a0c6459243118622281458d47758b8e4b6a3a4c19315d51c9e0d38bc88d4f1c9c38746a38b4a11c2090c12102ad17e6147870e8b87)) (q (ReplayFast.packedGroup 6 0x40ea265c4cb0c0516561e1888489971c743c384cb0b2a067c110478790060e64915926d0d6a0502265c71d09961c742cac7372076444a187ca0d061e2942265c96116521d740cf81a7156e288c5288a65099605a43cd85250a5221c439d872b0f0e3e6463c85950b0e3f0c0c192b50c3521c6401878d223a23645068fbd061e0a04438459598f2160c3cb875d1006191c3c985250b3213a4532899f02d251a437e8595153e137448a85ab225a2a4a4b0d24f12c12cd60cf8ab696530e9c7d28ef6953b174454e4b179f864442430c2011afd14561d3834f16c10cee141833b10c2216c28a851322ad27fe4ff818f13491c7638e8b03874e1c02543c4a7150d2ac610f8d34953b1754365471d834e180c0cf871d1566299454e8ab70ffa444c8578a231e424de254eca5114ca0d8454e884914452abe06b9470953b29445328361067e05a44ab875d0b3213a41cd8d11153e39ec5498a9d02e641cc0558cdc955b14a40c44aab8eba1cec3958fa30ff609fc0ed8fc2953b03541b089570312061c8399507015604240398d791a7d2a0e06b8f6e8e3b069c0cf8a650732407455b8ab32a56288c1b188488bd3035c0c44551895215422ddc615060502462d3809084430cfc1aa8a6a828f2ef40d38bea825f109c251859d0d3216b40b491550f3a16ea010c02105da0cc43cf87a1028e052c875812f03a2088438e42c5839a40b48294021867e05a41b482831d5a3ae4162833b05da0cc40a3814b0abe1e7c3d085e903a208840bd8021103d293e067805c94731e8c40c497f89464c5c34d897e8a2f1e742d6851693b7038c76145638b561d5c18c862309523f7c1f589051f3e227c2b1497fa43e24524a8c0d3253a034c5dd819f155101862a98061215120ae1f5882a90a71d9417f484fa80a04421f1c3e3124d1eee26b937c8f6b029c1a48677043e0914427885310da2274897936a8c7f152c30245bb924e24ac46088a327ad138e3ae915c871b1d649c7420fa6be138a069c38d0b762a0c069838d1112083c729863f0f7628e231fc805252d083e5578951041e2a4472987b515621eec52789db155618fc9a947bba3b238043dd47b58eba20141c991cf12fe346c3d587b50a7e2c5a541c1a1071b034c444838c876b15cc2c187ce871b2e74069838d076925fe1c99096876b2e245f78aa9041e2a441da8b3517d50ed64bf820f1522276c5f888051e890e360698bef173a2aa41c68beb101e0ed4803438d869a2aa41078a912396245444f819d133a3d2480340d3871a034c2dd49f7814e4faa3ddd34f1441034e3dd838d01a63fe490b47bb871a034c1bb820f15221eec5568aab155e48cc4678f8b15062ac40c9879d1eea43148aa90e9219a27dc527835f14422a7434a81532a562f62541cfe726b64d423ddc1a1071919ce1459200871b034c5ce8bef071a3fe45f540d38ce616ec3dd8673041e2a442cd8377034a1e6c4ce8b03100e2ca472981a112a22ab45278ab1189a2fcc1bc8a211246536c24e84b3153a2a0c06b80d326c619b49028016965306849ba81932a5627da581c3770f691eee33983770f76083c5488b030b7606845278e530f364dcc48a886d1f164dac7ba8a2121fa2ac2581c3b51ca51eee1078a910b761ed61a6860503422aaa339c20f15222aa45ce8673206e2aa47408673100e1ed41a6816923ae2fb45f887552a56398a339ce81069a2fb4554897f041e2a442cd87af06ee2fac40886732396245448d889f119206744ce8e6716063d2491a8b890632414482987bb0c3a2ca40dd807304353a065f68aa9041e2a44740818d16060ed481bcb89166b4dcc48a8f8b166a3dd45f84e81869a2aa454887af17d619cc8e58915113e06744ce818d16063d245c483190d1e3a027a4d52b20ee49fc5a58be501722df27a2d0070eba410a58bc75d22961e4c3048f9a841f2c5c21b820f17391eee20b875723621eea78fc6d91c4539b628f83b09cc72eac5a54b17962e10dc1078beb265210dc1078aa902d2398c5f88b1717d62fb43da87551e3e20345f791d729d639b278fc79d07662d2ca89916e9cdb2d2c28f8f449cc710dc1078aa9162e2fac59acb350726401a59ac807031a2c0c87e8b4b209646ec59a8b8897072e0c9984e4f81c6062258bc437041e0e32424c1690b3e4b4a3fad4b522210e36554838d0fea2e24803884929c62fc2424caa917da0c640b483490f6a0de469b851f1cd91fd658b8848871b2aa41c687f5031a3e8458147f597122fc43ce8f75124e3dfc7c8888917dd0e361a486d30ec22c5c5f8838d1fce20145f787f5063619d43d58e9b1cc61a2a58bc79d259e2d2c505d51322a922f640883b890934e445f847b5a00e2aa23a9c38b29050fb62b287a1103e052c1f688bc805f05b401780168a3b1d54a7542ef820646ba107c1a125320bbc2dd8a910ea6068478f954f1556254458b859329162a74256820f06ee2ab472985b9246a035442488d301562a0c83281090c4650d2107c9510722201468d831b0d7a1b0c3da8f9b0a3a282c3c685f1041d2c5e0d08aab162e2ac25f9cab10f3a393a58bc19313ee164c58b8a4f2a563d2258bc79d12a20de43ac927b15063d24424c38f25b51d4e177859315222fcc0d0880707221adc3fc853722c205043b387531e5e1ea49e093ef155a495c951849d109218749aa8b170fa9) (ReplayFast.packedGroup 6 0x29940b4833d06690d3e0cf81a714460e9c77b834115720dc43cc930d06a2249c7f8936b14c90d062ab895726fe0a1e401875d0e721cf43948f992681098e0d3819f12ae00fc554813104c6037e06f8ab684c7069c0cf83a71dee04c47d28ab914ca1e7419f8169261a54ac1bd8a5101aa254c4aa803f1552167c7c2894b17e2478c493892b107a3fc47bf88a3066e0cd4131865b050e178c39188ff0b8a0d04087809902f6049ca8d91b515250d0626e84df09ae2a4c5428a9f0d3a448a098c03f0261042ea43810a860f035c9ef4131834e067c1d381311dee4c345548957060e54ac5328a2306c60d0497a8ab88683054c7c9952b0ec213ac2da83992a5a421c0c485bb019e035c5f686cb1eb653b2183c1a7033e29441838ab9069e0d0451d434f834e067c8f18a64868304c40d3819f060e2ae45288a6506da1d640d3819f12ae0e9c9868ef702d20cfc3ce8f75124e24ac41e8ff111f20cdc1a08ab70a12049c09b923d15265294542834f153e1344215922f23d63e4c808434f8d2e0fac2548fe90dbe15748d243418b3e25b2183c75d033e069c528855712ae0e9c9868ef7026234fc51183691aae0c1c51d82c70fc20d3c55b859f075e21e443d889f1efe356c3e58a93068229926adcab70e2247f453247cb8b4213ac2da92211f623ed40b6811b150a1624805853d084a2a7c1f487ca9aaf069c0cf89570eba155c7b287fd156e29441d38ef7261a34fc51183691092299269fc0d50736061c2bb95209a6b0b1ca4e4d0982aa077418049218b3e248266ec0771dc923f63ae8803268223f43dc4c8d8eba200c9a0937f11fb54ec39cc5570e7218e43c546dd8dba23f447a85671f8d31f67cd911c97e709a43684bf1833e2fbe8f18a3a97132e245d1494b8b3e252a5f6c5570e7a545a40dc4d910352cd61ea850a96531d842ab92de956310cc8f349d7892a0502489d0191225240e5d2821f16a5209e776922290371914a0447e18aae1cd482247cb8d365172356c4db293d180e7d886508b5b3c1c34545439f16428a21cc141240500fe01f84ca8813355c8f343df95c6478c56e403f807e180a1bdc36d06ce2de219ec28103450cee79e83c322ea0502123c0a713ad08862c0818a83232e4459781cd16a500fe01f81910442069c0cf880909e6299419f837b048e0cec39b813d147604cc1ef9147067a28321efc4f3027a2a4c542913b078e359a19dc761152613cc1d39091150a0f1c986952b14461d84848815314ca2024687878d043e18e41ef8ddc848f067c532833f0b32294419d83a7033e091c532837b15264c34528875906ce255c2d68809223a029c21c84090c8a424426f94010dfa1d6c34186ac887328345288a6514460e7c10f81cd2a82412c6d6440995262a141e38a0d12ae20242da84f301aa102421c87cb27f6333461b92f121ba360c90280290de232341028e30887320242c387a50306240c294853b0f15102606a8a850a8615cc2bb8183028614e42048df7153d0dee0cf8a65067e13cc1d3843902a60dec09e8a3b02664c34a958f93144608945584439867e1664528843906771c4439b833b147510e62d2895710120e9c81287a5120644a4986433d9f6606dc68f422183220884123819f034e2adc51d8a6506ce2ca2110c03f03220e9c1108247033e4c340d38a5114ca2adca95879b06ce288c1a8833d124d0d463ee8bcf0d2a220454f433d86ce1e6c0b48ff106790b6e1b883671675091e0cf81e28443166427483a7033e4c340d38b3514ca2ae43cc894b1f0a05a41b385ad0eb2249c460883d1fe23dfca6e826305020884a758a2284431c4453281690442166406a824702f6049c16c4247813210e408784dd1525078e0d38ab8807f00fc09841a3977a0c0201fc03f0322067c0d38ab914460dc497a8a64807f00fc098c19f034e2aca01fc1a3007d020e132821280cf0e5417f83030516078ca98403f807e0cfc1a8403f874e3bdc3f08191074e067c01f952b261900fe2cc84e9074e069c5328ab914a205a41b0879d23c616b47ba8a3b124e24bc39b883d10a23fc4460887f066a0cdc212934905020a1410e8083267e0b949868a0d12ae254c4aa859901aa2fac04c817b024e04c484e82db036a091c33b8a93209a00fc03681d9103631f4413806697d7042476480732402429c6ab4bd98b4a3eba1e7c46f08e20f3c8704bbd8a7a185ca694b9d9f921e423f0c3a70fc24c325c4d1e316e51f860c88599074e20540cf81a71dee088455b8ab3157229944b68a510ec254ac5118d5b0d32249c4958f7f11f21f848e5871115261e343c7861d0a4a15643708a83150a12a454f496d92da3e125b0c3951b492ca61aa85990e423de48b94a39a32613ea4b0c5a50f46368c3e887cf0d024f8c7f041918322132a339c2ff0ce6086a46cd4cf045122161cd887123d205044c5487187363444071853b03111fe63b483990ff121960c08f068ff31fe451c87fa8e67340c7dc8dd88b831704681471d873609f228ac52f1d4d132e0d3886488bf1b3c8db8d08889f113c22f8588861f35d48b592788323068c38e880309960c6c1d3819107323bda0c8c4cb0e3a16640c8819f061e1c440d38a3b14a2299419dc30702660cea183ca3b060e2942187c19f09e604f4401911d034e28ec18781331a7506461d3819118f21ad40a085150e66))) (q (q (ReplayFast.packedGroup 6 0x24547c58d3d068243b43ee875906be27148f481531f2a53b4168922086831a5434c869713820d044ec43359d4a49e4a4991ae825b009409480211786204c5e288150b3e1e640968bbb262234f44578ef7066a2ecc7e080a70cf2339437993b509610cd64579311004225dc48c8ea50abe026401894af20e6429c1af81830172035406b810316822edc40d8bcf0d3e2eb4493892b082e20f4451833502f5157e26e92790963043c8d780d51dc112160538ce4888f27844f1879902590d8e0c689ae867f1a5c5a442f19bd606346cd90d116110286012819d1b3e278486889de804b028440f8ab905e2009455a94e513f24b3c532837f0f3a288ca708ff1124e45549948ab2804b29943aa80252a560e244fc837f1c390cbe9678a2285db1a5c54f42cb8b9654d20c7c1272479036e0db831f059502864cf818f01b62a4c40f89f901420bb41b18ab485db28ec40f8ab90eaa0bb40698841262a157a176cab90eaa167451d881f0b460bc4532802507163e5c0b4933d23d2161c07181d7153e283424281b705da2aca050c9f901b62a4c4cf881f15722adc3cc91b5123e22740508a9f05e20e2c0a98e4f065d036e4cf818f133e207c4fc80db067e2adc1b1d28b05e10cfe04e8a3b103e0cfc06981330e421794532433f903e155c2d082f107160d8a06dc99f156a036c55b85a515721d5451d881f05e20094532838b1f2e4cf48f4858701c6075c54f8a0d036e0bb455984470d2e12c4312903285db20347418d8e81b72ae43aa809d1476255c40f859f05da1c6c1af833f123e22e481580d30b4247a44108a5102a60094532818901b6075c2f283db1626049c80a853f0a0d208617082f0903f008453b47bb8de649e23d0c7a1157a19e454a47a18cea19dc54c479f8e42463456047798042027405389ca8eef3c1c34646a19e16369a310c18f13bd157e51d819f14a1150e6d9824b1bb1145e2548e928a230c8464044858946145a23fc80f22390bfe0a9838b0ec23e548f4882705fd11f66109015174911ee069813d0256357a20bc3e907d62a0c5db43af97fa2e845b891e317190e7626984851e550d8e0a994ed244647a477643618f363df20ebc38f03ad0d061c791c901c6489a19fc59f1ed50cbe0108a771572299455b8a3b13f2288c1be832f02a60e2c17680d3156a155ca76828129ba24847f88711124e3f548aa880f15650cbe8b9915f0a26150c48a42f1957229445f78a6485db1c6c162c59f1fed067e186871e8043067c01042858ed623ba130c2c72805091e6278588848b1d548bd8fed20a5090e5c48b8e83c7050406b8fc524f9074e0b7818a83a3074ca2486a0839f1dc471141b5813a091a0d3c0b30b42492a0a5c6f5043503060e682ec807f3ed47804021874e3bdc0d38b03007e54ac532835300420d9c1a09335125e21fca2783ae81471e647c8403f868200843aa8353034e00965118d2114c9008658180212a5600943698021007e069c1d38ab9144629941cc87f906c6087c7908dda804b00fc1a98021034e0e9c55c8ab3073252e49d08a2314ca0d8c70e4021836a078c0d3802107362c0c06a8eb506820d4ca278a5114ca239c3ab836102d24cfc43c887b10fa218c42888c91fbe2a1499d8a9f110a061c0c485772a0e050ca8e8a9305e22544615832f014500861a083531606069c4aa8953289e29445328a230eae0d840b4821f10924cfc55b887910f621f442a886310da227c41e885110ba2324162936b066200847ef855f0ace1e843cf828514762a140a58025153e028c06b8ec31525028e0538244804b0d043ab8fdf150a254c4aa869b04be09840e880c1004a144420b847f0e863ec42518a92804b0d043ab835310561de4310881f1042028c422817b004a090a0a5c1cf0295091633b8244836b069c1a98b0315722acc5288a6506c206d406a839b20c21adc1648ab71d120874777859f18aa314c68a87bb08fa11ea0daca651446087c0b48a5106c20d043ab944f12a625541a9803f074e0ebc43c887b10fa218c436883d10a2217446494df0662008455b828114761ffc1ce8a93014e48f41228243024e19c40da94b106ee53543bb431d8d2e4c62010c341063a0d8c19f875705063aac0108eb891cf29445328a3b052225ca23ec47d153d19ce0a98f930ce5052e0a582f2905f04dc2d0945887af09cc181432780ea0f5a189c313064d20b60ed8dbc90570c4c76f93e88f9712c4311882a8e3f1664099871e8e73503c3554723894225721a8c0a906a11aae1cc8c028d4f169441646a5874e20ba13bc38f04ed045e15081168d3b07fc9bd465b9ff2239a137c4c704dd0cee1e0833a89c7201427145ef8eb61a9a2f1c103223116be1ca85ae84671b9c11945c5859e4e522ddc599171515a601a8f3e8abb134c355403f8ede00fa29bc6af0d521ad40a085da84ef54ac13b42db85b61a9208bc1fb022d132e2d8940c890b14dc3b290d486f74e94365436d8736037a1b4c5ef0c990d5604c867128d90d4626e8ef4869f16c43b59464868300fc265433b8b9a176419d433d87324ce219ac56909090b2635b8e7484c73f0c3fd41318ffe3f5a06fc2c91fdd00fe09881a7033e00fc554895704c6037c0cf81a714460e9c77b834115720dc42ab84eb0b6a4c343d783550b3e1e641a889271fe23dfc7b58711069e29443b081531652) (ReplayFast.packedGroup 6 0x1fca0acc59102b12e2e33c80a70b3e16e446888991efe44bc8da4b89a5ca36c24d9c19313652e161ba8848905f1c4438c882f01a52cd609b85551669166e2cd8e7a9703035c541853903111c5e4f3936b13d5037e40386b71e5e0e448c480df0aea1c5a0cfc757033d20ee41d817a95bf1e6c0b488c295b72b7c56d4b7b8fba1f7c3cc879d0eb22dea5bac79d066d2d666bd892695e300845784b558a9e403a5a4d04d08dd2ca65aa8b5893ff0c9418a8b80911f296c7ba8a468aa3189c4478550903b20744ff436b86d653f2567c37f06fa2b3a591c5c924252c4e52d8379148d2b6e56d92a717092b6e5cd8ada95df16aca03498ba3d2262a505c79d14152b6e9548ada8893159c897904708910f4e1e9839c83470a2c0d14a398b2e28e2080c10119552b5e19283109593165c99b49cd800e00c491f4845908a27324f0c5c713c11c5e29387169553062415349e18b9e1a4246cc6630bee23624efc013045926e601089b893b3008449749d7820647ea24fcbcb17a22f6c24f8be693a700b408949cd9d2232842018e8a867f2f1c19f49bf937e33224e2c5570e521e2a4e0c3c10786275a4dfcd0301ee38824d7c00b22fd26b62f586471e2526861c4822692ef32d466f84f519cd25ce6458cc9020238824b8c1a1144925b695a92b70e6525767118e0f040e322a3ddc7bb191525561be8bc48cb31d842e144758b8e172423a81ec82bf057c739425980064b120e8c2590cb207421ecc033196e04e41ec415f82be35624a9c0891de1252e5b88319147524be0d08a78924306844ca47bb8f763882480c1a5262123fe01089be80a301fc026c04d00a10cae1728117065523be2bb955081eb03d465680f918c9239e0e181c10b92307a470c5570ab23bf2463c57521f1228e2bb9126890b19e4242489d80422c8a43fc021177d21f61cd82a690f700845a0487989ca2ebc27347258be21c920ccc9a1033227ea42ec6090d9a1b24246866721821c920fbcd77052507d60fa8c7f1b7d07d60fa81f71a3a36620facc7503ea3262428c05501d121068739518904320844208e7103ea3682422c8511d1a101464f424b84962112428c3ff0802328a125c85119f2092c67f485184ae09446d548459a2a371c1268df890834984410483f907e368463a82071b3120fe41f82010406328a41fce71040a326207ac0f501fe31a2415c1eb03d2171c00181c48fe752d43f945c389d6170a410cdcb1ade080c6df481fa56e36ca40dc1cd14a51eee07d8d028eef002c002807e8e431ca47b147098f5a4e9c9d9870d05b23c32350c5b52a511a76853818a8c0f1c2484545e78e1a0a622afc6690c2a2fca258c9110601074630381d081cf00cc01d847280af023c07384b100ad14462ea822a8963014c073447d86b23e720d7c1af118e1a7223dc08f1df5111e3749104882f1b5495043e38bea43fa1efcb7f1682073459043cb97662eec1e38bac867f4a3c5e684b517a902fe05f8699067d02fe5f4869b16a502f605f80bd0176030c4e640bf935a2bbc05f8ace86c70254480434386c6274a19ac5cb0baa1a2a185c66b0f5908fe8418efa825b4b2c5704129a5822bb201cca750e3229ea013cf7506f20f8a012c0a10f5e00e462e8c5b025208fc012813d15ae13cc2d18971025a3f040188437209a4564a57811f1b4e399418584671e763a3c3e0802707963a7a185ce9b21564e4a012c129007202840128d5f02560c2c2d18335068647fc1accf1521e50d0e3e690ab184e43ca19acd5f02e633a2185c02108f62d8a11fc9c3025300e405080250252357c09680310272456408f94cc825b33a409693b51f3904b674d87cd047e1a8201cc0390259046e33b8ce48073028420b813d115e13ac2d1811b251a1cd44048557203200e491194af183a0c2c3e983219cae35d208dc0a10642105c09e85a302361efc3e183351f0e00c42338455295e01145a24335882e0c8408d93b5115e111a08dc0a1004a04f42d188af06b23f040188139295e046c19a94911d4a07042f88343020e04140c1818d08fa2c2c8a683de88fb00940c68d9b29e22c2c6988ae2866b31046ba8eef1cae3aea185c7bf0bea0c2a190c02501424c444058335027a0c8219ac0250142168c19a88af21c60d649da84479df646ba1acc8cd24f2395ca484335a622202c190c1291aa20c848f2430b90b21dda14fc48d1e4d090e01490c70159028671580a1025b2dd44da802116ca53941d88b570eb200845b2851f1a422d7a050c0250252028409e8d3c814304b4121880f053e22bc0508fc10d1e0cd446685c904550286012818d053e090c096880f014204a449e891906162c245828b0b0b3e1e641ac891f107e0cd404c817b02d22b8a1d7d49b16010c2e75285a115ae13ac2da833500624134a57866d0b5a42846ba429f825a090c40780250252063414f868f1ab20bc617890a50cee2f7a14fc557127a24eca4388e120321e0c68f8d51058206dc14f830b1a8e0ebc5648add042a0bd41d843af8bce1e52178c6750cf22f6a121c0a1025a0094408841705e2111ca5783af1f2e090c5ff4447806200ac01b87bb02250ebe09c80150b3e2da428883af0aa6434423e4417804a04a469e4341806200aca0f40a1825a009405080d3033a111a050c12d004a04a4050880f0aae06741b189e113ba278c2cf879906b2)) (q (ReplayFast.packedGroup 6 0x169439b908c864b43ec1cc8281203a29f45e8879b067224520e6c487115607340d083248a131d0c6808ef305bd0c960608593004229e45048a471796063c53d83250c4a1d5c60f87d4831f03040108a5b069205a45238593215e1cdc53f8b130f3a223c3ac8927125a49ec41e88d7183a150453a8509031e4a020e6c8ab090e03040d0802114f2282450c8a4714b62e2445981cd0692207c88948ab9156068406080212a562f2a455c0c111560e644a1c1a1116700846ab8a5a915703040d0825b8042286412d8a5a90a70d245cb425b8692087c6ec825b1e42389a243c1a1004203042c98a7d14f228241ae81a50cea26549998e2514de1a3c26d8c031c410306a7488ab1ff2068406088ab241e2b14a728486851b0a34429486799b61dc467748379b2639e2391cef312f109a650a8a4d14961a7c391414b871e474c629905a818353a4060414394aa0dd451340c19156483c0d088ab018253940a18a6d142e29143cc87590706428c4938ecb1efe4ca45348fe31a3a298c3cc89430b260d748da87b714be19c491485a114ba436441b8a6082870694a7283b10a3e050c1a68169132234dc4d3414384d253941d8851f06be078c3cd834d02d2164c0a1854b0296537c9b8887310da2a6c46b89150b7241e43db8ac90e2219c40698fb10b422a342538aa7106f356c06b866c82970d340a588aa82870d34455814b15850306455920f03420694a7282690182269c4c9898d19422642060c3b10a3e0d7c0f194e50b6a2b7c2a58c4d106e29b45038a450f32430c18b81cd125222cc82e88c910ce298c30e862920de030417984eb14ba1c4414081430aaa0b647c993b1202201bc6db4837a9ca0ec428f883715bd237e46f896c906f0d3441b8a11264a296256fcac314d2328452a4269a65222aa12dc25b22923762131c1db04d2098a12dce1d04b6340a455d4e311551e7e2cf8ade89e713cc3cf49ff93824862191c32313fd127e95f8b28867f0cfc24f490181e2240220bc5dd082d2bc60aa944a8d5b156435649c59c32096239fc39917910f7639f83dc90a3034c578483384ce21423adc75b13891c863ad87208a6b14d461843e388ce0f8a2f7c7a50bdd1dfe958930487db16ac1f643cfa91e0f3a300c01110650ace159849689871dfc8e841ff83fe1802030c4c300c136ae7f98d6c8bcb0d342f24da7a35e3bec93c4da3938248148394d9d8172038c18e899a915753a40d083b91b3a368c45540c1862e03026d1cabf10162aec3aa8da29b4b12845504da3944a2afc5338bab82d20d245d54d9d877206844558e6d29ca367452c8a1d0b6a29b412f8349043e2a6c2d28dd9271a52d404a92ed2a8e0f926d0d04b1bf1367645594e51cda36846ce4245870609126d0c80b1cda164c5058d9fa34e1a645348a450a960e0c7c684ad097212fc5308a5f1fb629726ceca0b1a39366634c8b7a9083192c4204d919326269c505898c9b07299c6a48abe994305a41a48d36915753946508d8311560684640ca6b190229b26c1c34902d235ec4b88d371b3935ee6bd8a0b06ea21244614d7b834228a45018a2a994332846bcc1a114a629645058a149793054c5e443e58b4a3bbc9c683e4805f10ac26891eb201605bc01743e5844e0894976809308e617240028ebb07c90f761ee8d009aaf355c53f46b98d7222026b7d251111d30769198c1c9acf188c6c84d5b88561344a0a91eb2099097e25c87b484bb097c12e869b017251c45394b899432291c53d8a091c5e07341928b889aaf1f645058a18890f29ac52b8a2919fe1e743ac936b1fe2249ca828487154a1a540d28881134918863108b06914f229c5324d518afa1ac26a3c02116fd11fe388847e9a6311944124209839a0822690cf77219d34760d281a1132534561be82c4959f1b4437c4a1d834206944d341d3a292074c11243b3a7164a1c54d8f6915190d9e1b38ace8297469c690851f106e052c0d291a71a42147c4c8893113460de47ba898b058a249c4178f7f26e626620a5c3b301aa09dc19d8ed3240a01cc0dd814a906f469c690851f19fe24245138837058a428c8398927105e3dfc9b98a1c99ff0de41be8a1499f3279c69889fc95e700845794ce798022aca66fcf8b26de366a656cadd031a294262ec021172925be051869912de2452461c1a115891f660108a788b2316448c2891f11ae3f7448a8f8b22aa1e642d4819302d206840d289e713e2262462e850f0a26230c3ec84250d2a1a5c89989f498bb181462e8ca39f9a27ca650c1a1148932063ac87990b22028c0d28915123e3e2c46b894d1ec21f647ee81a114c21a5452e899309aa320264fc19324e132660b491a516e930765388c1d14dd2f9e0d08be69903298450b8ec114b931fe194901e98d3350471984f51c9131968bc88e498bb27ec0ac89f498ab1fb40c34c538aee14a4a904c2b90061fd679087f4983f12e45388c03897e12b46018a6e983b06942dc8995095a300e7ed8a7297e71cf42ab8ed497e31cac86d4bef83424bf25eac1a117a92f9e0c989fa906306844184bd5832627b25c2c19313ce27ec5c289ea97a316448c291fd14f21c445e6c80322392f2e0d2899492ff05a43cd859f12fd2f1e37c87ed0dfd2ebe9438a6e924324044904ba98736061c0c485870a7640225cdd16d20f12e3e26084bb17511fce7908d0f0a76) (q (ReplayFast.packedGroup 6 0x290c198952b0cfa28b2224cf6914650cc601c8a43025e284c1988a2d1ff215946a48a2e88633ec412d43319ff229043cc9077145e28dc18ec37d05d336045e7412f834204ba0b2c5a5150614ac805412f82ca00e40108a3114fe0564a95802102ca29fc01c8a31025e056652391e314b504be010816505d250c40a98021143229e453f859302b245543b0892d11ae03047ee854114de29d4a528f2b14e204bc53942e982a600840b28a7f007228c42da8a7d0f3232a453a8a5b05d219640ac42e982ca008401c8a3114fa0d6c40a8a7914fe286434c859314b6455474e892d0d9a122c46b8fb7292d05960d094e902ca00e4224816505d200e42c9831d14b2290c21880d70662202c3368ac316b61d5c0cf80d30b46359c12d8ec30aaa2a6c9319220866300e41748165063a10c45368a4314b20c941988b6d05263512198c0d7068a0a0c1ba80390b264f7c74e825b1fba233c436833104aa3432218ca6d14860d1452c832506ea164c3668aa70d3612b474e880b1586152c5ad8757033e16e43ea918f01a6233c311871110c6227c12d8eab1f62146c8848a9a863b00e40b2832503c6164c2d4831d01ae1fcc8d38d9f22de05a467f879d124e49ec12d8fb707de4d8c9ef85730afa10942c284311182060c36484e90a5214ec30480d30d42249484947f3863a035c01c8165064a078c2c98a0b148a3d8449688d71fba096c26a8559216a3edc9b193df10ba3e042c2807524150c7601c8165064a0ba42c9831d1096367c8f18a4d0fe6295218ec6cd064a202c50586990b26298452284ad071a1d647518a5f21b2136c12d416583423e5c0b2952b20ee1b34174928b00720c7451e8abf144a299c55d83451a450c7693f80b92a56078c9458f9720ee00e418e85931456290c5538ac30d3612b42a585b9119e234444f8ecb16fa120c8158a9b07d6034ca058a8c863b49fc05c928b20ee54ac01c85931096214c1a28a69063a2982429c5932a5641dc945927f0172214c34c8e2690a7287c513831d895a0c742a589649097284c5178a37147e1fce2569182889311245294325864a285235cc71b06b63452174c1a105d119f63ac838f01aa368c24e893f145e052c1bc879d18da034a2b2ca2f069a290223ccac506b6290a224ca3d157e478c5334325942628ac8f18a1685d35394a748325007211241748d7b190111261a48357145d0c966bc8a4485d3360c4b8425b94662a3452491e314b907360108a5b069a29f20c7c0b901ae477453941598b26008453d8a7f14f228642a594c901833f7460e40398342063c0ac80210182296c1a4803920c21ffc7c481cd14e24bb495640398042030452d825b031e056453e81a5132a0ba45238039143203545d44039804205a40d289950f36164c9b5837510e621b49b888d7122a41e4388803923e64a049438a7285d30304010825b14f6296c53e81a5132a0d244a4818f02b24e8450c821f05d229d4a6c8a5b1432087c1cc89492a5a421c825907323e61bb4a8e8a73292a37ea174c39906923ffc0b994d92a5a412c83986e7198600cc6ba425b818205640c78fa5100630ac0d081cd8042296c9bc8a18831f0684174818f02b20084060859314b629ec53f854b0f3a1d540e6892104b61ae4a9584e914e62c4c6b78a7512461d0c250928084b703040108a5b0f3a0d240b481590b2616a449086b92a560354539888f162635bc6ca8927124629bc5388ff1118212748fa85a50d0e0cdc212847908d646b47798cf4839b030401082e914f629fc0c7815914fa073453a802114b606944ca834904b654ac3888b1305890ba60d08159031e0cec01080c10b26296c53f879d064a29f440487371096462c3e682e914ea19f43438b610a823f245388a47162642443ac8923096629ba192c02101820c940e68a74864b03040ac873d04b7008452d859312421ae4a958a73111e35bc4938877250107362a084e90042030452d83490f3a05a40ac85930b52248435c80d52a5629cc523888f16261d644938923118211e4681418f8342056401080c11432296c53f8d130f3a0df47f889270fba2f3c34a8a73110224820acc25b039a03040c781590342008452d8169179603540108a7b0a96252453c839b23d2164c43888850312368c539800300e614a429c849d021234fc2dc8099209a254446788d114e2138427488990cee1124a59415983421d746888141018242bc1cd802114f2296c53e8a731796056406a854915563d04537418f8342063a174c5771f95063e060818f102e008452d825d869238aa0c7c021018224bc06081cd04b6437c12e81a1031d097e39b87a50f4e35dc32081bd173909764ec80210342296c53e8a7f1406291a12dc0c113b206844558853064a008406085931432296c53d821f06922f2c2a5825b148e0dd412f8da114e2300c2dc88cf10da4dac198856504ba1fcc6ff425d850229ec2a585b9119e215446985a50eae25243d185a91da23bfc12e81cb05ca0ba43ea918f117e187438883e90c361f4c7de8eae84b70e6412d48ab8182250a429c0c113b2068419280c11032008419c85931432296c53e821f02d24b4c6ff835f2095207e4368d12890f1e8c3fe91130f9e3d3c3c64325839a0684192433980420d7442943258182164c0108a791432296c459821f02d20d241928a4706ea097c9698a7114fa) (ReplayFast.packedGroup 6 0x4a2c8f489a30eaa40ac38f88b105f63e2c0eb916f1319029604d80391385026e0d081330042050c0b58a47031e29ec0cf8a750eae152c4a48039093e04bc2c98a5b237e29f42d1809b01ae196c53c80c11ace234c53788c90aaa14149ef858d0d761c44a2d409b826600840a1816b148e063c53d819f14ea296c8df8a7d0b460a0c2758039093e04bc16385b514e6026c3ec87ff1cb20a443ca801102da3f4204dc1330042050c0b58a47031e29ec0cf8a75237e29f42d1828302d21d5c2a58947128a00e424f85930182359c25688cf11a229bc3ea918f113215542ef861f0e221c545a2922324424a041e28c4b022a109c6ca8445013602941f6418f834204bc3ae816b028604cc01c80211292291c0e68d111432063c3f0825b14fa29e452d835b0b2600840b4879b06ea26ec75c8a0910e642d446b9496839b04bc0108133007225240c7825b039a29e212dc557191907360998021007205ac097818f0fc229f452d8143148e0a0c0b4835b0aae29cc3ae8593071a29c42d081cd04b60a0c1af87ed27a654cc732425b8042296c2ab8a47129247a414892211cb6543446541cd850605a41ad82c700421fec1af839b27a62864388869b244639820c7c143026604bc01c802114ea150409e802114ea23a452d834506c229f43fe8d5e82d706840b5812f0732054c099802114b607340c785e914e5063e099802114f6050c2a58593025e52e453c80c111a23b2c8158a75119e227c01c82c721ea0e640a98769095a06244a4869502a602e40c783d7090629c439683eb14dd0736099802114f62524097839900720b1c87a8f5d0286164c40c8a7d0d6a1e6c8028a731952247c53a9073210e2bac46b8bae82d70684097924d0732054c0a181330072008453e81cd14b61e6c6548a750aae05ac06b818b1d6a53b42bb882682d716d40a9812f0ed204cc0108143249a29f43cd8ca914ea170c0b48039058e3d744018a79129243d4539838d14e20e640a991010312502c24841438266008401c8268826704bc90781a102d6096c01c812f072605648f49247052204cc275814326ce035c2bb858502de062429485390a7625a4350849b241a24942444143807204bc1c9924702b2096c0b591e9052204cc18e859302820c140a1832506f60cc41868a6714d248e498f430d84b600e4097839302b2491c2c98169068a0c3455d91bf15790c362aa839302b247a4923838d158248d4186875707aa01d43ea918f0c3a1c448f6921124410e362cd850f0c090dee5298a5714aa29141ad863e863b04bc1c98b81028205ac12d803902b247a492382910266050c7af83cd0aaa136c09c802b0836502c29c8184828705040b5825b007204bc1c98159248e164c18e814315762af48df8a66828700e40978393248e056412d91e9052204cc2c9814314d248e460b8a5c8287096c01c812f07260564923859306f63f7446788d310da23240a18ac1061a50620a1c25b050600e4097839302b246fca6e814b02850dee54491bf15150cc65308aa5237e2a8a18eca5314ae29545228a49284a401214ec29d095a2a1a14ecaa1097e2a02099c59301a604f433e874b026613cc7bd8d551ac6353448d829d05c6238c8fe8a4482d7096c01c812f0726056492382c70b6a164ca9581531eba1da488090872a5a49fc83b858102d60c1418e83250662155446e909506f50cc605c86950b26124429e853f0b72233c468889f1efe476c9ff8a61262e2a92192ca5f152e2a642a5919120090c76069867d1d9a2d9a182c30509723692182ca95095a2a3a0b5d0770282054c5b4927f019e16142c091e90b6a4134a8384910a7a156c1ed847302d61974182924284b700e4097825b241e28f212dc03904b628b4097924714820e4c0ac8a3f0a9624fc91a800323d20b1c2c98565145e181451a904d063a034c27583db0b4200bc51b84ad0b72233c46a8f690296227c47c8a331426188c1f59462863b152c3028a350eae1c647b6844884b700e4097924714820e4c0ac8a3f0a9624fc91a8593220254b493f90770d2a159451780b9146e18142568a350b72541c467875114650566402831a825f096c0978039063a0684010815914fd0c760108269834228c2097c1a104b6008452d8a7f0f3a04bc204952b14e60c7450c425b834200e4097840902820cc4134838f01aa54ac0a58da301a6137c26e813304b642b48004269866200e4097840903c60ecc7fc8593064a09a45628a6d14b211e43cd816906ea46fc4dd93d3158611fc50842699ff209a41c68a4514d629a42a58b1a8813135c2048539029a2ac2204c0d71f2610221c6c80f064a3fe42c9848b04d229145358759071a1e6465490d914be034c12d84dd0c8a3ec41e6875b0d5a453a134c32509161a7c2c98cff0f3a21bc5bd826914ae249c4968ca91efe235c0699003250e1c44218448b949a478c53043b383c60cc40978ff90b2641dc3a9848b158a29b45618aa716d2152c8028ec70765122e3a990771ff2122c32c86b914d648e4534835b1a4251da35cc75307163e547fc85930f3a0df45e78927125a3b2c7bf88d7250e19f435c8aeb16d11ae65449005151519f62c980d306ee13cc58a46599ff241dc3a9848b07163e542c98a29144e285c5b4879919524014069891f15d6235c9438a1a8917287c5528a610d722a8a198c0390b26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x121a32dc711140909a61c282688cb321fc33b863f80422eca31acaf503262efa310cb65068a2e5230fc0a9085e1a8a302c0211619036e06d8e391c821b5c72140db81b61b6c36c8e4681b7036c71d460383be4ea22f2c2350bbf34bc27a8ddc814b539405245b9989e3cea2d4c38925f50296052833129463f9c5ea8e130342064c967834919f1091e2d184eb235e35d460d80a90f861efc22a824719790296a7280a48b3709047254591827a0ab22c6c2351bb5159683f8c9d046e0b022a4c6e70771143e93c850ba5da35d21ecc3d9016513de0e092411e2213ce01988cc86c7023c1b144b3a0321374a0e86ff0c7a3c3201fc2cf007d12866ba927901124bb41158e570d7a4fc224fcef318bd12462f88ee8860b406465f429d860a3d7c14e448b9232180a244c1e10425120e4a58b5688732e1c5a3831b164d068e1e684db19b9036606c8438804f27e455b8ab914ca009c528414f89e2053c0d140278eb2009c9c0918688ff1e6488787dd14a61a6459b44798c6a0862149c7951fb20a4a224c331130d11162bf8579234641aa218c09b14a1109604d8b908813026c55c43b781362aca18fc55318fd06a619889e28333466c0cc819703510c2618f8b7106122e321adc35b076d0d8e1b1822c87e71b6c71143ed85523e9c15643d780e20fca1eac2df023e0b5a1dbc13301410ece1d98383070a2b521d9d3c5161502ee59d89c701762b8a18fc31f278d09165068245156906a60d489b0873b064c4f5438d84b629921b0c13306c105660f9815886c300941adc35b17460d145b9435b86b60d345af424595662ae41228a5086ab01d4084811309aa4c021a1c755202507a60f581e90ba2003414a431b91b60e0c434910e85f70d6c05041d7936618820e6c09b1659067e4ea819e834b2f9c673419f97de0d0a0bdc295055105ae16f816b05b100fe166803f0a1505ae16693588267026c052c83104b6064c09980a50342069417d816b0a960d343cd809b13e6262430289fb26e6539c5c5891513e2128443689f528ce1c5a0b5c54b03420d3404d89f30c0a4b3c4fd936d19f22802099c17b02d6029412d81930f360cc4a8f82c7100a0c6c1af9081013633ec0cf81a113d627a475c88fd10e6235c099419f8f36026c0cf81a1136a27ac4f98eb910ea4c5a0b5c25b02d605ee04d883082d7064c0d280a5265205aa099c9f3026627c20b5c1a1069a026c2d481d7033e384c4f98605262e253c2878549122a27d43cf89f11f1610949a28360814b069405241598c522c72052c09b17aa068404d883103260564052809b1312073404d89eb0eae0cc40b589f10a9616841c6839d0f360d340b485931eea0de44938923107a3dfc253817b0f6e0d540a1438d813627ac8df89e9024e0e341ced11f1c250e361a68379004e4e0416241cd81360d343b7936d14024b3c67c416b9ebe48a47d8812727761c442f28099228a3bbc8d7415981362f5404d883102d602943b7809b03424eac1d88391170902961c682fb01362f540c981cd02d20cc4a8f815906be201416390810eba026c2c981a1136a27ac05293d28197032c087438d82d64ca417d437b844e35d21b0c9ed13ce28048aa89fa866306940c743258b4a510a18ec09b136909a638c831c831f034c0c782690326026c192911f15d10c9604d8ff915ce4ca4572871907620d7c18ecf8f02ea0b12134c18f1ff2063c88f826901a6026c7098d9b10620ec41af888a84d34ca40c7c18f04b5073604d92d4831f0bfc0c9831d031e026c0e6826905fb20041dc426981a6026c9d592d50a82026c2c9834d03421e6c30289fd13d609a44f987190eae247c17e8f6d122e22e418b89f10c3a13dc4f2807709b64ff218ec18f061b20141dc42ff81362f9a0c7c18f04b50bee04d8d70831f064c04d8e13031e026c0e680d30a820bfc3ce809b0b2606845f382fb234e27ac1bc91f124f612b425c89f11946050a17fd2cf05f7026c0d08be71416279a134c09b069a068456489fc84b7026c5ea41d7813607360d08988833f026c6e0418f911205ae04d8bd5013620c404d8e130342026c0c989fb069a026c2c84143813606840c989f4826712cc941412f903238aa08ac38f1315036e36a8e3c8137008404d89210073068401c40c1a1e642ac7ce40a58e223d8a01cc09b1a3a036c01c80c10726056492380a5013606944d289a3237e264206dc09b1a3a00e406082c72102201c3b4815301360294923839302b2036c2758593034a27744d289a3200a152c48f88d70b723f74256899726ba266a06dc0d30cfa3dec48d81a51a3a457c4d240c181363474052809b0266069404d81151346152c4d3879d1262054c060812f02d213ac2da8f970b0e050c4cb8555212a141406d880d073a43940d3899b2a6e26646068d9481b7026c4ee80c1025e168c0a980390716026c4d381151346050c4cb88dd0e2206248f48931014a0d146c8898b03ae367401e8f4b10b6049c06d414382a60e2c0c487550136164c0a189dd17560edc4c641438f3a3f7493d88cf06fa36744c6412f814a026c0978133834a3fea097c115034a0e2c0528345013600e44d289a713461c6c3cd875511e20b1417d837d23d2075c4c641158182155c052809b0072069450e91e305fe2642060c0d3013634742a080a5013600e41b081a5143a26948f189910716) (ReplayFast.packedGroup 6 0x1cb6004872c8e8b00249aa47418012244238fc009260d190600486408e2f0024878471580124a12374c009245d1b5e00490728cf7002476946438012190a2edc00920d510e60048f9a884b0024808434380121d121a0c00911f509d60048fea841300247e141e3801223920c8c0091d5d028600485da802f002400b406580ca230c5ff40658012078c1ae876f01422ae403288bd004e0d040c68b0b022a2da45a9819111be36ca0a5c35f10922e92032c1e306ba1dbc0508ab900ca20446af815d1cf101963b78027165e0194a7292cf04e9019655c832918422e4480980d31ebe2f4c0048ab90632446c3148065121a06344268b0b0412052c5a941e383421024709418f83c6063c5f041e38dae109436b867b0dd22f6c0f18009001e2dac3b794e5170e0c641a180d30296009c21c46e983421b5e549809b032627ca33dc6d30ede22f2212c1a117bd009e7fc83b1004e2adc5fd8bff0eaa19ec19bc51f17562e8a013c3b106ba009c13a838b0a3e1aec55c842517fa240c18c8df3271a0cda35dc35d0d7605a469b94eb0eaa2e3235dc35d14ca2de45d0851d8632383a19bd2ed219109d66f68df102d2366c28e94f082933e2c8878cac804f0ee47fc83b1071e4b3c6f88337029202641ae8df106be05a46cd86bb024e383c0ae802682931e6c1c7859f06ba0d7c0878001017209d437c86710f6e24544218f8b195a05248878b0a866f0ee47fc92cf07620e3c6f8879b02d20d741af86f30dea137436b8107119a087419b8ff110da249c48a8cad26e6443c5f046d79be205a41ae835f0432099446680991b361aec09382c1004d1aee2cf88951bd91ae61ae802484a739041298e148d5b388c6c3823d1c81174e70a85d31c8117667208e23048233422ebc0091691174e0fe8db88b9b036c5a6954501b60d245cf415997422b8c59d8b9f174a05649f9459586922de22b0c26503d911d61328474851336dc36882888a93198c3799069045513ce29c85292109003e14d800e87db0a6c1f644ed80422bb21b3c36716862be2267c8bb175a2edc2548bbe890b27249ab89ce8893008456343c3986e311c60843c18b4224ec912850c877f00845d64373a32e46844d589e8861b131c18642af86e60efc72a82af1cfd0efe1b982bb054239aa1b9cd6b1a960a8c6a9431d863a28ea19dc5010b4d0c36084819e83c7063457e418f8136064c57f402b805651820a0c57523dd046e004917881cb008447540e3a48213cc0e040af9906370c1008d72813b00941a48b5e802b35dc81f94f30389004e9a381c50b961d041b940098012064c004809b127100260048d60801f0d5c012400981ca027400a85a312fa1dec4c38755015e05040048013001e063c4ba80ad126e2eac1a4811b121213b4071807b01e902be00a8ff925960f040a083c3015e51a476e81e3002a3fe448e40af815e0cec2eb89de815f00240098015261e02bc6f78015101a138a00ac97d061a00542eb85cd0d22497c4c2897b06ba1212186c015028200241e08013077e02b45418d60802b002400a8013001e0c3404d819312cd0efe04e8141077e0f0c2eb85cd08910c3604e8141077e00242eb80130b9a0c3492f80ad0b42134450790cb0a921a2a186c09d02820efc1e185d70b9a0c34224c5a1099d0c3604d835d0bae17343488193090a258a072c0e511250276186809d108d0c3604e8df484a71dc4724409d861a0274198898506ba03944c182530bb217343a385d71d3e201c4c0868b1d310c3604e8331130a0d74072898301a615141298449147204ac4ab409d80420274966809d061913b60a085d70ba651ac4ed86c8813b03940a083bf00120f0c00985d30b9a13b40c780ad013624dc04e811b1d7e15844ba84cd069249743268ce28237027404d85d70b9a25ec4ba834919d220344c0868d0235063e0a080090bae00541e080130b9a003c5418ff9031d13b604d8df489c71ab4715430d866235820c7c68d24be0c32072c0e524be063c2eb85cd0d1a002400a8013001e0c3697988cc81cb25f4072814109a2432c0c785d70ba6002400a89c101b20c34364418f878205040728edd249e078c078802109da4b347fc906d09c624f40c7931a89db255c1e0814101ca3b7492781e310ad138e2eb85cd24be1a4446640e581ca138c010894889c703940ce802112690ade11e8d8e81cb22242e680e50bae1a2c2eb8013056e08a400484e2856f00240098015001e4bcc0cf80e50bae1734276868b001200541df928d0276050440580e3071e176493f8189053214a429d8bd70b9a00240e482b7138513b6004801309c702b446640e581ca0cee19d819e81cb002400980ad02820f0c2eb83c10452138c8de80e50b2a126a271d4830bae004c11484e3001202b42e985cd001e0e2c0f884ed0b2a460403d931d038a233465c89328b2b1ba446644ed8012004c056814107861734007953f00f64c740e280131b4d138e0a085d90b9a138c27685370b2a0e4c68d44ed8282138c3ae85b109da005400986b9248e1e8c7f38171237a5564a63954a8d73004c0a084e3044a002405685d70b9a1a2c46646ada8f23362267d48f08da133c34546a39c5637a411b8e4a86e70a6416c4371885a3c1c235436f86de2b3459e837316710dbe1b8836f167d0dc6574837115c119f606c81088a97152c99144878e6e)) (q (ReplayFast.packedGroup 6 0x25c8cc848c812f137428e85870b0615fc2ba85b50ba2185c28280a9019211b404b818b205e0c2c3f394a88a3b160c2ba80330a1300ec23645058b0e160c2ba81c9002e086428290990bc6060a282c425007e4272246c84b07f6181a23fc5e107fe17fc44144458e8a1bda21ac4ed032618fa1eec19315d90ede95c8bc2876707ec6d9416b8aae1cf40b582d905be192c01f42ff85fe057a1d7c0210c6a0e7604d815e86ab246439e855709d6054c5f9800923461d4219bc0d904f5057e43f815f14a653940d2415f85c20d545fb887f06ba2acc0d289dd073a2f6c34782f1014e33940af86d70ef604541af851f066e2fe20afc0290062057c652439d90fe0d545fb81a513ba2acc0c6814b0ef62e7c7d08bf517361c6c4178b6e829710dc032814a86ef0b3c16680b086ab0d545cf42799cee09e21aacab3180221fc9238bf902d221fc1a494e529d2294c69b8b4c865f16247838434865353d400b43178c820c36421879085fb30a4619822f18310abe35684611bf909de65b84db1e4509c662f8304848b366c31281a484730d245d0420f846e376a0f7c3af1c81073e06981bf837e3842058d1ab016238420dfcc690482335a058c5e519ad01f6129807d046e38a40e78e0e80fb379c6eb87711bc1004e058807d25d6004c97d88cc81630ee400981bf07624bec28f924700fa02c4415880d119a4ba424681ef065e36dc7a341ef83de36dc2f181072042036c40d41ef81362c6458f8b2b26c22cba0dfc07d037e4af42fd87cd100202c40099382837f2bdc0588013105606fc01b81c50be236da0dfc013047226d403e932b15ee02c441581bf25d636da0dfc2fd0a1206fc1bb8ff915ee07bc1608331048901f60588013105617dc92092f111b2071495e8037076201f47fc80070772202c3e387bf0f860b6408481132606083c9ea818128de3b9c8e3420f82262bdc1aa86571b6d07be0bb8175196632bc0fd8c60837f0cc4a78407d833e0d6c1d8851f043e41fc218913f1e95004e0588249002617dc92092f1257a01f4736819e80fb3fe413b888907720ec40848af70f8609c400a8dbb1b6d004e11c801324aa419c4e1905b1369004e1d8932b077220349ad80b11de60e3c157830d0b8e17242e585f1037e004c78b807d1de202d419281411b362bdc083895d03de069470a8625075d07be18b8329073a165203ecf17071e002c045808503de09ec363807d268a2bdc3bb8db680fb06540598db72a1601f2009c5c9071e4cac46690c91dde08ac263826d0d4e004400983b3032a075c107831701b6294a1d9c011021204ec2828776861b07149748015000a144446642af8bf64af4974830d119902c605885f7038a001477d8037257a02947f38ff9259e0ec41c594f1039a41fc10f88a8839b27e40e68ab882b30edc2048a651416288a058c0b10bf64ba40ac40b18162056646685a9076102c60ac90671f2e1f344068fe7010a002c97485c91e2e171c9758033014a067c57b92cf01521b240f685cd016236da0acd2e90b923c5c2e3803320ce3e5c15795230f9a203440580a51fce3bcc77880b5259e0c940a08af729e21b2424e810509b61ccc1a48158875f08dc6f040b1820e01e405842af936a08e614d81c30382511c2e5800707ba034c14b829b24aa511c78792411de63c441578cfd046e08e44bb437f81561b5a1adcd1d114d0d1e04d89bc865f0964844431b82464d1c14840e391ce038a162c66901410a7e3b08741060505260a58daf029207360be8df114160d1a0a4c14b02fa53c444b817d25a20dfc0be818d039a24549678148839b2adc0518ab2829707345fe8bff161653a49948b5317f2052c1d841cd853e0b140e6932917f50736a7486b9265253945c68ab5169e0e1418d81cc858b4ca4583429f853e53a45848b05014624547c582c5259e2b72162c7990eb243b44a683ae853f0b14a72832f160a2b541ae86750d32389414f8e26858b0b145848b0515ba028c1d9814912290b161d8835f0a3e0cdc1628bf6866f1e6423f89271fe23dfca7080a3173d0cbe5fb8b51058b282c5d14065831e04cc032426997562992032c0650eaa09a4162818d14ca2eac19742c586b60cdc22280650a3a049c957835d0f321d543ed82c5124e1c447f882d905025374571451d80ca0cdc1ae84450b3e1e643aa92af0fb6249c41e8ff11efe1edc64c8ae284d30cdc1ae844504d227e428e8adc84d30cdc222806506b61dbc1348385804e22f2134c35d031a2944506838504d2052416280d3120a1c4488d8fb115091116032833729ca1dbc1d886bb0a3d0cde032875525a20cdc1d8400980121112192c009064921de0049230822b002408a487580124bda439c00918c900be004802e84c70024131425f8012097a06fc00901bd0f4e00483d28963002425846a180121a8234ec0090d3921be0048b1690d3002463e4673801219ca1b6c00906d90cf6004833c850f0024143485d801254c242dc00917d5019e004806690af00245f6485580122582429c00915552136004904c909700249514847801249b2421c0091f91209e0048b828fe7002479944c38012130a3ecc00920c51f5600492008263002409840cd801203323cfc00928151e7600493f68f37002485347958012494a3bdc009246918be004862e8eb70024a44475380124f8a3a8c0092491) (ReplayFast.packedGroup 6 0x92a12fce2b04bb0d4ca29418b838e38aa0acc159001e009c3f6818b01921b3c012824b86fe23320e1c7250f21062e00787ed0316000c33d418b801e1fb443d8eb5004e0594426818b0d9e0ce412586150d961974466418b801e1fb475a884d02de420ca3e4165801e134406b842b150647ac29c816502b21f943f6818b0aee070a0e3c021172a0d345e14159804205641a14165885613448f5800f0b4a1e8c0b281c382de14120accb95069a38aa012c5f71e4d003e012800f0755009604d8025001e09745ca40d1a4ce0b62012c3b9001f0094013817d01360bfc007814b0026202c2d283b129ca0e3c0ac809d0376034436680bf1c4e385c11c83190b29034626880d7085647ac4ff91430cda1232012c0d1004e070c40a803b00662f6417f80210136133c53b8bc5175a2edc34b80250aa22c82012c021037600920e1c027102a034401d802d000e000c26d950709e614742eb841d102e17dc319864b0322070c5f88fbe81a3009c40a80d109b6205c2ac81c70e6e097c77980771f55097e26d81c70e6e0ac45029258838f406466e81c081a3009c0e3881701a20ac478485a504bd0ac62d2873704bf1f4c8338141118e041405481258f36060a068c027038e205c12f85f70d021f0c3df919d038a0ac40688455085e113409280170faa033c0864125804e46742fb81c50d02210c15880d10bf21904092830c85d3026c5dd40d18b4a16d4068858902de05b400b42b18a4213bc18b40d18d0216942da80cf24ca01b416c82b101a251bc2c440d1801a160414c85d10dae00bc1cf86c701a10ac63a883f915e104962fb81c5233a14a47c985270dae16140c180cf01aa005c2fc8191024a4c4c301839e824b04941cf425fa51a205a0e3c0270b6a3bf427585a1102a205c0e3842f02de16243df82e90c3d071e0138efd102e238440a85fd0b6a1e6c0e390191de60d5401f825f0bde40340c8868107f20ac2174c45911c216d480c8ef3201a0d5412f41c79dfa009c40a88170e6a521c47085a109d617f42da8857002e071c0b6811f0bde0b4c18b40258c420092169c5cf085a1c5a158c8430b8505362d28ef3038a05049554097815205bca3e402789ba009c04b80a9021d025e26e8027012e1e6c087803903064bc477988ee8073137408780a90071025e019802d021900e633691f6804f035406480391dc2009c234867f0bee16842d2857509ba0534089802d25ba082c3ea81c90b9a46ac15880970dce44741dc85a8812f1bf404b8843061a17e4292861b01410ac69078bcd05610536013803908d217dc26e92bd022500e626e814d00723bcc237837f25d62f1a01cc0270b42033c2d2814d007215cc2b880d7019216d40de81bb0f36005c36b85cd098e2f3446693090bc6119492291b30ab61a8444383fb204608620a6c0270b4213740a684651de6504c77e414d8072137401385a50b4215dc06b80d508de178c1bf814d25d24bac2e385c9159d05361af80d701aa05348db82d304323acc7cb834300422e6417443438042026c5e142d38dd61a8a0a6c6f90df6191c04bc81306620e1201cc0270aee137480c846f1e1a3c3c2e485f1029a1be2013c0270072001c92c816d09e2035c06a84dd0b6a3bcc0e283710b8e17c437c86ff0a121b5a01cc4dd019e213406489d3002d009e06480cf09ba00e401380170076175a013c03909ba0d0c37c85f10d2600e426e83430df218c42f880c9019e16d40dd801709e205b401387170bb610b43ce87d2804f033c064809700720d0c45a84dd0df61be42f8863101ae0fec0dd801702da03542da84f106c62334169802710250b4e3cd801702da061427885b50fd608247c486a1104a0b4c2ad84250a190d0e04b803901ae035406480cf09ba0d0c23681bd037646dc00b88cd0bc6178436880a104ea08247c4828f05a61c3a2f0c631279d11b626e8343007211b42c2814d81ae035406784dd203212cc23785d71e1a05342e381850a131fb436840978072035c06a84dd0c8e555c37c8803012e0d0c36885c720323c34237446d89ba406423543438192033c33386650a09025e06b80d50192033c2da81bb236e005c46684f102da178c76793cf0da100e606b80d50192033c2da86870072148429285270a520d0c2ab864711c214240dd9329002e05b42e68bcd0f1a1b9c0c2835f012e3cec3cb82e98042026c5a08b95176e0ba45e2409789ba11b408985830416025a284c4dd0a110d0e26e83430a1347fc4e9919c868700e433f80c9019e06ec00b85090c621924425828f0686156a284c6870192033c0dd801705a600e42848467236648dc09a855a8a131374a0980390d0e032406781bb002e0b4c2fb84dd0a12082c08942d385a6171484e45098192033c00b816d0a4e1494290867f0d0e16d42ad8425213a1434147885901421eb4357861a812f186c2fc884a807303540648ee10cfe1a1c2fb80cf09ba025c282845508a209c4284802d25ba1f540e485cd23560c3401c920f0563008404d82b112a100e62d480278072009a2e6c2d30e9e42722d4c81309c51426067809701921374284850508aa044a284c4dd08d2044a282c5b523c2123600b884d0a11025e26e809700ee47e48d9409789ba14742c180970dca4b743188d33091a1e6c05480c90219025e26e851d012e1e6c05480c9021d025e2fb85870d0e))) (q (q (ReplayFast.packedGroup 6 0x56c638479f8f3e454c0ad8d3c8f3f347c0ad8c748ed738443b5822f845e41fa3b5cd1902b631ec27a8c768d771aec69d816118d51aee0ad815d191114ce29685330ec910ce61d8c3d1e0d091e3b594810c3504de2d68f27188501ee0cc81bd10221d0c2d18135026e13ac12384330432149429883f9168a3dc400b807b015223343df885908b21c540874433848e086409a81991e16173c0cf8d9b0faa10cc054927500f910ce123821903323c2c1668135033e1f541d8881105fe06ec2e785c7119a1a3421983a50d760364a2644338b9e171c346860321ee4b3c5a286cd08b210ca35dc8cd0ce2067c1d8835f1b3606640dd83a501b2043c13d84d10d2a1aec610879d15722e445f4856317a51e763ef892b11f251ec542818d15f51aee7098bd50b26152a237c49d04861f5421980a9067d091e0ed81df270506666ba82470f860664403880f0d7611bc4f084370e9714740cf4735840e257a35dcd750332203c40382470be61f0c17e91af18361d2c3a386bb0e0a11a43918f55265d11be6ba8199101e091c3e182fd235e306c23786d90e62212c6ba8c1b05fa091c3e1819908de203c40385f30e2219c43488f070b161cd43ce8ded25a24e746cd479d9aba4b3c84747359aea091c3e18199101e306c8d782fd08de1b642f986911e463c1c28080a5268d1b662f9922522723cec165446f833e11bc8d780871e4605c2237c199101e201c6ba82470f861c8a0cccd75048e17cc3e182fd235e306c347942f0eca066423787831d621e7ca7f446fa35e35d412387c30d1e11848e0823324d60dcc0d24199a35e35d412387c30d1e11848e090bb0cbe50bc3a7823305fa306c7aa846f29fe3d7c758819888df35d412391af0f861a3c23091c104661e0c0ccd26b03320dce36c8734848f35d48d7846f0e9e091c17e8c1b07620dcc7aa85870fce1efc9d987648e6b379439a8e268ecb1d3c78385ad0d1a1efc79d4735845e362a237cd75048e46bc059867f08d2203440382fd18361cd416f82d708de3d5239ac7250c5d16e616f82ad0c5d091e39a82df0e6a0bf48d78c1b1aea0ec416b8247100e203437785b9059635dc17a80a5042a07e476d45b9815219fc2dc4247a35e00c44b58d7518360bf43a9846716621cd41238335275635da2dcc46f0b711d4e3a7868f0f7e437239ac73513691d3e3e384690d1d1cd68d7872585360aa479b82ac8e4710dc28e471b826605222c8c59113691c5e933840b055a26d2122c24515ed0dce15683728def048c14c46e58f420684178437385be0dca00ac22b0b92175400a46cb8a4a14a402e46c78bee40e2361c86719d90dee1f6862f1aee1754165837a81f333cc07c8c708d770b2c9c240b7812a52d405b46b9a85e4f9a349c69321e51a9e04490348d4b3b84002919c8d3b4e34287459b9c56166c66c469981362d92317c62f01c91a4e35191ff09c518be7fc83b9100e0d822b5d0f31e1a138a1e9c2fd23fe187a1a7c55d09d61554795834f0eca0f4c317856a8ccf3e4c33687d48ccb01cc36b447f8db211fa169c5c905a5042e2ab810a8c4b00cc312449f893e0c1232bc70d061518d638380a08c4b0a6c4e6460189e21802310c15300cd130e3be84c28bc317843684323a2a631c2188cad70d4a0c8c188461f985230cc11b8c3e879f173c2ea8663079d181e019802d12e517fe4668ef11ae90c8e1918a7a8bdf17442e3882c85f70a6c17d45e5919a4ed48d745d7859a4ed22e6d4c50aa103ee60c8c33047a30fa079c0f3191e03ec63341018b9a38ea079c0f30201170e64985c318e1173611e8d848b8708f4645459582460b622a8c08500aa005a2a1cbc1097a22b228ec0651b350b1630482c48a131cdc16f41c386ae0d240e1448d891a217a27bc09b16fd13ce04d89ce899f46dc08744bd81362f0225dc47b0219129672b8588891b168c8e6446f8e1a1eb20f4c2f503d111b6548899d097612945f2445d8dce43d4409436f9006209a07dc0f718c503ce07d80f282030404683436786ce0dba226c2c71eb90fee25a8bac840b2c941028d7c873f0364153437f88ba3b9a0afc37f139e12f40af437f897612e44e8436d8136064c27643538da600841a943558042133a1a9d369095a2ec2158c15f26d22ed212fcf070bea1a42125c5971ed5083e26f9412838700845ae40f39a0e03cc667418b8be23c3446641659c3a083c71641598faa4af20a8c79b149e005a04bc09b001e009c0ac80d50736522c35e8eb502be054404b80250316206486f81651db2070c78b90c88387351c0108bc306ba19d474382e71b99059646692071099025e00787a30b4a1b0c04b87d30bf61d4c0e48c2701ce3bbc4664097801e1e8c2d2839b01aa3ad42da85f703220db427787c31f7a025c1488acb272d025e00787a30b4a0e6c06a8eb50b6a06ec5658097240e005a0a8c00f02b21b0c2da824b02a216943d18ef302ca0c943e98fbd09de490497895010e462b2c058895082cb1d4c92a4151831613dc01380251de6003c0ac839b01aa3ad435e86c30fd2206421c825f02ca15dc0c2852902a2175c26d81c284bf0e6c2c2842f0d3a00cc11588cc82cb003c1cd80d502c9092ea95815882cb039c33d4159801e009c0b28a9d02b2097c3f6887b04ba0ac48db824b0322185418bc5431c390ac67908d031c3a09446ec424ba36e) (ReplayFast.packedGroup 6 0x106e10592ba8203040471043d78fa61f3c3ec8816879f263c3ef43c98b6617cc1b785ac877b0aac16a862e87771ef43d6417b814e05ec31743b38a762aa21c0c5590f164ddc21c432d8ae619ba189c0311eaa1684989424f8112438c2dc414d8066053211dc2d70c5d08d65c78c568467026c59041b38582012208dd26722c9031e64583b31c1d01c66048c3304763062034c6690cba35d2024c0491312064c4cf40498136267a01dc0c70076012480c8313059e01a461f403b849e08cc29585210842012401d84eb221a17f42be84ef09e214b42b88ef3036601c410582350236254c1e78ec308e202843438380846714ac290824f0842031c02484eb221a17f42be84ef0a5a15c43a387931de606cc105823512a60f3c23880a10466186a127c04909d6443422d84590101031e12780c7009213ac8868ef30366187c4a98080818f093c06384eb00924434295852d0a4211642108ef3046a082c1de938d0776186a127c24f0627012477982350c6e0ef2127c4f1018e012401d852d0a5e0f2430f92ed1de6378c82b84c720e908d62758c290c3e0f9c11a41b38a56148426d93dc818f13c427782990092406416c803b036501a60248ef30ce200ec275910d0bfa13bc278852d0a42187c0348c0908b6022461d80171a120f5c324820d058a549475e8c4281033024034cc33048230fa024c049006e06ca024c08108e614ac296852f0a42031c2fd82cf00d2107c619824f0a0a4ba4614861f185e30b4106864b00fe0124196830114d20c4c52d424f9866148429580690836107c2398c09046a090461486f1187d01a604080c7059e1d346168c330bf611cc295852d0a5e148495e92dd0416106461283012a4a111c621861b077a30a411a832d049e01a413d8b328e9b30cc61f861f0482141460446f18de249da2dfc0d31ded14162399272818f0f0c2758950810313ac04080c70b7e00b4784919d0a0916fe290852b083e17c4063808108e613bc2758fcf046a19243258c290e9a49dc282c1bf12a10206239852b0a423c3c78685f10102107a239c5bf09b213342be852b0a5a15c4290876b08e617dc3d0841f257a08d41058c29077a198c8b883818c3614141c086cd04da0ec23d0c5f7046a30a41de86371e251dae2df846109b6254c30f4753985208d66048235186516fe29585210836165696e84188a0b16042bf857d0a5e15c43808ef709b63e4c0c180cf0a090c2e069802114e9037e275938d1596037c185443d8bb62b2a011c6f30dde1b9c2ca80231bbe378421e8de48b2b008c11a8e211c4e10f4711454b9bc208d471142b5998e0ad415d8cb486ef0ddc8d74255846a375a08fc09b17f9029e2dc83d5023e0aa4317407f84aa1a3c03f80a70a961bcc9c68efb000a023c08a847f821e067a21ec43d08fd152e053866304aa1a442fb807f1f39126e41892d084ab0ee405386631ff21a342f592770eea01fc4058dfd04aa091411fc23f06f70e3c9c642558bd6198c08cc3b113424f0c2df40a782323fe4053418f86ba2072053c11907721bcc12a85f700fe0dec1dc880f223e04cc66481b5014e063c5ee437b8772203c88f82b9022600b495e81c902660e1215cc34906b504ee38c91aa823304643ba91c70d1e01fc8d784e30bee004c3e387bf0f8602848828661033e0dec237813b057111be8d7922d007600dc1c6c0b101a504ee0cf91af03920e3409d8123023a0b6209dd1af0866034c09d80b088670334138438d882641ec084821900aa0bb2066c5250aaa1384066849a86f701fc60591c70eea46bc2fb80a10cc21a3c7838ebb09e2034c886904101610ae68e38775235e17dc0508661220a043c089804b005a01dc0e482ed08660ae419f42ed811a1c54165c59502e1095603f91ae82870bfc34d8143017d046634785b50eea471c03f91af0bee028488283b907621f1c28f81190e6630cc4324119823205dc66041198b6a08d46048cd51e0e09540c08caa80ff02cc08c8029016a01fc17685b51f2614bc16542ed81660464083807f0d1e1dd48e38029016a021c78d837b05da01dc978881a86f747042fb80a107721f1c21942ed823200a405a877700fe3c8c19f846f0b6214ac165c753077101fe08c80b30bc63c6c7fc83b9100e1b9c40783b100fe47fc978820b070a09ec052809b074901fe059811900523c6c1dc83b1101e1bbc7fc82cb13c202d40838f23105206641c581151f264f542df837b0a5214e403f9385244a4a4c20c411987721dac08c80b3006602d4379884e823302cc3b592f1006602d485b85f724e61a3c88288890772200417f83b102220d7c24e87e9105a13843d0827b041a04643a98c4505da06840c989fd0b26064c1c6854b14010bb641782ed157120be4178c5102c23012417c349115120b604385b1114a20ae29587648fd3021c2da8f930a5e1d923d0c76b006642dc34785f70eea44141dc88010bb602d4043808b24e64e0c05281cd0d76120475d8c0f29e107360e68a228ed73c543d0868f0fd2306c17e83b90f8e1efc3e1875310be32f439280350816034c3b5831c8fd31e84444868e8f434ca47fc89e105961fa43d094e5103706641dc47e98cc6415405080310be616e23d0cff901663c8c60d82fd07720664379884f076204447ab81810b724d1c36c41ff880a07fa3cfc2a5136908be3cf822f1a32)) (q (ReplayFast.packedGroup 6 0x5c03f825902e202ee3bd800e8163008c017807f01be175c2348cbd08ce11548ff92f10bee02c414580bb01a60f0c3b285891e0e201c4068708817701fc2348cbd08ce16d42d985350176002c0ee80a504b21f5410c86bb0dde073205dc5350b6216d442689a9186a034c0528185069202ea058c023005e01fc06f85d708d232f423385f701a60f0c06c8765100e02c206cc5b3016300bc03f80df00463c542eb8469197a115401992f10bee0364058876f1016203c012853305fe3c6432f80450f220cc4106813704f6052489b4137817e311409b40d980fe008c2308455005e17dc2d880d9226a1254373882a81b300cc2f19137001e46a49c140b1805e01fc06f80230bae11a465e80d308ce00cc97881d7010a178c89b800f07624a7c10c86ef10221efc1d280b101b1075e0118f15004600bc03f80df0bae11a465e80d303ae0794406820e816302c4300420f80fe008c233802f0bae037c2fb946f01621d920f2c02f00fe003c39141d783ae2044373818e83af008c01785f7101a067c2da946f0ec9063e0cf83b103ae147a0c2cd0b1a0a13d467840b19826312427a8c388047008c1d8408d830a3872011c0230f7e00bc3e3807f01be07548ce81e518161d4c058828b0716063c22c808d10b10796017807f01be008c3e385d703aa467434087bf06f6131c4d0946f15961dfc069847f08b2301c60a41d5800a3bec23740b180461f1c017807f01be11bc8ce80b1031f063c1bb80d2816300bc03f80230f8e2034400875318161a043df845108b2216409182990ba202341c7851f001e1b2415980b10353050c6f240b1843e0d6a011c02f00fe037c01182cd0162118c77981d5101e06a478c833522e2197c60587530dee097a0eac02f016201fc23181d51e320cd48b8865f18161d4c12f812327560a620eac3b1005e02c477986e703aa13bc386828f1dfa083c0f2837b033d079603f84631816067c12f81e50a3d0a3e0ea870d00460a3c277802f00fe037c16680b107621b9c403845908a2118c7da877f008a2b2c04681f78a3e003c0f2c18103af0ae4399408d82e2023423f41d5805e01fc06f8023059a02c477983b10dde1b9c22c845110961ac40eb8fb51c36082c08981d483af00bc7798efd041e07560cf838f27aa531433641a9aa363d0c77e41858b1a332a058c02f00fe008c0c782cd01be17dc06980b10cc645c40c280a10dce06a433189a1271a079413c41a98532004477d418f8b4225e20c2c3350de6203c403807f0ce23bec047870b0b16168406983b106be0dec087849b03ae063c38c939d137e06a2011c02f00fe037c80c93b5248246740f98005030a0cd43178efb23560ad40119140830b01fc01780df233a54e400393b520320a541c6919d005a4904337914d0d49037e7858707059e1f0ca4c9019078100be0178185235e49e433187c300fe17cc85d8635101e1bcc61180df0b421c2c77d4185805e1c1c0c287c307624c1478a819907264f542108600830b0ec46ba808901f6310401787071e2e3cb426392910cd64bb4168932706360a647918669085a17242c482d3089e16843a38783101e141206fd42d0cc601fc2d084eb08ce114422c92e30b121efc38680df0b7900be2d3807f03ee1684275878b005e066433181851f52148c3ad870d15950616a16846708a211649718589033e41a472b402f80fe1684017942d06f6061c0c2904b0f2a14a41ed8fa8805f16d403f8fb10b4213ac21b91af08aa119c2308cbd1f52470479b803129ca045466283b10ba2175438683930a3e011475383130302109401781110da207540368733233e49a40fc83732996019417f41f78b4e1e2c3d083b10e4a3c540cc8ff5071607dc241828f0fb350dc16f47a18f16169c8d783b11df60dec38b44838662120a3c5c5a71016203c19a83b103ee0664331875a83ef0e2c0fb475b876226840fb470f8aee2b2a385c089217d1b167248d8d047a38a235ec8611c1d169e6ba92790d3a3c5c2ea92cf03ed121e26786f8845b08b436791b8885f1f74a938b99172d097e42c825e87f7326c94a8c7285df1c3c21842db885e3aea14bc097295a003a0f1c4b907f5024616d8b4112aa2e52039c6d519a901a6039806903761dec048829680e703541774069890e01a42d3830f066a50bc7d6875b018a0854036807301ae078a2d3c8030d5e21a2177c297073642bc7d290df0d7a214c6bb85cb0d1635d415dce0d24f10a5e0dd877b090e0a5c1cd8fa50d8a025c19c88531e820aea0f1c8c50732054c0f142979e42121c0dd877b012e0ce436b848703761d742da87ed0fde3d9462d85a721ba138a048c2970eba16d406780c9236e3acc17781bb012e005c36b848709e205b43f687ef1eca0242177c2ef04250a5e1cc90fb21be054c36b884723d219940c480d70e160a5c0dd80690eb51dae343807e80cb3fe403244078c46153c203474d813629da387c1ab1a8d158600685611d690f7e04d83de8cdf1bbc8b8465d8016003479243018fe61d04180870f0c1e02822a1c11d0b1114b657984b909d911c68f48ef685430a8470344498042150a19fc4710466112215dc4e1067e3882151c62f16dd0a8615182bb0542382a151cd43054634e2182c5a10609148661388cc8a0b036c17f44738f2a19b2238c0211641108632f87ac80b7016c02c90592761) (ReplayFast.packedGroup 6 0x233401980bb076201fc0de835f017e04440048fb10b4202a421b861f0ede019403e81a50c9a1834248909f023e114c0298fb505b21594291853f001a005c17680ef051601141c8879702662a7c5428ab914ca0d2434b85168267313414e8e130b26248a006c0231aea233401980bb0152187c0068ffd026605c469841338fce0e9405281cc80a706f4326860b041a0b3421284fd09623ff402991952791047e0118d75086e00940328009119a00cc05d81a5076201fc2d080a90a1a050421287d31ffa075a05fc0090b42008c6ba8025119a00cc05d80a908b6041462f8b310a1a366c21283b10d9601fc106807c804b002401188cd01663ec401188cd0486067c0118d75119a0f64778808b010e02cc2d08033226e187c2da8d4f071e0e4c28f81830a52317c24f845b0dd20d6c10f80250d9a06a2012c18f1d9e1782004c0230762002428f80bf01a623346ba8033017612048868e1118d2009411b85de81bf1ebc38d4009804600246cd880b101e034624d807b834a19d404e4009804600940cf807b0762034c6ba88cd00fa1c6496e849b100220340d28009090244342b28c690cee27cc0c98a92801335d4466807d0be208343b780330152169406887d30b06176c31b855b1dfa00242358741020a09ec1d240259c52009472440d19aea1dbc03e86eb0be2182440885db202d01ee0118d7501a601ec1d888cd25d2171c975807f071e0e2c0f580d11b6e00cc24080bb1e8d03462f1866d286d01fe4668d7525d2171c975801315ee126c03f809d86ba389203fc07f046e383c711895d03fa36cc95d8389046101fe6ec87b11bcd01ee0118d75119a3bcc0098033076201fc2ff80b5017601ea03fc8cd1aea00cc0e082d925d2172c779801300224f5403dc49b18d238443d88025846e379a011c07f004a0ec403d8efb24ce0dec331809d0046067c06f83bd217604da03fc3b100f60dec77d8025013a202c3e1819f01be1c5a03dc3b1013a01fc8d7807b01a2202c400880d1b360bfc28f811f001e282c1ad40d180f602748d783b100fe10dc0688133100e203c013851c8267034403f8119100a1c6a08cd3651b350346068819e80f702748d7807b00fe0ec41c9800f01a3147c05fc2b924120d6a03dc0bf013a0ec4012807b033e1dbc069807f086e019424d94ff027501ee8d785f700f6008c03f87c710021efc34087c308de46ac8ce877105b203449338301074902fe3b7809d076201ec3a98c0b235e009403f843700460e441c7874b033e1f1c3df87c308de46ac8ce877105b2034493392dd189e0dfc089407b998e09547074025829201fc2d0809d004a198c777807b017e1a2ca1785bd1f5a2464157823f0232091205fc09d00f64b8c03f80250b4213ac3df8aca80f701fc01281490b4213ac04e80df22e2067c3df85b5159500960a4809d00fe46bc2fb8025233a0c14a9c85570f864e94345402580fe02748d785f7181605242d084eb086e008c0a581a5033e0094089810f005a012c1d8807b0b5a1c54a8d874b0722075a03dc7bf0f860b6417682db0849009603f809d235e052c0cf8149034a17dc2d084eb004619c424e845909b6134462f85270aae366c01288010f7e1a043e180131a02505c23783b1026a02841af807b0c06187496e867d03ba02fc0a18e12804b366c0d291af0bee302c03f84370b5a00943a586b90b0e1fec06883910c4607540998afa829702748d7807f0296200400783b106b6147c10f8cc102ee37620a5c09d235e17dc605814900fe168427585ad29c602748d7802500fe07dc1d84149813a01fc21b8807101e203437786f3029246bc3a5800f06b60ae40a594e502ce04541d8920921dd059e01681bb12ba3d1a0a5d1af233a179401686070365052603f8437047e1d2a068c54b19a1027678a814902ce034404e880b066a108403f8185006602ec012814a830b008c40585b500fe119c17e8f3b02da0614a1b82d506c1061649d8b310e7a3cd204ec09d01a3538c0b3409d82ce16d40a4807f08aa11a401188110f7e1f0c0c2809d09d632f475d8f55006252bc00782d6813b1f0c3df81670046034c04e80d1027902762da807f08d2119c01183c31d4e0794007809c83cb3bc404ec2dd054a02720c2c09b02cd034616b807f006602ec06880ac82cf3c5403f845508d2119c04c80230332067c8ff80a907620d7c0c2880b10021efc3e182d9024e313c0228c5f01a607940c98167031a16645328ab90692337c41d41e581a6366c1988ae3161605a42cc834916b243120a1c755079e050c56840bf98422c2c57d80bf160212a43ce41dd8d9a366c0d2819329e202fc0c68e35150a2ae481884011929061603f819f02920614402876f0e3506160a4849b07620d7c0d28811072206120eac1d50935075e24d835f030b06140eac13306be53c44248896830b126c0998ae3109253c20a4c07f086e201c407880d0e960ec43738f1500fe052401980bb029744dc0c7414980463c54407880d0b6a0e2c0a4817d00fe19fc403846905fa0ef416b93a71eaa04cc0a5414987a647fc31783bd07da00c4a5786d8826f0b743cf4065900e019206fc02300fe3bbc2a491710f8e1efc3e180df08b204dc0ea919c826f0b6477d92670126011462f40df88f6043a06cc0a5070902c637786e727c2212a011c0b1024600bc0118033010e)))) (q (q (q (ReplayFast.packedGroup 6 0x2040dd8781119a19043358eef25c202dc2c4822302464bcc14c815500ce05c205dcefd037e432405d85a515220bfc185867718dd02ee0128814813b17c42ab810b02d6244a03dc20507f501e68db818904da117a032ce211e3e389a024c2d9054218ba017d5090afa4d0a011cadb0042026c27b8bc506f23172009ceef09490026004804900261a9c01192790092009495e85c90026002403c822a80270ec40128023001200bc93c8049005a019457b92bd0b92004c96e822b08ea023c3bb810f2052137c37285d280cb045497d402f804a01240048023020e0ec478b85c90cd24af478d802f071e1a72017c437005e201c407880d0e9500be2e781a501b64ef43c1848b00f50096024800900460ec401792dd00ca0e3c136809d0176009408386f90349009605f82ff004a4bfa05fc023017d02ee06d81070bb202fc039c6d51c4e0904039409d87620274032c02f00ca3c2c004802325da02ec05fce2502ee334a05dc0bb048205cc69e40bb999205d465840839ece17041208f8280cb0024024802f005a4b749768cf70176002411385c9296a0894011806501a21f4c476900d0105019600482270baa089400894b51e42008c86483b11a1e4f5417f85290a760b642ec879124ce019480681188177002411385d5044a024c00894b5005e33dc1d892ed012a201c407880d017616d468793d50a5e046c2c485a1017e0ae404d81b5199102fe04d838481770e9406c819e8107499c0e740658ee2094c36a8e4c805f002434e80090762008c93c8f170b9e01240148089071e099410a802f0f0602b405a8077086e366c0328eb0805f0ec41c7802f05ae0aa44da407b805e0b5c2c84049801201ec0248083001201ec34e408381060ec2024c049001201eca74869c8093008c03d8009076202ec0248af7004601ec93c800907623c5c2e785c90b861af4052823d1afa1cd4356864f098e4b62024c5c3032a1af4052823d1afa058402484c701f102ee011807b1016203c2e1849b0176029457b40bb8cea0bfa052ce150402362203dc0090762029403d84c7021101ee052807b0762002478b80330b92173c0e2821901760e44135838f02221bd405f84db0c9a1dbc40580df093502fe939800881774bb400440a58012254c052836b00460124006d0c902c2003464540a58012131c1d8409d871e067a006c161001a01fe1208c6280f70ec400484c700f6042400483b1033e09941c582250992089a03dc00907620994976406d9bbe08dc7104053846e34ba00ecd75119a4ba497585fb00f9003664981611c2900260118d750012233461383b11e160b3c019800d0716147c84e806d003a010caa282371a5e37546d48dd702ba0b942184043810a44dc0678016803b008c6ba88cd00123c2c00683b10a3e0e2c1c985fb25d2082c2b2840908621d6404d8268801b008c4668d75001217ec97481f3184e3c2c167800d041a4b742b2819f01e201ec0298e731ab2397c6e68ca5022e0074021862a80f74b742fd92e9041a07cc613829b1e160b3c1d3807b1c12383c6d98d3d0656322a03dc2371b52375c6978c8506563752012c80d00ca19e424d400d804623346ba80090bf64ba46138711033e01b4012807b034a201c407880d0e46003203dc04503de08dc36d8dde808b0fcc710402580da067c01280231aea00244668c27076217ec9748f0b0c3e041c10c8565008a01ec03f84dd09a2069433a849b101620043de872f0ab630d422782f70eda0164090407f8046233430f8d75001200940cf806d008a17ec9748c270e2200cc03f800d101e1b9203fc80d0f7a1f1427085b121b90116083803309b6137c88686e5016a022c04387bd0f8a011486e8531083d01b6011806d001101ee0f7835d0936202c4068d9b034a188c1988a8480db38946ba8f0b00a705d46a04025804635d400488cd184e17ec97487110e7a1d0c0068437033e126c28e880700f5003624d83b106be02cc6cd800d100e01941c2858f0cf24e74709400d8936008c03f4009804623346ba80330012003405a8025203222bc0c58ef900fa01b46cd402580a60ec41af8023119a35d4019800d016a022c04390b71e46009400481bd013a187410692dd109e127437a8569017602941c9838b0a3e060c17f88112a8a14e4325835d09c22ddc34a86e111e63e2c6cc8be3174e1ed45c940bba01a168c3d2871f0865029604e8023119a35d4019800d016a009496e884f0dea014c0de83b101163c8c41480090c3e126c05293ab1022055c2d987eb0fda103c06693c8814b23342b486f51aea4b7410681bd006642dc402855708f2192c62f84e1007e15d4895835d0142551419686bf29e202941d2409d8046003403e806d1b36202c407849b00ff1b9404e406d804601f402983b1119a35d4019800d016a021c85b8829071e0e2c28f81830a5214ec3c8807f04322314036873280ff00cc85b820b2a8a01b604d823880a70ec401188cd1aea00cc00680b50116021c85b802525d2004c975807f0b8e172403e838f07260e2c0c181eb0a5214e429d87910232532c6fb8288801b00940048023119a35d401980bb001a40640c58b3100fa366a006c0090b42008c6ba8025119a00cc05d80a90762003403f92dd00da01f442b8d9a801b00940118d75119a00cc05d800d1b362014405880f0e3500360118d75004a) (ReplayFast.packedGroup 6 0x385207cc5a50bb603e439787ce81f3176c0c8901a819b016c004c009019a1cdc1ea91af001235d40668467251a1cdc3ec40cd9aea1a2407c80090e0243cc3e187bf019a46bc2308467015602a407e8119083a01bc00b4119801203e46ba868921e61f0c3df91af01fa1c0423091c1109a27141aa40fda60a13c407e8764822f13c40b68764822b026c5d6410b8042026c5db40cd9aea43cc3df87c30e0203e40049305235e0bf40668f3b01fa2134085865527ce1f54244410b8f861efc07e8fb1286e102a07ed305023a180416e40f58ab218cc79c40f388562ee2004c00901f20bfa004d0f3235e35d400480ab0da603d434487c30f7e306c17e80f30ec903e63438d748013002438040f581ca002600490f281e703cc09c82ac81e7180408e82a481df47a42a8867a81d700841b340e980421a6206fce3f017b38dc2008c96809738fc71b83ff1c89011e2ed820910250096010809b09ee21ec1ba8c5c80371b4c35b86b501be201c37586ed004a45ac711801b1a0626fc01080bc803738942ee8cc91c4220cc0258db3191625cc00d81fe804b037c3f686ed0dd6201c02386b50d6e00943698e25119a00cc7118e210bba03a42e6804b062e36cc0d78c8a81d3376470e8e2103e6340c12888ff0f76082c6d981b1095613049fc40df8d6e166c8b586a2808f1adc0128047100e166c97786a2808f1ad435b804701be09cc0258e2b1b66322c37585b681bf1adc0128e2b0dda1fb46818e211c3a037c6d9825701fa23fa06fc6b70d5e38746818231254a1eec00588ff04a21b3c6ec40bd89e602f2023ce2b0d6a1abc35b80250dda1fb4023827301be4bbc18b89b681bf012c0758973068d012e02589d701d22332023c9b9137e1eec97782312a8a2c3c58884af1c41009693c850b24f235d4044804701f6395c797802510fa1adc0448e5727e216cc13f87fb0a4e14ec12c93cc804b1adc6ba92790112395c9f88c79004a011c2d98ad904d6409c3fd8527034e4e8c13c40478b6649e428786b701be35d4044804704ce09ac81380251cae1c0c3fd852701de18f40d3874681df178c10b40478a1e35d435b87d71c4a03bc1328e271a0607cc3698db3008e0742077c50f0d6e03bc22287f681df201c28786b701de1fec2c38187054d03be40383b281bf200c38940d98bda18d2069c009075d007600b80890039034696e8f1b1ae9033e016841b0416171c0e240bf843e37649c68e2480b700241dc40599e1601648d7866300b642ec7ce86f30be61a446d392670a06140438540b19dc6043a02dcf0b00b246bc03892e30f821f2456540599e1617cc018805901621f043e480bf0eea1a3402d866318364372066c089010e306c17e8f3a817f02c434087c31e163c5c87940b180b200c478585f31e2a1a3c85d8f2729f6306c17e91c108ce11a432f83711d4e047400b90f305fa306c004809d0efa1e143c18ff5009a49ac39a821b06e6227202dc4ef05fa198c050405980b23c2c1ac405980b61f0c7858f1518360bf406780cd017e17cc34884670dde1bcc89e8c2309fe02c42f987c3019e1a440048058816304d417e8c1b0062213405886190c2e106488193b102a6066415340b1842a07e47a3405b8f863c547858c1b05fa033c06680bf00b6200c9d3405b8ba21f0c2f980cf0d2211a40188f3b1d4e0474004801700b21df43c280b103c2016a02cc3f90ba21f0c2f98c23102613fc13a853d00b202c2067c7c30cbe19fc19d885e819b00243e18f151e1617cc348845505fa11a460d80a10e0a16247aa8ea7019a204c067811d0dce1bbc37980310672313c021845d0e6647dc0f581f90c09033e1648c4e819b00c405084390e0a1ca42a1813e817f173c05f89e108d217442e786e71e163c5417e8c1b270a44f409a80cd0062438c9648336819b0214753827d0fce1eb205fc5d10be61a4423484550de63c2c78a82fd183600c42618803017e0eec7538589023a005a05fc1e7016102ee6188eba814f1a1c01980b5010e1dac61880b325e21a0c01d8649236601dc26f88ed216220941f885da813b20648794083901e1c02033d1e905310096012927880af0aa411d4025849e35d2006c51105310006323800125d616e4053800d0f0231046ba80fb286e022472b864725d616e401880a7002e0094317865d0551009604480311eae2cc42d08d3102e2005431080b6801b000432392eb001a3d8c39087611aee05ea006c0010c8e4bac2dc80a7286d000693c86390c8e071401b800d1f9e05ac2f881c5000a3bcc86488cd037e4bec00a8e570456413c3b093f10b9e00042ac86450f1e034c30e88150ea22a440a3830b0cee35a2000c59b0be200340e280051f9e233400a822b0b9e194497d917d18621d848278eef1de606fc040816b25ba1bd43c48001004a1044181853902a6124c0898056801b17c432588cd013a3bf40df800d09de1754115800503920b6438681cf25ba2334115808f004a024c0088005044e192c323867d133a139c27280f52ab20ce2012c0f3021a2672006c64b013a3bf40df800d05420b640108b63004a166a006c8cd0c8219ac2f882c50c96027477e81bf041a4b742cd878100ce2014985826f010602ec14c8011044a0e6c006819a81770e641cb8ad31442065c5a54067a5ba191c325809d119a19042cd866b01761f4c01285f11dd6)) (q (ReplayFast.packedGroup 6 0x155403a90d6807b00ac01e4131a262045206ec05b0891006e2748145213616ea004c05b00120ce400d806701ba200c71540dd81ba02e470740bf80b60bbc27b40b980b6008405c401b80ce00240a983990f0e0374073801b0d5602fc098401b8036002403380e7058e113487a86eb1c45006e02d81150012019c3c380dd01ce0e6430e8629031e04c41638261089a43d400d845d0dda19941878845052e3c02098c05b02a60e64142876921a63c1487d828b03221e1c09885c5037a20dc03e820908b904c60a98399051a0a143b490d31e0a43ec1458191235e1284339884b0165039e02d833881bb016c01084bc817f0a3419e40978d6a54b2033c02100b600240ca8097030a0e6c05f84f701ce019c074874d23d20a442b6406780b60e7408a81310c4e08cc30e81950012025c0c28871027e037405f80e709ee0e6c0cc84e50326061c73782e71b92019c3ae87a90e561fec3c88eb3155906661cd806903321ea4985418790e213940c38e6e83331d741cd80d500d21c747a988530336098a0c3c87109ca064c1718e5c8263065408a839d001205ac04b818510e204fc06e80e70b3e1d7408583eb073604c416387fb0d2a19d436e4131801205ac08a8195073a025c0c28871027e037405f80e70b3e042c1f5839b0cea389436e83350d2a4c2c2ba857f0b0e1eac1e48f191aed039e1a5816a81bb00240b58195069604ba05fc153012e1ce40c24097801205ac1ce86750492025c05f81948173039c27b4097801201860b5834b0329002602d802100c2061408a81990ffa12f4098839d0b66025c27987cb021603740048095017215dc2c080b681731e8c0c387ed09964d7a004c05b01ba0084098839d00c206140cc87fd097a045404b84f30f96042c24280b90c461e8c2d98009034e19c462a84cb09ce4d7c24c85730afa149429c83f707ea1f4c90d8eb11c06374c1268d16834f016c0108131073a06643fe84bd022a025c24280b909ee1d5c2a78623034d002602d80dd004204c41ce8061030a06643fe84bd022a025c27987cb0216121405c84f70eae153c311816d02de002433881a7a092039e18c874c8013016c2c28577022a153c31190670e221dcc48688f90dc21a5424b935f10f20024073801681bb016c09881990ffa00841ce84bd022a188c03080b9012e061427987cb021612140d3890d11f21b8c33880dd229217fa0d3c05b073a045427b86230351025e0108061030a06643fe80b90262025c085805b022a0e7425e84f70d36069a0d4d0510e99025e02d802102620e740ca8061012e02e40d484f6812f016c55780971e4200220d4c05b030a05540f187b480c3016c0cc87fd004212f405c84f70eae0454098839d10e2042c030818f10d61d32030c05b00420454438810b02620e740cc87fd097a02e427b80610d2a069e2b1874c833706f46bb406180b600840cd84f3073606643fe84bd017213dc3ab81150a9e04c41ce86230f461fec3b1876700c2419444888f7121a1dcc3888325242a0552030c05b026221c40cd802109e6045408581990ffa12f41ce80610e99066e02d8115004221c408583eb026204fc1cd81990ffa12f405c84f70eae0e743d1874d23d20c649fa81450ac6101c4868aef0d2a0f1444889510ff63d4c5aa85a30a4e14ec3b381d900be141c1b4885d006e086a05cc05b026206643fe87f9004212f408a839d0c46066c09f810b07d61a541cc8153031202e4411419b80b600841cc815301e217a4279419980b604c43d18195022a3d740cc87e10b463f940cd80e90526008402d84f7073a12f414186231cd106660cc802100b604c43b7819b0f4606542d98115073a188c74b81a7038621540c283e5043e38120d3c05b277e3a840d2c09b0795066e3d191771ee5066602d8195004212f485781850fea4de2098c09b00b606547c487ff02624efc01083cb06923a3a085c05b0215065e02d874c832b016c04d8c5c83271d741cd8d1109ca3a120c8c873000a08b208ac02100b6064408a87488323016c1df412f80b604ba00dc05b1eba43d440c845d0035063e010805b067d062e06a8110830b016c04d8b4082e700a4016927882d7016c1a1411580b604520b3c05b235e49e4331807125c615d40b380b7045600147ce87bf110a204a0b3d27908fa46bc93c88091006195c02bc057077905768e0926b080a0c8a08dd2791e2e35d2071c0e3024503c602d890081c7038c8ce80051df61a4a071c6930b3649cc4a984b31e1d036607888030eba18bc9a08d350d5e1aa488b878f0c8e0364143813d01c60aaa078c0f110060eaa078c05b0aae200c317813d11d20d5c6af406b8f721abc3548438808319c493c401f991603c47118e250df2389c26f81051e02340c70f8041003e100c08d806b082d052e93c814b1199055e010805b02ae18fc0ae83dc82af49e421b815682bb49e4013815502af10fc02c921d0031055602d809b0c7d052e08992dd090d052616f8b3112d5051e02d9455097212fc393414380b6196412e8e24827f016c1aa413b80b61c0209cc05b259504de02d825c826b3b5c0d6413380b63bda02cc4410482387a02bc05900ad048e23e81219c560adc725411f8f1a1e4c3af84388237257407e81ef040e0462029c0531a79046664982371909014e0298d4080ff01fc6494019803238ea07ecdd7046e) (ReplayFast.packedGroup 6 0x14ec02681f480cb063c61980311b7601546ba81f5197601340c482f90fd648ea026c5b50586054ca958bbc80631e043c485b500aa00c4081866d25ba034407d804d109900c63c1805525d6063c6ba81f50e4a32ec307856100623cd4160831c80630b7c16b80311e5a03ba02ad2f100aa019409985b5031e07d496b87890f061e0439280e905be0b5c018896b01de13ac17a82c280cb05ec02ac13b005201540b592f1020e067c0c782ff1afe30cc61a81b7013a0194410861525763d6499e8132813b119c97885eb0eca161c09980e90e1e033404e81498f0605220cfd2f102d600a40c2d055016a1d3c3478c1b05fa1efc7534055827605ac9788103020a015408a83e3108a3eec307819e80ab040c978818500aa067e0fa818e80ab040c082841d00aa4b1c959952b0265061608192f1006a05ec0c781f50c1e154478181f682f74bc441f818e82d71bbc9788d7f1c46063c1018e0e82cb19b4194415f833e2c0c0ef4131893a12d409840f782be059c0b284c502f50366a5c813280d7026c09940158012065417f801500420bfc04d80f7073606140ee81e701b201ac0ed816b038e237c6df416b8ffe0d2473c40d9831e0a8c06c8309068a0a0c6df81e91ca101ae32288030f721d742ac926f00d61cec1c085cf10dd005685c8015236503de010809b05fe06d407b80dd0eae07fc41387ff02d6167c36b810d0172154c80981d712a22e6c80a8711166a0a8a0ffc2ff09be18ec19386d681ef03643dc873b06dd016e66c895b01ee3432012c05b004907e602d823481d7016c075402380b6008a074c05b01d1027602d809c8177016c05d41f780b611c20f9c05b0a59024602d809083d7016c21741e780b60f7a0f2c05b0869078e02d83d683c3016c3bc41df80b613ca0eec05b09ed076e02d83108387016c0e141d980b60ba20ebc05b18b9075602d84ec83a3016c57941cf80b60ac20afc05b02bd073602d8352838f016c0e341c980b612120e0c05b0c7d06f602d887a836b016c6a3412d80b604b20d9c05b079504a602d81288327016c77f419180b630c20c5c05b164105ee02d8bb482cf016c5d9416580b6272a0a5c05b176d047e02d8bba823b016c40c410d80b629da065c05b14b502b602d88128143016c40a408f80b6205a046c05b0745017602d89ee80af016c5e2404789e202da01fc333042e063a01cc7550e32165c3cc87b321d9005e08e94368003011c2bb85810af6161c0008467002e2b2c8d74017800219fc2fa845920323bcc00b864711c2047c42181c10dce1cf421c8efd07e23ce4105861a802f016c000868708ce005402385870af616042bb8acb0b51000602380011146137409d4001808e15ec2c0857708b6005c6ba813b007200fc37c86fb026602dc08d85cf0316105415e8c59000100fe6ba8087209d00e602d8047027600d477b803903021b5a00bc047006a00fc04380ac802b3e2402385870af616042bb80171de6015c93c8d7508b6021c75b86a918f21be49a683cd274602dc2c385d5280600540bd4057802e3bcc02384670cfe3adc8d7401780b6005c33f86a9116a002477b403f80b6009c77b4017802e1a140de4017808e3adc00b84e308ce1a8a00bc0471d6e3e244018057006a116c23380871aea406400b86eb0a6e1adc3f68165007e016c0128190807f1d04146401780b6011c75b805708ce35d480c808708b600d413a85870df222d43fd8211041a18c477e80a10e62505ca1185f9007e005c292852900ba06041cf8f4c80af46bc09980270275011e02d81930196052c22c85f50cfe1a1c04786e70dde015c0d98167008e204c3f3810d0bde016c04681c90416091c0da41c980b6023410c81df036b00941b24167a03223840e0873d08723bf404180771e7104363f387e3271a098c73b40578196052c047819302ce46bc377938d1df6454400885e700ad023e0a5808f021a06ce02d81b518622162086c08f0326059a047c14b08fa016c0a584630d0e17d422c80cb032604ec0d994a90c8e08443a285a9021a023c72b41b380b615e40e681b31dfa072426785a88393238488e862d068106ce02d8077021a46dc42085a88297016c0d9814b09b2064c06584dd08ae06d4618844b0b1207242cd41cd8fde209a0e4c5fd0dea2334041805b008e52d472b81db135e08620a5c193029604ea0d9c19324f1032e0c98ef30196116493c40cb9de6064c0658167a5c649e403888588197032c0c98ef300b6059c15340cb81963bcc0c991af0af215fc2ba8363021d032e0c980cb1de6369c0c9c46508ce06cc09d835103263bcc190419388ce064c2e481bd8bfa046a0c9c13b08ca119c1a881b30642016c233813b08ca0d440d9845b2032009c0c988e1037a1bfc37c80470fca1acc72b83a301d605920c9c05b0af215fc01a81c9037a1bfc37c80471d9e184c359861121161d043f28229032506f672b81bc8393191c37c8ecf061a1cf421c91250c26459a0e0c647061906f602d8631008e1a8a0ddc07d01b906ce23381b301f606d6275803b1df906ce02d845308ca30c42c441a580b606920d8c61d0c8e10340c741afa4a22f3a0d6c05b253506a602d809b1789069e02d836d1765066e02d83b681cb016c072419988723b520aec15d083a04520c9c05b15b60e840b2419180b61bfc37c88130fda1adc1b28164830f))) (q (q (ReplayFast.packedGroup 6 0x3c197406f8266019c2fb80130b6a0354a95810f008a033c96e802d257a2214333800f0a5e14e429d84470c3610f413d406780e24b8c93c91af00262b2c3df80c080b7019c00740598066064486e403f8a5e088200fc1cf095a128c0b34019804203da009c5a50032016c009813b0ae6007c466849d090e043c01f82fe803f016c2d2801900b2168c886801300de05cc09d849d016a01cc08a8077033e007c09940738b4a016c02887c500b249cc00c801307fa014c17f80bf037501be24e8055083a04540399273036e07ba009c13b00b6168c2d28059221a006496e8013022a01bc039c05500e6100403f4073999a0904719406fa5ba1274037401380b204ec2d185a5221a00642b9807323660bfc0818fb7002501ce02c92dd00aa17c402d85a30b4a443400c92eb038a166c01b87c5037e03a45488ccd0876334a02dc5a30b4a016400c85730f8e1f24039815f016602f408a815f221a1274271927700b61bf4a9f86490d8e1b04236405b89c646dc02d40bd898212dc0e0407380b21f243e385a5003201cc2719277017e037405e92dd02fd02f6271849d097501ce02c85f70f8e168c2d2910d003215cc01990b700e6029c08a849d017a4b740254073893a0bfc88284970205016600c849d0b4a15d42b985710ade016493c8121001a35d405987c5091a3c6c088803f0b72034a02cc7c708f9014e08a8147096a070201fc103236e035c09881e48033014c04c80e724f2168c2d2805301ce02642cd801901d61f140b992dd05fe0264466910d0bb203b402c807303ca2a4401f9267037d03b60bb8e2481d7014c0bb805481d309040bc8d408033014c04c80e70b361f142d28019017e037404c859b0dea07840ab825281cf014c04c85a50f8e1f2407480e71f3a17dc96e84e3257a49dc88e817f01b903a63e380530132168c2d2910d1f39039e02987c701323e7402987c7003202642d28e3701ce1bc427140e780a61f1c00c80990b4a138c64b8e4524ee100c08a84df01fd0066074805301320062029c5a50042039c099805300da0084073813300a603a63e38e3e80a7169405985a30aee041c08281830902065c02987c70f923c541f3815303ba065c24080b31c6e43cc0d292f1140a03744a883191cf9014e02a85a500a21f1407492730232056c02940e980aa170c362800d02b603a415f8d1880db0404939806c81cf039c2d285a3004249e48868ccd01d60bfc0768e2500d604da076c677034d03ae2d1813b01ce006426f80210b4a069409c812881cf16943e387c919d6138c7ce86f124ee02fc36180dc80db01b471d40e38042066a018ce0f0062388a06dc547106a13e205fc809017e1cdc07140bf90121f3409180bf09c626b43c640bfa3fe10a4978408d81d6023492d40a5835a365a044d1af1aea11843e181850e9e18940f181330a1203a203dc18521e501e610d818f00f61cd45928c9080c71f543368132807f1e6c03c401385fe04e40f9400d9aea49e4044800d0b8605cc78d910b0bc6004c00088ef024a04ca009d279001a170c6ba910b05fe004c15d80da802749e400685c31aea022481a910b0202178c78d817300c6004c0a48120802749e46ba800d0b86442c78d88ef24f235d400685c31e3603ec01f80130b4a4e62031d289082a119409f945701e6215c076400d80be015400680e6807f0474090400d9aea49e40448063001a3d5c7919346801b017c93c8d75007e003408d85cf0b923bbc07d8191000203e416988ef2696470c37a811508061ab2031c05f24f235d401f800d1dde4bb408d80fb03224fb40c780a500020b4c47791c309ba0454031815e814b35d493c80b325da017c9f6818f007e003408d85cf0b920154052823d1afa1cd40fd86ad1ada194c133903c807f022472b8737202e3d5c16f400d801a004e0478120801b046c2ea85cf0b9249e46ba92ed0112395c43a8013202e3d5c791800d05b9004e090811b0b9217542e792791aea4bb443a80dd0112395c07d81910f8a004c01f861d277a2c8c0ed813b00aa04dc088849d04ee05c42c980b9238a02fa0edc267042500fe08d85c90baa173c93c8d7525da21d4044904f007e3c7413287fb0a76062409941cd8a5600ec99640b1a5f202c20dbc40507fe329c11b8c86833f14e42948ef30b2905ee6e78e6082a33cc40a8416b814238aa07fc0ff02bd027634787750bb602ea00bc0170139052e09981178e9e045c021811108c253ec41480b50f7e14540b2410985fa306c066885f045e0192072c509055a0392081c1cd0382128c077c021029502763e182ca80df00cc42780b480ab0154032c13900bb00840cb805c80ab322c0b08e0e80a3048c93986a2809b169472b87d2808b04241b5815e803f002c0428164803b04ec0c7801d003d009e0b28132803b007402a8173006620fc0fa8d750dea32ec902401f80aa009c0228829003a02d485b80891aea187c97581910266059429485390a76013408386ed003d0136427841900a10116779803520aa35d2013c01d00aa04ec05480ab09ba04cc00088ef004e063c6ba879b0306178c8b181f4806307f46d9401d82760bfc00e80551c4a063c4ae81070089007609980550062037432a804d0052040c037866d003901369758031031e01540268529011e04bc0fa860f0e7e3d44a1f9067030501360c78c3300ca) (ReplayFast.packedGroup 6 0x7caad8193000d007e47a889902aa167404d801e804b006447a8899026605542ce80110012026c183801f81de040c21389f6803304cc008800900321a5434d810b060e04ea00cc0210266006400dc15f033a065a00cc019120e3b2c09980110012026c010801b0e220434961801f023e035c1f7936309aa556c2758555030e4f7c3f886a080370084099801100061b4c00d8197003f040c00c8905113e04cc0aa809b01de3f4c28d88630026000c06e875704920c6400f802505e5007e09980110012092401081cb03ce01dc370861d0431006e004809b01ae4d0c9ef955b0326007a00cc13300220024009800301ba1d5c04d86d30036006408180d726864f7c2c280591d52414418f87110c3a063c03b801f2126064c85e401f876a071c097401b8266000c06e809b0042004c00d801f00561f343888ea9032d00ae36982f1038e389200fc6710dbd006e369800300160472008c13300061b4c047800780e638aa001c0130266008400181a91ec2249c7bf80210352002c05180e2800704ec1248013026600cc0048559004216d400184eb0fc2006c0f393b1000e16841e68011016e36aa003c0e30136001c077401b8fc2038c099809b0492004c01980ef0012068c003c15512fe075a001c133013600840868249002600cc077869b0012047c001849d09b6055400380770c96006c4ac83e91fa62284765865b2585006e2138599078a44342dd88b711363b1422180990081001e12481330042026c077815503ce004c086818b062a001c004855903ae25fc88a80e2800704cc04d8021021a047c09585990026051412480090006062c0f383150036007c003d2e5000d007e2ac95030832017c1e280da803700840f3809b1e52001e6e287fd038e36fa001c249002604cc04d803301de1a6c0018021021a047c09585470b56002403b864b2a323b9407a853907d2108c1e285bb003622c443680070056427400f828105d6075ca6e80168057002432585590eba04f4989879300d205ec3fe81c6803f1b4c6948d2d1a4e1b6c0628d2a800f002403b8f9302a1000e04d8021021a047c095803301de00242ac86d3000a001c03a801f07d2000c3258ee52aaa0f140aa81030b764f6c7e940038006002407a81f1000e026c010810d023e04ac0c581e7062a3494a1b8037015e031409a401f800603d40f8809b01de15640109519005615340f38d2707a2007a019c0090ab21d7404d802101ae13541f78fb7216a4f7c01785730316079c95b89ff007a0434015811f062a04ac692402786ba015200ec719002f002c0714013804206d40ee8c9e8017002c09d40118aaa09c2005c011001600740098107004e0152009c0350022002c00e8d750066005c05a884f00da00ec17f80bf01ba03446ba80330c3e004c09985b500fa1ef486e403b80a64d8c0814035802e002c0288010803b002c00880171e3649cc02a800d0385005e00e84dd09b6002c00b805b0019007600e80110156044401a8043026500d6008801d022201540c880ab002600d4023847304d60ea41a4812c806b007402a800b004f046407e8161075a0d24065401d8016005c00680110152041c2f180630299005e00880a90016004c01a8e57004e1f4400b87d50386007201ac0110016004c6ba852120321f4c0a081c3020e0152013c0110156004c278800b015201347848c41016e11cc099401783860152005c011002e02a477d8017002202a400585e3019a018c97840178022002c0838029016a415400b85f725e201dc96e91d50322021c04588291e46178c00980270f7e1f0c75380bb0a5e50dc0b283c30b7d009e0258114802f004c60d82fd1d4e1efc879400b80223c54008801707c6002c0138687016a00cc09186ef0de60572013c011002e0f8c08a802708c2037c013801101560644344814a804f0bfc005801700aa004405a8f570eea00cc87987c301ca045406e93e70c4649a2005c011000a02a4005807b002202a4005884f010e021404580130bee064493a8447039a3c1a005c84f0022021405480050016005c1f1811500261a0c379856b21e638dc09c8027006a21441e381e4806b004405480210349009e4a08529004d005e008801708ce0f9c01a85f5016a022c043884f09be027200bc0111e2a011400880170f4e1e943df90f30c864bc200bc0450bd60044009805d00664bc48ff80a70076012431b819101523cec39680f9022e005a02ec0130212004202cc17d00b901160098011083a47b4082846109be1dd402292f900b2012403c40598b0e1e8c2ed81830bee0232022c011083a118426f877523da3c5402287bf0bb617dc87940458022118426f8775238e004c022804980760162022c01109be04140098c1b05fa43cc42f813303124cf41cd8088802301bc466808100ce004c09985b500221f4c2fd93af012605b4850815900890046099806f0b36233403380130b0e1e8ca5a8e570f7a16bc00790a100223e4c2f3810f008a14a4209827124ce06fc1858049028606ac0ec406f80ce01c4037868709b6016e02d813280df019c2fb806f026601fc03b92bc80ff0154039c09b026d01be038806f0266019c2fb80730de61a3493b84e10cc2035c42d92bd008901ce9c684e280e301bc03385f70026044c08780b1005a4af403b8c0b09c61d4c09987bf01ae032436b80090302)) (q (ReplayFast.packedGroup 5 0x3e1cd80090311003626e815e801303540af40078152057a001c1330016008400180e3001a0e7400380dd001225bc0d44009823a5362003c021001a0e74003809b01de000c00781d70012282c0d440098ec2054c004839907de156483e84cd09aa422c01f91df21e9003e0018761001a001c04d80ef02a6071c00780d7005e00240b5400f8136071c0018761001a001c0778153001e1564619907c801f008400481c901423a52006c0e3000e026c07780030492008404b81a90f32075c048950f0136038c00380ef0006025c17d862f001e071c1248091001a00840d48799111a249c3ed81eb0a26146434a8011002a004c0aa909f0a4a10ac3589169002a1d8412480170032020c890401981c216d4124818f03da053c01880c71ba221dc3778172802f45248b440158492035c69980950e65004e21b81150042057c0fc81b1013e2fcc67081b307c23a2a008c09b0042135c0af819d0219003e003809b01de000c04b80dd01c600840d487990492003c4938ff103ae0244a70400f8f32025c008400d81c6026c00380ef0006025c17d862f004206a43cc815304920d3c0068927001e0374008c0912185003e269855d0ec2156432281991aa241f2006c0e30f32167c04d8f7f001e071c006400f9efe008404d811f01c603740e38ac8801b1d844854007827601ac010800705fe1a6c23b8003049204cc0eb800b01c6071c4bf800d02ce00241cc91012a0e1b5a006c6cd01423a72003c00700d604cc0eb800301b2038c1a6839902a609240e99208800f00440038593001a045494388cf1f16227c25383eb08ee1a7c0dc848f1fa6030c2b38019035e137400740078266008402b800b01c60bec3cc862f000e245440f81d6801b003400b400f84a2095c71e8ddf0abe36d2006c021001e004c4a887af00061e6403582fb0c5e04cc00a80dd001a433a00ac64517e5004e0108011002600542a385410219005632285590f321a7c0018ed50e2200543ee838706fa06546b2401982aa075200ac59f124e3b2c7bf84fb02ea092a009c69f0f5e037405685450e321d548678039125219c4464910728010046010800f83520292001c00f0266000c01081a9002a04ea007c01702660084078815f00061f5c17f81dd0706026c3d782fb0f32443c317800d924e3dfc003c59f0f5e01848da87b702aa19c4007800c8007004c36981330136000c06e80110012001c09d801900421c4400e8fb1023d006604d8021021a051406e85530172002426d8ea9120e243c76588392586047c2aa8f5f079a3ec4093816300be075c8388b9b0e5a038a003c1330042006c00c81330022002400186d3004a) (q (ReplayFast.packedGroup 2 0x5bc002801280030004002c02d005200146d3400185c2002c071835d0b3e06340e88021000603c44428011273e008c00481a902d23dd44938ff11efe2dd49b994290f6e08740d382ff0ce2000400688cd11de001c092401382a6000c1ca885d009e0a7a001c0030379004612d81d6801f0024007839b2165) (ReplayFast.packedGroup 1 0x3281a10016071c0ce8e2b000606340e880010016047405686b7001d000600580e3004e06340e88003000206d41ca8b6123d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29965 : (runProg 6 (evenMask 217) (s29965,get4 s29965 0) p29965).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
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
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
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
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [18, 23] [40] 0 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 27] [40] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6571 := (m.poolC false [29, 30] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h24 h64 h76 h78 h81 h88 h92 h93 h94 h112
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29965 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3294,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1003,(R Z4936 u76 76),Z1003,Z1003⟩,⟨Z1850,(R (R Z5981 u24 24) u88 88),Z1850,Z1850⟩,⟨(R u49 Z2579 49),(R Z7611 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3620,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1254,(R Z5022 u76 76),Z1254,Z1254⟩,⟨Z2018,Z6801,Z2018,Z2018⟩,⟨Z2768,(R (R Z7765 u64 64) u92 92),Z2768,Z2768⟩⟩,⟨⟨Z366,Z3847,Z366,Z366⟩,⟨(R Z1410 u92 92),(R Z5293 u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2200,(R (R (R Z7108 u24 24) u88 88) u92 92),Z2200,Z2200⟩,(R u49 Z2902 49)⟩,⟨⟨Z764,(R Z4696 u112 112),Z764,Z764⟩,⟨Z1589,Z5669,Z1589,Z1589⟩,⟨(R u109 Z2324 109),(R (R Z7426 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3083⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3328,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1056,(R Z4973 u76 76),Z1056,Z1056⟩,⟨Z1888,Z6344,Z1888,Z1888⟩,⟨Z2639,(R (R (R Z7654 u24 24) u88 88) u94 94),Z2639,Z2639⟩⟩,⟨⟨(R u22 Z263 22),Z3682,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1310,(R Z5038 u76 76),Z1310,Z1310⟩,⟨Z2051,(R Z6850 u94 94),Z2051,Z2051⟩,⟨Z2809,(R Z7826 u64 64),Z2809,Z2809⟩⟩,⟨⟨(R u65 Z443 65),Z3879,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1429,(R Z5377 u112 112),Z1429,Z1429⟩,⟨(R u107 Z2226 107),Z7200,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2965⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R Z4747 u76 76),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R Z1621 u93 93),(R (R Z5744 u93 93) u112 112),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 Z2360 109),(R Z7456 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u45 Z3125 45)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3458,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1115 22),(R Z4989 u76 76),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1962,(R (R Z6480 u24 24) u88 88),Z1962,Z1962⟩,⟨Z2669,(R (R Z7678 u24 24) u88 88),Z2669,Z2669⟩⟩,⟨⟨Z316,Z3719,Z316,Z316⟩,⟨Z1326,(R Z5054 u76 76),Z1326,Z1326⟩,⟨Z2067,(R (R Z6959 u24 24) u88 88),Z2067,Z2067⟩,Z2830⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4076 u76 76),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1523,(R Z5546 u112 112),Z1523,Z1523⟩,⟨(R u43 Z2243 43),(R (R Z7234 u24 24) u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2990⟩,⟨⟨(R (R Z930 u81 81) u86 86),(R Z4821 u112 112),(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5780 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2497 49),(R Z7526 u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3189⟩⟩,⟨⟨⟨Z159,Z3569,Z159,Z159⟩,⟨(R Z1172 u24 24),(R (R Z5005 u76 76) u93 93),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1985,Z6714,Z1985,Z1985⟩,⟨(R u113 Z2713 113),(R Z7702 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z344,Z3794,Z344,Z344⟩,⟨Z1360,(R Z5258 u93 93),Z1360,Z1360⟩,⟨(R Z2096 u112 112),(R Z7003 u94 94),(R Z2096 u112 112),(R Z2096 u112 112)⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R u16 Z582 16),Z4216,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1573,(R Z5606 u93 93),Z1573,Z1573⟩,⟨(R u45 Z2301 45),Z7269,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u107 Z3035 107)⟩,⟨⟨Z972,(R Z4896 u112 112),Z972,Z972⟩,⟨Z1779,(R Z5831 u112 112),Z1779,Z1779⟩,⟨(R u49 Z2525 49),(R (R Z7573 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3301,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1014 u24 24),(R Z4942 u76 76),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1859,(R (R Z6054 u24 24) u88 88),Z1859,Z1859⟩,⟨(R u113 Z2602 113),(R (R (R Z7634 u24 24) u88 88) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3641,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1278,(R Z5026 u76 76),Z1278,Z1278⟩,⟨Z2032,(R (R (R Z6819 u24 24) u88 88) u92 92),Z2032,Z2032⟩,⟨Z2777,(R Z7773 u94 94),Z2777,Z2777⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3860,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1415,(R Z5305 u112 112),Z1415,Z1415⟩,⟨Z2204,(R (R Z7114 u24 24) u88 88),Z2204,Z2204⟩,(R u113 Z2930 113)⟩,⟨⟨(R Z775 u80 80),(R Z4734 u76 76),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1603,(R Z5693 u112 112),Z1603,Z1603⟩,⟨(R u109 Z2328 109),(R (R Z7430 u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3095⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3357,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1091 u81 81) u86 86),(R Z4977 u76 76),(R (R Z1091 u81 81) u86 86),(R (R Z1091 u81 81) u86 86)⟩,⟨Z1913,(R (R Z6402 u24 24) u88 88),Z1913,Z1913⟩,⟨Z2648,(R (R (R Z7658 u24 24) u88 88) u94 94),Z2648,Z2648⟩⟩,⟨⟨Z277,Z3690,Z277,Z277⟩,⟨Z1314,(R (R Z5042 u76 76) u112 112),Z1314,Z1314⟩,⟨Z2055,Z6874,Z2055,Z2055⟩,Z2815⟩,⟨⟨(R u14 Z471 14),Z3883,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1433,(R Z5403 u112 112),Z1433,Z1433⟩,⟨(R u107 Z2230 107),Z7210,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2975⟩,⟨⟨(R u16 Z795 16),Z4768,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u16 Z1628 16),Z5753,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7489 u24 24) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3505,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1148,(R Z4993 u76 76),Z1148,Z1148⟩,⟨Z1968,(R (R Z6488 u24 24) u88 88),Z1968,Z1968⟩,⟨Z2673,(R (R Z7683 u24 24) u88 88),Z2673,Z2673⟩⟩,⟨⟨Z328,Z3735,Z328,Z328⟩,⟨Z1332,(R Z5203 u112 112),Z1332,Z1332⟩,⟨Z2073,(R (R (R Z6973 u24 24) u88 88) u94 94),Z2073,Z2073⟩,Z2835⟩,⟨⟨(R u43 Z531 43),(R Z4084 u76 76),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u22 (R u14 Z1527 14) 22),(R Z5567 u112 112),(R u22 (R u14 Z1527 14) 22),(R u22 (R u14 Z1527 14) 22)⟩,⟨(R u43 Z2247 43),Z7240,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2994⟩,⟨⟨(R (R Z934 u81 81) u86 86),Z4859,(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,⟨Z1754,(R Z5791 u112 112),Z1754,Z1754⟩,⟨(R u113 Z2507 113),(R Z7533 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3201⟩⟩,⟨⟨⟨Z163,Z3579,Z163,Z163⟩,⟨Z1187,(R (R Z5009 u76 76) u93 93),Z1187,Z1187⟩,⟨Z1989,(R Z6739 u94 94),Z1989,Z1989⟩,⟨(R u113 Z2720 113),(R Z7726 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z349,Z3816,Z349,Z349⟩,⟨Z1374,(R Z5267 u93 93),Z1374,Z1374⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7008 u64 64) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2869⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R Z4296 u112 112),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1577,Z5615,Z1577,Z1577⟩,⟨(R u45 Z2310 45),Z7283,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z983 u81 81),(R Z4924 u76 76),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1784,(R Z5846 u112 112),Z1784,Z1784⟩,⟨(R u49 Z2531 49),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3311 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1031,(R Z4951 u76 76),Z1031,Z1031⟩,⟨Z1875,(R (R Z6186 u24 24) u88 88),Z1875,Z1875⟩,⟨(R u113 Z2612 113),(R (R (R Z7644 u24 24) u88 88) u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3656,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1301 u81 81) u93 93),(R Z5030 u76 76),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z2041,(R (R Z6824 u24 24) u88 88),Z2041,Z2041⟩,⟨(R Z2785 u86 86),(R Z7782 u94 94),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3866,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1419,(R Z5335 u112 112),Z1419,Z1419⟩,⟨(R u43 Z2212 43),Z7125,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2946⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R Z4739 u76 76),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1607,(R Z5701 u112 112),Z1607,Z1607⟩,⟨(R u45 Z2332 45),(R Z7434 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3102 u92 92)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3388,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1101 22),(R Z4981 u76 76),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u109 Z1930 109),(R (R (R Z6456 u24 24) u88 88) u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2661,(R (R Z7668 u24 24) u88 88),Z2661,Z2661⟩⟩,⟨⟨(R Z296 u86 86),Z3707,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1318,(R Z5046 u76 76),Z1318,Z1318⟩,⟨Z2059,(R (R Z6905 u24 24) u88 88),Z2059,Z2059⟩,Z2819⟩,⟨⟨(R u14 Z477 14),(R Z3976 u76 76),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1487,(R Z5516 u112 112),Z1487,Z1487⟩,⟨(R u107 Z2235 107),Z7216,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2982⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4780,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94),Z5761,(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3176⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3528,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1162,(R (R Z4997 u76 76) u112 112),Z1162,Z1162⟩,⟨Z1975,(R (R Z6536 u92 92) u94 94),Z1975,Z1975⟩,⟨Z2677,(R (R Z7688 u92 92) u94 94),Z2677,Z2677⟩⟩,⟨⟨Z332,Z3759,Z332,Z332⟩,⟨Z1343,Z5228,Z1343,Z1343⟩,⟨Z2079,(R (R Z6977 u24 24) u88 88),Z2079,Z2079⟩,Z2839⟩,⟨⟨(R u107 Z556 107),(R Z4100 u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1532,(R Z5579 u112 112),Z1532,Z1532⟩,⟨(R u43 Z2251 43),(R (R Z7248 u92 92) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z2998⟩,⟨⟨Z954,Z4864,Z954,Z954⟩,⟨Z1770,(R Z5807 u112 112),Z1770,Z1770⟩,⟨(R u113 Z2512 113),(R (R Z7538 u64 64) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3208 u94 94)⟩⟩,⟨⟨⟨Z177,Z3593,Z177,Z177⟩,⟨Z1191,(R Z5013 u76 76),Z1191,Z1191⟩,⟨Z1993,(R (R Z6781 u24 24) u88 88),Z1993,Z1993⟩,⟨Z2734,(R (R Z7736 u92 92) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z353,Z3825,Z353,Z353⟩,⟨Z1383,Z5271,Z1383,Z1383⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7041 u24 24) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2878⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4452 u112 112),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1581,(R Z5644 u112 112),Z1581,Z1581⟩,⟨(R u109 Z2314 109),Z7406,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3067⟩,⟨⟨(R Z988 u81 81),(R Z4928 u76 76),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u107 Z1818 107),(R Z5856 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2552 113),Z7586,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3255⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3316 u112 112),Z35,Z35⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z4969 u76 76),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1884,(R (R Z6302 u24 24) u88 88),Z1884,Z1884⟩,⟨(R u113 Z2617 113),(R (R (R Z7650 u24 24) u88 88) u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z247,Z3672,Z247,Z247⟩,⟨(R (R Z1306 u81 81) u93 93),(R Z5034 u76 76),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2047,(R (R Z6839 u92 92) u94 94),Z2047,Z2047⟩,⟨Z2796,(R Z7792 u94 94),Z2796,Z2796⟩⟩,⟨⟨(R u1 Z417 1),Z3875,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1423,(R Z5358 u112 112),Z1423,Z1423⟩,⟨(R u43 Z2222 43),(R (R Z7190 u24 24) u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2958⟩,⟨⟨(R u16 Z786 16),(R Z4743 u76 76),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1617,(R Z5716 u93 93),Z1617,Z1617⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7444 u92 92) u94 94),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3437,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1105 22),(R Z4985 u76 76),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1953,(R (R Z6468 u24 24) u88 88),Z1953,Z1953⟩,⟨Z2665,(R (R Z7673 u24 24) u88 88),Z2665,Z2665⟩⟩,⟨⟨Z300,Z3713,Z300,Z300⟩,⟨Z1322,(R (R Z5050 u76 76) u112 112),Z1322,Z1322⟩,⟨Z2063,(R (R Z6934 u24 24) u88 88),Z2063,Z2063⟩,Z2823⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4056 u76 76),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1491,(R Z5532 u93 93),Z1491,Z1491⟩,⟨(R u107 Z2239 107),(R (R Z7227 u24 24) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2986⟩,⟨⟨Z907,Z4789,Z907,Z907⟩,⟨(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94),Z5770,(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94)⟩,⟨(R Z2456 u64 64),(R (R Z7508 u24 24) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3183⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3553,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,(R Z5001 u76 76),Z1167,Z1167⟩,⟨Z1981,(R Z6596 u94 94),Z1981,Z1981⟩,⟨(R u49 Z2682 49),(R (R Z7696 u64 64) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z336,Z3763,Z336,Z336⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5247 u93 93),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2087,(R (R (R Z6981 u24 24) u64 64) u88 88),Z2087,Z2087⟩,Z2846⟩,⟨⟨Z573,(R Z4108 u76 76),Z573,Z573⟩,⟨(R u22 Z1537 22),Z5595,(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u107 Z2276 107),(R Z7261 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u43 Z3018 43)⟩,⟨⟨Z968,(R Z4884 u112 112),Z968,Z968⟩,⟨Z1774,(R Z5823 u112 112),Z1774,Z1774⟩,⟨(R u113 Z2518 113),(R (R (R Z7569 u24 24) u88 88) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3614,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1196 u88 88),(R Z5017 u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2000,Z6788,Z2000,Z2000⟩,⟨(R u22 Z2754 22),(R (R (R Z7740 u64 64) u92 92) u94 94),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u16 Z358 16),Z3829,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1404,Z5276,Z1404,Z1404⟩,⟨Z2177,(R Z7086 u94 94),Z2177,Z2177⟩,(R Z2889 u88 88)⟩,⟨⟨(R u14 Z688 14),(R Z4604 u112 112),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1585,(R (R Z5658 u93 93) u112 112),Z1585,Z1585⟩,⟨(R u109 Z2320 109),Z7419,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3077 u64 64)⟩,⟨⟨Z993,(R (R Z4932 u76 76) u112 112),Z993,Z993⟩,⟨(R u107 Z1830 107),(R Z5865 u112 112),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2556 113),(R Z7597 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3295,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1004,(R Z4938 u76 76),Z1004,Z1004⟩,⟨Z1853,(R (R Z5982 u24 24) u88 88),Z1853,Z1853⟩,⟨(R u49 Z2586 49),Z7618,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3633,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1255,(R Z5023 u76 76),Z1255,Z1255⟩,⟨Z2020,Z6803,Z2020,Z2020⟩,⟨Z2771,(R (R Z7768 u64 64) u92 92),Z2771,Z2771⟩⟩,⟨⟨Z380,Z3854,Z380,Z380⟩,⟨(R Z1411 u92 92),(R Z5298 u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2201,(R (R (R Z7109 u24 24) u88 88) u94 94),Z2201,Z2201⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z772 u80 80),(R Z4700 u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1590,Z5670,Z1590,Z1590⟩,⟨(R u109 Z2325 109),(R (R Z7427 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3089⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3337,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1084,(R (R Z4974 u76 76) u112 112),Z1084,Z1084⟩,⟨Z1889,(R (R Z6353 u24 24) u88 88),Z1889,Z1889⟩,⟨Z2645,(R (R (R Z7655 u24 24) u88 88) u94 94),Z2645,Z2645⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),Z3684,(R u22 (R u14 Z264 14) 22),(R u22 (R u14 Z264 14) 22)⟩,⟨Z1311,(R Z5039 u76 76),Z1311,Z1311⟩,⟨Z2052,(R Z6851 u94 94),Z2052,Z2052⟩,⟨Z2810,(R Z7841 u64 64),Z2810,Z2810⟩⟩,⟨⟨(R u65 Z449 65),Z3880,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1430,Z5378,Z1430,Z1430⟩,⟨(R u107 Z2227 107),(R Z7201 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2970⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R Z4748 u76 76),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R Z1622 u93 93),(R (R Z5745 u93 93) u112 112),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u109 Z2361 109),(R Z7457 u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3460,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u22 Z1116 22) u24 24),(R Z4990 u76 76),(R (R u22 Z1116 22) u24 24),(R (R u22 Z1116 22) u24 24)⟩,⟨Z1964,(R (R Z6482 u24 24) u88 88),Z1964,Z1964⟩,⟨Z2670,(R (R Z7679 u24 24) u88 88),Z2670,Z2670⟩⟩,⟨⟨Z320,Z3721,Z320,Z320⟩,⟨Z1327,(R Z5055 u76 76),Z1327,Z1327⟩,⟨Z2068,(R Z6962 u94 94),Z2068,Z2068⟩,Z2831⟩,⟨⟨Z512,(R (R Z4080 u76 76) u93 93),Z512,Z512⟩,⟨(R u22 Z1524 22),Z5550,(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u43 Z2244 43),(R (R Z7236 u24 24) u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2991⟩,⟨⟨(R (R Z931 u81 81) u86 86),(R Z4833 u112 112),(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5781 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2498 49),(R Z7528 u92 92),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3195⟩⟩,⟨⟨⟨Z160,Z3572,Z160,Z160⟩,⟨Z1174,(R (R Z5006 u76 76) u93 93),Z1174,Z1174⟩,⟨Z1986,(R (R Z6719 u24 24) u88 88),Z1986,Z1986⟩,⟨(R u113 Z2714 113),(R Z7703 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z346,Z3799,Z346,Z346⟩,⟨Z1361,(R (R Z5263 u93 93) u112 112),Z1361,Z1361⟩,⟨(R Z2099 u112 112),(R Z7004 u94 94),(R Z2099 u112 112),(R Z2099 u112 112)⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z589,Z4224,Z589,Z589⟩,⟨Z1574,Z5611,Z1574,Z1574⟩,⟨(R u45 Z2306 45),Z7270,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u107 Z3037 107)⟩,⟨⟨Z979,(R Z4897 u112 112),Z979,Z979⟩,⟨Z1780,Z5837,Z1780,Z1780⟩,⟨(R u49 Z2527 49),(R (R Z7574 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3303,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1018,(R Z4946 u76 76),Z1018,Z1018⟩,⟨Z1861,(R (R Z6056 u24 24) u88 88),Z1861,Z1861⟩,⟨(R u113 Z2603 113),(R (R Z7641 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3652,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1283,(R Z5027 u76 76),Z1283,Z1283⟩,⟨Z2034,(R (R (R Z6820 u24 24) u88 88) u94 94),Z2034,Z2034⟩,⟨(R Z2782 u86 86),(R Z7776 u94 94),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R Z401 u80 80),Z3861,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1416,(R Z5306 u112 112),Z1416,Z1416⟩,⟨Z2205,(R (R Z7116 u24 24) u88 88),Z2205,Z2205⟩,(R u113 Z2934 113)⟩,⟨⟨Z776,(R Z4735 u76 76),Z776,Z776⟩,⟨Z1604,(R Z5698 u112 112),Z1604,Z1604⟩,⟨Z2329,(R (R Z7431 u24 24) u88 88),Z2329,Z2329⟩,Z3099⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3359,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1093 u81 81) u86 86) u93 93),(R Z4978 u76 76),(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,⟨(R u109 Z1918 109),(R (R Z6404 u24 24) u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2651,(R (R (R (R Z7659 u24 24) u64 64) u88 88) u94 94),Z2651,Z2651⟩⟩,⟨⟨Z286,Z3691,Z286,Z286⟩,⟨Z1315,(R Z5043 u76 76),Z1315,Z1315⟩,⟨Z2056,(R (R Z6889 u24 24) u88 88),Z2056,Z2056⟩,Z2816⟩,⟨⟨(R u14 Z472 14),Z3884,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1434,(R Z5408 u112 112),Z1434,Z1434⟩,⟨(R u107 Z2232 107),Z7211,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2976⟩,⟨⟨(R u16 Z796 16),Z4771,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u16 Z1631 16),Z5754,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7492 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3506,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1159,(R Z4994 u76 76),Z1159,Z1159⟩,⟨Z1970,(R Z6493 u92 92),Z1970,Z1970⟩,⟨Z2674,(R (R (R Z7684 u24 24) u64 64) u88 88),Z2674,Z2674⟩⟩,⟨⟨Z329,Z3739,Z329,Z329⟩,⟨Z1333,Z5223,Z1333,Z1333⟩,⟨Z2075,(R (R Z6974 u24 24) u88 88),Z2075,Z2075⟩,Z2836⟩,⟨⟨(R u43 Z532 43),(R Z4088 u76 76),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u22 Z1528 22),(R Z5572 u112 112),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u43 Z2248 43),Z7244,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2995⟩,⟨⟨Z936,Z4860,Z936,Z936⟩,⟨Z1756,Z5792,Z1756,Z1756⟩,⟨(R u113 Z2508 113),(R Z7534 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3205⟩⟩,⟨⟨⟨Z164,Z3581,Z164,Z164⟩,⟨Z1188,(R (R Z5010 u76 76) u93 93),Z1188,Z1188⟩,⟨Z1990,(R (R Z6752 u24 24) u88 88),Z1990,Z1990⟩,⟨(R u113 Z2725 113),Z7728,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z350,Z3821,Z350,Z350⟩,⟨Z1378,Z5268,Z1378,Z1378⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7026 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2871⟩,⟨⟨(R u45 Z634 45),(R Z4401 u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1578,(R Z5627 u112 112),Z1578,Z1578⟩,⟨(R u45 Z2311 45),Z7288,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z984 u81 81),(R Z4925 u76 76),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u43 Z1789 43),(R Z5853 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2549 113),(R Z7578 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3313 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z4966 u76 76),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1876,(R (R Z6188 u24 24) u88 88),Z1876,Z1876⟩,⟨(R u113 Z2613 113),(R (R (R Z7647 u24 24) u88 88) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3658,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1302 u81 81) u93 93),(R (R Z5031 u76 76) u112 112),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z2043,(R (R Z6825 u24 24) u88 88),Z2043,Z2043⟩,⟨(R Z2786 u86 86),(R Z7784 u94 94),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3868,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1420,(R Z5347 u112 112),Z1420,Z1420⟩,⟨(R u43 Z2213 43),(R Z7134 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2947⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R (R Z4740 u76 76) u93 93),(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨Z1608,Z5707,Z1608,Z1608⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7435 u94 94),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R Z3103 u92 92)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3390,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1102 22),(R Z4982 u76 76),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u109 Z1931 109),(R (R (R Z6458 u24 24) u88 88) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2662,(R (R Z7669 u24 24) u88 88),Z2662,Z2662⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3708,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1319,(R (R Z5047 u76 76) u112 112),Z1319,Z1319⟩,⟨Z2060,(R Z6907 u92 92),Z2060,Z2060⟩,Z2820⟩,⟨⟨(R u14 Z478 14),Z3988,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1488,(R Z5521 u93 93),Z1488,Z1488⟩,⟨(R u107 Z2236 107),(R Z7217 u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2983⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4781,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),(R Z5763 u112 112),(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7503 u24 24) u88 88) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3533,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1163,(R Z4998 u76 76),Z1163,Z1163⟩,⟨Z1976,(R Z6569 u94 94),Z1976,Z1976⟩,⟨Z2678,(R Z7689 u92 92),Z2678,Z2678⟩⟩,⟨⟨Z333,Z3760,Z333,Z333⟩,⟨Z1353,Z5229,Z1353,Z1353⟩,⟨Z2081,(R (R Z6978 u24 24) u88 88),Z2081,Z2081⟩,Z2840⟩,⟨⟨(R u107 Z557 107),(R (R Z4101 u76 76) u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u22 (R u14 Z1533 14) 22),(R Z5580 u112 112),(R u22 (R u14 Z1533 14) 22),(R u22 (R u14 Z1533 14) 22)⟩,⟨(R u43 Z2252 43),(R Z7253 u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z2999⟩,⟨⟨Z959,Z4868,Z959,Z959⟩,⟨Z1771,(R Z5810 u112 112),Z1771,Z1771⟩,⟨(R u113 Z2513 113),Z7552,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨Z179,Z3595,Z179,Z179⟩,⟨Z1193,(R Z5014 u76 76),Z1193,Z1193⟩,⟨Z1994,(R Z6783 u92 92),Z1994,Z1994⟩,⟨Z2748,(R (R Z7737 u92 92) u94 94),Z2748,Z2748⟩⟩,⟨⟨Z354,Z3826,Z354,Z354⟩,⟨Z1385,(R Z5272 u112 112),Z1385,Z1385⟩,⟨Z2155,(R (R Z7070 u24 24) u88 88),Z2155,Z2155⟩,Z2880⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z4496 u112 112),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1582,(R Z5645 u112 112),Z1582,Z1582⟩,⟨(R u109 Z2315 109),Z7408,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3073 u64 64)⟩,⟨⟨Z989,(R Z4929 u76 76),Z989,Z989⟩,⟨(R u107 Z1819 107),Z5862,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2553 113),(R (R Z7588 u92 92) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3319,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4970 u76 76),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1885,(R (R Z6304 u24 24) u88 88),Z1885,Z1885⟩,⟨Z2626,(R (R (R (R Z7651 u24 24) u64 64) u88 88) u92 92),Z2626,Z2626⟩⟩,⟨⟨(R u14 Z256 14),Z3675,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1307,(R Z5035 u76 76),Z1307,Z1307⟩,⟨Z2048,(R Z6843 u92 92),Z2048,Z2048⟩,⟨Z2797,(R (R Z7793 u64 64) u94 94),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z434 65),Z3876,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1425,Z5360,Z1425,Z1425⟩,⟨(R u43 Z2223 43),Z7191,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2959⟩,⟨⟨(R u16 Z787 16),(R Z4744 u76 76),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1618,(R Z5721 u93 93),Z1618,Z1618⟩,⟨(R u45 Z2337 45),(R Z7448 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3451,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1112 22),(R (R Z4986 u76 76) u112 112),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1955,(R (R Z6470 u24 24) u88 88),Z1955,Z1955⟩,⟨Z2666,(R (R Z7674 u24 24) u88 88),Z2666,Z2666⟩⟩,⟨⟨Z308,Z3715,Z308,Z308⟩,⟨Z1323,(R Z5051 u76 76),Z1323,Z1323⟩,⟨Z2064,(R Z6937 u94 94),Z2064,Z2064⟩,Z2827⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4060 u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1520,(R (R Z5537 u93 93) u112 112),Z1520,Z1520⟩,⟨(R u107 Z2240 107),(R (R (R Z7228 u24 24) u88 88) u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2987⟩,⟨⟨Z923,Z4791,Z923,Z923⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5774 u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2490 49),(R (R Z7509 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3563,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1168,(R (R Z5002 u76 76) u93 93),Z1168,Z1168⟩,⟨Z1982,(R (R Z6598 u64 64) u94 94),Z1982,Z1982⟩,⟨(R u49 Z2688 49),(R Z7697 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z340,Z3765,Z340,Z340⟩,⟨(R Z1357 u92 92),Z5248,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2088,(R (R Z7000 u64 64) u92 92),Z2088,Z2088⟩,Z2852⟩,⟨⟨(R u16 Z576 16),(R Z4112 u76 76),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u14 Z1538 14),Z5597,(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z7262 u94 94),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,(R u107 Z3028 107)⟩,⟨⟨Z969,(R Z4889 u112 112),Z969,Z969⟩,⟨Z1775,(R Z5828 u112 112),Z1775,Z1775⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (R Z7570 u24 24) u88 88),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3615,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1197 u88 88),(R Z5018 u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2006,Z6791,Z2006,Z2006⟩,⟨Z2755,(R Z7745 u92 92),Z2755,Z2755⟩⟩,⟨⟨Z360,Z3830,Z360,Z360⟩,⟨(R Z1407 u92 92),(R Z5280 u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2178,Z7092,Z2178,Z2178⟩,(R Z2890 u88 88)⟩,⟨⟨(R u14 Z696 14),(R Z4632 u112 112),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨Z1586,(R Z5661 u93 93),Z1586,Z1586⟩,⟨(R u109 Z2321 109),(R (R Z7423 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3078 u64 64)⟩,⟨⟨Z997,(R Z4933 u76 76),Z997,Z997⟩,⟨Z1833,(R Z5866 u112 112),Z1833,Z1833⟩,⟨(R u113 Z2557 113),(R Z7599 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3297,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1005,(R Z4940 u76 76),Z1005,Z1005⟩,⟨Z1856,(R Z5996 u94 94),Z1856,Z1856⟩,⟨(R u49 Z2587 49),(R Z7626 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3635,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1266,(R (R Z5024 u76 76) u112 112),Z1266,Z1266⟩,⟨Z2021,(R (R Z6806 u24 24) u88 88),Z2021,Z2021⟩,⟨Z2772,(R Z7770 u94 94),Z2772,Z2772⟩⟩,⟨⟨Z383,Z3858,Z383,Z383⟩,⟨Z1412,(R Z5303 u112 112),Z1412,Z1412⟩,⟨Z2202,(R (R Z7111 u24 24) u88 88),Z2202,Z2202⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z773 u80 80),(R Z4704 u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1591,Z5671,Z1591,Z1591⟩,⟨(R u109 Z2326 109),(R (R Z7428 u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3090⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3351,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1089 u81 81) u86 86) u93 93),(R Z4975 u76 76),(R (R (R Z1089 u81 81) u86 86) u93 93),(R (R (R Z1089 u81 81) u86 86) u93 93)⟩,⟨Z1890,(R (R Z6354 u24 24) u88 88),Z1890,Z1890⟩,⟨Z2646,(R (R (R Z7656 u24 24) u88 88) u94 94),Z2646,Z2646⟩⟩,⟨⟨(R u14 Z265 14),Z3686,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1312,(R Z5040 u76 76),Z1312,Z1312⟩,⟨Z2053,(R Z6852 u94 94),Z2053,Z2053⟩,Z2811⟩,⟨⟨Z455,Z3881,Z455,Z455⟩,⟨Z1431,Z5379,Z1431,Z1431⟩,⟨(R u107 Z2228 107),(R Z7205 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2971⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R Z4749 u76 76),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R Z1624 u93 93),(R (R Z5746 u93 93) u112 112),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u109 Z2363 109),(R Z7459 u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3496,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R u22 Z1119 22) u24 24),(R (R Z4991 u76 76) u93 93),(R (R u22 Z1119 22) u24 24),(R (R u22 Z1119 22) u24 24)⟩,⟨Z1965,(R (R Z6484 u24 24) u88 88),Z1965,Z1965⟩,⟨Z2671,(R (R (R Z7681 u24 24) u64 64) u88 88),Z2671,Z2671⟩⟩,⟨⟨Z323,Z3722,Z323,Z323⟩,⟨Z1328,(R Z5056 u76 76),Z1328,Z1328⟩,⟨Z2069,Z6967,Z2069,Z2069⟩,Z2833⟩,⟨⟨(R u43 Z522 43),(R Z4081 u76 76),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u14 Z1525 14),(R Z5554 u112 112),(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨(R u43 Z2245 43),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2992⟩,⟨⟨(R (R Z932 u81 81) u86 86),(R Z4844 u112 112),(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨Z1731,(R Z5782 u112 112),Z1731,Z1731⟩,⟨(R u49 Z2505 49),(R (R Z7530 u64 64) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3196⟩⟩,⟨⟨⟨Z161,Z3574,Z161,Z161⟩,⟨Z1185,(R (R (R Z5007 u76 76) u93 93) u112 112),Z1185,Z1185⟩,⟨Z1987,(R Z6722 u94 94),Z1987,Z1987⟩,⟨(R u113 Z2718 113),(R (R Z7704 u64 64) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z347,Z3800,Z347,Z347⟩,⟨Z1362,(R Z5265 u93 93),Z1362,Z1362⟩,⟨(R Z2100 u112 112),(R Z7005 u94 94),(R Z2100 u112 112),(R Z2100 u112 112)⟩,Z2867⟩,⟨⟨Z618,(R Z4236 u112 112),Z618,Z618⟩,⟨Z1575,(R Z5612 u112 112),Z1575,Z1575⟩,⟨(R u45 Z2307 45),(R Z7271 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u107 Z3041 107)⟩,⟨⟨Z980,(R Z4921 u76 76),Z980,Z980⟩,⟨Z1781,(R Z5838 u112 112),Z1781,Z1781⟩,⟨(R u49 Z2528 49),(R (R Z7575 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3305,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1019,(R (R Z4947 u76 76) u112 112),Z1019,Z1019⟩,⟨Z1862,(R Z6097 u64 64),Z1862,Z1862⟩,⟨(R u113 Z2604 113),(R (R (R Z7642 u24 24) u64 64) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3653,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1284,(R Z5028 u76 76),Z1284,Z1284⟩,⟨Z2035,(R (R Z6822 u24 24) u88 88),Z2035,Z2035⟩,⟨(R Z2783 u86 86),(R Z7777 u94 94),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R Z402 u88 88),Z3862,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1417,Z5330,Z1417,Z1417⟩,⟨Z2206,(R (R (R Z7117 u24 24) u64 64) u88 88),Z2206,Z2206⟩,(R u113 Z2937 113)⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R Z4737 u76 76),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1605,(R Z5699 u112 112),Z1605,Z1605⟩,⟨(R u45 Z2330 45),(R (R Z7432 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3100 u92 92)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3384,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1094 u81 81) u93 93),(R Z4979 u76 76),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨(R u109 Z1924 109),(R (R Z6450 u24 24) u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2659,(R (R Z7663 u24 24) u88 88),Z2659,Z2659⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3694,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1316,(R Z5044 u76 76),Z1316,Z1316⟩,⟨Z2057,(R Z6892 u94 94),Z2057,Z2057⟩,Z2817⟩,⟨⟨Z475,Z3885,Z475,Z475⟩,⟨Z1471,(R Z5409 u112 112),Z1471,Z1471⟩,⟨(R u107 Z2233 107),Z7212,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2978⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4774,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u16 Z1637 16),(R Z5756 u112 112),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7493,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3153 u93 93)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3512,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1160,(R Z4995 u76 76),Z1160,Z1160⟩,⟨Z1972,(R Z6500 u94 94),Z1972,Z1972⟩,⟨Z2675,(R (R Z7685 u24 24) u88 88),Z2675,Z2675⟩⟩,⟨⟨Z330,Z3756,Z330,Z330⟩,⟨Z1341,(R Z5224 u93 93),Z1341,Z1341⟩,⟨Z2076,(R (R Z6975 u24 24) u88 88),Z2076,Z2076⟩,Z2837⟩,⟨⟨(R u107 Z551 107),(R Z4092 u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u14 Z1529 14),(R Z5577 u112 112),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨(R u43 Z2249 43),Z7246,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z2996⟩,⟨⟨Z941,Z4861,Z941,Z941⟩,⟨Z1768,(R Z5797 u112 112),Z1768,Z1768⟩,⟨(R u113 Z2509 113),(R Z7535 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3206 u94 94)⟩⟩,⟨⟨⟨Z173,Z3589,Z173,Z173⟩,⟨Z1189,(R (R Z5011 u76 76) u93 93),Z1189,Z1189⟩,⟨Z1991,(R Z6755 u94 94),Z1991,Z1991⟩,⟨(R u113 Z2726 113),(R (R Z7733 u92 92) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z351,Z3823,Z351,Z351⟩,⟨Z1381,Z5269,Z1381,Z1381⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7030 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2874⟩,⟨⟨(R u109 Z657 109),(R Z4403 u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1579,(R Z5638 u112 112),Z1579,Z1579⟩,⟨(R u45 Z2312 45),(R (R Z7399 u24 24) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3047⟩,⟨⟨(R Z985 u81 81),(R (R Z4926 u76 76) u93 93),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u43 Z1802 43),(R Z5854 u112 112),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2550 113),(R Z7579 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3314 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z4967 u76 76),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1879,(R Z6200 u94 94),Z1879,Z1879⟩,⟨(R u113 Z2614 113),(R (R (R Z7648 u24 24) u88 88) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3661,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1304 u81 81),(R Z5032 u76 76),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2044,(R (R Z6826 u24 24) u88 88),Z2044,Z2044⟩,⟨Z2787,(R (R Z7786 u64 64) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z406,Z3873,Z406,Z406⟩,⟨Z1421,Z5353,Z1421,Z1421⟩,⟨(R u43 Z2214 43),(R Z7137 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2950⟩,⟨⟨(R u16 Z782 16),(R Z4741 u76 76),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1615,(R (R Z5712 u93 93) u112 112),Z1615,Z1615⟩,⟨(R u45 Z2334 45),Z7442,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3104 u92 92)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3433,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1103 22),(R Z4983 u76 76),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1939,(R (R (R Z6460 u24 24) u88 88) u94 94),Z1939,Z1939⟩,⟨Z2663,(R (R Z7670 u24 24) u88 88),Z2663,Z2663⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3710,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1320,(R (R Z5048 u76 76) u112 112),Z1320,Z1320⟩,⟨Z2061,(R Z6908 u94 94),Z2061,Z2061⟩,Z2821⟩,⟨⟨Z495,Z4012,Z495,Z495⟩,⟨Z1489,Z5522,Z1489,Z1489⟩,⟨(R u107 Z2237 107),(R Z7218 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2984⟩,⟨⟨Z883,Z4782,Z883,Z883⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),Z5764,(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7506 u24 24) u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3536,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1164,(R Z4999 u76 76),Z1164,Z1164⟩,⟨Z1979,(R Z6571 u94 94),Z1979,Z1979⟩,⟨Z2679,(R Z7693 u92 92),Z2679,Z2679⟩⟩,⟨⟨Z334,Z3761,Z334,Z334⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5230 u112 112),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2082,(R (R Z6979 u24 24) u88 88),Z2082,Z2082⟩,Z2841⟩,⟨⟨(R u107 Z558 107),(R (R Z4103 u76 76) u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u14 Z1535 14),Z5588,(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R u107 Z2270 107),(R Z7255 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u43 Z3005 43)⟩,⟨⟨Z960,Z4876,Z960,Z960⟩,⟨Z1772,(R Z5818 u112 112),Z1772,Z1772⟩,⟨(R u113 Z2515 113),(R (R Z7567 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3210 u94 94)⟩⟩,⟨⟨⟨Z180,Z3596,Z180,Z180⟩,⟨Z1194,(R Z5015 u76 76),Z1194,Z1194⟩,⟨Z1995,(R Z6784 u94 94),Z1995,Z1995⟩,⟨(R u22 Z2749 22),(R (R Z7738 u92 92) u94 94),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u16 Z355 16),Z3827,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1397,Z5273,Z1397,Z1397⟩,⟨Z2175,(R Z7073 u94 94),Z2175,Z2175⟩,Z2883⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R (R Z4536 u93 93) u112 112),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨Z1583,(R Z5646 u112 112),Z1583,Z1583⟩,⟨(R u109 Z2316 109),(R (R Z7411 u24 24) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3074 u64 64)⟩,⟨⟨Z991,(R Z4930 u76 76),Z991,Z991⟩,⟨(R u107 Z1827 107),(R Z5863 u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2554 113),(R Z7594 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3321,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1042,(R Z4971 u76 76),Z1042,Z1042⟩,⟨Z1886,Z6308,Z1886,Z1886⟩,⟨Z2628,(R (R (R Z7652 u24 24) u88 88) u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),Z3677,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,⟨Z1308,(R Z5036 u76 76),Z1308,Z1308⟩,⟨Z2049,(R Z6844 u92 92),Z2049,Z2049⟩,⟨Z2804,(R (R Z7795 u64 64) u94 94),Z2804,Z2804⟩⟩,⟨⟨(R u65 Z437 65),Z3877,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1426,(R Z5364 u93 93),Z1426,Z1426⟩,⟨(R u43 Z2224 43),(R Z7192 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2961⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R Z4745 u76 76),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R Z1619 u93 93),(R (R Z5738 u93 93) u112 112),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z7451 u92 92),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨Z87,Z3452,Z87,Z87⟩,⟨(R u22 Z1113 22),(R Z4987 u76 76),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1956,(R (R Z6472 u24 24) u88 88),Z1956,Z1956⟩,⟨Z2667,(R (R Z7675 u24 24) u88 88),Z2667,Z2667⟩⟩,⟨⟨Z309,Z3716,Z309,Z309⟩,⟨Z1324,(R Z5052 u76 76),Z1324,Z1324⟩,⟨Z2065,Z6942,Z2065,Z2065⟩,Z2828⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4068 u76 76),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u22 Z1521 22),(R Z5541 u93 93),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u107 Z2241 107),(R (R (R Z7229 u24 24) u88 88) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2988⟩,⟨⟨Z924,(R Z4794 u112 112),Z924,Z924⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5775,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2495 49),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3185⟩⟩,⟨⟨⟨Z139,Z3564,Z139,Z139⟩,⟨(R Z1169 u24 24),(R (R Z5003 u76 76) u93 93),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1983,(R (R Z6600 u64 64) u94 94),Z1983,Z1983⟩,⟨(R u113 Z2708 113),(R Z7699 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z341,Z3773,Z341,Z341⟩,⟨(R Z1358 u94 94),(R Z5253 u112 112),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2091,(R Z7001 u94 94),Z2091,Z2091⟩,(R Z2861 u64 64)⟩,⟨⟨(R u16 Z577 16),(R Z4116 u76 76),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u22 (R u14 Z1539 14) 22),(R Z5598 u93 93),(R u22 (R u14 Z1539 14) 22),(R u22 (R u14 Z1539 14) 22)⟩,⟨(R u45 Z2299 45),(R Z7263 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3031 107)⟩,⟨⟨Z970,(R Z4894 u112 112),Z970,Z970⟩,⟨Z1777,(R Z5829 u112 112),Z1777,Z1777⟩,⟨(R u49 Z2523 49),(R (R Z7571 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z190,Z3616,Z190,Z190⟩,⟨(R Z1198 u88 88),(R Z5019 u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2012,(R (R Z6794 u24 24) u88 88),Z2012,Z2012⟩,⟨Z2762,(R (R Z7753 u64 64) u92 92),Z2762,Z2762⟩⟩,⟨⟨(R u16 Z362 16),Z3831,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R Z1408 u92 92),(R Z5287 u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2196,(R (R Z7095 u24 24) u88 88),Z2196,Z2196⟩,(R Z2891 u88 88)⟩,⟨⟨Z724,(R Z4656 u112 112),Z724,Z724⟩,⟨Z1587,(R Z5662 u93 93),Z1587,Z1587⟩,⟨(R u109 Z2322 109),(R (R (R Z7424 u24 24) u88 88) u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3079⟩,⟨⟨Z998,(R Z4934 u76 76),Z998,Z998⟩,⟨Z1837,(R Z5867 u112 112),Z1837,Z1837⟩,⟨(R u113 Z2558 113),(R Z7601 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3299,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1009,(R (R Z4941 u76 76) u93 93),Z1009,Z1009⟩,⟨Z1858,Z6036,Z1858,Z1858⟩,⟨(R u49 Z2588 49),(R (R (R Z7633 u24 24) u88 88) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3637,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1267,(R Z5025 u76 76),Z1267,Z1267⟩,⟨Z2022,Z6811,Z2022,Z2022⟩,⟨Z2774,(R Z7772 u94 94),Z2774,Z2774⟩⟩,⟨⟨Z392,Z3859,Z392,Z392⟩,⟨Z1414,(R Z5304 u112 112),Z1414,Z1414⟩,⟨Z2203,(R (R Z7112 u24 24) u88 88),Z2203,Z2203⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z774 u80 80),(R Z4708 u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1592,(R Z5682 u112 112),Z1592,Z1592⟩,⟨(R u109 Z2327 109),(R (R Z7429 u24 24) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3092⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3352,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1090 u81 81) u86 86) u93 93),(R Z4976 u76 76),(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R (R Z1090 u81 81) u86 86) u93 93)⟩,⟨(R u45 Z1892 45),(R (R Z6401 u24 24) u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2647,(R (R (R Z7657 u24 24) u88 88) u94 94),Z2647,Z2647⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),Z3689,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,⟨Z1313,(R Z5041 u76 76),Z1313,Z1313⟩,⟨Z2054,Z6865,Z2054,Z2054⟩,Z2812⟩,⟨⟨Z459,Z3882,Z459,Z459⟩,⟨Z1432,(R Z5392 u112 112),Z1432,Z1432⟩,⟨(R u107 Z2229 107),Z7209,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2973⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R Z4750 u76 76),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1625,(R Z5752 u93 93),Z1625,Z1625⟩,⟨(R (R Z2381 u78 78) u112 112),(R (R Z7460 u64 64) u94 94),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3498,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u22 Z1121 22) u24 24),(R Z4992 u76 76),(R (R u22 Z1121 22) u24 24),(R (R u22 Z1121 22) u24 24)⟩,⟨Z1967,(R (R Z6486 u24 24) u88 88),Z1967,Z1967⟩,⟨Z2672,(R (R Z7682 u24 24) u88 88),Z2672,Z2672⟩⟩,⟨⟨Z324,Z3733,Z324,Z324⟩,⟨Z1330,Z5198,Z1330,Z1330⟩,⟨Z2072,(R (R (R Z6972 u24 24) u88 88) u92 92),Z2072,Z2072⟩,Z2834⟩,⟨⟨(R u43 Z528 43),(R Z4083 u76 76),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1526,(R Z5561 u112 112),Z1526,Z1526⟩,⟨(R u43 Z2246 43),(R Z7239 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z2993⟩,⟨⟨(R Z933 u81 81),(R (R Z4854 u93 93) u112 112),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1742,Z5789,Z1742,Z1742⟩,⟨(R u113 Z2506 113),(R Z7531 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3198⟩⟩,⟨⟨⟨Z162,Z3575,Z162,Z162⟩,⟨Z1186,(R (R Z5008 u76 76) u93 93),Z1186,Z1186⟩,⟨Z1988,(R (R Z6736 u24 24) u88 88),Z1988,Z1988⟩,⟨(R u113 Z2719 113),(R Z7711 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z348,Z3811,Z348,Z348⟩,⟨Z1365,(R Z5266 u93 93),Z1365,Z1365⟩,⟨(R Z2101 u112 112),(R Z7007 u94 94),(R Z2101 u112 112),(R Z2101 u112 112)⟩,Z2868⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4248,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1576,Z5614,Z1576,Z1576⟩,⟨(R u45 Z2309 45),(R Z7277 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u107 Z3042 107)⟩,⟨⟨Z981,(R Z4923 u76 76),Z981,Z981⟩,⟨Z1782,(R Z5843 u112 112),Z1782,Z1782⟩,⟨(R u49 Z2530 49),(R (R Z7576 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3241⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3308,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,(R Z4949 u76 76),Z1025,Z1025⟩,⟨Z1869,(R (R Z6124 u24 24) u88 88),Z1869,Z1869⟩,⟨(R u113 Z2605 113),(R (R (R (R Z7643 u24 24) u88 88) u92 92) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3654,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1290,(R Z5029 u76 76),Z1290,Z1290⟩,⟨Z2038,(R (R Z6823 u24 24) u88 88),Z2038,Z2038⟩,⟨(R Z2784 u86 86),(R (R Z7781 u64 64) u94 94),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3863,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1418,Z5333,Z1418,Z1418⟩,⟨(R u43 Z2210 43),(R Z7119 u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2942⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R Z4738 u76 76),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1606,(R Z5700 u112 112),Z1606,Z1606⟩,⟨(R u45 Z2331 45),(R (R (R Z7433 u24 24) u64 64) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3101 u92 92)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3385,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1100 22),(R (R Z4980 u76 76) u93 93),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u109 Z1925 109),(R (R (R Z6454 u24 24) u88 88) u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2660,(R (R Z7665 u24 24) u88 88),Z2660,Z2660⟩⟩,⟨⟨(R Z295 u78 78),Z3696,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1317,(R Z5045 u76 76),Z1317,Z1317⟩,⟨Z2058,Z6903,Z2058,Z2058⟩,Z2818⟩,⟨⟨(R u14 Z476 14),Z3886,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1484,(R Z5411 u112 112),Z1484,Z1484⟩,⟨(R u107 Z2234 107),(R (R Z7215 u24 24) u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2979⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4779 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1647 u24 24) u64 64),Z5757,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7498,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3527,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1161,(R Z4996 u76 76),Z1161,Z1161⟩,⟨Z1973,Z6528,Z1973,Z1973⟩,⟨Z2676,(R (R (R Z7687 u24 24) u64 64) u88 88),Z2676,Z2676⟩⟩,⟨⟨Z331,Z3758,Z331,Z331⟩,⟨Z1342,Z5225,Z1342,Z1342⟩,⟨Z2078,(R (R Z6976 u24 24) u88 88),Z2078,Z2078⟩,Z2838⟩,⟨⟨(R u107 Z554 107),(R Z4096 u76 76),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u14 Z1531 14),(R Z5578 u112 112),(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨(R u43 Z2250 43),(R Z7247 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z2997⟩,⟨⟨Z953,(R Z4863 u112 112),Z953,Z953⟩,⟨Z1769,Z5798,Z1769,Z1769⟩,⟨(R u113 Z2511 113),(R Z7536 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3207 u94 94)⟩⟩,⟨⟨⟨Z174,Z3591,Z174,Z174⟩,⟨Z1190,(R Z5012 u76 76),Z1190,Z1190⟩,⟨Z1992,Z6760,Z1992,Z1992⟩,⟨Z2731,(R (R Z7735 u92 92) u94 94),Z2731,Z2731⟩⟩,⟨⟨Z352,Z3824,Z352,Z352⟩,⟨Z1382,Z5270,Z1382,Z1382⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7036 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2877⟩,⟨⟨(R u109 Z659 109),(R Z4404 u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1580,(R Z5643 u112 112),Z1580,Z1580⟩,⟨(R u109 Z2313 109),(R Z7402 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3052⟩,⟨⟨(R Z986 u81 81),(R Z4927 u76 76),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u107 Z1815 107),(R Z5855 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2551 113),Z7585,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3252⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z3315 u112 112),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1038 u88 88),(R (R Z4968 u76 76) u93 93),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1880,(R (R Z6301 u24 24) u88 88),Z1880,Z1880⟩,⟨(R u113 Z2616 113),(R (R (R Z7649 u24 24) u88 88) u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z244,Z3663,Z244,Z244⟩,⟨(R (R Z1305 u81 81) u93 93),(R Z5033 u76 76),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2046,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2046,Z2046⟩,⟨Z2795,(R (R Z7790 u64 64) u94 94),Z2795,Z2795⟩⟩,⟨⟨(R u1 Z414 1),Z3874,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1422,Z5357,Z1422,Z1422⟩,⟨(R u43 Z2216 43),Z7158,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2957⟩,⟨⟨(R u16 Z784 16),(R Z4742 u76 76),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1616,(R Z5715 u93 93),Z1616,Z1616⟩,⟨(R u45 Z2335 45),(R Z7443 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3434,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1104 22),(R Z4984 u76 76),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1943,(R (R Z6466 u24 24) u88 88),Z1943,Z1943⟩,⟨Z2664,(R (R (R Z7672 u24 24) u64 64) u88 88),Z2664,Z2664⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3712,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1321,(R (R Z5049 u76 76) u112 112),Z1321,Z1321⟩,⟨Z2062,Z6933,Z2062,Z2062⟩,Z2822⟩,⟨⟨Z505,(R Z4032 u112 112),Z505,Z505⟩,⟨Z1490,(R Z5527 u112 112),Z1490,Z1490⟩,⟨(R u107 Z2238 107),Z7225,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2985⟩,⟨⟨(R u22 Z894 22),Z4785,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R Z5769 u112 112),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u16 Z2453 16),(R (R Z7507 u24 24) u88 88),(R u16 Z2453 16),(R u16 Z2453 16)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3540,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1165,(R Z5000 u76 76),Z1165,Z1165⟩,⟨Z1980,(R Z6576 u94 94),Z1980,Z1980⟩,⟨Z2680,(R Z7695 u92 92),Z2680,Z2680⟩⟩,⟨⟨Z335,Z3762,Z335,Z335⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5242 u112 112),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2085,(R (R Z6980 u24 24) u88 88),Z2085,Z2085⟩,Z2843⟩,⟨⟨(R Z559 u76 76),(R (R Z4104 u76 76) u112 112),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u22 (R u14 Z1536 14) 22),(R Z5593 u112 112),(R u22 (R u14 Z1536 14) 22),(R u22 (R u14 Z1536 14) 22)⟩,⟨(R u107 Z2271 107),(R (R Z7256 u64 64) u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u43 Z3009 43)⟩,⟨⟨Z967,(R Z4878 u112 112),Z967,Z967⟩,⟨Z1773,Z5819,Z1773,Z1773⟩,⟨(R u113 Z2516 113),(R (R (R Z7568 u24 24) u88 88) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3211⟩⟩,⟨⟨⟨Z186,Z3613,Z186,Z186⟩,⟨(R Z1195 u88 88),(R (R Z5016 u76 76) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1996,Z6786,Z1996,Z1996⟩,⟨(R u22 Z2750 22),(R (R Z7739 u92 92) u94 94),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z357,Z3828,Z357,Z357⟩,⟨Z1403,Z5274,Z1403,Z1403⟩,⟨Z2176,(R (R Z7083 u24 24) u88 88),Z2176,Z2176⟩,(R Z2888 u88 88)⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R Z4572 u112 112),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1584,(R Z5653 u93 93),Z1584,Z1584⟩,⟨(R u109 Z2317 109),(R Z7414 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3075 u64 64)⟩,⟨⟨Z992,(R Z4931 u76 76),Z992,Z992⟩,⟨(R u107 Z1828 107),(R Z5864 u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2555 113),(R Z7595 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3261⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3325,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1044 22),(R Z4972 u76 76),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1887,(R Z6316 u94 94),Z1887,Z1887⟩,⟨Z2633,(R (R (R Z7653 u24 24) u88 88) u94 94),Z2633,Z2633⟩⟩,⟨⟨(R u14 Z262 14),Z3680,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1309,(R (R Z5037 u76 76) u112 112),Z1309,Z1309⟩,⟨Z2050,(R Z6849 u94 94),Z2050,Z2050⟩,⟨Z2807,(R (R Z7796 u64 64) u94 94),Z2807,Z2807⟩⟩,⟨⟨(R u65 Z440 65),Z3878,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1428,(R (R Z5368 u93 93) u112 112),Z1428,Z1428⟩,⟨(R u43 Z2225 43),(R Z7193 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2962⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R (R Z4746 u76 76) u112 112),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R Z1620 u93 93),(R (R Z5743 u93 93) u112 112),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7452 u64 64) u92 92),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(R u45 Z3124 45)⟩⟩,⟨⟨⟨Z88,Z3456,Z88,Z88⟩,⟨(R u22 Z1114 22),(R Z4988 u76 76),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1959,(R (R Z6478 u24 24) u88 88),Z1959,Z1959⟩,⟨Z2668,(R (R (R Z7677 u24 24) u64 64) u88 88),Z2668,Z2668⟩⟩,⟨⟨Z310,Z3718,Z310,Z310⟩,⟨Z1325,(R Z5053 u76 76),Z1325,Z1325⟩,⟨Z2066,(R (R Z6947 u24 24) u88 88),Z2066,Z2066⟩,Z2829⟩,⟨⟨(R Z510 u78 78),(R Z4072 u76 76),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u14 Z1522 14),Z5544,(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨Z2242,(R (R Z7230 u24 24) u88 88),Z2242,Z2242⟩,Z2989⟩,⟨⟨Z929,Z4816,Z929,Z929⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5779 u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2496 49),(R (R Z7522 u92 92) u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3186⟩⟩,⟨⟨⟨Z141,Z3566,Z141,Z141⟩,⟨(R Z1170 u24 24),(R (R Z5004 u76 76) u93 93),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1984,Z6677,Z1984,Z1984⟩,⟨(R u113 Z2712 113),(R Z7701 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z343,Z3774,Z343,Z343⟩,⟨(R (R Z1359 u92 92) u94 94),Z5257,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2094,(R Z7002 u94 94),Z2094,Z2094⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z579,(R Z4120 u76 76),Z579,Z579⟩,⟨Z1572,(R (R Z5603 u93 93) u112 112),Z1572,Z1572⟩,⟨(R u45 Z2300 45),(R (R Z7264 u64 64) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u107 Z3033 107)⟩,⟨⟨Z971,(R Z4895 u112 112),Z971,Z971⟩,⟨Z1778,(R Z5830 u112 112),Z1778,Z1778⟩,⟨(R u49 Z2524 49),(R (R Z7572 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3619,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1199 u88 88),(R Z5020 u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2017,(R Z6797 u94 94),Z2017,Z2017⟩,⟨Z2763,(R Z7764 u92 92),Z2763,Z2763⟩⟩,⟨⟨(R u16 Z364 16),Z3842,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1409 u92 92),Z5291,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2197,(R Z7098 u94 94),Z2197,Z2197⟩,(R Z2892 u88 88)⟩,⟨⟨Z750,(R Z4676 u112 112),Z750,Z750⟩,⟨Z1588,(R Z5667 u112 112),Z1588,Z1588⟩,⟨(R u109 Z2323 109),(R (R (R Z7425 u24 24) u88 88) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3080⟩,⟨⟨Z999,(R Z4935 u76 76),Z999,Z999⟩,⟨Z1849,(R Z5868 u112 112),Z1849,Z1849⟩,⟨(R u49 Z2576 49),(R (R Z7604 u64 64) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3292⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29965 ok29965)
