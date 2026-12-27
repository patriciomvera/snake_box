import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s35625 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 57349) (lf 57349)) (node (lf 828759099600830600) (lf 17046683715) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 131405666967755) (lf 9298086860234290741312) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104127639757) (lf 936849887495389204) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13490004101) (lf 3490121) (lf 13490004101) (lf 13490004101)) (node (lf 16174686381) (lf 11543969816) (lf 16174686381) (lf 16174686381)) (node (lf 1826967) (lf 1099000914021089292) (lf 1826967) (lf 1826967)) (node (lf 141303419347177) (lf 140751448342564) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10182981044251920580612) (lf 3277173) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953575583) (lf 113260301500446) (lf 12953575583) (lf 12953575583)) (node (lf 123709622460577) (lf 950363986388828202) (lf 123709622460577) (lf 123709622460577)) (node (lf 66528306077753) (lf 140753326932028) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10551960982613777367054) (lf 1116999920575774750) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 15503794375) (lf 1144046258291196016) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 114359947821064) (lf 16577781927) (lf 16577781927)) (lf 141304359002361))) (node (node (node (lf 1597587) (lf 3162411) (lf 1597587) (lf 1597587)) (node (lf 1400971) (lf 1144019869408149568) (lf 1400971) (lf 1400971)) (node (lf 132506252353743) (lf 8855392028460266979400) (lf 132506252353743) (lf 132506252353743)) (node (lf 9298240007367613317292) (lf 114360619106346) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 909820592747806859) (lf 3490133) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12416606373) (lf 131951596797976) (lf 12416606373) (lf 12416606373)) (node (lf 15101272277) (lf 950352989795991572) (lf 15101272277) (lf 15101272277)) (node (lf 7852679219) (lf 1062963872678117418) (lf 7852679219) (lf 7852679219))) (node (node (lf 1677910035) (lf 3441021) (lf 1677910035) (lf 1677910035)) (node (lf 106115691389089) (lf 9371846796239801221150) (lf 106115691389089) (lf 106115691389089)) (node (lf 1990885) (lf 1004410480854859824) (lf 1990885) (lf 1990885)) (node (lf 9445854496202495295672) (lf 1071984268622545000) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1008911880453079192) (lf 131952939393136) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 128106595131529) (lf 123158724870216) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803303) (lf 936853185225015304) (lf 136905372803303) (lf 136905372803303)) (lf 141303956250849))) (node (node (node (lf 13221568645) (lf 3211577) (lf 13221568645) (lf 13221568645)) (node (lf 1062944631225090188) (lf 1117004868713644108) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728659) (lf 9372081032898448162936) (lf 1728659) (lf 1728659)) (node (lf 140203907735783) (lf 17181179964) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671480971) (lf 3195235) (lf 10671480971) (lf 10671480971)) (node (lf 66524816023577) (lf 9371846792941266337816) (lf 66524816023577) (lf 66524816023577)) (node (lf 679963) (lf 14161674400) (lf 679963) (lf 679963)) (node (lf 68727329300565) (lf 1044949474571255856) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10330573011789929414664) (lf 878307490654584856) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1614019) (lf 13825835086) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 129756532932668) (lf 7852597349) (lf 7852597349)) (lf 2072701)) (node (node (lf 15369347237) (lf 13423108168) (lf 15369347237) (lf 15369347237)) (node (lf 13758980235) (lf 138552290541646) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 936845488911941644) (lf 1925227) (lf 1925227)) (lf 3260675))) (node (node (node (lf 13355786375) (lf 3506497) (lf 13355786375) (lf 13355786375)) (node (lf 16040583339) (lf 1117024662070427760) (lf 16040583339) (lf 16040583339)) (node (lf 679959) (lf 140751649439752) (lf 679959) (lf 679959)) (node (lf 62129856946225) (lf 1071986464424575084) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 149536802701320) (lf 3211631) (lf 149536802701320) (lf 149536802701320)) (node (lf 12752142506) (lf 9372026936926361485336) (lf 12752142506) (lf 12752142506)) (node (lf 8389369933) (lf 1071979317867429924) (lf 8389369933) (lf 8389369933)) (node (lf 16980549845) (lf 140751448506424) (lf 16980549845) (lf 16980549845))) (node (node (lf 7969822190145161560200) (lf 1144003925751349272) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 125908377215173) (lf 1008918478260535372) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547845) (lf 1099005867393450088) (lf 16443547845) (lf 16443547845)) (lf 69827243663423)) (node (node (lf 12416589991) (lf 15033172035) (lf 12416589991) (lf 12416589991)) (node (lf 112713566560397) (lf 139654889193596) (lf 112713566560397) (lf 112713566560397)) (node (lf 15772246187) (lf 1153018271159943182) (lf 15772246187) (lf 15772246187)) (lf 3490065)))) (node (node (node (node (lf 155655) (lf 3522847) (lf 155655) (lf 155655)) (node (lf 1044936280432230536) (lf 918841539252813888) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 113813078204559) (lf 9150539929242110165056) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057823917) (lf 1062963871201722388) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1006739467) (lf 3457357) (lf 1006739467) (lf 1006739467)) (node (lf 12953460909) (lf 954857689203769368) (lf 12953460909) (lf 12953460909)) (node (lf 9076798002143725928598) (lf 1004393985898496014) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141303419347121) (lf 1153018272770555942) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10268876947) (lf 3375481) (lf 10268876947) (lf 10268876947)) (node (lf 2089151) (lf 136350046027806) (lf 2089151) (lf 2089151)) (node (lf 1013431976446263456) (lf 122609506533418) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 13872496543862660726840) (lf 140751448555582) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 999887088878010510) (lf 1409059) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1646665) (lf 109964048269376) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 1098966279136378888) (lf 66528037642343) (lf 66528037642343)) (lf 141304358969585))) (node (node (node (lf 1409359877) (lf 3309867) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577771) (lf 954873083104755784) (lf 130304007577771) (lf 130304007577771)) (node (lf 132506252353737) (lf 9298276015816687157320) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826572574823) (lf 828759099197292592) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1207006482449645572) (lf 3490135) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16443138213) (lf 7527136356769936703512) (lf 16443138213) (lf 16443138213)) (node (lf 15101272265) (lf 122609506353172) (lf 15101272265) (lf 15101272265)) (node (lf 16846332147) (lf 1153055656434892842) (lf 16846332147) (lf 16846332147))) (node (node (lf 2080563207) (lf 3408255) (lf 2080563207) (lf 2080563207)) (node (lf 141300197695665) (lf 9298077834343338311710) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990887) (lf 1071979318672736304) (lf 1990887) (lf 1990887)) (node (lf 8389615723) (lf 140753327751276) (lf 8389615723) (lf 8389615723))) (node (node (lf 417827) (lf 136350985551939) (lf 417827) (lf 417827)) (node (lf 7969930299079227113608) (lf 139651399532616) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257865) (lf 1062963870396416008) (lf 15638257865) (lf 15638257865)) (lf 9482770506747171700960))) (node (node (node (lf 11074183301) (lf 3178813) (lf 11074183301) (lf 11074183301)) (node (lf 11879669903) (lf 1008922877850550356) (lf 11879669903) (lf 11879669903)) (node (lf 102762089264516544363790356) (lf 116009215262728) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114734831) (lf 114362363936836) (lf 17114734831) (lf 17114734831))) (node (node (lf 113810124955783) (lf 3342691) (lf 113810124955783) (lf 113810124955783)) (node (lf 1581241) (lf 9371864807339775852568) (lf 1581241) (lf 1581241)) (node (lf 104576584825608356753915930) (lf 17181696160) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104933028083) (lf 140751448440880) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10330573028832560971784) (lf 918841536568459288) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 46734412161093) (lf 16644407416) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 17181597756) (lf 7315693637) (lf 7315693637)) (lf 14020088513050675216444)) (node (node (lf 15369347237) (lf 13691543628) (lf 15369347237) (lf 15369347237)) (node (lf 1679437) (lf 136353669906516) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 140746884087820) (lf 7315742763) (lf 7315742763)) (lf 3350935))) (node (node (node (lf 1122313) (lf 3195205) (lf 1122313) (lf 1122313)) (node (lf 16040386703) (lf 1135043458626453624) (lf 16040386703) (lf 16040386703)) (node (lf 974871) (lf 1004392886252634124) (lf 974871) (lf 974871)) (node (lf 1657386792662171696) (lf 140753864228980) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 3422724115) (lf 3375473) (lf 3422724115) (lf 3422724115)) (node (lf 137451705614506) (lf 11544018974) (lf 137451705614506) (lf 137451705614506)) (node (lf 778271) (lf 1004396186532397094) (lf 778271) (lf 778271)) (node (lf 8523817079) (lf 1153055657374416952) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805747853) (lf 10940039198) (lf 10805747853) (lf 10805747853)) (node (lf 7822338331541218279556) (lf 1144026467081896012) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 140753864646772) (lf 1892455) (lf 1892455)) (lf 14093884494345342271550)) (node (node (lf 15637880999) (lf 16107044931) (lf 15637880999) (lf 15637880999)) (node (lf 130306155323533) (lf 9150485886046581620800) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792478797) (lf 1153029266276384782) (lf 68726792478797) (lf 68726792478797)) (lf 3195157)))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 1138821) (lf 1138821)) (node (lf 1342130965958639626) (lf 1008911880586788928) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8781650092566125297806) (lf 9298167925027583557696) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127590605) (lf 792723705108496420) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 2885804043) (lf 3408207) (lf 2885804043) (lf 2885804043)) (node (lf 1466419) (lf 1135001674298916888) (lf 1466419) (lf 1466419)) (node (lf 8120901717) (lf 1004403881503293454) (lf 8120901717) (lf 8120901717)) (node (lf 132506789224625) (lf 140751448358950) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10268876933) (lf 3473785) (lf 10268876933) (lf 10268876933)) (node (lf 35738356260921) (lf 7600923336363444011038) (lf 35738356260921) (lf 35738356260921)) (node (lf 876645) (lf 1071972721200316458) (lf 876645) (lf 876645)) (node (lf 141303956283609) (lf 1044949475913433156) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10805829785) (lf 107215270019136) (lf 10805829785) (lf 10805829785)) (node (lf 12101460469257547055112) (lf 123158187999296) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 62129454227529) (lf 936842190108573704) (lf 62129454227529) (lf 62129454227529)) (lf 141304358904001))) (node (node (node (lf 2483134469) (lf 3244337) (lf 2483134469) (lf 2483134469)) (node (lf 97318390243469) (lf 1117002669690388552) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069898670280) (lf 9150539936938691559502) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 69826438291535) (lf 1098975076840013872) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13758472325) (lf 3375457) (lf 13758472325) (lf 13758472325)) (node (lf 16443187349) (lf 9150449835259330035736) (lf 16443187349) (lf 16443187349)) (node (lf 14564270233) (lf 122606687879206) (lf 14564270233) (lf 14564270233)) (node (lf 9224480056519836713138) (lf 1153022671488221232) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671546515) (lf 3539327) (lf 10671546515) (lf 10671546515)) (node (lf 1153027620231119024) (lf 9298113863140357341214) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925315) (lf 116010422599730) (lf 1925315) (lf 1925315)) (node (lf 16980599027) (lf 1153052362060709992) (lf 16980599027) (lf 16980599027))) (node (node (lf 1466531) (lf 139649520484387) (lf 1466531) (lf 1466531)) (node (lf 8560262142083443753096) (lf 131955086458956) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835899593) (lf 1153049057083326472) (lf 136904835899593) (lf 136904835899593)) (lf 9482770504547611443392))) (node (node (node (lf 1006706695) (lf 3309885) (lf 1006706695) (lf 1006706695)) (node (lf 16040468647) (lf 1135023665269669972) (lf 16040468647) (lf 16040468647)) (node (lf 1098997070630109380) (lf 122604673794056) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16040943823) (lf 140750643003460) (lf 16040943823) (lf 16040943823))) (node (node (lf 1006739465) (lf 3309929) (lf 1006739465) (lf 1006739465)) (node (lf 2039993) (lf 9298086838244058185752) (lf 2039993) (lf 2039993)) (node (lf 2056403) (lf 1004399484933111844) (lf 2056403) (lf 2056403)) (node (lf 139104933028069) (lf 1153055656837546032) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 101715094446217) (lf 954870333587488792) (lf 101715094446217) (lf 101715094446217)) (node (lf 55531042086981) (lf 918844286689706056) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778560549) (lf 122609506697278) (lf 6778560549) (lf 6778560549)) (lf 141304224768237)) (node (node (lf 1324114368157466630) (lf 13825065027) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 12249124504285601153092) (lf 136354475212896) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7181262891) (lf 1153052355886694412) (lf 7181262891) (lf 7181262891)) (lf 3178765))) (node (node (node (lf 4899020805) (lf 3342661) (lf 4899020805) (lf 4899020805)) (node (lf 1071953479747289230) (lf 86871619387416) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1777863) (lf 1004403881369075724) (lf 1777863) (lf 1777863)) (node (lf 141303419363565) (lf 1153022670682914852) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (node (lf 21207416893) (lf 954857689606422558) (lf 21207416893) (lf 21207416893)) (node (lf 1826975) (lf 1062972118746890278) (lf 1826975) (lf 1826975)) (node (lf 17114800375) (lf 140750642249788) (lf 17114800375) (lf 17114800375))) (node (node (lf 1212556) (lf 864780749256523806) (lf 1212556) (lf 1212556)) (node (lf 1630279) (lf 1144027566593523790) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 936826796945555464) (lf 7047274535) (lf 7047274535)) (lf 141304358985919)) (node (node (lf 15637815461) (lf 16643981379) (lf 15637815461) (lf 15637815461)) (node (lf 1062963875027697804) (lf 8265060184905422045248) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 68726792429645) (lf 140751448162318) (lf 68726792429645) (lf 68726792429645)) (lf 3326229)))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 1204359) (lf 1204359)) (node (lf 11611234443) (lf 1116999922857476160) (lf 11611234443) (lf 11611234443)) (node (lf 123709085573325) (lf 8855355999663247949896) (lf 123709085573325) (lf 123709085573325)) (node (lf 9298240007368016167084) (lf 114360350670886) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13624254603) (lf 3375445) (lf 13624254603) (lf 13624254603)) (node (lf 1378164161560985618) (lf 112160387203096) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 6510288921) (lf 1044957718626762766) (lf 6510288921) (lf 6510288921)) (node (lf 9445818464106941382832) (lf 1153018273038991402) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14295408773) (lf 3219847) (lf 14295408773) (lf 14295408773)) (node (lf 1441187619047702584) (lf 9298023791147809767454) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942187) (lf 140751649718314) (lf 942187) (lf 942187)) (node (lf 9445854497302812360888) (lf 1153051260133146692) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 123708011454623) (lf 113261241720910) (lf 123708011454623) (lf 123708011454623)) (node (lf 119311039013061) (lf 139650862661696) (lf 119311039013061) (lf 119311039013061)) (node (lf 13282160193960349040712) (lf 936849886690082824) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 141304224751809))) (node (node (node (lf 4630814725) (lf 3162419) (lf 4630814725) (lf 4630814725)) (node (lf 792728653582860428) (lf 1144024267454660680) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 679955) (lf 9150593983432754987092) (lf 679955) (lf 679955)) (node (lf 13503584177088541540430) (lf 140749837697080) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 2080497675) (lf 3490145) (lf 2080497675) (lf 2080497675)) (node (lf 134152768077972) (lf 7600959361861928157208) (lf 134152768077972) (lf 134152768077972)) (node (lf 1007709) (lf 122607358967856) (lf 1007709) (lf 1007709)) (node (lf 68727329415253) (lf 936853187909369904) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 31337759301653) (lf 10200834072) (lf 31337759301653) (lf 31337759301653)) (node (lf 1597507) (lf 9372080983420424912926) (lf 1597507) (lf 1597507)) (node (lf 1597603) (lf 140751649833016) (lf 1597603) (lf 1597603)) (node (lf 17114816747) (lf 1153055660998295662) (lf 17114816747) (lf 17114816747))) (node (node (lf 1315106069256880132) (lf 12885426211) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5167996939) (lf 116562057658446) (lf 5167996939) (lf 5167996939)) (node (lf 16712081641) (lf 1152999579327774732) (lf 16712081641) (lf 16712081641)) (lf 3195139))) (node (node (node (lf 2617434119) (lf 3375425) (lf 2617434119) (lf 2617434119)) (node (lf 12819194023) (lf 1117015865977405536) (lf 12819194023) (lf 12819194023)) (node (lf 729159) (lf 122609506254856) (lf 729159) (lf 729159)) (node (lf 17114718415) (lf 134154378543220) (lf 17114718415) (lf 17114718415))) (node (node (lf 149534520999944) (lf 3244397) (lf 149534520999944) (lf 149534520999944)) (node (lf 12819259563) (lf 9150539907251877609496) (lf 12819259563) (lf 12819259563)) (node (lf 6510321741) (lf 1004407181514620964) (lf 6510321741) (lf 6510321741)) (node (lf 16712114405) (lf 936856486981173304) (lf 16712114405) (lf 16712114405))) (node (node (lf 7969714099905612644488) (lf 1116982327987077144) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 97926681115943859833552900) (lf 1117002670294368328) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 140751649931332) (lf 15638241445) (lf 15638241445)) (lf 140754468946156)) (node (node (lf 11879637157) (lf 14227767363) (lf 11879637157) (lf 11879637157)) (node (lf 100344827939107644646129676) (lf 138554572243056) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726059) (lf 1071944681774759950) (lf 15906726059) (lf 15906726059)) (lf 3293455))) (node (node (node (lf 110511187370119) (lf 3375433) (lf 110511187370119) (lf 110511187370119)) (node (lf 7583834161) (lf 7600770210677578252312) (lf 7583834161) (lf 7583834161)) (node (lf 2023635) (lf 1004410478438940684) (lf 2023635) (lf 2023635)) (node (lf 132507192074449) (lf 1153025969217847332) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1220629) (lf 3424627) (lf 1220629) (lf 1220629)) (node (lf 174830805049374) (lf 1144008873956327454) (lf 174830805049374) (lf 174830805049374)) (node (lf 1585320401457348696) (lf 1004399485335765034) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1144050661371822310) (lf 1062977062656868412) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 34636696838159) (lf 918841536971112478) (lf 34636696838159) (lf 34636696838159)) (node (lf 6912860231) (lf 1080987067414872160) (lf 6912860231) (lf 6912860231)) (node (lf 16577798375) (lf 765699906710355976) (lf 16577798375) (lf 16577798375)) (lf 9445881521099733975230)) (node (node (lf 12416589961) (lf 16912449603) (lf 12416589961) (lf 12416589961)) (node (lf 12322848423038629232654) (lf 9371864829330008408128) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 13429788193594314358860) (lf 1153055654555844622) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3473689))))) (node (node (node (node (node (lf 90117) (lf 3440927) (lf 90117) (lf 90117)) (node (lf 1044936280432230564) (lf 17047249022) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 114912858300559) (lf 9371873836529263165504) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127639725) (lf 1062930883168141332) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13490135177) (lf 3375437) (lf 13490135177) (lf 13490135177)) (node (lf 1581233) (lf 900814493675225112) (lf 1581233) (lf 1581233)) (node (lf 2023623) (lf 140752454778892) (lf 2023623) (lf 2023623)) (node (lf 132507057856721) (lf 1153051257985663012) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1243039678253408274) (lf 3309941) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 17114341567) (lf 116558836432926) (lf 17114341567) (lf 17114341567)) (node (lf 141302345441441) (lf 950367284923760682) (lf 141302345441441) (lf 141302345441441)) (node (lf 13872496543863466164312) (lf 140753461166140) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 86441664369572064459407374) (lf 1134996726899245086) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13490512007) (lf 1135043457082949752) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 1044923083607834632) (lf 15503777959) (lf 15503777959)) (lf 141304359002353))) (node (node (node (lf 7158066364012550996100) (lf 3195179) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1925291) (lf 1144019866924638272) (lf 1925291) (lf 1925291)) (node (lf 123709085556937) (lf 9150539933640156676168) (lf 123709085556937) (lf 123709085556937)) (node (lf 1957999) (lf 1062942981286101034) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 3539285) (lf 1155085) (lf 1155085)) (node (lf 12416606357) (lf 136349643374616) (lf 12416606357) (lf 12416606357)) (node (lf 14564368585) (lf 1004396185324437524) (lf 14564368585) (lf 14564368585)) (node (lf 7986896947) (lf 140751448391722) (lf 7986896947) (lf 7986896947))) (node (node (lf 2080579607) (lf 3506557) (lf 2080579607) (lf 2080579607)) (node (lf 141300197744817) (lf 7600977379558972555294) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876163) (lf 116012436815920) (lf 1876163) (lf 1876163)) (node (lf 2056315) (lf 140753059315816) (lf 2056315) (lf 2056315))) (node (node (lf 303139) (lf 131954482970736) (lf 303139) (lf 303139)) (node (lf 128107668971721) (lf 131954818023496) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789404873) (lf 936856483759947784) (lf 132506789404873) (lf 132506789404873)) (lf 141303956250817))) (node (node (node (lf 10000375941) (lf 3227961) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693858444) (lf 1117004870861127756) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1744981) (lf 1004379691844468744) (lf 1744981) (lf 1744981)) (node (lf 132507192058063) (lf 114361961283646) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 113810124955787) (lf 3228003) (lf 113810124955787) (lf 113810124955787)) (node (lf 171528109367320) (lf 7600977376260437671960) (lf 171528109367320) (lf 171528109367320)) (node (lf 1007691) (lf 14966980768) (lf 1007691) (lf 1007691)) (node (lf 13724936103172250681444) (lf 1062963873080770608) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10330573028832560988180) (lf 900803493189935128) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1630403) (lf 14228488276) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 129757338239036) (lf 7047258181) (lf 7047258181)) (lf 68727329366077)) (node (node (lf 1351813) (lf 13422362691) (lf 1351813) (lf 1351813)) (node (lf 15772278987) (lf 139651802185806) (lf 15772278987) (lf 15772278987)) (node (lf 7449976939) (lf 1153018271025725452) (lf 7449976939) (lf 7449976939)) (lf 3293443))) (node (node (node (lf 10134610055) (lf 3522881) (lf 10134610055) (lf 10134610055)) (node (lf 16040419471) (lf 1135039060579942512) (lf 16040419471) (lf 16040419471)) (node (lf 778263) (lf 1004380791624548364) (lf 778263) (lf 778263)) (node (lf 62129856913457) (lf 1099008062188847212) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (node (lf 16778772658) (lf 9298275989428408090648) (lf 16778772658) (lf 16778772658)) (node (lf 794719) (lf 140751649669156) (lf 794719) (lf 794719)) (node (lf 16443547861) (lf 1153049060304551992) (lf 16443547861) (lf 16443547861))) (node (node (lf 2080595987) (lf 1144021517937393688) (lf 2080595987) (lf 2080595987)) (node (lf 117111478853765) (lf 1080976072298594380) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 140753327775852) (lf 16443547813) (lf 16443547813)) (lf 14093884496544902529118)) (node (node (lf 11879637129) (lf 15033983072) (lf 11879637129) (lf 11879637129)) (node (lf 130305886871693) (lf 7600959383852160712768) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444023324234301610) (lf 936849887092736014) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3522833)))) (node (node (node (node (lf 155659) (lf 3178789) (lf 155659) (lf 155659)) (node (lf 1044936280432214152) (lf 927847087293972544) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 131405532717199) (lf 9298113881832055013440) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091597) (lf 140751448211476) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1812045835) (lf 3490125) (lf 1812045835) (lf 1812045835)) (node (lf 16174686381) (lf 1008900884732313624) (lf 16174686381) (lf 16174686381)) (node (lf 1777753) (lf 950352989393338382) (lf 1777753) (lf 1777753)) (node (lf 132507057660081) (lf 1062940778772791334) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10268876947) (lf 3408249) (lf 10268876947) (lf 10268876947)) (node (lf 17114325151) (lf 138549069316126) (lf 17114325151) (lf 17114325151)) (node (lf 1153045214564909216) (lf 1044951123436044330) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 13872496542763149099064) (lf 1153049060707205182) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 999903581619609750) (lf 1409187) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 57729259987013) (lf 112163071557696) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454243913) (lf 140748226887688) (lf 62129454243913) (lf 62129454243913)) (lf 141304358969569))) (node (node (node (lf 2483101701) (lf 3326251) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 954873085252239432) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322191048) (lf 9371873843126332932172) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856897103) (lf 882802294725836848) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 11610988683) (lf 3359067) (lf 11610988683) (lf 11610988683)) (node (lf 16443138197) (lf 7600923333064909127704) (lf 16443138197) (lf 16443138197)) (node (lf 16711950553) (lf 1044957719029415956) (lf 16711950553) (lf 16711950553)) (node (lf 16443662515) (lf 936846590839504944) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268893331) (lf 3441023) (lf 10268893331) (lf 10268893331)) (node (lf 141300197695649) (lf 9371864810638310735902) (lf 141300197695649) (lf 141300197695649)) (node (lf 1892547) (lf 1099000916437008432) (lf 1892547) (lf 1892547)) (node (lf 8523833459) (lf 140753461969006) (lf 8523833459) (lf 8523833459))) (node (node (lf 1351843) (lf 136352529481848) (lf 1351843) (lf 1351843)) (node (lf 8560226109437932765320) (lf 113263388508236) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803301) (lf 1071971069651173384) (lf 136905372803301) (lf 136905372803301)) (lf 9482770506747171700928))) (node (node (node (lf 13221666949) (lf 3195197) (lf 13221666949) (lf 13221666949)) (node (lf 16040468651) (lf 1080980471888609364) (lf 16040468651) (lf 16040468651)) (node (lf 102762974726248130400632852) (lf 950352988990685192) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194319) (lf 1044942876427747396) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706439) (lf 3178857) (lf 13892706439) (lf 13892706439)) (node (lf 12953526425) (lf 7822347312344609701912) (lf 12953526425) (lf 12953526425)) (node (lf 1827019) (lf 1004393987374891044) (lf 1827019) (lf 1827019)) (node (lf 16712114419) (lf 1153049059767681072) (lf 16712114419) (lf 16712114419))) (node (node (lf 88520954929289) (lf 927825091356811288) (lf 88520954929289) (lf 88520954929289)) (node (lf 42336097181701) (lf 16912842876) (lf 42336097181701) (lf 42336097181701)) (node (lf 7315693605) (lf 17180647484) (lf 7315693605) (lf 7315693605)) (lf 14020088513050138345532)) (node (node (lf 161630826807302) (lf 13690830915) (lf 161630826807302) (lf 161630826807302)) (node (lf 59928551710789) (lf 138552693194836) (lf 59928551710789) (lf 59928551710789)) (node (lf 8255299691) (lf 140751448145932) (lf 8255299691) (lf 8255299691)) (lf 3547567))) (node (node (node (lf 1677795335) (lf 3227973) (lf 1677795335) (lf 1677795335)) (node (lf 16040583311) (lf 1144050657881211000) (lf 16040583311) (lf 16040583311)) (node (lf 103367511432038938879508502) (lf 1004393985764278284) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1657386792662138928) (lf 792723698397610020) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1812127763) (lf 3408241) (lf 1812127763) (lf 1812127763)) (node (lf 21206925373) (lf 900814494077878302) (lf 21206925373) (lf 21206925373)) (node (lf 1843423) (lf 1004399485067329574) (lf 1843423) (lf 1843423)) (node (lf 8523800691) (lf 140750239547452) (lf 8523800691) (lf 8523800691))) (node (node (lf 10738630796) (lf 10603749406) (lf 10738630796) (lf 10738630796)) (node (lf 8412634141899923931268) (lf 954876382243618894) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 936825697433911304) (lf 7449944167) (lf 7449944167)) (lf 115457101795695841518534718)) (node (node (lf 15637733513) (lf 16107724912) (lf 15637733513) (lf 15637733513)) (node (lf 130305886822541) (lf 9298059838636526469184) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930661) (lf 1062963870799069198) (lf 68727060930661) (lf 68727060930661)) (lf 3227925)))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 1335429) (lf 1335429)) (node (lf 1342130965958639626) (lf 1008913531800387648) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8781650092566125265038) (lf 9372026958916594040896) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127590573) (lf 114360216453156) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2885902347) (lf 3440975) (lf 2885902347) (lf 2885902347)) (node (lf 168228701880338) (lf 1144008873553674264) (lf 168228701880338) (lf 168228701880338)) (node (lf 5973385241) (lf 122605076447246) (lf 5973385241) (lf 5973385241)) (node (lf 141303419117745) (lf 1153051258119880742) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1253525) (lf 3506553) (lf 1253525) (lf 1253525)) (node (lf 35738356260913) (lf 7822284265248361283614) (lf 35738356260913) (lf 35738356260913)) (node (lf 942181) (lf 1071979318270083114) (lf 942181) (lf 942181)) (node (lf 141303956283577) (lf 1062963874422947908) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12953329823) (lf 109962706837576) (lf 12953329823) (lf 12953329823)) (node (lf 12101532526851584983048) (lf 131954281152576) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 66527500738633) (lf 936845488643506184) (lf 66527500738633) (lf 66527500738633)) (lf 141304358772929))) (node (node (node (lf 4630618117) (lf 3260721) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577765) (lf 1117002671837872200) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080987069898653896) (lf 9298113889528636407886) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 13503584177088541573222) (lf 140749300826160) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 13758734477) (lf 3408225) (lf 13758734477) (lf 13758734477)) (node (lf 16443023509) (lf 9298023787849274884120) (lf 16443023509) (lf 16443023509)) (node (lf 16711884953) (lf 116009886548010) (lf 16711884953) (lf 16711884953)) (node (lf 2007157) (lf 114361020940336) (lf 2007157) (lf 2007157))) (node (node (lf 10671546503) (lf 138551552344099) (lf 10671546503) (lf 10671546503)) (node (lf 1153027620231119008) (lf 9371900839435329765406) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925283) (lf 1004410480989077554) (lf 1925283) (lf 1925283)) (node (lf 16980599019) (lf 1153055660595642472) (lf 16980599019) (lf 16980599019))) (node (node (lf 1351717) (lf 139649520787582) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 136353133035596) (lf 1663051) (lf 1663051)) (node (lf 16712016101) (lf 1153051256106614792) (lf 16712016101) (lf 16712016101)) (lf 9482761497348356702400))) (node (node (node (lf 2617319431) (lf 3326269) (lf 2617319431) (lf 2617319431)) (node (lf 12819243151) (lf 1135023667417153620) (lf 12819243151) (lf 12819243151)) (node (lf 972894631594852500) (lf 1004407179635572744) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 140203773452495) (lf 127557308776552) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3288457229) (lf 3342697) (lf 3288457229) (lf 3288457229)) (node (lf 16711622809) (lf 9371873814539030609944) (lf 16711622809) (lf 16711622809)) (node (lf 2056395) (lf 1004403882979688484) (lf 2056395) (lf 2056395)) (node (lf 139104933028053) (lf 114361155158066) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 101715631349897) (lf 1008895936929988632) (lf 101715631349897) (lf 101715631349897)) (node (lf 46734412128261) (lf 927851485944463432) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906709733) (lf 140752455188542) (lf 15906709733) (lf 15906709733)) (lf 139105067245805)) (node (node (lf 1368199) (lf 13826023502) (lf 1368199) (lf 1368199)) (node (lf 12249052438445024641036) (lf 138553498501216) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040960235) (lf 1153055654421626892) (lf 16040960235) (lf 16040960235)) (lf 3244301))) (node (node (node (lf 4899151881) (lf 3211591) (lf 4899151881) (lf 4899151881)) (node (lf 1071961176731369614) (lf 7084261376612771282968) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 2023641) (lf 122604942229516) (lf 2023641) (lf 2023641)) (node (lf 132507192107217) (lf 114360215633956) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12013707411) (lf 3506545) (lf 12013707411) (lf 12013707411)) (node (lf 173731159212093) (lf 1080958479173025822) (lf 173731159212093) (lf 173731159212093)) (node (lf 1843297) (lf 1071979318001647654) (lf 1843297) (lf 1843297)) (node (lf 16712130791) (lf 129756331606076) (lf 16712130791) (lf 16712130791))) (node (node (lf 10738630796) (lf 864777994370547742) (lf 10738630796) (lf 10738630796)) (node (lf 5302198343) (lf 1008922876307046484) (lf 5302198343) (lf 5302198343)) (node (lf 7449927751) (lf 1152999579059339272) (lf 7449927751) (lf 7449927751)) (lf 141304358887615)) (node (node (lf 12416491657) (lf 16644595832) (lf 12416491657) (lf 12416491657)) (node (lf 1062962225558880396) (lf 8855355995265201438784) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13429788193594314408036) (lf 9003056021156922195982) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375385)))) (node (node (node (node (lf 1335431) (lf 3227943) (lf 1335431) (lf 1335431)) (node (lf 15772000427) (lf 1135012670153392192) (lf 15772000427) (lf 15772000427)) (node (lf 132505178595533) (lf 9150512912042392404040) (lf 132505178595533) (lf 132505178595533)) (node (lf 8855504637150434525356) (lf 1062940782262845478) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11476787339) (lf 3391829) (lf 11476787339) (lf 11476787339)) (node (lf 1466515) (lf 113259898847256) (lf 1466515) (lf 1466515)) (node (lf 8120901705) (lf 1062972117136277518) (lf 8120901705) (lf 8120901705)) (node (lf 9445818463007429755056) (lf 1062942977796046890) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1745045) (lf 3375485) (lf 1745045) (lf 1745045)) (node (lf 1441187619047702576) (lf 9371810767442782191646) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 106994141370981130044981282) (lf 140752455024682) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445854497302812229816) (lf 1153052359644790852) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12953329817) (lf 113262785298510) (lf 12953329817) (lf 12953329817)) (node (lf 128107132035269) (lf 112163608428616) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282196222757368004680) (lf 114358336585736) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 141304224686305))) (node (node (node (lf 9463472261) (lf 3195187) (lf 9463472261) (lf 9463472261)) (node (lf 1062946280693907620) (lf 1144024269602144328) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1745107) (lf 9298276022413756923988) (lf 1745107) (lf 1745107)) (node (lf 140203907735787) (lf 13959954492) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2080497671) (lf 3514795) (lf 2080497671) (lf 2080497671)) (node (lf 134152365310100) (lf 7822320290746845429784) (lf 134152365310100) (lf 134152365310100)) (node (lf 761883) (lf 122607895838776) (lf 761883) (lf 761883)) (node (lf 68727597867109) (lf 1153025970023153712) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 31337759301641) (lf 10939990040) (lf 31337759301641) (lf 31337759301641)) (node (lf 565315) (lf 12886310976) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 140752455139384) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 2089211)) (node (node (lf 1315106069256880132) (lf 12886237248) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5302214667) (lf 123159127523406) (lf 5302214667) (lf 5302214667)) (node (lf 16175145161) (lf 114359947853836) (lf 16175145161) (lf 16175145161)) (lf 3219847))) (node (node (node (lf 9597689991) (lf 3408193) (lf 9597689991) (lf 9597689991)) (node (lf 11476983951) (lf 1135030262339436640) (lf 11476983951) (lf 11476983951)) (node (lf 974937) (lf 1044957718224109576) (lf 974937) (lf 974937)) (node (lf 9372026984762366017742) (lf 17181573280) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1225005487863463944) (lf 3309933) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 16845889715) (lf 9298113859841822457880) (lf 16845889715) (lf 16845889715)) (node (lf 8389402717) (lf 116012436717604) (lf 8389402717) (lf 8389402717)) (node (lf 16712114389) (lf 1153029269094957112) (lf 16712114389) (lf 16712114389))) (node (node (lf 7969822190145161576596) (lf 1116999920173121560) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 117111747322053) (lf 1135017068803883080) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 17181597904) (lf 16443613413) (lf 16443613413)) (lf 139105000128748)) (node (node (lf 12416508069) (lf 14228676692) (lf 12416508069) (lf 12416508069)) (node (lf 12249124504285601103884) (lf 139654083887216) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16846282987) (lf 1098966279539032078) (lf 16846282987) (lf 16846282987)) (lf 3375377))) (node (node (node (lf 13490004103) (lf 3408201) (lf 13490004103) (lf 13490004103)) (node (lf 167133284139057) (lf 7822131139562495524888) (lf 167133284139057) (lf 167133284139057)) (node (lf 1728663) (lf 122609506287628) (lf 1728663) (lf 1728663)) (node (lf 132507192074417) (lf 936856485638996004) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 46730922074131) (lf 3506547) (lf 46730922074131) (lf 46730922074131)) (node (lf 1581247) (lf 105563719991326) (lf 1581247) (lf 1581247)) (node (lf 193520556818524) (lf 950357389318963242) (lf 193520556818524) (lf 193520556818524)) (node (lf 2039929) (lf 140753058463804) (lf 2039929) (lf 2039929))) (node (node (lf 10551960965571011592206) (lf 954870333990141982) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 5302181895) (lf 1135030262943416416) (lf 5302181895) (lf 5302181895)) (node (lf 15638257831) (lf 801728703729385480) (lf 15638257831) (lf 15638257831)) (lf 9445881521099197104318)) (node (node (lf 15637881009) (lf 16913031292) (lf 15637881009) (lf 15637881009)) (node (lf 12322920488879339945998) (lf 7822347334334842257472) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104396091627) (lf 114359947919380) (lf 139104396091627) (lf 139104396091627)) (lf 3490073))))) (node (node (node (node (node (lf 155653) (lf 3473695) (lf 155653) (lf 155653)) (node (lf 1044931881714614408) (lf 900827140743299136) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 114912858267791) (lf 8265096213702441074752) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104396091621) (lf 140747420958740) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 900803497552822404) (lf 3391821) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1974449) (lf 918828892184739864) (lf 1974449) (lf 1974449)) (node (lf 1630359) (lf 122606285078542) (lf 1630359) (lf 1630359)) (node (lf 132507057856689) (lf 1153055656032239652) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1243039678052057092) (lf 3342709) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 140200686117023) (lf 123155906297886) (lf 140200686117023) (lf 140200686117023)) (node (lf 141302345375905) (lf 1004410480452206634) (lf 141302345375905) (lf 141302345375905)) (node (lf 13872496543863466164280) (lf 140753863868476) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88521357582479) (lf 1135014319085289502) (lf 88521357582479) (lf 88521357582479)) (node (lf 15503843527) (lf 1144050656337707128) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266164902) (lf 1062937482117349384) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 141304359002337))) (node (node (node (lf 1089541) (lf 3244331) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 1144021520621748288) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178579145) (lf 9298113886230101524552) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826572574827) (lf 140748898172970) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5167489035) (lf 3359063) (lf 5167489035) (lf 5167489035)) (node (lf 16443187379) (lf 138548666662936) (lf 16443187379) (lf 16443187379)) (node (lf 16711885013) (lf 1004399483859370004) (lf 16711885013) (lf 16711885013)) (node (lf 111830139851395719213236274) (lf 1153049059365027882) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1677910023) (lf 3359103) (lf 1677910023) (lf 1677910023)) (node (lf 141300197744801) (lf 8265060166213724373022) (lf 141300197744801) (lf 141300197744801)) (node (lf 1876131) (lf 122609506582576) (lf 1876131) (lf 1876131)) (node (lf 8523849851) (lf 1071986467645800556) (lf 8523849851) (lf 8523849851))) (node (node (lf 319523) (lf 136350985551907) (lf 319523) (lf 319523)) (node (lf 128107132035209) (lf 136352864600136) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915977) (lf 1153029265873731592) (lf 136904835915977) (lf 136904835915977)) (lf 141303956119745))) (node (node (node (lf 11074117765) (lf 3277113) (lf 11074117765) (lf 11074117765)) (node (lf 11879669927) (lf 1135019269370642508) (lf 11879669927) (lf 11879669927)) (node (lf 64327135043605) (lf 1004380791356112904) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194343) (lf 1062953976402378814) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706443) (lf 3260771) (lf 13892706443) (lf 13892706443)) (node (lf 171531867521081) (lf 9150503878454858579992) (lf 171531867521081) (lf 171531867521081)) (node (lf 614427) (lf 130856850292846) (lf 614427) (lf 614427)) (node (lf 13724936101522781798484) (lf 1071971072335527984) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 84628054252196339615170568) (lf 900803493190197272) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1663171) (lf 15033794656) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 134154579509308) (lf 7047258149) (lf 7047258149)) (lf 14020088513050675347548)) (node (node (lf 1876133) (lf 13423370312) (lf 1876133) (lf 1876133)) (node (lf 13893197963) (lf 123159530176596) (lf 13893197963) (lf 13893197963)) (node (lf 8255283307) (lf 936849886958518284) (lf 8255283307) (lf 8255283307)) (lf 3318163))) (node (node (node (lf 11208351879) (lf 3547567) (lf 11208351879) (lf 11208351879)) (node (lf 12819161231) (lf 1144046259834699888) (lf 12819161231) (lf 12819161231)) (node (lf 974919) (lf 1004384090159480844) (lf 974919) (lf 974919)) (node (lf 62129722695729) (lf 140753327358060) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1543675923) (lf 3309935) (lf 1543675923) (lf 1543675923)) (node (lf 16778772650) (lf 9372062965723380514840) (lf 16778772650) (lf 16778772650)) (node (lf 778319) (lf 140752454975524) (lf 778319) (lf 778319)) (node (lf 9298276040563618513108) (lf 1153051259327840312) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 2080595979) (lf 107213927727134) (lf 2080595979) (lf 2080595979)) (node (lf 125908377247941) (lf 1117004869317623884) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 140753327874156) (lf 15369543845) (lf 15369543845)) (lf 14093884496544902398014)) (node (node (lf 15637815463) (lf 16107044899) (lf 15637815463) (lf 15637815463)) (node (lf 130306155323589) (lf 7822320312737077985344) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 1062927584633257998) (lf 1941613) (lf 1941613)) (lf 3424531)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 163830118498314) (lf 954868685058244672) (lf 163830118498314) (lf 163830118498314)) (node (lf 8781650092566125297862) (lf 9371900858127027437632) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091565) (lf 1153051256911921172) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2885787659) (lf 3539277) (lf 2885787659) (lf 2885787659)) (node (lf 132504104607917) (lf 1080958478770372632) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510288981) (lf 1004396184921784334) (lf 6510288981) (lf 6510288981)) (node (lf 141303419314385) (lf 140748628918310) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1220755) (lf 3424633) (lf 1220755) (lf 1220755)) (node (lf 17114325151) (lf 139648580960286) (lf 17114325151) (lf 17114325151)) (node (lf 1153045214564843680) (lf 1044957720505810986) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141303956300021) (lf 1153051259730493502) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 999903581619609742) (lf 1409091) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 57729259970569) (lf 113262583201856) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755017) (lf 936838891573641224) (lf 66527500755017) (lf 66527500755017)) (lf 141304358969537))) (node (node (node (lf 4630585349) (lf 3178801) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125925) (lf 1008916280780783688) (lf 130303739125925) (lf 130303739125925)) (node (lf 1080978823360118984) (lf 9298167931624653324364) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 69826572574799) (lf 114361021759536) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13758472331) (lf 3391835) (lf 13758472331) (lf 13758472331)) (node (lf 12416491669) (lf 7822284261949826400280) (lf 12416491669) (lf 12416491669)) (node (lf 15101272217) (lf 116009483894820) (lf 15101272217) (lf 15101272217)) (node (lf 16577880243) (lf 1153019372953288752) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671562903) (lf 3473791) (lf 10671562903) (lf 10671562903)) (node (lf 141300197630113) (lf 7822347315643144585246) (lf 141300197630113) (lf 141300197630113)) (node (lf 1892515) (lf 140751649767472) (lf 1892515) (lf 1892515)) (node (lf 8523833451) (lf 140753864622196) (lf 8523833451) (lf 8523833451))) (node (node (lf 1368227) (lf 138550009159804) (lf 1368227) (lf 1368227)) (node (lf 8560262138234951729288) (lf 116561923440716) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789388489) (lf 1098992667415445512) (lf 132506789388489) (lf 132506789388489)) (lf 9482770506747171569856))) (node (node (node (lf 13221798021) (lf 3244349) (lf 13221798021) (lf 13221798021)) (node (lf 12819243175) (lf 1117009266760155220) (lf 12819243175) (lf 12819243175)) (node (lf 134704738771141) (lf 1004396184519131144) (lf 134704738771141) (lf 134704738771141)) (node (lf 140203773485263) (lf 1062957274937262148) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 13892837519) (lf 3211625) (lf 13892837519) (lf 13892837519)) (node (lf 16711688377) (lf 8855364980474223640600) (lf 16711688377) (lf 16711688377)) (node (lf 2056415) (lf 950352990869733412) (lf 2056415) (lf 2056415)) (node (lf 16980549875) (lf 1153051258790969392) (lf 16980549875) (lf 16980549875))) (node (node (lf 88520954912905) (lf 927825091357073432) (lf 88520954912905) (lf 88520954912905)) (node (lf 55531042054213) (lf 17047060606) (lf 55531042054213) (lf 55531042054213)) (node (lf 7852564549) (lf 17181696060) (lf 7852564549) (lf 7852564549)) (lf 14020088509751603462204)) (node (node (lf 161635054706722) (lf 13691805772) (lf 161635054706722) (lf 161635054706722)) (node (lf 42336231399437) (lf 139652204838996) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960523) (lf 1153049057351761932) (lf 7449960523) (lf 7449960523)) (lf 3178761))) (node (node (node (lf 4899020807) (lf 3260741) (lf 4899020807) (lf 4899020807)) (node (lf 855780697633505422) (lf 1144052856904466556) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1777875) (lf 950352989259120652) (lf 1777875) (lf 1777875)) (node (lf 1657386792527921200) (lf 936845490522554404) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 3422740499) (lf 3441009) (lf 3422740499) (lf 3422740499)) (node (lf 173731159212093) (lf 918828892587393054) (lf 173731159212093) (lf 173731159212093)) (node (lf 1827023) (lf 122609506500646) (lf 1827023) (lf 1827023)) (node (lf 8523800679) (lf 114362363183164) (lf 8523800679) (lf 8523800679))) (node (node (lf 1310868) (lf 13087522846) (lf 1310868) (lf 1310868)) (node (lf 8412670170696942895236) (lf 1080977171810222158) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986815079) (lf 1152998479547695112) (lf 7986815079) (lf 7986815079)) (lf 141304358985975)) (node (node (lf 12416589989) (lf 16643981347) (lf 12416589989) (lf 12416589989)) (node (lf 1062963875027697860) (lf 9371846814931498893376) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129722662989) (lf 1071971070053826574) (lf 62129722662989) (lf 62129722662989)) (lf 3277077)))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 1597573) (lf 1597573)) (node (lf 1342130965958639626) (lf 1080971125838446656) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8781650092016033906830) (lf 9298276011418640646208) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127393965) (lf 1062939682751217700) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9597722763) (lf 3457359) (lf 9597722763) (lf 9597722763)) (node (lf 168232929878050) (lf 105563317338136) (lf 168232929878050) (lf 168232929878050)) (node (lf 6510288969) (lf 1004407180038225934) (lf 6510288969) (lf 6510288969)) (node (lf 9445818464107210014896) (lf 936845490925207594) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14295441557) (lf 3539321) (lf 14295441557) (lf 14295441557)) (node (lf 35738356228145) (lf 8265006123018195828766) (lf 35738356228145) (lf 35738356228145)) (node (lf 876647) (lf 1098994318964588586) (lf 876647) (lf 876647)) (node (lf 141303956185273) (lf 140751448604740) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15100813471) (lf 109964250415176) (lf 15100813471) (lf 15100813471)) (node (lf 12101532535098123534344) (lf 136352327729216) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 66528037642313) (lf 1153018270757289992) (lf 66528037642313) (lf 66528037642313)) (lf 141304224751857))) (node (node (node (lf 2483200005) (lf 3309873) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577741) (lf 1135017068199903304) (lf 130304007577741) (lf 130304007577741)) (node (lf 696403) (lf 9298276019115222040654) (lf 696403) (lf 696403)) (node (lf 13503521126143666995278) (lf 1062950677867495480) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 918828891447050372) (lf 3440993) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101167016476820) (lf 9371810764144247308312) (lf 101167016476820) (lf 101167016476820)) (node (lf 9150593986187708924056) (lf 122606956314666) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 68727597867123) (lf 1062946276330930224) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 711652314142883974) (lf 878288798956634136) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1153027620231053472) (lf 8855446048566051340318) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1990851) (lf 116012436881464) (lf 1990851) (lf 1990851)) (node (lf 2072827) (lf 1153052362329145452) (lf 2072827) (lf 2072827))) (node (node (lf 160531180961796) (lf 139649520484419) (lf 160531180961796) (lf 160531180961796)) (node (lf 5302231115) (lf 138552156323916) (lf 5302231115) (lf 5302231115)) (node (lf 15638241481) (lf 1153055654153191432) (lf 15638241481) (lf 15638241481)) (lf 3162371))) (node (node (node (lf 4764803079) (lf 3211583) (lf 4764803079) (lf 4764803079)) (node (lf 16040583345) (lf 1144030866671910996) (lf 16040583345) (lf 16040583345)) (node (lf 1098997070630109332) (lf 950367282642059272) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17114718439) (lf 129756332032108) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288457225) (lf 3178861) (lf 3288457225) (lf 3288457225)) (node (lf 16711688377) (lf 8265096191712208519192) (lf 16711688377) (lf 16711688377)) (node (lf 137453853360330) (lf 116009483075620) (lf 137453853360330) (lf 137453853360330)) (node (lf 16980582645) (lf 140749434224690) (lf 16980582645) (lf 16980582645))) (node (node (lf 119307817394313) (lf 1008913529116033048) (lf 119307817394313) (lf 119307817394313)) (node (lf 97926681079912863791333380) (lf 954873083708735560) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 116012436979780) (lf 16443580645) (lf 16443580645)) (lf 141304224719085)) (node (node (lf 1892519) (lf 14227767331) (lf 1892519) (lf 1892519)) (node (lf 12249124496039062568972) (lf 139653010145376) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16846266603) (lf 792721504877281294) (lf 16846266603) (lf 16846266603)) (lf 3293453))) (node (node (node (lf 9740205143286557491204) (lf 3293511) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1071961176731336846) (lf 7379409281792660979736) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1777815) (lf 950363984375562252) (lf 1777815) (lf 1777815)) (node (lf 132507192107185) (lf 1062939679261163556) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013723795) (lf 3539313) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 1116987276192055326) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 140752454991910) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17114783987) (lf 134154378182716) (lf 17114783987) (lf 17114783987))) (node (node (lf 1302559) (lf 878307491057238046) (lf 1302559) (lf 1302559)) (node (lf 6912811079) (lf 1080980470345105492) (lf 6912811079) (lf 6912811079)) (node (lf 7449927719) (lf 936830095480487944) (lf 7449927719) (lf 7449927719)) (lf 140204578824383)) (node (node (lf 15637880997) (lf 16912449571) (lf 15637880997) (lf 15637880997)) (node (lf 1695823) (lf 9150503900445091135552) (lf 1695823) (lf 1695823)) (node (lf 13429734148749317144652) (lf 1153051256509267982) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3408153)))) (node (node (node (node (lf 1597575) (lf 3309863) (lf 1597575) (lf 1597575)) (node (lf 11611234443) (lf 1135014321366990912) (lf 11611234443) (lf 11611234443)) (node (lf 123709085573321) (lf 9298086864632337252424) (lf 123709085573321) (lf 123709085573321)) (node (lf 9298240007368015970476) (lf 140748629737510) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13624270987) (lf 3424597) (lf 13624270987) (lf 13624270987)) (node (lf 1990835) (lf 116558433779736) (lf 1990835) (lf 1990835)) (node (lf 5973286937) (lf 1071979316391034894) (lf 5973286937) (lf 5973286937)) (node (lf 1990771) (lf 140748897353770) (lf 1990771) (lf 1990771))) (node (node (lf 14295408773) (lf 3391869) (lf 14295408773) (lf 14295408773)) (node (lf 1441187619047669808) (lf 7822320294045380313118) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892581) (lf 1004407182319927344) (lf 1892581) (lf 1892581)) (node (lf 9187586568371679461560) (lf 1153055658179723332) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 15100813465) (lf 116561320181844) (lf 15100813465) (lf 15100813465)) (node (lf 114912455598217) (lf 113263120072776) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196226605860044872) (lf 1062924286098374664) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 141304224686273))) (node (node (node (lf 10000343173) (lf 3227955) (lf 10000343173) (lf 10000343173)) (node (lf 8707655931444491223180) (lf 1008918479804039244) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728707) (lf 9298276029010826690656) (lf 1728707) (lf 1728707)) (node (lf 132507192090831) (lf 129753110380604) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5301854223) (lf 3539297) (lf 5301854223) (lf 5301854223)) (node (lf 134152767963284) (lf 9150485864056349065240) (lf 134152767963284) (lf 134152767963284)) (node (lf 680011) (lf 14966587452) (lf 680011) (lf 680011)) (node (lf 68727597867093) (lf 936856486444302384) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 31337759285257) (lf 10201096216) (lf 31337759285257) (lf 31337759285257)) (node (lf 581699) (lf 13423181896) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 14161674300) (lf 1876069) (lf 1876069)) (lf 2056435)) (node (node (lf 1315106069256880132) (lf 13087801408) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13893214411) (lf 131955220676686) (lf 13893214411) (lf 13893214411)) (node (lf 16712016073) (lf 140748226920460) (lf 16712016073) (lf 16712016073)) (lf 3227907))) (node (node (node (lf 10134560903) (lf 3440961) (lf 10134560903) (lf 10134560903)) (node (lf 16040419495) (lf 1135030264486920288) (lf 16040419495) (lf 16040419495)) (node (lf 729111) (lf 1071979315988381704) (lf 729111) (lf 729111)) (node (lf 1974385) (lf 1062977066146562152) (lf 1974385) (lf 1974385))) (node (node (lf 149536802717708) (lf 3342701) (lf 149536802717708) (lf 149536802717708)) (node (lf 16845889707) (lf 9371900836136794882072) (lf 16845889707) (lf 16845889707)) (node (lf 6241820749) (lf 122609506484260) (lf 6241820749) (lf 6241820749)) (node (lf 139104664461525) (lf 1062963873617641528) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7969822186296669536392) (lf 1134996726496591896) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 125907840344261) (lf 1144024268058640456) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 17181696208) (lf 15906676933) (lf 15906676933)) (lf 140754468897004)) (node (node (lf 11208532105) (lf 15033172003) (lf 11208532105) (lf 11208532105)) (node (lf 114912724082829) (lf 138555109113976) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943819) (lf 140748226936846) (lf 16040943819) (lf 16040943819)) (lf 3440913))) (node (node (node (lf 10268778629) (lf 3424585) (lf 10268778629) (lf 10268778629)) (node (lf 1450157) (lf 9297870665461944008728) (lf 1450157) (lf 1450157)) (node (lf 1827015) (lf 1044957718492545036) (lf 1827015) (lf 1827015)) (node (lf 141303419363537) (lf 1153029267752779812) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 46730922074117) (lf 3178869) (lf 46730922074117) (lf 46730922074117)) (node (lf 12953575583) (lf 109961766567966) (lf 12953575583) (lf 12953575583)) (node (lf 193520556818520) (lf 950360687853895722) (lf 193520556818520) (lf 193520556818520)) (node (lf 66528440393833) (lf 1071986461069115452) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10551960982613777399830) (lf 1008913529518686238) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 98531217785703672605851654) (lf 1117024660526923888) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577847527) (lf 87970057519112) (lf 16577847527) (lf 16577847527)) (lf 9445881518900173848766)) (node (node (lf 15637815433) (lf 17046683683) (lf 15637815433) (lf 15637815433)) (node (lf 12322920488879339913230) (lf 8265069192104676802624) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 132507057873101) (lf 936845489448812564) (lf 132507057873101) (lf 132507057873101)) (lf 3522841))))) (node (node (node (node (node (lf 90119) (lf 3490079) (lf 90119) (lf 90119)) (node (lf 1044936279761125512) (lf 918839888039215168) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 131405666967695) (lf 8855392024062220468288) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057823949) (lf 1153029266679037972) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1138699) (lf 3440973) (lf 1138699) (lf 1138699)) (node (lf 16174817457) (lf 927836091439497240) (lf 16174817457) (lf 16174817457)) (node (lf 2023575) (lf 1004392886386851854) (lf 2023575) (lf 2023575)) (node (lf 141303419347153) (lf 936845490656772134) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1243039678253408260) (lf 3252619) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1564831) (lf 131951999451166) (lf 1564831) (lf 1564831)) (node (lf 1153045214564909264) (lf 116012436766762) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 13872496543863466033208) (lf 1062963874020294718) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 105014166282383) (lf 1144021518340046878) (lf 105014166282383) (lf 105014166282383)) (node (lf 13893165191) (lf 1144052855360962684) (lf 13893165191) (lf 13893165191)) (node (lf 1908841) (lf 1071944681372106760) (lf 1908841) (lf 1908841)) (lf 141304359002305))) (node (node (node (lf 872488965) (lf 3260715) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 918844288233209928) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353741) (lf 9150666034429723279432) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856929871) (lf 801737501433020464) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5167489029) (lf 3424599) (lf 5167489029) (lf 5167489029)) (node (lf 12013838485) (lf 139648178307096) (lf 12013838485) (lf 12013838485)) (node (lf 14564368537) (lf 1004410478975811604) (lf 14564368537) (lf 14564368537)) (node (lf 16577896691) (lf 1153051258388316202) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080563219) (lf 3383707) (lf 2080563219) (lf 2080563219)) (node (lf 106115288670369) (lf 9150503881753393463326) (lf 106115288670369) (lf 106115288670369)) (node (lf 1925351) (lf 1062972119417978928) (lf 1925351) (lf 1925351)) (node (lf 8389615731) (lf 1099008065410072684) (lf 8389615731) (lf 8389615731))) (node (node (lf 352291) (lf 136350985904248) (lf 352291) (lf 352291)) (node (lf 8560262142083443769540) (lf 138551887888456) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16712016103) (lf 1044949471886901256) (lf 16712016103) (lf 16712016103)) (lf 141303419248833))) (node (node (node (lf 13221601413) (lf 3309881) (lf 13221601413) (lf 13221601413)) (node (lf 12819243179) (lf 1144026468625399884) (lf 12819243179) (lf 12819243179)) (node (lf 102762974726248130400632900) (lf 1004384089891045384) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203907735759) (lf 140750240350270) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671480967) (lf 3309923) (lf 10671480967) (lf 10671480967)) (node (lf 1405189058732695576) (lf 9298077831044803428376) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1007643) (lf 17181597856) (lf 1007643) (lf 1007643)) (node (lf 13724936103172250566740) (lf 1098992670099800112) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10330573028832560988168) (lf 900827138058944536) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1613893) (lf 16107536496) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 17180549180) (lf 7852630117) (lf 7852630117)) (lf 14020088513050675347516)) (node (node (lf 11611185285) (lf 13690830883) (lf 11611185285) (lf 11611185285)) (node (lf 8634004080183119200394) (lf 131955623329876) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742795) (lf 1062926485121630220) (lf 7315742795) (lf 7315742795)) (lf 3326211))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040583335) (lf 1135043456478969976) (lf 16040583335) (lf 16040583335)) (node (lf 581655) (lf 122606285062156) (lf 581655) (lf 581655)) (node (lf 1657386792662171752) (lf 140753461575790) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1812111379) (lf 3342703) (lf 1812111379) (lf 1812111379)) (node (lf 16778674346) (lf 9372080980121890029592) (lf 16778674346) (lf 16778674346)) (node (lf 1040479) (lf 950352991003951142) (lf 1040479) (lf 1040479)) (node (lf 2023543) (lf 1153052358839484472) (lf 2023543) (lf 2023543))) (node (node (lf 1270031589404983306) (lf 10603487262) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 8412670172896167502018) (lf 1135019267827138636) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074085041038983332) (lf 140753462091886) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 14093884496544365527102)) (node (node (lf 12416508041) (lf 16107462768) (lf 12416508041) (lf 12416508041)) (node (lf 114912724033677) (lf 8855337980866691924032) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930667) (lf 140747018305550) (lf 68727060930667) (lf 68727060930667)) (lf 3178773)))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 1106053) (lf 1106053)) (node (lf 163834346430498) (lf 954870336271843392) (lf 163834346430498) (lf 163834346430498)) (node (lf 8191291231262545068174) (lf 9150593972437638709312) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057627309) (lf 1153052356423565332) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5033271307) (lf 3359055) (lf 5033271307) (lf 5033271307)) (node (lf 16174817457) (lf 1116987275789402136) (lf 16174817457) (lf 16174817457)) (node (lf 5973385289) (lf 1004399483456716814) (lf 5973385289) (lf 5973385289)) (node (lf 141303419314353) (lf 1153029267886997542) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14295408787) (lf 3449251) (lf 14295408787) (lf 14295408787)) (node (lf 1581121) (lf 7527136360068471586846) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 1062965521945559082) (lf 843877) (lf 843877)) (node (lf 141303956283625) (lf 1153052359242137662) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 999903581552427150) (lf 1597612) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12101532535098123534404) (lf 116561118134336) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 66528037642341) (lf 936839991085285384) (lf 66528037642341) (lf 66528037642341)) (lf 141304358904033))) (node (node (node (lf 1409392645) (lf 3211569) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125901) (lf 1080973874818842696) (lf 130303739125901) (lf 130303739125901)) (node (lf 1080987069898670284) (lf 9298276018015710412876) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 69826438324303) (lf 1062946279820984368) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11610988677) (lf 3318163) (lf 11610988677) (lf 11610988677)) (node (lf 16443187365) (lf 8855301930079440338968) (lf 16443187365) (lf 16443187365)) (node (lf 16711885001) (lf 122606553661476) (lf 16711885001) (lf 16711885001)) (node (lf 16846315699) (lf 936849889374437424) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893319) (lf 3506559) (lf 10268893319) (lf 10268893319)) (node (lf 869299194036617376) (lf 9371873817837565493278) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1990891) (lf 140752455073840) (lf 1990891) (lf 1990891)) (node (lf 17114833147) (lf 1153051262549065832) (lf 17114833147) (lf 17114833147))) (node (node (lf 1400995) (lf 138551552737404) (lf 1400995) (lf 1400995)) (node (lf 8560262142083443769480) (lf 123158993305676) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175145189) (lf 140751448113160) (lf 16175145189) (lf 16175145189)) (lf 9482770506746634698944))) (node (node (node (lf 1105927) (lf 3277117) (lf 1105927) (lf 1105927)) (node (lf 11879637135) (lf 1117009268907638868) (lf 11879637135) (lf 11879637135)) (node (lf 134704470204565) (lf 1004399483054063624) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114718443) (lf 1071964474192019524) (lf 17114718443) (lf 17114718443))) (node (node (lf 927828394254614662) (lf 3228009) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1515673) (lf 9150512885654113337368) (lf 1515673) (lf 1515673)) (node (lf 1728715) (lf 1004396186398179364) (lf 1728715) (lf 1728715)) (node (lf 16443662549) (lf 1153052358302613552) (lf 16443662549) (lf 16443662549))) (node (node (lf 119307817394325) (lf 954852741401444376) (lf 119307817394325) (lf 119307817394325)) (node (lf 46734143692805) (lf 954868685662224448) (lf 46734143692805) (lf 46734143692805)) (node (lf 7852564517) (lf 116012436930622) (lf 7852564517) (lf 7852564517)) (lf 141304224768245)) (node (node (lf 1324114368157466630) (lf 13825064995) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 59928551661581) (lf 131956428636256) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 1153051256375050252) (lf 7449960491) (lf 7449960491)) (lf 3293449))) (node (node (node (lf 1677795333) (lf 3293509) (lf 1677795333) (lf 1677795333)) (node (lf 1071961176731369638) (lf 774706007527112728) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1827033) (lf 1004399483322499084) (lf 1827033) (lf 1827033)) (node (lf 132507192107241) (lf 1153018272636338212) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 82814444134824463330082835) (lf 3457393) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 173731159212093) (lf 927836091842150430) (lf 173731159212093) (lf 173731159212093)) (node (lf 2089183) (lf 1044957720237375526) (lf 2089183) (lf 2089183)) (node (lf 16712130803) (lf 1062957271447273532) (lf 16712130803) (lf 16712130803))) (node (node (lf 1310860) (lf 864777994168983582) (lf 1310860) (lf 1310860)) (node (lf 8412670172895966150788) (lf 1117005968829251662) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274567) (lf 720654014831771656) (lf 7047274567) (lf 7047274567)) (lf 141304358985967)) (node (node (lf 11879620745) (lf 16644333688) (lf 11879620745) (lf 11879620745)) (node (lf 936861435992506508) (lf 7600977398250670227520) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 68727060930637) (lf 1098992667818098702) (lf 68727060930637) (lf 68727060930637)) (lf 3293461)))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 1138823) (lf 1138823)) (node (lf 1417387) (lf 1116998271643877440) (lf 1417387) (lf 1417387)) (node (lf 114912858317001) (lf 9372081002112122585152) (lf 114912858317001) (lf 114912858317001)) (node (lf 9298240007368016167116) (lf 140748495519780) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11476770955) (lf 3539279) (lf 11476770955) (lf 11476770955)) (node (lf 1378164161560985618) (lf 109961363914776) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 8120967257) (lf 122609506304014) (lf 8120967257) (lf 8120967257)) (node (lf 8892402629997261095088) (lf 8560081977201117233194) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1220741) (lf 3187075) (lf 1220741) (lf 1220741)) (node (lf 35738222010417) (lf 9150449838557864919070) (lf 35738222010417) (lf 35738222010417)) (node (lf 942183) (lf 1099000916034355242) (lf 942183) (lf 942183)) (node (lf 9445854497302812360920) (lf 1153049061109858372) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 123705863954585) (lf 112163273670732) (lf 123705863954585) (lf 123705863954585)) (node (lf 12101532535098123517960) (lf 138551351017536) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 13282196226605860044900) (lf 936846588155150344) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 141304224751841))) (node (node (node (lf 4630683653) (lf 3326257) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 1135017070347386952) (lf 130303739076749) (lf 130303739076749)) (node (lf 942163) (lf 9372062995410194464846) (lf 942163) (lf 942163)) (node (lf 13503584177088541573198) (lf 1098979474886524984) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1171471) (lf 3473761) (lf 1171471) (lf 1171471)) (node (lf 134152768077988) (lf 7527172385566955733016) (lf 134152768077988) (lf 134152768077988)) (node (lf 761931) (lf 116010289201200) (lf 761931) (lf 761931)) (node (lf 66528306159701) (lf 140749300006960) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1253401) (lf 107213927677976) (lf 1253401) (lf 1253401)) (node (lf 1153027619828400288) (lf 9298167906335885885470) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1990819) (lf 122609506648120) (lf 1990819) (lf 1990819)) (node (lf 17114816755) (lf 1153055660864077932) (lf 17114816755) (lf 17114816755))) (node (node (lf 160535408844834) (lf 139651064365182) (lf 160535408844834) (lf 160535408844834)) (node (lf 7181279307) (lf 139651667968076) (lf 7181279307) (lf 7181279307)) (node (lf 136905372803273) (lf 936826797213990924) (lf 136905372803273) (lf 136905372803273)) (lf 3187075))) (node (node (node (lf 2617368583) (lf 3350935) (lf 2617368583) (lf 2617368583)) (node (lf 16040468623) (lf 1080987068958376032) (lf 16040468623) (lf 16040468623)) (node (lf 1098995421161226388) (lf 116012436488200) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16040911055) (lf 130855843659886) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288440841) (lf 3195245) (lf 3288440841) (lf 3288440841)) (node (lf 16711622809) (lf 8855392002071987912728) (lf 16711622809) (lf 16711622809)) (node (lf 6510321749) (lf 122606552842276) (lf 6510321749) (lf 6510321749)) (node (lf 136905641205973) (lf 140749836877880) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 6789122479188201341064) (lf 1080971123154092056) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 97926681115941660810297348) (lf 1080973873275338824) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 1099000917779185732) (lf 15638241477) (lf 15638241477)) (lf 140754468946164)) (node (node (lf 15503515783) (lf 14228414548) (lf 15503515783) (lf 15503515783)) (node (lf 12249124504285601153036) (lf 136355548954736) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15906726091) (lf 114359947870222) (lf 15906726091) (lf 15906726091)) (lf 3326221))) (node (node (node (lf 10268778631) (lf 3342663) (lf 10268778631) (lf 10268778631)) (node (lf 1450033) (lf 7526983234382605828120) (lf 1450033) (lf 1450033)) (node (lf 1728711) (lf 1004407179904008204) (lf 1728711) (lf 1728711)) (node (lf 141303419363561) (lf 140748494700580) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 945853788350218387) (lf 3359091) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 69823350956063) (lf 1135001674701570078) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457348696) (lf 950356289807319082) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17114783975) (lf 17181573180) (lf 17114783975) (lf 17114783975))) (node (node (lf 34636696870935) (lf 900827138461597726) (lf 34636696870935) (lf 34636696870935)) (node (lf 4899528711) (lf 1117009267364134996) (lf 4899528711) (lf 4899528711)) (node (lf 16040927463) (lf 738678308946083848) (lf 16040927463) (lf 16040927463)) (lf 9445881521099734106334)) (node (node (lf 15637717129) (lf 16912769148) (lf 15637717129) (lf 15637717129)) (node (lf 12322920488879339946054) (lf 9298077853035035983936) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13429788191944845590604) (lf 1153052356020912142) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3424537)))) (node (node (node (node (lf 1597579) (lf 3326247) (lf 1597579) (lf 1597579)) (node (lf 15772000427) (lf 1144019866924613667) (lf 15772000427) (lf 15772000427)) (node (lf 132505178595529) (lf 8265096218100487585864) (lf 132505178595529) (lf 132505178595529)) (node (lf 9298226494919463764140) (lf 792727003643379754) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13624500363) (lf 3473749) (lf 13624500363) (lf 13624500363)) (node (lf 16308920467) (lf 123155503644696) (lf 16308920467) (lf 16308920467)) (node (lf 8120901657) (lf 140752454795278) (lf 8120901657) (lf 8120901657)) (node (lf 7986913395) (lf 1153029268155433002) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237015) (lf 3416479) (lf 1237015) (lf 1237015)) (node (lf 1441187618913452080) (lf 8855337962174994251806) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1925349) (lf 950367285326413872) (lf 1925349) (lf 1925349)) (node (lf 9445854497302006923448) (lf 1062977069367787624) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 15101075617) (lf 123158389948512) (lf 15101075617) (lf 15101075617)) (node (lf 119310502109321) (lf 116561655005256) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282196226605860028488) (lf 140746615652360) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 141304224555201))) (node (node (node (lf 11074084997) (lf 3309875) (lf 11074084997) (lf 11074084997)) (node (lf 1062946280693907596) (lf 1080976073842098252) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1990867) (lf 9372081019704308629600) (lf 1990867) (lf 1990867)) (node (lf 16175194347) (lf 130852622024764) (lf 16175194347) (lf 16175194347))) (node (node (lf 9961593097067773902854) (lf 3162467) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1515577) (lf 9298059816646293913624) (lf 1515577) (lf 1515577)) (node (lf 1007699) (lf 122608298491966) (lf 1007699) (lf 1007699)) (node (lf 66528306045013) (lf 1153029268558086192) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10330428896601853558792) (lf 13087473688) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 614467) (lf 13691617356) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 14966980668) (lf 7315726437) (lf 7315726437)) (lf 2056427)) (node (node (lf 1417381) (lf 13422362659) (lf 1417381) (lf 1417381)) (node (lf 15772262603) (lf 136353267253326) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052579048063176) (lf 1153014972490792972) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3252619))) (node (node (node (lf 11208302727) (lf 3473729) (lf 11208302727) (lf 11208302727)) (node (lf 12819193999) (lf 1144037463741677664) (lf 12819193999) (lf 12819193999)) (node (lf 974931) (lf 1099000913752653832) (lf 974931) (lf 974931)) (node (lf 62129856946281) (lf 140753058922600) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 149536802717704) (lf 3162479) (lf 149536802717704) (lf 149536802717704)) (node (lf 16845791403) (lf 9150593950447406153752) (lf 16845791403) (lf 16845791403)) (node (lf 8389369941) (lf 1062972118612672548) (lf 8389369941) (lf 8389369941)) (node (lf 16980549861) (lf 1098992670636671032) (lf 16980549861) (lf 16980549861))) (node (node (lf 7969822190145161576584) (lf 1135014318682636312) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 112713432342661) (lf 927853684967718988) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 1071984269629177960) (lf 15906676901) (lf 15906676901)) (lf 2089087)) (node (node (lf 15637733541) (lf 15033720928) (lf 15637733541) (lf 15637733541)) (node (lf 130305886871749) (lf 139654620758136) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943787) (lf 936845489046159374) (lf 16040943787) (lf 16040943787)) (lf 3457297))) (node (node (node (lf 110511187370117) (lf 3457353) (lf 110511187370117) (lf 110511187370117)) (node (lf 12953460909) (lf 9371657641756916432920) (lf 12953460909) (lf 12953460909)) (node (lf 2023647) (lf 1071979316256817164) (lf 2023647) (lf 2023647)) (node (lf 132507191877809) (lf 1062963872275464228) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1243006692703223812) (lf 3195253) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 17114341567) (lf 112160789856286) (lf 17114341567) (lf 17114341567)) (node (lf 141302345441489) (lf 116009885728810) (lf 141302345441489) (lf 141302345441489)) (node (lf 66528440295481) (lf 1099008059235991612) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10551960982613777399822) (lf 1080971123556745246) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13893181639) (lf 1135039059036438640) (lf 13893181639) (lf 13893181639)) (node (lf 16040911015) (lf 882793497022201864) (lf 16040911015) (lf 16040911015)) (lf 9408965512754617893054)) (node (node (lf 15637880969) (lf 17046986878) (lf 15637880969) (lf 15637880969)) (node (lf 100949364644899552838074382) (lf 9150512907644345892928) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057873069) (lf 1153018271562596372) (lf 132507057873069) (lf 132507057873069)) (lf 3244315))))))
set_option maxRecDepth 524288 in
private def p35625 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x408c3df8ff8a04736646cd902310421edc4249026a053174c8058fb50d89409e1d88fed1b2540967fe8da0a047021c04d8d912043069c10647bf810e026c6c881a70f7e20643dd882304191efe04382970136363c6c881a703990a5e04d8d8f1b22069c28a85170422208c41287bb0f7e206441e82970395407e412881b1f6140762e78daaa0271d0c6d4500fa03a36023dac7b50019026e1d88d932026366404d900d862e366a04dc09b1b42403404d8da10762364c130900f102e1edc416884904f6197480f8f46813740843db88170136406e8078d8e8137026c0df8b4703be369c1d88d9304ba198c6d5409b8762364c04d90210f6e205c81182f5038a070c0df81ab201e363c0e981d5131e008c29d829b2035408e1d885d90bbe36ac34b81df1b1e3ece0d285750399026e04b809b1f65408642482eb1b35407e0e281bf0bb218643a082ed1b3540761928daea0371cf41715019834a0a523dcc7b90019404e8098ff8a02f1fac80ac9071099404e80981db1b1e069415782ad1b5a35d435080e90531404e0ed8d8f03ea369c2b8883b0f7620643f75011868a1352807c1a5039a072c2ba80571b56098c6b850038ad6198c2cb4fb58e8218646d7865d0ce21a046d58da70e023ed21b7c04506820fac1b7861f02361b84801500d84b2363a805c443088a368c804c341200f0fac1b75005867615342228358a0070d041b78fc910cd40061ef84d49fff245c41c4ffd86260baa7fdc1470f971f2c3fe4ff98542365a7fbc5c30ad617cc28d88d5122e22fa7facd6b1f8a366a7f9c84d05d53fc61a0836e90db21b4480c8e31201235e2f9827b1fde235a7dbc5c9034e3eda7f7c919105d3fb618b82ea91bb1f2446e4feb922e205a7dbc08d079e3edc1094fe9879202a27f3c6711b5d206e3df881a9fcb20ac464c51b0f9223227f1c5c9041d3f8630b8fdf8baa3f762eb84d49fb73f641078d6b0b9208dc6d44fd9811a08327ebc8191fab246441143b183b20ec27e8cfd110713f4e07482929fa31edc42482ea9f8b0234175820d1f9621221d8c3b11b5a363c0d28fc51aea07c41548da71b2e15c4074829310763f3e3dd881903993f363448dae91ff3f2c3e84867868201342b2836a8a8f0d04026856506d90ec66c781a51f8a35d40f68d9903e2369c2a087010ae20ec422184451b460d04026856506da0e242cd8fcd11950ec66c781f11b4e15c40f68d990e0215043598fc51aea315c2a38da3068201342b283b10b2e166c32e838906da115425284a110ce0b1442087bb11fe1b1c3a08daf1b020cb43d948678cba363c6d385711b321c042a081a5061e36bc3d987411f9e1b1a1d8c1a5119623343db87bb102e1fa41d8800110cd151e0f88da70ae207b46cc87010a8206947e28d75006e151c32e8597119623343db87bb102e1fa41d88867801204122a3cfc51aea00dc0f88da70ae2151c0f68d990e0206947e6833b0a82219c46588fd06b2165c36383c90bde1d0430e8da88fdf06940e647c58f8a1fba7e7c8fd1f9b1edc40b81cc9f97245c4104fc78bb2186a7e2c1d903e20a9c1598d8f1b4e365c6d681a50ae21a840e682951f73206448c883a8bef35ac0b48d80852f002414b45479f72368c2b282331b52366c1188d6b044a36440e3808d0b923f146ba8fc71b2e0aa46d685471b5a1d0c6ba802f011a172462b8fcb0bee02a446d87d5915e1f527e5c34107920dac1b78fc9894611527e3c02f068202340d380e9042620843db87d10fce02a408283c908860dba7e2c5c9034e0a9c1598d971b5a1a8410988250f7e20f414a4fb9846235ac1128d91011a08cc6d485c9034e0f3c019821310421edc7dc4fc38fa621ae483886a9f8302340544fbf91b23ef6483880e9f77152c01a81bc9f731f4405448c38f7e230c28d4fb78bea208448b88d49f6b15ac2cb4fb39ad6034c6b846218942142230ec61d0a3e18827d8c1a700ae073a7d7c7db1f5b249c4004fab9dc23bdc1888f089f53014c1d84fa7867600e41ac8dad088a35d27d2c209040215642df4fa38b7e07c42a982409f43027c26a4f9f8d5615543724f9d833e3e6e16483369f33027426a4f97863a2434487885c9f2b13ac28185010eee134c2064f9391e221fa7c8c4eb087612842444f6f89d612ac3d0850a9a4313ac20c83bd081d347e2768f6e98ef348468f848898eb31d463b84889f1f176c32d4f8d85ce3e2e39f873d0a750ec62b881d087570ec423883aa9f130d04227856106dd176e2ee85db09a93e1e1e184d50bb610527c2c4b102b93e0e459859f923e226a2cec59f0a1e16727c0c91f11653dfe5e785ef17a53df61da83d29ef70f1420a4207835606b4103446388d2118c3b24f7989da0dfc1de8417081d3dde10b827d04e53dd639a8f73842e0b927b8c4eb083a3dbe1bf84129edb0dfc275841d081d3dae39d877a9ed313ac21185069ecf1cd43ad4f65877a0fb27b1c26305c93d863b28161900e22ec497415782c211d40ab4f5f8ad6173c31a4f5d8262063a7adc5550b7d3d6630086110a753d5e30186130a753d5624184731ea7020c1d64f518322062a7a7c48708e6020c08982cf02b93d36271848d09ae13e27a5c4d909f53d2626c83d29e8f36ac6d486611b253d16271849909f93d0e26c8f4189c613d624c84f49e7f026426a4f3d834e083a79dc1a30371) (ReplayFast.packedGroup 6 0x1c0c0a0881792261fee45d87fa8013026c6c681bb1b2e068c0da880b122e205c41c81cb00120a4a4c8cfff1015203e2a9861a837b068c14980050379083604d8d8d034608346c7825904ce09946c88dab1ae23ee4411420d841a364404d8d8d036a073c4058d71122e09ac7c4420d84c236ac2ba87ef1b5a205a0e6c043004506ee0e68d91036a202c48b8817203607346c8825d120a364c0e68d911b3606d44068919105e06ec6cc8fb51b420c5413d865d101e241c42682ed0e8236ac7a386630bb2369c2a98b4e839b026c6c681a31f9a06d44058917104226441068d8f012207327e6c09b1b1a068c6d585cf041e3ee64128907101e06d27dac09b1b1a068c16c8d91036a202c48b8821203a026c6c68d91036a202c48b81a304ce26446c74fa7a02a203a482c09b1b1a068c4828d911f4e363c6d689909f4f24146c8809b1b1a068c0f28da70a8a09447dc8daa9b5b245c40581b4920b06d44058917102e2412411c5cf042106d604d8d8d034606d20e7c0570346208c0e7850f0a2a06dc10982109047068c40b8819122e24644058823036e144410841b5836e3e940da854b1b5a3ed46d44f9588e211cc7ca484f91c6213a108c091042135ae3f688e31021315e25785bd0e392416122901a8377026c6c68fef037636a404d8d8d054a36b42a781a3037a203c483884d201a366a437c1a31fc5084e7e5880a837706ec482809b1b1a068c2ea82df0e6a364415182a51aea36b401a854f037a202c4098917115e20844378fdb1b5619d462b82351ad6084c1064c57813636346d6854f0c3218742ae83c91f4e368a0ddc9050136363462b8c5903760f2480083e31b4635ac2a8803904263f327e7c8af10dd3f3604d8d8d034602a47e787d2842702340448d91049235c20ddc905037608a411a82e51b2235ac811809b1b1a00c40d18825120e203c15290188377084c2ec8905013636340d18245049609246c78dab1ae215d402b8fcd0c3614f42ae8da3007206ec0e78fdd9fd6202a109c213004a364448282e51fba202c48b88212047026c6c681a304aa407680e820e9fbb24147ee81fb1b4d40666d6854f03793fbe01a82a31ae93f7604d87751b19084e04d8d8d042636444828fdd1ad600c4043809b1b1a068c0fd8da7041a15147f74fdd98ae316479f42139b22084c05a8d6a8427026c6c68905034600c40468fdd0c3a1a1433a8da71b5615141094fdd813636340188d9b120a315c62c87412032408c7ee861aa047026c6c681a30a7a06f4803c80f120e401a80cc08d0136363401881a30cea18142fd8dab2032084e2e78fef04250f8e1f184d4a033026c6c68c5718b215442a28da31b4e4004342861aa0270f8426a500f8ae2166a806c74305e13fde32f8ff6a0170e0c0115007909a0bc27fcc33b088a0d5a7fac1a3012208347f7c8251f9f241c40781bc9f73173c7dc820e9f8b02444674fb9904a241c40781b6920b24140f48fcf1b223ee4405891710423f140488d7104d236ac7edc5cf1e793f3e6d38d93120a097412c8dab1b42198c6cd8fb9062620347f7827a9f8b026c4678d8c920b241448b880b1f73026c6c68fa5054a36b27dac55b013636340128039006a00c46d18d751ad60d0422790069f4b068c2a781b6920b0a8c4828d9a9f1336ac2ba85cf2025241604d8d8d0346364c6ba8035036a203c483884d1b1e26444828d90969f085c30c49919042205c107820d0a2a001c0e7490585b24092467c1a30419214e32e8616907700c43e4c1a303691efe0188775834615140de43b180963e220e6c2691ae1026e0df8d9b013636443ba85c91b52157c2e78dab0b82146428881cd03be369c0ed8d990762364c18b8fe70c3236bc3a0875505da36b442987010d861eee3e489048eeb1dd46cd47218cca09ea38cc71908e61c823dbc907119d1dd60e283b11b2607340ed8d99062e077c6d3809b1b22069c10788210f6e20b4424827b05da197433186650e8236ac6d485d30c310a5e17d82e0839b07341508d8f039a07d46d38571013636440d38d97052e3f3c41142979b1e07340fa8da70ae2026c6c881a7041e083428c80070016073c7dc8298839b026c6c78d91034e0a5c3ba8d97039a20643dd88231076406428c820e8eeb0a5c04d8d8f1b22069c0e688190f76208c7ed809b1b22069c6c783b1052e36643ba8da1039a20643dd8823102e1edc46588491b260c5410485590552366c6d6820f1fc60bb428885c11f6a36a23bac3b11b32364c80682970136363c6c88d9b055236b43ba8da90b921d0c7fc90128eeb31640d583b1041215643df85770ba619bc0df86190eea186c4c88b4f0ead1dd626987310eea14ec32d834304d6103a5a7c2090aee1dcc3cc865b04d63de47d24991837e0ec410487bf0ab2174c2bb81ab13220a7429d47bf837e0a5c1d882090ab236643df809b1b1e36440d38d9318ae36ac2e78fc520261edc416827b201e3d1c0e182a7055235d46d68ff5201602d45a783eb08ad404e0d388171042073c00382109f8b0ec48068d92852f06fc0e18d9b0a2a026c6c881a7041e0ec46cc82090ab2363c2ba8dab0a2e1454287809b1b22069c41187bb1032072c00382971b2e0a9c1548d751f8a36b27fcc7b710920bca7e2c3b11b260c5c04d8d91034e3f141078d6b10421edc42488cb11fa0bb481490128f7f)) (q (ReplayFast.packedGroup 6 0x103a208c4ed08211036276840c882713b4209441589da10523bfc4ef0efd1dde27787768ef713bc3bd418989e206220c5c4f103150636278818c8ef313bc3bc477d89de1df286fc4a921bd42be39790aea0a71bd48294f6989523da27aec4f11eb9056601190150256056287ac011019d43ce07c816aa1e3028c070418f89e2063a22ac4a50876046c22a50ef86920e42876c5ef1e5143ae0bd84c507f11b6e1da83d088ab1b6c22a50e9893213d6271814720ca13d27fdc4991ff63d32859c3bd07e13fee7fd88bc8c0b1e5436a90b30eae181439850e7a1161c1a872c43b0d66046c22a45fb8c0a17ec3ac50e38d66417284bc43b0236425a2fdc5fb2111181630286df0eb9438603483470751437e27584230a11222e45d888aa1bb2284491506989d641a27c0c3731efa0e447c08884a1b71bc43c48d90969f1bc4169871b0e3e1b2c5a74d9189de1cec6c8487f91e2119443f839489f3138c27c50d9923a1d2286bc147102e1c2286ac41907d9434e274812302f91cc639987310a7521f6487887ca1a3419409f503d8f061cbc81e450b89d61e6c2854925924e139c4928764a07b13bc81e483d920e20f26cbcd9708ba116c7b050cf85a61c62866c5e50eb1430625390c0a197028c1eb4449886a11220cbc4f1095a065c285462189d21882864c5d32111431e1a48f16a18b223c3ed50c38cda243448788eca15b129485647c3801a22bc3e150b58e6a42d2833c4e920cd4306370904aa17f048c0a150b5861242d285ecf930ff1228645d88a090cb03843f1c8650fc51f7609f87f70fb9223e493888e82931cd436a8756827f052422e813e8ffb1ff427283fb10ca225a85dc79b2105160e27581970b0542e681688e8a16b13bc85a50b78fee2172856c43b2159083621d820ca16b1e0c324877a91df23c447750b38de6168438b50b18dbe1d6a857c4ef0f021bc43bc50ad8da61152855c7952051426e20f8d1e904313a4410491da13624727b0c4e71ec1428624f90a0a0bf4254383501b89ce406a08ec11d20bd42a63ce82870661429e1de84d4a14b0ecc26a50a38c921eca817c4e309b61c94817489b89be226a850c143213f205c383509d87c602d284dc91f1215226e39286e9086a124435e889aa0d741ac3814f619ec205f283fc4ef0f0e41fa84cc4350d7a112a84bc6e108a918860be86210639226e225889b1142247c45d890b1252248c38187630cbe1d1284ac59f121535d6271849709b635d27e4c43b1f91424e181832ea12310d41a48446a11f242c383464f8c9e4222846c2b102d9422e8168908914b249c452846aa1131bd437b853aa10f40cc18e5085887604542538454a10713ac21484a90a0d218e4328862a10324b444ac8f1112941fe3978778a0fb01cc0a3507b8dc21d5a817c765205e13e283cc79f0a1541de278830b031541d63c2850aa0e7126c2ca8708a0e310fc26a504b8876412a837c073001141b679f8022a0d711941ca5069884e141a822c467028122e6039814089ef125427b480190b2218449388bb100222e4822817ca0cf13d409188bd02fa20264328808a0cb22d43fbc90f0fed418e2f78f36a0c31bcc377853aa0bf043c0114821904205f282ec7350ead416e42c8861124e22ec40088b902fa12ec27c505789e2415a82cc7f3204e050a7a8c4f1025a0c1c7a85057860e062a82ac4f10b070c1c2c1430589de0c140c55037a06e200239bc7390e6e14ea829c43f0e6e1ac2828c4ef0e760c2c3bf504f88761152228c43b08a1413645d88b8a097045422a504989de0c34324877c969f16ac5a75047814605c2822c45d09f1410e32786550a7541060398390a07f1b2c36c853aa07b19243bb503b8c76190429d50398966056a6cbc4e71b2d40de49388b09b2f13e44588927100224946cb501989ce406281ac19d02d9368624984351b4140ce45c88bb10c1369e6d3889aa06304ac09780228f4b13ac25587a4a05f22c4816c927124940ae39a90298c161d62813c0f902d940964588f4ca047044c0b6501d822a05b23d2c19f0f49406e3b28925124e216418c501989b617dc6d6891d08b6247c45984f8a02b04440848022919f13ac467500d89d6142a7f7c37f075d3f366b887489f73247c48e47a58f4a142a7dac3971f13226c7c0c91f10f52276487889c9e8f10d4246844b1f063d326d6c4e70e4a17dc3b2891d1b4f247c4944da18896366e0a18d999136247c3fa4d9782fa11a43b24d9186121de26c7c73b0de213bc3c682ff0ef1233e25588ce9b1b04b40ad4d758e9213e46b8cf8112392d3e37884ef0b4214ec39c863b0eed241636486d10a75201e45d8806919f1e5c2854839917222ec489482186321886400892710b117de39287488b0704b40c5458189d618820dcc0390371083e2518452841b0d6c22941b58582127c0a340ed8b0616042444009920a364c0dd8d97013636340d180091b1e06d44058917104220e40768299001603a446785f71ae903b64828d93013636340768da7036a203448c882f1016245c41080091b1e08346d081a30a32083c6c8825d1b56198c13d83131b3517de6c8825b1ae2034c2fb40ed8012363c07681e91b311a8e10d853a81db08346d089051b26366c18985870376365c04d8d8d034606d4405880d122e246441c8841052a3f4c14982c3058a1a8c35080ed093e) (q (ReplayFast.packedGroup 6 0x1c1a90dc73b0efd48668e28170a42f0dfc206521589860f5a909c5ef234f469c1e8521180ee04bc8f5520f8c8e1dda906c04706d1482e243815aa41315841b65207896616e416b871ea40b135c24683492235480e2dc90cea4030db42ae83f0a3ff063c8fec0c1018e008a8fdc0b723f3106c1de9124a3270dcc8c94f6588363d923f4c127058603fc3f48840a3ef1bc43bb51f580d20afc0ab51f388e212140ae51f18b6614ea898c87d115244c28f7c0ad02e147b61de8414a3d712cc16b815ca3d30ad47cf82bca3c7478c22451e7912a22da8f2c46707f1478e1a383ac82b304bc0ac51e18b0e1c0a8efc62d23bb0ff41fd846723b713140bd51d986fe10ba8ebc5870cd947562e9861aa3a7017c10151d1868e1acc22851cf890610528a5c07322954736269875a8ffb048c05e87fd02853ed61a484dd1f6a11228e5d05f089547263118762a38f1acc22551c5808e0daa8e1c447238343743a250f3814643ca8dfc3bd0c9610328dec3f721021d8a8ddc11b02d946e609180bd028246de3fb9152a36b03240c451b3890e062a8a1c41f228546c621484a90a1146be1b980bd235e454a7e9cfd3089546be43e8394a35b21f41c851ab88ea415a822c397072a111482251a987ae469e26187448f83213c3e0514f893a1acc22b8347072e453c1c851a588ce051a8d1c0a32343046c0b8519f808202128cec0a50f69466e05b818e906b1f0c41a51998b7a16cc1b5519780b602128bdc7250dd245ea8cac123232702f44785191861a463e39d8778a31b110c1a491331e31462e3bc877705ea188c0c083fb2313225440251878e6a13528c2c73523071d643ab84d50ab6175c30d51818e4a1d8a8bfc4690e0d45f62de8718a2f718b43b1517989061c7a8bbc2d10e3d45d62b0875ca2e7130c3b15171898e1d928b7c22105c945b679f80b4a2d7128484b51698942141a8b3c3c30c7a10328b2c09705c1458e44a83faa25f1ba4392846b0ffe24ac4908913225d4586392915f8dd21d8a8aec1610ec9456e01e8084a2b30dc44525157812a05c28aac5290dc93e261cb8f89088d454e401889311e145462f58744a29f119c3808146a29b00ec05a80170109452e24c8595072e0e5423384650282111438151498bca19a28a3c6e90ec9102e2ed840b078d451605b913ea2870dfc20751418946425a89fc307031d44f61a49122a2771ba48175139a08e036289bc37307f1211642282c4a26b21d4466513380820da2898c6bd20d71654835512f8ec61c0c3a286230b0e179434b512d89561e84283512b89561e5c283512981f205c2893cff10aba15843ad51258c961042891c4d70d7a3e0e7a68f83088d44867d6817aa23f0d2422483d1223b222444f511b8892167c45984f8a233046c37251178262008a88ac6e922271c943b251118bde19a2887c30d215d443623a8188924f12bc2de89270759442e2c3871ca21315841b55107877a1032847c4930d7a137c2258da10b3e11a4847510589561422881c3b507f1440626283f8a1ff135c35e84f91f06112a87ec13101ed43ee22b8867057943ae7de87c8a0b71f0c43b4fe38aae0daa7ecc5bb07553f4e6cc81409f0f3e1c3814fbb8f6a1f9a7a5c1470fee3d2a7c3c465071d3d2e45a84fc9e8f1cbc3bb4b4f876a0fda493c4830e39247e31683f69233155c1b34917838a070c7f8490f86fe0e9a486c6b30e89241e01e804108a523ee030848891f31acc2f2874491ef0f441fb888f110523c627290ea91cf138c7a548e389662d3a46fc4e320b52006271880086df08dc1b748d389ae3d1a463c4ed1f0d06e62a881b88423069410841a983523f4a462c1a71fb123060d38fe29177068c7dd417f89d205fa0e5c1a5039513f627184fc852b06a414a429983520a62149c1a9052508560d3821486ab0cec1aa435786760d5a1acc33b06b106de0d181b687f313941fc444b886a112a223c435088d13ee27184fa8ecb139c3b2418389d2060a0bdc4e902f5060627481808ecf139c3b3476389ce1d8a3b5c4e70ed50ffe27283fe87fb13941fe43f789ca0fda1fdc4e507f51ffe45d87fe8fc322ec3f04881917622023dec9070f791fae48387ea9087241c4214875923221d23dcc9190f7121a648c88689097246442547e992321fa2406c9191019222647888888fbf23c43ef46a5921e1a92235c90f08d503be48780ee9153243c4864873923e21ca442c91f1109215e49388a88993249c26447c790ae1f1a45fc85711cd22be42b88d290e3215c438437d915e0df23ecc8af0fb11f3e45787ce908b238c42247ed91c61fb2453c917114d1ed648b87b4915b245c46f46a591f21a92455c8fb0d4922a647b86a48a37231428d48a7917e146a43bc8c70a3521d6460851a899322ac2644873915a1322235c8a708d51ffe454846a86fb21d41be47e590e60df23e3c87706f9059e3ff816681df1f94077400d8f8e00323e0c7c100191ef63de800ca1f315c40e8c1a503a113de27184f682fb13a40be50f7832204b40c5476989ce1da2107c43b041d41d62779074a0f313ac83c5005806e4012411c1a710453dae2778f6a9ef713b47bd436786820d9a1b6c34106d91ac621f86b081ef110407b450d89d61432284c4eb0a11141e275850688af10ec22b44538876114a1e3c345078d0da61a0836886d70d041b5440f89da) (ReplayFast.packedGroup 6 0x2d0c28d924e8bcf488c175451b82462cec7a288b11692135c16a8435117a1f8c45a87f711663ee42cf8885205a223c7d684e30bce1b9c452833d169626245a68b3d0e4a01cc8c983750ec63fec0a08b410c4a03f407d851b0f82111c3a28b3f068e179433083bd21e20fca28dc6b90d82211428d45e78246135c7a288bd0fc622d43fb887d11663ee42cf85e716962cf439280731ff617ac3a482eb109a210c16245e782462d745c389b5136201cc0a080f901fa03ec2f58447069a44e40b880b90176028c3e180e110a20bac3a687490bce1994393839506ea21da2f5c6b3221641121bcc65d1676363c5c18b7724ae26ac4d389a513522d6426f8f45024601cc45888b3116a3fec7d6888f110a3ee43fb82bf2326050417f873b05ca2dbc07c80fd01f6196414182230efe120c37b9089038a0af43598f5b0f82080c5b2825b23d9003659d83790bd62a2c5a28a81059212bc5a48b430712493c7a690c9117a1f8c45a88a91166167c26b843509c6048c3e3844b088e03e407e80fb067626245a686e90e0e1c0c006846a8f8f048c7a688b50fee1acc82e832d064a262c4c7873505ca3d9c17182210536492c237846d057a05c40e1909c8bd72d145458379095e0e243e3924d15122a445498a8f1e9a1af439285eaa49b2a2c1bc8b3b0f8e064c257924c8bd717ac459524d96763d1445888b3116a40b47dc88a91686135c5a4925115ee493435e8b728f8f2a045a18b3b095e1f1c927925182463d344598fb9110a22c47d684d707122d2c4c4898d0d7a448c87f9251006e03ec0bd87c124aa2cfa3e3c73b08e60bfc3bf8f4d1162223c92b862308de11b426a83b30cb22dbc05e83fa86f32d1459d837921920b2454587c7150149663748706a4a701ec04080228f8f1f1c59d5247838a080a8bec5a90b6a14ea3e3c4e307123d1445888b3116a22f42cf88a90fc62d0c21a84d7248e112c22380f901fa03ec19d834722fa26249278b4d02461b545a486e9114a1c0c383800d8b1204f489c80b9017a02ec3e3800ca2fb3d1445a88a91162138c32e917d249e2d245a681230dd20af44528703038a1cd47b383710b0e0bec0b883a705ca0fa47e352478d66417421a8f450d6645f445a87f71162138c19683251316263c9278b49169a048c37488a50e6a3d9c17282e306e21764110829d0536491c925c0f9022e0a9c0a0802300d249260e98200a48f0af40b881c3038a02d4011853b07d201ec2d483aea2fb1e648be50c99316263c17f92430e5e1e1c3ac855b20fe43243bd52438f0e1cbc3ab523f854a0b8a8f1c55b0ba614ea1bccb4316960de454051db8e760b8a5b9c7250dd21d14381865f0ec52dc617a923a8fcb02f48ed83fa86f32d1459d924f1e9a22cc7dc859f110a22c47d687e509be2cec54582c90712048c5b88379088e112c19d803701f626243e08b3f24aa494a1bcc1231e9a22f43f188b50fee22c44478fad0cba1acc35e86b90d82491c5b98379028203e422282bd038607148f1861d16ca245c2f78f18a3c7478c0fb8daf247e36928f1d24924850de67a688b11f5a223c92381231166167c26f91e30b0e0de25b9c6b31e9a22d43fb81431dc23b5c07c84450e860af476d8ee5038607141f28ff096e3492c26f8f4d1166167c22580fb088e00dc19d838911623eb45b981231f72221492980b7017a16f438f86f113622dc43e08f7916d1492e359917c8fcb2d1459d8a8b1e9a22c445988bd1f5a1f8c3f2924b249e137c2cf844b027204f407d80f9088e00dc19d8fb9110a26243e08b3f2272495605b80bd1ef22d02921d243074d1f062f7874d0e8a131c261817b07ae0bac04480bb0f81492e59d924b24aa493a92bc19315e9495626f8f4d1166167c2238347116a1fdc45488b1111e3eb4091814700d22d2438587070b0e11941d6919506fe2d02929c17b24a3131c2f5524b9e9a22d43fb88b1111e3eb44598b3b07121e342de924b16e64932927c19315d149360c98af8a497137c2cf8447068e0e240918b73028e01a41d6837106fe46545b847e59e9a22c481684e3086a2cec54582c90d661af435c86c10fca2d244c4898d058a1e342de819310822d3438e8ae90e4a1b9c09188a50ec615cc312887486f33d344588fad111e491c45b88ef1166167c44284df00d201bc09e8449068e0ea41bc8b650bde48e43364379935226941c483c9082e0d545b78fcf017a46541bc817b10ee131431383faa487105c0b8924316dd49267f881710146036405b80bd1ef22dba8f1c069027a478a923c37106fe46545b7524584460b92921c0a3248302f406c523f87ce05c291ec0bd02f51f9636086b90d7a1acc7a684e3086a2d2445a87f7116240b41c4878d0b7a1c743738b4d131226343928763032618b4312862915d221d40918147114a01ac3f2523b85060cc25b9c7250bd73ee42cf84df088e112c3a48745006e0bac2f785eb109a21ac1aa4a8b95162a2424c8b729517124c2468a8aa473035c06a91db07ad48de43888149bff3afc2228dfe8ca716e438c464d8ca6193429d52358aba0daa919c0c3031148c605e9136a45f111c88e83daa45b02d400780cea45713747be911d088d222e445892ea12b111c84a8702a4531ffc4895227868e0fca8f2d1e502f548961c380cb1a41488e461884ca44315841b3521f8b7610a41d7521d9152)))) (q (q (ReplayFast.packedGroup 6 0x213c66b84ef09d609dc11d8cd304f60bb432e87410f5e3392669c4ef09d60c5c6698ce50e2a1a043d84cdf8aea0742419c1bf042e333c634934119be08d49a280b3195e05a4419832b19c920ce1878cd119ae0af42ad934919b20cc47fe87551092213c7e588331fb609ec670934b8cba4c829a4c32519c94d160df8c6919be4d140df8cdf09de13ac2788caf19ca068416987ad268f18343d85345846a02cc27684eb09e2082c65781a1010610ac66e5343812a033a9a0c5e504fa08ea99fc24d04aa094c6658ce1190e3ec499ecfd710454cee1c4842aa1f3015c87c5339812a4cd27eac8191faa2302646c0d519194cde457881ea66b016c067533384260852998c4ad20194cbe259871ea65b00ac79d532b8a964c9c7df85f4a65315ac2a292ad264f00c479d5325873a219a287c50f0a2a17d2991c19b02e54c862e986168da7129436984508c87190c1c2840c86cb0ef420d860706ca0fb298fc0c301414c761d0855700820db298dc19d236148be247922ea63312549655317892a13f27fbc53f1fed40de22c846709f240dc0be5315816605c2989c62d26221d8c22d846509f2479c1fb5311925a24bc44a904d07ee116427c530f8b661c72986c0410aae0e841b5530b8bb2157c116861aa6130454229530791de22da982c3890b7d4c0e0d7930183620b828bac55d22e948ee164923aa5ff1cbc3ac4a2d94b2165451652fd87d210ba97bd2f705d94bee16492f985120cc297bc84d1f7a3cea97ac7e311791f1e24687c6a5e7106428352f180ee008a977c4a120194bb63af927115454bae1d381ff07514ba60c9816ea5cf0fec25b84f8a5cb16ec1b152e389b213e2970c0c90186008a96fc0d51bb94b7605b811f03114b6e21592d98d36101c34a5135a26a166296bc26f03aa3e2a96ac1ad03560812026c049009a114a969c2f50c463daa968c02921a60604260816502c601442358105067a3eea967d0890a7619543bb52cd9f963cf2965c4db09f14b264028895100613a496450bd893e16540398147217a0e5a964c0bd06e611ac25e83f8a58f19647b552c5893e050a8e8c4e123a14b0e26183f6a3a31c942f784a1076a45ec49488851f720f448e88744a5830ed431683d711161d8a95fcd9f257b03546f352bb842e08ea95cc7250e0e422c3b152b7878a008a95ac485031d0836251820ca567175c1e352b181ee008a957c043008e114a327c7790c9e1dea02ac4bd076a0edc452887700aa0df2956c599115e2052955c475090a0eb2954c5451e763f740e852a78ac20eb2952c79d20514a8e0c9816ca54348dc1aa529f8262062a94ec407085d4a6e1da83faa53318343ac5297842e0b8290fc4a9243d4a56269877aa22f04cc88b491f876a0dcc48f52938922126c55d43058f260c1282fc2890c390c168068475060926a635e905f088d060e4d48182a45f13741a4922ea3730dcc8dc47398e721dfa948cfbd0fa54a3e3748be0a51b18341214ad5892e2b52945c60d04754a260258ff0a37301cc8dc5287897213e256ac491093e2b52942c4dd08954a06940840ea507135c2254c3995b2126461c528184d6103293fc88507ad49f620b83eea4f7069c0dc5279836e3e9e7d382f2a4ef182c30680b4a497492c27c525f8dd2497a93ac3490891437686e85f6a1cf1c948738764a4e71ba45e648398e0e20e427c52718dd22a9a937c6e917a949b635e91caa4d7127c45487f70e1211a40a1522b869248aa934c0912041499e210850ca4cb0bec7b95263842e0b9a930c2890485497e24886bd09be472a92ec4270a19496e254900c86c70dfc20f83ae82330d8c08c820ea4af104c2388506a02340441d3525591ba17d2928c60b1ec949363118694a497249445847c7a06e1f1a921c6bd0e0d488e25785b7074d00460088084a23f123c88f484190d221028f6c54d20b5452e0668414a26317bc1eb400d9676067c006510b8842192c34c49a9a3120ff2006c00d1676442c4d450f18f3a1cd4878510b8e6a2d1c3ce90f1a0ba0bec17182a51349427620d8410a0ff0bec171501180823fc23c3d2430f0e1cbc3ac855b09de0bfc7b582e520fe174c0d7847920224222545c069075526a65408b451676493c84e89a9151600345a18b4b0246135c21a84e31e9a22c445988b5205a2d247dc88a90d7a448c5a686e90e4a1d8c2fb88a50e0615cc1758543071643262cc87b71099427659d800d168e2e1e3c882ff170719247b549a9801a26a25bbc8bd0fc6037a4dac2cd066126c63d182cd134926a65a38b3b0f460b5459d89a5850a214617d8330908b0fa40b848439b1e2cea3e3c4d709f11f06323840c801b2cec0cf800c8e2305843b4400d801a2d12162c5a70e61003659d82c5001a2a042f58b431e9a22d45a488a910fa1fdc8a58b3c8bd71e640a444b58b661c62162cb45058a2a021bcc5870cd50b165a18b3b249e2cec17d8b3b151600341bc84b5167a01cc7a688b50fee048c0a080f91ff622c44478fad23260b5445e87e3168248ec4c7898b1676003425a86fb0cba0cb438882b9057a0b140e281c310820db42f5884b08662cfc17583491dd917ae238846f08da0ef489c84d5016e0b7c7c584150afe09b228dc487031d0de61bc8a81001a2a2c5a18f4d116a22a443e87f70a36452c5ad451b967a01cc8984379801a2a2c54083791676) (ReplayFast.packedGroup 6 0x3fa648cca31e75323e6488c93062e323a653c25f05cd1eee3dd88149933326479d4ca58e3a1ec2635c16f061e31aa64acc951aa5328e3e78812993713343ad868e9933202c7ff82988d1f11fc27784eb08de1eb43d7868f0e39325669d83111a9932362668f72991321247e588c0990f0ed43929312904f209c79e4c818a56075c0114c7f80be016c1384c6398c6353263ec0ab004531ee10d823a98f302f46424c779046084c79d4c758a923eda629c5c90429313e09190d693230a4c4c88f3a8ad30a8417142758b8617d2002c005014615a413f8275188b06fc11c4827904e213c17542758ad209fc002821904ea06fc1648c4519a2347499f883a988b314c6228c4e98a713b427880d3192a035c067805b18a5311612f83251889313e1978caf04be0964130883b190a32c46398cc4988b034c64f427585ea08642b4827f000a06fc1648c4504ea33440698c86988b13b4278825b266a080213ac0051076203441788130faa00c42b4827f05924bec0df80a324c20c3c13a825d188a313c0698c750d0e349263ac08909da13ac6928fe9085d313e6478c99193a198c13d4c4583d6313c64780d71889313e06980d1189d09d61018cd304e931ce7ee92cc98e30c4465d4c6f83aa080a2b4c005014615a4635cc5b02e1318e69d83171a5d317627784eb0eaa1eba62dc4eb09e2314608981a08ad300141d0c0a302dd0bb665e8cb9062e32ea082c05319bd00960488214800b0bb40df8c6f04ee0014012802b0f92202c4068feb1f9620bc2b48105048631fc66983a118f904160df82ed18de0014012802b0f92202c7f58fcb101a20bc2b4822f012e0412626c05303a1311e26684ef09d61ebc3d886d50eb5041627684f101aa0414067826304b6013c0e58cf2820b13bc27584f1193a324c6428c97020a09ec18783170342327c64882d30cfa1ec22b4c277034608ec11c8c47189a3144669856901aa32647d48c888ad309ac2b4865d0ce609ec6a883131a7d15a627884ed012a033c02785d309de13ac32d856903a231646764c5199e6014c0e885151e79313627684f1199e313406a8c9c989b13b427785d30afe196c33980d5192d311e6898cd31a1a3ea46748269191900960028c6f04ee0bb40df8217047608e40128d1318ba310c64e81cf19e607ac6af8545036e311c4054c4389da13c499c402589da13c46698c431a1a316c01293391931009666981cf19de00944168c479f963f12621c545036e202c4068fcb105e310c6268c51188e3f146224c4789d6311c32e800918b30fa494e4c4784f60c4c1358c52988715140db880d105e13b42788025188e4ce46214c4789da13ac1f48673085d310e6848c97039e33b2012c5d309da13bc2bf865b0cba19cc012827a87430e8412e8c6a874315c40e8805704c6318a082c65d09da13bc2ef825d0cb6098c2b48577020a199464d8c6919e104166778c691931001610b8004804b34fc187831709d613c46618d3702a60682002c2ed18de310c13b81bf047600144058feb1f96009408283a109da13c462380d5192e0254067804f00ca337c676447d8b9e08521d0c06909da11f4275846f07520eb41f48683085d04161d0838918ce04121d0c3a1188f13b427583e908550e8627684f11a1231642e78823042a325c0439334820b3f6c6268d0d074a3422012c005008e0fac2ae900906d60e240128c67020900163e48005036d04162ae804707d60dac1d085cf2012202c4088fcb0fda085400181050236311a012c38918ce0e842e7802b004a084c3e44c678a8a198c2b592ad036d00961c4802b0f92204440a87ed115e00942a28c658cc6317e2b58598804b00941d0cd0d07363422012c443004a046c655839b1951041602383eb20120dac2218025189a0e846864025842a002c08240058a9e15142a885130a2214f40128003000a00ac01a8c65042a209441e8c5f194e355c15582991a65317e1f5836b188e0ec46b0930d18bd311e62383a1195531966828ca31a2e0fac2279288988731bc13b82ed037e090c6398c650cba4a3463388311f7a1f2462181b698cf13bc27584f104f6320c18783170f5a31c463382d30341319663281b710263f3c27684eb18f610c421783e507120f2463c803906a9319627784eb0a8a153c63e8c8119061c3c3aa87a89887153c640854518fa154463c802b006a310c66c8c6498df11f423f848108de33846378ca5044e091c63a4c6f99c20bb40df8c6f1a3a349c11d8cf918ee202c7f58fcb268234a4133826b19d6073c64753418b9e208c10a8c8f000e099466f8cea9a4f338468e8c6f05da08bc693854b036e4cfe4058feb04be09641308c8f19d634a4966c05719bd34ae02f802299c3133417a8f72994b0bb40df827d18de08ec67c8c7710163fac7e58fdb1a523cf48108515000e02440e88c8f04d233aa63bc1a308fa11fc240846f03721f247d28c77006a34ac1f583b119493366227931c99af3f2c7ed4c6980ae0742419c5c9259a202a176c1bf18d2085c41982ed19c24cfc66982770475334e2bb84ed09de174c337865a85db0bb413f8cd319b24d246574cd38c4613b427882f519a50bb61768cd7267f09f46684cd78c4613b4278827719a709cc1378ccf812a332e03280ce85db333c66582ed19a1332e126933f0aea332a176cccf0b9e3cf47e5882d104e)) (q (ReplayFast.packedGroup 6 0xb9426a829d0146025c1d985e1078e3d241a3845708a61b8c239864d8c9a486a41acbc709c2125c27c88bd0fc610e41a9938d106a4e3e9a88a8c906b10e419d8c830e821bec07d89e5168e06fc69f82bd23d2156c657926100d2028c07080d904f602ec05c8834a71b125c27c88b1205a1d0437d87a915422dc65ed86e916e24dea9c1d38317b1482e17f873b05ca066c08982cb24160cbc125921aa717219c22b5383a70e4e0a9c4c1ab05694e1e0cd9022a7074e0c58353858102070c100538395421e1c5ed8bcf0dd23d0c458902d26f60bd439a82e5042e2d1a9c0d293008a00ec105537f81f204f489c537d893e051c38480690b0e08229bdcc710ec94de685f90651e814dde1c680e0a69348349a48368a6eb1acc35e911b15393fbe254841d1fdd4d5e9a884eb0f0a4d5a43ac87511c14dce1da80bd02f64dc68c483f8a187430c3845369a6d23b32714d3591c514d867d6902d26c1498e39a9262a6df048c16082f7124a4454495892f0fee201c9b6c1b501aa0602410c2f71042131c80d536b81aa0c72967c7850e5e1d643ab86030c261b349674e319da238c42828ec6a6d338bc2828ec2a6cf3c9c70484451e254d5e184918508f2463a71ad3571c694d6e9ad8e3ca6cb23a4475902d110a1d9490ac4b92429249637482f7063a188442c84c712494d8e18e862110b612ec262927ea6c30bdc9afd147098e434a9aeceb70a0a3aca9adcf010a0a3bca9acceaf0a0a3ac29abcee50a0a3b723edc0dd0fb64d567d6902d02fe131c8a35353894234ba700c49f05821c22627c49f189d37162828edd1b8a1d5462d81691dbe3b642228e00923b24743a2535186121cec7b9534f8dd22e629a6c0af2693045c0b95345815605ba9a0c343087a122299fccc5094e4424825415988ea056299cc29b025603da905c47324154cc60978066a63f157c30d5313878a0282984c3af07524bf62ab8ff0a1470c246c890a3243521ce21a84dd10e51c16382845b0e153ed62ca8fb4a5e3192c90b52c38dd24ae6316876921024a6a647c491191d4ade0628f7aa55b25a44b680229307260c4c28022a527088410b80b4a51b0c1c0c641cd82da04340e6816e9b5b1ba417b8dac9a373ee444286bd190603e468d4d1f8c96347a93bc16d02de010c8f852238952107428451f78bde2bca4d4c4e1069226a28f8c7351eea0b948e0c221016944f6359911aa24711c4284511b8942435e08d904ea1ab137493a508d826603c401150678dd24ae2829c49522793ed62478fb491c71e24471436f8aba0dba65ac5d9196932be1648cae990306b46404c398a8a06da42bcad5187110e6246912281df10e40774437886e215a455c43711551a9621b86a486fb0cf41be444f8ac2113a81dc3c5263d06e624f92928347068c0dc500989ce226a7f4c48d09ae446a7dbc4a108a53ea60ce9330860b06641824f538e6a41ea790c29d20a53c7e31692c30ecd363639282f71b2d35ae2098411070e4ada6b2c19102d9358627b8d5f916e23bc3364d5d851e1e441984d578dee1bd439b903b0ef5354e1b983f68817135404ec09d081535460c88d8c91ef0ed447b4d3f857a0ad435586e49a6f13c48c34d33868234be08d84529a530ed489b4d2785f60cba68ecd13135d346e270874509860f5c05181729a2f12942284d13932e17bc4d14d0d85960cba684c9291a0b3ee43a24cf986820d1486a4cf589421142679c99b136e18b44d14cf186823312647c6bd191d33be2768cd099db044c0b94ceb9e3e3b043308f20928f256c2ca8946945b28b452b4ce986820d0c25883ac99cb1d94670c46902f93366147833699a712c41a083430b763d4a668c345087a461a667c4b707f533162539308997f1cbc2778cbd868a10f426a4cbb86820d0c9114cb9894a114a3e3c7c702f932d6114861a995f06fc144820a995728241a48a0e94ab291c51d834914a932a616092c4994b3e2c1714c9d837e0ada64dc78923ed323e26f91c10895243e20f890e990b085c11d82a905c1113e227836c8e9b169c8f847478e8e12e43a64c83892e43fa638c4b9098e419a635c80912621d9a62ec19b0019316e023855d201118fe322863f0a75311e31680bd1939310e03480e08d1f13b42758d5d1aca4bf464144cd85da001459d42ed861e32d426682ed1992310c65a84cd18b6311c66482ed061e326c3478ca503ca091c1298c8498b731c465e4c47996a133466482ed061e07c46238c9b194a1a3a623ccb5099a0bb4664830f18870a1462344cd98b6133400e8cb51886001427684f1019e323c62e80bd12c9316e65a8c4318d60c3c27684eb090213c423781a118b602b40ae8083085632a2266c4cd196a0c3c62d8caf195513362668c95836206bc1734c5d89da266a621ccb518d60c3c275848109e211bc0d08c5b02ba310c0f781e3057a0a146238c95048e317265ac2cf05a231ac18784cd09de13ac27881a1211a05b4664804305461ec43d682e70eb6025c93b4cb1834a3ea2657c481053603da64fc1a5005615147d48fdd1e7532166428cb1196a073c6574c5d861e13ac24084f108de316c0d0815d03de0af46238cf5193e346c0e78ce4988f31746234cab98d60c3c275848109e211bc62d81a102ba00ec9784ca99a4a34fc18b8d36994b11fc27784eb08de1a243aa8ca498e331c465f4c939ad6) (q (ReplayFast.packedGroup 6 0x19ee14782bf134a2d140df9265042e27e411c868125ad083e0028157041e43c45e9420f800a055c107867b0d661af47e48bc48cf70b244ef89e309c2127c33d8bd524de1c94383890b1f720a1c9d487448cf71e449d382ff233a4784774867b0cfe11cc2418d570ac20e9a107c2bf000a055c1e489e313be0a3c2dd82fb27063f24107836102e21b3c31f9381a70212f29d4c5e5168a49940df89f8a7070afc9c182bd037e2d1295bd2b708264e360658022a7070afc3a086fb168a06fc9d98c84a41f1a54325842aa3c30bfc7b551c985360b9a8b2c23b016943268b2820aa08b4abc9494d1f80e62e9a271c791241d0df620f8d1e85df0e042c24055892e13e445a88a906fa4edc93882bf0e0d00161778a7102ae0bbc0028055092e136457e807309f222d443e87f7229e0a3c24b84d909f222cc1648ae9116a22a4442896d12d24e340b88b0d015e1ba48f091c8800b01541078fc90dc645042518d3308760d1c5858f4311663ee43598389092e136400290c90e4a17c43a242ef82ae015417784e291cb17fc29d44e389c61ba424b84d909f222d445488b3110a22c481683c902da05c405188e5238a115c35986e10e0e1c0c15f858727062a94817828705ea41129c1c6e9092e136427c88b1205a4dec17a86e9092e136427c88b511521acc3838703057e161c1439045a08a4b5e05791c9995e06fc8b2d1d3010941161e4914d0416070c1549165016923961e486e321f6115c1958327068e15742ab83d30d2a130c8e444e3892e136427c88bd0fc610ec1e4837d175227fc5538a0300e644e416480b721f61b8c36782fb0c7e3ddc5a6437d89de1e4417f873b1ed63e8426a863b0c8e0f1a177c055041e0d1c7e486e30d66128c699843b092e136427c88b511520bbc374870309b2125c27c88b3110a0e240b880a306fa3d247be83b3106e2a6a1bec0a30dd2125c1be44bda5ae0b921bec4d909f222c48168123116622147d684e31e923df426284c3097a0edc0bd8763114a02ec2b5837d11ca18d2177c4d9092e13e44598347000b05c4051800505fe476c15282ee800b221426c89ff1e923df45a683b31786001426a841f0c863e2a4fcc2b505be08ea02ac9f9160601544fc8afd208a29c24fcc05527064ea426c8b9f153a01cc09190e9057e0a3c17d832f21522f2c39293af13f14ea626c849709f222d43fb8b9f179a2a740398123028e0afc177538382da125c26c805509f222d445493ab0dd21d7c9d493b5057e1c1c3598e6b275a4e0a9dac75f276a4e0c9dbc79d13494ed624b84d909f222c481686e926f60bd485493ada08a2e9a9d4c6e91906414c9d453ab80aa4eac0b6849709b213e445a88a91162223c7d682bf06564edc9d6919d0d7a1b9c38353aba76a4edc3c893aaa76b4ed49dbcba9154e41160399044a76b4e9c146800ca767182469f50c9916a22a44598fb9116240b437487250bee1c0c3b182eb0ad643229c1caa7154a1af49c1405580aa05b29d8c2c9065d4eae181833280ab0154374846509b2125c27c88b1111e3eb49d58b8724e22f84586879d232a2f0c16485bb083e3b8437f8f22a757003414687410df60b240df8d3f057a182417d8c84a33b0bfc8c7405589b2125c27c88b1205a1bec02a8a9d16060a3c16482ef179a4dec17a90a9001a06fc10b8d3f0c1208ea4fcc28f09b2125c27c88b31f721d1400685e513eb06fc95d42ef8606357202ad3ab086a136424b84f9116a1fdc45488b3110a22c41c484e305de1c1c38486b30d7e1adc7358aa5161627d44fc8123217e43a4235844501fa03ec035856f0b320154465919d07a50bbe1c482bf05de4ebe35992f1857a06fc0064e6b8f3a417241bc41f25e10bbe17d82bf05de42a455242ef89b2125c27c88b30b3e111c1a8835311a622d44548703086a138c09c846b0ade166446688af101a212c41b8f3b05de003414681bf04f639aa9d6c79105fe1e1c7b58aa51616188c32381230fca2f029d5c38919064ea626c849709f222d445486bd0e0e0afc21c8351067610d4006828d274e4ea45389383154d4ea624b84f9116a22a4381870711663ee4271813908d615bc2cc88cb119a212c1758d750bee1c9c39489fd114d4e9e3c882ff0661411624b84d909f222d43fb887d1f060d2482283910e02119c874415782ae4a8c5c953a58dd22f6a951d2a3022e064c4f389eb25d20bf4846c18b031a025484653a393ce27ac01151d9875a47641d54c7d98fa2cea9c1c725092e136427184f9087235d445983530b3e21cc84c901782c60bac80b80fea41706840b64b71a282316c1d5415782ae2e4a41ac473231d055e9c18157106921962ae928885970d2478a415782264c8c0cd82cb0e821bec90587a9066e09dc5e7811302ae01a405184e1092e13e443288bc90e73ee42cf84e109221af42238b7110e53e0e1a48f82906b20d458353a18dd220e241ac835179d4e7e3bf84d3273b104420a837f08654e6e2ad8739a6421ce430b5399a6a24e5e39d843b09de13542f083c7016a4abc32c847324353e86277873b1f420b929cac073229d4e469c8904ea7270a241974b7187961d1241ad383106a03e408d8c83178d20d616484e10e8220d45b88aa0a723128c87d4b71892e13e44598885116240b437d93910f522dc29c8c9eb13ce4e36277843b07921cec17f91db02e2) (ReplayFast.packedGroup 6 0x224423289a50e0e131c8908908912302f41da84e126e60fe42638d051121205e24f80730b2a051c40b8704a7bb18347b3414382862a7a9a3c1bf0569050e00281750df6050c5a2926326a2482c1558f67268e41729edc2f717a9050e5e9903d000a05d437d8b45042e4d443d681a11c4a069c0a18bd4a7b34d445a253d782364f329eac2bd0ab634fa9e9c6bd0e9140f60028b908bf71e0c2fd903ca7a31b7c3669042a79f45f41d653cd8dc6413a968d3511675050e1608123093e13a437482f70e4a1d949af892b125e24243f988070e0e06d40a186bd25a11b7636e86130eb54f2e3748123093e4d7c48487f30e0e050c35980f924321d6a9afcfad205a4d7a9e4c895113d4f1e2678414a5bf147496f53c58a4614ac2df53c3882a19f420753c19132227c8168889228e4efe26183d2800b4e1c00242d99a7e0ad430482d8a77b096410153b9845218729d6c2c927590016647800486570b24141832aa18f1654863523f86d20d9c43380410aae082a83fc0731b15398e8ba83668657067c3cf8336800b0b2400243218e6a398c1958321247e4172731c16d054641fa002c283000a349c731830f276f0bec5bdcf750019214638389091f5a40b48b890d2800b0014428827f16f52146002830f02ea01545bd865d0df621449a887a8a433115c7e490a924314ed6864807b0415498608d93909cc7398c0cf91baa127128482791091f6d241e1ce890706d5398e08d8e62a0ff1cd483f4fe3835606bc11c4e63800a0f240b68bd31cc60cac7a9457b841645f42bd43d587aa12dc1ed4fa79f4e1f227adc5951e45398e37093908af7082c100857b1eb500166478004906b1e4c17f88352019323e164819f05f64ee216cc2d90475001600293b7065b1af45e24325a776157426a873f0c2d0c8e1cd8fe2800b0cb49db8325033e00142f783231cc60f2427080050cba17bc164819f01f21d0430e8289066e0cbc3c982f51a1205bc0518bcd09224264647889f098622241eb4f3789224262191c005022e0aac0cf86fb0e8205bc1e4865d0f2217bc79b828923820c8c1704f37833e0b246934d2b85924ee2192c32d1e6e05a49db830f064a00340df9260864b0cb400293b71e6e424c16481690cba1d041e486fb0c3a0a249da87a9064a1cec8ed82e5036203cc11685d9043a185c29185530406082c01e8d2aa76b0a241648331037e327416c8238a12705a432e8741061e0f2437d879105664984006505f8e760b9279bc32d000a17bc32e874107924ef479b93b50df61d0432e87a905920a248494f3785921d0419b905f1e6d4ef69db82c9065a00142f7865d0e820f2437d8791277a0bfc9dc53bd8e821bec3d48e64a77715742eb8616a7730a0c19753b782360cb29dac61d1cc54ece24d906aa75f00e42a883571f9e204c79d53ab8bb2185a96fc5270c2d0016164800499b3362c96f8e32800b0c3c0ba8005033e33649d58793275b0a2419b53ab82360c3c0ba8005033e33649d680f927554eb63d3828d066d336666c8b46a7572a845e3857317b533661878175000a067c3d38cd8a143048c85053a983a60812978c12325e14e9e05e83f8a5e31ba485051d38dd21c944d24d098e4a3422657cadd06922b02566c2370c39193628f852f0dc90cb6566832c86470c8c732432d85920cb40b6864d061e4bc260fc1bf05790cb616491c70df619343a083c9183e1e440b6830f0f520c94196800d0e76476c17281b105523e7c14d821d1a7e090c29180af0046474c65753978cb210ba9c5c22723814e0e2b092d7808e3fc23c8c5210f2119363268acd833e05b2445c4e1159a2b847be888b22291936164864ca3c30abc6ab464d8c9a471e14188509dcf3ac477386631dc534266849114a33b08d430e4e6b88de1352326c2c90df61d0460f87a909de10ec1e4816d064a4e4437186cf1cd61cec8ed8fa105ca13540d8821f068a0f1c844864ca1f706fc1214e6b88760f2473550a98ab6157422b45218a4214bc30b4e6b8e763e841728d5da72e05c260fc30f02ea1974002819f0f4e0b2466c4ab99596424455c45f78922126c60f400582ae001402a8b050bee03e408d8b0b1cd61acc4698b028bef03e408d8c83160517a626982e280ab001407c8157079217a426c85f71aba2a9473586b300aa234c21d8a9c9abb17dc07c8c8302362a724d2c91d0e0d17de24b84d901f2048c7a188b1116622d4816859f0fee42fc0a082bf00d217dc08d89a50dd24dec17a828706621e744fd89f71a3e16ec1058209054e0714652c1d5194926964d282ff17c22f348e38e6a934b35748548be08bef048c24b80f91e8622d43fb814100d222cc2cf84d92132046c0398b9f0b7632bc5a145e9953e055c5c38157000a17a45e9879d1cd60ac44d245e9800a046c07c8bd5178a15ce39286e909c2048c24f84e9086a1af484c8c8f1132167c44e85f10bd240b4452890b12421d8c2b987030bee0bac42688490f6e22b42cc83730c69355e7e4938a93f30b244d247918ab61b92107c38708290016002820f160919ee10b8272841f00141078a9e89c7085c137420f800a055c10784e317a62e843ce8e6b0e6a3d4c0b886b30eb22f1405185e5245d138e1648123174201cc24f867b028e1fcc4478fad23262eec3e589150f221b9c937873b09c51e465d083c913521c1c5e286b321f5))))) (q (q (q (ReplayFast.packedGroup 6 0x5c40518be1169a27fc5ed84e10852085c140863f11ae1fd43e588851f72245438285870d2e17943a284c307b1235e4ff81b500d216ec0df820b243e0a941c08f8c91230cf416081230792224413c892527de235a448c8910e6a0cf41608123079226e417b892510a24d849e586b30fe6220c82e875b036a32a43cd85e500e6035c1ea8445184126e64488735169a2f6c4d2c79b2531235e5d490bd1799224619e812307924fbc4488be126c21fcc68f81b491234dbc448889b8d7a2f32448d36f09c2048c24f8ba927c62f32315c55d04750cf6968833c8ae722147dc91a8897b03e482343db9c6e3b7c2828ee886c705c49a8916c867b0cf40918363097a18ac5cc857307b62e3415f8735192a13ac66886e90cba12a41e4837f083a2e3c9f58f6727d240442d4880325020f0c29d861b053a3272401c73505ca3dd47e345738cba12a409186fb0ae518ae1b1833d02462e648b586fb0cba12a42b9c7ab0a0e10741ed8b8c897b0d8c19e8123093e12f42b986e90c560f6c3a48b8c8f7b37b42828dd88e9312a4091849f07920dfc20e93e70f7a221c3598f670bca4fa48088587189e2244861462b8dd2197425486fb0f56141c20e83db17f60ddc6004573897a0d8c19e8123093e13a450f8a23181a10d426e85730e921acc35f86b71ece41742f2880318060ed49a7862701f205b40b885051135189e05e83b50246127c27492c50ffa1fcc3fa86270c563eb4452888510ee05ec1bd83d702c6059405387c2913712a428485e509ba10d40518c5b1b8a0f5c441915925d5200e60685730e921acc7b385e509ba12a4091849f07920dfc20e93e92022161c9a793e7189e430c401888724711d2660685730e6a13742548123093e368407c816d02e2028c44d8c03076a1d2428290cd07ae4d3c90e88868e93048c274934f0e91226e254837f083a4d3c87045738cba12a437d87ab182e141c35e841d0ae5224603480d707520d1c1ea47bd8246127c850870701f2244c0b887fb028e01a49848047075112f61b1865d067a12a4091849f0df6450488d935302361eac359834702e2141c051841d0ae61ba4383890b110a0f542f784bc8ae7305c9f08c02897b30041edc0bd22bd0d8e19e836307b60afc25e84a90246127c27483c9171e10d426e8b9717262e6435e8573085216ec07c8171050a44bc1b883a7122e4e0c15e44bd89520f2408c91412236046c9e68d330d661b3c0b88b9717262e644dd84e1085216ec94982850c7e1a5c2f28d0905ea12f21b1c33d06c60f6c5c784dd269e2e5c254812309d21af43a4842917251d2621a849f21c21c1c1b8922886c70cf42548123093e0f2408c83db1a66446c08d93cd0d661b3c0b8934f0e0e242448987fb028e01a41b1935f05ea2e4c4dd929305ca3e2c1c0921e86c7048c24f934f0e0e244c3fd814700d212a45108c13182e10a42dd82850c7e0d8c34b8c030bca22421edd0bb17250dde26e85ef0d7a49b438389a501f2242c0b888850146485219ed2d107924fbc19e837707b62e3c3a480a302e203e43de47499712137424f859506921d2409e83971f1221ec35988851ece22362f283d487b7048c9f890bd17110dde274837701f22e3c1ed8beb11362fb21edc0731f690dde37d865d0f560f240b8920d06ee2e3c5c482bf0df6431c1a491e91c0e07dc09e8da486ef048c24f93f109ba42f45f58bed0bde1af48e9433d87924fbc1ed833d06ee03e45c787bd97121d2626e8123093e22321bbc3c927de05c49068b8f17261e6c1bb813d0e92381a1bbc3c90e6a4fbc90683770e930d245c443778f361d646d2860d22990cf65c483c927de235c07c817101462e3c07d80fd17322e5c374834909ba10d4091849f09d21af439284471132227c44e88a51112248419e83770e920bac1e9884d077226e43de4be7837e2cea46bc123093e4fd45c784dd111b49d445187cb11710f6e1e493ef0246235c5f380f902e2028c6038b8909ba127c1a48d9b0d663d9c2f2807307b622340a34d9b893e111c45187cb20f9301e24f909f180d2f9e46b83c927de048c97884dd1b362f9c8208da09b371374091849f1b3649d2978cc0725e241063cd90e291af0f249f78123093e235c07c93f5258a1fd42cf93f7211e2e3a46bc3c927de048c24f8171014641045f58c1718160d24374807309ba051c62787f50ff2164c44287df07b60f4c07083b711ad41065c78b890d7a138424f83491352111c232889f1f264102978d2f118194fbe08d93eea7ef435460553f597d62fb42b98be4a7e32f949f88c0ca13f2f94606879b00e61ba482e81470d66427a9f9c37323294fc62ca80730dd2313a9f7c171212712849579092a7db09e449248218dd220828afc62d2536225c44a8809125a05ec263915ea7d745ac24f83c90d661b7c36690110b0e45f438183c3121624447b6859f0fbe02dc9bf9284a02310741bf84a920223fba9f4c55d0aa60e9a870c49f0e0e242c489859f0ff6111c8708146a7cf127c45487f70e12051c2c380691fdd42f61a490bca7cb217418e53e38692111c45187cb00e606d2428c2c1093e1ba417b8850a7c317bc44852b786fe4ada446c7cb11194f7e14284210c961a5a7b8c0b70c463dc29b9c0b701b921fe0a38c4f10fe1fe27cac78f0c8e10849338f950a0d44863c7908291231384091849f017a) (ReplayFast.packedGroup 6 0xf2437d844306320afc089807f02e23e149c192aa8633137421a84e923961c1c484890b122a167c431844706320d1c1a982f1075a21341b887eb114a049c07f4ad78456470255cc3b120b901fe0898171099a430439a84b120ba3d9c3d886810c1a316c34383ab074e01fc23b916c929b12c404182cf037e47cc69f82bd23d24a9a440c113094e4cfc95781708e9315741b341b9893606e20a1c005028604643a4888107924d5a440c33d023222043a4494b8dbe1b3429d48818e5e24ec49f85fa8e932b5c3a48119067a0f24440894b154e1ba417b894d15422ae439a8a9715362a745c18c210922242447485870e0619b4541c6b30bca3d9a4a6c2791541252e19e8119110242ec39a89a51505220656b874902320cf424d894d0e6a2a9c37482f7153a13741a48aa104f216544a58c130d661d6c2f2866d11e64d9444080d1072d253624d8ad70e92046419e879b193a108439a905d134a1acc57082f7151225345434c9d8f360e241e48e631e2a0d2454e4ae187122b7426e8ae0989f126c26e8349088e1c041c74c2186fe10742549011074e15849f4875a9827124484a4c078d661c0a5c1c6e9205a4d547b8876895af45ac08c4abb895210742834ab9817a4ae24a6c0bd26aa220c43c84dd09220dcc1a4894b0722035c7be494ba6aa226426e849124ea12f43ed4945837e301a08cc119067a2a92388c23b04721794865462b90ce18ac1b543d9a6e206020dcc447113e167c7c9890b1f0d046619e811915ae04643a4833d0372251438841b98df60f640dc84a9083a141c3d5833d128b4d4454049439f2e1c1a1ecc1190e9206e419e912107b21c465538363129625343888aca87b306e489081190e9212a4270833d154e1ba449089291256167c45489450e06250c1ec494589222a724a1c347088e2a72388c4911139046689e811886c702f41da82f7124224b44978895100e0fe42338180823306e408c843b09d60f241b1871091171cec7d082e50bc317841e3431f84f20c7a388c9430e221d2419e935302360d1c270817101462a9c17b8b830bde222a4a1c711037213843a4833d22424d4c08d834702e2028c5538921125222147be8a9a8e2344f40dc841d22d21bec08c843b09d60f2438887ab06c7046c39d83628e2306e43a484e10e222e0c2f285bb27bd1c460dc833d1f2a25842548d331526085c388470b9f1613521ecc587121d06e63a4833d07b206e43858abb1286251444e8ac126a22a0a44ec6bd09c213a437482f70e4a2e0c6d68921125224ac2cf887311523cdc223816302ca1c1c01b80ff079e0c5c3f387db01761ed2385c1b9113a2b5c38581b909c22ae449086fd15c12ae6494892d0b3e22541bb8ab895c32b745698caf06ee4f24223489d837222743858ad78d7a2a72385c4e10e162b5c1a48447113240b4490938f15c1248617b9114913b3e542109375113923b60688390913b06e427083c9113a179447686e905ee44546d68929125624b42cf88a90fbe1c1c38182bf062e24841e793769243111c544828b247e3af2476ca93037e0a2c95d489d837213845c18add195e111c44f889d111224848d3470b84f217bc2ca866d11da22a4479888111d63ee444288e91f5a126c27087470e8a4ecc38584c7242a0344188817e980f0a2c1214b8385ee34225b8c623243526a61a39352912302f406e4749867a2a52388c119085220dc32584d323924ada1ecc3c927dd0dde1da9230867b0f241ec871122424d5c1ec871122421cec19e82c1093e0f24448827926a20c2430e82e504421d245a585ef26d2092c5a1877f0dce0dda448c3d90e224484410d351168d1d2639d82e502363572388c3d907921c4439d8c9509d633442fd93568e230f6419e812307924fbc388935105822cf485e8b428e230f641e493ef067a1bf4160873b093e13ac1e483090e221dfc3738bd9174626a45e347118e760b942ef86590442092c21683c709aa348c6a783131a791bf63c7862786122e0a1edc4a1209d0f6619e82c102460f2444883d90e6a2084388914104f20f6c359875b0bca2f344fe8a01086a137435f86b716e203e465487f911de19b437e87490c4e2f0a5b8c4eb19a21cd41e4817101464d8c17a82e3053a301a1edc2c1024609e48a083c910421cd45e684dd1b4203e40b68171182641743ad83db1c6214140fc81fb16e1304e5a6827d24c60a947144c078e6a0b941118221192a12a427591f10076011c4dc83c709aa11dc9e749b989520dfc20e83a890431cd41608123093e1ba417b885126c24f2c35989090fe6416482e875b1c0206d465485050b0e01a407c83ab18b605c2388c89107b242ec5ed43d991220cf4160812307b24fb425486fb0cba1eac283841d1042226c20e82c10e212086160911b0d661c465f093e117850f664488389067a0b0409183d90dd20bdc492936f10a220849b082f112121fcc4268e01036a1edc2a080d50b3206042b5871087b30cf444883d911360cf444883d90246127c4dc80f919521fd42cf9285179926e619e88910df612a41ec83c902e22d344ff8bdb140602ac057842905024a4c4dc8c07053606fc15d4c078046235c03d930893734e0c4dc82e70e7a1b942ad8a23839208ea4dcc29b1f3e235c1d3489b91362f8246bc34320150f661608123095234cc88d935302364f3435986cf068e)) (q (ReplayFast.packedGroup 6 0x41ae45886fb09e64ada5bdc91f092e1bec2798b7b0e82136c96587a9116222cc45a902d1f7222a443e926d2342046c10692e516e641ac5d452e58d66115c1f583e725a73bdc3a18f28a4db125c96588b5115222cc7dc88b1205a136c9538b7324da2f32953c497259622c4816874111364a9c88a4b7b96f6489c08d9238a44f1cd4370909708de48c25bdc91f03360c3c24b84fd1162489c969935f05ea2dec5e5923901f2234a969c19b061e2f3492188d2a44f125c27e88b1123e1bec2799227256f1ea45f0935f254f0bd491d52278e6a489a548c34715214a66062938ca5030f7426a52758c4619a2913c6b303360c3c93a4fe98c2a4c5407c8169244e3fa2033c48300cd49d63ad8615001949be26d8497086a426421c88a5006e150c2b7838b0b320d54914c8691199247e39d82ff05ca247c914843b23423e849cc48778f8a21da48fc2ff23b60a7439d8c9509de247c914526d892e4b2c459859f09b6066c187926c923f10ec91884d50dc60d1448f526da4864262930c0bd23b948a60cd830f26a200326f1d2291bc5490e07c9315001948e698a8b4a923f0efc48f52318876468408d901308ad3bd61548ef4a453051c06a8eaea2930b24930506b80e641aa20bc3bd082e484c1f886232291210623383fc8e13046c9ca42c388ce11a41ca838f0e061c24038854d0d7a0b0c4208358a43b046c22b5213877a105c90b464f8612193a900c07301bd475e276864320e1113e26983f1084a134c22781708e171ddc3bc862305ea46b40bf84bb098a13e48f383fa86cb0d94385516788360ef432184ed06fe459c838860706ba3d92838c53b1f1641c28e9c0bd1f5a223c0c092d30fc9472e1da80bd23c946f60bd87e50976223c4588f40a35b20147d6889511624b9a3e0c3bd08361f0264ecc9d09ed46a62ca8d60a0db11ec097906ca34f161c333516fa2de008a603cc070ead1e0e39787832051247e8448da0897f247c31683b506e6224c8de84bf08d545fe2ae8ff097e7055c5f9515f805645662a58f3a9f8f3f1c71c4a9f85822a7a227c3f30096113a7e3cfc71c6544be45f881ea243114c884904ea1c30d3c82d50cb86e64c5c458888f169d431e7ac875a8217042c99c4f87892e2164430902d209a3e1a861c80d1e752ade0028ab6a17b396c3b98e42a1770afc38450a186e60e4284fc3091ed542562ae855b08a1416644b880902f5412e39d83090c9227d4343877aa0831c94264503d82264c8a7e2c4db092e05d402a85ef09f215cc4594fafa22a369c6ae4e4789b64de270ec05b0045381e248924283731af40dc4a9189c2484a08cd023023124260df821704061a0411d411993ba3f144848e1d1c0e0c3c08c816f1c8e2b1c0598a909c8f127c9b090589c3b381c17b875f061e1bec3d68e471f5e38cc123825504a609347128e671bba3874805c5cf01724b347ebcfd704293ebe37d8e070ebe0c3c3d68faf059e38e47e3c3171c813f160918aa49f5f27747038fc50ebe0c3c17b86fb0f5a391c5a581bf042e385c7128fa504263eba7e2c85115493ebe79e8fc50b9e37741358e669f2f4cf49664f87a50e451a7b8d20107dd3d861f3920c9e6f4d445a54e0793ba381c5f04f1180764702703c73b061227741728217169537667d780de93bb408c4ee4103835203a441f87c5020603fc01b843893bb27747038a9f058246ec6ec8bc49c0f3c4424b92cb1166167c26d91bb1c0e2a72788c497259622d43fb82c1204e42fa76fc7070d7a2d0a71bc7f303690c6e431831a93bb408c4ee4e31884e1422714c5ef168d144e14c85131e75381e8138f3685b306fc16c49dd93ba46ec70382c11bb205bc0598b429c0f05bc0598a809bb3409c8474dc59e7e0f1a4eec9dd1b8a0b0454c4dc5953246ec0b680f9211e2eb26d6c27906393686821921a9b37125c17b86e902464d8463888b118423d826cac4972595357626f8f369a9f0d6c6624d3f88ee1352684c81b19bd32be20c8508895b12b42844c9da35a22d2610c4bb09f1304e059816e97ab183c05983f0977722fc40a4b8389b620e624b883895c311748bf49e185ee40ba4eec4f300092456325869492130b04552489d84f244423f5c3490fd506e626e83490b2a06e20a1c2cf183d00160a18005111706748114005a7b200123f5c49109ba111a2fbd3cd21110cb644584d480ff0d245e2400597aa01fc81e8143026e00141e486fb0dd20bdc19689dd13c22e8424d811311022f1426e8349113a2f4c39a8171014648341b184470d661c043ab8f670f621a043438f1086c7226444f902d11124efc3b2432da07a01fc0a1800507921bec1b186b3210a044c176832d02e21cd43ab8f670f62183434382cf057a070c69a916c86c740f417b86e902860f2444085f70e0e2424485902d0b3e1d945e28ba10972424218ccdc31b2a03446f0407f828612c403f83190d66412c196c32d17a50c665ea903d27b601fc0a184b117a61384684836301063dfc9728bba80ff050c00283c90df60c64359807e8633050c18c84910fd50f6605e83b507b10c6639a903d028600141e486fb06321ec482e87590bca49bc9ed8083122a0afc5ea8bcf04f2044c86081711f0a028c9c1936523ae4aaa48ad3db24de250c13c8bce8633050c18c87eba1822f1218cd03d0b76050c04193db24de1d042588137000a) (q (ReplayFast.packedGroup 6 0x167c45491470ed202dc05e80b90e06131c25c872d0c4615ac31a817d11c2049c48f8bb9139e2744223844b006e1ee2149c055020605d427981a1137626f430584972182044c5c7878309ae3d349a788b3116a22f42cf88a90fc6042c0b88f67014602b405886b300461c1c3818447025e0afc1a38f65171a02f406c8069071a3e145c4410382ea13cc02a81a10206044c98a86e90dce1bec27990a31699040e081817509e601540d08113247105e605b80bd23f22f02094c43b20263312081c497259622d445488b1205a05d427980550342044c094810b02e2133498a80ad016205e449082931dbe028c24b92cb117a1f8c45a88a91166167c26d83c90586049c5a1909908721af41ae8103006e1c0c1ee80ff0a861fc43f6887110220d5479d838d06b635d439184d51a6235141548cd48777020c7c2435d892e4b2c45e87e3116a22a4459859f09b6426421c86bd020600dc38180ff0a861fc43f6887110220d5479d838d06b63b4c77a8e7286b70c5c07042c3857e125c96588b1205a248432e83c909d22dec4eb89db0586008c041812f1f090b0e15f888f1f5a2f344eb89db173e008c03b91f323261f045dc4293887633141f084d50e762d320bcc05502ea13cc0d08129022605c405880ad0216125c96588b5115222cc2cf88b109b626f44dd8023025e05e45c7909908721af401b87070e061fa432e83c909d249ba0bcc9bb137a21f44548497094e3314842820d06ca0d1c3598b89171a1c1c1b982bf072205de034815c825301542798175026e068202ac4f302ea0c3c0cd835d0cba01541ad8a99089e066c1ae870506b61ba4279830f02ea197402a8497154a4b2c39288b1205a1d8c1438623086a1ba43928497259622c4816876309d2136c230902f02ee13242e68179024e04a445a88a911663ee42cf904d127224f41498a9d213210e435e8103006e1d1438188ab01fe14fc2b5887685271ba43928497259622c481687630b9a22f43f188b510fa22a449d8939127a24fc1b2811b23422a6c10680a30c620eec54b80d9058601c42c987c320b620fc35a82930d4910d624b92cb1162223c7d684e9086a2a2c54e4435892e4b2c45a88a911663ee445884db086a10e435e88a50e8a1c0c2f2858707161a5c2128a96951724ec49f836502362a6c1069193152d0d6e382819b06ba0d6c87884f3061e05d432e805502461ba432e849709d22ed44e689c925961c948178b7b116222d417a8bad205a22a414387630c46046c8d082c927221acc37187030b0e4e021adc44f06b523c63ce902a86b71c1437484f303360c3c0ba835d0cba015424b8a8b06b64b2c392902f11620bd481693030ec6188c665811b262a23c2665c41b06ca0d0c88348f1841a2cf424b92cb1162223c7d6812323262d021adc123092e27dc4fd8365178202f427e88b11f5a223c8c988f1174e0dc4212835b094632962dd83a69517048c37484970cba13a466592cb0e4a40bc5bd88b1116a22f417a8fad111e40b43fb87e3050e1d8c31182c9194a05c45458b9f00e6464c89c91fb17712a2e4eb89db084a459c2dd8bb90d2e41ac62d8a8a994b275c4ed80f9028201a40398b9f084a16ec34b820b0412181c1538ca49997048c374849709d22f2c143843509ae3d3445888b3116a22f4452859f11521fdc3f1837105923f6407c8171015a332c68f906b1782106c8df4ccb93f627dc091849702ea10948b38bc1017a4dfc9be8ccb1bc53f660a0844900d2347c1a384251fb1247e1de909c8e0b1c140cd891f154d0d9621d84ed077a106c321836496f7125c96588b5115222cc2cf88b10d7a2dea814c4ed214d2e1e05e888f1f5a131c26191e496f749bc381470586ba43c4382444f86ba1e74305875d2052113c059819b061e1b840064705923e13cc0cd830f02ea0d7432e8055176e247c5bd8497259622cc2cf8b87117a1f8c458888f1f5a0d74382820d02462ea40399193227247ec5e14705892e4b2c459859f170e125c96588bd0fc622d43fb88a91166167c09189ff14062f3444d84391aba0d1c382813d20d62f0c2fec4ed077a106c3218f650c0e17f4838506b817a44e2382c4971e96051c3828ba900d2161c21283aa970f136c24b80f9023642645e64b7b97c2247e5c3835d86ba2dec0cd8aa086bb066c5bd891f05f613cc187817500aa2ec49d286fb06ba159e3d4923a86bb0bec4f389eb0246125c2748735244e0c8417182e5178e0a6c14e8223044210d47a688b1116a22f47d6888f114a22a43fb87e306e20a0c835835d174601cc8c98141177a03e49bf83bd02e202dc207841507d2195c7b386df0a750d764f389eb22fa45240ea853b1eb21b7c0e2835d0acd45269c2820900f64e8a835c70726fa1acc0ea8f591ecd3d2e0398f4a9f8b02f48ef4b7b923e066c24b86fb09e62dec7e2874125961ea445a88a920d61af454e91a102364b94936506ba4e21c1c15f91c69f8b066c5bd8aa505f63dd45404b7b923e066c18784970df613cc5bd906b0e82136c96587a9116222cc45a902d1f7222a48a491a10236028c9368b731f8a2eda936c6fb09e61d043d486b324323f2421992d2a293125c96588b5115222cc7dc88b1205a136c18792a716e62edc2f78745001a31c417a92faa0d7247c93691490dc241ac7a25149a4da2dec8a4526d923e066c1878f45276e) (ReplayFast.packedGroup 6 0x49c32c837f273e12c41d684870dce21dc0ae4127976210cc5cd85950cd6188c05cc41309064e7a038c6e10e6a044c0b885ad0146133437d84f300e202e409387b10eb21794258849709b213e4459888507ae0ecc26a847b059e020c0ae4127859e020c2dd87288173125c26c84f91166221439a834b01720d247c18a8307a902e624b84d909f222d445488b3110a22c48168fad1752270c4df86e905ee451c3b49355098e130c395872d242a02ec05c817d1e9217942a4812706a60eea1a5c49709b213e445a88a911662214458902d1f5a49cc4ec89d5173e2f3417b91470ed24d5426384c30e561cb490a80bb017205f47a485e50a92049c1a583bb8eb6416c359856b0e0501c65d68f4d11623eb48168bb705ee451c263817d059e047c03883bb173501c67a68bb7116a22a439a849709e601c42e68bb080e33d3445a887d1166167c458902d1f5a135c24b89c713962edc37482f7228e1da49aa84c7170e1cac3968623016e02ec05c817d206e2eac167812700e20e541c885430b1a4382038c13700d201c48f987b508261f9c39380ff0e09200e2228ebc8dc3046c37092191ecd17de26c85f68fd3157c15e45ad808e449a1a8c5ad06a1179e02a92d10bcd1f6e18491f08bcf015416c846121822e3c7a688b3110a22c481681031716044c0b880a30e6a1bec27985e70f6241743ac86df0bca200c90a82f5228e2e622f3c05505b211848608b8f1e9a22d445488b30b3e040c5c584d9269e044c0b884970bce1c9c35993830fd620e43818b89057e161c3a3c0830e5312c4955815c8e4f1cd47b386870ead179e02a82d908c243045c78f4d116a21f4459888502062e2c26c811302e2042c39a8c95099a334424b8727224e179c03481530e522e247c18349072e1c0476c472997162e3c3938c9500f231f2393cf4d116a22a4459888509b24d3c0518497008e1c9c258889a8bcf2e2c26c90c1171e028c26691270bce1c9e5c485f786920f4c6aa90a48bcf12c498484771e7e235a16cc2d900aa13cc0ba8c508b4711cc69985f688733dcc59d43518b4614ea16cc17509e601540d0810305b20d442f38f3706a2179c37d84f30f661c9c9a88439168d1c9e9a88b3e8bcf179c5da87270df62f6413c88e1129a2d2a393d28f092e136427c88b3110a33148d0834701463d245f084c305ee492a2f3c497259622c48168921176e125c96588b1205a24844598fb9110a136c37d8bdb0bde09e43ed91a910e50d462798bf325a20d4221cc4f30e764d44184861d0ef64e5c8764351892e1fa445a88a911663ee444288b1205a4d3c5c58b9706a22e3c8428cc50d662a421a8c5ef09b2125c21c86bd06760d443a2870316e61d1c39487270b12287c2f347db998a49b454842d982ea13cc02a81a102061f6c16c86fb09e6428c9a88473107e2d2c59f8b4320a63d3c59e47b991da3d2216cc7b9092e22ac5da84d909f22d2c458928f17c2085c140902d0df60bdc3b493550c460b3c05b82d904e523869478be1092e136427c88bd10c622d443e88b30b3e0bdc925831d17962e9c2639037189d22ae24b86fb259622c48168921179a2edc8298873975225345a647b9892e42143598cc5068e1b3c3718cf1094e10ec17691a10216220405192af252621cc5da89f717c24a3c26c863f05ee20e492582bf0e461ee2439c49709b64b2c45888b3205a22144908bb71e923df41d9883717851f6e3ed805525a11f6e02a810302ea13cc0d087db02ea13cc02a81a10206125c3f488b30b3e04dc2748b8b172e22ac3918b8f0872357435e835310e6405c6ba48aba69e125c59d8f7305ea40bc5cc489b808e00ec1d483ab23e621de2c390ba8fb7129c3ed883f8e7605c4184904505c91f6e24b87db0fd34b2c27c84d917ed1f6e2538171255e042c45a88a90df613cc3d690850d9e1acc3718cf1198a125c9a787070e060afc2c386110c7e2cec14080ab0d32008c483812f02b91ee68b68f3f0502008c0978c7f02b91e0e30a82408b9b16542e647058d664a0a352c5950ccd18460d893888c03044c0b845cd8df61d7c37487b1180d164e08993151675118602a84f302ea0682227c123195104a66b8874a820705d427980550342040c0944293877a34fc20a41298df6044c0b884cd02521cd464a8cd10526113c3ad8f210c221804230444f8df6044c0b884cd02521cd464a8cd105261b3436f844f09aa0efc230d0890869113e23c843586120b0a1aec7e318860572161cc951b410a4e27987b10eb20fa46ad83e2825313340898171016202cc05680a302161bec59d829302521acc842889b0e7613cc3d9835d07c613541ee83e11e2a382c9698445179504a6089810b02e2028c05680b101662cec14986fb09e61ecc2668b4d0e7604a41618d6909aa0f7479642c381661bec59d84f30f66133424b82c3086a111c18e894308d2237a223c279168d10d639d84f30f660d7426a83dd1dee0c5c184873b05ca1dec1258eba86bb11e485142c38e760bd417291db0ef60a941548f9f04ba092c1014293892e1ba417b8f87205e2f644fd89f704f2008c3ed831d016e0afc03b91f303a64cc2081c17509e601540d082930206182c39a875b0d6632543c190c102260bb40858171262a334405680b100462d3417b804f092e0b0c7a68b4285871ba432e88b1116622d47d6902d26aa)))) (q (q (ReplayFast.packedGroup 6 0xc7415f8c95021613340898171014602c4070906d02ed211617b8bc286bb22f43f188b1050e0bdc5ed827906b90d2e42080ad00de066c038873509e621844399029069611dc3d891070eb2044c422487390e622c47a6931710ee306c6a78c3090ef02f430384fd097612dc22c817f23124e9a439c287177d218617b8bde908302b439a806f033601c45ca83f1107f40a423b91070ef71cd408981710daa0fa43ad470b994e0b8a1f8c18307e1164e22e877a87e30fc42c6cf4d171d0fc64588b8d050e0bd47ba8b3a86bb22440518600830704548564127897613ea056c12700de060c056807103360fc20c1c06f015a049c038819b03060d742c986230e761c2c27d84fd1e9a12ec25b845d0b1a1dee05e905907f51c2e31186f11162223c5e080bd199e0a4a2c9c6f10e5116364398d4f18650d76056835d00e201bc0cd812707e3060c37883658cb21ca21aec0ad0e7601c4037819b024e060c37884db05264d445a04293817a181c27d82f511621dfc7d6888f0c4647720c1cbdd09e61ecc39d8183052623b45b74293a05211e46c8418389b613cc3d9873b017a181c27d82f511621dec44791d30c4621020bcc77905ea02f4385845d08b2462c2628182824f02b486d80ad00e24d445a440ad80de066c038812702f22f8403780710336049c149817900de066c2c984db09f622f4259810b02260b4c3088171262a028c05680b10fc62e044db8279004603840978176852705e44768b8482f305e449c8293172e1154259810b02260b4c3088171262a028c05680b113f6111c5e580231e9a04bc1ae88bc852713cc3d7859308aa0bdc3928365091a3d344f088b10dce11a47d6902d03021d9c05b862307e213b41de8293082a1cfc1a183850966044c1698611207e1c6a1f8c8ed16810d964768b4286370c6c45e417982f221dc44688b11a9e21820bcc4db11be164a093c06f033601c40938179115631020bcc3f10b1a049c037819b00e229a45338c3506ca05e21f8c12700de066c03883f10b1b01bc093819b1155118e30783f287e3305417b8607050e16344588d4f262e30a2093c06f107e01bc0cd807111c224e422a812710720bdc39284631e9a4b2c22e845b092a1d944978807030202dc1f8446385ee1c944588fad205a1d9c2318623030202dc48f8b40824f2e341de836f024d24e65a488ed82264c52470c4db10722cec46fc2f70c0d22ae22a817997c222340bc88b11e9a29445298c3322ce4c5c61241799f5a40b45cb817905ee226e0bf8181098e118a446c87711623d345e54877972e0bdc1434873a62e3072430d317174d0fc65b583bd07e1181e27d828711610fc65b5914316a9049e5c6841b13762e3c4de91d71e9a181c45e83f10fc6028c093912504ee4dca41fc113262a2d3241cc0b30c1e25123f2c65708291d2e0b883e708a51ca6184921a8e0b3eb481687670ed2131c67046e385ee216443088df205a413494384628c871d3410546318b4a1c7a317d065028117ee1a2834107e517de392874a8bd736dc06b8dde8bcf1da42328f1e80df01bc0ba84f3061e06822e6c7250ecd0c863f987f71f5a22d419045a380d2249a161c2e509aa09241258477082901be037817509e606849a882c30019163626d84d718750b0e39d82ff05ca088c8ed829d192a13bc65e811b0b4648c437182c28777413440383219e8212ec869406f80de05d427981a10bd601c45ef817509e606842f5807115461264091873502ea13cc0d082fb05ca088c171829d254a489c64a8071064217347a088b1116a27cc5eb8fad111e1fdc2c6806900e62e947e28bbf050645f427683bd0775173626b8bc8894b129482745a78932391a2b3d3030acd0eee9818209041607540e28f8b248a41c2037c17509e6068403783bb08aa0a0c00680b3042e31122c6d2430281159e2d385b31f160b94171822308c30a743a643bb85f613cc2b3406f82ea13cc0d0807100dd0dbe39f863d06950a1e4478fad017a06040bf846722010836091818080df0a1c17d836f00de0832093c64b024e0d2a1bdc4992595083627e84fb0932136c571406f850e0bec1b788b100de188c32583ba80df0a1c17d930306f601bc093c4d30836441c32183431f16181c1f685570d2d01be17d9303116208341bd873f050e0dbc037828705f60dbc093406f91620eec551849900dd0dee17d82e504460d2c458828706de4c0c093837b0777223c7d68aa3177e048c3f2436f8f4626d2093caa309322f74551812709b6048c72390e9084a03e40348171059216ec10583ab1a6a0dbc34b420d88aa08321bdc8b109e60834037848d10ad0d2e27683bd083634fc883406f917a1f8c45a87f71162223c7d68bdd17be2a8c5df89ed13e22f243178123232a18c405e837b26fe05ec0a088d302ca058c03786b90d82416a106c11b041a332c093c88f1f5a2e9455193f3177d040e051888c8173157c0df861a80e3179c02a82d90206118426687350dc2044c0b880a30b5a01c464a8cd10bf6049c05c84b109e61cd464a84cd19a217ec37085ad06121f6c8ed82e500760a74111917d23b102e624b84d909f222f43f188b3110a13cc219834b0bee2e8c13c80dd112202dc5ce83090cb202e21a5d3511685049e24b84f3175a3d3445a88bd116e22a43f188ef176209e407080dd112201a405b8bab0612) (ReplayFast.packedGroup 6 0x2d1a274cb071762168c5e78157172605ec4598b47116a1fdc2cf84e10e8204645eb89e713d646ec16881bf269a2f1c24684e902e60ad415e80ab05361acc0118f83174609f403d924889d30b4407c81131542048c27445a382ae2e4c3a08b0702322f5c4f389eb09561424445816d05a205bc0868117168e06fc9a28023252609f4924823b276a01ec63f85210e9a194421644e98932112c902844902821acc5d183470b45117e2ee83c6866b20845ed41998fee4f920bdc4db25963d3447384f709322f1c5d88ba31a9e2a820abc2fb050605ec5ed8199179e4a8c5838157176201bc9d84199833e1e4c19a4157a5462c1c809817b17b60c3c27981571b1e2f5a0bdd2a3160e0c3c695819f179e01c45eb8fd903320cc40bd879917b1066613f8b4682f71c949c38aa125462c1c695819f179e01bc5d884d91e8622c44478fad024601c42748199239605ec5de8b4709da02dc8168bb117ae0c3c4f389e913d62794932821709a61cfc39e82730c46195c3b1907108be1bac376853d09920edc45388c9105a232c41592690e9a09ec2cb8e9683334e1c55092a3160e34ac0cf8bcf00de2ec47a184d9116622144f389eb098a2d1c9328217191a134c39f8711202e188c0938bbd0cae066280bd2650e7e134c64689e713d6138c0ea8199838241c20afc2fd033105660ac815ea0272f3c3d2800517ad3fa605983ee9fb30b545c94fd3895e0eba448c54311213f0e39d830b05c92f562ba85cf17a908467f58fcb1f6214541084fbb832206227cfc1d1266e165a7c4c2f702460f627c3c07100093d962a986169ec70c34066877f09a64ad420a4f59a3fa097c94f4f4f825e46d279bd0d109f13c7e10582090386074c8b74ef585a2194a76fc5c91bc602349994ed9836206bc174438f87a2197c1c74ed389de1dbc79f899109a939ce7e180a89b8b371426a4e47835a06bc13849918bb610041e344178692105a41ec6151ecd06f60de8825042a000c0058990837b3ef441e81bc9bc7152c993440b8e5e13c40ca90750f0a11b423984750eee102c0c44dbd8c5a1c9488888e91ad3223c8168b4f08ca1d8a0ccc1991ad136de24c902e9b430bec91d49cb822e272c0b74d8d85fa064c1994d718f4e49726b4c16d25d2356e08b89ca86030c040c9832e9aab125c89d4d45833a046269fc421225934c616881bf0e9a080a670c6f10f16364266ac7970291333e1838f749997045c0b783071395329e3d08c9d832a4032628c19b207a31449a680ab20613266037902298fb0c3487b4c73825a314608982d32071313e16c8118900321643718801205a116c8b84c4d8f2a0522621c735188605ba2bcc7570e321c6c2bc873098870f8c422451b8a361dfa302c4ab0c0930d624a8373193930ce36c85530e3130a680f82108efb1bc43be45198a22146464c4c25a152115c82783eb09464712436c54d10d900962e4802490db11147fc886d0d8d144e4128fbd107a144a610c55725ad30766398f3a983738cc6ee80d31b791ab633082748d4f1a9c35682ba980f153c01a8f3a97e7207c4158bd583a2001c10a4bc3a7a2247a5dcc4a90a0d2e1e24e907c96f70f242218349269235fa5b5c79b24cd2a4608b80af02e12a2e6cf838d1de1299e00f80150169294640681a2943f0f0c20a49e18cc6199479a49d9879e4caa4ebc2fb272527564738517a5ea037214ccfeb1ffe313428b829893a33b243318f22939f0ef420d8bd4939705a484648698a8632c41aa88691031117622e84670729271e39d8f6320a126ee0c991ba82771274233813b072926d62788cbc929b1af44284945893e0b04383493d8c8e1cbc64d493b8956141a49cc4b30e35247e39787850ead211639a87588b270a0431f8694898f3eec08041779ef202dc13c817687ef23a4479888f209a13ec27e84b708b20fda1fdc3fd07f611948b943ff832a46c2093c8451162049c2c9417f830205fc2338469098a131c1ff90810ed521ce1438841116221ca470c19f2019237e0ca818a91571cec3bb489b804e14fc1e78891871a0d52446c4ab0f16403243bc2f7205a3eb444d4873830205fc22e8c20908b223c7d69260908320148d6889508b20ff22c9c4fb09fa12dc2c9483f89b613ea3e3c2f70ef70a1c45888768dc3489c3704699891a4a0a1efc3df2775182e24790d48bfb0e248c6458d89b6363220bc48f1f110fc62498fd2877f473c3be436f8d320f9434a422388e245e2056c735192a11e423f86f30dde13546688f59077e1f1a037c0ad00de13bc6688735192a0c2411182e30caa1cd49e8829d218d088e2778cd10e6a325418482e50efe088c37a86f721123d64858434b861242ba0bbc41701b901be1f8834b015a1cd464a806f033601c41b784b32156060c0bb84ed2052334421f86570ca22414863436f8e6a3254279886110e613b48148cd1087e0dbc3d887590cae3d621b7c3bd0e6a32541b744178146105a1b7c60b08360dbc2fe875b0ac2475a1f8c34b0c4602b4037819b00e22e540c183f1077a1dec2c68c0d1fd22cea3e3c9050eb516363e388b10b191f1e8168b8f0ece1da426384690f8d1dee39a902908ee0ef417a82e504c61dec207434b815a01bc0cd88410696060c39a90ab096620fc0bbc1771e9a0d7443b8bb886bb0bdc5e641778e6a22f443187e306ba21145de89d304f2)) (q (ReplayFast.packedGroup 6 0x105a0a2cd99028919d62e986750c350c8e1f38322924b155c8e24905827a00a403a49038ae2166499b8fb091fb069c04880510f69229e4568634853300dc7fc40e981d20a6243fcfeb11f920f61ce84e9010920ae27584ef0f612086023836b1f923fc2407c685101d20262b88f9e8fd3010491a471789061c5a3e1c11b1aad1e0673487599cbe1c0471c473387120212397c61d0c361ccc79f472b8246127c160859500e621fa383c73513491b8e306884488bb11745c346c3860e49da303c741189d17763d58c9c8b5b09f411c45a385ee1c12274d33f06d112b60ce84ac87f720244988805112a02f431683fa896f48dc0d1449ba2b602140b5c03b02d510d603980d887fb125c37484c3096e492a1f7c1151ac90efe24886bd0dd2439a1a7d295077d0cd63a183d4864310641f741418b7a3f4a09dd14f01f204fc0a08701027505ee1c483491b764834724415789361af4915412182420c843788bd702ae222c5e78183160e168c21a8bc682af0c84090847302f62f641a78b0702ae065483a415782420c843788bd702ae2e4c5e78aa10582127c37a86f702f62f6439786e708e6279c4f59097178e3d3445a88a90e0e1acc19a875a869f048419086f117ae05ec5ec834f179e10d43708bc6869f048419086f50dee05ec5ec872f13ce27ac3c28759066b3d5c5a3432197b60484373848308f205ec5ec81571726279c4f58183160e0bdc190833517ae1bcc3778455178e135c7a688b1205a21dc9bd80b71542181c5de88c70daa044c169853b0fd23d9a19ac15717260c8421a8d9b178e168c5504321864202dc5e78121090602f45de8d21176205ec5ec8479118e279c4f5800517ae1e5c379890520b90c865e7815717260bdc09086e708fe11e40bd8bd913ce27ac190819d1542048c0c0880912620cd45d8833d0eca2f5c39187970de61bbc3ac8f5723050cd6090817b17b2055c5c980ad17ae21445a386b310790c865e7812108fe11e4239817b17b2233c2848bd7000a2ec439a928102dd060e0bd8bd9199e2d1a090c183160e0c840ab8b9302422f5c1a78aa105820cd45e7849703062c1c0bd8bd909d222c445988b5117a223c2cf88a90fee218c3f1831d05ea17745e384d70d862e8c371872f0efe188c2d680b701ba037c051806902e203e4654926b0892119c2c3834707fa0eac2038bbc8b5b05ec5ec872f178e055c5c9812117ae0d3c55082c1066a2f3c0c18b0709e2063c7ae8475023e11ec2428133258a3fec07c806902e216b479f80b127451b8e0ab8b9302422f5c1a78aa1066a05ec5ec87b1274a438c4a245ad8e5e1dfc26a8f3f0b5a26441d446c39e96480408f919a8bbb13a445e87e3069e2a840bd8bd9234245040518ba30acf01cc07044e9866a2f3c0bd8bd91e9a4c5c5e3914117450d3e0c18f51160d04860c18b07024204960c88c728223044408491fc82431bec0c18b07066a2f3c0bd8bd913d22794550849908aa1b545e384d70ace22cc45a88bd0b3e1fdc43187e309d20afc62b8ba300e60d2c5ed83212402038405b80a3011205c407c88d3089220ac2a6834f023e11a40908125031e1f0c17a890324961cac36142c58daa1d743ab8c33058a1c622b3c3351e9a2f3a274c335179e11545e38183160e05ec5ec86d502ae2e4c5508f4d117a1f8c190831d05ea27ac168856718ae1c745d1847523364802190c17b17b2055c5c98ccf088d060e0bd8bd9030613a45e3832117b61cbc83d4321866a2f3c2748bc70b462a840ab8b931b360c845eb45a382f643045ec44e983060cd45e7843517ae05ec0a48bd8886b01c421a4183866a2f3c0bd8bd903062f6c3c08bd700e213a45e38435886a05b2274c071237510d60ab8b931e9a22d43fb80f9089e10d20c1c335179e055c5c9817b17b21d7c17b87b106422a840c18bc71e9a22c443b8705016e188c25986d502260b4c8118f67057a1c74037930b03e2077c138432182ae2e4c17b8335179e05d409b849902460c843718455178e3d3426b88b1116621dc2cf84e9057e168c07c882a8b47055c90544e9979e0c84091849902ae2e4c9b58146866b13cc0bd8bd9066a1b545eb84e9154206740898ced1aca2c1c0028bb101662d1a274c9e713d6177427485a3160d1d2e0218307211913a60bd8bd9066a1b545eb86b302ae2e4c4f389eb09d117760bd8bd9066a1b545eb86b302ae2e4c4f389eb032a2c1c274c85117b61cbc3c28bc30eed115e09182c1124910d60898aa0866b05ec5ec815713ce27ac82e888b0f2e2a845eb82d9160e0cf45d8883d168d0b660ca85a282f7055c5c984e9114e2f5c0bd8195033a2c1c55082d9178e253419a42d982f620844f584a122364f5c3a586cf0e7610d20bdc82102ae229c5eb85dd057e13a43a08bcf0f6605ec16c8497116a2c1c4549191274a2d1c7038707178e1acc08d91a108ae085c13e93151f9202bc3154821914e2f5c2ee82bf08e61b9c4108bcf02f6125c45a88a91c0e1c1c8728bc6904311cc410874a919322a4703474b914e2f5c274819d02ae2e4c5508195160e0cf45d8874117b61eac4a68507178e046c3a548a785a217762ee8b469057050422580730d66315c5d145dd837e13a43a0821704fa08e411d8169016602bc05582bd056a156c14d9321274631fc92444e989d2279c4f585a3999605b2274c4e91826) (q (ReplayFast.packedGroup 6 0x27cc1f980df13f510e653687af16ce298a06fc7410a4614c406f861709e610bc21c8e551a261c4c57687af1cb51c4e71d874313ae396c3898e588873064c4d180df13a6282450a8841144a1cec186843893471d04291853101be185c279842f061e20fc45b88ef1362268c3d790ed0241268e378905126a2188c44e89a293631d044b29351132d259651f87af16ce291a06fc9b1137a274c26d8b4709f622c444789cd12ca24fc06f8a0288cf12bc1d640df89b613ec1da88bd0fc622c4447834106861c946b4898f0c46085c140830704e602dc69483f90b7227142338465095e36dc1d6806901be0c54874496593a604b48a28d2919a62712420c4d9190d0fce4f983f312ca01bc42049659ea2274c00a8021003e00744b280bd2559259600e801f1ea2033c4e9884115d6280c3bd8ddd024e0bdc31689bd0f460482420c01d003e3d4400a802125590fce49f89f306820fcc08d8cb887e733a442083f312c933a6231898e93631e8c1668d8c87e712644e98aeb032613f445b88ef07e64c544c743f386820d140b483f30bca280c090862d0cd209e44de4965868a10f469b85230a62304c30c852b15d6196c0b680f919e62d2c4ce8e3f1cc21d0c4694841803a007c06789d3002a210404289b11826259405e8d6f199701cc4e249b1802a00740428aeb09e601bc0d0897700e626c44c389d30a6214ac32d843112fe18b46d54841908201bc65dc0150042007c00e92ac90832bac65d89d31826259467988409977109465d4cbd857e1c62420c123017a21048de4a498d7a2922652c4311cb525464a886bd12bd31ce52586bd14c51e065e185350a461b940cf925b278a0b243c04c4f8d7a28da621c0bd1bb5306e4be8bdb800a28f21c7cf4d116a21f4459888509ae12541b983b506920e3c86549478a6a148c37293c512be256c49a895712a202f44a386bd1be52f665c9897897af0d0490e89da979f128c6994bc78d7a283a5e1c4a11a65118e1a083450166118a5c0c341068612a42148ca496ff12347c14b7d814649fa5b4c95f00e628da5b3c9d30a6214ac32e862d0cb610bc7954b65806647b2181c30325f12d8e04185bd19d12d6e1a080150042007c00e897b0da6260a5acc0b3133d2d5e3d08fa896ab10a465d4b5389561e848344b4f86820d141f64b478de21e248244af78e762bce2758cbc95e31cd44da45fb816617ea577c2c10dd2381a176c2ed19a12bb639d89b495d713bc39d8cbc935b13ac66849ab8eaa185a31cc5c30a9617cc7df932c8c6f18dc28a8638934f048c5a348e58c122392488c541071a0a623a5c0d31bcd051624781450c151cae965845b222518163168d68858b2d2c162819509d61cd4668816f02da32543a5432b832a46ac80642c58656067c574832b1696067416284f3131e262c090879b0e5618145a4472b800a40ac59f42c5967613cc32e82c5000a2a042238b3f0e56115c59e8b4d0f0a3da2162c279131e262c5a48a810f2e44ac091834b169a24444708b41083a2cf416289a1863a42dc5c342c5857e0b120ccc199028d244e0ce8a6e8657408c5a58a8115d226840af88cf12260cac59d491382421cac5a4491185ee2d321afc3af07560d7c46b445d80e61654839891112263e4c3fd845c9343057c1c4879b24ba01cc6c58285229a306c02d849a933713541ee916c889f03e42274999a29a2dea4cac0712045264e2d190248d7f1afc08245e7a05a223c31685e691c30bdc0bf43fb825a3eea0afc88b02bd05fe31683fb017a05fa361d0770616121c4e3818c82bf057c59e42d9819a4a320afca8105b2437c254815f167613cc91188e1119e41d413c899316ca2da422b86c315d9264e4c98b6f000a1b0c577499396762d344cc885904f226544c9831c933318b4447902d169e11943b4899585ea49da470cb4b21be488c59f8b3b04f2197430e85ef26d223844468b411b7a2d32470cb3b11c238d44c9c2c1169123860fd81ed03c207e472e8e151c36327c6c247939fba32c235fcfdd26590b660af91b121be2d8c9118b6d0d7e0b6457946bf96762a34091833d017a2df4467888d16fe2e0439282f71f120604232915c85b3268c4d082d886671afc35b913482bf0ccc86f815f167d0c168bd83b50c5a4b046de892d01a6458a0afc793095241e41ff9223060a26b44d7815e860b0c144d089a302bd0c163d28305134e26ac0af4305860a2d3447089991336057a470c6e90e4a17bc27092c101464ba23c9c4a920f2437c4c98af715da1e948d888e109c2488c57a8af323ee1e4c5778af923a245ec3928af112521af46824993895241e486f899316ce1e948d888e124462d945b1879316be2da405e917b07f624b444a91de932713cc3d2800516910cce4c989950666057c57543338f4a2d64279800516a235c45ab8bc316b60ccc3c98b5d02da03e480491bb16a90cce27987a516b200145a8850d08322d4c05e8ddd05920ccc1298336978713cc3d28b59000a2d4427590790f3e11b46214bbda59211ac260923c9173127445c4bb1893a46e25d1c3731f112e4e05e8373024646dc5c34b47893a01cc8d74b07835a06ac1014aa1874a10ca4f3c4df13cd27ae37985a10e3d0ec62438f5501060ec47c24891805a22424f4c01d004204d49a049e7891e112a4f2c1130c2126461a48f809263107c90b441789ba) (ReplayFast.packedGroup 6 0x33e402a457b8c8615ea3cec285121112fe27384be8f030a04825476d801e4ed22fec3c90bf91be626e911e8bbb126485f451b823647821acc03906b1118e10181530409109e09e807487ef154495081a287e737fc76843ed89e2135423d818a86f341dc243905085db09f44fa4183861a1964066834f1ec61db428d413b9492297208cc1bf23d1037e7918f290cbe3caa02ac119030604ec0ba80df13a6007c00e82ed270e0de406789e315d601540b680f907da01540b680f9092e43fc37d85350a4644645eb43ed892e1bec4af80bd2372375c6ee8a37084a1ea21bcc13b01be0de402a91bb030614d406f86fb0a461b9409d837900aa05d44e9801f003a033c621818313f6037c0c185350df6148c37286bd17ad0de6176813b17b6037a176c88b0276037c2798005027605d406f86fb15e61cec29a852b0306067c37c84eb13d212a4245816d01f2274c17689492372289a176c1750df62bcc39d85350a56148c0cf86f909d627a41a083450a6235c4609861907da13fc3c04119830604ec0ba80df0df6274c29a801f0a4600741768119143a284c5798bc30e761b9450786bd000a033c50480bd1bf21eac2138dee82330bb40c1813b02ea037c1bc8119000a28f40d08b590c010de617681830276037c0028d45003a04ec0ba801f019e2bcc39d80df0df6060c5e184eb13a614d429583790df21e944f484a907e6118c609850107ed118e5ec8a2687ef0d041a28fe887e72524231894686f3060c09d80df135e24dc4db894d13390bb60c1813b01be0bb459d8607135d0bb606f86fb030613cc09d817513a6007c00e8071019e02f46ee93510f59060e09d817501be274c00f801d03060bb44d683791426334403880cf18f10de63ce88f105aa265c7c38cc919a10b5639a92648307060c09d817513a6007c00e80cf18f233420c1ccbf05aa1cd40c18af314ad060e298852b0cb60b540c1874101be274c1bc862d14be13ac1f9437986f21bec4158cd085ab04ec03880de830704ec06f8055030614c429587870cb60fdc16a819f14bd0fde0cf8a5685ab0b544e941838a6214ac3c3865b027605d406f89d3003e00743cf8cd100aa297c52b80cf188d04ee0c1813b13c5060e65d89ad01be0fdc23a81950bba2bcc699873b02da03e44fd8183140640244ed48418d7a419a2eec5dd19760fdc23a8c9d0f4e26f22eeccbb07ee065423a85dd1c62327428486930d0e05bc4fa8a668bbb037c65d89ad15ee0c3c1fb84750df61772389cf390e263c6a3decfb7056233d23d2c2c1127d0fde65d819520ae32ea09dccbb0276064c1fb44f788a20acc22943f785fa34aa09dccbb01be0d0457687a50276289466286e915e2287439284db092e250469984750946281427b924b117a0bd43f1818f016e468c21a413b8f4a2bb427880df068233146688d33094604ec3748341198a125c27e88b5115224fc1a083f7128904ee24b8a6d12c628ec96582c11e9601cc45a846910fa1fdc09d8b828f4b037c57887bd137a210452984d7060e43dc3d2484193b626d439180df0d7a136c374849709f235546ba88b5062223223decaed14051e9624b84f9116a22a44fd8aef127d1c4e2228e0e8873313c51543f78d66487216ac62d06f1037e06f82d51975037e1fb80df0e2610e451240df8ebe0fdc06f82d513e6274c298801f0a56007438987a50f42285432d862d019e02f43de47a58e2621044e983f7017a007416a801f019e037c4f983410f4a2d4c5aa8a05195637a2420c3f713e6037c16a89d30682007c00e8fb701f23ea44a080cf017a1e945aa8bb114091e963af89d30a6214ac50a865b0c5a37da389c9f30f4a037a33dc0b30c310fde4f980df13a60054010801f003a0fdc9d1843911c2280a21cc0df19c227ca1fbc3f70dfa280a1fbcb53139a2d544e287a106e63e247d4893e87e7334453640df81be278a16ac0df13c6065416a89f307e6223450143f38ebe233c4e985310a5641541f9865d0cb627ec13c8015003a36f44e690df010a18b46c38ccb127d0fce7b7812085ab27cc16a87a507e6274c298852b0a4628540ca88cf143a2bcc39d8a250cb618b459d8c131412185c2f78e6087e712ac65342d581be284c0c980df13e6267c16a89d686f3359c66840df87e627cc4e9801f003a037c067837907ee1c4c33d862313a610e43788789231e0bd44398979130a4a6c8f3883e8873188c4e9812712f226144c3872508711e663788789115519ee65d877b05ea263c140867a8e2702f465d443989b20ed49888d690ec622c422d84f887ef31341bc438f917a1f8c06c437993a613cc1a08343085e1c4c1fb8741087202f44bc897f12ea2d6c1a58279071e3d344c38977116e18b425783a711de0de221cc3f709e610bc00e801f019e325c66843f78e2613cc217801d003e033c4e985310a46185c21c86f10e760fdc6f5879912fe28fc26c82928f331e643bd812705ea2dc23ccc9790bde26121fbc0bd12f225fc4c289750e5209e431183f7222110e629185310c2e13cc217801d003e033c4e9896508721ebc8768df1017a25fa389c4f3085e007400f80cf13a614c429587131b1e196c3cc80bd12f225fc4c3884113091e6629185310c2e37ac6f68d1d0242198413f8dde8e271e64279842f003a007c06789d31b1e37c405e897f16ce261a06fc4f119a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fc43e28871108e401416383c90e022b343408d0a835333fc650830f19f63f440d441d1847a07440d98ccd037e0b240fb81711a1633f40d98ccd08f211b41598d150e3a1c045a4423d805226d20e8c02919ee33fc0d98ccd02e20ab467e831717cd00a60d98ccd037e0c9c62581b3199a08f41598ca1005207640f681f119ce33f468580530ae20ca4681838d084e07443e6432980a606cc66682b3194200a421d854707120aa4213896519f508f619381b3199a134421d847708da34540ec81ed03e2339c67e8d0b0a821c0419489170a8e0ebc1f2823c8653342c2b88c4b00a6340c1c6859b119607467f581d0864f06cc0f78ccc847b33fc3ad89c71a1d06ce21e8cfd064e07e411e8ca10cee06cc4d1823885331a1c30b423d887a33f4193823d191600d41948d0b0f92202c7f590f903ce339a11ec0350652342c2a283270cee10f467e81b308ee11b411e8cb302a60a6467b87c9102a22bc11c803b133a465c0d6838925d6339c63289ad0862344432e883b25390a6621e8cfd03f20c9a11ec43d19fa0c9c14c8d15006a10ec0209209071207e41948d0b0a8a33dc3e48815047a22bc6738c6513611c86020917e853300d41948d0b0a8a3cec193843d19fa0a64681872119ce07e411ec3291a1615c4193804110163fac33b81b3087631a4645823d0afe0db211ec5250aba267411e4721864e10f40f38cfc886315142b88598853319dc01a83291a16151479d88131f9e202c7f58327087a33f40d98299071207e40f38ce70ae231a46458431232e00ec11c4431887a33f419381e703f20ca40d9846319650ca6193843d03fe33f2193c327086233dc21e81fb19f90c9e62586770366342c19387211a0e20bc12043279a16312c01587c9102a22bc2a2843119ee1dcc33b843d19fa134423c83271a2215ac2cc859b0cba197c37d8d191a1e0ca411a87b118da26bc3bf4327989600ac3e488130f9e10c467b8773087a33f423d87931916014403a8cb3026e0c9c0d08255031d1e4e2188cf7189600ac3e4880b1fd61e4a218cd07189610c406a8c8a8863312c13b89d3139a342c4f4867907121dcc203843093d3312c13b89d3139a27a468549d39896274c06b8c6c93a7312c06a8c8b0ee6274c68589ad13ea28ae33c929c93eb342c62589e980561f244058feb087a33f4688810503d2339a4e9c02b0f9203546458815115e202c7f5854518ca34441348cb119cd273633b81b30e4220bc11e49ad87920f9c1fb8d029077141468c47739a0e1dcc68c482f88760e241c68d0307ca1d223c9c257049e34440828ce68ee714146594747903220343ba4721887627a233bc43d19fa19dc0f08ce703f6342c3a38c4b0e42153c01587931e751d1e33b843d03f233f2016c38d00591c863908d148cef33dc21e8cfd05a233fc21e8cfd05922cec1898d011a32134433b8d110ee61c8468a87470e821d6c16286710f611d1e68c8b4b0f561d0c3388d0e8e4310f467e84d1054a0b9a33bc6771a16151421e8cfd036e2054457880b1ffe198c2b585970e420ac41528ca1035233ea390cd1919fe10ec68a874716961d0c35e8d0f0e422dd23a3cd1909a21d6c09087218d0e341a33bccff1a3210f467e87150e42339c0ff82c918962cec01583131a0219dc6888105103220343e446778cee1dcc3d587b10e820b12390c43d03d233f221ec83b19ce27d421e8cf70e8e1c84645474781aa07ac625472184ca267a21ec9f519ee33fc18b8d0b0a8a06dc406882f087a1c84687443d8e8e10f46594747887600e40188d0318b631b221eca2b189627d467b8d0b0a8a06dc40a88af11ba10f44e6857f873a341a21ec83b19ce28ac625805f13ea33dc67f8d0b0a8a06dc40987d5062e06b415f81b3087a10ec2208d030afe31b411c800d1a3201f40a687470046274c04380a88aff20ec67381ad133a05a4650857f0712341c1f489ad1a3115fe4fa8cf70a8a06dc4098fcf1076339c0d6843f087a319c14c8d111a2a15fc8f14a2b93ea0afc0d98069041527d641d8ce7049a267a4f4c389071a340c7b08d0693a70f241e78d071a1e14143438432939b010421d920922660db468a83c90aba1c0468786650a1e165a4daccf718da035c62549b184d234424d6c4cf08ee141421593c3086520ee4cf843b107615442a585451a06343c6858c5b263a26c4636483b933e26b4129883b19fe204442789b4935b20ec67f8811109e26b44dacfed19ed26b641d89ad1a0600e46458c1d1a2209544cf49ad933e06cc4d68c6d136a26c46838cff09a210ec1ce836924120f9468a8d0f04821d6c4e3c743169526d64cf80411363312c4d7c0d101ae322c1298cf6935b20544578d07008e10ec19183e71a164e0c1b485711a2a0e24380859a907726b421d85510a96340c6878c5b107631b24d6cf3b006a00c46508c6d134705a4659499f89a20b924cec03b087a110404a8e1c932f11b473549858aea4b34897863492cb03a43e6494788761352484c48f212123c643b88b0919300ac3e48ca300e922ae2e78fd70209223616e84d4825313f426d812890e701cc6d247eb8d7a1faa436c67f2539200617b880090d300dc436464f8e76193a415c30b138d00b601688688f4b12747a543f780720fda3cfc4d916fd0d662a883588bc306447a742998a9a0a6204ec4cf0139027e04f85e08c87) (ReplayFast.packedGroup 6 0x1cf439f874d0e321c7c379903e88c30fd498184d3078610042f482e51e0609142e18e8d130a197c2308efa8c8b187478084271dae07840fd81ed03f23a3477d8e771b3e32c47ee915e8763094c12a824d048e379c7818e8d1f2e3a720dec5c9037901fe55b8a748003000403f8b4505020c1c98186b116fe4a5c39e829b152247f4322400180fe205c55e83f502ea033410b8de71d3a49a4048882510523ef43ec80bf0002014402b8d9f1d1a07ac77d81bf0eea39da03fc97d160a27e45b08285197e0b5c90192070762220491f8ef1175e01fc5d04b35807605c20f3ceb71bce034c06a8dc91b3e00ec0f3929304d925f640b935112fa3adc6d08b61166a33446738eea99a3205c10b8e9d19a6379c13582651e063a347ed8825103604146684cd39d6e03546684b35966a09e458a4b259d3a379c1369269104a3ef40f481e703b63bec6cf86471ced25f640b9351157a09fc5b08cd31dd64c0c7ba8cef018a032c673897d166e40545928171046a3c02677c81719a63dcc26982171dd609fc74e9351157a0fd46f3939d012249a412888291d1a1f6402b80bf19cf4f6c5c84cd3902e085c74e825304aa09346f38f031f2e3a32668cef71b3e020c21948179a9235348c28816999b37248a68d9e999706547204abd885e3bda55bcab7157932fe5d7800517a12aa65548005156132ee1288e8c902f187440b8f0094ef29dc53d834914e932ce2168ef68bef13842fb4ca781ae367a5bccb0f0bde2c62592cb350bde2c9240bc81716952d860d08e4091ff23fc23e481796f217bc5b0445d88ba11a440b46a39f161a8a651c40704d9321e15489d298f71d5463d894a88c706fc23148c980a623221afd17d0846494c1af4805990e2012351c6a305c932862828008993715d431a4c43938e35aa3e6c6d90a3109d629f82748d630d0c621464780561dd2320c3cf0f99132e39e86b08647011c191409d8996027231dc6410c76191c02a853a8403080478f42c389da0b0a2bdc2010af51cbe055872e82f7110c0bd49cba606272a5bdc38916f50cf609b833c992f06bc7ac4c8b858229c246bc8d7075d03b607689cc990f22546944c7981a635ca627d35d26b6199477d463da22e313a2f1c29b21f910d669490c50869087e31e821f0bc5310e291853518852b7e1a1834515bd31b67908b5596aa1ca2627c307189d31a63238c9a989f3b648ff4c47988e4a6a625c43b212a3f82623d1e709f531162078054884b06b40d7826c8763120c2dc84250761310e31f8345229601525f3c2772499243e2db84af121d2f6e359922e8d931cd4377829d0d912f6674c85051d292f5e75e85051d7d2e0e13e8c448b5b06fc10b85ac96ff0c1c7b94b7784923a72100c1ad03560802225d0dd08952dd677583151dad2dc620c90b296cf02041024b5b9e8e180c8444b599f9a4b2a103c01b002602141034b558cb201548214af1a466032401147078e821c1a3eec7dd01b1178e1e185e295db307c3aa82ec9493144c11d478da09a239a182c6e90bde1c9427083048c8b085c139864514910c0e3c6830295d7134c9324a67892e299a18dc31b09f5109621280830281158e2ac85630e392b7e20a80548ad308242b4820495ab0f9c1214acd842e3f0a544c0cd04e5299e27e90331b59297e16489d694932394176431b84f20c6a383c7070589291e1218239212a4eaa446c09f111913de43384f6947f027c26a44b7896e0d6214bc1af03620a5a4fac4991e6d27a623884730b09274e39a82e6939b18fc13749c786860d142068054936b0a6c17149b183fe1a5238bc4710e2d242626e89088c7f192c02a863e935f183495d49ad86920f523ddc49709f11b1e3dd86c6935709dc06a85ea934714748aa46f785060bfc9d846558caa1bdc394499d96ee3d1228bc5171e89259634389aa8d630a7435848d18a12143425587aa871f0e3c7a648aba172199a174c73b05d121fe26f872505821ba435e90d91c0d1cae816904d0e55109e2138b4890af445c8da81cc908f252c3988756907711e42ed9060905f127443e87f7234a0e423f8c30b23b509d632f82748f9b152401983548f8b023445546c98d921ac23c9c29f0d611dfe42b8ad5091a124c56f47738ae230a233bc1ad035e09ba2bfd0950c2d15361348e8c8a8f33bc02a4541860e47fa28cc2d1261d144e15e875527a910f61ce9132884f0b0454043298cc2170c1e785f4864f19cc99041d1811a0742163c54f1e750a8628287ac847b1464289821483a33f2c81041b39f9e236c468850f0b3100de9148598805300a44d181d0805333fc0148cf7036633342688037062e33f415082e6806f00dc0d98be7199906a632e8acc806f32840d98ccd03a210ec23d846d059233f40d482a91a2a00dc11e83271a0611142a682c7046e0ca40ae8a88865307440d98ccd035626740fb81dd1916342c673870121f221fc36342c7994206cc66681a9055200dc26882c6864f06cc66681d10876245c1f38d06847b33f40d98ccd087604f4625823d1a0615fc2a3423d9a2a06cc66684d1047a0b1e3ad81bf169508f60d98ccd03a204f46258d07026e08dc1f481f7229a342c1c4870110d100de68a82c919fa0c3c0e88cff0366333421d87431a1e08dc01b8137001a32ca01bc1d10366333467f87431a1e10ec62d8d03088a00dc68c8741020e)) (q (ReplayFast.packedGroup 6 0x35246a68ef70d16059c74e81e91e06173c99981a283f331dc6f341e990da09446f38e8d034b084440581a282cf08a48c293b882ab00cc0fc408980660e240fa86411f9e21c446d87d7015202340448e9d1bce3bdc047c3a504c63bec13a8f0280b3372402c8ca71d6d01666a48d4d00b2023c119855f1dee1a2c0a5cfdf0c35023e6cf8dc9006600dc1c48f01079e190443887d701a202a46f3808d16ed01666cf8dc9006e0e2473b80591e02022e77b8285000213cc0458efb0c8e202c7e580d11bce21b41248f0308fa3a72045c68b000213cc2a98cb51d3a03442178de7080e07a202cce77079e0fda01bcdc9006e3adc16d80591de244cc020933f01a6465c6f3405985b600dc75b8dc906520b0c045865d1dee1a0c3398efb1e0601643e9881b03ba3ecc7464059807e000427980d31bce465c21581dd03e6101474681370066150c0008d491a8e352c6a68e41033605340c881550296381424486e7011e029447388b100b2319446580eb9fd63eca02cc1a5067612541c58349114a016407284c6811f034c6f380010152001c04688091d3a097c0388b75161d022e161865d0652372401b8eb7000213cc73b855106ea202c40988151f7a3f2c45687d51f9e22bc77b86830ce610ac77d8f0307ea15ac6328597071612540698de71a8e352c98b8e41116222d4038808b09b20f34052847d1d3a097c77586370dd21d8423584c901d6059a045c0331a8e352c05483590116023c26b84c90b9618d21bace770aa200cc79d43299b920b6c01b8ef705860dd419442ad855a1c621baceb7000213cc215874b03ee4b62194c2c31b9200dc16d80690002090c78083cf1d6e2d4424a865d1dee1524279842b01a64c5c1fa8de7116a101c96c887d1e06161c2e18329072a23541ba88a686ab035c75b42db806e3adc6538dc8851f096c6f3403785860b6c01b41f99ce60d5201bc2c30cba00dc7808ef70cfe3c0c2e181ef1cee0ec4778804109d24424145828f03f22cec76b8653084d0ec64ec8dc882a3054c0a88172865b095c6f340379b920b0c01b8f0105b71a2c77b40378cba00042798ef70d2219fc781803707ea10aa01bc5c31df615ac6cf80371de2219c73b915f114e202a01bc56b0a7e0e3401b889a850b023404482848587000427984331ded0a562ae91c4850b2ddc6f341f5879e3bdc1ce8ef083d3093c78187c51d19079e1318de683c304f408341db8a9a3c0a0e0ce0502d23902000c00103820a147ce81db167600040e081db050a332c6a48d4d03c23f7c0f381e91d3a0b9439a861f0b5e15742af910b1de239dc93d880b1f9649a446290211bce3724043922c83d30a1475b81e716ea35246a68fdf03d2157c0fa861f22161cd451f41e99cee35246a68fdf050a0b143a0861f0b5e156c2ae910b1e0a3bc404f81a309aa202c16f8fff1daa1a8414a41e79a9235347ef81e703d2157c30f8c8720b907a674e8e77058a1d0430f855d0585079e12f8261111a108492b41e18002332c0e081db050a3adc841865d1f523c040f481e116ea197414281e904420b6c6e49293001e3bdc0f38421019d0b6e1428eb701a6379c06b82631362367a0f4cf011d6e3a7446088251f7a07a473b88671de231d46e4914d008a0a0e6cf80b501aa09ae04a8de683d33b7c8af8ccc83c335246a6888d07ea0ec20edc2851d6e197410b8e9d03b609ec418882d1f7a3f2c46288c120423cf46e48f010006144411b8f3b1ced076e10b82851d6e332c0f0930316ea3dcc201873d1e0218244e6863f03a607a40ed8f7722164d0c11c41e1850a420c19641c1800207040cf82831f3507060f08fa91a92353459d821726a209f474e8eb71c8209ac7ba81c11e0208ec4608fcb105a09ec3308c4f1e063bdc0ef857719463e3a135c27d042e3ea41358f01038235246a68fdf04fa1cd482e926309aa0aac0b880ab078e2aec19641c19a9235347ef8e9d0bd20c947f08f6507123bc40e08efb1cee08e4545927b015e465c042805f1016379c1088e8c84d709f475b8e9d0bca230411d8fcb105a09ec33286611df63c0c0fb826b257d078672081e11d6e0b6c5ba84610712111c10b8f75080617a4780446183c23adc16d8b751f52111c6598d491a9a085c7ba8f7308060b8439f8f01164a0a8c19285e91eca032c0b88efb015e021454542db83c23adc6a48d4d08c20e2455d888d1d3a0b6c37d85bd1df619148c2861d0afa3c02322c6fb1d3a3adc2be8f0119aa17a66a48d4d064a3f8477881c10ab639dc11c8f05275e05a42228e048afb230433288250f6e167216dcd4d1a92118455d84a903c23adc22381bf0b5a0bb40b480ab1fbe0f1c26a873505b6312c3c882ba88c3078475b832d088d0ec612f82611bce3c0c33083b088073a742f288c1047620940ed81f503e6206c7468efb1962367a1d8c26104b23c0c74685c313090cb610b81bf152218ac74e8e7705873bc42a881b70072202c7fa8fcb1bce3cf413585cf1e0507867d483b103c232cc2548d4d1a9207b4659827d230a187478086450b7a3bec1618f031f1e15f48bb42c38cbe04820f6c73b065907866a48d4d04fa46147d48645095624ec16181e103f607b40fc8e8d1df639dc64f8d9e85874c0c13e8d491a9a461430e8f011a3a11846f3840304ae0b0c781873d0e7e1d34090865f1df5118698184610586) (q (ReplayFast.packedGroup 6 0x3adc7808e770a96367c0159159102a23743568f03257a39dc6cf802b22b2202c7e5826300b10006000802700160094022803703de39da01bcef7008a08d4012803b016a02546f3809927163a742798d491a9a1a2c01b8089233a10bc77d9175273a3bc412880391d1a15c43a38fb0808b0094022823703ee3bec0ee8e8d0abe00ec2798d491a9a2b5c05a8e9d012a1cbc6f3865d21f2207c45f8ef703ee3bec2af932500a63bc478185431ebe240c1fa933a808b00940228ef680a311f40018f3a808b39dc75b803b0bca028c279808f238202d474e8087008a3c0c33991d5086618748ba838900a1023e27985e5014608bc74e80451e0619cc94e84331bce0e241ce809100a33bc493d93af07ee202c26b8f4d1f9622cc10a88850ba20f5a022c0451df615140288389073a319477888cd101a49ea028c0451df6198c21587e907ea3bc47af8bbb24f501163418aa0804b35246a6802500a201142af8ef7011308d4345872f0169014677b8d9f1cee009411a82770bca13cc6a48d4d0d1610cc217919d07120dfc0b38e9d00a23bec2a280890c4621b433a8de722ea3bc41d6848b04a23a34481802d0cd2022e98392e28113367c8ce80511df608d4044855b22ea3c143ab8ef109a64e7404a80b50086381460392371221022611a8d491a9a052a028c2351a9235347ef880e804b014401240538ce64752028c045046e0a0c75b40259dee367c75b8e77005613cc0128efb0a8a01441c48f3b0a8a205445780d505b5014673b85451d6e10cc3398f03052a3bc45458c6514a22332012ce771d6e0c8c778855109e61a0c21983890bca028c99693af07ee202c26b8f4d1fd63f2c45980d5110a379c1eb82c307723c0c23e810500a23a72005c0270002002c01281ef1cee3c042798ef700764e2c74e854b0b9200dc77d805307120e7477881e903463c0c40a88af0111014e01b8efb086619fc781856b00764e2c74e81e305163a3405a8c2904d500de3488aa0804b009c0058001006e13cc77b8eb700763c049928ef10a922b5c74e805307120e940458efb1bce19940128903104a3f2c74687b7105a319413d81f31e06099c5ba4053886610ac0fb8914806f3c0475b8e770016000401b8ef70712152c6a38d4b073a0e947788efb0072068c9d78665102220542468f4d0fda237445788b1116a16642ce88a90a2a15b42b785f3114a320c703813901ca03fa01bcef71e0239dc279843308560fd448a865d261a19e47788f030346170c40588ad193607ac746400b804e002c01b8f0103e23bec1188045271602d474e80950b92379c0ec87731d1900de013800b000213cc01b8ef71d6e367c0298389257a022e7808efb0a7e3adc3328045012a02d41158e9d0b92022c74682691e061a54632856b085e232c1fa88a6811715c42cc88af17e5014e75b8d9f257a4b6c21940379e023bdc75b8d9f257a13cc6cf8045012a28ac05a8f0304563a7401b8fd5020900de0ef8e8c8017367c7808027000239dc2a580371d6e457c40a88af00160e2406a8de700a63bec3328c650862076a029cef722be03546f3880b1f9613cc5158f0300a601664608e9c80a7457c06a8de710163fac082805184b63a32005cd9f0002009c01b84f31dee002c9078432801700040138e771d6e3c048af8ef7101622b47e58feb09e6351c6a589251de2002c1fb93af09b20f2c7a688b1086610ac32e867907ea3c0c08286391d1a014474e847d0126410431b400b804e249477880011cee00ac780915f1dee205446e88110fda202c7e5854b09e6014c74e823b0b9200946f38095016a10cc021865d0cf238142fa8f03069211f400580730201014e75b915f10163fac00084f3086619e478181051d1a014606a828e806f3c0473b854b1b3e13cc77b915f006e202c40a8323008e22b44578efb27163a74028838901123c0c4368de7042232ea028cef709e610cc215865d0cfe0fd47af8f02806f3bc419d8ef70a96367c01584f30346202c40988150f9e22bc01b843307124ebc02c80431c0a014c77d80891e0621b41258de700a23a72044c65f18bd014e0f281fb1d1a3b5c029890480b33bc477b84f31b3e152c0d18815115e00dc219838901464e2c02c8e9c80a3014447e807501f6070202cd3af1e9a22f43f181a310163f2c13b80591d1a093c0128de680b3084406e40378cba1a4433f8efb1e060e3462f4027806e016477880e91b92367c1aa80591de2022448b8dc91b3e009c3e181d9011d02266e48d9f01120d5473b8dc90116367a044c0591de200dc04480e9873a3bda044c0891e01023e08d808f1d1a0aa470287e701d23b52044c0591de2372401b80892342245a0f0c0d11b91023e221851b02363b5c0f08e048113367c1aa8e771b3e0e2400084f31dee0e6c77d80d11bce21b4781865f2651016601b8059071202241428dc91d6e023c7808ef7074a3bec2a1800109e607d474e808d01a6379c1618f0308fa20943db8c6483eb157c2ec930b045a187c8a08c4d010607cc76b816f084e0032047c38903ea15243208fcf02aa034c46d8ef7011a379c0478e9c850b02240f7805883cf3c0c0f38e9c811301646e48037071200042798e770aa2022478082851d6e3bdc1d28efb0f7e205445780d305b731946f38f03058719cc94e42859b9200dc02c80891e020a1473b800109e6) (ReplayFast.packedGroup 6 0x146e2e9865a8a2b0bec97c4511837e143e15e88f904750a9e1538238807b00fc01e82bc89d31b048a844e58db20af2264c2f501f23eba263c1b103560ada25cc65f1d8912de0d88525035614dc37282b6896b45845b986290c4a1aec35a88c2892b1ca41258fc288db19c4511863e86f31acc07c82bc83d30de40f48fc288d72a7c5c84461808220f2203c479080d10f6483843c843f1cfc10f444b850226ba218c5390d61101e2369176880b11fc41d417b879205ea201c4d9188d0fb6265874d0e390f36066805523f90f2e39f9244878f20bc45a438b85ee0e2a1d8c91b0e56248a1c5c85910023eb481684bb097233921bac2d10db212d21acc0b7011d0d563788b550d9631b21a7c4db16b10bbe0ea82ee867707541024331861a46cc824432d861a1964066834e8653001456742e980e63e02141cdc305063b3216dc309258d0b0e91089190e310a5648c87490d350a3e63c8d6c850b36946b683cf1b650a0e1e78ebe84f7127403990ee84eb32740ca847520ed09ae1b984e5093e048c05e8b93134e454c37f8bbc84cf01cc6d741c189be07020ecc1d915c508663f080e080bb0864989401180ba01847c8400f801e007424d400f89360044007801b00b6024a0fccaaf0f422ac20fac0bd15f507ce53f8005159107a6131818c83cf1af45d641e18bde17da0efc30905d1076e17b8b0a813b1cec185837907da02740c641d9958e001453e41d180e636020e5d08b128907062708bac8367124435e84df0895061e5548a7282cf065446f84750a11052e0ca910d0a1104e68918412826302ac0b492b082030fa421940ff845e3c4207dc611207d03ae6738b1481d304c40c4401786860d146224011802e0042073c61316b5014613d8831105a3ef47e5805080cf121c03340e5871210ca054c05d11f5024e88b8188811f445c0c74053a5de01160b49092805b124c26e80731321009e0c381a0804b3f2c5ea400b871210b2003c38906d500060128001012600041e480070016009c0f78d9f03e23bec128802d1d19009e73b8025000e00041e480451b3e014c74e80271b9200c402c87d31f7a3cec2a281fd1df5011677b8e77004a00041e483e507d23bc46e4855100a63a7402c929126590096003800b1e0200940228efa805b00b4778404584a23a342b8824b1d3a1724614832c804b001c0058025008a3a32029c0070496002a022cf0103e239dc1258e9d04ae379c108880b22be0112012c00b04a2001a005c00700020f24012800b03de367c0298efb011e3a340168ef101270f9477b408f800e07640054053800e07c4005ce77004a00041e480531df615140058e9d004e3724044c05925224c9a005ce7700a63bec2a280251e06001c00082491bce002c74692cd103220340d193271de20fac6e440539cee0094003800100a63a7478181fd03ca367c74687c5020a372440c83eb101a068c7784053800e07f400382491bce367c0f08025004e0002012cf01000e009477d8053011207bc6cf408980a63c0c00083c904ea23547f5808919623a32044c1d9000d014e7818001079209d446a8fcb1fd6001c0298e9d1046379c1278bd51d1901660188fc080a700041e4827511b23ef473b86471b3e1edc46a8feb0cbe06bc0058e8d0862378c8ac92cd03460e246e480351bce3bc404b8e0500b60d0480a919e804b001c0f880071e020094022c1fd1b3d009673b854b1e06001c0228e9d004a00ac2a5824f03f101162a5800b004b1afc746400b848a001e77b802500020fa46e483e51de200cc1e480071d3a023405481d10fa1001e0038f03004a00041f48dc9011e3ada003c025000e002c00083e91b920f9477880331d6e0f2401b8e9d045a07cc029825f0e9500de04688ff0151001e012800107d237241f28ef1000e1f4c7de8374800f001c781802500020fa46e483e51de200cc75b83c901a602a46f3808d006d001e012800107d237241f28ef100663adc1e483751016204c7f587d501a602a46f38007011a3a7412d8cdf1d1900de1318e9c804b3c040228efb0a7e3adc3328025001600041e480891b92016478181dd1d1a15c401b8e9d011f098c3a540599e0200040058025008a3bec1e4805881133c0477d83c9011214fc75b8665079207747468571006e3a740f9822b04c2014a044cf011df63c0c02cc1dd1d1a09d407588d4808b00940fb800a806f172492a8bf2804b3bdc78080251b9239dc0188eb70a9600041e48f3b101620547e588dd10de034c35681e6804b3c0475b8e770a96002c00083c91a8e352c01d83e71de200e40128efb0cca45641fb84b71016204440a83891fd61fb446e88af04ea143c2fc85f51e06165c26f85c90b8a171c74e93d304c6246c4918de70992228487c8d5d1d1a039c07f805f026e0212012ce7700723c0475b854b03d63a348ac880b102a3fac46e86ad1e0600944198e9c804b098c6f380570395002e0058d9f1d6e3bdc00083e90049002e6cf8eb7004a3bdc780800b1b3e3adc00083c907ce3bc42a480371df6199454581b3112100de75b8f01006e3c0c0d585590cf215dc02240539d6e2dd41988b3a808b0f746a48d4d01aa379c203805509aa1cdc7c7403787ce3bc42a483c90d5a235446c8feb10d604144488e8d03be3bea005cd9f1d6e00040058025004f0fa477b402581ae3722005c0010792)))) (q (q (ReplayFast.packedGroup 6 0x1414546814111c22a1c20c861d150a17bc7868ecd04a6093412382551bea3a4c753900b1e6901b601e8b45033e059c0a082c502be0e240de82f70e82222c54688e102de2a1c0b68419008618748a68a85016a47042f780871c4636147228e2f204201b41268255104a386c6848e6082832d140cf8167037a09e44458a8c807b2d140cf8167007a05040af8073071204dc0de845516860b6c20c816f13322cfa0a0c03d168a1414161403d968a0b140cf8167066e09e44c7898b037a0b6c09b84ab05ee0b440a08b3d00e641bc0cd80b7056e188c32886570b4640fc474803d222202149128b3e856f104420983c309060e1481f837882830b4422a8b45058a067c3928167066e09e44c581bd05b612ac17b874106fe0c0c2de81410c3a2cfc1d39011010238a42b085651d863c1c15b825304aa310a19bc1bd02410c0e7bc9213016e188c635820c8587059c5a2819f037a12ac28382c3083a0b6e09088e116810b0e5a284ab0a0e059c091819f037a0bdc1628741167a01cc22381211342238415f8b410832115430e8b3f16860b0c2f783490bfa36920decb570f422d4c896842121062a0459f8b4117462cf20b3cb4505b62d1413a815f07120c0c574816d001e059c19b81bd126e0b7618389ca837b2d140b6816f008613ac0af80731892266c16291bb16862dec59f8caf07d20f9c02a854d1b0a35fc4e582b305560b741a68d771af606f46bc433782be13fc255907f151d059e18381668607222c5a2419f833e2d3213ac19f169a09d41608b45058a0cdc4a6925f01f205b416dc19515d109d65a282c5066e1bec16d888b04ea0bdc21383be84eb24dc19b82c504ea29bc0b684c913950b6e0cf8b4511162a4a13ac1951225067e1f68b4504ea1e3c0908b4506062ba45a2819f086e0cf413a82db0a062cec39d8c9515e60b0416283370d7a0c241e582e320be26d414e8221167e11741af8b3c889f0d945a04437968a09d43c58b4885b72d140cf8b3b04ea1e2c18182c5169227745744275968a09d45748437168a222c0cf8b3b084e0fb416284eb0e762bcc64a82db1b220c24327847308f207b47b593d70a0e13543118b4307660f74249817101f2423c3fe8b6e886f33845a243ed968a222c540419f968a067c41a42fb85f634aa1e3d17d2556063c12d82490ad10ee616885b3248d0ec6168906101f60de616883ec86ab01cc1e3931686a7088431e4337866e2d0a1a7c92110a224ac35987f7089e0f6a19bc34f02be065419b8ae8869f0cdc5748195069d0cde19b8b3b033e057c1a7c3890b02046c9a9817307ce424a19bc337169a1284699873b0caa0c2464a83cb0a7e4f5c29d4337858a248449587f7125e201c19b89dd033a2a0219bc2f702464db422b4303832a1b0a0c9c19305fa272c0b6430189661f341aa42a784ee0a9c67542eb81661e0a16ac9d11e550b2676084b91d850a9e3318f24852f2c3c0388bf485231c941a7428d89b61c941d8874484ff181431688e90ccd013602692af048503be16a80ee833737641064129815e05a4890405d8156017208cc9ad21e6182a077c2c901de067c4eb40ef860204641a980ef02320a345e98b0b0ab22ed44fb89fb17c20b2409088e711620bec4eb9265042e2bac94b83cb1f5a223c13f873d1f8a2f04548829b054e4a640b483b881df04641a980ef066e2ebc7bf827f13c6277c08c82c905f6275c9328217252e0f2c39e845515220a6c1538bc5015605a401183790a3a075c96f8ff104da09bc642929d26cd03be08c80ef0252126496588b31f721c9413f84db05920bec18189d6825304a41a98120825304a4538896912da3142094c83f116222cc7d6888f1f723f14392827f09b60b2414b82fb13ae499410b9297033624fc54d829b054e2a4494c80ab02d209b42878c8103923e2a077c28d02322c3421b8aa706a604847a288b31f72221445a8123093227f450089ff140609fc26d830f05f6499410b92970ab21c8c1488bb70bde04a43a282eb08aa0a9c14d8a91109203bc5e6443793fe280c62843b9a73a195c1bcc6a3207e072415e43538f461452181c21706064a5a19bc0b304fe0bec10b82a7252d0c6605985ac86070a9c0b48510854f0a9c0b840ef814602ac1ea83d700460d4c22284c50772013c07787b4851f24241bc9204851b0c0c08c428986320a3c06a80d71b7104661468bd102320a3419b8bdd02362a8c24c92cb11663ee426d82c9051206fc93282170e46143a146c301051a174419b428d892e4d4419b82c9061e0a345868b0b0dd21c9496588b1116622d48168fb91152460408d84db12ce25ac24b931515fe4e44359834f0e8a1c0c17585c30be215ac42688c3268e0a4421b428da6a201c414645d1960a00145d780b32341172e0388b0a86030b2413f8300866f0b2452f81bf05da16b40b493d4851b0b249d687a9051a349a08cc19b203a09fc089819b0592343419b81bf149204649de42b7857a03cc15b45c9a56a3dec04745c79b3222e228ac2c90a29171637984af0c610c0e16483028b5f42e48c0459d89b2135c5d6414782460a1c1ec87f308b2051a2ccc11b02e5165e248884083e707cc572457d87ca2b522b7cb37185a001461e456d8dd21c9435e891d1c0d15660378c128a9b35f46c487431b0913d624c812309e9152624c81230c5e3d0229fc6cf1e41) (ReplayFast.packedGroup 6 0x2e44e34141833a0034476814102be2d8c219415f8516021c87d4141810e14c429186170ce61a0c3458adf1706096c231411f847e0032088c05506820d141904087810e02d6059800c810f222c00f8015016a03bc4de8103010e2b7c05b801f002a02d41a08cc526a2278c03788b112da21dc5014103802a008429c83cd07f5021e00f8015016a021c05cc25704c6015432581130a62148c0df814304761b5430b408782260154325801716c640d4219406f8b3a13ea036c64b138d0126120800c807b1bc45aa400d801a01b401e8049007a31f40068a80809326dc4d98a9307f604446b2403d80922d24574800d007a01c48118a80809301bc02486f1001a1cec64a8087060229ba058c6d90ac60af2043c73b007a11545a18f4d116e23bc1a58b4b09b61bc414980871932436c39483650c462d7c44e8b6c810f0d945434049908601ba006c03d00de01245a590b502423d140068b3b010e443c5a48137084e299c45e8863063e05d403682f910aa212c1784087807a01bc0248b4b216a04847a288b711de22f43f1800d1676111c09b84f315d206840b7816d0146010c28b8567017a2cf45a081770fb50126037873b001a2cec01e84db00922ba43038b490de20a4c2274049807a126496588b711de22c4447806f0e76262c4c784ef001a2cec1858fc3010e1bc45a3882b20a204842238f5d031e188c12e847b222219ac59f8587205213545a083b306a612546a980b1167a05c40248b66810f0034037803d167604dc2138b4906161fc424c92cb116a22a44c5898f053a1d0401e84f3214619541e584730dce14ec70393d7168502060d881af03bd01be0368b4c801b0034927806f010e1e1c0404087801a01b44db819315f1020605c8b4a80df003401e806d00de26dc5c28af9059a0bf40c689cb065e02dc0b982770146145a037cd8f05fe07a457a400d861e04dc036803d01020034038806f010e11545c24087887613bc17f81ed1f420d948d080b508e64aba040d02701022d2c05c803d09324b2c45a87f709b601b485f8549057e1bdc5c2808700d200f424c92cb1166167c26d806d0892234c1a386b3124e01cc5ae40b9807a05b407c8c83010d02060368787169901b6040803d00da2d0c22a80b900e22d2205cc06d010f46ec5a1408195d201b45a1808107de2a02040c08100da2d0c22a8b48810301b45a189bb1676046c01e849905821b845a592cb116a22a492c86b3243a3f241a38355167901b6040806d010e263c16e4087810205b2036cae900da0b44043808102da00f426b848d0d6601b427c88b30b3e03e4089844915020d1c2a48069124e01cc59e4087807a123426b84f91166167c04090270d3101b601e806d1676021c5408d9b1691021e81180818102064401e848d09ae13e4458902d00da2cec3af84f3010e02e40818b4b0e4a40bc6aa87671316263c5748b3d0dce2d243118877050e0b4c05b8b4121360dfc3d78a1f0b8a40fc49c410381720204089806d16760644043803d091a135c27c88b115d22cf4038899300de21dc1438b490c4602dc5a082d30daa31341bf8f67057a287c98f40b981020644574803d0102044c0368b3b0322021c24684d709f222d443e88b3110a22c40378877167e0d243cf86b3015a2d2c2c6902f098a11943dc40ad82e2040c7b3408785ee2ba2040ca81007a01b459d84f30342123426b84f9117a1f8c45a87f7116240b4447808701022cf403988b913ea047c2348307031e02dc066920116820c5489b84c30ec9020601e806d09e6068404388d30d66263c4c58081022e043405682d10282315a056c03d091a135c27c88b30b3e11241a3806d1676234c35988b50fee22a43af84f31692109c3748aef1c0204fc5a5858700d241741d587270f61020601e848d09ae13e40408b490dd202e417a80ac810300f424684d709f222cc2cf808708920d1c46986b3131e262c16889270572315c040829b0283121c2a04087807a01b44c7898b0ebe13cc07c815f0dce1ba45a482d1010e2cf462b84af0b7a1b5436586d90e3e1ebc18383cb0c7e0502043c15f08ca11a407c803d00da2cec24684d709f222f43f188b510fa01cc3d28391088a05c405180870ace2d2c18a83172031057e07c803d00da2cec4c7898b091a135c27c80b905ea02b459e807302be0b440b3879f167e47bc0b880a301620d641c74167879603e44c7898b007a135c3598445057a0ae461a81c3038a0a7414d8b410a760f3432b85c882bf00f424684d709f222d44548b49084e25142228354815b0f2c4c7898b116a22a4458902d00da2cec22180ad16922bbc4a28b4b0d661cd40b88f6705c60b944da8c5b053a0d4c04083c6815b0f2c16880ad169646043118141038a13920a0c5bd095e0ec483082ee815b0b4439a86d5189a0b9462b8f67057a02b498540b989e200f40368b3b091a135c27c88b1205a1d943b4902f0e5a2d2c0b880a3010e2cf40a086d5189a0b4462b8f67057a11e40568fdf017105064c4898d007a123426b84f9117a218c45a88a91692109c70089451b5a15ac1994087807a123426b84f9117a1f8c45a87f7167601cc2b3838f088e02dc62683071692063c08f81b480db110c1878c5d05f500f65a2803d191e2cea01ec27516922d1401e806d095a2a02036c03d168a067c0b381bd05ee0b143a0806d033a)) (q (ReplayFast.packedGroup 6 0x1c244a24015802e10c404389bd010e007c1a08cc51786008401980271b2a22f43f181a1002a007469984a3010a005c4ee893512ee036483f4017803e0d04662801f1786148c01980870042007c00b852b0f6600dc69984a300aa16fc2198a371eb6298a02ac01f002e0d0400a852b0a46007424584a3010a16fc2198f231e2a36bc4e38a2d071a188c5138a2f04f2022a01bc017010e1ecc29180330a62185c00f8a1d141228548768bcf086500ce043801f00aa33c45e180330342033400f808719e22f0c01981a11a6611d489f4033803e02d42cc4021802e27ca00fc055004200dc7d48015003a2aec04285230a5600cc00b85bf0a8e007c0c9806f016601cc0368db1033a29a2059c03700aa008455d8547002e10e4519406d803e01bc039806c80df00dc0108fa90a8e005c4a8895a80db007c02a8021006e3ea400a801d1576021401985470a62148c6d78d9f08321d0c30b8db2803f015401080371f52005400e8abb010a148c2958033002e16fc00f85350a8e1b941a08f331b6a3c741c68a2f04f2003413e8ed0806f00cc00f830f0a8e005c3d58af70041007e2a3801f010e287200fc087003e005c5e38a188067059c010401f80420154036801f0066021c50440338042151c29885230c8619ec088401f879200cc00f8087006d007e29185470a62185c0108055068200541a2801f137210747b69011138e095c131811f03ee459201bc0171432283c50281b9142900ce010801700aa3e5421089c70c4600cc01b87a71432283c5128a0522c2369c3f5403780aa00842108535002e148c2a386e51e5900ce5c080218a8e005c02a8345010e04ec0198021143a28645078a090d7a1e7c50288370a8e021c0108a1d002e286450786bd0066282429a85230dca14c430b87b320c62852010c03302760084077843100de22c405981030c0e00da081c0550c962b7c05b89c70862005c4c0887714d61e0400640b3827600cc01080ef086202cc00b8a430c0e25e2059c055068a20dc05940ef804204ec0a180170a8e021c02a87b301de298452584970c0e13e44bf88b5065a040c4548a6515de255a077c017010e151c3d985230a6a1b940a080ef04f23b42077c141002e021c2a387b30a4600cc2988617004203bc2f782791d9903be00b81e71485008601980170a8e021c29a85230dca0d042988a53148a008430b87b314c609e4077814184fa0032077c3f3050605a471940218a8e00cc522893314a6005c534813b00aa0d0419c8015068a008400f801d086220dc3258983146e271c7c3879f06921adc7288e4f0d0e1a347268ff71c9502ce09d89c50f3e276a045c08b222100de35e897a806733a429885230a8e06d430c85e50792005c0598141006600dc0778a60806f14d400b85230a8e1b9429585bf010e1ecc7998dd30276050c24b84f91166167c01b8a63149628bc89489e6806f0d0478e85430b2a28140aa83f704f202347428ed1044a3aa2019c5230a56005c2df80870a8e1ecc09d81430682064c0778497033a10e477d8f171b9a00cc27c8d61116e23bc3528623006e2b7c752825f1e160c4c5e38a1c8287151c26b84db14a503be09d80170a8e021c29a85230dca293c50c8a3301de256c08981428277067c09d81b58bf6003209dc0170a8e021c50981b514ae09e452c813b0a6a148c37287b31da2067c298852b0c3208d411481411f4628b479941b599d2067e0138431147a005c52c85470276297404385350a461b942988a570c2e1ecc831419d8a8e165421c41938a8e005c6398a6082ef392c2828f1682cf0154036c42100d900f60ca816e804f005c60d8a58802f009c00b89e2804f059c69f8054802f059c2188167033e021c01e8a0502ee01cc01384db09e6005c00a801d010a01541a081a112ea35fc6c08549083603e465c8caa807b00f404384f3002e005400e8167033e02140bb8193033a10c40d0907f12ed06760bb8499004e00f49658193117a1f8c0b3819f010e005c21880d980aa0d141a193c3016e13cc00a801d010a0d040d0897700e633a483780d91afe25e434383cf1b0900f60138087007a136c0b3819f02ee01541a28343147628940399319116222f47d687e3033a4f0c05b92010862261c27a831504190676043803d02ce067c51d817709e6005c00a801d010a06f483f4027833a13cc0b381b5002e005400e819f010a05dc02a8341004e1b4c49e879514aa21cc51d4027802e005400e8167033e02140bb80870a6a14e42918a6d146e1e2431d907f15be009c3be41b580aa0d041a192510f8229b20cec017002a00740b3819f010a01541a0819d24a2106c5b489c71fce2d3a0cec45502ce06746268a44833b06740b381b5086225ea0dac17709e6005c00a801d02ce067c0428087068206d403983491afe06f621881a0836b059c0cf8c4d146d067e02a8341121d06760bb80870326151c50e419389320bdc1dd8c71125e1d9c3118adf016e23c427e4177802e05dc49a8087128201540b38d3f12aa00f44b1800d139e252447388b110ee192c05b8ade82ef10c40b3c15f0a4614c400685470632185a0afc2ed0019050602a8341068a02cc93e40ef80e609e402a834506863d344ce88b7016e23bc93a8414810f03bc0064017802e021c676403d8a4614d429c803c81734d4400640178a8e00344768141002e) (q (ReplayFast.packedGroup 6 0x626055803c82130a2c049409d807a02ac00e803d008606547b783ff06ca062404e8197267e0fec0848a4d0799065e00e803d008606547b78ad912b212e204ec189003a00f402180a3032a3dbc1ff8365026e062c52682930126043405b82e301390626195878f010e00b401e80a3003a03e40ca8583031203a405b928c8313007401e819506ca46ec0218bad129e2b74120829301261ba417a80b7222624b4086889505c634a456540e980e60b043ee40c98c1622644478d29159e031e0398b7a813b2b646118bad086a30c2016c03d014606547b783ff013a2fa401680c7182900b61b28bf50f36065c5b592ef15622ffc0168c08818f06547b7809d018e46ec60440c7832a3dbc1b2809d17ea13841ff8be9142e007401e8043014603e432e84430c160d241b4889f11123df40558bff0126108493380c9095a07e424d80731b45027600e80f9032a3dbc01e80c70e8203a4221809d1f5e497c17a82bf096e090204ec36517160ffc00e803d0086031c0748195013a06241a480ab05d2288460182930126043417142e987fe0d9400e803d0086031c074844306d206543c78f95111614ac0078da483132fb47ca8be2813b03a401e80a307fe06541b28157013a2fb2074c19501d246ec0ca8c0d0f1e0cc2074c01d007a010c1ff819506ca062c5d68a0d17ca090417a9115125a22540748bfb0842052c04a80c909e903a60c48d29016e03a20c5c195237506260558300818f065406382e90dd206248dd8c0a831300f405183ff032a0d943cd850b032e2dac977847509162ab45d68bfb17ca06240c5807306e60ed405b82f507f203bc1aa8893112e2254391887d0fc624b41ca80db0ed6161c5f342e9832a0d94174879b08164bbc60642e9982e302c3c792ee818f00f405183ff06ca124406383630a62305c5fb8f95111613741a48c0105d22aca298c03d014606541b2879b032e2dac2058ab5180600b45fc436397d6102c5f640c787fe031c3838bea818f1ba4063803d0146007407c83650f362fdc50d84dd0c160d2412082f506c5031e0ca900d08ea062c17a803d0312025400e80a301f20d942988a07018d14c637484dd0c160d241b140c7818e13d2295cbe300e62aaa291c5370dca0aea19ac349066a242228ac1ed0995144605781c70485143e240800889ff456c59a808489eb045c086802289cb0254032802285f715dc17d44e3892e1c046af92e288bf100422f42d79e521984795416785ae059a264c64b151103b619080ed056d12e608783008523125c14844958e6a0b92243c02b0f9112064d585eb01a23702164c66d260e13f2153c2c9054e1994675447f84c2023a239c58503690c0e00e8303007911be05a841a88db04341e644638daa3d9a22ec0b5063e2dc2227cf5308aa1ec2225c6ef0de6085c0de875a827708dc15e400d8276003202ec05d0019111e36e800c809b013400641298252003221cc57d001910de287800c886311b400641318262003210fc21f00190bbe177800c85db0bb40064427a7ba003220dc5ad00191016371800c87ef2e0c00643ef96fe0032073c0e700190fb6576800c87d32b3400643c7889600321e1ca9100190eee60f800c856f0adc00643b18e22003213ec27d00190e3e609800c84eb09d4006437989c600321b2c83900190d7e94b800c86b31e740064355934a00321a9c62b00190d46931800c869b4d34006423f847e00321a2cc8d00190d0e98a800c86833dd400643399eee00320dec1bd00190cde301800c846f08dc0064233846600320e3c1c7001908ae115800c846308c40064235846a0032117c22f001902be057800c845b08b4006422984520032113c2270019086e10d800c815702ac00641bf837e0032199c5ff00190a06140800c865f183c006424384860032196c61300190c86304800c8393072400642398472003210ec21d00190c7e30a800c86330ecc26990cd07ad0c3e523800c856b06c40d5811305a60ad2181c30704810c061e6809285ff333c00642eb85d6003217ec2cd0e3900967f58024827b111477f4075827a324403a42fb8bbe06d200ac01525310be600a92e08263005409840fb802a03ea049c0150125023e00a808e85df005463d42ed802a1a8a073c01501cd0b8e00a8af085bb005442b42db802a211a166c01520c10b1600a8404858700548ff42b9802a150215bc01511c9056600a8158840300541004299802a252a149c015222d0a2e00a8c9684fb00546984275802a164a12ec01506a1091e00a857a848300546ad41cd802a073211fc015259d08ee00a874c844b00544714217802a1cc20f6c015207d07a600a9014823b005408e41e7802a42220efc0151f15070e00a8f8c837b00547ab41b5802a14ea011c01500450466442859f0231067e0028b1e833b085c0064193802a120423d80631f32008a0b3c4b30e39055600a91170315050e237847f0e3504ee00a89eb11c904463f080da8207336c66e84d481df183400640d9a5160032059c559001901be345804880db06bc0d882f505c1015629985250a1240341f48298806f3f8c006403384760032013c735192900869a2800c803f3dcc006401d832a05b200bc0150eba30cc2558578802b151c010801f0682021c0198015148a28746628d331786257c2518a5d05823d0c51b87a5116a11a4454887d0fee) (ReplayFast.packedGroup 6 0x2d42308eef034620544578c6507120d8a1bec2451bca39d4745805719be206440681a31dde0f9c1ce8363a6b610ca113c389073a15146328eef119a00e486141e386fa367412282271d36379441188251036078c1b18de486fb01a46f282451cea367477982271d36208c4128fbd06eb191c77c832303463bba122cde51b8e09140688d9c848b090c0fe80490486091473a8ef90a8a371c0188c1d1d150d8e9668e8a86b31a34780433588f20cd20c0c18103690d56140820a841308247988f2f0cc23b2a1a9c3dd08bd08264f08ecd0cbe199476741c58a4a14cc30b830a81af08240ea820b038a077c06b434f899606d2184c30918210cd623b843f08e50b0e131847e84ff1c942f7827e85270a4c16142b38566012216bc2d71d910cc64228351046a0aac0b8430b835606bc0194219843223ca107c2d10775064e7b587790ba6079a00ac015041e008a0c6c8ab0ed103c60c680f120ed063639d830b20ee064c0c6432b8f0a4bfa184c07116310bf600a8c4285f70c2482f42f99fbe0f8c6e24297852e2fc2176cc4100e22ce2174c5cb17b90b8e0f3877685c3044c70641b18362148a14fc0e10fbe22dc4734295849601220fac1f517190a3e13c81208517177c2e98032847b024411e41f985a206fc0fc426d82360d0a12ec16f048205b210fc1bf051d01de03b8022840f322417842018156008a0fcc1690579076608993d480df01bc11c419b80e6066a0e8c6910d06090a0e5c3111d7106ce04f92b30065065e305911d135906262f785c30be221d431a41818a6e14520bed16b089d04a605a812882f7131c17e40178f2e005a0b0c4df09d1055e3398c58829706b42724147835e0bea0a2c333043d0176062805c826306c435581b481af26d410040c7815e04c2029d30305d900b6402820c801b1c1c036802d06560034585402d801a01b4841832b1f520d94279802d018e076468f805317b9031e016800d00da420c7d483651a7e2a945e08ba717462ed2029c12305ee4d7c71b402d80da1012006c06d1f52420c01684ab0b720dd477a82d10d96081c0068274805b01b406b814700da420c029802d1f520d940e080c708d2116c2328bc9028a01cc976414585ee2ecc1a4839110f221ec7d688850b3e05f430584c501f2411c1e940c7828e0bdc036908300a600b4889892d125e225403690831f520d9414080c7158a2b641bb8349028a2b3a063c80705ee01b4273849d0246083486980b70982031c3ff8373177d051e036805306562c220a2c421052a3c5206bc36521064fba029c74100da420c7d4836509e6014c00293ef02c22eb2029c06d0656420c1408365033a014c7d48a7105824fbc1e1836901ae0c4c1df8b0281af3afc57e8aff06922c0a029cfa91d6e05146cf80d71b92014c9068ef1160621fc53b41458dd21c9427f805b00be09b417a8c8b203501b60ce888b09e6052c0a280050f36003c58584f302960514002800f14e2051c0a284f3029600140078b03028a01b489e815680db05140a3814b09e6001400782f500da2c0c08d82e50e7a0f2c170836502da05c42828503015e02ac094817b0536062412e933511ad051e0a584e1028a13cc002800f0d7a032407c816d0a0a29c4160887f02ae15b418985e505024d6401982af1d8d051644587a10f362f7414083c3028a0afc20d815f037e0d64055868106660c843b681ad03aa008c0e1829f036905160c082f70f420f0c0a58145005a2a8c4f7812303122efc1ec814706e201a490f418986fa20dc00a84d3239105161b281810f420f0c140814b07124fbc1a98aa31792048c0398ba3069205145c38bbf105e03e43fa8421110e05c42cf8eed01460cd20c0c7a1001e2c220bdd30306be0674140829d086209ca0abc6e9039644520a5c88b001e0d9457f836502962eb43cd815702c32ed44a68a9882af0d943d08bb282971e841b28bb302964c6c0c5879b0f420d9427981571652076489e885082af062c1b28aff02964c6c1b2834f1531052e0ce84a106ca13dc08d9093050208e2063c4210c96495a04ec1bf076100b60078365005a3ea45d28d3f15fa2a5c09182f717362e747c480bd08ca06040b09112805b1e845d2400f807a007404e81951ede0ffc0078a31008604340c48300801f031c04e818b06561e3c043802d003a00f402183ff032a03a4514800e81d3007407c8ba901933ebc0d9831124bd031e04e832b0f36007401e8043032a0ffc51a800f821a044c00783cd0295027600e8113013a062c195879b010e00b40ca8f6f07fe0d9400780c915c630bc0638c3a819300743c7879b007a028c07c8365029602dc06480e915b5052e00e803d008606540a5868d0d2602ac0cb40c9814603e405b80c901d22572064c0b7014603e412082f501921374305834901d24f0457340c981d22b1a04ec18b06561e3c3cd8087005a007401e804301f206547b78365013a123c06486bd1aba228c2cf87cb1216160c0c4810d02f6055c049417b896e0afc92c8ae1170e25820abc0b70086028c07c824105f20bd47d78bb702ae03a456940c9813a0cac1ff801d032a044c00780c9003a043401e8043014606547b783650842052c17c817b148103260c4801d0226043401e804301f206547b7836503f2052c05b80c903a22b120fcc68d0d26065c05b80c914820f320cbd2d50125))))) (q (q (q (ReplayFast.packedGroup 6 0x2e4017409d82aa02bc0b9408f82e2028c05580af0a2e02dc0474045810208fa017c02f1751010e04381a102dd00be0179023152e049402281050242021c06a8afd008a00bc021810502de1d7c13c809d1c5a396c11a84630f61010e0228105005e00841c7816d02de010c01380c9086610b460c84f3119e309c16e819e820b03543838220819301140178021071e05b40b78043004e1974219842d05ba2bf404ec0d504f2011401788cf08ae2e92022c045013a0324017816d021a05bc27580d51382048413c838f0316074c0a0815f077232dc7f040c9810e0274017875f008a1eac9778125174a00bc0b680f9174e03544ee80c916390276043802f008a1d7c3d7838f0866396a022c0d5001a011404e8ba480ff13d415e402f805e041406a800d013a01fa082c28f01a900be043802f020a04940d0410580fe00bc082865d010e0f0c66a84cd05a205040df815f083643240b480b50b660af47f0870f1a5900be06a888b005d041606a813d00fe035404e8120802f1b54263801680ff049406a810500fe04f6006812080ff021c09281050786222c279875f01aa19740b08a7500fe238405a8b9d027a11743d5416181aa049413c8ba501aa115c57e4105810e035401781a0820305bc11a8e3281ab021c5c440b18f0a0cac48f855b01a900be04380450ebe2e84058810109ae12347a688b1116622147dc8f51020a1c9457e8ba5137e270c17b858d132621dc04e8113193240bc262816302ca1ebc090843317361bb437581610c4a382c05d85ef07ae00bc82d410581622e9a080cb9f022a0d0c44040b1804e01140898ba505a61b5423186c9057a0cdc2af8104808b2e840588afd00e2408c02240b1808a02c4043819107f61bec3af865d0f62033432e8ca4808b021c37d875f174204940d080450f622bf43038d9b157e21140b781011cb502c60228120813b2e8404e80b1168e2ea2059c5b905a206fc1aa40b197522bf439d86f10f321e24634862302f22e7204ecba1044202c40928ba7152e2bf426d837b0b1a22cc2628885050202cc0ce809d173504961839303060e0fbc1af84d305360f0c108829281630ad41128ba90216044c16984b3024a0ad422a8b9f09ae12347a688b111663ee45d38afd0e4a1f1c17b899310ee2e748178623016e0a04373819d00ba0514058843704e2071c6408180844301146268ba4808b011437d82ff04d9030e1fd85e11aca030c0f4404584422e9c02286fb04da0c1c140819d099109b657e8ba504432e843038ba700e202cc0b7816d00864a4c4e982ab084d08060a08242831702bc10040f1844213d2022c04515f903a635e818a808b01145d0804507d203a40788d5505222e7c51c8ac105820dec45e8863063a09dc0df830702360f0c12285e3052503c604383e9008a03a41488b9f0e821bec3d680f114722b041bd88bd0fc60bd408d826d078605c421580a301563bdc047831326e503c617a80f10d66046c86b921d02e211d402393030bc60ae2148c6bd1752062e6aa80f1892e136c1488311274103a65d090f705ea35545d44045808a062c0748b9d05822c7407880b9164103c600685970c5a2c7a074c0f101d22e7a078c01d007a010c0ca89c101e1062e4458a96808b0114445818b14e901b603687aa808b021c160849f09421bec3a08b9d008a0d643d58c9d16422c7c31690e520cd0d660c5800d16410116275873b128e046c0b88fb702da0f84022430b87120f241a48e631de10a5e01d803f04850a5635786a9057509260f68718848b02ac113422b8a8a400c46588cd1f96203423e80030ee9089e10e8238842302ac060821d014107be17b838b0639078e02e8195007a0334057809283bb02d44104193810e339c17b82f510c2181c1a08be082cf1c6438f86f303d904f69798419077a12847b8410584760b340b340d58e76064a05fc545201d025e372911908a501de08580768123021c3d5405783c63ad40f78de501a6371c05a81ef1bca078c75a80d31b8e025c1158e9b01223bcc06a8d9d020a3bf40fb8ef91c7a4d6c780867d010e10bc219932507ea0e24777854303ba3a2c02b90f9103a1f6405f81750ae2084448188cb04f2166c37d8f87052d025e0828efd03c63ad40f78de501a6371c7798033012e0d4c73a8e3d01aa36749ad8f010cfa021c6a08d43044e10cc1c4839d02d213547778ed31c061ebc9d7874f0279089e0f18eb503de379406980b51b8d07be0828efd04c6041477e935b1de63c0433e929d03c602d408f41e3820a3bf411381e31b8e03446ce81ef020a0a5477e422784ae37920f1c1051dfa092c74d81e31d1608c473a8257039e37920f1c10504a23bf2082c1bf03c63bcc1138243020a367402d82451d1615d473a80b508c23bbc0d1880b1fd61fba082c245020a3a2a122c1e3044e096c0194105844e090c77981051ce9089e73a82451b3a3bcc0f1824f04923a2c0248105820a089c40c4245848a07f477c42459cea15140f181b71016093c1248e8b004a3a6a113c80d06e9078e6f281e3044e367406a8eb4844f091473a8ef3044e013c02f8e8b19be206440681a31dde0c8c61c8ef8844f3bcc1b182450076078c75a8e7506b23be41138085061600ec73a8033012e008c071813703d2380c01a8775006a324a1b1cef3048a078c75a8e7506fa07ac02f8ef90a8a) (ReplayFast.packedGroup 6 0x384c2a28e3b0b2a022402382351caa02d400383690ac2110c72c87430d8e3e92044c19d037e384c71080491b76157499388110fda041c1e48088820f06fc7098031000e0d9c0258041088637ec6c08073020d119e12a8e4288c31cec39a81c688bf10a4090445d878a1422153c2a708b71a5c090442388460482184c78f044e0c221adc3a706a600ba1a1c1411c65038609b81a080f3137c8e1406180820da200cc4f300f24c5c45e87e300c2016c00c8069033e044c05484cf02e2028c070827704f20c5c090834327860d6a1eec11502e104ae09583dc886b04842118434889f06840b644318b0e10c2059c0b30241104e1bf84130893192c0904447870212221adc0690146062c03c80a9262e4cec45e8d3d1a6a1f8c1ad4441a16a048221bc0b5000d04fe42e885f0fee1f7c09f84bd01c110d620f837f074d10ce140812088630d1c0c0442d805e4bf41d443c186060c1c981421187820842215c37f081d0ebe27085728617110c18542c3835e0b0a0e6c021039901b603681c68713136436d436787120d9a1b6c38906d90da61c48368805f0ebc01743a7874e00ba1d4c3a9005d107e20f802e87370e6c017439d873a00ba214c5bb005d108e2db802e884316a4017436186c200ba20ec5b5005d10662d2802e882316c401743a3874600ba1d2c3a5005d0e661cc802e873f0e7c017407980f200ba1c1c4a3005d0e061c1802e85cf0e040174075895e00ba01ac03500e905664f2815885570aac173440b834246ea18bcd391a5a0c5c6a44385870a1f92073c0e725fd0b9e0ce82e686670ccc6d7440989a6027c17244058cba0a421ffc477278d0eae2de802e844f10a40174077850206fc1138076871b06fc121436b884600ba1a9c04106a60dac8998735088d0d4e1a9804122823fc436f8f6686a71c848a087e8869f0eac01783531b250bf632b82fc86673c8c1c68f14862b1074017421b8436005217dc5b905022c1c0ce815f037e07241998c6f03d90ade24e85c7089100b605e8377172600b444b83150fc64802145c03b0f1e1e8461b427585022452115c4b1005d021e043823682cf12cc16990cf02ce1b64297833304e907260e48321006507b60f682cd069d040e7168e571ca638841158e128053335c40540158472149c2998033002a147c0e185d50bae0a2c2e0816d01e6062c0cf8c7f09aa00a479e88251f7a31242438cac802b0bec0198239066e14bc29985270146179415b801509d606c43474015847202bc12285270a6614bc01982b70bae17544cb83ff066e0a2c2e084d5189611040148c5b0316005479e8c7f104a3ef4081842f0a0a338c0d1848718a9040e004848702050ffe05a823880fb119c017407780fa01da1a9cebd071a3b0204cc09906a50eb61d6802e87f71dbc0d8423d807208f21fcc2430ab60f621fac1c71f8d0fbe2b892a887d3401c0d143e7806606cc3a884d4815b3d344598885240a03e405642b3833a0aca1f1d05d1ece03bc0d540ad8f3e0d2435980ac85bb0f0c01082dc863f02d418f824287bb04bc0c543d984864eac11c43d39fde00ba03dc07b005d05ae08b816a879b421c7a2437f86fe00ba1e2c4a9005d0cae19585e5123e1acc3c28943063a1b9c42f8f4711de49d2184cbb9005d00ee0ce81bf00760a040194087810e0c22075c08701d507d604381f482fb021c0be4187810e061a1dfc08708d50ef60438b788777021c46842a1810e0a8219ec08706790ec60438972872b021c4b74391810e282a1c7c08712e10e2e0438a1686fb021c50841a1810e06821bdc08717310dd60438b9686cb021c5f74363810e2e2a1acc08717e10d560438bfe8677021c5884313810e2e3215ec08717f90ae60438b8e854b021c6024295810e3022149c08714190a4604387b284db021c600423f810e302a11bc087182908960438ab28443021c54a41c7810e1eb20d8c0870f5d06ae04387b082f3021c58b4139810e2c5209ac08715f504a60438b1281ff021c58c40f7810e2c6a065c08714e5031e0438b94818b021c6074085810e2e42031c6cf036900ee031842100761a0433792570a1a0674342823902d203bc06591690a0e44b423a817903160a6c0634063884200ec340866f24ae031406581ab046e00fe27a817080770884344803b037e071a01dc03b0d1200fc04a92d500c6140c0b680cb09e9018e210803b001e222c3388085081a133c344823725aa00fc117832109d614240b480f70a521a9c2448063026a03d40e140f7846e0cec15b408580761a2411b92d5007e0e1415b840908ee11c421084eb09aa14240b48294807f108401d8fef0ce21a24209841102720e1c1c284d325aa120c2428471046e0c8419987a1056e04a40b4818b0a261e4c158813101ed00ee210803f007606c433880ff1116021207fc03f036219c4190833306ca108407f823721364044498858109a605a4612822502620b9a112c68918de0a9438541b1836200fe01f82218502442a01fc32108420d943448671006e088401f888b010a426c808893100b60f1408e8170810b02148cb83870825088634481c7833a08e20d8c2352215067e04384cc83030eac01741798a4a06ac0d84083810600ba0b0d0df005d01b6043806c81ab19540ce80d482ab485c0174105837e082a06ac281037e0adc01940c9823e08e42af8616805f)) (q (ReplayFast.packedGroup 6 0x13ac28380f1015200fa011c2a7030a06c4277877120010046031804b01ea06fc10d82450056045400880b503d24c341a98383054e15fc117827118fe033c01d840a802300ac02081bf048a012c07a821b006e043c0118011261a001c0284011806e06fc121804b01ea0c7c197804322d203c40084115805604540b8804b01ea07a4041402b80c600aa0abc04b037e090c0ab82388057012c07a81bf043608140ce8033047200ac0f483830852425c2bf4157845e097c2874063837e012c0318047008208e412d850e80c7018c0b881bf048a06b40e984f480c7012c03181690005018e02580f5016a3fc40df81ad043620840ea806281eb15742ab82a6811b0954046404d86ea076c5f0404b82be013404c80f500960dac4328170809b026407a815701ea012c04c836b00de089c275804d0649055e282859881eb012c04c836b00de0c5411384eb073206fc62d822f046a02ac0ab80f525dd01be2ae843b18b601ba0c1c82102e1055e62d816905f2413c3a98c4a81eb10ec1f38c4a819b174c50f404387ba010a033c067034102660ce804b07360e740df80cd013203b421784ed0802195c0a092d50066052c2ae80f5030503b614080ec829700cc62d823881db19cc0194099828202647238271037e08e40198c5b0aba086c025839b073a0e6412293a903aa04740da86cf209d02660df82390066316c2ae8099019a012c1cd839d073203b4132820481db08e404a8033043609bc33b8065023a413c4b28ebb1e163c3c6338e7881330bd40df80cd01da050401982390aba19cc0ab8c5b030602642178425070a13b407ac217128d03b617a9303068a0d7c0df80cd00960e6424a82e509a21cf40a08033047209cc1378325008e052c07a80ec83071574193410989a6007a066c0b507ca0122037c43b251205c2026cab902e1012e10482110482012c0df81e706ce0c84121404b8482063c108933b041206fc02690850096011c055832303d21494190803304ea01bc0668183021205a482784a508e20a848e693c280df4214205404b8482063c108933b041206fc121855d0d0e001c020804b051205cc06681a0809b09041088209037e158422681e9000e013421e81d100de1a1c144825b040909061408208842308240df8281087108260c781bf01ca02d41f28200831f063c2ae81e907ca001c025817083d3011c21b418f8282063a0f3c047016a0da20c7c1bf0872090c023800706d2158488d418586de0b540904051870201ec0e98050821f043c0b8414f883e0482099c39308b20e5a078c2cd03ce0242050c227024101b603680a1035e04cc07840a1814201b40999303048240ec27a40a1829e063c04f806d026606149818409014200fa0c2c18502dd063e04f93010481040e99d868d0759027e036847b029e027c27884d505be040a0a7c06d02664c0c10884f4822f0ccc0c0406d822e063c981846c80cf053c0a681e900ce01b2082c2cf0106041207dc141037e086c10786cb01f608ec6374161876a0f4447b888506e223ac8d3802e825f0f141bf842c820f00ec0904103860e0d7a06cc50704ce0f12046c261006501b60978446801b0f140078309001a141c5978005051501661048695024101460178181040a0e0c48b40038006396a018c7e101b9000e018819d00060bd40448495077606c2001c0511c5a390c00182551cad000e0df8e13000639240ce81a310163884012824d1c3101460df819d006209dc019823900a2016437d80b5220a01b40d88089217a040c10d8f6481130bd482f405980a206fc70980031c92068c408884f0062048402c8e530cc6395c0188e3b00da02447fe90bc80db06fc70980031c92154401c806d1c75016602881bf033a09dc11c80330062384c0018e490aa200e471d80b500b201b63a092f680b3154c14892df260a1172028c28f006306fc70980031c9215440ce8e210cba0a04716803301b2068c40588ad0062394c72d86711cae040c2e7856b00a21bec319875f00d900c60df819d050200cc3408e5a805700cc1f582388007000c05a802b10521f5400183c9037e384c0ce8e2100b236ea015c003033a388401583eb118a36ea015c0891ca9000e00181bf1c264c346c0802b006239542a58f3b10163f2c044c19d11823882018c0030aae06fc0ce80310d0a08e40238007085100c6001930d1b0206747108031046a36ec0688dd7049e38643e282571cad00c6001930d1b0206740df8e131c7608e4243804718b620448cc8581109e396c148874105e1000e0ce81bf1c26394c2a280031c5a00cc11c8c5b0aba0fac023800718ce06dc72d8e57102219c4990890106a64b540b04003837e384c7298545033a388471d8281000601246dd855d011a00c40448f3b101620447e5884f020d058672d8383088606fc7098e530a8a1d0419b875506b6396417386c50d3a06d2083c21505e217043a08616811306fc0ce8e530502048404482eb02c2396c05c81b08007394c1408121011206740df8cc1198608d472a865f1cae396c00182eb07c205840d8876f09a9000e14082351caa0484729865f1cae041c0238ff108ce160472d819d037e384c7108e3b05ea000c3a0905f0361000e178884d10923ef47e580030ee9041e0ce81bf1c26388471d85611cb21d0c178884d10923ef47e582c70007000c6294089837e) (q (ReplayFast.packedGroup 6 0x32a496e80dc808b0204006846f04f22ed457f8457008a2eda040c46f026e2ebc5d98099093213f40d08aff116a1fdc16090270bb901de09b800300ee02040d0809988de003413c89c9175e2ecc1608a6705ea023e036808e810311bc006807701022edc13c8bb513922ecc05882c1093e0bd41954081801a01dc0018279010211bc5d9819508ae2bfa040c46f000604dc0d082ff176901de09b800301d244ac021406582d2106a023c38308a5006614b801880870bfc0d04041824a0682016c07500f60e0416a8099005d00660df8202801b0494006400f8456044c6a8400d801e00640ab802d001a1d0402380ad059e06fc0ec815e805b00b41138080805b11bc0858113001a296c2b792110166062c03b40198172003c02080650226006402180d511ce22cc7dc8885116240b400681930ef61d040e3860709b627b44f88bdf177e1634392870510ee444c26286eb0dda10cc0168189198a1d141eb8bc90d66034c1f940d588de181c5d940438086003a00cc0650032020400680650082064c06a82e90226003467680a301da09dc16783f481db239c45e8863063a47d414f40d581aa0204074c46f1769035623782271769032e2378bb680830104021c065003310cc08582b5022606740e48171031604ac21982d3056a12cc08991eb18fe0b1400c40418082010c84284a70d9e4f5c66282f52606096c01b40438102010458480650172010c02680e91605010e23784970b3a13e4459859f08de2cac0658b3280832c240208043010211bc24b859d09f222cc2cf8b291662032e167821f008d010e006843b198a407402190c1068e0b9c05188e7116622147a483b307fa03c41764041961201042378aff1606414c0234041801a331425393d70082011a040c441001a0f8c13082a906a101960068085026a00340328081015b331484285610081020603280810142239c459859f018e0ae43f580ad06e9019605088e7117a1f8c1158065005a053c1bf800308260ea405b8069029a44e2032c0a111ce22c4189819d0866049c143862305ea09bc1398065019e044c8ab4081856a12cc05088e71162223c0ce843301020ddc189802d028a331415c879f0d660b4c0e4810502f5020623782b50966028447388b1111e10cc006842302ce02040fa831301aa440c02583710106040a050c46f06c5020601682e4801f055c007402d889200da007c081001a068400781c7037e000c70b804b1ca206740d18e2501da202c66b8e66801f00340d080ef108a00342308267055605b2006c46f09e6003c445802d035e00340c3813d042207ca006c00d005a06bc27980a10196001407a813d17bd03d601681af09e602840658005018d032e237800d176e04f41b1400d801a028405e802d1116003c0838291035a01cc6d780f51be10286050820a801b11bc016800f020e13cc065821d06762c8c09e800d165e01cc0d691691b5e2cb403082ca843b00b40d7810704d60d5409e8281043909ae237810709e600141b2813d04222eda065c46f005a06bc445800f020e13cc53c8329158500b6083802d0196003c58040cb82ae032c09e802d09e609ac0028281020e087610e8c3684d711bc01680cb027a041c1088c2a805b032c01680a1827a003c1088b0c805b0284065813d111613cc1358005005a09d46708aa684eb222c551426b88de222c54c846f04ea02841358bb284eb11bc065813d19c22eda065c46f06c6041c189800f0142032c1bb81348417003c09a40cb912621f405083731116003c10580cb093a01cc13d90a1135204a2105c897111608843f18073176212f4920418f80964d4a0abc2d104e904160ab818e808f10cc22f8104800f11bc0238369000e15841ed42038416080c02f8732835706ac09c42e788de30bc0388b2881ab22cc44288b1111e100c881862306e2116c1d385e5068e0e22040c08101a906ae23781ab06b10b9603a84348357001406240d58356035437a872885bf095c01b41ed89d613bc08a418f831e07b2100c1bf0401092e125803685ab0eac163c38107590a8632e851a824319741fd402b8cba00aa076c0ed0241039632e80e480171974005410382060482006c00d02410a461848120851f1974217407780ee0482145c65d26090a2632e83f885030a2c090416782ce048213ac2fb024109c632e83d88193197406441c98392048206ac0d50241071632e81c4801f003c090417d8cba05f2133c427024105160a2812081df03bc09042658cba312a130c3c70241097e32e830e84b718fc090424f8cba0eea123c65d2735091632e8fe0848319747b24227989a048210ec6270241085e32e92de84231bf409042098cba1ce2102c65d07bd076e32e832483ab197429041d18cba1e420dac65d233906c632e8246835f44b409041ad8f1e04820d5c6490241063e2d08120830b197432d41578b560482048c65d0121045632e81b0821f19740d5401b83ee07f412140138036004c39940f580b643d439940f189de1cec26a40b581521cca031d30303be0b92028c109081901060f48042807f0684001403b9d023a446f881cf1d4500de0a0801080570d4c1ec40238942129c0d0401180c60de41838063002206fc0a5821d009603d410d802302ae011c05a8ff0804706fc0a581af009603d4020931d06da3fc41538335073e02d418f832f0046) (ReplayFast.packedGroup 6 0x2440d6900d0202390408383c51cca048c039874307e1051e2508581025b012c6974117a046040a05dc0b90131022e38e87190de20262023c0cd18660452007c08b17a21d040b980470162049c7728d391a76003c2a98244801f1d040b9804701623b8c02381730e8202c400781271dca06fc7388167036e205445788131f9e034c0ab814f1dc23ac402581b51db6468401c81d105ce3ba2023c047017503de0df841b028249240c540bb81162f42023c173011600141df8b050322000c07280f6801f022c3a080b1024e06ac278800f0236051c02381171e51003e04580c5054a06e40d58173001e022c0628741016205cc09683bf017504b609383bf1dc903de089812d0456056a05dc1ab09e21d040588ee100960594062874101620a940e886bd1dd1022e0458741016202ec07b81270e823e1c0b18cc90006399402582b902cb045c06e416389c21eec45981271a3503de06380bb81ee022c47388b3110a22c481684e1024e27b44f880b903262f7c2c688772226168c14684c502ca058c05d86ed0d3e06241e88b6507ad03de303808b824a13840cf87bb116a22a44598fb9116240b424b8741016203dc0a7808b0c4606940d7909f161906960cf849709c21eec458902d11663ee445a88a90e8202c40b980f7024e053c16485870116188c35982e50eb23b94770821f0342012c06e823303b103de2708395076202e407b81e105963fca0cfc125161105ce3a0811f0e82049405881270356067c06382b909c21eec45981270d7a320c1d780f9014605cc0388134833f1d0400881478236011c1138f28823f02e404c8127059e04940a781a102023992006c00d02de067428280c9023e348c7ef40dd88a233d4072838280b3200c6fe40338aba072401b401180b207ec02c855505a20ac4157801101620374367803304360902019c033008e051c16b40dd85a207440af4011855e0a240cf80590aaa0b44008864d03a2268c372828b03fe10fc3548511025e0a42008c2af033e01642aa82d10d9e1ef408b8033028e004202cc059055e0504144405985a2069415782cf028201642ad821b0229016605580af016200cc02c80dd0586068206ec0b101b9011e072804b008d069616884eb02be045e2ad81d108760912088c07d022d03767328e33027a397a03ec0e500f9036e2ad8114804b00cc2f28e991cde028c0348ec900963afc0d1880b1f9600946f0882304320372012ce6f1d92012c75f81a310163f2c74c82690066179474c8e6f014601a474481cf01b604443f18c3911ea202c01280dc8223028c76581f31d7e01a473781eb008a3a2447981a5022100c601888f284d309a47ed8ece812b025402d8c9d019d0b9e1ab86bd0b3508160a78e271d561414756412f862a04ba0aac55d040a07240aa4279878a0c5413c41cb9d5e072c759407d851e012c1bf807c84f30dfc17341ed86fe0a3a073d2ff01ce179431180dc81d300b447388b711de1364279814f0172020401e827905e2211482e88490bca3f2c06e8331033a3f6c74c40c38172032a01ec2f5068100b6016803d011f03c403bc88b020500f6074802d09e60414081803d021e0644061828f000500f601e80cb09e6053c0f782bf00ee020407a884500e2040203bc1130c021b5409d8462807b00f41a580f4807b3d444ca810e805b01dc01e81ed01ca0a3c0a7810501e2017417d810f011e0bd41d5802d079a13d4182c2bf01f50bee082813702ea06840e683ab005907b601e8cd501d100360f6800c85430a8400641218242003206fc0df001900ae006846f005501be237806e830711bc0c142d785ae0032175c46f184105860b0800c85d344c400640e588de0394006400b801a11bc005428f801a11bc147406188de0182173c46f06b50a2e145800c825f11bc0974289801a11bc1444271801a11bc13840c988de032400641c5801a11bc0e2427f84fe00320c6c18d00190b96271800c836711bc0d942c9859200320bec17d0019022e045800c85ab11bc2b742cb896a0032162c6050019070623781c083c30784006418788de061a14bc46f077a0032148c46f1b890996006846f04c90a06182800c84f30c6c006425f801a11bc12f424f849e003213ac46f0e41091e006846f048d0916006846f048909ce470800c837306e4006426f88de21920bfc17f001909ae2f3800c848311bc120800c84cf36f40064261897e003210bc00d08de085a104c00d08de082212dc46f08790816102800c83b711bc0ed800c83ab11bc0ea800c844f11bc90c41d188de074400641a9801a11bc0d441b588de06d400641b18362003210fcee700190876961800c84234ae4006420b9f6a00320fad111001907ce237930c83930034237934a838f11bc94441af96e600320d6d00900190626312800c830b198c00641678b1e00320abc5890019053e13c800c829b18b400641458bda003209ec6650019049e2f7800c822b11bc429800c821f11bc57f410b88de2eb2083c46f164d041623789c8820711bc54c40f588de2eca078c46f175d03be2378baa81db061400640dd8cd2003206ac58b0019034e2ca800c8167164400640b1880a0032056c66b00190246048800c813304540064081821e0032022c66d001900f62378bb3001a0b040408279008a065400e803d01f201b405182f51b5a217442f87f70fbe)))) (q (q (ReplayFast.packedGroup 6 0xd401e8217026e01bc00980db0ab617640e182a90282086a03bc03d06e901d6168806480df0194255803d09d61d7c0af83ab00ea01dc03783a7090609142ad851880eb01941d5815f007a01c4275850500ea101c1224077842e0554150803680df11dc03783a680d706740b8804905660ab2032c02d006a00f4038819509d61d7c048806500d6140403b8d6300fe0c5403e823702f20d540a680bd04ce3cd46fa819d04ee176c04a80c880ff00b43af803d01220194038819500ee01ac28080350bfa04b40614077805a0a5c0938f87046d01ae01680650ebe00f40488071032a141c7949169078a0a5c093808f01850196016875f007a024401a8071032a01ac061827500ca141c78a83490789019601680650ebe01c40ca803d006a024403580c304ea01dc2a98315069205dc06980c680cb00d4038803d0ebe0244035827503a206540618217054201f41aa814d00ca1c4a03ec02d007a01c40ca807e80ef00b401e8071032a01dc18a807d00ff0cf407f8281067501f601e81d5042e01c40ca817906aa05fc17a805280ef00b401e81150bae175401a80710ebe02440358275032a030c27583491ab21352035c1d5094245a484a825b012e037201ac02d007a01c40ca875f006a01cc035809101b201fc280804b069201da035c071006a01cc650802d095601c401a8073007a13ac2838c61009601ac0938db3048a01d61688c3280d700b46308da5069208fc65c80dd0dae05a41228284806b01f4063803500e2141402583c5007a0eac1d687170022088a01ac03d0ebe03640488035013a00f43af807100ea06540454035805a1d7c01e80d901220f14093809b06260f141bf83d307521c54208870f02aa06fc6d48f271cfe3b74035854f006a382422a81c680eb01f401e8071032a03fc14b81790e4a12ac049807501360cec04ec3ab07a5026e01684e1029a0584218827e80eb141418a80750675024e0ca829701fe1274039802d032a1154094834900f21acc03f809b037636a46d1826f057501fe282804b1b4901f6016803d00e206543af86fb067a024407f80d905021404025833b062a06e403bcd2f018500f60388195026a00b403e80710e82335403b81950186023c1e285071f0e00f413c807f078604ba03fc02d037e10840388f87071601ec0ff81fd00ba0bbc03f408f805a048c26e807306920adc07e800900c206fc7768fa71cf501f60168cd500e2065403b80c309ba1d04282804b00fa3e1c091803d062a0d2418582b701fa0bcc0df884d21d639f203ec07d00e214140ca838f037e050410d829905b60cb43ae407d80fa01c40ca813480fb00b402580710a0a33540ca807701861d047c3803d062a01cc1a4830b0282195c1798ebf1e3606fc42681851cfa3ef47d2841680e301c4183928d00da4c0c060809c80e300b43af807100fa1bec048808f001e0dd2047c02d067a4bbc80680ff025206e41e2407d80fa023c189802d0e4a13841da82c511060e84174408f80e21d7c07f808b84da01340bf4075805a1c94270812700ea0ed413f82c50b0e220c48d83d10e8a0d1c3598717075901f6045817900fa1154094407d805a1d7c03880ff0e4a01f409b80a1011e0a5c08c887b125205ac13d873308ca016c889918105ea188c19c408f805a1d7c03880ff0e4a01f40508073071e0a5c22a81290692046443d892904f604cc232858722260b4417a814101ad01f601680ff09c20a5c09c849925c622cc7dc8745005a1acc09c809901fe1384001804b1ca2345c0948349088a01f403483a5197a27d2045c0710246023c0508003012601d403e8069074a0dd43928085005a1384093849925c643a445982bf1f7224340454093805a003c11b407d80060eac03e408f811e0394001408f824613b4038875f049e01cc047816d01f222e43fc87df02de028c2b38277038a008402582b90876128497780dd023a0994048870d0e1e02a46c1813d1b09023e016812309ba0d24065407182de00b40498071011e0314050803d067a04d201ec17906aa00f40bf40c5805a01dc038808f0126030c26e8073069203140bc81230197409c15b40c5805a409c10540c3805a0a5419e8128812700b4047807100ee007407c8093014201cc061820b0526078a061c38b03c5028618a845c812700b4047801d00da0bd407c80a300e201dc049829506aa137424983b504d6220c44c83d715064a12049c6e9011e007403682f5012600b43af852d0a660e440768211016e05047234093803a043405780210601023e01680710042023c0d5837d018a05bc12e80af05ea024c05b82dd043a0af2047c02d026e01c403b877f0ebe020426c92e3116622140b780a306323324663918680e300840b7816d004e02bc23186c9021a0cdc11a81bd190209f2016c0a100e200b203bc75f02f901c60388125021d01c603b80f102ea038405c80cb014203c4081814f0226023c082807103de0c1407a407781e20654087807719c2032c03b80a104e603bc082805d05a2041c07d407781ea01dc0788195021e02840a78457018503c6813811701e2136c085810f020a169c2a4816d057e01a408680f681e30404078410b8202000c16c828e820304040b68021020f1d0408284f5037e05040e9815f033a00541dc8114820304940a380a1022e05b407c814f0382042c3a080b90196) (q (ReplayFast.packedGroup 6 0x336417181a102d20bb4095815d057e07ba011c02d00260034007814f062a188c05688e911e6168c82688e70cb230fa00ac013005a0034051800f029e0c5405b89d517a5003e092800d002a003c5854015804e0d440af829d05360f0c17e81bc801f06fc00a8023001e046c137400f8046003c11a81708047000c011804902d2003c00a803705be0234084842b081e07a40f384710ac2413a011c00f04960052007c00d00260054001814f02ea3acc736800f0026053c2ae8023045e00ac6c9848104c600da011c0130aba053c276814b0472008c0b481dd04ca1d547644015801a004c0a781411d663af41f48e6c801f090c76181691bfa401c45d400d801a067400781bf0091003e006801504ee067405182310072003c0208029005e00c2020c02d001a005413b80a30072003c118819d024e3854711802f8346084c017400f805a049c0078f131e3214147264039805a049c1a3803707aa188c44288eb03e900c6016800f024e3a0c2828e7e805f00b4006801504ee3f6c934803103e900a6016800f024e3a9c2828ea0802b00b4009800f024e053c9b4400d80261d0400681b50352086c08a853d01b609040148015001e053c75e8e6d1d820d3c763888b015e02e401c8f3b009e093c409873302d23f3c02c8356801b00540a0819d0e8203242e98013001e1d040a7800d00dd00a63a08032802b004c02f8015029e00bc0258741033a01040b881a9036a011c031802900b901060ce801502d20fda00ac00f078a0c54017804b0e8200840ce816f02da06a40da8055002a090402080130e82003c0b781b5035205b40ce8021029e04940338c7f01c603cc06782051c56387c708823d1ba9019e0078741036a08bc02a8c7f0315017e0058013005a00bc007804b00e201d42478349029e049c0ce806711d6011405980d500ee03e402886f902de130c19f83b70a0a01e474f86b9034e3f9402f4077805a049c0b8807701462f6a03bc00f00961d040b8816d036a14141f94067805a049c442859f00ce26b203ac00f11162a7403a8013017201cc24e8123001e222c0a784eb0e820f0c1ae819903360afc05b83ff028206fc1228553040501d60928b0280e34d4c007402f80961d0410b800f0c4607242e9855b19ea01d40388077179a00b4009814f03ea23cc3fd88eb1f7223a4816800f111604942e681e1005e0bdc1888469170e29ea03bc659001501d60078315017203b2038c02d0026188c0938349029e07d447588850b3e0f54033c4bd0c15017e0168fdb204202946e8404f809e017c1f78e8680c7003c76785051d890176007805d0a0a3af40d18e6c80bb3afc0d18e6e808f2f64007c02d0026003c0938741023e02e404c805d008e147c2928c331e520394208824880bb00b400987410172026408f800f024a049c37982171e52399407281a108324cba023c0710e8202e404c819d00ea018c12a806f005a004c147805d09da039400d80710e8202e404c811f001e04940938253049a011c1ff841509a6399464a806680eb00b400980710e8202e404c811f033a003c09286110386077c00f825504a601bc00d828f143e113c1668131127101be0378f2a80e300b4009814f0e8202e404c811f001e049c63183171d9a30cc12240198036039400c406f802600b40a78ec9024e3ca411a8dcb014a08cc74082291d46188c2e78215104a3ef40d180371e2901ae28e841902f50146051805080cb05640b4815c80b7239c01640578abe0822009c0b90025014601680f902d2065c050404d80f603da009c01306f5010616384f4803703940f640198456020c00c40138026006c81140138026088200dc0130036222c110401b805a006c028875f013201042598375024e067402682f500b61acc169871b0e321b9c2c3818d00ca062402b88271d4d019604c8c33096602640a1871b08f2091202dc02d024e0a34042404d808201443af8099024a006c0ce83cb068a267c02681db022a09046198153022101360168375024e1d7c04c804d00b6012c6628f19057200b4093844505c1016e016875f024e138439287451e1a248c3c680ea809b00b47848f29024e013200dc02d00a2004c02d801b001e0644112405b89e60f04032405180260bfc02d805109e60196445818680a300b402d875f06820bd417f8735035602041f184d911ce014442282ab116617945be817080b705243cb803480a300b426c84c50986365c09a403d865a1b443ad403588c61b54021811305a604ec300402f805a16bc0fa401b805a003c0434013802604dc0208070803300bc02583ac8027019401a803d00e201bc00c85050016006c00982d1186606fc0a082708027075409b8013015e08d4399838700b6017c066827c8037006409b8071006a01bc282800b0026019425584eb003602bc399838700b601446b180b5118e0b440a086ef037e08ec1014051805a0194255801900e201bc282804b02d2114c01e8127028a08fc1a481bf1de249e473e401b80e200d400c850500ca006c0354019806a04dc038806f00a20194255850700ee01d40a0801880ef1c3c0fc801a80a300d409b806f0026019401e81d500a207f411d81f7043501460388195026a00b403a80770e4a01bc24e80650956048c03e871d09061b9c13080510fe622e407c820e80a340b43b187650626188c17a805080fb) (ReplayFast.packedGroup 5 0x22f44318735003e0bd400a82bf0c02013c05180af015604ac016806900c9001e0038175034202e40058007009e02041a1400b80020d34001800701ca006c14780210daa009c39a816d08c61b2401e810d037a112c32b8c8108321612002c001000e05d40028953034200fc072835102da073415180f3009900160028bd10226000401a816c80130c540074007800213cc002888b19aa2a8a000c011111613cc00580070052001400c8ce1007201c4015800f009600049a9802e8003004c00380111116002c01484f3000a0064670803900e200ac007804b009e00042828009005e01640a08ebe8013001c008888b001600a427980050032338401c80710056063c007400780220004039801d0046012c0df800900c20504250825f02d2001a011c1410046007402780110002010402c8bd68047007400884eb09423edc0b482650401007600880030096004c9a980408027000c025804f000201640a08e2a801700440008195003a01b4186824f001600c40f1401180020394027814101763b22000c0110782008c0008045017201c403a4011817600cc023801300020a3c0df803b06c200dc046824b1cb6017c02481690022060a01dc28f0076092c02482eb04a2037a01dc28f0496012417580df04ae00ea019c033008f000414781bf1d023c5477b81a31022213c023401380ee0004027828f1d92026403c8dc100ba004c02b81bf0471015e76480b10df6176411682411cda3b043ba881504b222bc05f8e868027013c000828f1d9202c437d80990de2004c104824700ae1c542ae8ec70472060475e815100de00fc04f8dfc80f3348c692822f05f21dc40448eb880ef0004027828f1a4a3b24691809901620e3405581bf036613540908771054e1c54009c1cb0025003600680e9002500b614f802c80eb00345f0407184e6004a037c00d10d1019e19e802c800b001401640638c42004a02fcfab00250176053802c80b30d24016405587ae00b2029c2c10025013e0a78012808f00341784045801a2f02020c00d179500e60068ae6806300344fb402f801a2b6a015c00d15a100a60068a7c803300345714015863a004a000c001001e0c540a081250176004c0a78e3300320682000c125001e0e6c1d28315002a00040068013005a161c0a783ab01620b5426c84fb116e23bc02285e5079e0a0c1428e5103ca07c40d08e8f1cfa04dc4644001801e0c5405d8013002a053c1bf80011b8600a46e781d5042e09042a9805304a60332014c00d033a081c6df401582820054011c00d161500560068013038a005400783a3074a161c0a7831506fe008c20a8a1f09a60eac20e80b105aa))) (q (ReplayFast.packedGroup 3 0x415f905d0d9a211419b804f037e0cc40ce83f7004a06c2008c0050246013c00a806310b2216c09f84bb098a3eb4442820d01a20152007c0010006001466a806700160bd4027800f002a216409f828700e600245df400f8002000c3c28cd522d60afc5e48bdf033a0fb40af83f700e217940288bbe801b1e14073400b86820002003c001002e000e003800100161b54013803508c60bfc3648351089e07340018337037a0a8c0eb828f01ca195c20c89e900d5002e0038001009e02e404080430685001e09b8005824a001c0028a70800f00147a8800b11162c12002c005000e002e000800d0002013c25982b500b6) (q (ReplayFast.packedGroup 1 0xc0028001009e009c00582f5002a217c477800d027e01cc0048859001e2c3417a826b16010036001800d0001003e000800b05ea003c42285e50022) (ReplayFast.packedGroup 0 0x40138003060600140078009057e014c0038b088013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35625 : (runProg 6 (evenMask 217) (s35625,get4 s35625 0) p35625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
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
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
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
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h29 h40 h64 h78 h84 h87 h90 h91 h93 h110
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u94 := (R u93 (R u90 (R u78 Z1551 78) 90) 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s35625 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1036 84),(R (R Z4511 u27 27) u91 91),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z2025,Z5772,Z2025,Z2025⟩,⟨Z2768,(R Z7251 u40 40),Z2768,Z2768⟩⟩,⟨⟨(R u84 Z183 84),Z3658,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u87 Z1231 87),(R (R (R Z4954 u22 22) u27 27) u91 91),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u107 Z2237 107),Z6096,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2877,(R (R Z7478 u40 40) u64 64),Z2877,Z2877⟩⟩,⟨⟨(R Z481 u14 14),Z3847,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u87 Z1606 87),(R (R Z5251 u27 27) u91 91),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2479,Z6418,Z2479,Z2479⟩,⟨Z3067,(R (R Z7793 u64 64) u94 94),Z3067,Z3067⟩⟩,⟨⟨(R Z749 u16 16),Z4244,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1818 107),(R Z5505 u22 22),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2616 113),(R (R Z6773 u16 16) u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3291⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3517,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 (R u87 Z1082 87) 93),Z4586,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z2083,Z5803,Z2083,Z2083⟩,⟨Z2786,(R (R Z7326 u16 16) u40 40),Z2786,Z2786⟩⟩,⟨⟨(R Z244 u77 77),Z3713,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u90 Z1335 90),(R (R Z4998 u27 27) u91 91),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 Z2269 107),Z6182,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u49 Z2902 49),(R Z7619 u40 40),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z516 43),Z3876,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1657,Z5284,Z1657,Z1657⟩,⟨(R u113 Z2508 113),Z6468,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3104,(R Z7834 u40 40),Z3104,Z3104⟩⟩,⟨⟨(R Z828 u72 72),(R Z4354 u22 22),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1879,(R (R Z5675 u27 27) u91 91),Z1879,Z1879⟩,⟨Z2659,(R Z6857 u40 40),Z2659,Z2659⟩,Z3307⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3582,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1146 u94 94),Z4638,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5872,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2818,(R (R (R Z7369 u16 16) u64 64) u94 94),Z2818,Z2818⟩⟩,⟨⟨(R u87 Z340 87),Z3767,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1432,Z5028,Z1432,Z1432⟩,⟨(R u45 Z2308 45),(R (R Z6270 u16 16) u40 40),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2963,(R Z7673 u40 40),Z2963,Z2963⟩⟩,⟨⟨(R Z587 u16 16),Z4084,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5447 u22 22) u27 27) u91 91),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6586 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3158⟩,⟨⟨(R u84 Z922 84),(R (R Z4478 u27 27) u91 91),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u109 Z1925 109),(R (R Z5691 u27 27) u91 91),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2681,(R Z6976 u40 40),Z2681,Z2681⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1189 87),Z4712,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u43 Z2218 43),(R Z6026 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2844,(R Z7392 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3820,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R (R u93 (R Z1513 u77 77) 93) u94 94),Z5053,(R (R u93 (R Z1513 u77 77) 93) u94 94),(R (R u93 (R Z1513 u77 77) 93) u94 94)⟩,⟨(R u45 Z2337 45),Z6340,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u90 Z2991 90),(R (R Z7758 u40 40) u64 64),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z617,Z4118,Z617,Z617⟩,⟨Z1771,(R Z5483 u22 22),Z1771,Z1771⟩,⟨(R u113 Z2556 113),Z6684,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3226⟩,⟨⟨(R u84 Z1020 84),(R (R Z4495 u27 27) u91 91),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1976,(R (R Z5707 u27 27) u91 91),Z1976,Z1976⟩,⟨(R u113 Z2726 113),(R Z7117 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3467,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1040 84),Z4560,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z2035,Z5776,Z2035,Z2035⟩,⟨Z2773,(R Z7279 u40 40),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z195 1),Z3675,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1238 84),(R Z4960 u22 22),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u107 Z2241 107),Z6116,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2881,(R Z7511 u64 64),Z2881,Z2881⟩⟩,⟨⟨(R u78 Z486 78),Z3858,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u93 (R u87 Z1613 87) 93),(R (R Z5255 u27 27) u91 91),(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R Z2483 u110 110),(R Z6428 u40 40),(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨(R Z3077 u64 64),(R (R Z7807 u40 40) u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z772 u77 77),(R (R (R Z4321 u22 22) u27 27) u91 91),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1837,(R (R Z5663 u27 27) u91 91),Z1837,Z1837⟩,⟨Z2633,(R Z6777 u16 16),Z2633,Z2633⟩,Z3295⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3524,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1125,Z4598,Z1125,Z1125⟩,⟨Z2092,Z5814,Z2092,Z2092⟩,⟨Z2792,(R Z7333 u16 16),Z2792,Z2792⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3722,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u90 Z1342 90),Z5013,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2273 107),(R Z6212 u40 40),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u113 Z2924 113),(R Z7632 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u43 Z530 43),Z3882,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1669,Z5290,Z1669,Z1669⟩,⟨(R u113 Z2512 113),Z6484,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u45 Z3113 45),(R (R Z7839 u40 40) u64 64),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4359 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1885,(R (R Z5679 u27 27) u91 91),Z1885,Z1885⟩,⟨(R u84 Z2664 84),(R Z6870 u40 40),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3311⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3598,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1177 87),Z4676,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2177,(R Z5966 u16 16),Z2177,Z2177⟩,⟨(R u87 Z2822 87),(R (R Z7377 u16 16) u40 40),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z344,Z3774,Z344,Z344⟩,⟨(R u90 (R u84 Z1450 84) 90),Z5035,(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u45 Z2312 45),(R (R Z6292 u16 16) u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2973,(R (R Z7677 u40 40) u64 64),Z2973,Z2973⟩⟩,⟨⟨(R Z591 u16 16),Z4092,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1742,(R (R (R Z5451 u22 22) u27 27) u91 91),Z1742,Z1742⟩,⟨(R u49 Z2528 49),(R (R Z6598 u64 64) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u90 Z927 90),(R (R Z4482 u27 27) u91 91),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1943,(R (R Z5695 u27 27) u91 91),Z1943,Z1943⟩,⟨(R u49 Z2688 49),(R (R Z7008 u64 64) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3328⟩⟩,⟨⟨⟨Z141,Z3633,Z141,Z141⟩,⟨(R u87 Z1193 87),Z4724,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u43 Z2224 43),Z6044,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R Z7397 u16 16) u64 64),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z3826,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 (R Z1518 u77 77) 93),(R (R (R Z5210 u22 22) u27 27) u91 91),(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6352,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u43 Z3005 43),(R Z7768 u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u78 Z708 78),(R (R Z4206 u27 27) u91 91),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1779,(R Z5487 u22 22),Z1779,Z1779⟩,⟨Z2575,(R Z6710 u64 64),Z2575,Z2575⟩,(R Z3236 u64 64)⟩,⟨⟨(R u84 Z1024 84),(R (R Z4499 u27 27) u91 91),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1985,Z5758,Z1985,Z1985⟩,⟨Z2742,(R Z7157 u64 64),Z2742,Z2742⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4570,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2046,Z5781,Z2046,Z2046⟩,⟨Z2777,(R Z7295 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R u1 Z206 1),Z3682,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1254,(R Z4964 u22 22),Z1254,Z1254⟩,⟨(R u43 Z2245 43),Z6132,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2885,(R (R Z7556 u40 40) u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u78 Z496 78),Z3862,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1626,Z5270,Z1626,Z1626⟩,⟨(R u49 Z2491 49),Z6438,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3090,(R Z7818 u40 40),Z3090,Z3090⟩⟩,⟨⟨(R u78 Z804 78),(R Z4332 u22 22),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R Z1859 u40 40),(R (R Z5667 u27 27) u91 91),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2640,(R Z6812 u40 40),Z2640,Z2640⟩,Z3299⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3547,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1133,Z4610,Z1133,Z1133⟩,⟨(R Z2100 u72 72),Z5840,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2804,(R Z7341 u16 16),Z2804,Z2804⟩⟩,⟨⟨(R u78 Z291 78),Z3758,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u90 Z1349 90),Z5018,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2277 107),(R Z6240 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2942,(R Z7651 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z551 107),Z3886,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1673 u94 94),Z5301,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2516 113),(R Z6498 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u109 Z3137 109),(R Z7847 u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4365 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1889,(R (R Z5683 u27 27) u91 91),Z1889,Z1889⟩,⟨Z2668,(R Z6877 u64 64),Z2668,Z2668⟩,Z3315⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3603,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1181 87),Z4686,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z2202 u110 110),(R Z5996 u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u87 Z2829 87),(R (R Z7382 u16 16) u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u8 Z354 8),Z3799,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u90 (R u84 Z1454 84) 90),Z5040,(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u109 Z2323 109),Z6304,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2983,(R Z7687 u64 64),Z2983,Z2983⟩⟩,⟨⟨Z605,Z4100,Z605,Z605⟩,⟨Z1748,(R Z5473 u22 22),Z1748,Z1748⟩,⟨(R u49 Z2532 49),(R Z6608 u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3186⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R (R Z4487 u27 27) u91 91),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨(R Z1964 u40 40),(R (R Z5699 u27 27) u91 91),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u49 Z2700 49),(R Z7035 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3641,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨(R u87 Z1197 87),(R (R Z4925 u27 27) u91 91),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u107 Z2228 107),Z6064,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2868,(R Z7452 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z434 65),Z3830,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R Z5216 u22 22),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6388,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u107 Z3031 107),(R (R Z7781 u64 64) u94 94),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),Z4214,(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,⟨Z1784,(R Z5493 u22 22),Z1784,Z1784⟩,⟨(R u49 Z2579 49),(R Z6742 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3241⟩,⟨⟨(R u84 Z1028 84),(R (R Z4503 u27 27) u91 91),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1993 u110 110),Z5763,(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2751,(R (R Z7162 u40 40) u64 64),Z2751,Z2751⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1071 87),Z4580,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2077,Z5792,Z2077,Z2077⟩,⟨Z2782,(R (R Z7314 u16 16) u40 40),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z227 65),Z3707,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R Z4994 u27 27) u91 91),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u43 Z2249 43),Z6152,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2891,(R Z7577 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u78 Z503 78),Z3868,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5275,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2499 49),(R Z6446 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3100,(R Z7829 u64 64),Z3100,Z3100⟩⟩,⟨⟨Z813,(R Z4342 u22 22),Z813,Z813⟩,⟨Z1874,(R (R Z5671 u27 27) u91 91),Z1874,Z1874⟩,⟨(R Z2651 u20 20),(R Z6842 u40 40),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3303⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3553,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1142 u94 94),Z4618,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5854,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2812 u23 23),(R (R Z7361 u16 16) u64 64),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u8 Z302 8),Z3762,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5022,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u45 Z2300 45),(R Z6248 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2952,(R Z7661 u40 40),Z2952,Z2952⟩⟩,⟨⟨Z568,(R (R Z4073 u27 27) u91 91),Z568,Z568⟩,⟨Z1678,Z5312,Z1678,Z1678⟩,⟨(R u113 Z2520 113),(R Z6566 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u109 Z3145 109),(R Z7852 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R (R Z4473 u27 27) u91 91),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u45 Z1899 45),(R (R Z5687 u27 27) u91 91),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u84 Z2672 84),(R Z6900 u64 64),(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3614,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u87 Z1185 87),Z4700,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u43 Z2212 43),(R Z6008 u40 40),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u87 Z2833 87),(R (R Z7386 u16 16) u40 40),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3813,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u93 Z1503 93),Z5044,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2331 45),Z6320,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u90 Z2987 90),(R Z7748 u40 40),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z613,Z4110,Z613,Z613⟩,⟨Z1756,(R Z5478 u22 22),Z1756,Z1756⟩,⟨(R u113 Z2552 113),(R Z6650 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R (R Z3208 u94 94) u110 110)⟩,⟨⟨(R u84 Z1016 84),(R (R Z4491 u27 27) u91 91),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1968,(R (R Z5703 u27 27) u91 91),Z1968,Z1968⟩,⟨(R u113 Z2714 113),(R Z7065 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3388⟩⟩,⟨⟨⟨Z176,Z3652,Z176,Z176⟩,⟨(R u8 Z1221 8),Z4930,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u107 Z2233 107),Z6076,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2872,(R Z7467 u64 64),Z2872,Z2872⟩⟩,⟨⟨Z459,Z3837,Z459,Z459⟩,⟨(R (R (R Z1598 u23 23) u27 27) u29 29),(R Z5221 u22 22),(R (R (R Z1598 u23 23) u27 27) u29 29),(R (R (R Z1598 u23 23) u27 27) u29 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6404,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3047 u91 91),(R Z7787 u94 94),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z741,Z4224,Z741,Z741⟩,⟨(R u43 Z1801 43),(R Z5499 u22 22),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2603 113),(R Z6766 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3260⟩,⟨⟨(R u84 Z1032 84),(R (R Z4507 u27 27) u91 91),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z2018 u40 40),Z5767,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R Z2760 u22 22),(R Z7172 u64 64),(R Z2760 u22 22),(R Z2760 u22 22)⟩,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3463,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1037 84),(R (R Z4512 u27 27) u91 91),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z2026,Z5773,Z2026,Z2026⟩,⟨Z2769,(R Z7261 u94 94),Z2769,Z2769⟩⟩,⟨⟨(R u84 Z187 84),Z3671,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u87 (R u84 Z1232 84) 87),(R Z4957 u22 22),(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨(R u107 Z2238 107),(R Z6100 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2878,(R Z7485 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z3848,(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨(R u87 Z1607 87),(R (R Z5252 u27 27) u91 91),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨Z2480,Z6422,Z2480,Z2480⟩,⟨(R Z3073 u64 64),(R (R Z7795 u64 64) u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z750,Z4246,Z750,Z750⟩,⟨(R u107 Z1819 107),(R Z5506 u22 22),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2617 113),(R Z6774 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3292⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3519,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 (R u87 Z1083 87) 93),Z4587,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2086,Z5804,Z2086,Z2086⟩,⟨Z2787,(R Z7328 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z247,Z3715,Z247,Z247⟩,⟨(R u90 Z1336 90),(R (R Z4999 u27 27) u91 91),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u107 Z2270 107),Z6184,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u49 Z2908 49),(R (R Z7622 u40 40) u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3878,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1660,Z5285,Z1660,Z1660⟩,⟨(R u113 Z2509 113),(R Z6470 u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3105,(R (R Z7836 u40 40) u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4356 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1880,(R (R Z5676 u27 27) u91 91),Z1880,Z1880⟩,⟨Z2660,(R Z6863 u40 40),Z2660,Z2660⟩,Z3308⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3583,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1147 u94 94),Z4640,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2155,Z5956,Z2155,Z2155⟩,⟨Z2819,(R (R Z7371 u16 16) u40 40),Z2819,Z2819⟩⟩,⟨⟨Z341,Z3769,Z341,Z341⟩,⟨(R (R (R Z1434 u20 20) u26 26) u27 27),Z5029,(R (R (R Z1434 u20 20) u26 26) u27 27),(R (R (R Z1434 u20 20) u26 26) u27 27)⟩,⟨(R u45 Z2309 45),(R (R Z6272 u16 16) u40 40),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z2968 u26 26),(R Z7674 u40 40),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z588 u16 16),Z4085,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5448 u22 22) u27 27) u91 91),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2525 49),(R Z6588 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3176⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R (R Z4479 u27 27) u91 91),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨(R u109 Z1930 109),(R (R Z5692 u27 27) u91 91),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2682 49),(R Z6981 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3619,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1190 87),Z4716,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2221 43),Z6032,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2847,(R Z7393 u16 16),Z2847,Z2847⟩⟩,⟨⟨Z406,Z3823,Z406,Z406⟩,⟨(R (R u93 (R Z1515 u77 77) 93) u94 94),Z5054,(R (R u93 (R Z1515 u77 77) 93) u94 94),(R (R u93 (R Z1515 u77 77) 93) u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6346 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u90 Z2992 90),(R Z7762 u64 64),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u45 Z631 45),Z4120,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1772,(R Z5484 u22 22),Z1772,Z1772⟩,⟨(R u113 Z2557 113),(R Z6698 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u84 Z1021 84),(R (R Z4496 u27 27) u91 91),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1979,Z5754,Z1979,Z1979⟩,⟨Z2731,(R Z7131 u40 40),Z2731,Z2731⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3488,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1041 84),Z4562,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z2038,Z5777,Z2038,Z2038⟩,⟨Z2774,(R (R Z7282 u40 40) u64 64),Z2774,Z2774⟩⟩,⟨⟨(R u1 Z199 1),Z3677,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u84 Z1240 84),(R Z4961 u22 22),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2242,Z6118,Z2242,Z2242⟩,⟨Z2882,(R Z7535 u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u90 Z488 90),Z3859,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u93 Z1614 93),(R (R Z5256 u27 27) u91 91),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R Z2484 u110 110),Z6430,(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨(R Z3078 u64 64),(R Z7811 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z773 u77 77),(R (R (R Z4322 u22 22) u27 27) u91 91),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1840,(R (R Z5664 u27 27) u91 91),Z1840,Z1840⟩,⟨Z2634,(R (R Z6778 u16 16) u64 64),Z2634,Z2634⟩,Z3296⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3525,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1127,Z4600,Z1127,Z1127⟩,⟨(R Z2097 u72 72),Z5822,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2793,(R Z7336 u16 16),Z2793,Z2793⟩⟩,⟨⟨(R u78 Z281 78),Z3733,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u90 Z1343 90),Z5014,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2274 107),Z6216,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u113 Z2928 113),(R Z7637 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3883,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1670,Z5291,Z1670,Z1670⟩,⟨(R u113 Z2513 113),Z6488,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u45 Z3117 45),(R (R Z7841 u40 40) u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4360 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1886,(R (R Z5680 u27 27) u91 91),Z1886,Z1886⟩,⟨Z2665,(R Z6871 u40 40),Z2665,Z2665⟩,Z3312⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3599,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1178 87),Z4680,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2178,Z5978,Z2178,Z2178⟩,⟨(R u87 Z2823 87),(R Z7378 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u87 Z345 87),Z3793,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u90 Z1451 90),Z5036,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 Z2319 109),Z6296,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u90 Z2976 90),(R Z7681 u64 64),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z596,Z4093,Z596,Z596⟩,⟨Z1744,(R (R (R Z5452 u22 22) u27 27) u91 91),Z1744,Z1744⟩,⟨(R u49 Z2529 49),(R (R Z6599 u64 64) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R (R Z957 u20 20) u23 23) u27 27),(R (R Z4483 u27 27) u91 91),(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨Z1949,(R (R Z5696 u27 27) u91 91),Z1949,Z1949⟩,⟨(R u49 Z2692 49),(R (R Z7026 u40 40) u64 64),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3635,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u87 Z1194 87),Z4728,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u43 Z2225 43),Z6048,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7425 u94 94),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z417 1),Z3827,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R Z5213 u22 22),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6356,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u43 Z3011 43),(R (R Z7775 u64 64) u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u110 110),(R (R Z4207 u27 27) u91 91),(R (R u78 (R Z719 u77 77) 78) u110 110),(R (R u78 (R Z719 u77 77) 78) u110 110)⟩,⟨Z1780,(R Z5488 u22 22),Z1780,Z1780⟩,⟨(R u49 Z2576 49),(R Z6725 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3237⟩,⟨⟨(R u84 Z1025 84),(R (R Z4500 u27 27) u91 91),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1988,Z5759,Z1988,Z1988⟩,⟨Z2745,(R Z7159 u40 40),Z2745,Z2745⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1067 u22 22) u29 29),Z4572,(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z2047,Z5785,Z2047,Z2047⟩,⟨Z2778,(R (R Z7301 u16 16) u40 40),Z2778,Z2778⟩⟩,⟨⟨(R u1 Z211 1),Z3683,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),(R Z4965 u22 22),(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨(R u43 Z2246 43),(R Z6136 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2886,(R Z7563 u64 64),Z2886,Z2886⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3863,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1627,Z5271,Z1627,Z1627⟩,⟨(R u49 Z2492 49),Z6440,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3091,(R Z7819 u40 40),Z3091,Z3091⟩⟩,⟨⟨(R u78 Z806 78),(R Z4334 u22 22),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R Z1860 u40 40),(R (R Z5668 u27 27) u91 91),(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨Z2642,(R Z6823 u40 40),Z2642,Z2642⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3548,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1134,Z4612,Z1134,Z1134⟩,⟨(R Z2101 u72 72),Z5841,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R Z2809 u23 23),(R (R Z7342 u16 16) u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u78 Z293 78),Z3759,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u90 Z1353 90),Z5019,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2278 107),(R Z6242 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2946,(R (R Z7654 u40 40) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z556 107),Z3966,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1674 u94 94),Z5302,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2517 113),Z6508,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u109 Z3139 109),(R Z7848 u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z883,(R Z4366 u22 22),Z883,Z883⟩,⟨Z1890,(R (R Z5684 u27 27) u91 91),Z1890,Z1890⟩,⟨(R u84 Z2669 84),(R Z6880 u64 64),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3316⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3604,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1182 87),Z4688,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R Z2203 u110 110),Z6000,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2830,(R (R Z7383 u16 16) u40 40),Z2830,Z2830⟩⟩,⟨⟨(R u8 Z356 8),Z3800,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u90 Z1455 90),Z5041,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2325 109),Z6312,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2984,(R (R Z7699 u40 40) u94 94),Z2984,Z2984⟩⟩,⟨⟨Z608,Z4102,Z608,Z608⟩,⟨Z1749,(R Z5474 u22 22),Z1749,Z1749⟩,⟨(R u113 Z2549 113),(R Z6628 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3189⟩,⟨⟨(R u87 (R u84 Z968 84) 87),(R (R Z4488 u27 27) u91 91),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨(R Z1965 u40 40),(R (R Z5700 u27 27) u91 91),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u113 Z2708 113),(R Z7036 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3644,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u87 Z1198 87),Z4927,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u107 Z2229 107),(R Z6068 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2869,(R (R Z7455 u40 40) u94 94),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z440 65),Z3831,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5218 u22 22),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨Z2435,Z6392,Z2435,Z2435⟩,⟨(R u107 Z3033 107),(R (R Z7783 u40 40) u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),Z4215,(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨(R u43 Z1789 43),(R Z5494 u22 22),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2587 49),(R Z6747 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3246⟩,⟨⟨(R u84 Z1029 84),(R (R Z4504 u27 27) u91 91),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1994 u110 110),Z5764,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R Z2756 u22 22),Z7165,(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3501,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1072 87),Z4582,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2078,Z5799,Z2078,Z2078⟩,⟨Z2783,(R Z7316 u16 16),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z232 65),Z3708,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 (R u90 Z1286 90) 93),(R (R Z4995 u27 27) u91 91),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u43 Z2250 43),Z6156,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2892,(R Z7601 u94 94),Z2892,Z2892⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3873,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5276,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),(R Z6448 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3101,(R Z7831 u64 64),Z3101,Z3101⟩⟩,⟨⟨(R u78 Z815 78),(R Z4344 u22 22),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1875,(R (R Z5672 u27 27) u91 91),Z1875,Z1875⟩,⟨(R Z2652 u20 20),(R (R Z6850 u40 40) u94 94),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3555,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1143 u94 94),Z4620,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5860,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2815,(R (R (R Z7364 u16 16) u40 40) u94 94),Z2815,Z2815⟩⟩,⟨⟨(R u8 Z305 8),Z3763,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5023,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u45 Z2301 45),(R Z6256 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2957,(R Z7666 u64 64),Z2957,Z2957⟩⟩,⟨⟨Z573,(R (R Z4074 u27 27) u91 91),Z573,Z573⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5444 u22 22) u27 27) u91 91),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2521 113),(R Z6568 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R (R Z4474 u27 27) u91 91),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R u45 Z1905 45),(R (R Z5688 u27 27) u91 91),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u84 Z2673 84),(R (R Z6926 u16 16) u40 40),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1186 87),Z4702,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2213 43),Z6012,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2834,(R (R (R Z7387 u16 16) u40 40) u64 64),Z2834,Z2834⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z3816,(R (R u8 Z376 8) u40 40),(R (R u8 Z376 8) u40 40)⟩,⟨(R u93 Z1505 93),Z5045,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u45 Z2332 45),(R Z6326 u40 40),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u90 Z2988 90),(R Z7753 u64 64),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z614,Z4112,Z614,Z614⟩,⟨Z1768,(R Z5479 u22 22),Z1768,Z1768⟩,⟨(R u113 Z2553 113),(R (R Z6670 u40 40) u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R (R Z3209 u94 94) u110 110)⟩,⟨⟨(R u84 Z1017 84),(R (R Z4492 u27 27) u91 91),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1969 u40 40),(R (R Z5704 u27 27) u91 91),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u113 Z2718 113),(R Z7066 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3653,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),Z4931,(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨(R u107 Z2234 107),(R Z6080 u40 40),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2873,(R Z7468 u40 40),Z2873,Z2873⟩⟩,⟨⟨Z463,Z3840,Z463,Z463⟩,⟨(R u93 (R u87 Z1600 87) 93),(R (R Z5248 u27 27) u91 91),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6406,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3052,(R (R Z7790 u64 64) u94 94),Z3052,Z3052⟩⟩,⟨⟨(R Z746 u16 16),Z4232,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u43 Z1802 43),(R Z5501 u22 22),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2605 113),(R Z6768 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3261⟩,⟨⟨(R u84 Z1033 84),(R (R Z4508 u27 27) u91 91),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z2020 u40 40),Z5768,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2762,(R (R Z7182 u16 16) u40 40),Z2762,Z2762⟩,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3464,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1038 84),Z4556,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z2029,Z5774,Z2029,Z2029⟩,⟨Z2771,(R (R Z7264 u64 64) u94 94),Z2771,Z2771⟩⟩,⟨⟨(R Z189 u72 72),Z3672,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u87 (R u84 Z1234 84) 87),(R Z4958 u22 22),(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,⟨(R u107 Z2239 107),(R Z6108 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2879,(R Z7488 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3849,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1608,(R (R Z5253 u27 27) u91 91),Z1608,Z1608⟩,⟨Z2481,Z6424,Z2481,Z2481⟩,⟨(R Z3074 u64 64),(R (R Z7796 u64 64) u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z755,Z4248,Z755,Z755⟩,⟨(R u107 Z1827 107),(R Z5507 u22 22),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2626,(R Z6775 u16 16),Z2626,Z2626⟩,Z3293⟩⟩,⟨⟨⟨Z35,Z3521,Z35,Z35⟩,⟨Z1122,Z4588,Z1122,Z1122⟩,⟨Z2087,Z5805,Z2087,Z2087⟩,⟨Z2789,(R (R Z7331 u16 16) u64 64),Z2789,Z2789⟩⟩,⟨⟨(R u8 Z251 8),Z3716,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u90 Z1337 90),(R (R Z5000 u27 27) u91 91),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2271 107),Z6188,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2916,(R Z7626 u64 64),Z2916,Z2916⟩⟩,⟨⟨(R u43 Z521 43),Z3880,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1661,Z5287,Z1661,Z1661⟩,⟨(R u113 Z2510 113),(R Z6472 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u45 Z3108 45),(R Z7837 u40 40),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4357 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1882,(R (R Z5677 u27 27) u91 91),Z1882,Z1882⟩,⟨Z2662,(R Z6868 u64 64),Z2662,Z2662⟩,Z3309⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3585,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1175 87),Z4644,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2175,Z5960,Z2175,Z2175⟩,⟨(R u87 Z2820 87),(R Z7373 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u87 Z342 87),Z3771,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R (R Z1435 u20 20) u26 26) u27 27),Z5033,(R (R (R Z1435 u20 20) u26 26) u27 27),(R (R (R Z1435 u20 20) u26 26) u27 27)⟩,⟨(R u45 Z2310 45),(R Z6284 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z2971 u26 26),(R Z7675 u40 40),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z589,Z4087,Z589,Z589⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5449 u22 22) u27 27) u91 91),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2526 49),(R Z6594 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R (R Z4480 u27 27) u91 91),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨(R u109 Z1931 109),(R (R Z5693 u27 27) u91 91),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2686 49),(R Z6995 u40 40),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1191 87),Z4720,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u43 Z2222 43),Z6036,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2853,(R (R Z7394 u16 16) u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u1 Z408 1),Z3824,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u93 (R Z1516 u77 77) 93) u94 94),Z5055,(R (R u93 (R Z1516 u77 77) 93) u94 94),(R (R u93 (R Z1516 u77 77) 93) u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6348 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z2993,(R Z7765 u64 64),Z2993,Z2993⟩⟩,⟨⟨(R u45 Z633 45),(R Z4196 u22 22),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1774,(R Z5485 u22 22),Z1774,Z1774⟩,⟨(R u113 Z2558 113),(R Z6700 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u84 Z1022 84),(R (R Z4497 u27 27) u91 91),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1981,Z5755,Z1981,Z1981⟩,⟨Z2734,(R Z7141 u94 94),Z2734,Z2734⟩,Z3405⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),Z4566,(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z2043,Z5778,Z2043,Z2043⟩,⟨Z2775,(R Z7289 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z200 1),Z3679,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1242,(R Z4962 u22 22),Z1242,Z1242⟩,⟨(R u43 Z2243 43),Z6120,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2883,(R (R Z7538 u64 64) u94 94),Z2883,Z2883⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3860,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u87 Z1618 87),(R (R Z5257 u27 27) u91 91),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2485 u110 110),Z6432,(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3079,(R Z7814 u64 64),Z3079,Z3079⟩⟩,⟨⟨(R Z774 u77 77),(R (R (R Z4323 u22 22) u27 27) u91 91),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1853,(R (R Z5665 u27 27) u91 91),Z1853,Z1853⟩,⟨Z2636,(R Z6787 u40 40),Z2636,Z2636⟩,Z3297⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3545,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1128,Z4604,Z1128,Z1128⟩,⟨(R Z2098 u72 72),Z5830,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2795,(R (R Z7337 u16 16) u40 40),Z2795,Z2795⟩⟩,⟨⟨(R u78 Z282 78),Z3735,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u90 Z1347 90),Z5015,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2275 107),(R Z6234 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u113 Z2934 113),(R Z7642 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3884,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1671,Z5292,Z1671,Z1671⟩,⟨(R u113 Z2514 113),(R Z6490 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u45 Z3119 45),(R (R Z7842 u40 40) u64 64),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4362 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1887,(R (R Z5681 u27 27) u91 91),Z1887,Z1887⟩,⟨Z2666,(R Z6872 u40 40),Z2666,Z2666⟩,Z3313⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3601,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1179 87),Z4682,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2195,Z5980,Z2195,Z2195⟩,⟨Z2827,(R Z7379 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u87 Z346 87),Z3794,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1452 90),Z5038,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2320 109),Z6298,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u90 Z2979 90),(R Z7684 u64 64),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z602,Z4095,Z602,Z602⟩,⟨Z1745,(R (R (R Z5453 u22 22) u27 27) u91 91),Z1745,Z1745⟩,⟨(R u49 Z2530 49),(R (R Z6600 u64 64) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3184 u64 64)⟩,⟨⟨(R (R (R Z958 u20 20) u23 23) u27 27),(R (R Z4484 u27 27) u91 91),(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,⟨Z1950,(R (R Z5697 u27 27) u91 91),Z1950,Z1950⟩,⟨(R u49 Z2693 49),(R Z7030 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3637,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u87 Z1195 87),Z4732,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u107 Z2226 107),Z6050,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7428 u40 40),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z420 1),Z3828,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),(R Z5214 u22 22),(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6380 u40 40),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u43 Z3016 43),(R (R Z7776 u40 40) u94 94),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),(R (R Z4208 u27 27) u91 91),(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110)⟩,⟨Z1781,(R Z5490 u22 22),Z1781,Z1781⟩,⟨(R u49 Z2577 49),(R Z6730 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3238⟩,⟨⟨(R u84 Z1026 84),(R (R Z4501 u27 27) u91 91),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1990 u110 110),Z5760,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2746,(R Z7160 u40 40),Z2746,Z2746⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1068 u23 23) u29 29),Z4576,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2048,Z5786,Z2048,Z2048⟩,⟨Z2780,(R Z7303 u16 16),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z221 65),Z3684,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R Z4992 u27 27) u91 91),(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨(R u43 Z2247 43),Z6140,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2888,(R Z7572 u40 40),Z2888,Z2888⟩⟩,⟨⟨(R u78 Z498 78),Z3864,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1630,Z5272,Z1630,Z1630⟩,⟨(R u49 Z2495 49),Z6442,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3096,(R (R Z7822 u40 40) u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u78 Z807 78),(R Z4336 u22 22),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R Z1862 u40 40),(R (R Z5669 u27 27) u91 91),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2645,(R Z6828 u64 64),Z2645,Z2645⟩,Z3301⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3550,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1137,Z4614,Z1137,Z1137⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5850,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2810 u23 23),(R Z7358 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z296 u72 72),Z3760,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5020,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2294,(R Z6244 u16 16),Z2294,Z2294⟩,⟨Z2947,(R Z7656 u94 94),Z2947,Z2947⟩⟩,⟨⟨(R Z559 u91 91),Z4056,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R Z1675 u94 94),Z5303,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u113 Z2518 113),(R Z6546 u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7850 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R Z4367 u22 22),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨(R u45 Z1892 45),(R (R Z5685 u27 27) u91 91),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u84 Z2670 84),(R Z6883 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3608,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1183 87),Z4692,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R Z2204 u110 110),Z6002,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u87 Z2831 87),(R (R Z7384 u16 16) u40 40),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u8 Z359 8),Z3810,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u84 Z1457 84),Z5042,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z6314 u94 94),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨(R u90 Z2985 90),(R (R Z7704 u64 64) u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z609,Z4104,Z609,Z609⟩,⟨Z1754,(R Z5475 u22 22),Z1754,Z1754⟩,⟨(R u113 Z2550 113),(R Z6630 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3195⟩,⟨⟨(R u87 (R u84 Z969 84) 87),(R (R Z4489 u27 27) u91 91),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨(R Z1966 u40 40),(R (R Z5701 u27 27) u91 91),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u113 Z2712 113),(R Z7056 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3378⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3649,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u87 Z1199 87),Z4928,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u107 Z2230 107),Z6070,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2870,(R Z7457 u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z446 65),Z3832,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1572,(R Z5219 u22 22),Z1572,Z1572⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6400 u64 64),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R u107 Z3037 107),(R (R Z7785 u40 40) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z724,Z4216,Z724,Z724⟩,⟨(R u43 Z1792 43),(R Z5495 u22 22),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2588 49),(R Z6758 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3252⟩,⟨⟨(R u84 Z1030 84),(R (R Z4505 u27 27) u91 91),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1996,Z5765,Z1996,Z1996⟩,⟨(R Z2757 u22 22),(R Z7169 u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3505,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),Z4584,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2080,Z5800,Z2080,Z2080⟩,⟨Z2784,(R (R Z7319 u16 16) u64 64),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z233 65),Z3710,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 (R u90 Z1287 90) 93),(R (R Z4996 u27 27) u91 91),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u43 Z2251 43),Z6160,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2893,(R (R Z7604 u64 64) u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u90 Z505 90),Z3874,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5279,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),Z6464,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3102,(R Z7832 u64 64),Z3102,Z3102⟩⟩,⟨⟨(R u78 Z816 78),(R Z4348 u22 22),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1876,(R (R Z5673 u27 27) u91 91),Z1876,Z1876⟩,⟨(R Z2653 u20 20),(R Z6852 u94 94),(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3557,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1144,Z4632,Z1144,Z1144⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5866,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2816,(R (R Z7366 u16 16) u94 94),Z2816,Z2816⟩⟩,⟨⟨(R u8 Z309 8),Z3764,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5026,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u45 Z2306 45),(R (R Z6260 u16 16) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2958,(R Z7667 u40 40),Z2958,Z2958⟩⟩,⟨⟨Z579,(R (R Z4075 u27 27) u91 91),Z579,Z579⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z5445 u22 22) u27 27) u91 91),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2522,(R (R Z6578 u40 40) u94 94),Z2522,Z2522⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R Z4476 u27 27) u91 91),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u109 Z1918 109),(R (R Z5689 u27 27) u91 91),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u84 Z2674 84),(R (R Z6931 u16 16) u64 64),(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1187 87),Z4704,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2214 43),Z6020,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2840,(R Z7388 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3817,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R u93 Z1507 93),Z5046,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2334 45),(R Z6328 u40 40),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2989,(R Z7755 u40 40),Z2989,Z2989⟩⟩,⟨⟨Z615,Z4114,Z615,Z615⟩,⟨Z1769,(R Z5480 u22 22),Z1769,Z1769⟩,⟨(R u113 Z2554 113),(R (R Z6672 u40 40) u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R (R Z3210 u94 94) u110 110)⟩,⟨⟨(R u84 Z1018 84),(R (R Z4493 u27 27) u91 91),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1973,(R (R Z5705 u27 27) u91 91),Z1973,Z1973⟩,⟨(R u113 Z2719 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3654,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u87 (R u84 Z1228 84) 87),Z4935,(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,⟨(R u107 Z2235 107),Z6084,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2874,(R Z7473 u64 64),Z2874,Z2874⟩⟩,⟨⟨Z474,Z3842,Z474,Z474⟩,⟨(R u93 Z1601 93),(R (R Z5249 u27 27) u91 91),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6410,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3054,(R Z7791 u94 94),Z3054,Z3054⟩⟩,⟨⟨(R Z747 u16 16),Z4236,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1807,(R Z5503 u22 22),Z1807,Z1807⟩,⟨(R u113 Z2612 113),(R (R Z6770 u16 16) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3262⟩,⟨⟨(R u84 Z1034 84),(R (R Z4509 u27 27) u91 91),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z2021 u40 40),Z5769,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2763,(R Z7232 u40 40),Z2763,Z2763⟩,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3465,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1039 84),Z4558,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z2032,Z5775,Z2032,Z2032⟩,⟨Z2772,(R Z7277 u64 64),Z2772,Z2772⟩⟩,⟨⟨Z194,Z3674,Z194,Z194⟩,⟨(R u87 Z1236 87),(R Z4959 u22 22),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u107 Z2240 107),Z6112,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2880,(R Z7506 u40 40),Z2880,Z2880⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3854,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u93 (R u87 Z1612 87) 93),(R (R Z5254 u27 27) u91 91),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R Z2482 u110 110),(R Z6426 u40 40),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨(R Z3075 u64 64),(R Z7804 u40 40),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z758,Z4252,Z758,Z758⟩,⟨(R u107 Z1828 107),(R Z5508 u22 22),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2628,(R Z6776 u16 16),Z2628,Z2628⟩,Z3294⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3522,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1124,Z4592,Z1124,Z1124⟩,⟨Z2089,Z5811,Z2089,Z2089⟩,⟨Z2790,(R Z7332 u16 16),Z2790,Z2790⟩⟩,⟨⟨(R u8 Z260 8),Z3719,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u90 Z1341 90),(R (R Z5001 u27 27) u91 91),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2272 107),Z6208,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u113 Z2921 113),(R Z7629 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u43 Z525 43),Z3881,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1668,Z5289,Z1668,Z1668⟩,⟨(R u113 Z2511 113),Z6480,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u45 Z3111 45),(R Z7838 u40 40),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4358 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1884,(R (R Z5678 u27 27) u91 91),Z1884,Z1884⟩,⟨(R u84 Z2663 84),(R Z6869 u40 40),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3586,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1176 87),Z4648,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2176,Z5964,Z2176,Z2176⟩,⟨Z2821,(R (R Z7376 u16 16) u64 64),Z2821,Z2821⟩⟩,⟨⟨(R u87 Z343 87),Z3773,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1439 u20 20) u26 26),Z5034,(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u45 Z2311 45),(R (R Z6290 u16 16) u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z2972 u26 26),(R Z7676 u40 40),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R Z590 u16 16),Z4088,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1731,(R (R (R Z5450 u22 22) u27 27) u91 91),Z1731,Z1731⟩,⟨(R u49 Z2527 49),(R (R Z6597 u64 64) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u90 Z926 90),(R (R Z4481 u27 27) u91 91),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1939,(R (R Z5694 u27 27) u91 91),Z1939,Z1939⟩,⟨(R u49 Z2687 49),(R Z7005 u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3327⟩⟩,⟨⟨⟨Z139,Z3632,Z139,Z139⟩,⟨(R u87 Z1192 87),Z4722,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u43 Z2223 43),(R Z6040 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z7396 u16 16) u64 64),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z411 1),Z3825,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R u93 (R Z1517 u77 77) 93) u94 94),Z5056,(R (R u93 (R Z1517 u77 77) 93) u94 94),(R (R u93 (R Z1517 u77 77) 93) u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6350,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z2999,(R Z7767 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R (R Z639 u14 14) u29 29),(R (R Z4205 u27 27) u91 91),(R (R Z639 u14 14) u29 29),(R (R Z639 u14 14) u29 29)⟩,⟨Z1778,(R Z5486 u22 22),Z1778,Z1778⟩,⟨Z2574,(R Z6708 u64 64),Z2574,Z2574⟩,(R Z3235 u64 64)⟩,⟨⟨(R u84 Z1023 84),(R (R Z4498 u27 27) u91 91),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1982,Z5757,Z1982,Z1982⟩,⟨Z2736,(R (R Z7144 u64 64) u94 94),Z2736,Z2736⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),Z4568,(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z2044,Z5780,Z2044,Z2044⟩,⟨Z2776,(R Z7291 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R u1 Z201 1),Z3680,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u84 Z1245 84),(R Z4963 u22 22),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u43 Z2244 43),Z6124,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2884,(R Z7551 u64 64),Z2884,Z2884⟩⟩,⟨⟨(R u78 Z492 78),Z3861,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1625,Z5269,Z1625,Z1625⟩,⟨(R u49 Z2490 49),Z6434,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3089,(R Z7816 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R Z776 u77 77),(R (R (R Z4324 u22 22) u27 27) u91 91),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R Z1858 u40 40),(R (R Z5666 u27 27) u91 91),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2639,(R Z6800 u40 40),Z2639,Z2639⟩,Z3298⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3546,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1131,Z4608,Z1131,Z1131⟩,⟨(R Z2099 u72 72),Z5835,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2801,(R Z7339 u16 16),Z2801,Z2801⟩⟩,⟨⟨(R u78 Z290 78),Z3756,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u90 Z1348 90),Z5017,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2276 107),(R Z6236 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u113 Z2937 113),(R Z7646 u40 40),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3885,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1672 u94 94),Z5297,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2515 113),(R Z6492 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 Z3134 109),(R Z7845 u64 64),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4364 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1888,(R (R Z5682 u27 27) u91 91),Z1888,Z1888⟩,⟨(R u84 Z2667 84),(R (R Z6873 u40 40) u64 64),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3314⟩⟩,⟨⟨⟨Z88,Z3602,Z88,Z88⟩,⟨(R u87 Z1180 87),Z4684,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2201,Z5984,Z2201,Z2201⟩,⟨(R u87 Z2828 87),(R Z7380 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z348 u72 72),Z3795,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 (R u84 Z1453 84) 90),Z5039,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u109 Z2322 109),Z6300,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u90 Z2982 90),(R Z7686 u64 64),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z604,Z4098,Z604,Z604⟩,⟨Z1746,(R Z5467 u22 22),Z1746,Z1746⟩,⟨(R u49 Z2531 49),(R Z6606 u40 40),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3185⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R (R Z4485 u27 27) u91 91),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1962,(R (R Z5698 u27 27) u91 91),Z1962,Z1962⟩,⟨(R u49 Z2694 49),(R Z7033 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3639,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u87 Z1196 87),(R Z4922 u22 22),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u107 Z2227 107),Z6056,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2867,(R Z7433 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z429,Z3829,Z429,Z429⟩,⟨(R (R (R Z1542 u14 14) u26 26) u29 29),(R Z5215 u22 22),(R (R (R Z1542 u14 14) u26 26) u29 29),(R (R (R Z1542 u14 14) u26 26) u29 29)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6384,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u107 Z3028 107),(R Z7778 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),Z4213,(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110)⟩,⟨Z1782,(R Z5491 u22 22),Z1782,Z1782⟩,⟨(R u49 Z2578 49),(R Z6732 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3239⟩,⟨⟨(R u84 Z1027 84),(R (R Z4502 u27 27) u91 91),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1991 u110 110),Z5761,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2748,(R Z7161 u40 40),Z2748,Z2748⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 (R u87 Z1070 87) 93),Z4578,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z2076,Z5788,Z2076,Z2076⟩,⟨Z2781,(R (R Z7306 u16 16) u64 64),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z226 65),Z3688,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1278 u26 26) u27 27),(R (R Z4993 u27 27) u91 91),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u43 Z2248 43),(R Z6148 u40 40),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2889,Z7573,Z2889,Z2889⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3866,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1636,Z5274,Z1636,Z1636⟩,⟨(R u49 Z2496 49),Z6444,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3099,(R Z7826 u64 64),Z3099,Z3099⟩⟩,⟨⟨Z810,(R Z4340 u22 22),Z810,Z810⟩,⟨(R Z1863 u40 40),(R (R Z5670 u27 27) u91 91),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R Z2650 u20 20),(R Z6833 u40 40),(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3302⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3551,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1140,Z4616,Z1140,Z1140⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5851,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2811 u23 23),(R Z7360 u16 16),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z300,Z3761,Z300,Z300⟩,⟨(R (R u90 Z1355 90) u94 94),Z5021,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u45 Z2299 45),(R Z6246 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2949,(R (R Z7659 u64 64) u94 94),Z2949,Z2949⟩⟩,⟨⟨Z565,(R Z4064 u22 22),Z565,Z565⟩,⟨(R Z1677 u94 94),Z5305,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2519 113),(R Z6548 u40 40),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u109 Z3143 109),(R Z7851 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R Z4368 u22 22),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨(R u45 Z1898 45),(R (R Z5686 u27 27) u91 91),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2671,(R Z6895 u40 40),Z2671,Z2671⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1184 87),Z4696,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z2206 u110 110),(R Z6006 u40 40),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u87 Z2832 87),(R (R Z7385 u16 16) u40 40),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u8 Z365 8),Z3811,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u84 Z1459 84),Z5043,(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u45 Z2330 45),(R Z6316 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2986,(R (R Z7740 u64 64) u94 94),Z2986,Z2986⟩⟩,⟨⟨Z612,Z4108,Z612,Z612⟩,⟨Z1755,(R Z5477 u22 22),Z1755,Z1755⟩,⟨(R u113 Z2551 113),Z6648,(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R (R Z3207 u94 94) u110 110)⟩,⟨⟨(R u87 Z981 87),(R (R Z4490 u27 27) u91 91),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R Z1967 u40 40),(R (R Z5702 u27 27) u91 91),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u113 Z2713 113),(R (R Z7062 u16 16) u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3380⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3651,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1201,Z4929,Z1201,Z1201⟩,⟨(R u107 Z2232 107),Z6072,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2871,(R (R Z7460 u64 64) u94 94),Z2871,Z2871⟩⟩,⟨⟨(R Z455 u77 77),Z3833,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1582,(R Z5220 u22 22),Z1582,Z1582⟩,⟨(R (R Z2457 u16 16) u40 40),Z6402,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R u107 Z3042 107),(R (R (R Z7786 u40 40) u64 64) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z736,Z4220,Z736,Z736⟩,⟨(R u43 Z1793 43),(R Z5496 u22 22),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2602 113),(R Z6764 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3258⟩,⟨⟨(R u84 Z1031 84),(R (R Z4506 u27 27) u91 91),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z2017 u40 40),Z5766,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R Z2759 u22 22),(R Z7171 u64 64),(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3506,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1077 93),Z4585,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2081,Z5802,Z2081,Z2081⟩,⟨Z2785,(R Z7320 u16 16),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z239 65),Z3712,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1290 90),(R (R Z4997 u27 27) u91 91),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u43 Z2252 43),(R Z6168 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u49 Z2895 49),(R Z7617 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z512,Z3875,Z512,Z512⟩,⟨(R (R Z1651 u16 16) u64 64),Z5281,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),Z6466,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3103,(R Z7833 u40 40),Z3103,Z3103⟩⟩,⟨⟨(R u78 Z819 78),(R Z4352 u22 22),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1878,(R (R Z5674 u27 27) u91 91),Z1878,Z1878⟩,⟨(R Z2654 u20 20),(R (R Z6855 u64 64) u94 94),(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3560,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1145 u94 94),Z4636,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5868,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u87 Z2817 87),(R (R Z7367 u16 16) u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z326 u23 23),Z3765,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1413,Z5027,Z1413,Z1413⟩,⟨(R u45 Z2307 45),(R Z6264 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2960,(R Z7672 u64 64),Z2960,Z2960⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4076 u27 27) u91 91),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z5446 u22 22) u27 27) u91 91),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2523 49),(R (R Z6580 u40 40) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R (R Z4477 u27 27) u91 91),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨(R u109 Z1924 109),(R (R Z5690 u27 27) u91 91),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2675,(R Z6970 u64 64),Z2675,Z2675⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3617,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1188 87),Z4708,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u43 Z2217 43),Z6024,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2841,(R (R Z7391 u16 16) u64 64),Z2841,Z2841⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3818,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u93 Z1510 93),Z5048,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2335 45),Z6336,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u90 Z2990 90),(R Z7757 u40 40),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z616,Z4116,Z616,Z616⟩,⟨Z1770,(R Z5481 u22 22),Z1770,Z1770⟩,⟨(R u113 Z2555 113),Z6680,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3211⟩,⟨⟨(R u84 Z1019 84),(R (R Z4494 u27 27) u91 91),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1975,(R (R Z5706 u27 27) u91 91),Z1975,Z1975⟩,⟨(R u113 Z2720 113),(R Z7112 u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3395⟩⟩,⟨⟨⟨Z182,Z3656,Z182,Z182⟩,⟨(R u87 Z1229 87),Z4936,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u107 Z2236 107),Z6092,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2876,(R Z7475 u40 40),Z2876,Z2876⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3843,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u93 Z1602 93),(R (R Z5250 u27 27) u91 91),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨Z2478,(R Z6414 u94 94),Z2478,Z2478⟩,⟨Z3061,(R Z7792 u94 94),Z3061,Z3061⟩⟩,⟨⟨(R Z748 u16 16),Z4240,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1815 107),(R Z5504 u22 22),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2614 113),(R Z6772 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3263⟩,⟨⟨(R u84 Z1035 84),(R (R Z4510 u27 27) u91 91),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z2022,Z5771,Z2022,Z2022⟩,⟨Z2764,(R Z7237 u64 64),Z2764,Z2764⟩,Z3445⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35625 ok35625)
