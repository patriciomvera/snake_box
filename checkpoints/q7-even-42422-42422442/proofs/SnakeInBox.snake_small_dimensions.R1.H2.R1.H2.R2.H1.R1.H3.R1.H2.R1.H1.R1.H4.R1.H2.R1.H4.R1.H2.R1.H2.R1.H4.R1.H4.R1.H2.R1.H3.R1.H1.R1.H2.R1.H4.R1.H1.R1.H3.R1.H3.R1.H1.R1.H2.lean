import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s10458 : Store4 := (node (node (node (node (node (lf 1138823) (lf 1007691) (lf 855780690384879664) (lf 1138823)) (node (lf 15503646887) (lf 141303419363537) (lf 15503646887) (lf 15503646887)) (node (lf 1126002723126591642) (lf 141303956119745) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1504262753983479822) (lf 3408255) (lf 1504262753983479822) (lf 1504262753983479822))) (node (node (lf 13691363466) (lf 23623114840) (lf 13691363466) (lf 13691363466)) (node (lf 16107700401) (lf 991351) (lf 16107700401) (lf 16107700401)) (node (lf 35738356260913) (lf 3178813) (lf 35738356260913) (lf 35738356260913)) (node (lf 1744981) (lf 1835104) (lf 1744981) (lf 1744981))) (node (node (lf 12282159251) (lf 66528037642341) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 9445854496202495295672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 11953940561512800755716) (lf 3424599) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 2023641) (lf 140746615840776) (lf 2023641) (lf 2023641))) (node (node (lf 1269907) (lf 139104396091597) (lf 1269907) (lf 1269907)) (node (lf 136902151184567) (lf 140754468946164) (lf 136902151184567) (lf 136902151184567)) (node (lf 12101532535098123534344) (lf 3539313) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 6510288921) (lf 1153018270757289992) (lf 6510288921) (lf 6510288921)))) (node (node (node (lf 13355786375) (lf 1126021966727823514) (lf 13355786375) (lf 13355786375)) (node (lf 1908913) (lf 111830139851395719213236274) (lf 1908913) (lf 1908913)) (node (lf 4362592315) (lf 1157563658807279808) (lf 4362592315) (lf 4362592315)) (node (lf 123709085573325) (lf 1245208) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 149536802717704) (lf 1153045214564909216) (lf 149536802717704) (lf 149536802717704)) (node (lf 12550824083) (lf 16712130743) (lf 12550824083) (lf 12550824083)) (node (lf 1441187619047702576) (lf 3440961) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1098997070630109380) (lf 102266795671606) (lf 1098997070630109380) (lf 1098997070630109380))) (node (node (lf 31337759301641) (lf 16712016103) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651826838) (lf 1007675) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14228717765) (lf 3440993) (lf 14228717765) (lf 14228717765)) (node (lf 2023647) (lf 14966587452) (lf 2023647) (lf 2023647))) (node (node (lf 12550627467) (lf 7584211051) (lf 12550627467) (lf 12550627467)) (node (lf 1581241) (lf 210014909153390) (lf 1581241) (lf 1581241)) (node (lf 8560262138234951729288) (lf 3375481) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15101272277) (lf 91270203015206) (lf 15101272277) (lf 15101272277)))) (node (node (node (lf 110511187370119) (lf 8389369933) (lf 110511187370119) (lf 110511187370119)) (node (lf 15704875146) (lf 68727597867093) (lf 15704875146) (lf 15704875146)) (node (lf 4228341815) (lf 3408145) (lf 4228341815) (lf 4228341815)) (node (lf 132506252353743) (lf 138548666662936) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 1220755) (lf 16242262246) (lf 1220755) (lf 1220755)) (node (lf 2007219) (lf 13872496543863466164312) (lf 2007219) (lf 2007219)) (node (lf 141300197630113) (lf 3260741) (lf 141300197630113) (lf 141300197630113)) (node (lf 729111) (lf 102266795671606) (lf 729111) (lf 729111))) (node (node (lf 10330573028832560988180) (lf 7449976939) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 66524279136281) (lf 16846315707) (lf 66524279136281) (lf 66524279136281)) (node (lf 6912811079) (lf 3195235) (lf 6912811079) (lf 6912811079)) (node (lf 2023575) (lf 1004403883784994864) (lf 2023575) (lf 2023575))) (node (node (lf 10738630796) (lf 131957436268750) (lf 10738630796) (lf 10738630796)) (node (lf 16711688377) (lf 141304224751857) (lf 16711688377) (lf 16711688377)) (node (lf 13893214411) (lf 3506553) (lf 13893214411) (lf 13893214411)) (node (lf 15101272265) (lf 114361021759536) (lf 15101272265) (lf 15101272265)))) (node (node (node (lf 11476770955) (lf 193520556802136) (lf 11476770955) (lf 11476770955)) (node (lf 7583834161) (lf 16712114389) (lf 7583834161) (lf 7583834161)) (node (lf 12886466746) (lf 3490073) (lf 12886466746) (lf 12886466746)) (node (lf 696403) (lf 1638472) (lf 696403) (lf 696403))) (node (node (lf 1237015) (lf 7449927751) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 9445854497302812360888) (lf 1499191) (lf 1499191)) (node (lf 1153027619828400288) (lf 3457359) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 12618104419557378146326) (lf 131955220676686) (lf 12618104419557378146326) (lf 12618104419557378146326))) (node (node (lf 7969714099905612644488) (lf 1941613) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1515703) (lf 14020088513050675347548) (lf 1515703) (lf 1515703)) (node (lf 1646665) (lf 3285391) (lf 1646665) (lf 1646665)) (node (lf 8120901717) (lf 1004407182856798264) (lf 8120901717) (lf 8120901717))) (node (node (lf 123708011454617) (lf 62129856913457) (lf 123708011454617) (lf 123708011454617)) (node (lf 855786745484361882) (lf 141304224686273) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 130305886871693) (lf 3416479) (lf 130305886871693) (lf 130305886871693)) (node (lf 14564270233) (lf 855785095008075832) (lf 14564270233) (lf 14564270233))))) (node (node (node (node (lf 9799024774) (lf 2056415) (lf 1062963873080770608) (lf 9799024774)) (node (lf 1450151) (lf 141303419347121) (lf 1450151) (lf 1450151)) (node (lf 68723839311931) (lf 141303419248833) (lf 68723839311931) (lf 68723839311931)) (node (lf 131405666967695) (lf 3441023) (lf 131405666967695) (lf 131405666967695))) (node (node (lf 647183) (lf 141302345375905) (lf 647183) (lf 647183)) (node (lf 1466419) (lf 8121147447) (lf 1466419) (lf 1466419)) (node (lf 35738356228145) (lf 3244349) (lf 35738356228145) (lf 35738356228145)) (node (lf 64327135043605) (lf 1966192) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 12282159239) (lf 66528037642313) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925158) (lf 2056315) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 117111747322053) (lf 3539287) (lf 117111747322053) (lf 117111747322053)) (node (lf 1777815) (lf 122607358967856) (lf 1777815) (lf 1777815))) (node (node (lf 1269899) (lf 131957302051020) (lf 1269899) (lf 1269899)) (node (lf 12416639129) (lf 140754468946156) (lf 12416639129) (lf 12416639129)) (node (lf 12101532535098123517960) (lf 3359091) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 8120901705) (lf 1153029265873731592) (lf 8120901705) (lf 8120901705)))) (node (node (node (lf 1122313) (lf 6510321749) (lf 1122313) (lf 1122313)) (node (lf 1908873) (lf 9224480056519836713138) (lf 1908873) (lf 1908873)) (node (lf 4362592311) (lf 1157561459784024256) (lf 4362592311) (lf 4362592311)) (node (lf 132505178595533) (lf 116558433779736) (lf 132505178595533) (lf 132505178595533))) (node (node (lf 149536802701320) (lf 1153045214564843680) (lf 149536802701320) (lf 149536802701320)) (node (lf 16308986035) (lf 16577880247) (lf 16308986035) (lf 16308986035)) (node (lf 1441187619047669808) (lf 3522881) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 972894631594852500) (lf 105565330604086) (lf 972894631594852500) (lf 972894631594852500))) (node (node (lf 31337759285257) (lf 136905372803273) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515577) (lf 16980599027) (lf 1515577) (lf 1515577)) (node (lf 14228750533) (lf 3514795) (lf 14228750533) (lf 14228750533)) (node (lf 1826967) (lf 122608298491966) (lf 1826967) (lf 1826967))) (node (node (lf 10738679956) (lf 7584211023) (lf 10738679956) (lf 10738679956)) (node (lf 16711688377) (lf 210014909153342) (lf 16711688377) (lf 16711688377)) (node (lf 8560262142083443769480) (lf 3408249) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 14564368585) (lf 828759099197292592) (lf 14564368585) (lf 14564368585)))) (node (node (node (lf 13490004103) (lf 1843423) (lf 13490004103) (lf 13490004103)) (node (lf 7449485351) (lf 68727329300565) (lf 7449485351) (lf 7449485351)) (node (lf 516155) (lf 3522833) (lf 516155) (lf 516155)) (node (lf 123709085556937) (lf 1490998) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 1253525) (lf 7047258181) (lf 1253525) (lf 1253525)) (node (lf 16443138197) (lf 13872496543863466033208) (lf 16443138197) (lf 16443138197)) (node (lf 869299194036617376) (lf 3211591) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 974919) (lf 109963377180726) (lf 974919) (lf 974919))) (node (node (lf 10330573028832560988168) (lf 15906726059) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 66524816023577) (lf 16846250171) (lf 66524816023577) (lf 66524816023577)) (node (lf 12027736546106405347334) (lf 3228003) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 9076798002143725928598) (lf 122607358148656) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 12953329817) (lf 131957436235982) (lf 12953329817) (lf 12953329817)) (node (lf 16711622809) (lf 141304224751841) (lf 16711622809) (lf 16711622809)) (node (lf 15772262603) (lf 3187075) (lf 15772262603) (lf 15772262603)) (node (lf 16711950553) (lf 1062946279820984368) (lf 16711950553) (lf 16711950553)))) (node (node (node (lf 13624500363) (lf 193520556802136) (lf 13624500363) (lf 13624500363)) (node (lf 925745) (lf 16980549845) (lf 925745) (lf 925745)) (node (lf 12886466742) (lf 3522841) (lf 12886466742) (lf 12886466742)) (node (lf 1745107) (lf 1671244) (lf 1745107) (lf 1745107))) (node (node (lf 3691192343) (lf 15503777959) (lf 3691192343) (lf 3691192343)) (node (lf 34638441930803) (lf 9445854497302812229816) (lf 34638441930803) (lf 34638441930803)) (node (lf 1613893) (lf 3391829) (lf 1613893) (lf 1613893)) (node (lf 1777875) (lf 136353267253326) (lf 1777875) (lf 1777875))) (node (node (lf 7969822190145161576596) (lf 68727060930661) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416639129) (lf 14020088513050675216444) (lf 12416639129) (lf 12416639129)) (node (lf 57729259987013) (lf 3375473) (lf 57729259987013) (lf 57729259987013)) (node (lf 5973385241) (lf 122608297689148) (lf 5973385241) (lf 5973385241))) (node (node (lf 123158188531864) (lf 1657386792662171696) (lf 123158188531864) (lf 123158188531864)) (node (lf 1126004372998078634) (lf 141304224555201) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 130306155323589) (lf 3506557) (lf 130306155323589) (lf 130306155323589)) (node (lf 16711884953) (lf 104464342564924) (lf 16711884953) (lf 16711884953))))) (node (node (node (node (lf 4630683653) (lf 1826971) (lf 1153051258790969392) (lf 4630683653)) (node (lf 1368201) (lf 141303419314353) (lf 1368201) (lf 1368201)) (node (lf 173727132655674) (lf 1157563659344281824) (lf 173727132655674) (lf 173727132655674)) (node (lf 8781650092566125297862) (lf 3473791) (lf 8781650092566125297862) (lf 8781650092566125297862))) (node (node (lf 13825597578) (lf 1153045214564909264) (lf 13825597578) (lf 13825597578)) (node (lf 12550856883) (lf 974903) (lf 12550856883) (lf 12550856883)) (node (lf 35738222010417) (lf 3375425) (lf 35738222010417) (lf 35738222010417)) (node (lf 102762974726248130400632900) (lf 2031736) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 1253401) (lf 13282160193960349040712) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925142) (lf 1024123) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 116561924391109) (lf 3375457) (lf 116561924391109) (lf 116561924391109)) (node (lf 1728711) (lf 122607895838776) (lf 1728711) (lf 1728711))) (node (node (lf 1532059) (lf 138554573168844) (lf 1532059) (lf 1532059)) (node (lf 16711622839) (lf 139105000128748) (lf 16711622839) (lf 16711622839)) (node (lf 8560262142083443769540) (lf 3391859) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 5973286937) (lf 792721504877281294) (lf 5973286937) (lf 5973286937)))) (node (node (node (lf 4899151881) (lf 8389402717) (lf 4899151881) (lf 4899151881)) (node (lf 1044936280432230536) (lf 2007157) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 4362592311) (lf 3252619) (lf 4362592311) (lf 4362592311)) (node (lf 123709085573321) (lf 123155503644696) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 7748434236364146507923) (lf 1594336947366314084) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133603213631667) (lf 2039929) (lf 133603213631667) (lf 133603213631667)) (node (lf 106115691323553) (lf 3547567) (lf 106115691323553) (lf 106115691323553)) (node (lf 1098997070630109332) (lf 131953610063926) (lf 1098997070630109332) (lf 1098997070630109332))) (node (node (lf 10330428896601853558792) (lf 16712081641) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953558553) (lf 16980599019) (lf 35737953558553) (lf 35737953558553)) (node (lf 1630279) (lf 3539297) (lf 1630279) (lf 1630279)) (node (lf 2023623) (lf 17181179987) (lf 2023623) (lf 2023623))) (node (node (lf 10738679948) (lf 925807) (lf 10738679948) (lf 10738679948)) (node (lf 1515673) (lf 210014909087806) (lf 1515673) (lf 1515673)) (node (lf 8560262142083443753096) (lf 3424633) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16711885013) (lf 96767761154096) (lf 16711885013) (lf 16711885013)))) (node (node (node (lf 13490135177) (lf 1827023) (lf 13490135177) (lf 13490135177)) (node (lf 1450033) (lf 16712114419) (lf 1450033) (lf 1450033)) (node (lf 516151) (lf 3375385) (lf 516151) (lf 516151)) (node (lf 132506252353741) (lf 1523770) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 14295441557) (lf 7315693637) (lf 14295441557) (lf 14295441557)) (node (lf 2007189) (lf 13872496543862660726840) (lf 2007189) (lf 2007189)) (node (lf 1153027620231119024) (lf 3424585) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 581655) (lf 113261912113206) (lf 581655) (lf 581655))) (node (node (lf 10330573028832560971784) (lf 16846250155) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1405189058732695606) (lf 2072701) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 13893181639) (lf 3211625) (lf 13893181639) (lf 13893181639)) (node (lf 6510288981) (lf 1004407182319927344) (lf 6510288981) (lf 6510288981))) (node (node (lf 15100813465) (lf 1974385) (lf 15100813465) (lf 15100813465)) (node (lf 34638710399027) (lf 141304224751809) (lf 34638710399027) (lf 34638710399027)) (node (lf 12249124504285601153092) (lf 3219847) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15101272217) (lf 1071953479075741744) (lf 15101272217) (lf 15101272217)))) (node (node (node (lf 1155085) (lf 193520556802136) (lf 1155085) (lf 1155085)) (node (lf 7583834161) (lf 1135043461982863572) (lf 7583834161) (lf 7583834161)) (node (lf 1581121) (lf 3359031) (lf 1581121) (lf 1581121)) (node (lf 1990867) (lf 1687630) (lf 1990867) (lf 1990867))) (node (node (lf 10268893319) (lf 1908841) (lf 10268893319) (lf 10268893319)) (node (lf 93696104703966975552176150) (lf 9187586568371679461560) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 46734412161093) (lf 3490133) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827033) (lf 138552290541646) (lf 1827033) (lf 1827033))) (node (node (lf 7969822186296669536392) (lf 68727060930637) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16711622839) (lf 14020088513050138345532) (lf 16711622839) (lf 16711622839)) (node (lf 57729259970569) (lf 3457393) (lf 57729259970569) (lf 57729259970569)) (node (lf 6510288969) (lf 87970057519112) (lf 6510288969) (lf 6510288969))) (node (node (lf 1368103) (lf 1657386792662138928) (lf 1368103) (lf 1368103)) (node (lf 1126004372998078618) (lf 141303956250849) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 114912724033677) (lf 3359103) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150593986187708924056) (lf 107762877497404) (lf 9150593986187708924056) (lf 9150593986187708924056))))) (node (node (node (node (lf 4764852231) (lf 2056347) (lf 140751448506424) (lf 4764852231)) (node (lf 1450121) (lf 9445818464106941382832) (lf 1450121) (lf 1450121)) (node (lf 1564735) (lf 1157563659344150720) (lf 1564735) (lf 1564735)) (node (lf 114912858317001) (lf 3539327) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 13825597574) (lf 1013431976446263456) (lf 13825597574) (lf 13825597574)) (node (lf 12282388627) (lf 16712130791) (lf 12282388627) (lf 12282388627)) (node (lf 1441187619047702584) (lf 3408193) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 102762974726248130400632852) (lf 2064508) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 31337759301653) (lf 136905372803303) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076626847213796245654) (lf 8389615675) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 13691846853) (lf 3408225) (lf 13691846853) (lf 13691846853)) (node (lf 2023635) (lf 14161281084) (lf 2023635) (lf 2023635))) (node (node (lf 12550627475) (lf 1957999) (lf 12550627475) (lf 12550627475)) (node (lf 136901614297241) (lf 140754468897004) (lf 136901614297241) (lf 136901614297241)) (node (lf 8560226109437932765320) (lf 3252619) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8120901657) (lf 1153018271159943182) (lf 8120901657) (lf 8120901657)))) (node (node (node (lf 10268778631) (lf 8389369941) (lf 10268778631) (lf 10268778631)) (node (lf 12483649674) (lf 68727329415253) (lf 12483649674) (lf 12483649674)) (node (lf 532543) (lf 3547567) (lf 532543) (lf 532543)) (node (lf 132505178595529) (lf 136349643374616) (lf 132505178595529) (lf 132505178595529))) (node (node (lf 1220629) (lf 1925351) (lf 1220629) (lf 1220629)) (node (lf 12416606357) (lf 66528306077753) (lf 12416606357) (lf 12416606357)) (node (lf 141300197744801) (lf 3227973) (lf 141300197744801) (lf 141300197744801)) (node (lf 1098995421161226388) (lf 105565599039546) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 10330573011789929414664) (lf 16712016073) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 66524816023607) (lf 16980598971) (lf 66524816023607) (lf 66524816023607)) (node (lf 5302198343) (lf 3162467) (lf 5302198343) (lf 5302198343)) (node (lf 1630359) (lf 17181696160) (lf 1630359) (lf 1630359))) (node (node (lf 10335977612) (lf 909391) (lf 10335977612) (lf 10335977612)) (node (lf 2039993) (lf 210014640652350) (lf 2039993) (lf 2039993)) (node (lf 5302231115) (lf 3449251) (lf 5302231115) (lf 5302231115)) (node (lf 14564368537) (lf 855780696961564720) (lf 14564368537) (lf 14564368537)))) (node (node (node (lf 109961364447366) (lf 1843297) (lf 109961364447366) (lf 109961364447366)) (node (lf 532529) (lf 16980582645) (lf 532529) (lf 532529)) (node (lf 106115691405495) (lf 3424537) (lf 106115691405495) (lf 106115691405495)) (node (lf 132506252353737) (lf 1572928) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 1745045) (lf 7449944167) (lf 1745045) (lf 1745045)) (node (lf 134152768077972) (lf 9445854497302812360920) (lf 134152768077972) (lf 134152768077972)) (node (lf 1153027620231119008) (lf 3391821) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 974871) (lf 136351656640566) (lf 974871) (lf 974871))) (node (node (lf 6789122479188201341064) (lf 15772246187) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953526455) (lf 68727329366077) (lf 12953526455) (lf 12953526455)) (node (lf 13490512007) (lf 3228009) (lf 13490512007) (lf 13490512007)) (node (lf 5973385289) (lf 122607895019576) (lf 5973385289) (lf 5973385289))) (node (node (lf 15101075617) (lf 62129856946281) (lf 15101075617) (lf 15101075617)) (node (lf 138001528610987) (lf 141304224686305) (lf 138001528610987) (lf 138001528610987)) (node (lf 12249124504285601153036) (lf 3391869) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16711885001) (lf 101165807665208) (lf 16711885001) (lf 16711885001)))) (node (node (node (lf 13758472331) (lf 23623114844) (lf 13758472331) (lf 13758472331)) (node (lf 16174817457) (lf 2023543) (lf 16174817457) (lf 16174817457)) (node (lf 35738356260921) (lf 3277113) (lf 35738356260921) (lf 35738356260921)) (node (lf 1728659) (lf 1736788) (lf 1728659) (lf 1728659))) (node (node (lf 12282175639) (lf 66528037642343) (lf 12282175639) (lf 12282175639)) (node (lf 93696104730989123407757334) (lf 9445854497302006923448) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 55531042054213) (lf 3359063) (lf 55531042054213) (lf 55531042054213)) (node (lf 1777863) (lf 123159530176596) (lf 1777863) (lf 1777863))) (node (node (lf 7969822190145161560200) (lf 139104127639757) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115288719513) (lf 141304224719085) (lf 106115288719513) (lf 106115288719513)) (node (lf 12101460469257547055112) (lf 3482023) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 8120967257) (lf 936845488643506184) (lf 8120967257) (lf 8120967257))) (node (node (lf 12282290311) (lf 1657386792527921200) (lf 12282290311) (lf 12282290311)) (node (lf 1126004372998013082) (lf 141303956250817) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 130305886822541) (lf 3383707) (lf 130305886822541) (lf 130305886822541)) (node (lf 1007709) (lf 127554087092284) (lf 1007709) (lf 1007709))))))
set_option maxRecDepth 524288 in
private def p10458 : Prog := (q (q (ReplayFast.packedGroup 6 0xcdc1a280b905c2081c1c9819900760e9406882a3056a0db42038051067e08f4005802f029a05a4037817d029502e6204828d00fa04c41c98039851a00e41d2407d85ea0ae2002c39f000a0e9a01cc349066e034415182b5047a01f2002c389000a0e8200fc01f081d0016186820f072e076c074840b068a0d1c1a4841d06ee0cdc002803901720e94064c2c50542114a05cc2a9065d00e6074828d05220aec1d24005861a0e5c0ed80e904ea0c141cb812f08160d1c1bb82550172083c0ac82ad05520efc0d281a7058a04ec00282d904ba096c0a08331063e0354113824f039a002c1658039010a03221dfc28d044d0cbe12782be8573093c15c430d8742076c197840b068a10741a38159058a0c341c6c35b07250cbe1cb8291074a0a342058345083a03a412782bd053e0b1405ec26d05d101f61a48317068a0c7401d805100a600bc00580b7011a028c03e80bc839b05a405881cc861b0ddc12a820f034a069c16d82d9000a041412e825b06460cbc0a041db83b60e2c0f083be83b7076c0ea838c8403093415c4185861a0c8a02bc0ed00ad05560aa818482ef08040bb40f383f6093407982be885f10bc0354447851a0df221cc1fb01e601721bcc13b051a06a20e7c00d06f1068e0e781a6832f065c0f8820c82c7058c0b081a308710dfe0f2828d033604ec0b1837f02bd110610b807a88630b14150843085330e0c01d829887cf008c1f3432d851a0cb221fc2c505d110c613582e8882f07a40d74387858a0a84174431986da0c6415a40a784a60e1a020c041014d10361b6831905150dfe0da82af00a50dee0108001002d0de60f0824302c605840da81b3009e068c158437585420baa1b9c28d08610ad606882b486df07ac1bd436d80760344029436b854207421aac30f06a90826121843e82e705cc104436583e60bf40d7436383e60bcc0d7425784160a44205825703490d6615082c505d509ee12e827a86a308f415e40a7814e00b21a7c0a50181074e136811505dd059e127816682cb05540b24009808600240e942d585aa115a1a1c20b082d0d060ef8446834f06640d341a583320692187c375061d0a661b78298866f0dbc1b6431b86f20c6a199c379066d0a261bf8288863f0d6418f422d86e608b2144c36305110c6e1b28288845b0d3c116430f86a208b20dcc34303710a661a081b882a70ccc0a9428b85461032115c07506d508a61098440844f039418d419d833a0a2a016c19f00590896109822a842b084c114420d8426089a0d7c2130449066e0cd81ae8357066c0d54185842a06120c9c1f1032507b6106821c835b07b40cd8037053206b2165c1e108160c3c1a6424785e20a5c12382cb05c10da61b482b286f7066c01b837a88af0b1418482db04960a3415e41938426064c113443b842610ea228c367025510c601783f885970b341658230885f081c172433586de0cd2213c21305ee08a21afc2a9052e10ba1adc2c902220a9417542b585460ad20f7c1ef0536109a196c199005e069a189c32d062506c6167829705c10156150835a809b01540d8804c86bb0bdc225435b84da09f417782b7883a0d6a0a1c19b02850a9e1af835c848f0a9c12382b6884f066c21841cf88a20aca0e6c1cf039a031219dc2cf084d074610682c50885030e107833a818303040e880c286770b14150819903b20a4419d443f887e0ac222ac035007e07bc02d443d83320a440d3437b853606b21b5c1f5007e036c21e434b86ce04a219ec0a501b602da19dc1a706760cf41bc834b06d60e041bd845385620ba413b82d888a309541b5441585421052117c1df041a08ba1a9c19b06a50c761bf831c889f00cc226c06500d50da620e8368867f0dfc19f81b88897084c0cb81f104490cae196832a86730e141af833888930a6c170444785461116164811108870bac20fc41f0439110617d8228887f06cc0b0443d8066016a15dc2a9057510ee0ca8224887306d40274437801a013a21ac1dd043510ce1a4831786de0c5a1bec2cf05c1049e086812708350d9e1b3837c87f3066c0d643ef87f204941f741a9833606a2218c035035910be06e82ba885b0a54118442b813204aa214c2c702060b6a213c0a501f9109613682ec884701d4035442183ee092c15f441388260cea180c21303e60c0220fc345083b0dfc1be441b854a04341754419806601aa192c03500d50c0603b8300824f0df41bf8325024d0dc6109837086ef0de41bb4301860208a220bc19903aa069c12b840a882b0b141ab82eb06ee104e1bc838086e307cc1b8422f85b60874117837688230294062437185e608a21b3c37f06490d5e16282da804f084c0134143828606aa18cc37106960c6218dc2a9058307dc12782bc82f305e410442b985720704160406986ce0d5a033c06900ce000a187c05304a70c3c18d409184a60242207c06300dd0d4e0f581ac865f0d9c197430d861a0d4c116402783d2089a012c0250002009a00dc01b041109ce15082b504e304ac1b6836f065106fe10981f305fa08a20b6c2d305a208c20b3c16d037e059a031c06100c6000a12bc34704ab0de419d422f86f20d1a0dbc1b705d503ee16782e4811f09cc117827080bf023c048806504aa095c104405780be070c02b40f981f6081c07c440d83ce0344159440b83aa082c10e440983c2088210cc1e10431) (q (ReplayFast.packedGroup 6 0x36200ac033002900f619c80ea802300f40088058802b005402b406b80ca00dc035414383e20634106413184ba0e8a097c1e7081904960f3831882430a940e9411983ce0db207ec2c5083503b60f481aa81c307d409840d9859204241ba405b81be00fc02d4067814a019a060c10301c102c61f7811f02420faa057c01d00e102a61bb82d8812307a40d44089813e04e2040c0910201019e060807f0102019c0b680fc810f063c0b2406d849208c2016c397015e00b41e78163023a0224036818b02a605d2036c0af005a058c0418119023a02c40af402d805a02bc043812500da047400c8142805b0464057811d02d200b40974087815e04740b481bd0396084c03d808700b900b610281cb015200b2057c11901da036408e82050406084c08d80fd015e01ec035415182560d9c1774119823a04640a8412f823a084c0e581bd02d201ec097805c82a7072410981bd05060b7c0ca4151823a05440c283da82a305440a981810795054e0a8811d02b60f2a0a8c11d042605440a9415b81b2056a0a9c11d0426072c0de807b02d20174043812582a60f6c1ea812507b101b60b7806c832b0af4185416f823a05ba0c5c20305ca05d2036c20500d905d60e48213037a0c1c18482850579056e0ba815b02ea0eaa0c2c113021e0eba0a9c15307a6047c1e84181823e0f120bac10d02120ea20b7c20500de05a6109803300f5058e1e483c3024a0f120afc205040607240e580fd018e046a0adc111075d054e090812307ad050e08d814302310546076807a829b0a040474143840a080c0528100827f044c1ca407984de0bb202dc1f500f2016a09dc1dd044104d60398004826301e4114412f801e000a096c1e1001a0884219836c820b0cdc18b8104822b0194036410583ce041414540ff842203fa082c37300a103fe162825d03d205bc218838106660ddc0ba837905b103d60f5814281d705bc0c040e184ba0b1c16e405584860152064c20b034d02f601d805081370a8404d40bb858a0da417540b98322089204dc1d90522083c0d14069832a0892025c1f10429011e07082a9001500a614882b2800f026c136827c800b0e5c03b8005072e001c023802907420e7c05c83a5072a0a84164840b068a107409d404787420e241cf820b0052011c1d2839306820e52023c3a507260e8c17c840b06fa0d241468337051500a61d182f5052e03ac100400783b60014003802907120e841cf83a7074a0664105829104ae0a84162840b045e07441a283470692107412a8377066e0ba40d382d905660ac4017823504a2011c11b804b067e0e540ad80f5048a0c6c1aa404b872e019408b80d7014a03f405b82d1053900a61c483a1000e076c002839f074e0e941c9820b00760d04105819908160d141a38349083a0e941bb83370522095c15082c505d20d5c19f82b104720414119815b048a01a4191400787120e5c0ed8005000e012c07083a1073e0e9c1cc83a304160b14006843505fe0d141a4841d066a00a4083812d03a20bb40d9826704de057c0b0839d027a08f41cd818b050d012e1cb83a1074e0e4c1d182a505fe03c40e881070053027c09a4007872e001400380e105520e8c005c2ff0841001e0ed83a1074e0e4c152811503a100161cb807707420e240028029073e082c1cb8005000e002c0ed840b068a0d1c1a6841d04aa0c4c1cc800d0096028e1ca807d8592028a025c0e105ea0df41968065022e01bc09a801d012a00aa005c389001600a61cf840b0692012c1d2400b85ea10241a2841d07260d6c0d88394800f0e841c48397000a001c0fe8029073e03842058345083a0e9c162800b017900a61cf800503b60664105840b068a0d1c1a4841d06ee0cd418b8399001a0e9c1c9803b06b60b1415282cb067e07441748151017609a4014828f0526058c11682770642041416e400783b6001c03e838b0722082c2058291068a0d1c1a4841d06ee0cdc064407d873e0014205834900970cdc19a8317039e0e62003c00503b60e24025839f072e082c2058345068e0d2420e8255066a0c5c1d383a507320b1407082a9001a001c0d3802f00fa02f61ca80a38226109203ec0e100ca045c05280fd018202dc16980810859012e2048345083a0e9c1c98039858a0a9408a82ea805306641bb8255034a0b6c18d813f030a0412003c28d06a2058a002c397000a001c0ed83a1071203a40fb83a5073e07dc2058345083a00a400582a1072a0b2405e402988160d2419b8345083a0e4c1ad828b00720e54146813106f9001e1d0838903b600140fb80068017070c0e081170821001e2048345068e0d2420e8377066e0e7c10583a5074e0a44064400587420e5c00280e903b60e241cb812f073e002c00380b908120d1420e8297074a0e541508140800f01f41d2840906920cdc1a382550416069c01780ff03320d34189834502b202dc051841d072a0a8416482b105660a241748241047e012c023826904d609e4014833f061e001c0a940ff80ca0b3c08b80ff00de0b94048c019012104be1cb800b072e0a34204807d068a10741d282a1025e0b841be82c302760e52097c2a1072e04bc06a839502830b2409dc11305d50356032833a8173019408b833a801710241a48337073e002c06a8393052e02e206ac40906920cdc03e839301730a2c1d2400b88120a3403e8349062e) (ReplayFast.packedGroup 6 0xe62004c3a1004e025c0048005020600541d2809f072a07cc08a844d00d60074017839f041e0e240f2800d013a00ac012831106260e4c12a83610552037401d81a68013025c1d0801502b20014162802704260e241d281f3024e0f1c0638393002e0aa400440978742025c00281030066108c0328394812f043c1d08027023a08ac08d83a5037e028404b8400813f0e940df83a2804f009c06983a1000a008c08780ba804f0e8401381810711009e1d08395000a04240818026813307ec01f8033035a10e41cf8099051a0a5c0c283a68133022c0684089801a00bc057802a803f03bc00f403b851a0b5c06740358076033409580be804f00140bd8023873e001e003801180ea00d40088026800f001c1cb800501120e22003c00700ee0052003c007071200141d1809f03d200141818099035e0e6c0c880230739027e1cb808981a6054a003c00504860a84003402782be009c0b080ec8023004419240138026055a003c26d000e0adc21f406385420a440cc8358802300d40088062809301241a4406d822e035c0a3834e807b027c1cb400b8112002a011c0230079007e00f806d0579025606c83a48093003419b8335062e012404a40c582120312078c00d01420f7a075c2a5053203f2073c07b00e1031e00683dc81330c0c21d407f85fe039a00fc2d101310006000801e8093078c0244043808601fc06340b9821a02e2071c2f101ed03860b6817281a30aa407140878496021a067c35104fd0116136810f008900f6137803c804b0434012403d807a0e1a062c2c901fd02f610f809d01e502e620d80cd08a101a603b806881570b3c08040998156067204bc09d074501460f3805081130bf4225404185fe0222005c00b008102560f181708123043c0d440618542077c164806080bf0b24084826b01fd01560f982fd0875014e09e83e28053034c1508028808b026407f4025807600340f280cd00be014a002c045000a0e9c1c9802500ee0e5c03a8389001a00ec0f280cd00a60c5c194805502160e8a02ac0750712003406681e50076014c18a841d05ee015408f83a480ab04bc146837d06b60e52012c045074e05ac1cc8055074a0d8c0c68077073a0bcc13a8397013a009405083e680ab011402a805780ea0e2202ac045074e01dc0b580bd072d01161d38005008a0e4c0fa842701c20e5c00a815906e20e941d1817f03c6033c08681a4808b0e9c0028389002a05641b881e5001a0e941c9803b02320494151825302fe0bdc05c83cd02c60e72002c00504560e22002c3a7000a043c02281e70542034c05e83a305ee025c02b816f088e0e52022c3a701a20e92002c3a7008a0e5c17d809101ae001409c8137002a0dc404a8107074a015404f83a280970aa4072804a815b0aa412680e5057d02a615580ad0189023e0fa830301e1019e06b8066809707cc17e8186802b012c00a839880970e641c4808f03e202a40258143041a03ac1b88397026202f41dd4131872e027409840eb84ea064c13281f10286012c1cb809d073603ac1cb809d041a0ef4098c275029a02840c740ff86960bb2075c25d01d502f60698150811f02a40cb814307720e5c05080bd0046025c04740a9873207c41148193074e0e6c18081970422050c1d283a302620e7407f8431058a0e7c1c082910151060e0f2843682ff0e8c1d28243073105ae1d1835d0731058e0a781b8811f0f941fa808f07e1041601d810481f307dc15480e5065d02ee0ec8291054202ea027c29b006e066c22480f905ce05fc0b1404d849e05aa024c37f005e013402782af0091017e18b805e82d707dc0b5408f8306023a0bdc20f052210520a3c0830265024614d82fb082e024417382e102f60b340a3844b04c503de14b80ef040102f6136826f0771006e03280f7003502ce0f280bc8103113417a82cf033e0df4059808080d30c0c03441a9858a10920d1c1df06d505ce0b9823081b3077c20f80d881a307cc179835e80a300ec0688050824f0334093411f83e6091a058c1a30162047c1fb417d83360fe40bf81eb028d02f606680bc80fb0d1420e807c81730bdc05c416182fa01c2039c03500e61132024c1e5036a01240b041a5813a09ca033c11700cd020603280810229037e03980df08a902fe15280be833f0b3c171410b821610aa095c093025503c603b8214811303c4044418f84d60fd205bc29d016d03260ea80c8802307e4008410581a20412060c211018103ce0c7834c81cf0aa4079405d83f600fc073805d0552029404280c6830f093415f40e381ca0af2020c42103ee0b52007c1bb033e000c00780e2806300c40204171801a08220aac171030e0552091c26101f5047e08f812307d9068e05883fa81f300dc14d80f883330e0c19b82b082b70d64209815a832b041c099402983b200a20c7c32b0251062e04e812882b7083c0ad4185841e10a20c0c075089d05de019833c82eb019403740e3807e038a0b7c2710565054e04b815282d30b3c03280a5010103ae05080ea80bf0ca4095401b8036017a0b2c2a3019e0aca0b1c20700dd057e0a380ec82b7076421e415782ae05aa07cc35302b50186089844280830184020402180ca029407c806f00320082071c0e300b9056e0a3819a82a7043c228835882a30264150826d021e0542075c40507e6088c201405983fe05da02bc10908a2))) (q (q (ReplayFast.packedGroup 5 0xe5c00081d5041608741a48337068e0ccc1a2841d0726106c07e83a702ea0044146829702ca0e92008c01d058600b40328001042e0b8407d825900b20e6c0bc825f024606ec0e3801f0615003600081d5041608741a2841d071900260ea820b043a0d341958345083a0c7408682a5006a0bba003c00100061102002c001077e0d0a001c1a1023a04d4002800103aa082c00183a304360d140368006800700140018399008e0e94000820b00da01841ca400580120d2418b8345083a0e4c002800d00720e9a006c065010211341d2802f083201441c4400988160002002c395000a002400083ad0762102c1648003076606841a2841d0282044c03c82a105da0ed41db826703ee021c0aa814a801300040ea820b00120ec403e821a80130e54002c2a500020754105844480070024000820b000610d41a2841d0009002603680010416000c21a8345000f1074051400582420e4a001c00500060e22002c00707460474000820b04320d1420e803d01d204e400282f9074d001e1d180410749000e00183a2800b06541ac40038002082c0ea821b068a1074001839306b6113c1ca40038002082c0368001072a01fc03083a480030e840028001072e01dc0048023000600bc0ad80c30136041c0658133007a0e8a001c3a100020e5c03b844d0012008c001801502b20c040028395000e023c02d817f072604440314007874200041cb8077089a00140048023000600540ac8301000e05fc09f8062800f0e84000839700ee00541c4800d00e20024003802302b201a4181814506f6014c1cd4009874200041cb83010749000e1d08001072e01dc00a830103ae078c0f2839f00220e3a000c3a1000a0b14013800900ea015c1d2802500560e54032800105fa0154225837b073201bc025802f072602cc053841a80030e840048027074a00940f98057000a0b141d1809d01720e4c15480010446037404582be80030e84004807500ae009c1d2802500560e5400282c50746027405c8393002e0e840048057004e0e9400282c5013a02e41c9803103e6089c1278013000609b40488385054e09ec05a80010735005e15480e5014a010c00b402b8742002401383a500ae00141628103024e0e4c02580450745009602b8005058a0474012839502060424093839300960e8c04e818b018a017c1938267073a0ddc060839b02aa06240788398804b07cc02b8005004a0bf41b2819108960e741cc814f03ca00341e080eb015a0e4a012c057000a0b141d1809d01720e4c1d1809d00ca015c08e8213035a0284012822301e20e6406e8227049e02340268167052a08ec0e280e1029500961f0800d01f2) (ReplayFast.packedGroup 4 0x85c08e8005074e07bc14d80e700f605f421740058002000c1cf81ad074a043c0d140038016001c001802f0899000e0018397000200441c4840b068a107400683a7058a001c005800907260d2419b8029074a03740078107036e0c5c0028183073100360008003072e00441c480090726002c003844d022a00bc1a1828d001900460058007089d002e1ca800b00060e5c000820b0129002e001839700020754105821d068a0d1c20e8377072a0d6c00580990725002e1ca8003072e042400081d5041608741a2841d05920bac14f81b706b60d341898349062e001c1c48393001603741d18001013a02f408183a7052e0b041cc80890305002e0018397021200040ea820b043a0d1420e82c905d60a7c176834d06560d1c1bb8007034203bc071824d074e040c094800b07fe024c1f4808502920f741fe815d0731003e0588083069d00360b480fa800f004c008800d000e00040ea820b043a0d1c12a8003072e0a34064802f002a02541ca806502ea00b405280d501560064007801a802b0a5c008c01100270034003800103aa082c10e834706ee000c1cb8177072a026404a40118002000c1cb83a7000e003401f81d5041608741a3837704aa06841468185019200bc1ca80a501b601741d280b70346041c054400d800e00cc00683950006)) (q (ReplayFast.packedGroup 2 0x37c1c6839480130004001839f035a0e940ef8007074e07b41a481a3020e00dc1c4800903d603d40828393004204fa004c38900060e7c0d683a5000e0e9c00081a3000a0e5c1cc812d0726019c09f4007800a0e5c001839f035a0e9400081ef009e0dbc1c482f907320e8c024813a800b000c1cf80370002) (ReplayFast.packedGroup 0 0x1839f035a00041d281df000a0e5c00383a703da0d1420e800900e6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10458 : (runProg 5 (evenMask 217) (s10458,get4 s10458 0) p10458).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h22 h40 h63 h64 h78 h79 h82 h84 h87 h90 h94 h110 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u86 := (R u90 (R u84 (R u82 Z920 82) 84) 90)
  have u66 := (R u90 (R u84 (R u82 Z923 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z924 82) 84) 90)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4193 u15 15) u22 22) u79 79) u86 86)
  have u81 := (R (R (R (R Z4194 u15 15) u22 22) u79 79) u86 86)
  have u33 := (R (R (R (R Z4195 u15 15) u22 22) u79 79) u86 86)
  have u97 := (R (R (R (R Z4196 u15 15) u22 22) u79 79) u86 86)
  have u23 := (R (R (R (R (R Z5208 u15 15) u22 22) u79 79) u86 86) u87 87)
  have good : Claims4 f s10458 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R u45 Z2309 45),(R Z7652 u94 94),(R u65 Z24 65)⟩,⟨(R u84 Z971 84),Z2874,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1517 u94 94),Z3309,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R (R Z2020 u40 40) u47 47),Z3882,(R (R Z2020 u40 40) u47 47),(R (R Z2020 u40 40) u47 47)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u72 72) u86 86),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R (R Z296 u66 66) u72 72) u86 86),(R (R (R Z296 u66 66) u72 72) u86 86)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R u63 (R u43 Z3005 43) 63),(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨Z1627,Z3598,Z1627,Z1627⟩,⟨Z2155,(R (R (R (R Z5217 u15 15) u22 22) u79 79) u86 86),Z2155,Z2155⟩⟩,⟨⟨(R u107 Z554 107),Z2639,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1407,Z3104,Z1407,Z1407⟩,⟨(R Z1754 u33 33),Z3719,(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R u107 Z2229 107),(R Z6025 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z2774,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1446,(R (R Z3207 u94 94) u110 110),Z1446,Z1446⟩,⟨(R Z1862 u40 40),Z3832,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u43 Z2249 43),(R Z6828 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R u109 Z2328 109) u110 110),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 (R u82 Z1028 82) 84),Z2916,(R u84 (R u82 Z1028 82) 84),(R u84 (R u82 Z1028 82) 84)⟩,⟨(R u63 Z1576 63),(R Z3314 u127 127),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨Z2077,(R (R (R (R Z4922 u15 15) u22 22) u79 79) u86 86),Z2077,Z2077⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R Z2484 u110 110),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u90 Z1286 90),(R u107 Z3035 107),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R (R Z1649 u16 16) u64 64),Z3616,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R Z2202 u110 110),(R (R Z5247 u15 15) u79 79),(R Z2202 u110 110),(R Z2202 u110 110)⟩⟩,⟨⟨Z573,(R u84 Z2663 84),Z573,Z573⟩,⟨Z1411,(R u63 (R u45 Z3121 45) 63),Z1411,Z1411⟩,⟨(R (R (R Z1781 u66 66) u97 97) u114 114),Z3760,(R (R (R Z1781 u66 66) u97 97) u114 114),(R (R (R Z1781 u66 66) u97 97) u114 114)⟩,⟨(R u107 Z2236 107),(R (R Z6260 u16 16) u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨(R u109 Z664 109),(R u63 Z2789 63),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨Z1887,Z3858,Z1887,Z1887⟩,⟨(R u107 Z2269 107),(R (R Z7311 u16 16) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩⟩,⟨⟨⟨Z176,(R u45 Z2337 45),Z176,Z176⟩,⟨(R (R (R Z1091 u81 81) u86 86) u87 87),Z2958,(R (R (R Z1091 u81 81) u86 86) u87 87),(R (R (R Z1091 u81 81) u86 86) u87 87)⟩,⟨(R u63 Z1585 63),Z3393,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨Z2083,(R (R Z4964 u22 22) u86 86),Z2083,Z2083⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 (R u82 Z1342 82) 90),(R Z3073 u64 64),(R u90 (R u82 Z1342 82) 90),(R u90 (R u82 Z1342 82) 90)⟩,⟨Z1671,Z3637,Z1671,Z1671⟩,⟨(R u43 Z2214 43),(R (R Z5443 u22 22) u86 86),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨(R Z588 u16 16),(R u49 Z2682 49),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1423,(R u109 Z3150 109),Z1423,Z1423⟩,⟨(R u43 Z1792 43),Z3767,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u107 Z2240 107),Z6456,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),(R (R Z2837 u87 87) u127 127),(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨(R u84 Z1457 84),Z3301,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z1918 109),Z3863,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u107 Z2273 107),(R (R Z7337 u16 16) u40 40),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z2456 u40 40) u47 47) u64 64),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1210 23),(R u90 Z2988 90),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u127 127),Z3437,(R (R (R Z1622 u79 79) u87 87) u127 127),(R (R (R Z1622 u79 79) u87 87) u127 127)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R (R Z5213 u15 15) u22 22) u79 79) u86 86),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z512,(R u49 Z2587 49),Z512,Z512⟩,⟨Z1360,Z3100,Z1360,Z1360⟩,⟨(R Z1677 u94 94),Z3684,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R (R u43 Z2225 43) u47 47),(R (R Z5490 u22 22) u86 86),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩⟩,⟨⟨Z613,Z2734,Z613,Z613⟩,⟨(R u90 (R u84 Z1441 84) 90),(R Z3179 u64 64),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨Z1837,Z3823,Z1837,Z1837⟩,⟨(R u43 Z2245 43),Z6540,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z822,Z2847,Z822,Z822⟩,⟨(R Z1513 u94 94),Z3305,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨Z1979,Z3875,Z1979,Z1979⟩,⟨(R u107 Z2277 107),(R Z7354 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u109 Z2320 109),(R Z7674 u40 40),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u84 (R u82 Z1016 82) 84),Z2881,(R u84 (R u82 Z1016 82) 84),(R u84 (R u82 Z1016 82) 84)⟩,⟨Z1523,Z3310,Z1523,Z1523⟩,⟨Z2032,Z3883,Z2032,Z2032⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),Z2481,(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨Z1254,(R u43 Z3009 43),Z1254,Z1254⟩,⟨Z1630,Z3601,Z1630,Z1630⟩,⟨Z2175,(R (R (R (R Z5218 u15 15) u22 22) u79 79) u86 86),Z2175,Z2175⟩⟩,⟨⟨(R u107 Z558 107),Z2645,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1408,Z3105,Z1408,Z1408⟩,⟨Z1768,Z3724,Z1768,Z1768⟩,⟨(R u107 Z2230 107),(R Z6248 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z2783 u86 86) u114 114),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u84 Z1447 84),(R (R Z3208 u94 94) u110 110),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R Z1863 u40 40),Z3833,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u43 Z2250 43),(R Z6868 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩⟩,⟨⟨⟨Z141,(R u45 Z2330 45),Z141,Z141⟩,⟨(R u84 (R u82 Z1031 82) 84),Z2942,(R u84 (R u82 Z1031 82) 84),(R u84 (R u82 Z1031 82) 84)⟩,⟨(R u23 Z1577 23),(R Z3315 u127 127),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨Z2078,(R (R Z4960 u22 22) u86 86),Z2078,Z2078⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R Z2485 u110 110),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R u90 Z1287 90),(R u107 Z3041 107),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R (R Z1650 u16 16) u64 64),Z3619,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2203 u110 110),(R (R Z5248 u15 15) u79 79),(R Z2203 u110 110),(R Z2203 u110 110)⟩⟩,⟨⟨Z579,Z2671,Z579,Z579⟩,⟨Z1413,(R u109 Z3137 109),Z1413,Z1413⟩,⟨(R (R (R Z1782 u66 66) u97 97) u114 114),Z3763,(R (R (R Z1782 u66 66) u97 97) u114 114),(R (R (R Z1782 u66 66) u97 97) u114 114)⟩,⟨(R u107 Z2237 107),(R Z6264 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R u63 Z2795 63),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R u90 Z1452 90),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨Z1888,Z3859,Z1888,Z1888⟩,⟨(R u107 Z2270 107),(R Z7333 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),(R u109 (R u107 Z2409 107) 109),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u23 Z1155 23),Z2963,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u63 (R u23 Z1587 23) 63),Z3399,(R u63 (R u23 Z1587 23) 63),(R u63 (R u23 Z1587 23) 63)⟩,⟨Z2086,(R (R (R (R Z5210 u15 15) u22 22) u79 79) u86 86),Z2086,Z2086⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R u49 Z2525 49),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1343 90),(R Z3075 u64 64),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R Z1672 u94 94),Z3644,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u43 Z2222 43),(R (R Z5445 u22 22) u86 86),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨(R Z590 u16 16),(R u113 Z2714 113),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1432,(R u109 Z3151 109),Z1432,Z1432⟩,⟨(R Z1807 u33 33),Z3769,(R Z1807 u33 33),(R Z1807 u33 33)⟩,⟨(R u107 Z2241 107),(R Z6460 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R u78 Z815 78),(R (R Z2838 u87 87) u127 127),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u84 Z1459 84),Z3302,(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u109 Z1924 109),Z3866,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u107 Z2274 107),(R Z7339 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z2457 u16 16) u40 40) u47 47),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 (R u8 Z1211 8) 23),(R u90 Z2991 90),(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u127 127),Z3439,(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R (R Z5214 u15 15) u22 22) u79 79) u86 86),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨(R u43 Z522 43),(R u113 Z2617 113),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1361,Z3101,Z1361,Z1361⟩,⟨Z1731,Z3708,Z1731,Z1731⟩,⟨(R u107 Z2226 107),(R (R Z5491 u22 22) u86 86),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z614,Z2745,Z614,Z614⟩,⟨(R u90 Z1442 90),(R Z3181 u64 64),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z1840,Z3826,Z1840,Z1840⟩,⟨(R u43 Z2246 43),(R Z6572 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R (R Z828 u72 72) u79 79),(R (R Z2864 u40 40) u64 64),(R (R Z828 u72 72) u79 79),(R (R Z828 u72 72) u79 79)⟩,⟨(R Z1514 u94 94),Z3306,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z1981,Z3878,Z1981,Z1981⟩,⟨(R u107 Z2278 107),(R (R Z7362 u16 16) u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R u109 Z2321 109),(R Z7684 u64 64),(R u1 Z44 1)⟩,⟨(R u84 (R u82 Z1018 82) 84),Z2884,(R u84 (R u82 Z1018 82) 84),(R u84 (R u82 Z1018 82) 84)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z3311 u127 127),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨Z2043,Z3884,Z2043,Z2043⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R Z2482 u110 110),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨(R u90 Z1281 90),(R u63 (R u43 Z3018 43) 63),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z1636,Z3614,Z1636,Z1636⟩,⟨Z2176,(R (R (R (R Z5219 u15 15) u22 22) u79 79) u86 86),Z2176,Z2176⟩⟩,⟨⟨Z565,(R Z2651 u20 20),Z565,Z565⟩,⟨Z1409,(R u63 (R u45 Z3108 45) 63),Z1409,Z1409⟩,⟨(R (R Z1779 u66 66) u97 97),Z3758,(R (R Z1779 u66 66) u97 97),(R (R Z1779 u66 66) u97 97)⟩,⟨(R u107 Z2232 107),(R Z6256 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z2786 u86 86) u114 114),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u84 Z1448 84),(R (R Z3209 u94 94) u110 110),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z1884,Z3835,Z1884,Z1884⟩,⟨(R u43 Z2251 43),(R Z7056 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(R u45 Z2332 45),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u84 Z1040 84),Z2946,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u63 Z1579 63),Z3322,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨Z2080,(R (R Z4961 u22 22) u86 86),Z2080,Z2080⟩⟩,⟨⟨Z455,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z455,Z455⟩,⟨Z1293,Z3052,Z1293,Z1293⟩,⟨Z1659,Z3620,Z1659,Z1659⟩,⟨(R Z2204 u110 110),(R (R Z5254 u15 15) u79 79),(R Z2204 u110 110),(R Z2204 u110 110)⟩⟩,⟨⟨(R Z586 u16 16),(R u84 Z2672 84),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1419,(R u109 Z3139 109),Z1419,Z1419⟩,⟨Z1784,Z3764,Z1784,Z1784⟩,⟨(R u107 Z2238 107),(R (R Z6289 u16 16) u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),(R u63 (R u23 Z2796 23) 63),(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨(R u90 (R u84 Z1453 84) 90),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨Z1889,Z3860,Z1889,Z1889⟩,⟨(R u107 Z2271 107),(R (R Z7334 u16 16) u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R u109 (R u107 Z2419 107) 109),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1201,(R u90 Z2976 90),Z1201,Z1201⟩,⟨(R u63 (R u23 Z1590 23) 63),Z3432,(R u63 (R u23 Z1590 23) 63),(R u63 (R u23 Z1590 23) 63)⟩,⟨Z2089,(R (R (R (R Z5211 u15 15) u22 22) u79 79) u86 86),Z2089,Z2089⟩⟩,⟨⟨(R u78 Z498 78),(R u49 Z2528 49),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 (R u82 Z1353 82) 90),(R Z3077 u64 64),(R u90 (R u82 Z1353 82) 90),(R u90 (R u82 Z1353 82) 90)⟩,⟨(R Z1673 u94 94),Z3654,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u43 Z2223 43),(R (R Z5447 u22 22) u86 86),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨(R Z591 u16 16),(R u113 Z2725 113),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1435 u20 20) u26 26),Z3158,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u107 Z1815 107),Z3794,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u43 Z2243 43),Z6464,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R u78 Z816 78),Z2840,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1467,Z3303,Z1467,Z1467⟩,⟨(R Z1964 u40 40),Z3868,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u107 Z2275 107),(R Z7340 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩⟩,⟨⟨⟨Z247,(R (R (R Z2458 u16 16) u47 47) u64 64),Z247,Z247⟩,⟨(R u8 Z1221 8),(R Z2993 u114 114),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1625,Z3572,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R (R Z5215 u15 15) u22 22) u79 79) u86 86),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨(R u107 Z547 107),Z2628,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1384,Z3102,Z1384,Z1384⟩,⟨Z1742,Z3713,Z1742,Z1742⟩,⟨(R u107 Z2227 107),(R (R Z5492 u22 22) u86 86),(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z615,Z2748,Z615,Z615⟩,⟨(R u90 Z1443 90),(R Z3182 u64 64),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z1853,Z3829,Z1853,Z1853⟩,⟨(R u43 Z2247 43),(R (R Z6770 u16 16) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z936,(R (R Z2865 u40 40) u64 64),Z936,Z936⟩,⟨(R Z1515 u94 94),Z3307,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨Z1982,Z3880,Z1982,Z1982⟩,⟨Z2294,(R (R Z7363 u16 16) u94 94),Z2294,Z2294⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R u109 Z2327 109),(R (R Z7758 u40 40) u64 64),(R u1 Z101 1)⟩,⟨(R u84 (R u82 Z1027 82) 84),Z2891,(R u84 (R u82 Z1027 82) 84),(R u84 (R u82 Z1027 82) 84)⟩,⟨Z1572,(R Z3313 u127 127),Z1572,Z1572⟩,⟨Z2076,Z3886,Z2076,Z2076⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R Z2483 u110 110),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R u90 Z1283 90),(R u107 Z3033 107),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R (R Z1648 u16 16) u64 64),Z3615,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2178,(R (R (R (R Z5220 u15 15) u22 22) u79 79) u86 86),Z2178,Z2178⟩⟩,⟨⟨Z568,Z2659,Z568,Z568⟩,⟨Z1410,(R u45 Z3115 45),Z1410,Z1410⟩,⟨(R (R (R Z1780 u66 66) u97 97) u114 114),Z3759,(R (R (R Z1780 u66 66) u97 97) u114 114),(R (R (R Z1780 u66 66) u97 97) u114 114)⟩,⟨(R u107 Z2233 107),(R (R Z6258 u16 16) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R u109 Z663 109),Z2787,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1449,(R (R Z3210 u94 94) u110 110),Z1449,Z1449⟩,⟨Z1886,Z3854,Z1886,Z1886⟩,⟨(R u43 Z2252 43),(R Z7117 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),(R u45 Z2335 45),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R (R Z1089 u81 81) u86 86) u87 87),Z2952,(R (R (R Z1089 u81 81) u86 86) u87 87),(R (R (R Z1089 u81 81) u86 86) u87 87)⟩,⟨(R u63 (R u23 Z1581 23) 63),Z3339,(R u63 (R u23 Z1581 23) 63),(R u63 (R u23 Z1581 23) 63)⟩,⟨Z2081,(R (R Z4963 u22 22) u86 86),Z2081,Z2081⟩⟩,⟨⟨Z459,(R u113 Z2511 113),Z459,Z459⟩,⟨(R u90 Z1336 90),Z3067,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z1661,Z3635,Z1661,Z1661⟩,⟨(R Z2206 u110 110),(R (R Z5258 u15 15) u79 79),(R Z2206 u110 110),(R Z2206 u110 110)⟩⟩,⟨⟨(R Z587 u16 16),(R u84 Z2674 84),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1420,(R u109 Z3141 109),Z1420,Z1420⟩,⟨(R u43 Z1789 43),Z3765,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u107 Z2239 107),(R (R Z6292 u16 16) u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R u63 (R u23 Z2807 23) 63),(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u45 Z1892 45),Z3861,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u107 Z2272 107),(R Z7335 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z2435,(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨(R u23 (R u8 Z1209 8) 23),(R u90 Z2985 90),(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨Z1599,Z3434,Z1599,Z1599⟩,⟨Z2092,(R (R (R (R Z5212 u15 15) u22 22) u79 79) u86 86),Z2092,Z2092⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R u49 Z2576 49),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R u90 Z1356 90) u94 94),Z3099,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R Z1674 u94 94),Z3672,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u43 Z2224 43),(R (R Z5451 u22 22) u86 86),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z612,(R u113 Z2726 113),Z612,Z612⟩,⟨(R u90 Z1440 90),Z3176,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z1819 107),Z3795,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u43 Z2244 43),(R Z6536 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u78 Z819 78),Z2841,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1507,Z3304,Z1507,Z1507⟩,⟨(R Z1967 u40 40),Z3874,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u107 Z2276 107),(R (R Z7353 u16 16) u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩⟩,⟨⟨⟨(R u78 Z282 78),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u84 Z1245 84),Z2999,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1626,Z3585,Z1626,Z1626⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R (R Z5216 u15 15) u22 22) u79 79) u86 86),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨(R u107 Z548 107),Z2633,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1385,Z3103,Z1385,Z1385⟩,⟨Z1745,Z3716,Z1745,Z1745⟩,⟨(R u107 Z2228 107),(R (R Z5494 u22 22) u86 86),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z617,Z2768,Z617,Z617⟩,⟨Z1445,Z3195,Z1445,Z1445⟩,⟨(R Z1859 u40 40),Z3830,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u43 Z2248 43),(R Z6823 u40 40),(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z2866 u40 40) u64 64),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1516 u94 94),Z3308,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z1988,Z3881,Z1988,Z1988⟩,⟨(R u45 Z2300 45),(R (R Z7365 u16 16) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10458 ok10458)
