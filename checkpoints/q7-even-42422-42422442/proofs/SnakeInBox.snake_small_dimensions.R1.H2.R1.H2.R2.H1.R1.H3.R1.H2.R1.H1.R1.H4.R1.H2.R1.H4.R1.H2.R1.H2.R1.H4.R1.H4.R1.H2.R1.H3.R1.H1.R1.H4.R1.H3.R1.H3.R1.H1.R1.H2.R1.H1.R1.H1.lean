import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s28210 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3228003) (lf 90117) (lf 90117)) (node (lf 95119232770189) (lf 15033794656) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 950362886608748582) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307497500845) (lf 130854635290686) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1006739467) (lf 878301993499017246) (lf 1006739467) (lf 1006739467)) (node (lf 16443187379) (lf 131955220676686) (lf 16443187379) (lf 16443187379)) (node (lf 12544200348022960848916) (lf 14966784056) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 111830139851395719213236274)) (node (node (lf 117108257235077) (lf 1144021520621748288) (lf 117108257235077) (lf 117108257235077)) (node (lf 16980123837) (lf 9372026976508780085344) (lf 16980123837) (lf 16980123837)) (node (lf 778319) (lf 96766150443016) (lf 778319) (lf 778319)) (lf 8389615723)) (node (node (lf 8191210140627843104910) (lf 17046896766) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412670170696942895236) (lf 1004407180038225934) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 8560090981101837107236) (lf 16577798375) (lf 16577798375)) (lf 3260709))) (node (node (node (lf 1597587) (lf 3441009) (lf 1597587) (lf 1597587)) (node (lf 8707709974640019669132) (lf 105565330604086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8191291231262545068174) (lf 1004403883382341674) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13503584177088541573222)) (node (node (lf 13758734477) (lf 1409187) (lf 13758734477) (lf 13758734477)) (node (lf 846777896962130068) (lf 138555109113976) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1777863) (lf 950373883738456132) (lf 1777863) (lf 1777863)) (lf 139104933028083)) (node (node (lf 10671546503) (lf 1135023667417153620) (lf 10671546503) (lf 10671546503)) (node (lf 12953575583) (lf 1004403881100640264) (lf 12953575583) (lf 12953575583)) (node (lf 123709957996704) (lf 104463000387596) (lf 123709957996704) (lf 123709957996704)) (lf 139105067245805)) (node (node (lf 1351843) (lf 1144027565251346510) (lf 1351843) (lf 1351843)) (node (lf 12101532530700077023300) (lf 950362885400789012) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 136905372803303) (lf 8560118003799113007142) (lf 136905372803303) (lf 136905372803303)) (lf 3244349))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 16040583339) (lf 9371900852629469298742) (lf 16040583339) (lf 16040583339)) (node (lf 5436448841) (lf 1062965522348212272) (lf 5436448841) (lf 5436448841)) (lf 17114718415)) (node (node (lf 1006739465) (lf 12885450816) (lf 1006739465) (lf 1006739465)) (node (lf 105015642841239) (lf 8855446067257749012544) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564368537) (lf 15839420524) (lf 14564368537) (lf 14564368537)) (lf 8121147447)) (node (node (lf 7969822186296669536392) (lf 927828394858102814) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1441187618913452080) (lf 1004392886252634124) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1990891) (lf 104463537258516) (lf 1990891) (lf 1990891)) (lf 1148553160883421374)) (node (node (lf 2617548809) (lf 8855256897381701435422) (lf 2617548809) (lf 2617548809)) (node (lf 8560262142083443769540) (lf 122607895838776) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449960523) (lf 101166881374256) (lf 7449960523) (lf 7449960523)) (lf 3408201))) (node (node (node (lf 11208351879) (lf 100066498117686) (lf 11208351879) (lf 11208351879)) (node (lf 7583834161) (lf 113263120072776) (lf 7583834161) (lf 7583834161)) (node (lf 132506252353741) (lf 14161428530) (lf 132506252353741) (lf 132506252353741)) (lf 132507192107217)) (node (node (lf 10134659219) (lf 16644595832) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 8855365009061525962828) (lf 16711622839) (lf 16711622839)) (node (lf 2056415) (lf 6272631650169745866760) (lf 2056415) (lf 2056415)) (lf 1693419988264583272)) (node (node (lf 12684796045) (lf 918834389742878774) (lf 12684796045) (lf 12684796045)) (node (lf 46734412161093) (lf 1098994316951322636) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 15570567272) (lf 6778560549) (lf 6778560549)) (lf 3326221)) (node (node (lf 7046832137) (lf 9371810767442782191646) (lf 7046832137) (lf 7046832137)) (node (lf 59928820162629) (lf 950367284521107492) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429734148749317144652) (lf 114361557975096) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3490133)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915728511141) (lf 17047060606) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062962225558880396) (lf 1004410480183771174) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8855504637150434525356) (lf 134153572876356) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10403029131) (lf 918841536971112478) (lf 10403029131) (lf 10403029131)) (node (lf 12013838485) (lf 123159530176596) (lf 12013838485) (lf 12013838485)) (node (lf 1098997070630109380) (lf 1044957721713770556) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 9224480056519836713138)) (node (node (lf 1745045) (lf 1008916280780783688) (lf 1745045) (lf 1745045)) (node (lf 1548461) (lf 1004379691844468744) (lf 1548461) (lf 1548461)) (node (lf 1827023) (lf 103363220307976) (lf 1827023) (lf 1827023)) (lf 16980599027)) (node (node (lf 12953329823) (lf 954873082366558280) (lf 12953329823) (lf 12953329823)) (node (lf 6912811079) (lf 1071972719321268238) (lf 6912811079) (lf 6912811079)) (node (lf 16040911015) (lf 104464611000356) (lf 16040911015) (lf 16040911015)) (lf 3162411))) (node (node (node (lf 2483101701) (lf 3506547) (lf 2483101701) (lf 2483101701)) (node (lf 11879669903) (lf 116560447045686) (lf 11879669903) (lf 11879669903)) (node (lf 1712209) (lf 14966669354) (lf 1712209) (lf 1712209)) (lf 132507192090831)) (node (node (lf 2080497671) (lf 13087719478) (lf 2080497671) (lf 2080497671)) (node (lf 1098981675520786580) (lf 8265042170506912530496) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 2023635) (lf 1098994320709419076) (lf 2023635) (lf 2023635)) (lf 16443662549)) (node (node (lf 84122774184073) (lf 1117015865977405536) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325175) (lf 1004407179635572744) (lf 17114325175) (lf 17114325175)) (node (lf 942187) (lf 10738581518) (lf 942187) (lf 942187)) (lf 1139548161054703804)) (node (node (lf 1351717) (lf 1144030863786229844) (lf 1351717) (lf 1351717)) (node (lf 128106595147973) (lf 950373880517230612) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388489) (lf 104464745218086) (lf 132506789388489) (lf 132506789388489)) (lf 3375425))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 16040386703) (lf 9298276005921082507318) (lf 16040386703) (lf 16040386703)) (node (lf 62128917192777) (lf 1098994319367241776) (lf 62128917192777) (lf 62128917192777)) (lf 62129856946257)) (node (node (lf 5436219407) (lf 13422362691) (lf 5436219407) (lf 5436219407)) (node (lf 9076653869361651925158) (lf 9150666030031676768320) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885001) (lf 16376291444) (lf 16711885001) (lf 16711885001)) (lf 16712130803)) (node (node (lf 2080595987) (lf 1116979579208007710) (lf 2080595987) (lf 2080595987)) (node (lf 106115288670369) (lf 1004399483322499084) (lf 106115288670369) (lf 106115288670369)) (node (lf 1990819) (lf 828760198708920370) (lf 1990819) (lf 1990819)) (lf 3227907)) (node (node (lf 7046832167) (lf 113260301500446) (lf 7046832167) (lf 7046832167)) (node (lf 8560262142083443769480) (lf 116011631378500) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 107763951239216) (lf 15906726091) (lf 15906726091)) (lf 3375437))) (node (node (node (lf 7305658333200028598407) (lf 1245251) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 132504104607917) (lf 136352864600136) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080987069898670284) (lf 1004407182856798264) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 132507191877809)) (node (node (lf 151734014066692) (lf 900825489529700416) (lf 151734014066692) (lf 151734014066692)) (node (lf 12953526425) (lf 9372081008709192351820) (lf 12953526425) (lf 12953526425)) (node (lf 1728667) (lf 90169080578056) (lf 1728667) (lf 1728667)) (lf 136905775456441)) (node (node (lf 103364428988556) (lf 1080963976328511542) (lf 103364428988556) (lf 103364428988556)) (node (lf 97926681115941660810297348) (lf 116009215311886) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 6494001601647080685604) (lf 15638241445) (lf 15638241445)) (lf 3178773)) (node (node (lf 163834346430498) (lf 8265060166213724373022) (lf 163834346430498) (lf 163834346430498)) (node (lf 100344827939109294114947140) (lf 1062972118612672548) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057873069) (lf 134152767569976) (lf 132507057873069) (lf 132507057873069)) (lf 3359067)))) (node (node (node (node (lf 1597573) (lf 3342701) (lf 1597573) (lf 1597573)) (node (lf 130304812916909) (lf 1144024268058640456) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644900102929465414) (lf 1062965521677123622) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826572574827) (lf 129757942218856) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1155085) (lf 1080953531370700830) (lf 1155085) (lf 1155085)) (node (lf 12685090965) (lf 139652204838996) (lf 12685090965) (lf 12685090965)) (node (lf 679959) (lf 14161510460) (lf 679959) (lf 679959)) (lf 68727329415253)) (node (node (lf 2080563207) (lf 1144024267454660680) (lf 2080563207) (lf 2080563207)) (node (lf 1564735) (lf 1004392885984198664) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 127552476479496) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1144052860663513322)) (node (node (lf 15100813465) (lf 1144024266716463176) (lf 15100813465) (lf 15100813465)) (node (lf 15503794375) (lf 116009215361044) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 7231889380094826070054) (lf 1908841) (lf 1908841)) (lf 3309867))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 16040468647) (lf 138550679928886) (lf 16040468647) (lf 16040468647)) (node (lf 53331750412361) (lf 1004403883784994864) (lf 53331750412361) (lf 53331750412361)) (lf 16175194343)) (node (node (lf 10671480971) (lf 927841584031490102) (lf 10671480971) (lf 10671480971)) (node (lf 34638307680295) (lf 8265060184905422045248) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826967) (lf 14161674320) (lf 1826967) (lf 1826967)) (lf 16712114405)) (node (node (lf 88520954912905) (lf 1117024659922944112) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581121) (lf 1062965519663857672) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 7674728318260832927758) (lf 1925349) (lf 1925349)) (lf 14093884496544902398014)) (node (node (lf 1026915284114751620) (lf 1144037460855996512) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035269) (lf 1071972719723921428) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117024664621465828) (lf 103365502009386) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3506497))) (node (node (node (lf 1006706695) (lf 3359103) (lf 1006706695) (lf 1006706695)) (node (lf 1071953479747289230) (lf 113262583201856) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 114912858317001) (lf 950360688390766642) (lf 114912858317001) (lf 114912858317001)) (lf 62129722695729)) (node (node (lf 5436219401) (lf 13690830915) (lf 5436219401) (lf 5436219401)) (node (lf 9076653868811560468630) (lf 8855355999663247949896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007709) (lf 6493893499862860808200) (lf 1007709) (lf 1007709)) (lf 17114783987)) (node (node (lf 1269899) (lf 109962706747464) (lf 1269899) (lf 1269899)) (node (lf 869299194305052832) (lf 950362884863918092) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7852597349) (lf 12617777212) (lf 7852597349) (lf 7852597349)) (lf 3293443)) (node (node (lf 3825606693) (lf 136350046027806) (lf 3825606693) (lf 3825606693)) (node (lf 7181295691) (lf 1004393987374891044) (lf 7181295691) (lf 7181295691)) (node (lf 16040943787) (lf 134152230699056) (lf 16040943787) (lf 16040943787)) (lf 3408207))) (node (node (node (lf 110511187370117) (lf 109964250251336) (lf 110511187370117) (lf 110511187370117)) (node (lf 11289920813158002606098) (lf 116561923440716) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 942163) (lf 1044951124375568440) (lf 942163) (lf 942163)) (lf 132506789224625)) (node (node (lf 151738241949700) (lf 927848738507571264) (lf 151738241949700) (lf 151738241949700)) (node (lf 1116998273120780440) (lf 9372081009808703979598) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1126021966727823514) (lf 8560036922513145774088) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 1121531563521933496)) (node (node (lf 34636696870927) (lf 13423018056) (lf 34636696870927) (lf 34636696870927)) (node (lf 112713432342661) (lf 950350790370050062) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 6494019616045590200356) (lf 16443547845) (lf 16443547845)) (lf 3326229)) (node (node (lf 11611234443) (lf 954863188104085558) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114897932) (lf 14161313828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104396091621) (lf 114361826410556) (lf 139104396091621) (lf 139104396091621)) (lf 3408225)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 6936768500368374268044) (lf 1144030865128407124) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644899552838074382) (lf 1099000915765919782) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 69826572574799)) (node (node (lf 11610988683) (lf 1144021518340046878) (lf 11610988683) (lf 11610988683)) (node (lf 16443187349) (lf 139653010145376) (lf 16443187349) (lf 16443187349)) (node (lf 974871) (lf 1062965523287736382) (lf 974871) (lf 974871)) (lf 13724936103172250681444)) (node (node (lf 10268893319) (lf 1117004870861127756) (lf 10268893319) (lf 10268893319)) (node (lf 69823216672799) (lf 950356287525617672) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709622460577) (lf 78074720927756) (lf 123709622460577) (lf 123709622460577)) (lf 14020088513050675347516)) (node (node (lf 303139) (lf 954876380901441614) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 950356288330924052) (lf 1646665) (lf 1646665)) (node (lf 8121098345) (lf 96768163708966) (lf 8121098345) (lf 8121098345)) (lf 3277107))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (node (lf 12819194023) (lf 8265006136212335362102) (lf 12819194023) (lf 12819194023)) (node (lf 6510223439) (lf 950367285326413872) (lf 6510223439) (lf 6510223439)) (lf 140203773485263)) (node (node (lf 113810124955783) (lf 1116999922186387510) (lf 113810124955783) (lf 113810124955783)) (node (lf 135802505339063) (lf 8265069192104676802624) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002143725928598) (lf 1099005866588143720) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16443547861)) (node (node (lf 119309428007049) (lf 1135043458626453624) (lf 119309428007049) (lf 119309428007049)) (node (lf 35738222010417) (lf 1099000913752653832) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925351) (lf 6493992585651732906004) (lf 1925351) (lf 1925351)) (lf 140204578824383)) (node (node (lf 15503515783) (lf 11544018974) (lf 15503515783) (lf 15503515783)) (node (lf 128107668971721) (lf 122606956314666) (lf 128107668971721) (lf 128107668971721)) (node (lf 1117024664621449416) (lf 97868346441776) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3227973))) (node (node (node (lf 10134560903) (lf 3473791) (lf 10134560903) (lf 10134560903)) (node (lf 1450033) (lf 136352327729216) (lf 1450033) (lf 1450033)) (node (lf 132505178595529) (lf 1044951123972915250) (lf 132505178595529) (lf 132505178595529)) (lf 13577312605488510795824)) (node (node (lf 1225023082331209736) (lf 14228676692) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 8120639543) (lf 9298167929425630068808) (lf 8120639543) (lf 8120639543)) (node (lf 614427) (lf 6493920521460625080328) (lf 614427) (lf 614427)) (lf 16577781943)) (node (node (lf 12684894363) (lf 139649520697470) (lf 12684894363) (lf 12684894363)) (node (lf 1614019) (lf 950373879980359692) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 1044949473497514064) (lf 7315693637) (lf 7315693637)) (lf 3514795)) (node (node (lf 7046897701) (lf 7527136360068471586846) (lf 7046897701) (lf 7046897701)) (node (lf 13893197963) (lf 950362886474530852) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930637) (lf 103366441533496) (lf 68727060930637) (lf 68727060930637)) (lf 3375445))) (node (node (node (lf 900803497552822404) (lf 131954482806896) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1089971177395601554) (lf 138552156323916) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728659) (lf 1071979319209607224) (lf 1728659) (lf 1728659)) (lf 1085498367919390896)) (node (node (lf 10268876933) (lf 1008913531800387648) (lf 10268876933) (lf 10268876933)) (node (lf 21207416893) (lf 9298276022413756923988) (lf 21207416893) (lf 21207416893)) (node (lf 6241820749) (lf 6567833598545164107784) (lf 6241820749) (lf 6241820749)) (lf 1121530463204868280)) (node (node (lf 10551960982613777367054) (lf 15033630816) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 117111747289221) (lf 950357387439915022) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944167) (lf 8560081973902582349860) (lf 7449944167) (lf 7449944167)) (lf 3490079)) (node (node (lf 97318390292645) (lf 13423181896) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871693) (lf 1004399485067329574) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091565) (lf 134153036005436) (lf 139104396091565) (lf 139104396091565)) (lf 3514795))))) (node (node (node (node (node (lf 155653) (lf 3309923) (lf 155653) (lf 155653)) (node (lf 130303739125925) (lf 16107536496) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062963875027697860) (lf 1004406082137194534) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 139104127393965) (lf 8560226106682844512324) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 2885787659) (lf 13087522846) (lf 2885787659) (lf 2885787659)) (node (lf 12685041829) (lf 136353267253326) (lf 12685041829) (lf 12685041829)) (node (lf 12544308438262509879316) (lf 950367286131720252) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16846332147)) (node (node (lf 14295441557) (lf 918844280247222307) (lf 14295441557) (lf 14295441557)) (node (lf 12953559213) (lf 9298276029010826690656) (lf 12953559213) (lf 12953559213)) (node (lf 1040479) (lf 8560090965708674318344) (lf 1040479) (lf 1040479)) (lf 8523833459)) (node (node (lf 8191210140627843072142) (lf 1008911879848591424) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670172895966150788) (lf 950367283044712462) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257863) (lf 101166076067876) (lf 15638257863) (lf 15638257863)) (lf 3309861))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488437388) (lf 109963377180726) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125297806) (lf 1004407181917274154) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 13503521126143666995278)) (node (node (lf 918828891447050372) (lf 1409091) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1098981675520901284) (lf 139654620758136) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 2023641) (lf 1004417079266902084) (lf 2023641) (lf 2023641)) (lf 136905641320661)) (node (node (lf 12282224791) (lf 1080987066810892384) (lf 12282224791) (lf 12282224791)) (node (lf 17114341567) (lf 950362884595482632) (lf 17114341567) (lf 17114341567)) (node (lf 1013431976446263456) (lf 127552744914956) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 139105000128748)) (node (node (lf 1368227) (lf 1008922874964869204) (lf 1368227) (lf 1368227)) (node (lf 12101424440460528091144) (lf 950363984912433172) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 132506789404873) (lf 101166210285606) (lf 132506789404873) (lf 132506789404873)) (lf 3277117))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 16040419471) (lf 8855446061760190873654) (lf 16040419471) (lf 16040419471)) (node (lf 62128917192781) (lf 1062972119417978928) (lf 62128917192781) (lf 62128917192781)) (lf 9372026984762366017742)) (node (node (lf 3288457229) (lf 13087801408) (lf 3288457229) (lf 3288457229)) (node (lf 135802505322675) (lf 9150593972437638709312) (lf 135802505322675) (lf 135802505322675)) (node (lf 15101272265) (lf 15839518828) (lf 15101272265) (lf 15101272265)) (lf 8523800691)) (node (node (lf 7969822190145161576584) (lf 954849992622374942) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106115691389105) (lf 950350790235832332) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925315) (lf 828752502127525924) (lf 1925315) (lf 1925315)) (lf 9408965512754617893054)) (node (node (lf 7046750245) (lf 105563719991326) (lf 7046750245) (lf 7046750245)) (node (lf 7969930299079227113608) (lf 116011094507580) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960491) (lf 103365904662576) (lf 7449960491) (lf 7449960491)) (lf 3424585))) (node (node (node (lf 13355835527) (lf 107214598766646) (lf 13355835527) (lf 13355835527)) (node (lf 12953460909) (lf 116561655005256) (lf 12953460909) (lf 12953460909)) (node (lf 132506252353737) (lf 14966734898) (lf 132506252353737) (lf 132506252353737)) (lf 132507192107185)) (node (node (lf 12013707411) (lf 16913031292) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719513) (lf 9371900864724097204300) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826971) (lf 6493992579054663139336) (lf 1826971) (lf 1826971)) (lf 1693419988264583224)) (node (node (lf 87971266199692) (lf 927841588997636150) (lf 87971266199692) (lf 87971266199692)) (node (lf 55531042086981) (lf 14161117196) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906709733) (lf 15839002732) (lf 15906709733) (lf 15906709733)) (lf 3375377)) (node (node (lf 7046897673) (lf 8265042151815214858270) (lf 7046897673) (lf 7046897673)) (node (lf 44535388872717) (lf 1044951123033391140) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429788191944845590604) (lf 8707908139066776682552) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3539285)))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 1106053) (lf 1106053)) (node (lf 97318390243469) (lf 918844286689706056) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062963875027648652) (lf 950373881725190182) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9298240007368015970476) (lf 127557308317776) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11476770955) (lf 954870333990141982) (lf 11476770955) (lf 11476770955)) (node (lf 16443138213) (lf 131955623329876) (lf 16443138213) (lf 16443138213)) (node (lf 972894631594852500) (lf 1062965523153518652) (lf 972894631594852500) (lf 972894631594852500)) (lf 2007157)) (node (node (lf 14295408773) (lf 1080973874818842696) (lf 14295408773) (lf 14295408773)) (node (lf 16980091053) (lf 950337595827666952) (lf 16980091053) (lf 16980091053)) (node (lf 2089183) (lf 107761266884616) (lf 2089183) (lf 2089183)) (lf 16980599019)) (node (node (lf 15100813471) (lf 1008916277895102536) (lf 15100813471) (lf 15100813471)) (node (lf 6912860231) (lf 1098994317085540366) (lf 6912860231) (lf 6912860231)) (node (lf 16577781927) (lf 8707908128071660404772) (lf 16577781927) (lf 16577781927)) (lf 3195179))) (node (node (node (lf 4630585349) (lf 3228021) (lf 4630585349) (lf 4630585349)) (node (lf 16040468651) (lf 123157516910646) (lf 16040468651) (lf 16040468651)) (node (lf 53331750412365) (lf 950357389721616432) (lf 53331750412365) (lf 53331750412365)) (lf 16175194347)) (node (node (lf 5301854223) (lf 878307492667850806) (lf 5301854223) (lf 5301854223)) (node (lf 1499191) (lf 8855337980866691924032) (lf 1499191) (lf 1499191)) (node (lf 1728663) (lf 1062965524495695952) (lf 1728663) (lf 1728663)) (lf 139104933028069)) (node (node (lf 88520954929289) (lf 1135030264486920288) (lf 88520954929289) (lf 88520954929289)) (node (lf 140200551833759) (lf 950367282642059272) (lf 140200551833759) (lf 140200551833759)) (node (lf 942147) (lf 90169483231246) (lf 942147) (lf 942147)) (lf 139104597409980)) (node (node (lf 1315106069256880132) (lf 1080987066072694880) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 110514274869385) (lf 1044951121959649300) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835899593) (lf 8560172046994641551398) (lf 136904835899593) (lf 136904835899593)) (lf 3408193))) (node (node (node (lf 13221798021) (lf 3441021) (lf 13221798021) (lf 13221798021)) (node (lf 16040583311) (lf 9372080996614564446262) (lf 16040583311) (lf 16040583311)) (node (lf 6510223433) (lf 1099000916437008432) (lf 6510223433) (lf 6510223433)) (lf 62129856946225)) (node (node (lf 3288440841) (lf 13423370312) (lf 3288440841) (lf 3288440841)) (node (lf 9076653869361651925142) (lf 9372081002112122585152) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564270233) (lf 16376389748) (lf 14564270233) (lf 14564270233)) (lf 17114800375)) (node (node (lf 2080595979) (lf 1134993977717522462) (lf 2080595979) (lf 2080595979)) (node (lf 7121298999747529801888) (lf 950357387305697292) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1597603) (lf 1062950677867495480) (lf 1597603) (lf 1597603)) (lf 3252619)) (node (node (lf 3825524745) (lf 116558836432926) (lf 3825524745) (lf 3825524745)) (node (lf 8560262142083443753096) (lf 134154579869812) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726059) (lf 114361021104176) (lf 15906726059) (lf 15906726059)) (lf 3391821))) (node (node (node (lf 1122313) (lf 1597592) (lf 1122313) (lf 1122313)) (node (lf 131954281685164) (lf 138551887888456) (lf 131954281685164) (lf 131954281685164)) (node (lf 1080987069898670280) (lf 950367285863284792) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 132507057856721)) (node (node (lf 151738241949714) (lf 900827140743299136) (lf 151738241949714) (lf 151738241949714)) (node (lf 16711688377) (lf 8265096221399022469198) (lf 16711688377) (lf 16711688377)) (node (lf 2056395) (lf 6494001586253917896712) (lf 2056395) (lf 2056395)) (lf 136905641238713)) (node (node (lf 103364831641740) (lf 1116992773347541046) (lf 103364831641740) (lf 103364831641740)) (node (lf 97926681115943859833552900) (lf 122606285078542) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 6567788577942053109796) (lf 16443613413) (lf 16443613413)) (lf 3227925)) (node (node (lf 1342130965958639626) (lf 8855392005370522796062) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 100344237589254090412032012) (lf 1071972720797663268) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127639757) (lf 8560145037491505184828) (lf 139104127639757) (lf 139104127639757)) (lf 3391835)))) (node (node (node (node (lf 1138823) (lf 3162479) (lf 1138823) (lf 1138823)) (node (lf 130304007577741) (lf 954875282731991116) (lf 130304007577741) (lf 130304007577741)) (node (lf 100948774286038799349235726) (lf 1062972118746890278) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856929871) (lf 134155988795496) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5167489035) (lf 1080971123556745246) (lf 5167489035) (lf 5167489035)) (node (lf 16443220153) (lf 131956428636256) (lf 16443220153) (lf 16443220153)) (node (lf 778263) (lf 14966816828) (lf 778263) (lf 778263)) (lf 68727597867109)) (node (node (lf 3691241495) (lf 1008918477656555596) (lf 3691241495) (lf 3691241495)) (node (lf 35738356211743) (lf 950350789967396872) (lf 35738356211743) (lf 35738356211743)) (node (lf 1585320401457348688) (lf 129751499767816) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 2072701)) (node (node (lf 15101075617) (lf 1008918476918358092) (lf 15101075617) (lf 15101075617)) (node (lf 15503843527) (lf 950349691261059092) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642343) (lf 8560054953404329705510) (lf 66528037642343) (lf 66528037642343)) (lf 3326251))) (node (node (node (lf 2483200005) (lf 3375481) (lf 2483200005) (lf 2483200005)) (node (lf 12819243151) (lf 139650191573046) (lf 12819243151) (lf 12819243151)) (node (lf 62127843434569) (lf 950362887279837232) (lf 62127843434569) (lf 62127843434569)) (lf 140203907735759)) (node (node (lf 113810124955787) (lf 954870335600754742) (lf 113810124955787) (lf 113810124955787)) (node (lf 93696104703966975552176150) (lf 8855355995265201438784) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2023623) (lf 1062977069569114216) (lf 2023623) (lf 2023623)) (lf 16712114389)) (node (node (lf 101715094446217) (lf 1117024662070427760) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356260921) (lf 1062972116733624328) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990885) (lf 114358739402766) (lf 1990885) (lf 1990885)) (lf 14093884496544365527102)) (node (node (lf 10847144912192639614982) (lf 1117024659184746608) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912455598217) (lf 1098994317488193556) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080992019110461640) (lf 104465013653546) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3522881))) (node (node (node (lf 2617368583) (lf 3383707) (lf 2617368583) (lf 2617368583)) (node (lf 1071961176731369614) (lf 116561118134336) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 123709085573325) (lf 1004403883919212594) (lf 123709085573325) (lf 123709085573325)) (lf 62129722499121)) (node (node (lf 1225023080049508360) (lf 13691805772) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1515577) (lf 8855365006862502707272) (lf 1515577) (lf 1515577)) (node (lf 761883) (lf 6936615357632695353352) (lf 761883) (lf 761883)) (lf 16577880247)) (node (node (lf 10671579283) (lf 113261241630798) (lf 10671579283) (lf 10671579283)) (node (lf 869299194036617376) (lf 950363984375562252) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7047258181) (lf 12751994942) (lf 7047258181) (lf 7047258181)) (lf 3318163)) (node (node (lf 3288637449) (lf 138549069316126) (lf 3288637449) (lf 3288637449)) (node (lf 13893214411) (lf 1004399484933111844) (lf 13893214411) (lf 13893214411)) (node (lf 9224444023324234301610) (lf 103366038880306) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3440975))) (node (node (node (lf 83572078723204) (lf 113260637651022) (lf 83572078723204) (lf 83572078723204)) (node (lf 1378164161560985618) (lf 123158993305676) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1745107) (lf 1044957721445335096) (lf 1745107) (lf 1745107)) (lf 1085498367919587536)) (node (node (lf 10268876947) (lf 954868685058244672) (lf 10268876947) (lf 10268876947)) (node (lf 1548349) (lf 8855446078252865290324) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 91268592222216) (lf 6510321749) (lf 6510321749)) (lf 1121531563521802424)) (node (node (lf 10551960965571011592206) (lf 13691453516) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125908377215173) (lf 1004393985898496014) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 6567833613938326896676) (lf 16443547813) (lf 16443547813)) (lf 3359007)) (node (node (lf 15772000427) (lf 1080963977670688822) (lf 15772000427) (lf 15772000427)) (node (lf 114912724082829) (lf 14966620196) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057823949) (lf 127555966140476) (lf 132507057823949) (lf 132507057823949)) (lf 3440993)))) (node (node (node (node (lf 1335435) (lf 3342703) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488486564) (lf 1080987067414872160) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405666967755) (lf 14161330214) (lf 131405666967755) (lf 131405666967755)) (lf 69826438324303)) (node (node (lf 13758472331) (lf 100067102187574) (lf 13758472331) (lf 13758472331)) (node (lf 12684927125) (lf 136355548954736) (lf 12684927125) (lf 12684927125)) (node (lf 12618104422855913029654) (lf 1071979319612260414) (lf 12618104422855913029654) (lf 12618104422855913029654)) (lf 13724918087124272316500)) (node (node (lf 12282175639) (lf 1135019269370642508) (lf 12282175639) (lf 12282175639)) (node (lf 1432213955031851062) (lf 1004399483054063624) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 123709958062288) (lf 6493920523659648335884) (lf 123709958062288) (lf 123709958062288)) (lf 14020088513050675216444)) (node (node (lf 319523) (lf 1080977170468044878) (lf 319523) (lf 319523)) (node (lf 57729259987013) (lf 1004399483859370004) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161865) (lf 6789203551122010554406) (lf 7584161865) (lf 7584161865)) (lf 3309875))) (node (node (node (lf 10000343173) (lf 3473785) (lf 10000343173) (lf 10000343173)) (node (lf 11476983951) (lf 7822338321638029361206) (lf 11476983951) (lf 11476983951)) (node (lf 7583965263) (lf 1004410480854859824) (lf 7583965263) (lf 7583965263)) (lf 17114718443)) (node (node (lf 13892706439) (lf 1135014320695902262) (lf 13892706439) (lf 13892706439)) (node (lf 101717107859607) (lf 8855365002464456196160) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272277) (lf 1099005867393450088) (lf 15101272277) (lf 15101272277)) (lf 9298276040563618513108)) (node (node (lf 6789122479188201341064) (lf 10604445726) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1441187619047702584) (lf 9127485448) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990887) (lf 96766955749396) (lf 1990887) (lf 1990887)) (lf 1148555360443678942)) (node (node (lf 1035927981061849222) (lf 1008900885134966814) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119311039013001) (lf 116010289201200) (lf 119311039013001) (lf 119311039013001)) (node (lf 1925227) (lf 7674674293757002055728) (lf 1925227) (lf 1925227)) (lf 3260741))) (node (node (node (lf 11208302727) (lf 3506559) (lf 11208302727) (lf 11208302727)) (node (lf 532529) (lf 138551351017536) (lf 532529) (lf 532529)) (node (lf 132506252353743) (lf 1044957721042681906) (lf 132506252353743) (lf 132506252353743)) (lf 13577312605488242360368)) (node (node (lf 1204243) (lf 15033720928) (lf 1204243) (lf 1204243)) (node (lf 8120705081) (lf 9298239987019668127816) (lf 8120705081) (lf 8120705081)) (node (lf 1007643) (lf 8559955857719852957704) (lf 1007643) (lf 1007643)) (lf 9372063017957968363702)) (node (node (lf 10805747853) (lf 12215058486) (lf 10805747853) (lf 10805747853)) (node (lf 1630403) (lf 1044951121422778380) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 1098992669026058320) (lf 7315693605) (lf 7315693605)) (lf 3178765)) (node (node (lf 7046733833) (lf 7600923336363444011038) (lf 7046733833) (lf 7046733833)) (node (lf 8634004080183119200394) (lf 1004406082002976804) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68726792429645) (lf 104465953177656) (lf 68726792429645) (lf 68726792429645)) (lf 3391829))) (node (node (node (lf 109961364447366) (lf 136352529318008) (lf 109961364447366) (lf 109961364447366)) (node (lf 12685090995) (lf 139651667968076) (lf 12685090995) (lf 12685090995)) (node (lf 1744981) (lf 1098994319904112696) (lf 1744981) (lf 1744981)) (lf 1085497268139327664)) (node (node (lf 1253525) (lf 1080971125838446656) (lf 1253525) (lf 1253525)) (node (lf 173731159212093) (lf 9372081013107238862932) (lf 173731159212093) (lf 173731159212093)) (node (lf 8389369941) (lf 6789194527430081380360) (lf 8389369941) (lf 8389369941)) (lf 2056315)) (node (node (lf 86441664369572064459407374) (lf 16107372656) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412670172896167502018) (lf 950360685974847502) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274535) (lf 8781442902787499622436) (lf 7047274535) (lf 7047274535)) (lf 3522847)) (node (node (lf 97318390292621) (lf 13691617356) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 950357389050527782) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057627309) (lf 8560172060188781084734) (lf 132507057627309) (lf 132507057627309)) (lf 3539297))))) (node (node (node (node (node (lf 155655) (lf 3342691) (lf 155655) (lf 155655)) (node (lf 130304812884139) (lf 16644407416) (lf 130304812884139) (lf 130304812884139)) (node (lf 936861435992506508) (lf 1004407181648838694) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9298240007368016167116) (lf 114362363281476) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 2885804043) (lf 864780749256523806) (lf 2885804043) (lf 2885804043)) (node (lf 12685041813) (lf 138552290541646) (lf 12685041813) (lf 12685041813)) (node (lf 119311307415701) (lf 950373883201585212) (lf 119311307415701) (lf 119311307415701)) (lf 16443662515)) (node (node (lf 1220741) (lf 918844288233209928) (lf 1220741) (lf 1220741)) (node (lf 139101174472877) (lf 9372081028500401651824) (lf 139101174472877) (lf 139101174472877)) (node (lf 778271) (lf 8560117987306438590472) (lf 778271) (lf 778271)) (lf 8523833451)) (node (node (lf 8191210140077751713934) (lf 1116998270905679936) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630279) (lf 1044951121556996110) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 103365099356196) (lf 15638257831) (lf 15638257831)) (lf 3326245))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 11879669927) (lf 112162400469046) (lf 11879669927) (lf 11879669927)) (node (lf 8781650092566125265038) (lf 1044957720505810986) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 13503584176538450182222)) (node (node (lf 1171471) (lf 1597612) (lf 1171471) (lf 1171471)) (node (lf 1098981675520901268) (lf 139654889193596) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1777815) (lf 1044951125180874820) (lf 1777815) (lf 1777815)) (lf 16712114419)) (node (node (lf 12282159239) (lf 1080987068958376032) (lf 12282159239) (lf 12282159239)) (node (lf 140200686117023) (lf 1004406080123928584) (lf 140200686117023) (lf 140200686117023)) (node (lf 876645) (lf 747685508603494414) (lf 876645) (lf 876645)) (lf 139105000128700)) (node (node (lf 1400995) (lf 1080980469002928212) (lf 1400995) (lf 1400995)) (node (lf 12101532530700077023240) (lf 1004407180440879124) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 136904835915977) (lf 8560136018197622521894) (lf 136904835915977) (lf 136904835915977)) (lf 3244351))) (node (node (node (lf 13221601413) (lf 3375485) (lf 13221601413) (lf 13221601413)) (node (lf 12819161231) (lf 9371954895824997842998) (lf 12819161231) (lf 12819161231)) (node (lf 6510223437) (lf 1071972721602969648) (lf 6510223437) (lf 6510223437)) (lf 1974385)) (node (node (lf 5435940877) (lf 13422362659) (lf 5435940877) (lf 5435940877)) (node (lf 135801968418983) (lf 9298167925027583557696) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711950553) (lf 1099009165123027054) (lf 16711950553) (lf 16711950553)) (lf 8523800679)) (node (node (lf 7969822190145161560200) (lf 1008893188150919198) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115691389089) (lf 1004393985764278284) (lf 106115691389089) (lf 106115691389089)) (node (lf 1925283) (lf 1044931881311469616) (lf 1925283) (lf 1925283)) (lf 3162371)) (node (node (lf 3825606695) (lf 109961766567966) (lf 3825606695) (lf 3825606695)) (node (lf 8560226109437932765320) (lf 122608164274236) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 8560145030894435418160) (lf 16040960235) (lf 16040960235)) (lf 3457353))) (node (node (node (lf 11208417415) (lf 1245219) (lf 11208417415) (lf 11208417415)) (node (lf 16174686381) (lf 123158724870216) (lf 16174686381) (lf 16174686381)) (node (lf 1008921229322191048) (lf 950362887816708152) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 132507192074449)) (node (node (lf 7748434236364146507923) (lf 17046986878) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 8855446073854818779212) (lf 136902151184567) (lf 136902151184567)) (node (lf 1728715) (lf 8560027915313891016712) (lf 1728715) (lf 1728715)) (lf 1693419988264484920)) (node (node (lf 103364831690900) (lf 954863186761908278) (lf 103364831690900) (lf 103364831690900)) (node (lf 46734412128261) (lf 14966423564) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443580645) (lf 16375873652) (lf 16443580645) (lf 16443580645)) (lf 3440913)) (node (node (lf 1400875) (lf 8855337962174994251806) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 1044957720103157796) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091627) (lf 127555697705016) (lf 139104396091627) (lf 139104396091627)) (lf 3359063)))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 1138821) (lf 1138821)) (node (lf 130304007577765) (lf 1080973873275338824) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 1044951123167608870) (lf 1695823) (lf 1695823)) (node (lf 9298240007367613317292) (lf 129756331606096) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13624254603) (lf 1008895937332641822) (lf 13624254603) (lf 13624254603)) (node (lf 16443138197) (lf 136353669906516) (lf 16443138197) (lf 16443138197)) (node (lf 1098997070630109332) (lf 1071972722408276028) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 68727597867123)) (node (node (lf 1237015) (lf 1117002671837872200) (lf 1237015) (lf 1237015)) (node (lf 2072765) (lf 950340894362599432) (lf 2072765) (lf 2072765)) (node (lf 1826975) (lf 114358336749576) (lf 1826975) (lf 1826975)) (lf 17114816755)) (node (node (lf 106113677910169) (lf 1117002668952191048) (lf 106113677910169) (lf 106113677910169)) (node (lf 5302181895) (lf 14161133582) (lf 5302181895) (lf 5302181895)) (node (lf 15503777959) (lf 127554355527716) (lf 15503777959) (lf 15503777959)) (lf 3244331))) (node (node (node (lf 1409392645) (lf 3277173) (lf 1409392645) (lf 1409392645)) (node (lf 12819243175) (lf 131953610063926) (lf 12819243175) (lf 12819243175)) (node (lf 62127843434573) (lf 1004400585250062384) (lf 62127843434573) (lf 62127843434573)) (lf 140203907735783)) (node (node (lf 43432789794827) (lf 918841538581725238) (lf 43432789794827) (lf 43432789794827)) (node (lf 34638441930803) (lf 9298059838636526469184) (lf 34638441930803) (lf 34638441930803)) (node (lf 1827015) (lf 1071972723750453328) (lf 1827015) (lf 1827015)) (lf 139104933028053)) (node (node (lf 101715631349911) (lf 1144037461594194016) (lf 101715631349911) (lf 101715631349911)) (node (lf 17114325151) (lf 1044951121154342920) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 96766553096206) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2089087)) (node (node (lf 11611185285) (lf 1117015863091724384) (lf 11611185285) (lf 11611185285)) (node (lf 114912455614601) (lf 1044957719029415956) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803273) (lf 129753513033766) (lf 136905372803273) (lf 136905372803273)) (lf 3440961))) (node (node (node (lf 7231862348606289805445) (lf 3473789) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 855780697633505422) (lf 109964048269376) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 7583965257) (lf 14161412144) (lf 7583965257) (lf 7583965257)) (lf 62129856913457)) (node (node (lf 5435924489) (lf 13690830883) (lf 5435924489) (lf 5435924489)) (node (lf 9076626847213796245654) (lf 7600977402648716738632) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711884953) (lf 6936606350433440595976) (lf 16711884953) (lf 16711884953)) (lf 16712130791)) (node (node (lf 1302683) (lf 100067102097462) (lf 1302683) (lf 1302683)) (node (lf 869299194305118384) (lf 950360685840629772) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8929278100447367282850) (lf 1098979474886524984) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260675)) (node (node (lf 7046897703) (lf 123155906297886) (lf 7046897703) (lf 7046897703)) (node (lf 1663051) (lf 1826976) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 127555160834096) (lf 16846282987) (lf 16846282987)) (lf 3457357))) (node (node (node (lf 598025) (lf 107215269855296) (lf 598025) (lf 598025)) (node (lf 1378131176212152338) (lf 139651399532616) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 1080987069898653896) (lf 1004410481391730744) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 132507057856689)) (node (node (lf 1243039678052057092) (lf 918841539252813888) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16711622809) (lf 9298113889528636407886) (lf 16711622809) (lf 16711622809)) (node (lf 1663131) (lf 6567788562548890320904) (lf 1663131) (lf 1663131)) (lf 136904835801273)) (node (node (lf 1302559) (lf 1135007171857055798) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 950349690858405902) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 8560036937906308562980) (lf 15906676933) (lf 15906676933)) (lf 3277077)) (node (node (lf 1342130965958639626) (lf 8855446048566051340318) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 100344827885064449117683724) (lf 1098994318561935396) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127639725) (lf 104466221613116) (lf 139104127639725) (lf 139104127639725)) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3211631) (lf 1204359) (lf 1204359)) (node (lf 130304812884133) (lf 1008918478260535372) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644900102929465358) (lf 1071972720931880998) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574823) (lf 134156257230956) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5167489029) (lf 1134996726899245086) (lf 5167489029) (lf 5167489029)) (node (lf 12416491669) (lf 136354475212896) (lf 12416491669) (lf 12416491669)) (node (lf 974919) (lf 1004410481794383934) (lf 974919) (lf 974919)) (lf 68727597867093)) (node (node (lf 10268893331) (lf 1008918479804039244) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956087) (lf 1004393985495842824) (lf 69823350956087) (lf 69823350956087)) (node (lf 193520556818524) (lf 134149546344456) (lf 193520556818524) (lf 193520556818524)) (lf 68727329366077)) (node (node (lf 123708011454617) (lf 1080976070956417100) (lf 123708011454617) (lf 123708011454617)) (node (lf 13893165191) (lf 950350790772703252) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642341) (lf 6789194543922755797030) (lf 66528037642341) (lf 66528037642341)) (lf 3162419))) (node (node (node (lf 4630683653) (lf 3408249) (lf 4630683653) (lf 4630683653)) (node (lf 16040583345) (lf 7527136373262611120182) (lf 16040583345) (lf 16040583345)) (node (lf 5436465225) (lf 1004406082808283184) (lf 5436465225) (lf 5436465225)) (lf 17114734831)) (node (node (lf 13892706443) (lf 1008913531129298998) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407757334) (lf 9298077853035035983936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1630359) (lf 1062977070374420584) (lf 1630359) (lf 1630359)) (lf 16980549861)) (node (node (lf 101715631349897) (lf 1135039060579942512) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738356260913) (lf 1071972718918615048) (lf 35738356260913) (lf 35738356260913)) (node (lf 1876163) (lf 127552879132686) (lf 1876163) (lf 1876163)) (lf 14093884494345342271550)) (node (node (lf 12282290311) (lf 1135039057694261360) (lf 12282290311) (lf 12282290311)) (node (lf 128107668906181) (lf 14966489108) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117020816129425608) (lf 127554758180906) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3547567))) (node (node (node (lf 4764852231) (lf 3408255) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176731336846) (lf 123158187999296) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 132505178595533) (lf 950362887414054962) (lf 132505178595533) (lf 132505178595533)) (lf 62129454063665)) (node (node (lf 1225023082331226124) (lf 13825761358) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 4362543159) (lf 9298113886230101524552) (lf 4362543159) (lf 4362543159)) (node (lf 680011) (lf 8559928836122088685576) (lf 680011) (lf 680011)) (lf 17114783975)) (node (node (lf 10671579275) (lf 116559776514132) (lf 10671579275) (lf 10671579275)) (node (lf 869298094524989600) (lf 1004407179904008204) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7047258149) (lf 936856485370658884) (lf 7047258149) (lf 7047258149)) (lf 3326211)) (node (node (lf 7046832165) (lf 139648580960286) (lf 7046832165) (lf 7046832165)) (node (lf 13758980235) (lf 950360687451242532) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 8560226096787239862322) (lf 1941613) (lf 1941613)) (lf 3457359))) (node (node (node (lf 900803497552822404) (lf 113262785134670) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12282388627) (lf 131955086458956) (lf 12282388627) (lf 12282388627)) (node (lf 1728707) (lf 1062965522885083192) (lf 1728707) (lf 1728707)) (lf 1085498367919587504)) (node (node (lf 10268876947) (lf 954870336271843392) (lf 10268876947) (lf 10268876947)) (node (lf 21206925373) (lf 9298167936022699835476) (lf 21206925373) (lf 21206925373)) (node (lf 6510321741) (lf 6494019600652427411464) (lf 6510321741) (lf 6510321741)) (lf 9187586568371679461560)) (node (node (lf 10551960982613777399830) (lf 13825671246) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111478853765) (lf 950356287928270862) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 7010555471708161441828) (lf 15369543845) (lf 15369543845)) (lf 3440927)) (node (node (lf 15771984011) (lf 1144014372453990454) (lf 15771984011) (lf 15771984011)) (node (lf 130305886871749) (lf 1004396186532397094) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823917) (lf 129754989428796) (lf 132507057823917) (lf 132507057823917)) (lf 3473761)))) (node (node (node (node (lf 1597579) (lf 3375473) (lf 1597579) (lf 1597579)) (node (lf 8707655931444491223180) (lf 1117015864433901664) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405666967695) (lf 14966636582) (lf 131405666967695) (lf 131405666967695)) (lf 69826438291535)) (node (node (lf 11610988677) (lf 107214598930486) (lf 11610988677) (lf 11610988677)) (node (lf 16443220133) (lf 138554572243056) (lf 16443220133) (lf 16443220133)) (node (lf 1777875) (lf 1099000917376532542) (lf 1777875) (lf 1777875)) (lf 13724936101522781798484)) (node (node (lf 10671546515) (lf 1008922877850550356) (lf 10671546515) (lf 10671546515)) (node (lf 12953575607) (lf 950357387037261832) (lf 12953575607) (lf 12953575607)) (node (lf 1013431976446263456) (lf 96766418878476) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 14020088513050138345532)) (node (node (lf 352291) (lf 1117005967487074382) (lf 352291) (lf 352291)) (node (lf 44535120437257) (lf 950360686377500692) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032777) (lf 7674647266661679644710) (lf 8121032777) (lf 8121032777)) (lf 3359031))) (node (node (node (lf 11074084997) (lf 3506553) (lf 11074084997) (lf 11074084997)) (node (lf 16040419495) (lf 9298077847537477845046) (lf 16040419495) (lf 16040419495)) (node (lf 53331750395977) (lf 950373882396278832) (lf 53331750395977) (lf 53331750395977)) (lf 140203773452495)) (node (node (lf 13892837519) (lf 1144021519950659638) (lf 13892837519) (lf 13892837519)) (node (lf 135802102669479) (lf 8855392024062220468288) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368585) (lf 15571083368) (lf 14564368585) (lf 14564368585)) (lf 2023543)) (node (node (lf 7969714099905612644488) (lf 864778000074801182) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1441187619047702576) (lf 14161084424) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892547) (lf 101165002326036) (lf 1892547) (lf 1892547)) (lf 1148555360443547838)) (node (node (lf 3288653861) (lf 100066161770526) (lf 3288653861) (lf 3288653861)) (node (lf 128107132035209) (lf 122607358967856) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 8560118009296671146032) (lf 7449976939) (lf 7449976939)) (lf 3293509))) (node (node (node (lf 13355786375) (lf 3539327) (lf 13355786375) (lf 13355786375)) (node (lf 7583834161) (lf 139650862661696) (lf 7583834161) (lf 7583834161)) (node (lf 123709085556937) (lf 1062965522482430002) (lf 123709085556937) (lf 123709085556937)) (lf 13577312604388730732592)) (node (node (lf 3422724115) (lf 15033983072) (lf 3422724115) (lf 3422724115)) (node (lf 12953526455) (lf 9372081006510169096264) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608356753915930) (lf 10738532360) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2039929)) (node (node (lf 12684894357) (lf 864791194214334518) (lf 12684894357) (lf 12684894357)) (node (lf 1663171) (lf 1044957718492545036) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 13959954512) (lf 7852564549) (lf 7852564549)) (lf 3244301)) (node (node (lf 3825606665) (lf 7822284265248361283614) (lf 3825606665) (lf 3825606665)) (node (lf 1679437) (lf 950363985986175012) (lf 1679437) (lf 1679437)) (node (lf 110016824881924623630630988) (lf 7674728341350577111096) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3424597))) (node (node (node (lf 109961364447364) (lf 138551552573564) (lf 109961364447364) (lf 109961364447364)) (node (lf 12416606373) (lf 116562057658446) (lf 12416606373) (lf 12416606373)) (node (lf 64327135043605) (lf 1099000916973879352) (lf 64327135043605) (lf 64327135043605)) (lf 1990771)) (node (node (lf 14295441557) (lf 1116999922857476160) (lf 14295441557) (lf 14295441557)) (node (lf 12953559213) (lf 9150666047623862812768) (lf 12953559213) (lf 12953559213)) (node (lf 8389369933) (lf 7231916385199915925512) (lf 8389369933) (lf 8389369933)) (lf 8523849851)) (node (node (lf 8191075032088930599054) (lf 16644243576) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7822338331541218279556) (lf 1004403881503293454) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927719) (lf 96768029491236) (lf 7449927719) (lf 7449927719)) (lf 3178789)) (node (node (lf 130304007577771) (lf 13825835086) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724033677) (lf 950360687585460262) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590605) (lf 114361960628286) (lf 139104127590605) (lf 139104127590605)) (lf 3162467))))) (node (node (node (node (node (lf 155659) (lf 3228009) (lf 155659) (lf 155659)) (node (lf 130303739125901) (lf 16912842876) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062963875027697804) (lf 950367284655325222) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9298240007368016167084) (lf 127556503011396) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9597722763) (lf 878307491057238046) (lf 9597722763) (lf 9597722763)) (node (lf 16443220147) (lf 139651802185806) (lf 16443220147) (lf 16443220147)) (node (lf 134704470204565) (lf 1044951124644003900) (lf 134704470204565) (lf 134704470204565)) (lf 16577880243)) (node (node (lf 14295408773) (lf 954873085252239432) (lf 14295408773) (lf 14295408773)) (node (lf 16980123837) (lf 950336496316022792) (lf 16980123837) (lf 16980123837)) (node (lf 1843423) (lf 101164197019656) (lf 1843423) (lf 1843423)) (lf 17114833147)) (node (node (lf 10805829785) (lf 927851484602286152) (lf 10805829785) (lf 10805829785)) (node (lf 5302198343) (lf 1044957718626762766) (lf 5302198343) (lf 5302198343)) (node (lf 16040911047) (lf 8560145024297365651492) (lf 16040911047) (lf 16040911047)) (lf 3227943))) (node (node (node (lf 1409359877) (lf 3506545) (lf 1409359877) (lf 1409359877)) (node (lf 12819243179) (lf 113261912113206) (lf 12819243179) (lf 12819243179)) (node (lf 8781650092016033906830) (lf 14161362986) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 140203907735787)) (node (node (lf 2080497675) (lf 12215148598) (lf 2080497675) (lf 2080497675)) (node (lf 1098981675118133396) (lf 7822320312737077985344) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1728711) (lf 1062965523690389572) (lf 1728711) (lf 1728711)) (lf 16980549875)) (node (node (lf 6715326495144419672198) (lf 1117015863829921888) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819292319) (lf 950363984107126792) (lf 12819292319) (lf 12819292319)) (node (lf 942181) (lf 801728704132038670) (lf 942181) (lf 942181)) (lf 139105000063164)) (node (node (lf 1466531) (lf 1135023664531472468) (lf 1466531) (lf 1466531)) (node (lf 12101532530700077006856) (lf 950367283447365652) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 136905372803301) (lf 103365233573926) (lf 136905372803301) (lf 136905372803301)) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3391869) (lf 11074183301) (lf 11074183301)) (node (lf 16040583335) (lf 9372026953419035902006) (lf 16040583335) (lf 16040583335)) (node (lf 7583965261) (lf 1071979318672736304) (lf 7583965261) (lf 7583965261)) (lf 62129856946281)) (node (node (lf 3288457225) (lf 13423108168) (lf 3288457225) (lf 3288457225)) (node (lf 7010591510958326464662) (lf 9371954901322555981888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272217) (lf 15973736558) (lf 15101272217) (lf 15101272217)) (lf 8523800631)) (node (node (lf 1269787) (lf 1080950782188978206) (lf 1269787) (lf 1269787)) (node (lf 106115557171361) (lf 950356287794053132) (lf 106115557171361) (lf 106115557171361)) (node (lf 1990851) (lf 11812470832) (lf 1990851) (lf 1990851)) (lf 3195139)) (node (node (lf 3288653833) (lf 112160789856286) (lf 3288653833) (lf 3288653833)) (node (lf 8560262138234951729288) (lf 122608298491966) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846266603) (lf 104465416306736) (lf 16846266603) (lf 16846266603)) (lf 3490121))) (node (node (node (lf 13356032135) (lf 1335448) (lf 13356032135) (lf 13356032135)) (node (lf 16174817457) (lf 131954818023496) (lf 16174817457) (lf 16174817457)) (node (lf 1080978823360118984) (lf 1004406083345154104) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 132507192074417)) (node (node (lf 1220629) (lf 17047249022) (lf 1220629) (lf 1220629)) (node (lf 136901614297241) (lf 9298167931624653324364) (lf 136901614297241) (lf 136901614297241)) (node (lf 2056403) (lf 8781388844198808289288) (lf 2056403) (lf 2056403)) (lf 1693419988130267192)) (node (node (lf 103364831690892) (lf 1008906382290452534) (lf 103364831690892) (lf 103364831690892)) (node (lf 97926681079912863791333380) (lf 950340894765252622) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 6272640672762163413028) (lf 15638241477) (lf 15638241477)) (lf 3522833)) (node (node (lf 163830118498314) (lf 9298059819944828796958) (lf 163830118498314) (lf 163830118498314)) (node (lf 59928551661581) (lf 1062965521542905892) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873101) (lf 129754720993336) (lf 132507057873101) (lf 132507057873101)) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 1335429) (lf 1335429)) (node (lf 103915728511117) (lf 1117002670294368328) (lf 103915728511117) (lf 103915728511117)) (node (lf 61028331806735) (lf 1044957720237375526) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 134154378182736) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 1008913529518686238) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12685090981) (lf 138552693194836) (lf 12685090981) (lf 12685090981)) (node (lf 1098995421161226388) (lf 1098994320172548156) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 66528306159701)) (node (node (lf 2080563219) (lf 1135017070347386952) (lf 2080563219) (lf 2080563219)) (node (lf 16980091053) (lf 950349690455752712) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 8707908112678497615880) (lf 1843297) (lf 1843297)) (lf 17114816747)) (node (node (lf 12953329817) (lf 1135017067461705800) (lf 12953329817) (lf 12953329817)) (node (lf 13893181639) (lf 14966439950) (lf 13893181639) (lf 13893181639)) (node (lf 9076870068535266164902) (lf 6936741474914936373286) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260715))) (node (node (node (lf 2483134469) (lf 3309941) (lf 2483134469) (lf 2483134469)) (node (lf 11879637135) (lf 136351656640566) (lf 11879637135) (lf 11879637135)) (node (lf 5436465229) (lf 950360688256548912) (lf 5436465229) (lf 5436465229)) (lf 132507192058063)) (node (node (lf 43432789794823) (lf 927841584031383587) (lf 43432789794823) (lf 43432789794823)) (node (lf 31339772796967) (lf 7822338327135587500096) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023647) (lf 1098994321514725456) (lf 2023647) (lf 2023647)) (lf 16980582645)) (node (node (lf 101715094462601) (lf 1144037463741677664) (lf 101715094462601) (lf 101715094462601)) (node (lf 1144019871287656606) (lf 1044957718224109576) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1892581) (lf 103363622961166) (lf 1892581) (lf 1892581)) (lf 14093884496544902529118)) (node (node (lf 15369347237) (lf 1135030261601239136) (lf 15369347237) (lf 15369347237)) (node (lf 128106595147913) (lf 1062965520469164052) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579048063176) (lf 8560081977201117233194) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473729))) (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (node (lf 1071961176731369638) (lf 112163071557696) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 7584096337) (lf 14966718512) (lf 7584096337) (lf 7584096337)) (lf 62129722695761)) (node (node (lf 5436219405) (lf 13691543628) (lf 5436219405) (lf 5436219405)) (node (lf 9076653869361651826838) (lf 8265060189303468556360) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761931) (lf 76974940848136) (lf 761931) (lf 761931)) (lf 16712130743)) (node (node (lf 1269907) (lf 1409176) (lf 1269907) (lf 1269907)) (node (lf 869299194305118368) (lf 1004403881369075724) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315726437) (lf 12349341752) (lf 7315726437) (lf 7315726437)) (lf 3285391)) (node (node (lf 7046750217) (lf 131951999451166) (lf 7046750217) (lf 7046750217)) (node (lf 5302231115) (lf 950350791846445092) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 129754184122416) (lf 16040943819) (lf 16040943819)) (lf 3359055))) (node (node (node (lf 110511187370119) (lf 109962102767688) (lf 110511187370119) (lf 110511187370119)) (node (lf 1378164161762451490) (lf 113263388508236) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 696403) (lf 950373882933149752) (lf 696403) (lf 696403)) (lf 132507057660081)) (node (node (lf 1243039678052057092) (lf 927847087293972544) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 136902151184537) (lf 8855446074954330406990) (lf 136902151184537) (lf 136902151184537)) (node (lf 2056347) (lf 6789149491433807593480) (lf 2056347) (lf 2056347)) (lf 1121531563521933528)) (node (node (lf 34636696870935) (lf 12886147136) (lf 34636696870935) (lf 34636696870935)) (node (lf 125907840344261) (lf 1004392886386851854) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676901) (lf 91270471270436) (lf 15906676901) (lf 15906676901)) (lf 3293461)) (node (node (lf 1342130965958639626) (lf 12215222326) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 100344827939109294114947084) (lf 1099000915631702052) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307900154029) (lf 107764756545596) (lf 130307900154029) (lf 130307900154029)) (lf 3375457)))) (node (node (node (node (lf 1335431) (lf 3244399) (lf 1335431) (lf 1335431)) (node (lf 130303739076749) (lf 1080976072298594380) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929432590) (lf 1098994318696153126) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 62129856897103)) (node (node (lf 1207006482449645572) (lf 1135014319085289502) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16443187365) (lf 138553498501216) (lf 16443187365) (lf 16443187365)) (node (lf 581655) (lf 1044957721847988286) (lf 581655) (lf 581655)) (lf 68727329300565)) (node (node (lf 10671562903) (lf 1080976071694614604) (lf 10671562903) (lf 10671562903)) (node (lf 69823350956063) (lf 1004396184519131144) (lf 69823350956063) (lf 69823350956063)) (node (lf 193520556818512) (lf 6936615359831718608908) (lf 193520556818512) (lf 193520556818512)) (lf 14020088513050675347548)) (node (node (lf 1008911880453079192) (lf 1135019266484961356) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8486430125394151096454) (lf 1004393986301149204) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642313) (lf 8560081975002093977638) (lf 66528037642313) (lf 66528037642313)) (lf 3227955))) (node (node (node (lf 4630814725) (lf 3424633) (lf 4630814725) (lf 4630814725)) (node (lf 16040468623) (lf 7600923349557583544374) (lf 16040468623) (lf 16040468623)) (node (lf 62128917192783) (lf 1004407182319927344) (lf 62128917192783) (lf 62128917192783)) (lf 16175194319)) (node (node (lf 10671480967) (lf 1080971125167358006) (lf 10671480967) (lf 10671480967)) (node (lf 105015777091735) (lf 7822347334334842257472) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023575) (lf 1071984269629177960) (lf 2023575) (lf 2023575)) (lf 16980549845)) (node (node (lf 119307817394313) (lf 1144046259834699888) (lf 119307817394313) (lf 119307817394313)) (node (lf 35738356228145) (lf 1098994316682887176) (lf 35738356228145) (lf 35738356228145)) (node (lf 1876131) (lf 828750302298963988) (lf 1876131) (lf 1876131)) (lf 115457101795695841518534718)) (node (node (lf 15503646887) (lf 1144046256949018736) (lf 15503646887) (lf 15503646887)) (node (lf 128106595131529) (lf 122606687879206) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117024664621465800) (lf 8560090987698906873904) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3178821))) (node (node (node (lf 9597689991) (lf 3441023) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176328683662) (lf 131954281152576) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 123709085573321) (lf 950367285460631602) (lf 123709085573321) (lf 123709085573321)) (lf 13577312605488510992464)) (node (node (lf 1225023082331226120) (lf 13826023502) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 66524816023607) (lf 8855446071655795523656) (lf 66524816023607) (lf 66524816023607)) (node (lf 1007691) (lf 78074452492296) (lf 1007691) (lf 1007691)) (lf 17114783927)) (node (node (lf 10805797005) (lf 131952939303024) (lf 10805797005) (lf 10805797005)) (node (lf 565315) (lf 950367282910494732) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 13154648132) (lf 7852630117) (lf 7852630117)) (lf 3350935)) (node (node (lf 3825508361) (lf 7379562407478526738462) (lf 3825508361) (lf 3825508361)) (node (lf 15772278987) (lf 1004403882979688484) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930667) (lf 114361155321906) (lf 68727060930667) (lf 68727060930667)) (lf 3490127))) (node (node (node (lf 109960357789828) (lf 116561320018004) (lf 109960357789828) (lf 109960357789828)) (node (lf 16308953267) (lf 136353133035596) (lf 16308953267) (lf 16308953267)) (node (lf 1990867) (lf 1071972722139840568) (lf 1990867) (lf 1990867)) (lf 8892402629997261095088)) (node (node (lf 1220755) (lf 1008911880586788928) (lf 1220755) (lf 1220755)) (node (lf 173731159212093) (lf 9298239993616737894484) (lf 173731159212093) (lf 173731159212093)) (node (lf 8389402717) (lf 8560054936911655288840) (lf 8389402717) (lf 8389402717)) (lf 1121531562716496056)) (node (node (lf 10551960982613777399822) (lf 14228324436) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125908377247941) (lf 1004399483456716814) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 7231916400593078714404) (lf 1892455) (lf 1892455)) (lf 3473695)) (node (node (lf 1053936882281627786) (lf 12886310976) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 112713566560397) (lf 950356289538883622) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091597) (lf 130854501072956) (lf 139104396091597) (lf 139104396091597)) (lf 3490145)))) (node (node (node (node (lf 1335443) (lf 3408241) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486540) (lf 1117024660526923888) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092566125297862) (lf 1004399485335765034) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 110621361578709332567834702)) (node (node (lf 13758472325) (lf 1409059) (lf 13758472325) (lf 13758472325)) (node (lf 16443023509) (lf 139654083887216) (lf 16443023509) (lf 16443023509)) (node (lf 1827033) (lf 14966833214) (lf 1827033) (lf 1827033)) (lf 13724936103172250566740)) (node (node (lf 12282159251) (lf 1080980471888609364) (lf 12282159251) (lf 12282159251)) (node (lf 140200686117047) (lf 950360685572194312) (lf 140200686117047) (lf 140200686117047)) (node (lf 123709958062240) (lf 103363488743436) (lf 123709958062240) (lf 123709958062240)) (lf 14020088509751603462204)) (node (node (lf 417827) (lf 1135020365996589134) (lf 417827) (lf 417827)) (node (lf 57729259970569) (lf 1004403881905946644) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487820872) (lf 8560090982201348735014) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3178813))) (node (node (node (lf 13221568645) (lf 3539321) (lf 13221568645) (lf 13221568645)) (node (lf 12819193999) (lf 7822347328837284118582) (lf 12819193999) (lf 12819193999)) (node (lf 62127843418185) (lf 1044957720908464176) (lf 62127843418185) (lf 62127843418185)) (lf 17114718439)) (node (node (lf 927828394254614662) (lf 12886237248) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015642841255) (lf 9298113881832055013440) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885013) (lf 1099008065611399276) (lf 16711885013) (lf 16711885013)) (lf 8523817079)) (node (node (lf 7969822190145161576596) (lf 900806797093830686) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1441187619047669808) (lf 14966390792) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892515) (lf 103364025614356) (lf 1892515) (lf 1892515)) (lf 1148555359906676926)) (node (node (lf 3825524773) (lf 7084369466302363254814) (lf 3825524773) (lf 3825524773)) (node (lf 128107668906121) (lf 116010826072120) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315742763) (lf 9002839867066505691184) (lf 7315742763) (lf 7315742763)) (lf 3342661))) (node (node (node (lf 10134610055) (lf 107212988153886) (lf 10134610055) (lf 10134610055)) (node (lf 925745) (lf 112163608428616) (lf 925745) (lf 925745)) (node (lf 132505178579145) (lf 1098994319501459506) (lf 132505178579145) (lf 132505178579145)) (lf 132507192107241)) (node (node (lf 3422773267) (lf 16107724912) (lf 3422773267) (lf 3422773267)) (node (lf 12416639129) (lf 8265069198701746569292) (lf 12416639129) (lf 12416639129)) (node (lf 1827019) (lf 6125057697579801018376) (lf 1827019) (lf 1827019)) (lf 66528306077753)) (node (node (lf 12684894349) (lf 900819991233364022) (lf 12684894349) (lf 12684894349)) (node (lf 1613893) (lf 1062965519932293132) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 1062977066146562152) (lf 7852564517) (lf 7852564517)) (lf 3293453)) (node (node (lf 7046897713) (lf 8265006123018195828766) (lf 7046897713) (lf 7046897713)) (node (lf 59928551710789) (lf 1004407181514620964) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788193594314408036) (lf 107764488110136) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3473749))) (node (node (node (lf 1138699) (lf 139651064201342) (lf 1138699) (lf 1138699)) (node (lf 12416606357) (lf 123159127523406) (lf 12416606357) (lf 12416606357)) (node (lf 12544308438262509879364) (lf 14161477688) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 7852679219)) (node (node (lf 10268876933) (lf 1135014321366990912) (lf 10268876933) (lf 10268876933)) (node (lf 1581245) (lf 9298240000213807661152) (lf 1581245) (lf 1581245)) (node (lf 794719) (lf 8560081958509419560968) (lf 794719) (lf 794719)) (lf 8389615731)) (node (node (lf 8191210140627843104918) (lf 16912679036) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412634141899923931268) (lf 950362884998135822) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 7674647265562168016932) (lf 16040927463) (lf 16040927463)) (lf 3227941)) (node (node (lf 103915460059301) (lf 14228488276) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323533) (lf 1004403883113906214) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590573) (lf 127556100358206) (lf 139104127590573) (lf 139104127590573)) (lf 3195235))))))
set_option maxRecDepth 524288 in
private def p28210 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15cc15042c9909220d2163c2c7096e0b2279bcf370dc105160a281749ee71b5c7a44f7181fa046c260813e9e93142c7a44f6f88de1a542414f6d8d6e12327b5c4c71ed3046c16f8f349d8305d4760833e9ecf3afc19e4f658c8e1c5a7b1ce4910693d8635f8edc9da713fc27b8ed29cd311cc7344f5f81b20964191834a9ebb11bc1b0847e8f3b214c3ce4f5b8c763d5a7accef510651f9642987e509353d5e36886d50a993d5626d8ee89ea711cc07e84c109193d4628384630986146a3d9c7b50f653d3e07d8f4d861a05927a5c8590fab20943ea4f498e0e1cf27a3c6b70e493d16174813a9e870c0417483549e831cc477b85149e7f165c37245118892144279ec5850b653c562398f149e7702240114f398e121c9279bc49507493cd607d813e9e671bf47744f3188c2146a6aac3611aa93cbe22585128ef71ed43bd4f2d89de1c92795c5d91c293ca636686c90a993b664298ed89d873b0c0ba47f79092211c38e47738f521ec442987f90ee61fdc0ba84d30a293afe75f88509e4f1a643d0882b906220aa792c633083d0c9628583251c413c0e78187729e471c3c386854c9e4311dc38686889e3f0e1425c4f1d88e61232244c36d09113c6e23984889e330c343924f178ff21fda78ac0fd09193c4e17086f29e23142c196807d8c6a1d0203dc07b001601f2787c50b065a1cf2767c5a71d9d1be62bf85630df13c3631d863f0a993c2e35286b10a993c2631a873a8d431b2c28586a10d561c1c39d8f078c4e18b42a64f05899a04fa780c5031e013c0e42987ee9db3140c76c4f018a2a1fbc4298ed98ee6214476c4eff899a3b3277ec7f70ff21ec276dc4c90b5a1bda3edcedb0fb53bee08a81190045147e28384c50a3d3be637e8e231dd23bde3f78ef590a62142779c5f70e4d3bc628186c7062a1cc2777c7ef1c453bb607d81649dd703f40b24ee98a061b1c18c87308a3f064c28f4ed18a0a13dc7688eba9dcf03e407980229dcb141c28f4ee39092211a3e0c7db10921f023eec8390fb93b8623784831dbf392c7114edd8a061bf475d8731108e3b6e42488549db305d424c87309daf045c09f4ed58afe1cea769c71b1da31454722ce45108d3b3e365850b0b42153438786270e753b3608d813e9d9702ac06b4ec98d421aac2a647798ff21de2763c6e31d8b1fdc3fc883c9d870cec760c7731d7f214c3d44ebd82361b5c1654ebb8dfa1c6a306c5070c193ae625e848a9d6f0db42454eb58b1a162c25c4067834616340334eb383e61532758c7950ef93abe2b185b09d5b158c3044eab8082008a74cc5cb0116081c0fb4687899212e2162c1a70d0e0b1474c81ba9d5312dc0a04ea7899a1b2c37a4ea58b8607aa751c05f0971146625084a30a311e8e40c87a283d702140f54ea18eda20643c0436b86ae0f9c1b54e9f833207a274ec7890ef91ef63f687bc835706640d543f987f213c21fbc3f709e1178e2df85e29d370d5c23e83689d33005413c477f8b86385a3a5c74b0efd3a5e25e84b89d2b15942d946f98cbe16ca033c06703751bc637884a30df1201e41888069d27067419a8e7883cf06740f34e9190a620ca3a2c74500113a3e0cd82af04dd1d1e3a380089d1b1dac41887a09d170d742784e89906220321c1c35908020e0a743c3570aba11f41b5482f8ed620c43ae479590821e5234ec69d01de1d4c4174e858f2e20c43c6474b8e961e8417a4e7780c612e2416c359070520463dd881910591d3e73b82f681db03743dd874f0eda03b20f6c5bf033a07b23abc757102107b604183e71cb607b23c3c74b0f0d3a0e3c988058a5a1d5c40241e98b7e07a2740c6051cff171c2e484f08f17210c3c54e7d81ba09b273dc79f05e91e663a787989cf3020c17a81e71cef1e243cf41b1834206c273ac7890eb539ce1ac804b0aea0dfa3b7c359009615d41c047538ea61dba3c4c8410f1139c61ea84069cdf39340b44e6d8bc639ae04b880f0ebf1fb43af4e69897a1232733c75d1ccb20c43dc4e638106025a730c1a1009615d40d84e5f90621dfa72ec55b006606aa400c74b100214b272dc5e11cb31e24420880a8c1b12ec28e460b8c1614c43064ad390a61dca566ce59159a2b442178ad2959b111c21d8acc92bb0b644ae4de19bc237c41998dfc9cb31134220843515c1283e2cd8a0e9caf0c240d681050551395634285650d75394e35f86e51ca30cfc3e2c83710721eb228cc5070a321cec275841e8b7320943e245b78b7214bc2db4ce5839206f46724e3b8a0e131428f417d829a05f2717c5091c752d561da83a909712d4e5a98b550971173e2e68642879738bc0c2815582aa008a1e2c3cb09420f122e6c5cf0b9a13c2727c4cb028139360a781510045392e3f88e4990921f6a723c155011d391642487f09c870f3c1f547d787b2109a3acc7590fad39061968a908927126424987309c7f14241c783d308a2108271ec50708ae38ee1c784249c730e3c2838457084138de283845d0a3538d61e984029c6733ac67d81cd19fd050e2668142828b1cc43bc87f910b504ee0a284a5027538c62df85de9c5f04740a981849c5b15942d74e2b8bd638a62fe854c9c4f17b42ff854c9c4b0c4c70f4e2389fe13cc28a4e21829a05fa70fc11302e9387627a844507d5386e27f844f0a2d386627a84ff088a1442044c089011a13c270bc19d03d1) (q (ReplayFast.packedGroup 6 0x410e7e184f09f331a2c7cc50418dfa1cba81fc4990dc540f601f8039081540ee36982770d113d5626b872e9c3f2b4c77a8f551c3d40e625d8f6ca06f1c1c81ac6d706521cf2819c4bb0a3540c62a6902f87ae18a420f502d8dfa407635f872e9c5b00ec03a453b8aca38b429d86ba9fff190421147c1874e1f0423f411f823e3ffa80bc09b20393ba618c90171dd140ae7ab873aa053175432c50278d7e140a812c38f0841408e25e8f6ca0430c34394501f86c2404a80ec3d50809406e35f8f40a0330e1c2094831807e0df2092c1251061405e42d877902f14056262851aa02713cc34a8e231c97392c23f501195a605e2807c7cd0fbd40362408e490fe2144a3acc759104d402e08e8022a0131afc803c6fd0a0540162ec8658a00701ac1d150018b221bd27ffc27501c93ff62b8837e9ec73d8c23f4ffb87a6107a7fcc4d908253fde27986951feb144c72584829fc304740724fcd891e39cc1544f2f8e0e1cfa758c7510fd109c675882709e4b3cbc3704e798ffa39e4792835f0d16123a797c49507413c962cb86e69dc32b4c73ec7ef0a2d39e63e187fd0b2e0e8424a86e49cbb1c1c39d4ce5879e10424aec3111e81214e2b3837a90930e3c1e048438d161c5a420c03b007e122a41cc125106f017425c4831823e008a414cf930f9114062808fe0904b13347e64765886a1d923b9c4ff0ee5206e0ce8e78879714341e5481989e63b82409c4591e49200e27f8f2e83d7066c0f5436b8ab20daa3ffc2db12b91fe60e38ce48e63067c73e41e9833a07a20ccc1991cb905de28281768a2f13fc28b4271833e09c2137c19f04dd09ce0cf827284db067c13641b3833606ca0f7c19d03dd0d9e1ab836686d30d5c1b444138a02104a241c46f090511fe237847e8a07140c398417b8a0a05ea0b9c50502e505e628281788e67140c399472f8a061cba39bc5030e6d10662808418882f140420b44118a02104220ac50108291f1e3fc87c68e9320c43a4476b90621daa3f3c8430fcd1d1e42187468f9b20943e6449b9072126a3fec839106d1d5642487548f9721243e544dd90a613723d3c7a710351efe3d387be8edb20643b6452d908214b23a2c8410e891fae42088128d0320a4340452d8ffa14b23f4c8030a591f9e3ff852c89bb1fa426e47558fd6137224dc7e7093500263aa80088e9b1d3400447498e920022288c4ff0a213fce08981758a0a05d2289c4ff0a25122625e84889fe305340c38fb9822e05fa39ac5030e6938962828e249dab142c76a4f89899a3ee27b5c7071f113bfe0c88f6a864b06241924eb985ce3bfa2c5c4731d710b162c582c49d0f00d47434ea5833a3a920bec50d02f91f5e28487d686f70d641bd438186b20e02344c4770d11039623c80e48377068c0dd45218a0e148228dc5070a35123e239848e891711cc24543db86ba0f6a1bec35906f90dfe1ac837e8843142421045238a0e148a1cbc35b072d07de0d281f688471424211441f8a12107a212c5090849109e28484268e87142c3a1473b8a161cea39fc50b0e7d09e60d38278830714340c14e218a1a38820bfc50d02fd060628681808e7b142c39e47418a161d0228ec4c30a393fbe3838f7e9ee70c7c7b94f218da23c8274cc1a51d3138de2618e369fdb008c773811502793ec62208fb09fd700fc2024fe9812203627f3c123064e0616286818480fb142c188807c891b12fc239810909193f961c884b89fc70d841d14e0d888617647064fe182e61364209448d8d6612327efc3d3080d3e0e357830d1f061c947ea8fc29fbb00e40394fdb8aca1aec7ecc53b0b613b5636a8ed49faf3f542f287269edb11cc0848f6c8bcb17947ab4fd58be21ad43954fd38a120e3c25c4e89875e12e228ec50708ba14723dcce890f711f863f0884e9e63141c7984fd18ad216ca7e7c11b02813f3636582ed0de61bdc3528ece9f9717646fa451589fe14527e4c2d90d821b8a7e3c2df1ee1208e28587ad0f5e20e4412883710461b9432d86bd0c1e1cea7e2c4311f4d3a4635786f28f9f3a443e74fc38e161c242a64fc189de1ca23e1c8390f853efe3838f089f7b1c1c1968f8890a3214c28188510e613c262858f088f2f20c43cb4fbb9d8a1b92789c6cf0d5e3c4a7dcc6cf05ce1bda7dbc6af05da1bc27dac47909711d9603687649f670b6436086e49f5f14347d74fb18b3a01b41b083a69f3b13047ce4faf865a05fa7d6c0d503ba034a240c46f09013eae0368d009d8314147604fa98b8a3d5a7c6c2db067d1d967c680d70f8620e43b24a0d8b3216745064fa7870e0e927bec4bf1ef93e9616a8fa384ba0cfa7d0c6f70b0612e27cfc6cb0de51fb61b083a08ea300243f687509f3b1adc78a4f9b8ac6153270fc5050632387a7ccc46f01ce120a792c38f1e493e5e25a813c8fc31fe43f04f958b6e35823dac0d90ecf1ed43b34f9390a61f3a7c8c03b00e5254603689509f1f3bd440e4f898a163e227bec4731ef9122623984889d6f11cc75b4f8d8b3a01b41c3843507493e2e3d983409f1318d439f4f87904a208a7c2c4a5096e1bca7c1c6cd0b421bba7c0c6b50e513dfe28586cb0e793df6356848c9c67365c0f18e329d87186432d4e2f88b238ba75ec5051d85211e16f8ebc85930b2442341458a0605127bdcf630dc53de6133834c9eef027c0b44f4189fe13dc37e8f409eeb) (ReplayFast.packedGroup 6 0x1c1c39f8001116e171445686631e921b5436889090c121ad43924d67914e22a47ab4d1b8cbe3aba484c8a1114a38a245bc30711671c1c39348ad869a0ba44a747819252165c48442f7807a000e2b781b080030c1c7a486d50da21af43838fef1ee61c9c39286030bf21adc45c8eaf000206940fe8e2706a20d34169800305ee0ac43c081c3039235d23c0cdc5037a361a17bc8b3115a13e445b81931169000e7b98f490da21b5418387070e4e46147f785f91d5e1c9445c85ff0c061adc39f85c522ea20b43898331000636ac6d28d6d006e15848c082f680071c1c18387250e4e00040fe834d05323d2436a86d1040e3dcc8c288b90e260cc46b780030f021e8c17d8da6800715540d58033005e075468d40019ee63d2436886d5060e1c1c39391851fde17e47578725117217fc30186b70e7e17148ba882d0e260cc400080031b26363c6b391831b21000e39391891b6500061838f731e921b4436a87070e4e46147f785f91d5e1c9445c85ff0c061adc39f85c522ea20b43898331000646240008deb1b0d00063898dfb000236248c34dfba31237b2001c0031b4e35bc000c5550001000e6d58da5000635b26f5cdeb1bf6000e2b0800185ee000c3d0879f1cbe1e240d5800103dd46261589187914e22a47135185834606ec00c8e26800714a429282f70f42397c3cb81ab000609ca8c1c2f70aaa00dc8c0c7a11cbe06aa45cc20d052e0d3245bc8b722ee22e28bfc7670ff545f616c9176a2f7114c28d4195832a3b92840c0c3019e42040b95179a2261b926c4cd89056235ba6b4c1cf1ad145de2cc8fbb0a2945d600780111ead45ce25d8ee4a2e3160436d516f888a113c4ca411d864204728b6c41522d7133c289411d83120c1c1a840b3896a047409080b3084145a627a84430a2502e605c80b38166008a8b3c67b083a19d28b2c0470096122a886c1130d820c6488690efa1de14528b1cf570a9a18fc39d516188be17dc33d515f8852145a159c19b033e0aca3bacf870cb113563bb87d50eea1414055838709361354209515d89ae10428adc35f074d3d663718f590e5d456631a87410e7e128c36a848b1e3a15c4791515787b2008a75bc4bd1d6d45562e483da81cb03940115153808201142454183829a059a0aad14b030606040908154a2a33d5c3a0514f9e463d6e39e8f5b0e7d437625284b5078d3fce86e8ff2a293113c4bd4fe1831245220a9c1531fc1453637182c90e3d452e08e8e20a2930c1c8a3c14d02c9451676385149c53171471451438c061c9a8a0c41d08d110ae215913f879e105289ec5f90e4d44ee275873ea017048480551398642060a7bdc6951ef544de17985d50e39355e1b08d569ef73dec23f513586461d02899c32306a144c6360910aa25f1b0435f8a4aa25b1294772512b81c2049a894c5f90435449e2688514a24b1cd477bcef70a25448e2c185810971447e88f8420a24313cc241511f8496107a88ec4510809446e2fb85f9014544068808512a2331afc885511799861c546654ebb86c212023f0c7e11d75445637191139d8a144a830c69520c1403e1b0900ea22302140f3510f88b61482886c4d309a20512885c69509f64182884c4610a41441e2618ee48e371c6c1798164a20b113c289458b8626044c3b9833a820f0dd4083858aa2070b943678edaa20321443f750ff8bee100a87ec6950dc543ee26485ad078143e6006807480131efc00450f7817a109a296c52d0f6d43d636b90e8a1e70b7487250f19c4643be70f87eea1db11542114fdd80b63f72875c5730d7543a631a8740a1cf01b406b50e584ce42e2871c2ff069943862798512a1bf18cc20f50dd9e06388a86dc3230c821d0286cc6f70e7a1d0435890d78afe3c8a86ac4b70309434e0da8022a1a315fc2b2854ca187430c01150cf8d7e1b8a7d4d0cd060e1c1c393856b1e923ea439f50cd8e0e0c1c39250cb8b8a1532864c3230e79431e3f487bd06cd431600690c3813639ba860c5990dcd42fe3208742a0db02ac8368414a17b02ac06950bb9cca0d9a85cc31d069918f60d587bf0f0918e631e86390a9942de2b6837ea16b212c38b50b381564062807c4f91c86403c23f5075a0ea05ca858c57106f542be78b8514a15b046403b50ab852605aa854c7fd0dc5429e82d8168a14b0e3c20f50a39e3a122c345835f1e49428626b83ee8be31ff43e18f248bcb17c42f2509f894612dc09e509d808a0df284dc4b7027d42662768406a12f13cc21e8361201942561c0856d080d424e0c29091816202dc011508f9e9a42361868fc0a11716747d950899c9a0592843c387208d38d622a8e348d431a84391508580da167479b50838d961bda840cf030a2541fe383907d8d961cea83dc4a1096a050283cc575105939c62fb845f013639c272ac2a11caa0aa283bc7d50fe941d624b8412a0e710ac6724fed82323fb2838c61920df105c20a849720db13640b9506b9dea3e4c37e86190e5e125420b50698c1e1d0a764c63f0c763b22833c5c50c1141962598426a0c70cac0bf50619ef6120a82fc7510b261fa282ec60f0e5d416e022837ea0b31f8438b5057817205f2812c4592049415623184c30a45414e0a68123064e05fa828c3ef09ae1c5a827c29905260592826c6d706561d0a787c7071e1d412e35786f0a093015c03a504781561402822c7d50eed))) (q (q (ReplayFast.packedGroup 6 0x3abc4be4bad9902077c65e4b9f83ba2cfa5cbcc81038a30725b9c50b0a1a28c4552831913a52ade61a8c6703be07740e28c89164a46b460149db861242e406f49d989c2137c31585d293af1c543a7c74f03d1037e5e68bc50a16143406f89d713b230da4ebc0df178a1384257850b0a1a275c0d191a105be0bb409a832f23522ca42c281d303762f7c00c8061035e09f414b85b10d1215340f9862b04a5275e06f8bc50a1614344eb89d9a3760cba4ebcc05038e2ca409a91a081bf46841848f59178a2e7c55b84b1093e037c6ea850d0a12276c28389df110e221418484e3093e04c408f918d007233ac21c8b73143e2764037848b08ca275c6514ab78a1614341978b97186d037e5e28b9f0a16143406f8ab7065e2e5e63481c503ba46ba55bc4af09622e5c0d38275156e31a416781d103ba06d45ef8b29035a4654145828916e635d447a8c9d174a11f464a4b978962127c6ea84b1095e0b340da81a30612138c09882a1023e06b44618b738612008c04c918c956f0c24258849f057e2f448ca828b051230640a08b971aea2eb423e8ab716e637148c64bad98da07146044ab78a1202ac55b4b7396e607145be40df86122f145cf85090a1612c4286849f186a30dc19780df057e46c48ca828b0512312c0a08b9b1aea30ec23e8ab7231a37140558b7681bf14342858c37065e0aac257850709620b348c08c2d0472091c5bb8c1f188e2f04752878d14aa29743cb84f70dfa09b406f8f00973f142c2868b9f186e30c461f832f039a078c1558bf91636091411c8247057e04c45bb8c1f188e30b46078b9a973f142c28691a302622ef419782ab17fe091411c8247057e31e45cf81df18b630945d68c0f170d2e7e5cf8b7d1842314c607c0dd1d4a3a141364bff981e2ffc0e48c72981f07140ef8c0e977b31a40ef8c96976f2edc5de41b98a7a06e401151bf80b601ca8c5c5850375434e256849f0b0a19ac1e185b49eb3462c6494da583aa32225e2d18f061236947ac82df062246845e24da5a31e0c4418484e3095e12c446190d3059e0b2c0d181b504ea36948df8169013a46f28dfc289020a056c01181f10431369618484e31b4a059c08291bd8132008a869c30909c612bc25891bb1b4a059c13f810501ee026416881a321a546ee16f91a0a37307c486949dd89c21c924ebc9dd06c2275a8c7c50b0a1a463c8dc917514b946e68c78a20a36f12bc25882d104f60b3a8dac78d0afa014e0298787036546ce752878d1cbe066274ecea51d3a06aa8d8cbd118622f4c0df8bf897a346c45e881d117fd46c60e281bd17ad07b62ac81eca35f301459491ad8b0a016c0dd4cb78b7e07ba138c67f01ba09c40d54b97973e07145cb4c79996e077c63c51ab83c22c428d3ce591d4931f661b834517792f063a78ea4976f2edc0e28bc0983331f40e28c18a347469c8d18b2ea3532ca40f08c96a34f07840ee8c72962b2c540de81c716212c5658a81d317a146962de85e0a347077c0f08b20a343141c2868196a33f2f6c61a81bd180546766098715183132ee65a87151975445e88b8c92a337466c8ce8bd103aa303a8cec1c9037a2f928cdcbd3187e070c5fc5199868a2f328cbc4e3021205a28cac49f05120a2c78e519381862dba7accf59186a0ccc618518f8a1a463c8c8c317062a26f28c7c50b1466142c286831313a94636271918902d1462e6408339189d4626283850d230f03ec0cb4bc5978a2ef419a8bc6a30b00642a651838dfa3c028c0c4af0a1612c4286832f048a0b328bac319138542f6197822d05993ea6156826e9ee702140f74dc58a1214346e24f59866a0cdc6334f498b8607ba5c0cb81046608b45b94b81970208bc6024f0380b6008a770c57f0a12142c2e2865f0c853abe07d818f1b4938b62f7854c9c530e642324dfb8e260bea6f5c29502d1375607d81409b8b021c6d54db38872145a6d5c057017d3696271830902c9366e6cd8c73186207545eb4d9f898e3b926cec4cd0ded366e6cd8c3f03b22f4a6cdc1d103be2f926c9c2a3090e0a826c8c18f02d5363e05584391dc205da6c4c3870862104a6c3c5c50c0904a602c81291c59360625f86ad1e3518be3178393083d35fe30784269aeb0edc2b3803f070135ce21790bc9ad7158c2b586ee9ad310c42894ced892e144c781817499d702840b445f18b2e17c2208c4370c323bdc39784950a2641dc2084acd8cfe3a3a50fc03f0ace0edc1bf48b98d7e3d62000c307000222ca45bc279054d228607e848a8003000450f88a11f521c1c2a18535060e1cfc174834d0cc6098c3044001943e1c1c183872511423ea47a4802100021b5436884b309463fbc7b98279116e3dac39f85430a6a006430488b90376346c1ac8011003201cc1e3846d0c822b346ce8d7f0386375250fc603143d1dd63ba851699bf3e1c3fa47758eea1fd250fc8a1114a3ea245bc1931dc922861838f490daa1c1c39f8fef1142346c39348a18002287c45081a10346069c0ea81c91ad5228600081a7034222dc6b98263114122de50f800f0346069c00b81c3116e076403982e91b35287e0d381a1034636046cf88a1037a098c6db4a0f8ada15c43954a0d941a07540e481e119bd283650681db038633aa506cd6919c524265068a0f143d22de45b81db038633b245bcd9f0382340a456c2a901c7038c13c4001860e) (ReplayFast.packedGroup 6 0x7046cb4b3386b20d6c87d4b2f899a3c4a594c4cd08ea0d6c3678b25823612e2590c0ab1a4d2c6e35784cd05da3e7a58bc8ed06c223d258acd870c0a171c39d4b1189f641642414ab7888e4012424c4591091276e7f48e6e890f121c1c0474f898a1b2c86c8f9e8e331c64268871e8e971a544ff420781c60a8a0b0c18f129d037e06f874f02c21d3c103824d13b60b743a7874b189d276e126874f1642366a3c3c01301450e0e022856d070518c6318862b0a991dae1748f348e9f0934133874f01be14242858a03141227f40558619171e08dc663474f81be14344dc44df80d60362126c00501be27da0d9c5d30a99058660e8c4f037a071c0e48bf3167e277465e40058a1a142c1988161065e001416f83310a0e14340cb8bcc800b2f340028f590a1a0cc40b085070962127c11681972312050406f81b313ba2c420d9cc81183a073465e4161962a327a001c0430005001600281b309be058412644df81be253a257c569057f010c0d8424d8962127c0af813e8367037c55b833101be142c28681b3065e0b7c4a741b3800a057c5e340058e9e093458a800516d62f1c1198245176d001658a874f049a0cc425684af0962127c15f84df231208cc1148237170231a45a98ba51846326c2be802d0106170c0f7878d0f0e1dac074800505aa06ca26fc24d171d0afe26f8b150e9e093419880df057e2df45bb8b1713b627740e88b6e962f2ddc5be81df170d0afe64f83310a1614341979181057e0a0c8d84b1581be2ade285850d14120c5c4dc481b8cfe09ca126c24d0e9f2f3440d828f0e9d206e2718169052a1d3e5f98b65005e0cc48c6829104f60a4c5da8c630e9e332a34cc699035509365e68331231a09341988ab7103608b4588cc8117e606fc60e481b8506206a55bc3310a0e143455b8197049a2c548d88b11235a091c11c815d057e096c5a48c2d1736311c60f802d01ba3a94074876b0f192c5606f84b1093e0a6c4ee8140956f2eb462749dd8ad227624edc4b1093e46840ae814093b300f40d8481b895e142c258850d2179137e198918c849b093464f8c4f066e3202126c331231a46240528c9f0662037c25784b1231e46dc165822504620a0c5f98c8103b232f412684de8e9f157c0d580dd0cfe1a663be879504e51a26338826a8cfb0a3c165424d8cda09aa06fc0df049a08d4113823304c60c245e6918d2312082c10984df998630a45c78cc717e646cc5da424d993e12c4257824d01be098c184918f059e068c0da82cb04ea2f348c6809d0132008c4618c810666324a126cbcd01be098c283850d032e0b7c8c78c9e81bf137c12680df052e081e6278b3f03a62fca06fcc4f049a037c26f82eb05ba0c24103867d04462c5434c85850ac616c40dd90d30bf6002c8cb882c8cfb138c10383091bd6137a13fc1f303e206e44ee42078cfa093406f84df05ba0c24198827f040e06840d7827d0402206c0f08689038e300c5fa8c13233a1d3a344c4af09c21a2406f84df05d60b7418489db191216140dd85b1003227642a649db8612445c4ed49dda30a06ea4edc67d01be27744ed8cc293bb037c26f82dd16e6308c1a28bb893b70cc43a749d78f3e1e240f4481b964a2ce458b89d71665081e58a821b0472081c0e98b2516522ce45eb8b32840f2f6c1038bde84ff093406f84df05d60b7427084af093e085c58a81a30d3216142b181bb0b62002c00c90d30bd217ec2a6882d0d1209fc78e46998d322cbc0e98be48d3307548d5467d86122772126c24d189d15560f88022849b155406f84df05ba0c2412691ad0cfa445c3a5919917fd19f606f84df05ba155427083090e4a2dcc5e68345193d093612684df2332037a126c6990aaa037c26f82e90cfa07244ed824d17be206c60249db81be137c174830917b6300c40dc1ad237d093634c855501be137c16e830910363714103824d04a6016c415c5890375081e2708201040e2fbc3948bd717d1206e2aa86990cfa072440d882b23362d0411d91929057137c27183091bd5206e06f84df05d20c2410c81ad237e2d147498bf48cfb037c26f82dd06122f946448c971036080c10b867c9037138465d872916e51a6606f84df05ba1a622aac0df09be0b7418482970aaa30d48cf8bdb235a36922aac4df052e037c16e85550e972fcc34cc1bd03aa30748d68cbc8aab137c14c8281052e037c17482dd066230b45cd8c7d0aaa46b45fc82b112b515565e98033187e15543a581aa89bf12bc24f89db09be1bda33ecb5d1849137e5e081a101be12bc24f89db09c2137c604831d172e161411c82470376006433e82170ba63c2c379467d8cfa2e5c06f8c09063a16140dd805b04720c2455b83310d322e7c40d8c208d332d3c0ee8b088cfb2e5c06f8c09063a16140dd805b00320914123823906122adc5e081af0342276c58d8c1f188e2ddc752878d105619f410b80c1169119f636e84e109be310c2e98f0b0a9a312c33e87150aae1a625cbcb97189d302606f830906992ffe1018ee1049d2f5e38a8b7297a325dc49d8ef9130110461e786fd08212f0606f830917812c862c28b20978b04c47c84bc19b3646c42c28b111643016c85c81ba96232c845888bd303ae2c6a588c1dd03a22c42590cc3117ae074c59049db93b632025dec3bd00ed2d767498b5c93b7276c5de82d901be3abc4ad4bbd81be)) (q (ReplayFast.packedGroup 6 0x32f60c99172971f1bf454f42c185860b0425c4b3b8dae1d0250ccb8f20112846109860a92c715ac2b6848e8a8314cc2a086048eab098c1a5417b866205b432282f503264154887917305fe05940a38ee905a601ec4b18a1104d20d44188832309fa14140bd8695135226644c48f330dfa0f3c036885516761d520bdc1130d8213f43718833106a2b4c724817b01563a5a508c33102da191417a819320aa45cc77284a305fe05942778ee905a6258c8648a110d2a2552508c6c10dc620cc41d8ef50b723ccc5088fb11431258e198816d0c8a0bd40c990550a4245cc17f816b1dd20b740488429221e32f44b2895f201e258a774c26706a93a5e4cc8f5d130d0bd649d825584aa0bd44bc8ee909ea3a5a774c0e7021225dc2228ff685eb256c171825505ea3ba2164c2c90dc5022e04580a285eb0bd416e90e5060e25fa17ac1091a7a0bd44c04f018baa087a774c2e305fe43cc5154ee1a0121f6c7b74edd8ad61aea76bc395084d0d161a28d5084ab09544bc4eb9860e43ca757c59d14c93aae284838f178d30d62ce84f91869377e05d802284ab09541718eab1bbe24ea749c53304f1377e6ef84f51d5d377e27a84450a26377c749868b219a25fa749c86b10ce3a4c19191589d57095449d84f51d563a5e74b868b12fe4334757d0ef13013aae74b868b0d2a39a44bb4e9789ea14546efcddf0fe53a4e4bb901f12e10bd617a89768e7f1cfc874425584aa0b8a746c7fd0f864212729c5e90a99047e0a7811e9c430c8c8744dd58d1637a212acdd512b5094e12a91b904a537564a7831d04d20b748714d3d863e43d217ac69505e930fe1338350948f0c8c1a749ed88b230fa171c2e312f6295c4f5c0fb030e045c0be82ff05d2392c6c88bc100ae00e44f2c4cb00ed270635f8a4681c305347108181010e038227fd1bd13ed0bd637e84f509fe14548098ed30fe20d9472483df1ede052417a8e8d01d10b8e1718a568f6b0c244fb42e39a7a13f44bd818f0f6a27b47298dd513820b8c7b889eb0d2a37a44f28e8589963da2729c83d1e2e3862725c18f01f63d126eac8931122063c1ee80fb05fe0ba46c8813b0072311c4f58d558d2a3f22579c4cb15e51ed60c783dd01f60bfc6c887b51f8e3da4265909d1aa92c061b08e0495e700e4521c2cf1247016c03b47b585fe03ec6c8818f05d204ec01c83dd1baa0d5412c87b5124a248c5218b01188e3ccc57988571bd71a546efc7fd1f911ed607d813b00d6024427e85150ff611143da4dd59bbe2a4a623c0fb1ba90f7e7718e4909fa1a5423f83df188d37a621e83611c96144a6efc2ff01f636440c782e9027601ac04884fd0a2a1fec3b384451ebd37562608c4f1dd630c47264dc58d7e45126d2c6410e8613ac211c423084e0e3c2364d9b84c60d326cbc1b70a99361e0db8f229af335e478e43df87be1c5a6bcc4bd1f9934f654e8d3d12f535b60d082a09aab11b46b68af315ae11046aa4d6d9516299c21e8d549acf1a2c7a94d3d87ba349e0c7830701f63d3c1748d9109de054409d80390e4e3d0c10980a29a373254184908899973e1c3d74c89a13a32241be4cc7862628ca661d19113a932f63458695183a259260fc5d909fa20844258ab7183e1c5a65dc3171ca51f9e3f3881499470c2438387271e3217b42ff86a722c5327e26890a090a31afc18b833f1d821ea426d8850993b03543b18c9b95a63bd40bb84db204d325e25d8bb485930b2438b4c95813a0c24644c10502d532060a8809902cd31f61ad8475097131e645084c11ffa3c52639c4a51fd931b6251909a87b305441ec808e98d3069c0d182cc98cf12847cb4c639bd234f423e8dde98b70f241e185671059314e02b803900ed313e07d88a109823c542b8837f1082454c855813a9897053c0d382790a8e39325becb7d16f612e2623c46f09f21d52621d13f0eb2196a61fc637214930ee35f8c378c321cd47a5913e986b0d847b186e6912f0aa4150868504f11f5e05a87d6912b225444b802298630464037813c985b3b942518f0e98530c347a680f71d56059a612c6bf062e3b72611c10902c930863458c1c983f1bec8344c1d897630660848f1c824313e475d40e1824203840114c138dae359a607c6c122f930260898ee88373068c0dc4c05862a45d2340c4f31fe911c62388680975b142c5d64c0386022e7a243c571090d2ffe37e8ef097f315fc68d4bf5898a3e7a5f9c12320c5204e285881286d700c41b54bef89e640325f4c4bb09152f960c88d9e832b131c0ca4bdf8c3245743994bdb8dfa0c5c7804425884a108c1ca915697af05340c3816497a7144422487f5179b3e1c32e473f8daa1b447918f070e7d2f1e2398e969783061c76b482990520fa25dcc2a905421a1435d4bb786b22ed6084848a975b11d41ad84cd0d9612e25d2c32300012e7e357872a8e3f13f438b871f09ae0bcc1f78b9b812205aa5cbc0fb1d712e3e42a8ee30e2d2e1e25d8f1a97030bf41aa4b7786b222825b9c71109e12c4634a8b1096df0bbc2668f9e96d7042435b908e967303ec0b54a0d89de1c9a3c0c78112491fe65068b390ff235b40e98cf096cb0d641ad84cb078d2d7613190b896a712640ba4b4f8a1611d41ad8b258dae2c925a4c45506b20d7487f4b45899e1052450c4c111412d06383850b167f0d7423a814d09e12ce65068cff1af2) (ReplayFast.packedGroup 6 0x1bf44e08c251352215442b8e4907be1ff47b7847f0292052c371803501d20f9c1f083390ed23274414c0a90e891f1e3e38a1909fa25dc4ba836120c6322423f47c7905228643e3897a93530c5c80448298a3220a428c869513520c5c804885d213b1ecc64fc2db148f096c19f496981820e8a414c44109fa42744d4896908fe1f7c2dc8fb0903f1f0c1d04541903e25c427e854112f617644144541993e17541ee8c97021239cc2a0894f0612291a64fc4fd1053110464b835f12ea0f3c4149062948f0994111481f92e225bc8508c210f8f098422085d90b2e197441087fd104e1f1c40f8ee30f96207456984fd0e321c5c52386e709b6327c060833302ed42864bd8c210a3211044c0909d862e4024746885693830c5c4e0509b81ce05a283cc0ab01a941a62178412a0c711041e790b29497292c34a8a40a0c302441a5505f8baa1c62828c7cb1dc64142478c76301ad0b2627c85d90d2a418437182c901ce20d40b487cb0122327a2a0c4bb22a61502477c707157623bc4788ee8a0b30d8454750558b2e1972811c6d7065243a2807c0990249403626d81729c7b02943078e3ca00b029406a45198c66116c88785190a353fde2ec87169feb1b5c39d4fed86be0fa27f4c4bb1faf115c28d4fcd8dae3efe19487409f3f1bf452e405580aa05240a5874d8e9a1db40744f978d820b5c3714f918b2a417a522c31706262912774c30d1dd13dc6394903b1c4d3d8e0848e1097730aa42b58bb88fef0cec75e87ab09b61fda783c30914013ba67eb8fbe9d6b13b40b44e938d6a38563538f0c9c231ae478e4de782f629522f2c7071f7e17943914d278e0e44f2644c7d50fbd2dce52a831715310bd61898a2a832b13bc0b4417b82f6065417a4b0189ca109a57ac5d90e3d2b6675a81ba942314d429e85b08d0714bc34146db8a7a151c36d8c7c93cb151c2a1835d16e50d5629a853d0b5d0bd60bd83dd1a4e05ec0c7833107ba1b7417a82ff05d20d545088af504ce0b8c22389e519122b642368b0093cb03ec6c88e4b031e0ba42658f6913c928461ee817b031e0ba407d82ff06aa364417a83311d260b8c50885d91c2a379c34586df0552384472ac20b095d38562ec80fb1b22063c17483550dba385415f8e551e0d3a4e17f817b031e0ba477449e5807227947b1820b057e06c474982a493cb00e400a811513ca04fa7b1cbb91d260a824d3c11b059d0bd60bd818f01fa2ddc26088a107ba269c1ee82f502f5269e0838c3105fe3bac1748fc7188e312c0d08d9285eb063c627417b82f60bd44bc89a70326441c32286dd0b6e3d7e2cc8d609a17012c83c49a78326269c1838ee509860f7474b8d0a9ebb198439d4d0b80f625c40368d0b1eb30d844bb49a7832626d44d39055221e14844c7899f08520f3c055838708261f4c79bc7c31f613a5e507837a9bc70e540114d8b877a16da6bcc14f04f122b645682a285eb0bd43458c1d1af114c629885330e2135e617f82f50d1635e4395817b152d35e60bd82ff05ea1a2c1ee8a970e4a13bc0848d5f891e39a44b190a69a23123c734816b12c6416a5c7c2ff021235e217accbd05e902ee05d80688a8312ec78e8ffd17d10fc61d9884106fd0fb62e581f6869f06840d2821886970fb426783f0863f2a6418c8a2a85eb05ec198816d04aa191436e8a970d6e408c2cc85b71c25081e2cb8e0a82f705ec6af8b8f1bc60bd410385d90326191436e8f07220e16da103c19305ea191438983dd0dba182c1038295220e16dc03d85991b1a34440e982631b99081e17a864507ba1c4c30583030a82064c345834b06aa0d3c7a2831f040d0d2e32283dd0e26182c181826303261a542ec834b06223a5c36f89a92012362c42c4f1b84be3b862cc865c9d2f097c6e04bcd979a21326f1cb8f1e36357a6c5c44704be2f326afc17b171e25e46af81931ac9357e0c982f50c8a1c4c1ee86dd1dba3f6c2ec8d5e9a9b15b42e48604971f04240bd4a478b2e10fc79b46838a72181217ac1090d060cc40b682f50326359450cc69512ed22de13483548d070cc40b682f503260bfc14c8a4702120a6417f833102da0bd40c980e70d06280c27e826306960c444d28ee1136d1a0e14c82ff066205b417a81931dd10b66341871082f725e45c782d907ba1c4c0bd819305fe05ac0b2814f14320b742ec8d8b1a9a150410b88b69b171c4c3058d4d8326358a687c05700e528660c982ff02ca05440b583dd0552010c6c5835493831bf450c496993520d844c842d992f2064c74b82d905a60bfc0b2814709de0b744b48ee5094643224b4c17b1a1e270216ccb8f12f2064c74b817b05fe05ac16c82a90416280a16cc19305fe05ec1a582d91a1e353216cc2d9063a25a26c5c20b0145343e34a8a8a971f25e40c98e9702f61c4c1ee86dd0d163b7417f8165028e13bc68782dd1fb62e3c2ec81931abf16646af4b8f85a6064c4e08ee5094644cc1a1873c938314145c789c10dc620d41ef89a493831b044e04d0f92f2064c36e8e970e260bfc1ee816b02f63b747ac8fdb057e3d740c982ff02d617640b2815107ba378c13180a3007216646c581d71a1d378e2cc8de2857f15cc10582be9ebb3d640bd826314053d660c982ff06a93d16106860a9e6b047c36b8125004606d41674f1b8d2a268a787c1fb01153b762a08edc9e0f16647084e9792f2)))) (q (q (q (ReplayFast.packedGroup 6 0x4246a284ef2142059238fc0350e990dd63b284fb06ea040c4bc8de70fe239247b780e70e3d1d961ba897702121c7e4a7853b81420c240b5451d889239e21bac6dd06ea11ec34a8d651dba358c4b985d912f50dd61ba897312f617646b1860b12ee023408483091a221a2c41e895a86eb25cc1ba8a8b0bb2358c54886d7162a158c7af437592f617646b1860b011a04241848de7088634443f8868b0f963b8c38f41638612255a081c53b0a1e040c0b180551dfe44246ad4163820614ec263852308c20dd2081c53b098e143c08180551dfe356c516851d1446148c22982610eca289a081c3750a76131c29184530852147477f810314c629f426a8a2882070dd429d84c70a46147477f810317d20ff446782d70626044c0b5816305e6051c75e48cf82d60c2448443758a76131c291850f1ab2143c29d84c702062ddc5f48f1d0ae20fc409d8293189e0dd404688cf188d356e0468a249ab302345384d4994e229f48318a6290671ecc19e42b384c20cf202ac69509f611bc28286c105ae0c4c0898f971ef6442c4198357006a2b4c3ce87e51c4a05e41598054986b1da407449098dba0cc413585b713e6242461a4cbb85be3b32612c2730a4e06aa29dc53b13522154724850f197613ec34a8f6f184a039c179816b129e02340508972997745cc4bb460d811a25ca29dccbb221232ec28e853b0dba26dc4c885971f2914ee30689770d2a25ec28e8d490a75352e05281768a771b7429d89709a9325ec28e845312e225d4130876581561d9269bc2f302d525362b081aa8a7711342cb8d5b0a763562306c60d097634dc16982d7192e04245db837907fa058c0b58151061225344338d4386523cd269bc60d08f6325c60e810907fa0fec0b58293050e0a746a48d371a96350c06e80eb1d420662026c3791082013265dccbb12e501368b2804c9f173c347fa4f2589f63dba78ac59d0dcd3b1e1b688a09d77129c278471b8df613bc38d4eaf898e148a5c3c377170d3a5e2258516907b3e5c419883d15a63c5c71284d30a29394605081669c7b1af436b8a2b1d8e379a70ac5fb0142101a6f3c4f70a29351631a8ff48eb3196c3ac841689ab02ac3608313022613540bc483f9f1620fa693c43b089a261a68ec6411fe932ee287808c909b3e1c426458b85ae162a61ac2611a891f261c387c896f70c6451042c986c21f32046c08d17ca0b222dcc309140d05ee2cc8a66811b0b240bd868b1ea62a240bd86950d16023454b82f58e0e3c620bdc17b05ea0b245328eaf088230d403686e70b722a2217ac17b05e91f3627c847e8bcb1c1c77442f596f602346f382c904b61f343458f5315121a2c17a833f0f5a1ff434a8a2b1f66236c46e8a970b32179454947cd84b60bd419f87ad0ffa1ea456987cd0dce28ac2cc8113152605e405280ab1c5e29fa621cff520760aa4394856f1e192dee6f3808d0dae2dec7df4c3784ca28025bdc25b0c1e30dc31a8641152629fc2cc80ab18851f3612d833f0f9a1eb424c84950ffa1f24373859916f530de217844716f718d43208aee811b2a64046817b85b6379a046cde7011a05ec5324a1998de30bc0648b7a90a3347468080c11a5905ee12d859d197502366f3808d186e2a646f3825b10a2044c515408d9532379c16d82c90236132c50c868b1e2a05ec5b98de701f6047c16f8e4f00e201bc0468a890d2a2a5a046c30d054a069c12d8cbb067e23742cc87a91cde008c5498c9b010e0234055902514fd30de16b8a2a94332a640bd8b731bce0b6c12d86bf0f9921c636c8fe48f9302ac1e787c881170804045486f80e201bc27f8e6e90c303ec43088a090c7130463c883b908205022dcc83b114216e48ad48618a16046c36b82df178e0eac7274823861e349a3f6c30d02d51f3e18b86bf067642a43d647c781fa126e08d82df02810b260bd8979059225bc24d87c7104640dc3e782d712b51f3e3f6870712b61f3c78c48238e0e3d44438886f1dd11f1e164849b12de1f1c41182d7206e256a411c7ed08821c1c81b897b0b2e208c19f831312b51f3e36083130d161f323e3c2c912de126c38385190f9e1b0416b830d1e32349c34587c68fa31ad4353854c8f9f40dc383886110c63ba224dc96f09361f4416d87ce8fdb09844bd47cf93020c5c4bd8261067e1ea435f897114321f3a3e8c49b1ea225c224dc96f09360b6c4c0897b04c2165c65d449b8fda0b243e8849a8f8f1f1c4a9449b930225dc434886512ea1afc24d47d18882116c1cc83dd12ee0d841868e971c091f3e4bd87cf12e9126e27c846f085e0f3c282838706c2418c3e887d30f96392424d83eb1d76043c088809501261d32610cf190e4e15ac70a4c1f8d161b8250cc6bf1dea326c71e87348fdb40e416447df887e1fb23e7c447015630da164c2c912fd1f260bc904520d11f1e83187cf0dc5150623f87df1c9216e441a8f2485931f1c50c87c712de3fa42a082db0f9225dc850897512f610bc1308c1f12b61b0418981130592051c7604c1f92f61b5c1948c1f0ffa43022a0c5411383130c7eb47cd9ca21b8a3e4c977130221a443289c08f8f30843e38fe9192e0d7c27e897512f60f3c055842f0bb20fa43e487cd15a63e4c42690690e2e125c80650a18612253a7f4cf510a8132762178e428f8f3fa42a0c96f0a821f1c4b849c18d2a13f428286bf062e) (ReplayFast.packedGroup 6 0x1bf413387ef0fe21fcc77a8ee30ffa1cbc307881712ee11bc80986950fca1c5c370839b0baa164457a8970902f379c3f987c30ffa0c74435886701260b7417f81091d6e205c4b8868b171f112c8424af588be19da238d10d12b50c6e07580350e2e1b8423880e90a9e15e418d4add87a643b240bcf1d091e128c2528379059e06d48614593831e26045d2850f031e0cc40b680010c8a09542c989728ea7379c6f587f28b27063c2c989808e0310e405586ff9f262b4c26d84d720e9164e2c9818f000240e437f81091d6e25fc6f387ef15a63e4c4ba895b12e210e408990868dff164c0c7897f1bce1fcc3fe89770d2a3f244ad46939d720002312c3d313d9184e711851715ba2bea2c9cd3d00010fbe1e9845120d10f460559070809b027c02640018002063c1e8895b031e0bfc1f7451d8b321b82244c0b51bbd0fbe16e831d069a098c4a743d1a21a26021e7c6031f8233aa1c6c4ed02ae10221c5c72b09de10040b4411f8912047a18dc7530fd1047e21c906c822302ac8374095824a0b3a049c0f7023d0006000840d07a21cb40c7850f0636024c5d2897e8127113c28b87f51f0e1fcc3fe87f11dc625cc27a886910ca0cc428785d907162bd438b8093012a136c38086ff0222420432e8ab70b26165440088170c49044624c8111021e3e44370438b8d161a544bb8109171e39a4169851d12e10c6e198816d063500061e8818f0662143c0b680010637095453a4001864600044bf844f0a2e1fc477187cb0fde3e4c569872d066213dc432886912e625d42ec9073079e0c6c823906d09b6052c0a483ef071a0e2c3098717012a1a343498eb08f4b0f4c22890a7080e183c8144489892e105a1e8cef3089e145c3f987fd174a063c1e88641091228dc4ad448986462cea1e8c72d0662113c28b87f30ffa1fc477187ef1f262b4c4bf886510d225d427b80ab063605cc843904720da136c4b884951eca1a2c34a848912ed0c6e05584f7089e145c3f987fd0fe23b8c3f78f93092e12640898413082e136426b83d10c2e363c7b2831b0d1a1a4c40087a4a167028430082230aea1022523ca4702d142be24b90a8a15704242474f659eca1b82854c06d0749429e1e9845121493bce0c7897a80930f4c30180a10e4e1cac20384510091283e2fb83d308aa38d4317840702be3bcc5078fc2a12b1ddc56987d50fde45ac209507789d6101c22f804989de13ac0248168a08b1cec39e860f062241140bb84d309b2144c83b8414a0e710e427a85130fde2b4c7c98af1879e02ac83a4add885210e42258af115ba0f4c834c36d1d6e056c20250598fde144a81cd017096640e2822c77715a61f543f7916ca07318cc89a501787a6115486f500d861a3d1a7fec47f09060d7c0738eb59d6a10126afc30d0d6e04247a3872b09de357a7f5c4eb10253fa62cb8bd29fcb1c1c7fa4f3b8956046479d4fd7872612e27d9c2df01f604ea51bc5991f6528d635e8499092a1b040ba8a3506221d0c307864120e628da474c70711d623a47744c1f983e1c927dfc7071de53e5638388f511e63ba27bdc2e315653dae5bd8a5c9ebf1a2c7cb4f599d9a353a243c06b074901262048049090d3cd63d88eff9e2e145a76ec4490a2d3b366a383391aa13b062458ffd1e393af685787b09d4740ec715ce2b0e513a867ac89729cf3044c189817889ab1ea43d88ef51e2e1352708c4f50e0e0c441898f6b1c2228b435e91769c2313d428a87f51f0e0c441898743145a359630784431ac9331e18b8cc68fdb03ec3f64d67862e29b2623c70706220c4c7b58a6514c6299c5118e231fea1b5c3fa860f188e3e1c6b2c59904ba196a6b1c30f1901311e18887430c82311a688c1090d6e0c346888b6a9ab708cc3a14d5980c206ea627c56d0c0d311e623844908622a02623ca61086e299a5f4c0fb05fe36425e6c8570ffa1b8257ac4f702da09542ec84430a2641443f847dba0121f6c7924a4789da3fac7264957a02e008a484c4ed02cd018e0318ea2919f015c011479b979a1c623a6c6951f2d148e535905914f113568939026898f425420241038626044c76040558f361d3408184c70a1e0154518808d0a4629e4214845d08a629ac26a8a848f37015454b874d00aa1e6c16b8a308f3701543cd80551462044c3cec773148d1e6e1898a308e9b233c081471b88960e8a19dc4ef2069040e4bf8055866205b408180550e5a0c5c6a9832f119e26a442d8f171bce25e202ac05501f60cec081808d0e9a29ca19dc0551212162c19d8a328b17379c15ac7fb0f661fcc3fe87ef0f3a1b0416b82b4867703ec16d81030676379c3fd87b30fe61ff43f7879d0b161b0415ac31302260ad437281c9067d162e6f387f30ffa1fc477187cb0fde3e4c5698a2913de1a54809853b207e1b8c373835f144a12542c8901f088a411c5118af5144e132c4248a2c86770b6c19d82f30b16359c41e458b9152229c4f78c950a76311a19dc4c11bce1fec3d987f11dc613dc2c5833b1152229c1888f531c221a2c3548f0d0e3638f43a140eb8e6203743cd875301d603a401a901292130154467c2db05be353a3b2c44b06eb096c06c405586ea040c02a89788e9b14ec500405592b6379c3f78ad30b16015471282f312ee051c611437586ea040c4bc84f71bce1fc44c0874d1c923b8c34a8f6f01ce1c6c6a2474d92ee)) (q (ReplayFast.packedGroup 6 0x1c6e34a8a908e23379c7118afa8c270fe4237874704aa15143f88e490c2518be87582a08c270b7c07d809302362a444738a6d11ca205c22f8e4f06be01bc03889568a8b1afc18b8f410c263a5c18b86bf0a89184e35f83171e82184c28a8e230a2e134c2688ad50872140c576885b07a61de48124613862e1afc7a085458fde3bd464d8735014a183c56e84dd81562a1212ac74708de09547ce8f530d163b1c26e85450c26379c76e8b048c273b1c7a9868b11420d7c26e87f3153e11242f845459d8e3d4c3458a6d09bb1afc18b8f410746145c225844f15b50e8e35f87f305b31ff426e42558e8e3e743a3846f07f21c6c12a8de70c250956237874701fa3b1c7a988a106b20fe438d8a6d0ae211cc12a83a3150e14241e984550c5e101c2f382d909e205641fbc2df0d5222bc2a643a381fa0e8a12ac7f30f8611bc3a38ec71ea622841ac83f90e3629b41bc815701360ff412a8a870a120fdc04986a90e2215146f1902e87471fcc218859d13e50956450835f01fa130408d8431070e0e8c16f82548e3722841af8f530d1603f4260811b062e28fc74b86bf0fde1fcc5698ef50ffa1f0c81386e309b60b4c0ba8141092e01ac38d4a3f8d7e0c5c7a08ec714d51de63bc8d4a80930c3c02448f385e633aa44ec44b089e2aaa3ddc5970cad1246204840b07a611aa209ca51015610e4209446f89223a5c47987f30ffa1fbc7c98ad309221d1c07d8001147e165c224846f14b60c340b4814709de22743dd8a5d0d7a12640ba9087062242fc5284a3f91e61fc4724874701f6000451f8a5b14ae3e7418685f714a605a41c684ef06be1ca43458816947f23cc3f984910002057c2258a5b14ae17dc746868b0e5527ce3e187fd0982428a479c7f30f861ff424887470002112c84288b18d161a547a98a5288df000423748af834e35b2248c3f90e8e0b7c08d80fb012600042488de71c46145c22788af1d6e393c55f8abd11e623d403780711ce2008a457caad1f3a2a9a248c4910fea3e1c3fd87670e8e0fe400088af05be046c07d8a4d089e393c035825f01ae1e940558a5089230fe43a382df023603ec04980010922295c5268a5b1ce2393c03888b0915f0b7c08d80fb0126026c04f88b089231fc4457846f14a6295c526845f092122c646188bf116229324f8c06f1c9d22c6727806f004522be07d8eb71499227635f8c1e91370c24675449189e63b8c724869520263ff41af82f320be102a238c6030e510fe61fc8113092211c2417c2d70fcb044c18987731f4511c61fc84710002295c70d8a570fe61ff451b47bb8dc21a2c1e789f68e8f0004349c50f02da065a340c3090d6e0f3a2f5c4f71bce391438e4595871a33aa1fcc16d0a1e00040cb80fb0fca1a4c1fc830d0b27180c5068cea87f30c347ce80fb08e20f74000859313e6113c28b87ef0fe21fec3fa8ad31c921ecc7c383f9028e13bc0ab8747105e1ca42ea85fd0bd6196432e860f0b2a165c44d833f13e205d436f84f30d02043c23f803506ce03a43b6c76d0f75226e1888c130e8520be23889f3089e145c3f88e4913e213cc44d889d105d205e279847e8e8f0f7440b43f98b2627cc22785170ff61d9c186824d01f605a4048809f115e1c1c06a80a5015622c439485fd07f21d1c23c847704f122c638386a70d6a229c4548a271e1a0f4c75d8426915f05b4663832f13e6113c28b8dfd0fde0ffc77a87270df6409c4fa482f8e0e1a2c35386b508fe3c341af838d0bd640aa3f2c00108e205b4287819701f60f745108a2d089e145c3f787f315a61ff44f7826101420c24675814709de053c40b87e50e7a1cec3078241046a3c043ba481782da331c197817702ea34846a080a7021e00b4074882f012d1f9635e86d104f21f947a982a505a61d4c37147e58a2e1fcc3fe80fb0dba1a2c3f286e30d760b4c7ba47e58a2e1fcc4508eb706be17c4511475394621a54514474783620a9a2c9c26113e511c63a985930ea611c4000850f02da065c7ce80fb061a3efc5198fbf198e17dc3f283cf014233ac34584ed0e8e457c20347e59f7e331c2fb89f11c461fbc3a38ef50d16409c37d87288e8f1fbc3a380a919351e7621c90788e8f1afc32287ef0fe21fcc5698ef5193639243fe90270e6a029405580a70dc2136c26887050c1e15e43118175102a043c56e8a3f115e22c423f8483006a1d1a3a9c69308e20004886830d1f7e2972349c001144111c60b6850f0002065c23886c10d7e1af407d8a3313de0c2467584ef1e1111c6000847114b6170651885938226124616b83130f390fde23983f7114111c60b6850f0002065c6f387f30ffa11c42c5849114521a5426ec2db0dc512462c58de70fe61ff407d8f531d6e1a2c511859d0dc111c66f387f30f861ff43f78f9315a603ec5108113221a1d4c52e8a5311423d4c75b835f0d162934371844b05a6421c5289017070a400c83d446f814227da18dc33901b10956035814082df0bcc0b440018a1e05b4198818f0002191412a897306361a4c0b7439b9c4625da18dc593221a063c4ad416f8b2600040c78471073611bc4bf810f0922443435f850509ee379c37e8f410fde1fc43f98f1702de219443489771dea392477187fd09ba3dbc80986950e5e170418d446f873625fc0848eb71bce1fcc4b887c308961674857439b8d7e14144bf84f71bce) (ReplayFast.packedGroup 6 0x40d445886fb0e2d05c623787f30ffa143c7bd8a37144103ae23787f11dc6296c4588a4f1f3e13dc7fb400582da143c000819704aa0de400280eb02360b7c6a284eb09de0fc40b88a8f14f2388c16d825b0fe61fec3e187b30ece3ec41a08a6b05e6393c409816900d62a140488d7282e30fc436b811b05be31a46f387fb0f66094c6a284ef0df6379c3f883df02d21fec3b387b3088a05c21efc2f306121d2c76941719a8a1c3437d86dd012205c4132809d0132350c29a88d90d761a5416d825b1b7d05c6282825b13fe03541ef82db02e20cfa1f8c2df0236218443142538dae046c16f8329059e06dc6348d450e1e1c3427780930c6a234c16d825b0a9a0d044fd82f304ca17d40d781690436027411d825281d700142e086350a1e13dc6f3858b0fde1fcc3fd8a2515a63e4c3fe87c30f6611140758753145237a41f88a2281d73d4c34580eb07e30b6c12d86e31c7a40fc19f84950622411c3a18feb144d03ae7a9868b210a288a002c00501d60b7c1f88a79154a2a3c27a84450d7e0c5c8808e2309b6135c3f787f10fe641cc6768c9b0f961f0c54280a50c6e38bc53c84450a4629ac4b48e1c87e3379c3f78ef51352282416d825b04ca3702075c00501d644bc1f884f50a2a1fcc3fd87fd0f660b6c12d86e3067e0fdc18b8a4a87ef0b5c189833e87e328f48868ae881d7379c2c587ef0fe23bd472489a91482292c79280eb13ea099416d825b1b8236e41408dd0800b00147a984c111422ddc35c868b07f2046c16f814110c60fc41d5806f143e2f1c36c83f705e60c242098aa505b61f3a209ced114110fde26082df0236050442080931ea61ae423983f7115e18ac73780230ce6171c04443f99ea61a2c41e8a311466331c80d437982da143c000819704aa0fe41bc84870a1611bc3f78f930fe2141408d8d450dae294c27386fb09d6296c527901f07be293426c84cb10263c7c2094487800209540b6850f032e11bc3f987fd14b622c47e48a2086f3000412a816d0a1e065c23787f30ffa1fc477187ef1dea296c4588a5d09ee3e7c35f872f0e2e1b8430789f70baa0de21fccf5311421ae434586a907f21ed423787f30ffa1fc43e587ef1f262b4c52d8a4f09ee121c0b4814709da13bc0a79073206a09e45288a3510261b8c73982d30541121e527835f0122416c70e8c9d079a204c52843f987f211be6f3851509ea2ad21fccf530d521a2c35c8b770fe21fcc77187fd14b622fc52e84f71f3e1c5c31886bf0baa1b844fb83798b22099433a436f87aa023a19dc0a10c02101c204836f08d50b66301822084ab0b641bc83f904aa0004287816d032e0b7c36b811b18d20c3438383291fea18ec320833b108e18fc276815704ee11bc1ac8b4f080a132c235446f8a9a1ad4751433b85be1b5c08d8c6901f6142c0b4809b013e350c23a8e8a85b30fe412a874705b20b7c08d837908de121c54e877904c21fec3d984dd0bfa0cea26ec6d706221d0416786410462092426e8d2c890f0fe412a874705b21b5c2378de70ff61ecc19d82f3061227fc34a8ed30df61cf418885fc86770fe412a874701f6121c19d8cea890f0fe43a382df04aa1b5c08d8c6901f600041bc846f090e0ca41358ded1bb60ce46e344878dae0c4439e84ef0b2a05a21bcc25506f20e8e1868fbe86f300041fc846f04aa05b4287819706f2388c3fd87b30fe2392416c811b0dae0b7c63480fb0a16121c2fe83a30be60d641af88170d160aa42ba804b1cc20e040508ceb0996393c73784e9107117ce1c685f287471b742fd83a30d2a281a2fec2f304b60cf22f9c16919d6165604d809f114a350a1d1ce230fe23b8c2ea85fb07460bcc38c8a06874717ec2f98e230fe2392427982d90745121e00083f908de09540b6850f032e0de471187fb0f66046c36b82df18d203ec243869511c640d427782db04b60d0417981690136027c6a1448780020fe4237825502da143c0cb83791c461fc472480fb102e0d7c24385fb06121652243ce230fe2392440b835f06221fec3b38ee30fde13cc36e82d90dae121c71a85fd081213ac39e45fd8122026c04f85450e021e7419a8ed3140d151608d86d705be31a407d88d71a85121e42382770dae046c16f82cf18d217542f385f3090e0bcc38c88e31b2d121e2f983a38dae0b7c07d8bb9074605a47fe84ef1eb90de616c80fb151e40d46f384ef0ff60b6c12d87b3068223cc4ff42d982361b5c16f80fb0a1611cc26088a11d8e05041bc883900ed095616c848704aa1d1c23783f90bfa0b7c07d830d1522151471187f30ffa184c54f45fd890e17dc1fc874705be03ec18682d90e221a2c1e782a91cc217f2388c48705b21d1c07d82550bee2a4471187f11c920c3440b835f0bfb0e346758a0885b3121c3a3846f07f20c3407d82df05b215163458f190e560f3c15484ef0bfa05a41d1c09f03610b6618b86bf07461454268850305b2215a243c2550e8e11bc1fc8545090e1c443f987fd153e2a9438d861385b64302243c3170d7e3d043bc87ef15a63bd481384db02ea125c39a860f193602943f987c301f60b7c472861309ba2a741e984270892121c83d48e58c26165c54e47799c46145c2278af68c270c5c64d80a509ba38fc535454584aa11bc2a287790c26095423785450e221fcc3e187fd171d184e12a846f0a8a1c443098779954a))) (q (q (ReplayFast.packedGroup 6 0x1b2c41e87070e6920f61a386cb0c3a1fbc4bf874b89ee144a30ec0ab15a63e4c1aa83110e82183c83743ef907a1de40c7800114b22a0c21c80ab0c3a1d2c1aa87ef21c22a347638a6910060fbc26981768e971c1c21c8313145e1b5c7fa860f0e963e4c73e461d815610e40c7800114b2142c55084f70c3a144c18987fb145e1d9c08d86d7206a139c12d80d700d601b453484cb097203ec16f907a907b1de40c78001154629645418839862e20ce21c882f86aa1fbc6d94829998e330a1fac3f51a99204e2658c3084ff068c13f47cf89ee2f6a3e6c435210d1e9662784048e231b2c1758eda8c4b1b2c71043f1a0ca1d021f7c44b01561c421e2c1951e310d1e1a38779078a26040b6850f032e0fbc4bb897b09e6388c22790ef0fde1fec3fa895b15a63e4c3b38f8705ca0f441f8897487df0fbc1b68d810bee25ec4ba897f015613dc83590588bef113c21c8a80878b26041a383c50a2e1fbc7c98ad312f60f444ba8625068e0f1428b87ef1f262b4c4bd83d112ea1fec3b387f30f863bd44bf86fd07a625c43ce825f0b36035c1d280a50bed1e7603689708c4b01244a745f7870a125482e842689bb029c41443c5889e112c5334347868e1fbc711877902da143c0cb84dd078a25da26ece97102617dc6f38a6a868f1e943bc87cd0c4a0d1c7118db314f90d1e2d6845f02da143c0cb87f11c9226041a3826722c10d1e4bb816d0a1e065c4bf879d1df20d1c26485ad1db61bc425986cf0d160f0426e8a288f9b1e940b6850f032e1de43e688130f9e2d244338a0e9027388c74b8a628f9f05b428781970ef21e943e684550fe23b8c4bf898112ee13cc70f895b0dfa0b9418e82670c6e0d3489b86788f9b260417f879c8f4b12343bc43c5897e117c2d6836d1d6e0f141e0805d17891ab617290b88bef0c1c2fb86ad0e551e7670f895b12ea0b9433983111ef11de6000897c828b044c0a2475381fa3df23a5c0ab168a047a3a3c5d50921047e05584390c3a144c18887ef0e862b4c7c9860f023d1cd6055843920891c6e41987fa8e33387c82c4711870e4252380c5fb08111b8e6ba803f070215c437a4693862e3b62339c43906a9124e0bb817909b6124a30ec4390a260d543f74501887202ac40183870fde42547c985008bfb2b4c77a87330e6a136c5a945f3862e1ea43d887731dea3c5c89384928b83166c5e945a98b4a1bda2cac35d06b21022291c6fd0e39147616a833e8a0b1cd424a8bde89ff1bf439944dd86be205a209c4f709e62be20a2c6c702890fe625f8f1c87e3097c71f90a708a21e9405282371b7602447d643559f262b4c055817902ee125c7fc42b5896a0b3a12ac7071fea3a4c31f8f7082e304140b44001800a0d54383817100020c3412682550a1e05b40cb80fb056a132c1f8809302360b7c5a788af1c9e3ba403780711cde008c04c808904d6096c16d8c2e87e33e741fc84f50a2a1fec3d98c9f05b6384215ac41309ea145415a83f109ea14543f987c30fde3e4c7ce87070a1e0c4426e86d70e8613fc7d88c4689ff19046a444dd9f3a28a47d88a228827104c7ce8a7107be388a1fcc3f914e1104e189903714490d560b88005061a09541aa874701f6046c16f88af09fe393c035806f00e2104c27a85150ff61d9c26e88e704b611144ed44ff9f3a104c27f8a9109ea14543f987c31f6229b227fc4f509bb14543fd87b3090f0c5c64f4413882629ec237c4d5193d02b6056861d1d61104e18b8a7a86ab000412a81710d2600146638f9d07e20d541fcce23056a28921f8c4f50a2a0f7e84e87fa86ab28ec8868ae282e30004002830d04aa05c43a380fb1f3a293c1f880930dae046c16f8c6907be0d542658e4f169e21ba1aac50f1ef6110c27a85150fe2392436e846d08260d6447a835511d62c5c1fc44138e0e0c3462187071d263fd21efc2df0dae046c6348f9d0e0e0f7c77484cb169d0fc60008255000a0c340b8874701f6293c27a85150fe61ff43f78f9315a63e74383850f07e205a40a38a3508263dec221851d0d161ca42ea85150fea3e1c78d441389da051c32283df102641cc47743f1800209540028171149e230c28783f11ef613d46078a2087e31c1c1868ee90e4e006c007911a87bf13d43838f9511d2375478c417180020014186824d04aa1d1c07d88bf11860fc408d82df02e2139c0ca83df099621c47e186b5055215bc39543f98f9a377436f8e0287bf02447ce8a4f09ea145452987f10f96293421e8de906c21a2c1a585d50e5505c67ce8a4f07e20b7c08d88c3117e03ec186817107be393c03780711cdd05c67ce8a4f07e20b7c08d8093118622fc07d830d07be393c01c817087e329748868a2087bf294c52684f51bd21a2c39240eb8b5203aa129c043011505c603784fe800b0014000850f02da461a075c5a30a9900160b6850f0002065c12a800501d6094c0b88a7909ea14543fa8f8707be1b5c19487411aca2a721efca9d105e28c20b8c0eb04a6143c6f3858b0fe61ff41fc817105be1b5c194903507e21d0437d864108d20f7c2228de082e3379c3fa8f870b1605c451643f9944a0fc453a837994e21a54309425384a629e427a85150ff61ecc5528a9d062e09847c642539bce1fbc3fa8ef51f0e26a453d8a9f02e3113c13085d91dc103ae287846f1ef61fc477180eb14b613dc52781710bb2) (ReplayFast.packedGroup 6 0x350485380a29a8700d474d412f80b204bc0394d41846626a269ec2df15b1206e06e881a9a6f01141bf8e69105934b63368eac8edb00fc85b40f18eda03c2044c60b0c121c2c044469d88fa00d434e451d84b6147261dc14d18751f5684883ca800b1c4c002477b862e17f23bbc1911d5d10563bd885d0eee1f54055861908293486182913c99db03f4260814090c7218c8704ce5a2fe20f2218c43119ca36247c987d50fde216428984d1204d339635f84d7099e4402663cf35067d2fde6178c2b055e2fda661cc330e2a312264ec187022e02f40be438b8d6e0424247830d1e8e0e2c6af4c9b8d2a20621f8d13b07e10fe635983f88eab0bf43aa4c4f8e2a0d2a371ce270dc5311e26682ed02810d8e1b183e895e310bc5784c43827631b41de8d9c81ab03542894c3f9d9241fa61dc1871e9d2afe0c38abe85eb1abc17a4c318ace1bba2fbc1a703460b1a25ac5530bed12b625684a1096a129c89183af0b6530b60c3817c984b00040464c1f8ac61812609c4fb0d2a3d825edc0a120ed2aae08a80f51555128e0c784a2973f0c4c5174b8f805e2dbe2df8083012e2d5673a81ee968b39247924b3f967e02445a24b49829a2fca5a2c4f90bb243f434a905110692cfe27c85d90d2a442c8a680e71a6d2c967338096962f142c5924b05823220da20dc69513950f6e2e6841b07b52bce2c0912316aa0e0425f85b68d0f16cc2d886cf0d0d128e08d82e91ed2392c5f484a315e52bee6ec8d85037e369a423c4b1108d18f631e83668f8311041b087c08c5318a48524493892615945b74adb8cca2b6a24acf931dea339424a872e95f3046c1654af784c62e02520c321187d0c0626282eb0602300c3578a41154d038608280e095eb17e43714aed9d7a0cf2350c2e101f6046c26682a102820b340d689228c771c1c83e90150d421b2c2628ec90c761d4c391830f1ad6182210ec21f05360872574c4c515c7062c77246a18e0e1b2c7ae86a095b73b3c386907c95ab063c5f48aad192a026477d4ac1865a3fc255fc117155b03ec555c2ed1e09218e43187ee800b001402a4aa9898a3c4a4abc32712ad2a9e39286f10de616047e14a81831630b2525d0d50e851d463a8879094831ac42b186f0947f0d5c86346998d961d02292c5250a521a624b1c963091e3c7420084bd20b506ce23a847709ca139c0d9469f8aba1a7a408c5bf1ee50e761f0839d06cd1a7e23e8e9b10221a7a34dc47d1d36204434d469d8cfe037434e4065894a0aec0324a3d8f1a397c3cb8c2480cf0efc744406580ce06ec03284b8930f0edc4c34a3b884e119a51ac013001a01da507c013001a01ca4fac64b234927ce32491a493b70af48d649a99a1e015c7f880be8ddb04e41df807a87731bb41dc85b6933700340f881b0930f159c2da49698986146a3b5c4b509421daa4abc123017a254e0a6818491e7041404e816891df04fc856813a91d30c9c7f840e981ba03a2472c1c103a636622b8c57120b5235626484c508d922c61eb8426913b10b461d40d5a2fe035244dc32106a521d608b818d227111561e984551c2903860ad80e090e704d4039487188721d2a437c50d167d218e7c98ef50829211e277814f1e75209e26686f2830305340c047538e0e1c923a3c2650c6219d239bc1950e4d1b8e1858b9e892f3bfc4134415882e105424a8f54883310e40888e7c82ef05e40bb84970932136426d84191e961cda317c0250a9e0f9c2fbc39f06cd151644e8aa9089a2b02249c2ef1b390fbe31782a487ab0c5c24943478e0e190483e41f582361b3c0fa433b8c060c3c39440df81be10e41a385f707de235446b882501be10e41a385f707de2a1c4238863150907d61738c6882a33c8c7c540df8e8e0d1c1f780df21c229f43a9886e81bf07d43a388d511ae0d1c0c78a5107de037c28788250ff61ecc4fe80a10fde2b4c46a88d71502098419e833f05e60b4c07d8ceb032a051c27681511c4a0cec51385451f161a9472b41f58e8e0d1c0c78a5107de037c36584cd0a1e0c441898fef144e2a1408d82e7091a0b2c16784f7036a06dc289825b0ff61fd43b38f8701f607d487486e283eb096c173811b11aa235c36584cd1c9e01ac03880d701b239344ed80a5012209dc2a2828707aa023c37a81f50b561532371ca6108d601b406c8d0d01221b8a3a3c82f07de037c1a383111fde1d1c437d0e10a263a5c27b8a6b1d8e2a3a3a3c3ef01be1b2c30e87ee8e6b16ac2d28f2281bf0d1c06f873521c229f47638e9714c11cd63fa8f870ff61d9c3d987ef068e063c06f873507de13342878a51150e235c46a8e1f144e046c36782e7108e2a143a988631502098419e82f301f6050403580d9012205a4371807100de3932371ca8114c21b8c2cd87470cb9218e46a88d7099a3e0a249cef515a6124a423c347031e29443e789fd028e03ec44d473594a20c5c543471194ba186452b40df9b661fbc1aa83110ff61d9c3f987c301560fbc1a384cd031e1c4408d86cf05ce31a416582cf1f121bcc2c8828d02820a2c143806b00b6037c0698b2901223e9c73780710e6904467c98ad3022120f612d90e68e6b359c5264711998e3daa1a3c3ef0a1e05b40cb83470e6a10e4225844f130e1c444cd473587de1cd41a3850f02da065c43a88730d96143c19186250e7a1d04275870d1e1a0cec4a94735868e)) (q (ReplayFast.packedGroup 6 0xabc5148a2506c20f8c51183bd195507b64ee820905360a0c10a82fd0c5607b46288bfb038a30aa0f6c62b03da11f45ce8b99038a2e52315c569034212a42558585235a06cc12382ca83db02441af84e5081200c461384730c562abc0768b99175e09740f6462b87c60f9c6208cab18ea0ef43158c31838a3042315c569034211dc23a85850a9a16cc31581b281db03b47434c2d807a21ca5f9c09115a12f7e11881b296f70a3c0b44b4f873201ea599c5630cd616ca567c57f159d2c8623e83e714252b462748168959f11dc23a85632195279601c805b177924761568a20920f13a4146816891c70244274909a919f00e423a8479010e233a46ec3e71941235e1f28ca68573112c2278ad0856f0adc15c84e09137111c2278ace8e670cfc75f87328037004c00d801d010e39ba1bdc37b216230c243ac4f71dee40b2438c695059120be33491408d3f00d434f4065896e019234ec55d0d390e762ac839c89271b2c24947d389ea37a23b5c01d0fa51bbe36586ee8c530ba46b243d787ae18a230dc55d1a850c2e0c7876a80ab1c4c02a4003842e000a056c61b015909561858254900711d44f247d380364312340c1090d010f3e18783ce8f930c5c5bd474d99ca200a3a5c1b7059d1a6e2ae869a8dcf1b9c3a58e3303be0774678474b8dce33bc6ca81e11b411b9e373874b038e0724682474b8dce33ec0e78dbc8dcf07140e681cb19fd1b6e68381c11b0514ce8b789ab088e264a286c399072d14062998fd888c70cb432080bd07e110c648e892a88231a543734111822223745f2886a822304442088001082205b446b801d003234a2208c86b08222f9446e44178fa6215c6df44119106140443588831186044446b8359022e05344508ff1030e30b446c8311014a13cc20888cb1ad210c43f988e70ffa2d045f988e30e9a22a2208c8830996061c08886dd20a61b6a158ce3d120d0446158811111050ac620882b111c2105c2838874882f22a419882b10222238446b81130626105c197850d1bc6118c46987c91195143647388d70a8614f446f86431bf9105e26285070d962f946b641118222237457488e088232384158851f11850ac608888dc831b145c3bd87ee82230ac447088d7031a104408888e3082e220c419850d11860c4c454902311cd143631288e6882f105c21c86fd110620bc3a58c09062e1fbc7c988d320c6232c4549103118504462088019003a02fc28788d706b20d6c2868465099216b41e3806b082e044444140d38ff61d9c069411186b2360421c88d921c21fbc3fd81110ece183c06b82591cd22292286c3591b0210e45998883015634c446988d906c2232a208c8d70822105e05588828823143c2348019003a02fc46b84391a65063647082b1082e378420888e3082e366c47384170a1a235c59488a9031a230c43883150ce71fec267c7b30a390636177818c882f235c21c850f06b200441ad801908d2237c20b84cf11961fd426483c307823e1c2c880731bd6097c76188e68823143c46b835900220d6c00c867308d2234c46f84170822232c47384c9078637ac03946738a02235c28688c310e21fbc77a8673115221d6594886a8ce72ffc6f088e68a0327ac435441189ea1042158c2b111c10f4651689371de223ea158c86b11ae1c0446f8417119610e426787ef0992151c29e8021003a00641e888e71bd62d3c05f888304f222a40dd80ab0ce6037c59082b11a490f467c98ad307a214147108882899f0d6487088d91b021d2c471441791be235c43584170fde3a5a20bc38708723e4c43a84171b12186444d84cf11ce230c2808e7c90eb3bd47c984cd014a02ac4418deb18fa21d447388a917be230a380c7011149140643887ef015614041ea810d175a239a438c43906b221c47384e7d9bd6220a738d0e111c6360446c489b8c1e186444d88e697bf0c545ef491d8d2a24723aac2e90ea939a62fc86749a5302fc0558d2888d710dc2358d5c9ccf16742cc890a90ef21dc34a887c9ca7247c34a89349c7b1a5448744a3863a128a520c18914811b6e28681171fe20cb436d4b1789962c5a71ac88f011a2452717c12312a538861888ff09c3b12f45db4e158d2a23d2708c4bb176d1c061ac835d01421c02701c6031805366e57a894e86470c8c6cd489b8d9644d20c6c18d11351cf611a873c9c0339d465b4dfd8c3238026f5c1171759118e2318b329bc713147984de18d963c426efc0a10b29122e260848a98fb1b3c286812318f9138627384e1097117d62fa8e529bbb1e9c3c945518aa20e7c6a146ef898a1bba6eac1f913b137060618d2e8ff3086c32f87f8900b066c2be880490c710dc30c88629b3f367c0c8894e9b3f367c4a747c58d820b5c1308f3f0f8a0fda6dfc387086618648ae901c9b770c4c28e4bc181fa3d4c2608187029a413c5e04db38ef63bba0bbc43b02ed141677a8f930c3210ec2824177862e05da6ccc42d0bb21bf42918619092a211220ac117185905de30c8415015605da59dc32b1675365e1de846c9737039c5cd489b84ce226a6c7c5650f8112d601584b49adb0064010812718f9359e36584c90e6a1bda6b2c0fb05fe22ba3e0c6cb0d32435c39e435586aa1d8c41e44f989f21f02478c0ab022223c26afc5c50cc618226a6c56720b5352e25c82bd15b135263f586229a8b00e40438c53046e) (ReplayFast.packedGroup 6 0x31d2076c0ed184e0244274819f038a071c0f381ff040605bc0d441ff833e06f45f841e7833e071c0de81c510360244274847303fe2e4c0f38bd517d62c3c5f38d7517c215641f381ed101a3994743820917d907fe274809102de067c0e481c7038a066c40d80ed184e024410a81ff174231946458c8d190e09f414b85bd0afa284c62a8c8f190619fc2ab847d06ae1fa43de836a83ff07fc14789dd18e106a617b8214833f08140cf809109ca11cc13881a91a161dbc5098407181a0ecc0f08b128353067c1388c11040a06a45ca881b182a02442748c070ab20f9c0f6880d1cca3a1c0b7868284e308140768c2703ef172c101856f036200340fb4205833e2e54016881b182a03b461384e708e62f3c0e881d503a62ff46068b131aea301c2b081ab0f0a1d5c0f68c110b96158c13883dd07c6302c3358d8b183e182437582050e4909c65e78b95005a15840d587830f7a02442748e87182e0826149816883db192c2de83e70bc1067e40d80ed184e11cc402802d033e2fcc0f6823b0b0a09cc10481d103a60a0c8d68d75055609c42aa852a84e331d4653827b0526158462e8271197d15562398d750ab6066432585bd0f0a1d5c2f083e70c5631ac65082df053b0ef403d428381862c2a139c1a508ee11d446b41ed833e03b461381ed041308ec13941ed83aa030c11d8b84833f20140768c27034a024427284730aaa25542af819f00b62b3411c81bb03e2266c7308573081207b46458c8f1642320a0f6c4a909560a0c33e419f8abe03b4613855512aa0a740cf8b23166e07fc73081ed1655067e2af829d01da309c2aa8955100a12ac24e81dd03c2067c0ff828f1cc231ec0a0820918d5067e01680911916323c6328c8704fa08ec5098c5516fe320c0cf80dd010201441ab847d0e8a1edc1b5429d853a0a5c59181dd18c92b3623a8479007a3c0a51ec7151971284e27284731a161dbc1d8840692ab069423b84750b9615bc2a64555812213a42c2855503ba07845bd8c708aab161404884e90aaa2cb40ef816f0429155629780ed184e069423a8479007a016c2aa81b0900b03b4613823b1009235e2e58f9a903703b461382431035079e0de81e69037206c46b81bd04e5235e0768c27047a030c5b8481b90360a3c5f9481b81da309c0d285d111ae206c638823d11c707245fe48d788ee11d42bf85690a99206e0768c27047a071460d480581862d9a3d3c47708ea4342076c0ed17e60a0c13d8bf103a231fa315c3e311ad03b60768c608aef020c293455f812213a40b740ed812213a40b780ec8a57030c5c442ad8b863d2432685790f261e9c310427381862db20f3c1c917c503b604180ed04e6079c2958b9d18ca0a741568c7a8a570a3c14b8ba1055a323a0f3cbd517b22e4c14981e717da1e343cb881a84e703b404181a9005e149406e8273173914962928a3d03dd09ce0418ba117260a4c0178bb30abe06ac293877c842b2c7c1478b2281db020c0ce80ed03a215dc01680dd042a206c13987310a5614a415582af03de1e343a4804f10561a0a2bbc08301da07445d08b93053a08545d9867f159a3ea45ca82471745149e3c481e681db03b45d88c8d0a4e07445f5452781060a7466282ad903608563cc878f03cd03b6169808303ca11cc7a4878d0c560ab45d081d117260a745d980ed174e35d410a42ad8f2e397c041819d005a037440d873104e60aac15782ad0a4e14ac0d58749009e15da341cc01182e0a745e74577818615dc5b68bcf048a2f72315c0831e92077c3c687970c56321c65c829d03a22f8a315c81b03be2eaa2bbd18b18020a7460b42fd8b0a2f7a104c47308fa25520f6c09106be1394204847316622c8458640ed83da0d7c048856909ca11cc12c82090812032c59883e701da06c4509804708fa2c32076cb3107ce0244018821f043a0a0c5868b1d08fa03b214dc715164508260f6820901962c7a104c1ed03422b3c10480cb184e020c59a8b0d1e920a243c68b1d01861e5c33f8b0b1f523a3c59382451625085614d8b9d03ba2c32104c47309561274073847d0282238c10a895483db07b447181a104122b3c4ee820d03da15741ab8c270106067417e83dd07c618ac6228b99187a170c14483bd18562ccc33f85771d0607ba315c68b184e020c0ce862b0b863d243c686831742321414483bd18aa2ccc33f857710011a0e61380831e921e3c3d1803d034220141448b9d17520ce41de866b166637ec3414805984e020c04884e909ca11d423c84a90956201402d91ad00460b2c557c245011d20167a4878d0f26170c0ce88050cfe31440e28bfa900b2004402857718160ef4599462b83422b3c254849d195a19ac3798d8a85fb06841048acf13ba083401e855d06be309c04884e50c560bf420283bd00f601dc09880571776030c5b4462b8062020c5d88b990b8607bc3c68e6506ce0e64061807700ae2d9a17ec1a104122b3c4ee8c270aba1a2c018808309ca129c3158a7505fa0e641de8367083e1edc537878903de170c21d8cac8c5711cc538868b095212742fc86f314f21a5453b42fd8952127437985b6841307b41af8091184e139425484ab0812238c10483e705fa31945d0828918aa18ac1668c01055e289217ec5bf07ce157401880830e2a39b2104c09106be13942048473095212ac5d78c75051218ac62e82cd1822))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2aa4355c32f1ed637b2159c723056618ee5548c1e85671c8c26287070d963fbc83f88b30d56183c83382b31122224c31d42b386220aca391c72715521c8a393c885110e18ea2a0c3db0a62150449d87270c1a2a6c1308dc315460c5c63e472794b20234527472393c20cbc4df8c051bd9150602983db0a621502159c2b319961c8a2a0c5411aa225f461289728e4717541308dc30cb208cc1098d2f018a347a2a0c7530d1624f44a38541129115ae539808d152914c630583db12f112561188da687b72f941ed8acd00a6125426689cd16e637b4789832e892b35444e68a95184a29ca1edcbe500a62c6c566805307b626ec6a88a1d184a28521edc7070e4e1c942b583db1aa212546128913122a2b9438e86410bd9125638387270e4a15ac5618afd124e24a42f6828f04c21c8a1edc7070e4e1c942b5888f111a17b4446888f0e0e3082029c3db159a014a1edc3db00a62f944e643db87b6014c5f28a73011a2a4c24a8df5152a133459344958bb22a5a1edc05317ca35445b98ded0bae370c549853104c2347c5588ac507b63f2a029cd5100a612540c989cc80a712540298d510326272457f8ae7011a111c5818df10d96436c23449c9952629cc04685d9088e2a546fa8df10d96235458a471d88d22b7c21d8df0892b014c4d6893b12e602344bd897312fe17646fa897d0d96131458a40539896014c24a452389fa148a216c0cb1a11014e0298dc304be370c12d8a5680a7014c2eb842d153e37b2216c5d71bda10b403d8d090e3a01b44e2471d8e3a25ba216c9c1085a274c4e389d5170e2722216ca7b0e3a10b4565471d862e2602216c4fd1f3e1c74422842d14b92b2e6308aca94f7315453d405380a631f454fc9cf153e0c5c52b4c7d8bae37b2029c0530bae37b44e98aa518c30c5c52d45d7865e089c11a8233045a0aac6d88df71a5e369c8da8ea480a717642eb89c714f631546f6832f046a08cc1168c61055637dc6978da70f1a18540294c61844e08cc6d88f731a5d315618b8a4e98971254305c1931aa112564d684950c1635441318dc3152614c41ed8d1e8a63033c06180cb1be234bc684846d22820ef46fb864d1be50f6e3058c91192602640ab8e810a62158c2788df30c9a19546fb83db1be112564d68df5092a098c6e1825f1525286e1188afa892b125450349ad832e35424c9ce751e911c464c98945011a26b224aca1b0bb22852216ca5714a21c44216849496a7294c52c869514b5207e0e38d6e8e971b643a543459bb20d146f6414586320512108c61916a5083e108820f1725105e20b8597103d1c463888a5089670d246a8427588b212cc755415381ea09d40a94c458e0e34724f8c2d713e120fe34586128f3710cc82a454184ba20fa201c6950b2e11342a0835f080617543cd483f85b620fc3094be1862214125edc3d3187a410a3a6c44b0e992e1e27e8d9895e717ec5ed48f38afa188a34dc0350d350f6e27283da884b107c21247b1861223ca2aac54f0aa9006e18787b0801b003400d4065895601923b5c35b17c114ae1f3852a873b00ac1ce463380261daa1ebc45907ad02be31686270c6604442a640ad815e02b2044c099011114be2978af2896712cc36990308d73030c66b410b8d722e1a026c10b009930f628486d91fad2f8629a854717c130a61ad835d16150a3e1478f5a87570eac03b4c1f865e20a46f64c1b86523fd42fb8b70982b3c845b84c0b8d9e0b8437a4bf3884204425b4c5d916d12fc617087d497db18dc5e74bd597aa0a8a5f5c31713a12f9e07f81ad05412f8e18a8a2a97c310fc1ae90f702212f7e1ab875097bb16b4424410f821e3ac257cc6cf15f11f5619382cb059e09d40da87d497b3021c1284bd59f320a825e7c4531ff52eee800865c97630884204840708ba1dba5d7c2291b612e9e2b385b28fc31bcc74a86f689071f842414ba38b360e9a5cfc6011c590cde6f683371bb12e4e2298fde8bdb39742f68f56971304d46a84b7b85aa259a2d3c2e10de216842d38ecf1e4640ea391c2351b851aae6b586ab0e452dc632081111e192db6791907c83eb142c7c481f516520ca46c7820896d3110c32c4b53885a44fa596c6d305952c9e3658b159ad62c5238dc59915150c1e38d910485cb098c172831d060e0d32590cec51f2d2c3e2b485730de92c2e21381108e871b2c3a14acd831e35424f8ce1b1dfa3e8a4cdc18b0a411c6e130871a92d7064c884443d887a145a4aacd091b0a076c6f948dd8d8245e246bc5851ab1107e1ad835d083e0442318c2eb209516d637585b4887f18dc088863082ab42440aa434b887e0d841a5481b895612a41654805827e045444b47e9889e197200ac2a1112e059400a8c4a8f63394427791428f4b04644f8473989d61ce42134117822e061c09e40d381a6438232bd0411f1e195a3a2c33d0f621a0e78b8de68cfb3d9c804464b973e2742321c2db05aa25aa315c123064e424a2e5c14d2016415c614455f899a0bb474845558c8e4692295c55900620d9a1b5c20d1cc10bde2b485b0852704448a78642851f1c343878f0d22a10a0e0d181a5049d09ee722871684e71b2c2628bf50aca1bda138c7a50c15085655f89b88413133436782e70de508165a9900683ff18ac46e8caa83cf04d403d41a9847e1d0a0b7c16f1965067e5d78cbf08fa329a0b7ccbf0dbe) (ReplayFast.packedGroup 6 0x334684806501de082c72a8df3039e078c15f8e611b4e37646fc8def044a09f414a8357005608bc6d88dd31a7e34bc0ce808501ba1544028800881df03340328d091b8607840ee8df31bb215a414a827d052e34fc6e98df91a6e009c06e8def08fa03bc03687710f7e186a1cec0930045019668480cd00a6361403281d31b8507a60f48db080cb37d4287839d1be236146848c91192625540e081d70ce2369c6ec846908da08bc2c283b900ca0e3c25c86e9057a14048b88231045a0fc21cecd851a1232446498429073a37bc02289550382075c6a68567076a0ea46d38dd918b616140328bc70dd20af42d88ad904ca1e1a1cecd850ab634241f0839d0f7a07044078da713e608c46fb40cd9a3e03341f18def07da15b41d883b31be214ac310861e8a5736141f18def0762287c6f9803f06b207640e18dd91b4e068c02d8e4d10e6059a1f6c3e31bde033468f8df507620ecc50f85411be237cc327854f07da342c30f85751baa36c40848423810616fc69f85e1005a39aa1f6cdf31bea37c43278d1f1b0a070c6d383ed044619ec50b43ed818a07b21d8c3e31bde347c06683ed0096342c0d08d0906b2108c6f883b11be614ac69781cf1b4e01840848e6e8a57030468f44238c4a347a1f6c6251be20ec44aa43e3819a108c1cc83e30b8e347c6e1842d1bea14ac1de8df30aa610a4018835700a6143c34d8db1033a020c1f284f5018634bc1f68df70c9a170c2bc8f49055a1e344038e651002167c1b486c303be1a3c88a469b8ade00f4330c203036114ae6e18d1f019e37c2216c3990a82156429587bd019e0f94061880f1be2020c697842d1b61171e1f184230b8e37d431ac56f0c4308344ec45c7884603341cc8d1f0a82171c6f883bd1be614ac3de880f0ab2014c28783e50aaa02046fb882f1a5d171e29587bd101e15641f289f30106020418fcdf7063e36c21f1c4231a3e03346c283e31b86033c6f883bd0d190fb6330914087c7347c06684230b8e37d42eb8d850ac20e64029850f07ca0f8c6f8866f075a0ef42348df307da36c43048621068b070c1a246219bee158468f80310c1b3a746974609846217260e18da687db07f411587d707d90f9601883e48b8f00c41cc85410a561ef43df880f0ec2025c04180811b6234bc2168df1019e08a46e1442d877a090c6f985551bed108e68f8423085a370a211cd091a3e014c28786210c6a08342b78d5f0c1a19bc7a286090b8e17243928469052e108c1178dd90396369a306c60d1a1118d66848d1f006203341cc8df507ce14ac3df87610182025c6978083175d18866848d1f1b0a07046d385dd818207b61178d2e819b347c0668dc30bba07b46f78831007e31e406190491a5d07b62ee80cd1b86347c31081ec8713030c1c48d2e83db18d40f68d1f019a370c6c280cf1be219ac346c1d51be518ee6c28561006206aa0f6cd1f0bba03340f68dc30c43370401e838980ae01da0f6c6350c42347c06685dd00d6014c1118df507ce370c50586451be21564287846501863a5c2068d2f0fe610748b387c31bee16442de81ed074a202c1c48d488c6b18846f880530a1e11b2317c57f1fa1188668f80cd0c3f033c6e145dd819a370c2168d1e87cb2c941b340cd87ca033468f80530a1e17746f886710cd211946f986210c3e3612310c03d00f601dc02e8057084e13b40b3813102d1187e0ec8dd900f604d4099816a8bbb01ec0628d2f1aa2015c117813500ee00f457d43e5819a347c029850f08da37c41f282b8819b347c31080cd1bea3424337860c819b191468480530a1e03346f886710cd237dc2ee840d08c917766f98d0900a617746f78e7312a917762de85790a9e00941f3839f0c5e240c3db87bd147e1fac40788090c3e17742cf86bf09ee078c34691148baf020c04085d68c4b033468446219a12347c029850f08da18360668df087cb0f941f18df50eda37ba2ebcbaf1a5d15061f283e71be20f6e1d98dee868b08bc6d343258382369a18fc2431a5d06660cc8d3e8633342405180c7010e34ba068c0d11be10ace5228ac7063228e2029c053063e014c1598325064e3fc45208983186e1502192c32500a60acc1ed83450a810f6e5208a54868b099c1328345046637b42eb89f6868b0994133841513ee175c1a28b7b1bda37641168da707b61b741cc85ad1be6070c6c28e61052e0a5413e8def1bf234fc6e9867f0d35182e01c8d0e864b0acc811805305663c446f08ac1096e0c941a2898287b701ec1ed8d0886a3098c1a842b380a60acc18fc18b1aa10ace159831f00a5175e5f18a98863f02f420a8978856711a46f882b315ca10bc57742b388d237c4223871c80a7014c159831f17ca3d4403d879d1a1114c6306897c868b190c1788dd8863f15ac18f834516e637b452a85d70a810d161a286cb0e5a191431a90e91bee14c42a0c25b1b8514c61198227045a34bc6d88da7010a170c2be8621102a1e2c0f74345935a23dc47c8824863f26b44ef89e9068a0c7c7c485ad13c6096c2208dc30ce237c21a2c88d111e209218fcc1f0d56277a159c54100a60acc30582671aa2063c3568dc30a3e0c7c1a285310b5a077c6f9460b8a3e27322b5c56b139915060298625056514c603d81dd1a110f6e036898a8567182c2b58acd1289014e02983db0a6226b42a082b305ea18ea159c2b305ea)) (q (ReplayFast.packedGroup 6 0x37bc09c8153839e369a09cc05300120f741128e611b62082c68f8083004a025a044cdf700120f742aa880b0f12014c6c280891b623a941a28d2e825300bc73140899b0a02242e4408b9bea37dc029800907ba022c72a85691a3e04a46848dd51b62020c7a487910ebe025c01680311a7e37bc14f8d75076e3d4c03d412980a6395468f8df700120f7401281290ad216f411281f91b4e06c4730819b0afa011c0e58def1a7e37641ab8559052e09f46fc80cf9ba60336743867f0a59022e6fa8df700a600241ee8d85011634240668d1f005e033c094cb6f1b6103be7008096819f361400480531bee37d40458d09019a347c01783dd044a08a46978081018a025c6f8875d077a397c03d8afb02660662066cd850ab616f41ee8c91192603346d880cf01de34bc752879315f61d5c37689f30bc237c432283bd03c6362c03d86e9160903be2ad805718a6078c1cc83b71be237bc4f980370f720d9a067c22f13ca34bc6f88ea51cb227ca066cd850ab616f41ee81fb045208946978da715f615f40668df10c9227cc2078d491015033633883bd1b161a24177807a811736146fb8053011636c419280290ab608bc306408b864a022611280539b86022c6f88053019e0222029cd851b861a346c280090112014c6e180cd0cbe15fc2b185c503461be4124813880a7022c6f88dc30112014c067c003019d014e6e18d850d1a36140458df11b8603bc6e180cd0116107c6fb808900a600241ee8c91192608ec6d881291a3e00bc0684129a35a16140d185630072021c6298125075e0efc34384b90bce1b4c075408b811200241ff8d1f07f637bc01883dd011636c404180970aee1d6a045c08b1bee022400483ff1a3e07a46e1408b8112022c2b78053007a00241ff8d1f07f637bc01883dd01a219846d840d18106264c04b408b811200241ff8d851a3e0fec6f780311b860f7431d87830ebe030c04b8d2f010636c411d80cc8113370c0458df1019e37d40448df30a9e370c328800907ba0344094823d1be90346045841f0112370c6f9805301a200f40d080090356021c02b80230252015c01e8c91192601dc68790a70996045405f815315b107a61218dc0811737d4004805301a202240458d1f03d2370c6f98129007a248a0f4c0531b8610b41ed408b9bea37cc1ee83fd03d2022a149c573087d07a66e18651025200f40d08c911926016c415824900ee01cc08d845f08a20eb41dd8b17048e044425c8ded07960af454f8b5d03d1022e6f78df31b8637dc04581298392369a045c03d1bea370c02d807700e60e642a7855503be20346ec8e650266022a044c0d10342014c004856913ba022410f81290afe00ac2e8840b06b235d44c3854d0d460fe425f8f29052a1bca094c08901a2014c2b4803d0012324464982930cf2102c6ba83b70b6616dc297812907f10a4e6e180891a3e014c068803d077a0e22044c05301a202244ee402b877a00aa0e8c39900ed03466e180d11be20744067c0cf1a3d07466e18d85019a37d46e180d11be2194c6c2855b00120f740e8823d849208f46978db10b7e396c40841d180a6370c0688009207a06ac0438c53048a429c4d441ab81de37c2068cdf501a2347c6c2802f1b86156c00483dd03561df43c287890eae3a7c06189f5063d03466e18d8500a61a346c28dc313ca03360de8da680a7014c6848dc3019a034209cce3f048e0a4a066c00907fe0332029cd091b8603346848dc301a2014c6848dc3001204e40f08df28273370c6fa81391bee06842b486650afe07420f4cdc3066e0d344fb41d187e60ff46488c93018e3544697841d02220e342788f230b9d04e61fe8def0ab20f744fa880b101a1e2473284b51be612bc10081e8819b032c68f40898142002203cc7131fa20bdc0d88e6107321b7435780471bde37e434f8d3e80cf01ec03b805b1b4e0734044402b8cca18ba004c0cd001200ac0018d848057324c648802b0426019c01c80a300f237cc0ec8a0f01132e246ec40798cda158c044402b8006019c6c28dc30d1a00e46488c9300560ebc1df81d1037a37646d389db025e12e2015c039037a00aa033c00312aa01e403340f199be45a203cc2131922324c6968e7f02ae3542033c0530086085c18c8dc280a734246e181d31b0900260668053001200e4033807904160afc0518e611bf228d45078def073203ec69f847d0c3600d40784079807237d46488c931b0a01e46f981d9038637646d3812f1fba016c09c8d3c80f3143c6c280791be2156c50f8def006e0f8415c83990c790ae650f8def07c200e47878db10b7e019462986450cce34bc2f091a71bed01e601c8c91192601e46f981d9038637646d3812f1fba016c09c807715b20eb415e84b880f319c46cb4067819a00246fa80530a1e370c03380791be20ae46f981c903be369c6ec805b185a354215cc6530072287c4ee8def040215641f08db10b7e1784405880d0f1239944088d2f18a6343c1cc80fb01170d9c01a8d3e80f300e46488c93011636c403c8df30392077c6d38dd900b604bc03b83ad0776352a03cc5bf077a078c236846518a6016c3228665081a34bc6d38df71022377447940679b8600240668c91192636140e881d5037a37646f98da700b646b44ed82bb00ce00e416f807883c700e45de40ef819234ba032c445057100ae4918da68013) (ReplayFast.packedGroup 6 0x50212bd0b110a61bc2074c02701d1083e12d8faa83db1ae466741d98a6224ea0bfc6cf02360b9c166408b97ca022a0b1c2ef0f35022e17f87b5061a022c0b1817f202a114c214826105e60764365811112ea219c30e87a906820cf416983110e9d07662628ae3127505fe2628ae302b34054229893b12ea05dc4c0408b92fa38dc0b18159011625c4693817f12ea1f142cb8261070e02ac3ac860f1f9a256a0bfc93b15c6062c0a684a51f5d05660b182610c8a38dc179817f03b2095c226829102b207b44ce415988a614846e5820f02b107b64cf81ed13410a464a4894b1282114c1e990330522250a12bc991131e24fc4c681ed862e19f20ecc645081a0c2412b417f82c60bcc4cd8ae30316053422984a5097605fc18881d9133a267c4d08c1313310766179831104c20cf418887a90a0a26020b1c1ed02c60c640458e37127625c423081d912e90c664cd846112f507b618681ed1bc6058a0f6c2f3068a07b42299033063e26d44db89b3063226920f6c1ed206611840b141ed868a0bcc0f6899d133e268418c899883db0d1417981ed0686076423089b5136e26cc54f8c131349076671b806d03b10d16179893b03db266c571818b029a118425284bb098a05fc4da89b7134a07b44d943439c6e25c2147c329051d0cde18489b883b302ac21a8d0d1a6607646d5432590520aea18fd17b09422fb2045c6410115080e27d8202817f31a478180be84d707c41ec415988a6057c0ac826a86330c5c60942f788763b2a142c6cf1976046c14242ef8be22082165cd87058d0af617f87b4857729743e482ba82ab452c0aa42bb980a26fa148c4fb08050a16148828505950ae61738fce85271a54538427193720154502426b8a0e0f4c5c982710b8a09ac73f425784ae256213ac5d9067a1eac771852284d7129c7fd4257927625ec0bb8974847b0dcc13a423b86122812112c3091411080e27e8a7083fb1a5427d848283f70c246cf41ed8622304a0f5c2031cc1039604c8e4d02b603920b8c171098d07a61ff846c825f190408881a5025d078e1ad835d17e5076600990f8838307040b5409b81363b9c84441c38bfe17b20e0c169029a065a0dac707228506ae1cc846c80b3016441b419b8d961cf483e4199846208b434c402f8a8e0d745b8802e82a7113444d413981060f92099d0dd12a504be120828e825304dc09584b881df068414940cfa01605f2066d00b0309031601e91be817f04941664097814212ba045cbcf094245ea03cc0bf00f239da044c4a909ce1cea040c081199a030c6694081818e032c68b407f80ee01ec2668b0480f3017c05f406788b204440754053991e320c23e8ba0806f06d41ce402f86b62c2a015c39906fd00960ab84f08013014c01780250012083431a8d090cc615bc2e28607005637cc1188152805715fc03c4009805e014c012866300120f746488c931b0a286c0158d090462369c0e18df30ac612b437c8bf907320efc1db86e91bde12e404b80370ac20d9c6d887bf0ec2019c0948d1e80cf00e4097402b9b0a070424a4025805e014c00483dd1bea00946f9854f0056347c03f80891a1208c46d381cd1bb2019c6f8840b0c9e15d46ea8295084636c2033c02f00a60224684807f007a00246fa80251be600ac68f83dd046e08ac6978db1010232dc3c8875f1cc600c41ed8066811300946f9800900a600bc6fa802b1a3e02240608d2e8113014c11b802e80ff00946f9802f00a618246c2402b8a9e0f741158db1033a16fc3048d8504160afc7308df91bde0d5c1188da70af60222012cdf5005e014c00486670afe01fc6d3808b1a3e03147e8802b00a600bc1158db1010600241ee802501dd03160048053005e01fc6d3808b1a3e37d41ee8d85012e2e3c6d8409780a608ac017402b9a1200ac1db840a811715fc3338df51caa36141158db10b7e070468482371a5e07ac3c6808b006e04e2045cdef076e2e9a03fc02f0462014a017c05300fe00bc31a8d09011637cc0a9805300fe00bc31a8d090006177468f408b80a601fc01786351a1215bc1068df700120f740d88e61008e37bc69f8357012e36c40ce85c30116369c2be81cb1bb20a5c13e8df91ba61574066408b805e01fc029820d1caa347c117808a812f00bc03f8053041a395468f8229011734bc3368c91192603040628d091be235441de8b330d1201ec6c58137025616041a48fa0805f361404b8df3005e36c42e4807f03b634246fb85c300a600241ee81d91bb2022c02d81a307fe00e47ee841f10e604cc84440979b0a033c03f8df700a600241ee866d005e36c42e180971b4e2bec0e08d090332022e68f85d7011506661358d450686095a04bc07f0ac6014c3368df700120f741178f3d1a5e0e64752878d0f2239943af81291a3e10046f780370ac20d9a017c05300fe361400483dd045234bc74c8d1f0bae00bc04b875d027237bc1fd80c51be104e672f894c819f01fc6fb805300120f7410981fd1a3e36c42eb85c301172d540944089839a376414a827d019e34fa03fcdf71bea16f4029800907ba022c6f985790c8e1554405880d0f121fac73280890272342401e81991b4e066c6d88ea51e92188c697807f081a35020cdcdd50ae615d46fc8def039a3a1c6ec82951a7d06661128db11d4a07b209cc0891bee00241ee8555101e1d7c4068e65096a))) (q (q (ReplayFast.packedGroup 6 0x63c2468e571e32062427386fb042e038c00c853d022201cc2d984c91fa61af40f680a510fe09ec46c40e38302054c35782e505f63c6438483051806019c0c48217078a038c2ff82a315ea380c389833104ae2a9a17dcc030bfe019c35782a30c622bd4180853d022227042d9427b8a06216c78b8e23111e302445a42578dba12fc26488d500ca095c6eb8df11c0a383c33f82fb0aba3c9a0c9c20d03133ce41dd415385ba09ec0a981891275054e0a9827b05ba064c4bc415385ba09ec3bc414589a20512032c06502a502562fb809482a7054c56b844115c9080e2fb809d0132080c01b82ce84d702740ad8ec08407027480741bd813209aa04ac037012906060c0830300ce2d72090c34b173604820c0c18103260b720c0c18105fe256c45388a915a906060c08a9706a206041818067037a0e2445b41bd83020bfc18581bd111a223c56a8944837b0bfc0de81810646080c1c4c18f12f1080e37e8f3310aa3b8c4bc848d0406019c07d862915562b542a38925122a09e42ec884305490c8e4d8892f125a2b52185c0a117d225e20c0c18105fe0d4449d862911062b52083c1071dd506060de82ff061612344bf8be903020284141430b82da06f417f848d06462f420c0c18f03020c2c5f48aad0c522aac3aa80990232008c1ae8111223e10a438c88e686930b241df909686470c0c033818f099a2fa407d8b8104160cf20f6c85103da031c0658d1883af368c67981d71add0bfe17f827b12f90bfe1a882ff04f624ec00082dc85ff09ec4bc42dd80ce2bda0dec303037909ee131818f00ce2e02134c5d904f645a20dfc6cd099216a20dec067064505560df8ce8823b1afc34a8bcd2011019e03381551fc20a64181818903061cac109811c82f713d488a406785d205ec18181551a4217e439587090e1609a41c482972252069421f86790cea019c14e82ff0b0a06f2141c4f509e629c20bdc2eb05d20a0c0c98ee50a42130c1dc897b12fa05ec1fc428385ba0a0c17482d3066215ac4be83ef083a1afc4c042dd82aa0c0c050860305ba0d2420642dd80360552141cba502a90606181809d01f236420aac3cb05ba06244f58c95031209a4181837f064205540c081a3034206941418d0f0ff10b7617582dc820f03f4083842c85bb0f2c16e82e904d20c0c201841112fa000449d4403880610464be893b12f202344b58972880725f449d895b221a44cc4c043cb85d60f2c1a8c32103120c0c1a843cb85ba0f2a1f7c2e314e90f2e174897d07de32f41e543fd821205aa1e5c3fd145a0ba418182d312da259c70d87f30fea1ff47c3859904be43043f4871507950ff61fe82e91276064c1f7850f05d20234084853b12e50fe612f83f887fb0ba416983fd128a251c4a5844f0b32100a1fec3ef05d2042419883fd0a7600044bc43fd8e2214cc1fe897e87df0ba44be845f137a117c21182e9011a28b4169896d12ca10444b083ef0a7620d40738b4488bf108c174845e8823064c1a489a3135626bc12f841088bf1b04169845f139a273c4e989cb0326442c073853b138e111c59f445f811a0b4c4bf897712f225cc898819301ce14ea211c2e912fa0ba4169895b0d82108c6f387f30ffa43f438d86e4885b204c7264423953a10762cc8fbb1c35104634a85991ba23f6c6e6440389ee23720dec1bd0806239440f439387220e4c233440d8e560a5c11141bd880633a40de8cf2880734044728d7c87fb13dc8898a3705c626521fccd61069237320bdc59d02f505463a5815087e7088c10f81af1d650fc659786af0abe1b241dd86cd1f0a0a8c1528c4704f2277401086e2805f14d401743ef92da1664208403b807a00ec1544337834e068419b43ed8d620aa21f2c06d17450f8e2ec865687b710e455d42a3834e06841514155864205521ecc27716590f2e2598dc2877f1a2c07382a887770a1445643b5850a225a1d8c28517cd0ea61428d92873b0b9c57c4389850a3f52153c285054d0a9614282a485530a1415442a3850a0a8a150c28505410dfe2a5876a86e707ec3a94345850a22ba1a0cc690fa90cf665d880486130c243504337850a2f52045c08b17610c663668fa082bf057c1f7430d850a2ee217fc5650b690aee05e811121210a16186815e81ff132c07f415f8b72057c18c4225800a2a8a0afc28505e608940af8337062e096c3a24225a1421bf40af82f3044a0bfc19e8a5900023b4c15d8fc716a50cf637e82f3091a294c77c8ed314420c7e3458208844b0bfc4e1415f82be08948508309157e3fc4188901b14090aee0af832f0576354a15ec683109d0a1e246897c850b08940afc15f063108ee55f897882bf08ec184815f140e0c2436582f3129e0bb4413868b1e121bec769415f8612281c19e823b057a13dc24683090d9607ec17989b9140627fc4528e230fe61fec3e187b304c22bb41a0831106260b4c4f78287129e133407d828502361bd424d815f059e16441b9858500d635d44fc85b31f8a1d342b189fd014a12446d2423b863e08ea007c00f00222092165c2e10dae169c7c28c68850f0b8419485f70d620a1c165834486e70b8419485f70b561cd41a2c2e106890a3e147829102210d1660d83438d4a40ea18fc33d063e16e219ec32d1fe2428218fc2bd0632001419b431983f63c1a177c32b1c5d0a463208fcc81ff0b7c08d80ff00e2) (ReplayFast.packedGroup 6 0xd74278814716820a8c5d2800f005e0924159402f910604442a58641005e107c7fa80a50852145c3f78ad302e60b7408988aa85bb389445440498092003a15ec823001d0ace03b8e3512510a8e5d28077022200442a5853d0a6a006428c89c10b5e2f9403a8641005e0a3c7978233048a0bc4373427b861e22ca138caf5001d092e0528c288493180c6ef407780ee21aa10bc11106b20d74050911c8147019c007407780ee028c0ddc285167106a60fd816680ef061c0c7807683230c3c00740778222142459485470042092c088835d06b6003c03b81e3083e447c1248237042d01de0c8800f0376028c14280fb032a0d6445081110a122ca4214807704e21b2c13d821f0a8e152c29a8b71035200ba13dc5470a9614d45b88d5b005d09c613882210fde3bd4151827b110d0a8e11087fb0f661fbc141811106ba0d6c15e88ab117a0a8c3bd80a51afd09c644788b511f224bc1598e1f04e10af638c8dbb120101de17684cd02220d6400885430a6a00643028bdd0cd601dc15e41bb81f60bb41ac80a302221424594801106ba008429e8535003211542ca8405076a114410681bb00ee16cc37342bd899a3aa46ce421f843e003a127c32f064a354a051c0a302c3028400740a3845604440088161083e028c0c88457099a0bb407d88ee8147007400880a300ce093c46142a384421fbc5698ef504f60f5473c88bc84f70044010801d0032220444a8bff1131093e11581611852029420f8429003a0044051806706b2228408885091652008429e801905da03ec1da820b040206ec1278311065e2eb40868883202209c63d487ef0442147445a424b84f20bb407d86af054908ae00880210a960aec20a4161803a00440518161046e0924125821782220bb432080670a122ca41928dc71b5207146ed416183c603ec17684cd022200441ae81611c7206444774161842e10a407d82ed022218dc2368c43003a00440518067022218dc320835b099a142423a84b90c1e0d644508b2906ba04ac0128b650df616442af8161045608843f787f51dea3e1c1e8825f0cb508ae45a86c7125d05860b08221125e245449283e3125505863f787f51dea3e1c39783d102c2196a10bc42901f60bb408886410c6e183c00e80110146019c1ac88a101221424594835d08ea12dc35e8c6d188e0644012806b0df6085c110888f116a24bc47c825b05660b5439942218506144a10bc7ef0ff63bd43b3872f07a203640b0c2611201052e31b841e827f0ffc28d40a78442003e14280a71412003c560894e81532c846f3400f937202a44a780fb001e058416e8a050002052c3f78ad3027e281c7a68147042e27dc71289ee842f03ec0b588b31c960ba47a186350072005209fc94f001e02a4502813f13fe052c3f987fd1aaa27ba09fc2dd1f3a04fc503800513ed052e16e8e231bce09ec4ff40a9801e28144dc8161129e0b7c08d86d701f60b740008f6902d604ec26580390652290a007c161042e08ac4a7848d13fe0bd450386cb099a03ec176834504ce26e40548a03104a003c01081b1076902a616e8e230fea3e1c3f88e490fde2b4c27b8261089e27bc44f88a30626389473c830702960524054825710321c7c23f42678d622c3c154422b82c227dc151894e842f058416e848d13fe0b8417a8a0709ee388c3f88e49066e1b744a788a502360af435886a50652054210ac57102d5058650480a7814e27fc16e848d02c2085c11589f702c2029c4ff810905ba043c0ba81470f9e281c35b82148457029c4ff813f129d085e0008a04827f042426088a105d22fa40c7862922a60d6409f884702e908564b1908e82c305844dc4175850a308a0b0c0a713fe0a1410b894e821f0a141fe40a7929e043c50286bf014e26e40a6826705ba3ee41888f410455043e4a78215014f0b7427990ef13de029c1338b97129d029e16e84f302c227dc28a87f11c9209c4345847f06ae448401a87f30ffa1fbc1ea8ef515a636cc18b889f140a1afc81386e109b61c1438185530af2029c054810f02e909c616e84f302c227dc28a87ef1dea0c5c0b68267140a09c48138a070df63c62133c2dd129e099c175894f030e26e416e82e500021abc50242e585ba099c4a782e505d70bac00082bd82360b7c07d8a05099a0af462342eb929e061c4dc42e5940e253c0c3868b13720b7427985150fe2392423f86fd1dc61c5c2ac8357224200d40b089f70fde0c5c6d983d50f9e3d042de80a70152052436286c3113e3ac2133c94f030e0b7427982e513dd05860b0826713f20bac742894e84d313cc13442fb84ae1c5a175c9ef05ba43c44dc89eb129d0b9687789b884cf099c16e84f30a221fd47c387fb0ece1fcc3e184490c8a0e64287825f0b360f9403687e901b20d7c1b085d5012212444fd42678732099c03d895119b9099e50182e505ba13cc225871905d2099c1a9831d13dd0b964f589b885bb367c50042d9850a05aa15ec2a913ba302a151c2eb050a03ec0c78e4b099a124c4ec833c84f73e7450342638ee63e9212bc68b0e2a2eea115cf4f140d08a605082d8842f03f45eb41b7836e0b32080c4c10201064e115822918510406080883a83131bf4769418189ee1bf415e871682a713dc8c140e383261caa033c181060a019c16e8153174a098c172834d06220c843578af5180618c47c285ff05f6)) (q (ReplayFast.packedGroup 6 0xd463d8800e869f3944007401b8036003a124c249001d0d36579800e86130c24007421d843a003a103c207001d0d2e22a800e86770cec00743418d02003a0e7c1cf001d0cf61e7800e866342cc007432b8a76003a191cc95001d064e0c9800e830b0614007427f84fe003a190cceb001d0c7672b800e81c7038c007430f8bde003a106c20d001d06b60d6800e84030804007420b8416003a109c213001d027604e800e83f307e400741f383e6003a0f8c1f1001d026604c800e861717a4007426584ca003a183c5fb001d088e111800e860b180400741af835e003a10cc219001d0c0e238800e8603180c00742eb834e068407d82ed0541063e175800e802b063c00a42ff81ee0aec06742298452003a04fc28502c9026e04f809a81e703e407982ba85e3174405e41078dfa2a5a008c011020d025600880948407004410142eb80220fca174c01109110b960088e2a8173004405c41518022054216ec01117e10b2e00882ca817f004405f423d802208f2072c01101c9026e008809a85a300445234037802200da067c011019d033600880cc856700445b642b180222f6a151c011173d0a4e0088340838700440e142798022172a131c0110c55095600890928497004439f4249802217d211ac0111acd08ae00887c0844300443e8421b8022402a10bc01115b5081e008874681d7004407541e380221cd20ebc0111d25073e0088254836300442f240e1802203820d4c01118e5064e0088ca2830b004468d4125802204920c1c0110e9d02ce00880b282fb004461f415d802218e20aac0111049052e0088f0a826700447ab4121802239ba088c0111c99038e0088e26817b00442a640238022008a053c7cb1c920482050c4cd0de901de1058e6080eb075c36d81cb02a9019e2fc800e80ab1b5c0d181a70656048c168403182ba056c1a7800e805f086c00740219902003a00ec1fb0316451a00cc1130626098a00ac2e9050a019c5f48f4f1c9603ec2778039002a06c40018f808023008400e83590022228443e401180220dfc00e83591142028c43680a3003a0d644508e11005e065c02a885e802300741ac88a1003a384429a8031005e007403b853d01422edc25e801100ca16bc236890f040e24d2008c01d00ee0d64008853d0a6a006425e807500ca16bc2368e0b1c0a343420f8781073e183c482890b04c20342050c0a30a6a00c42a18605003a23fc47c88ed11f6383470e846c8063028c00e811116ee38440188197017a007408880a316ee3844018819710de05345db84a50a120d6c0c28739100500c600e8161021d00be03b88e0804300741ac86b721550076010801d17ca00bc03b887710f50086088801d17ca004400c89c100ea14d429e802100ee16bc2a3802f0d760d647098d151c120e7c733890c8043029c00ec02f00ee04441ae80a3029600c400e88ff11fa23d447686950fa623ac4f6802f0146007447f807711fa23d434a803111da151c29a86bb0a86181479588fa803b00c40a58111003a00841bf8637083e10a411087fb0ece038c0998005014104ce08886371852029420f842906ba27b403b883d1219038e0a58031003a00841bf80e300ee2464002888881c704441ae89ed01c5008600e814b00ee00844998005112608ac43c402180ee00bc29a85470d76008409982611ba104ce010802f0a6a00c42a18605003a04cc2ec82611b9d04ce03b82931231008612c802f0a6a00c42a18605003a052c0c9844f220a1fcc3fd87f50ffa1d9c7c380210bb22adc3f4860f185208bc0528dad039e035a010c07706f2246200ec14b005e01dc00e89351272064c5088599181e0b6c6f288bb05be21f200ec02f0062246c4908077127204441ac801106ba008400e801906fe27b444a890f184a355a078c1870375038e0a588cb0fa62362068c0f116d1028634a888a80631c042a18535005e060c30385d507ba01dc008835d0142085c263803101a205f449940d18a8e01dc29a802f0d7614f42d78e671c2500c621485350a7a01dc2d780a3005e052c0c9835901c60a140be8133056237cc7038d230062144c5e987f51f0e1eec30780d1185236d411f8dff066a385447f4193805e13cc27b892082fb052c03b802f014623f4209890d04c217020a5c14b02fa060e6ef800e82fb01dc017817d125210c42a385350d76052c2a18607042e16dc3c08e1282fb1c040a5c2b306fe245403b8929005e10c449585470a6a1aec2a189250c0a3caa099c02f0b2e0ac2071c02f00ee394c49940a78222116c0a5402f81c600bc28780770222238404688d308a61ddc4354073812206ea017c0a300e600bc08880a7056604cc2278429083e183c31b88fb112624dc6d9891e8267029c03982b3005e038c47380a3118623641108db30fde183c12583d481c701cc44140a78492003a039c00f049201cc088818b017a44b40be4073814e003c033886f0df600bc389811106ba0d6c1bf80bd12ae109c0f1846d1186237c13080731a8e056c071407382220d6c1ae80bd084e08ac1bf807706b2004400c8235142201cc09940e38c1e151c010827906b237246dc8d3b0d3a01dc47088e705b622e2053c00f061e21bc0c18195030e029c390806700ee04440088019017a255c178807301c607b2053c72b053e029c0c9822282e705340c581a8805f1c1c088850908ea) (ReplayFast.packedGroup 6 0xce45fb80c881d328845fb82af03ba2c4a06ecc2b01962c72064c0fb12b5014e0d7804f05120a7c14a828508460e640d084e7095212ac10581f9041a309c394805305fa0b340648c7518ba2d7c60882af144a07fc0e583bd166103260648c8302722d42064c4a909560b3406480dd0e2a03ac09c8b4b01d22d0a075cc57180e03a61578a3081bb32a409c8b6081932d3409c8c6a80c303ec1fe4053809e0a7c2738285041a1ca414481f9184e082c14a83990192018402940c9894e12741e3804f09d207e410580470342139423c805b004608bc04740618952127437a8061019204e45b08b4d16b6110436f8aa0819312a425582cd093a1bd46548c6b18ae301c6528715055e1b7c524406198ca321c0e68c0080a7013c14a84131965013e0518053052e12ac0278e4f00c20a2c22a8253057e309c6178b9918562c644b782d501d603a2027c28509d20bcc14284e9009e0324613404f80a6018401e828b034211e40ce8455057e233c5cc8c39185631045ba80dd006a0d5c0428cb70f1a1d24027846c81d7001c3b4406180a60a5c14582850732068403080ed184e067c467800303920ef40758ba119062dfc6458c85006a156440883e121761e32075c25901460a5c0758339143103ae0d084e709ca11dc12f8a5701d603bc2e941c983922eac0ef8b9c83930684467836706d231640e48bfa86d3129c25484ab093a0da45c281df16f90da6888878d0f2e1cc41b481df11c50da663882af18190d9e0d0803d08f211c20cfc4e900a60a2c0768061007a0a5c2728479095212ac22b80bf10362abc16640ed850a13a4064c25302d1018627384e900a60a5c07684e500c22d340ee83f080c306b4029829708f20324030819f03ba071c5fe419f963e071458940c9967a031c5c640538192014c22a82531892000c65f8ca906ae2ecc01a8043033e2cdc1b3827d03ba31ea1b3cc2708f2317c06e8367171601840e38c1686cf0674042881100a21d420cfc0c900a632a422a8253184e31241428003197e15645d98035073206844678b8b10221e34732836906ce0f8465783bd197210bc06281df18f604d420f40c984161152029cc4d08aa094c6138043050a06840298c830006329c2ab871504be38c4405878910222e0c23c88cf00c22cac0e38c0680a711541428399033e2e84029861b0f6e1e2414281a1094e12741df83c3190a233c0648b7e877f094c6138285034211cc253849d0146000c0d78c8b08b620442188b7f119e0f1a0cfc55d08aa094c61380430342000c1e8819f08fa1c542df842d119e2d9c40887930eae0efc2ef83e10ca22ea41de8baa885b11e458680c716ce01840e38b9484a7108c12943d188aa010c14284230342139423984790146000c10081af08be233c22d902507a20ef4216847180b611b604c8022885b10b461344618b1e06ca216c645198210b45c643d188e6127428d83d11961117e0518473094e12741e383c30862116e12d825f1579115e0768b4d03be07145ad91ad168511561428ad088832d4438a8b60827315641f38138886319942d181b2885f32a465f8559197e19445c5842d8b7e13a440887930eae177c1f981c907dd108e0d084e909ca11dc25384a909561274051816108120a14151832101f60a5414f8289085a0f1c37a80c5084510b625484ab0b0a1694211c2cd07fa31fa15ac6d9056a163a20fcbc9172211f45e5430d81f60c32209cc75039a3042034c4ab094e11e403441678136059a070c0e10039059e0888166882300e4020813a86b30c5c70f835887cb1b2c2629015042e1bda1edc4dd18690f5e2ec85bd0bb61f9c31142fb8e0e05f439242f185a60bea11ec3d708e612f47558c3d0da608f4075884884d71c3c1ed422982c209aa0d1c44d07c906460c8822880c3068c03041bd834a0bc205ac0b5037905c614281708563142415840e5813a0392184c6cf061100de0d180368527048c149440d94d2023452f420f9ea20ffc1328be500f6083a201cbeb200d063e1248265031d0ffe5f2897083fb1f6c0fe8333223105d60a6818b02e90ff63ff86431309057e369815e854f152435d82a680d301a401143f988c23cc426184bb07f21dbc0b0830708150fe60fd8161060e099411143f39822305c38a8c0087df139c27283ef147a321a136cd091a2a1c5468941ef88820d8462782c8800f1e243ca826d04de001c29481ee80c3021c030802287e32c1c58484f087df32d465984f085e315fc17843e394b2295400089c281431b3c05042f785ee1d8c5698f930f990f6e28585cd20f90f465388445085e2baa1e7c49f096204f21e2c3cb078a15121e5c445088e2a4a1e2c3cb078a429c2278ab2878b0f141ed43cb95262ac485383c5889e10ec55c43bf8ab2178a1ddc4970cb90ee61af83b19dbe205a1cfc28502d10e261428c8486ff05341bcc285069d0d760b083011725084e4bd801584260054251821286b31ea428e42f3800605a2109cbe504260b8e142800884270d6c549835905c62a6c61d89cf153e0bcc0008d53065e1fb47a782df141a353c1098ecc85c72acc1718ac886b30bcc07d835886b703ec7db82ed07e1003e6b1800e84f709ec00741bd837a003a1acc593001d09ae135800e8407080c00740e581ca003a0dac1b5001d0d4e1d8800e8117022c00742a38546003a0e1c1c3001d)))) (q (q (q (ReplayFast.packedGroup 6 0x13140fd851917ca2b8c80a8e3b1ea2009c00b853f003e0e5c01486690ce241f43a0908309c20adc0934029834a068400f80170d9600bc0188f5d068a13841708126804f3d44262901515c62f9428c86cb03f6142c1f282171e121bbc2738299032a009c014826500f6026403c803319a2075466a403383b634d2014c027098a2b8c3658f0903f60f9480a82170dde0a640ca829709ce1464285809900f234aa013d015042e13143658f090e1a1bbc35880af049607ec1f28299032a01dc387814b052e13bc7a883f9091a0dec5f2872d014a00a4019866f06a2026412881b901b601ec6c6802719c2338c67380850559009e02881e11af635c469c8d77033a0214752802717bd00ce80a82170d963c2438686ef0d62081a014d015042e1b2c784870d0dde1ac4057824b03f60f9414c819500ee1c3c0a5828109de3d445f28207014a01ec3378351013209440dc80db0052076c0ea8cd919f200cc67a4029810600a40e98db7010236ba041cd0319b633dc019c033010302142924077844e3a6433a406981c205ca030c16102e5015e14281090641014e231832d0e0e142c39485d50eea183c3a08a4b09521b4436a80b109e20b948aa404f850a0bea025c2df010e104409d804780ae008a004c4e900b20442003c11b047a31e2001c003050a013a001c003009611cc68581a108ee12a4255849d01460a14029800707060fec0f58307054600241db8047053e0a2437a806901d20b34030406989d211e402d858900460dbc68781311d5e32446588c4d18fe0ce41e240098006001c2398d0b034211dc15183fb0706014c14284e9094e12741e48585064212a42558289059a0322003c00308e6342c0b08003050a001c3898575095212745098047053e1bd404180810011011e001828508e6011a029c003009611cc6858575034213a423c836b00ee014c0fc8a13076601a4118822f03660dbc0dc406989d2022c11b836f00d1022e25384a908c1020e23b84730d763322040c7151981001e1428007000611cc14f8046800f013c003405388e6342c272836b0416101a027c00308e6342c27482950641001e001800708e60a24023cd0b09d20c82003c4730006342c273800704b20c0c02383fb060e013c029808118e231bc32a8a9c8103011c0038259009e014c05184a9093a1bd41fe80fb0549014e23980031a16068423b82a3070635d42c280c90549013e23980031a16011c0d08477054612a425581b6808f11cc0018d0b000e1394023840707662cf40658b62808f11cc00181611a15001e001804708e6342c27380a30606013c6178c33185631040fb8006809f11cc68584e7060612a424e836b0416284c37a816f1541011e63f84e9189a082c0b480a30baa000c02584731a1613a427284a9093a313410581f91426022c37a834f01f6018414981968007108c142804f052a0a7c14480a300a6000c0238083010230e46198c2b1986023c1f38b470402001e6138a5b05f20b54003879e811f03ec4cb408188460a140278295053e0a240298003008e020c2ea81af034213a423b808103be07740e283ef07e6161405e80bf011e07cc0d940bf85362cda047d1ad048e206a040c423050a013c14a829f00a6000c02380830146023c1008c270146023c0ee80bf156a020464180c716460f841de8c84817f0ce40ad8bc2811f096c2ea8ab503be07740478b57194a2cac1de81fe811f0f841f38b5916b60ef45834083814631946178c6b18f61c540408c2704022d341f3825b156902064eb82f88007013c14f8295050a139c389872903ee000c613808118ca2d3404182f90a4e1e7a040c4e7009e0a24142829f0e52068423b80e3052a020425484ab059a028c04785a500c1023e05184a9093a1bd4030408189ce013c142829f0e52068423b80e3094e12742c280c4808f013c1448295095212ac040881b059a011c11c8c26808f12a4255804f052a0a2404082cd0556014c14f81a1189a011c63d8c7518a219fc060826f159e1e6463b878f0efd011e0278289050a0a5404080470186322c00181e5095212ac166881b09d2139423c8245011e02fc07540c783be321a061c2ab008e030c62e800303ca12a425582cd103613a42728479048a023c05f80c681870ce40038e7a8103014c0d780a3009e0a2414f8295050a068423980c3184e02040018c8b197e310463a8c5d067224740ef8b5314b6288464c8cb30b4a0abc0d9824707e5030e02981af009e0a5402381f7188231d4618847708f209fa040c053009e0a2414f8295008e068425384a90956127406e8081169a30bc06088d701862df2060c4a7093a0f1c02d8bc5177d02060d0804f008e0a5414f828900a6037414281e5043a06bc253849d018203140d08477159e161446b91ad049202f42dd808103ba2cda063cb1d018e2de2075cb23018e2dfa040c4e5094e109c0ce8e170f1a1e3c3d18081014611cc19c82f914a2294c52b88c10d2e1a440ee88010c2e2cd2060c1a1009e011c14a829f0512014c06e8b4701d6235c8d68b7501822c62075c053009e0a2414f81a1008e0a5406e84a7093a03161e380fb0189037605184a9093a037437a806101d330bc4718c7081bb079410e8acf0192079412880fb1a1d032614280dd019230cc60081c7164503766178bfd038e2c7a064c0a3019203745a540c981d2) (ReplayFast.packedGroup 6 0x297c463817108a60f4c04984bb009a0ba47ff41718196060c0a88055000a29940468a5f08a60f4c0b0818902e1015602a89c4831313bc68e415194d225c417088c70dae046c18480fb099a09dc133832902a1060e81b8a6a81c70ffc532401587fe25c405180cb002a29a4071872d157e2e5c12741758d9e0b840918c6902e905f6065826114cd038e071818712e105d619382030e960f6409640e381c61234065897117ca29944e2831701c605d453587cf118a23245318147107243c46d980fb024e288c7a08a5f0d8a1b0c1eb831f030105d61ad80e282d7083c04b40e387fe032c00a8a688197028c52640518bb61a5c0c0404589f61a54065401594ca01444e2800514d6028c39680150c8a299402889c5000205ac18b8d5312e203ec0dd8f4f065e32ec27680e3094207a488f401594ca00540ba80050089005602889c50e5a25c400a8a6500023d3c03380e282eb014453289e70be6121a0b5c64514ca11ac5304051829a2994463846f062a0144511404594ca03cc4e28a6314ca2f04022901a8097024c0c3841501e203ec0254121813a11b205fc0bf138903ce34a817e817f03cc53280bf07be379a05fc16b14c203cc0ba818314c601144888de70ff610e43b380a306220534084805706a204842328091013202fc066833520090116188831502fa1a2c051814d021230648558121094a01144a9800d1446231c049807a83071a544c8817fa03605f627b8189066637120bacff10622299480d8a6c82d703cc0b58a2300ab01540b7c14d00a105ae532814d14c213dc6f380a90fe21a2c34a87cb14c60424855839f06be10e404881611c86297a079c0f317ca262449f8695003a062c07381fd1e4a26447248b49106a3e5c4af40f382ea2712064c41501e60322028c35100a105a62cd844d215103360a680cc8163026405881f11c8d030e516844f04be28bc16d85990a2e0eec3f985d50ffa430434580c282cf1a2c1dc416592ba3fc207ac11501ea05020adc0a316e60c5c4c0831706260c445198aa3000203ec16f81bb18da080a0a2c1a1034a064209fc2851d6904ee1428f5882730a147bb4011850a004202fc28500bd014e1428052825f0a14776412d850a063a093c285064100861428020814f0a140534121850a0702086c285121103be14282d081db0a140da40eb850a3cb2006c285001903a6142890681c70a1450640e1850a0d3206ec2850e6d036e142819481970a147fe40c9850a2f5a063c285024103161428dee81870a1439540c1850a324205fc2851be102f65178001137901d61428074815f0e74116817e81430a140b5838d0641026e36b832905be269a04bcbe512f5023e08c80590281022e1428632810f11cc84f8c67079e13040d484b8808f00e4043804681131ea440e884505e20cfa042cda91bfe07346ed408385ce0282040c11306261dcc28e407f8e32134c0a2407b8436095203cc0fb068901de1748ed7004500467a980fd1142004410a40758136059c07c816a80bf05ac0b2915302210146049803280870ba42124033829a098a017c11b01f6311a014c0fb0935009e16f830c804b274c0008aa0803f069c15340178c962962001d0150006009c00f80170d9607ec012802f029600cc3758299033606540cc863f02c200a2019d015098a2f9401380170d9607ec37b81bf1daa161414e846709de0c8414f8074805f1c3c0cd4025a02a13140018027003e005c365917b0c821d0483e82330e1e1ce41c9814a8007009c00f80030d4a1ac45b84003806607ec001802f0446131428d8027003e005c365874120fa1c3c11c823f02c20094375814b00530e4c2c74025a0fa13ac00f80170d96131413986f7046a0acc2c18a3a8007131401386cb00060a5c37b4003804e15cc00f822b0dd6000c262851b1c7600cc00b81fb0d661a9401280bd1daa15fc2c181bf09d61dbc014823f084e119c04b84088053009c375801f0ae61a940fd84c50a3e00cc71d8003004a02f40df857f0a16448c2c286cb043e010c03f802900a225bc0fd879d1a0e0ce468440518f3a3402014c119022a2f6401140258a1614e4387826b056613b40de8025043d000e013801f002e07ec04480510f4e00a4001862e80a3009c36584c50dee0a5c044803303f600bc27382411efd00ce013801f002e1314019813f00bd00ce0fd8051043200cc26286cb1ad6009c0fd812f20fa0a640ca405f82fa2c9a019c1fb00a2086400f8183047e00cc5f280788067007c0c184c50d961bdc0f1803280a3009c0fd8051053e0652028c01f00a2131436586f7004e41f476a85c50295014614b80268067090483e40298ba21714017402797ca00a401386ef00ee00a401386ef003e005c26281fb09d6146c02884c50a3613bc2738029004e1bbc1b9801703f6142c196832900662c9c599813f0642448c895805f00f301ec0f6403380f600ca03bc01703f63dfc83e86f90c5e090401740518d3208ac320833108cd00a65fa8029098a1b2c6b5802706e607ec71d81e717ca00ce4bf879d04d900c60b0840880532fd43778259004e007c00b86cb098a08ac2d982331daa160c19684e10e7238ec086812d12f625c449d89750f3a0bda013c6ef003e078c0cd80170dde16ac2d2801f04560acc1208bf5098a0dcc71b8b2703f600bc13e8c14803f2f9443340178d96)) (q (ReplayFast.packedGroup 6 0x984003844f00a60b8c24689771c461fbc77a8bff13021fd47c387fb0f66219c27b80190a3a24ec188814d00f61d0c3078b690cb225cc38a80fe80f7053427583510162033403d80a5016e03dc06a8091018d01f60298007091a25dc71187ef1dea2ffc4c086cb0ff61ecc03e851c80a725fc00382e3017e0194227886510d20be43d0805313020e2c363831512ee27c42798e2312fa449488087f10d5e184430a84d70df61c0c3e5833b204220044b985d506c5014e003886700ca098422782f512fa0b5c28b87e50fe624ec3fe814d1ebe014a05fc271057a001c4c0897d062a135428e405f93a202a44e9402b898203f47a9828b0056017c09580e4805713048a988a100de0584015404f800e01e47a9868b01fa1304155839f028e053c1da9165018e0464676806f1d2e1fbc3f98ad30ffa38947cb89d0800f001c4bc400d84ca0192003c007001a2b044e6400d801a1eb43fe800702fa05b40278a950ad60b6c06e8a89017e0e8c0db883f00c903767a988a10d163c540f040bf952e2a543d687fd0f5639240038d551e4a28ac073903509de049a027c00702a2019426686cb02fa00343d78f870f563b8c12d88db009e2a5c05f8a2b05aa0c4c0818113028e134c26d80fb05da049c53983cb0bb21c5c12b87f6817f07d4003400d82fa00344e680dd06220c4c51580070dae03ec16f8203017d03760be80070a3a327c51581f515290036560800782fa2a6406e800714560d6411d89cc800f25e4074826501d2001c53f811b01ba05f412d88db01f6024c0258c47139a0674055810700e203e40378023001a2dd207cc0fb0236311c36782e7099a099c07184b9011e03e404186a5087e074c0ee814b061619da083c0ab086a0d5207cc1db0b421432074c00714fe2a640d48107152e03740be825b00ca07c40bb8a73139a02be0c3837e800f0374266811b05ce1b3c284800706963e24413856502c203e4057828d028212b407484b881f305f4003834b03860372003c17d15320374266811b05ce06a40838a9704b6236c53981f1000e03e40a08039007a0a84154868501d204b661e812c800f05f412d80dd03522a5c54c810714e607c446d8007151203ec06e82e7023613340a0806b02fa096c0d48a971532041c53981f11f120c7c0f9401583c606c400a41f38b2213e40ed41f189fa0b9c3678065079617647c488270b221a2c32e884d0e2d06a606e817d153206a44e6835914562cbc4bc41bf8a1201941e580d7014a072425c8385037e06c20d4c8db019225e206eca9512f2037454b81a9062206747f889cc81bb037461d89cc835305f412d8a99201221743d98f8c81bb05b436e856b0602058407d80dc8327408c032409781ce05341cf4065812e01940c3897a812f01940a6837912f6025c64e8064812f025c54984691aba111421c8ae0825f05340c3812e81ff06a440c406581fe064c54e89cf012e01920f6c4fd20a1021e07e80868013138c00441cb8d9e072a0f5c399070107a61cc837c802b0f0400a41e7878600520f2c4510029078e22c801483c30db400a41df86e200520eec3ad0029076e2d6801483af0ebc00a406f80de0052038c0710029075625e801483a70e4400a41cd899200520a2c1450561072e09182dc825308940aa40bf81b640d2032ca9300ca001454d4065939e12345458a9301fe388c3fd87b300ca36ec5164065952603fc71187fb0ece1fc472484f305c20cdc4bd82e10d9e038c26680fb172e08247c4849b04ce1a9403581c304b202bc256812909d203a405f81270122019406c41c381f6133424d8f8902360b8436780e3018212e418c83af0fc1030663f8c4d067203020c9c0ff03263c6438382128327084c34589cf01da1a9c35a86af0396064c0e1808d122d070e0eb81c2832724c40c941cb8e0e403407681cb12622dc40e141cb850614543f987fd1f2e40d451641c3838609ea0e4c4a71601071e316862702960b2a0dbc301036d071622e8014838305dc49d41bf8b361f7a0dec161014106e6265801481770e5405d414385da050a0aec15d084d06de3839020836b05341a8802104f106ce08c8120811703ec093808b076a13a40d6808f004501060a68126803b062c0b9801d0082008417f41b1871e0052087c6b716d6043c85584011a2106a60738126834f130c00a410192d20052065c4c108e603ec071811b05be1b5c7e388610452023c08080c6817f03ec06580be8147024c09040178146005a0d2c0a307c506860518324833f028c5a9419d81462dca0cbc0a3032d066e0518a508333028c5294195814629620c7c0a3144106260518a4e8307028c4b7417d814629520b8c0a3117d05a605189c282ab028c52e40ff8146295a071c0a30499007e29b81a1003d032e07d80790f4a044407f8d7906a502fe0518093013e0e7c090819705be1e9202ac38502d1005602a801502aa02fc7de8a6a817f055402a80e3002a032c6f08463017e29a20aac0e31389015602a8a6681c701540718a6682a30bac0aa40e38196038c5328015118e25c40aa8a69000a06c453540e3802a000c1fc850f081901564b88055138a2b0400a405581c6015400c80ca80ab288c02a8015802a29b202ac0550c1e3f3202ac17114c2032c0c1815100aa0014532843b0c8a05f45f2879d11e105c6065818302a201540028a65011a) (ReplayFast.packedGroup 6 0xce010898112ea00cc0208057009a25dc0ea8bb4808300844c089750c32060c2198041000e098424b859b0cb501064ba80211302060c0b080a8806725d4010898106be00cc4bb804d0082015e0d381c50a35013630c8183000e005c21b88631b6643844ad80a512761fbc0918be112a5010601089810c3210cc1c3804512fe0104003806909fe215c3e1859b074101062198021130218640c18db317de24ec0738040808b023c00d8161000e24ec04b8bee80670d7c4ba80211302078414383870866105a010c0331276006c4bf81610042000c4be806106be0114026897700ae042c04c9098809b060c27d869508fe392441a8612808b01840c18021006624ec00d897f000609844be81610c8a219c2ea830f060a0fd41fd8133015625d4026897709f61a5402287e30fba1ecc42583f70e2e256c37d8d1c809b142c2398057183a12ec02681110d52018c1ca815c815701841fd85d506be060c01080331276006c4bf800304c225f40b080ab087602c44bb8c1d03c21a2c0b140b189f61a5402287d90fba1bfc85a4061804200cc49d801b12fe000c4be8161192e25dc03085d5060a02642028045027e0f4c3ec80e712ea2c44055843b0dfd02660c18021006624ec001897d10ce07143e2828f12b501860b08b93037a1024205897501ce0f3421481c501563c9464490188043060c00b895b0dae00cc49d801b12fe001c002897d10ce0ca40108197064500ce0198061000d00ce0c18261029a219c287844f002e256c17780a5013225fc27b809301aa02441cf810500650266177814d0e0e06dc093904d04860a7c0c8401b82da023c0cb801a811f060c0478981013225cc1ae816112ea02a60b981c08133060c0478981013225f4574893b155202761ac895a8133023c4c080690a1e219c046893b02e6062c04e8099019e029444e81b512e9023e2878003150203b40ec408b830609844c0827500d3219c0c18311062e01a449d402185c2072c04a81970041020626087c680fb133415c404782d2005c4de4019800e006401a84f700be011c5cb81bb012201f202fc2ed01f60bac26680170936311c07a84b702320ed409081ad01b6008c02f80b5144d017e00b80071072047c5194047800e006401a84f701f6005c095804700be01f451380911072036c51986cb023d017e0238007006a0bb424680fb01c60bac26686cf0126017c22a84b9011e02040eb8f8881031b3c26684b9000e3a5c28687f12246161c2c68e4901060ad43458311106629bc1648a7c80bf01ac048812100de016474b844b1c521fec1c48c6f0ece0c6a023c007006a038c17584cd00be024401c809900fa1b3c0498047004601bc02e805909ca07242108637035501f60358017000e28942228e190ff61d9c1ba405f80d6001c00c8035091a03ec07184cd02da005c22a805f144a28a42228e190fe61f0c03d84b90d7a1b2c0d08f41146501ee1c28fe30361017e26686cf00d6001c07184b9070a06c474b844b00ab1fcc3e183a50b223e2201ac0fb05d613340b08035024e0cac06d811b0d9e126c1a184e901be002461e803f0546028200cc007091a2a3c71187f30f86005c5188b9701f6133424d86cf0236038c175801914f2037c093834b09d2002403284b900aa01c200cc00701f6133400b8a31093612345478e2305d6096c3fd87670032036c1a187f30f8601ac367811b088a035c05280ab03ea2a145528db30c1e072409681be803303ec266849b00d62e5c0488157024e29e42228374802f005c00c80070556017c2468abf00f6274c4e582f51c460684339405f8032001c02f84c11eda2f0404089d280bf017c03dc081000d017e00c800700be2a3c4e98e231fe21fec18884ce80bf006400382ab187627444e582d70d82388c3fd87b3083a14740328053857a0682027c2bd00c9005e3898019000e0aac07d801702c2049c0978147006a014c2608f1d009e1a2c169805f04b6040a029c00700a60c4c2c58ff31519014e38989d10836017a01ac0fb024e053c0b080e3091a0bac26682ed01160ed425b86c90d9a06b40d78c470546031c0de81eb00dd005e1718019000e014c38a8017091a2afc03d88d1119a29c44e38e2310320ec418987ef006a3fcc569814907b639e203dc019099a0b8c38a8007055638642ec87ef0fe2019477a8e4902a22ffc54889d503420ec4164883306be076c00a8a86802f001c17180530e2a02a400c82ab14ee38643f787fb1dea1ecc5ff801680a70064003805300f629dc360858b0152271c34a8bc102ca39047f8407b80a600640038abf0102271a029c00709ee006470c87ef0fe21fec5698ef51dc61ecc5ff8053157e01ec38b84db0df638944ea815100ca0984068860f0e860c4428e407b8032014c1768abf091a001c70c87fb0f6603ec34582a91a1601ec6dd89ca80f71a2c16a8c6280a7001c70c87ef1dea2ffc3fd87b300320aac029807b0d2a005e551851d1582005a03dc0071c321fc477187ef15a6111427b801901521c5c0f684db0122389407889d080a7001c70c87fb0f661fc477187cb088a006407d84f700a61a2c0548717151a135c7f6848a80a700640038f53151a162c28e8e211395006600382e300a600644be80050152379c49d868b0d2a1c543f8814d12ee1f2c02b8109091e25cc1cf835f088a418200cc07d00ca))) (q (q (ReplayFast.packedGroup 6 0x28bc4538f9d1452388c06487fb0f66327c02980c2800303ec00680211f6600c471187f30f86000424d8fb103710006000868b001a00847d98031088a388c3fd87670022007c0dc825b00da036404880eb073d007e7d9818713a2143c0108e230ff61ecc279800d023600440a082d30051000600680211f6600c41ee81870a1e388c3fd87b309e6046c00887d303720504169801f000200a612d833f0052056a018c18701f600bc180833d02ce06f2017ca770002271a014c7070dae047c68e8a8280433ecc00681871f3a005200fc9d1138e3864222817b0fe61afc3fe89d50c26013a00aca8d0002272a006c011001a02047d98a8f030e2a3400289ca801b003423d80fb003e388c3f987c30ffa0044025849b1f6606e4012801500ca09840108a7713a2037c09381470f9e0a44551402189e600147f49013138e17541af81bc802b009422580150d2a421200aca7713a20d2c06f400d88f603ec71187f30f861fc4724801107ba126c16f81b906c20d24685825b00da068c0068cfc8027000c009801509ea143c02f80108027000c0098014803b26f40578a24802b13342878abf0052011a009c003005e143c0088017006a2892008c01d0a1e004c0d284cd002205a407d848d05da01f4623819901ea063c1da84b7023213cc878815502e204840d680db0046047c05a819a802700440b88013031238643f987fd0376005408a81b2802700440b880750016004c08c80870332388c3f987fd002b03ec7d98143027a063c0ca908b0371004607d801500220cac0c440118042065400a80fb02e20f7470c80110fe606643e18185005b3ec40374021802a06ec0b88aad155606ca00ac01d02d2143c0d28015006a062200ac01d0a1e06942468199026a01ac0b4802100e20052010c4451c461fcc3e187d306c21a2c1d3859101063a9c0c7807f02a9005607d8135003a143c0d2848d07ba008422281991c461fec3b3813700d605a40b8806f02220054048839e8043342c1f6882c802b03646b9825f033601940ed8014803b2f040cc8e230fe61ff40b88c3b00962afc0c78195033e3f2200dc1b9022d000e01089730036001c001897f068200c41cd4003800625f400e89810d7e006c0038183002e256c049802112e6219c0028f41005a24ec188814d0246254c09c82ba800700844b981830036005c4ad800300ca219c0198981038e0b2c070907c8067006c003848d12ee060c0198e230fde24ec0018065004225cc6d983d50c1e029456e883912e900ce00d800300ca060c00b817512b5008600d8007004225fc70c80318006019400d827112fa0af44c080670306005c4ad88670fde1fcc77a87fd00621a2c81086fb204e0c5c0b7893a8063060c0018065057a2604138897d05b6433a016c01b000e039c0848c9b12ed008600d8183004224ec00b895b10ce05ba010c01b000e13d44348865030600144be801d13020c5c3e784d9029212344bb8e231b6601447a087ef0fe21b0c1ea87cb1c92008420780ad06ca120401683ea8043060c00d8007000a25f400e8981062e000c032848d12ee3d0436286c31b66005c4ad82e10126219c434886512ea18dc05a83d703021a2c18e8023006e049402180bb169e078a00ec1830036005c4ad80030325006e001816b0305000e43380210006007449d40038042023c4bf81830a1e006c4b9808d12fa000c4c0808b098a176427e850710ce00c4307861912ea0984223809d016a1bf418b80930d9e02245698ef5200e081424c814702f20d440528037004604940e48059017500c6010808f12fe060c287801b12e602344be800313020c5c27f88591f0e097455b4021803625cc01089750306005c4ad800709ea44143f78ad31f2600cc49d8af102ee106401889810c1e3f944bf4033804225d400d8973000e13d40c191050fde3e4c00b895b029a3f9c0528211085626043078b3a8043060c00b895b0042255c49d4021830600844bf801712b6001c0b6800512fa1b3c17080310f9e065c4c08323065202d404a4031800e060c002897d091a25dc00d897322d21fd47c387f10f96005c4ad82e10d9e176422184f509b2136c1f482690bd63a840e6825d04ad00860c1801712b601040108197001e060c130893b000e006c4b98443006625dc87087fb0ece1fbc01881b1002e256c43383d50ef60294307842701260c8c0868023024a00dc04884df017501066228980806300c4019c0211276042400d89731efa25f4612810e8063060c010893b000e006c4b9843d0fe21f2c3f7844309ea25dc75090970762039c3458031028e42342ea83e9014e135c612869312fa0d1c4c04031832e027a010c183002e255c4ad401b830600cc1e980410092001c00b844912b600844bf830100360584018893b06be05340918045073e25dc242847306ee0512010c1830092005c4ad8041000e112401983d300422604433809312ae24ec18b818d02a6183c0a380b506a201da024c041006600844c0808f00d2114c4bf804912fa165c819811d12ed0126010803308a614840c1818b02b1010601980210c8a079408081e507a606c421089810306001c00b895b00820734367804903ce182c202404983ca06c47fd860f07a610842848867030607840ef89771b6624ec0598fb50171010600381e503623fec307898112fa01244bf914910e9) (ReplayFast.packedGroup 4 0x26c0024017800a01ac00882df1ed206ec0dc80911d2e112c3fd876701b2096409d4009800a3f1c5e080e3026a3d4c34584c110822284239800d000a046c00880090752006c1628016803701641d584b8802f009428786d70db20b0c4c3801702b6021200bc9d102fe2752004cbc1001a009409a84c101fa3d8c4208f53000a004c015828b073e031c065800900b61af416383111e82003e09489d4801b00340078c3b000a004c00880fb05be3e7400a8cbb030a31b40dc805b134e112c12d82db0622331a007cf9d151900360028013023601ac008850f1c461fbc3f987c3001e23a44e8800d026e00c422281cf02b62a8c41985fd07aa2a0c30780a500f607244588427187a13ac1108f18801b001400980fb0019003e002800f00270b7c03c400f9c461fec3b3806b002203ec0068031088a003c0378071018e02441ba400f9c463cdc3f9400d9c461fec3b3806b00220b6404f8091007204443b2806e800b01ac2878011002e229c51780051f3a28a471180c90fe602f43e1800f01f6229c16c809f007205840a78023005a2892002c50f0022005c5178a31000a00744de8445082a2f040c380a5145201cc06940018a1e000c008801700260004517800d146200146f3801d137a1fc45e08e49145203ec438801a801b143c00880170002)) (q (ReplayFast.packedGroup 3 0xb9c035801103a2002401d89cb0d5e0062005c0050016271c00280110a1e00361ad801880171b3c08d82eb099a01ac03a8131073e031c22a80ef09c601c421484b91d2e0e1402a40098fa60d8434583a70b22020a002c0050026024c07d800900de01c409080c68013003400b8009000a004c02580151c461fc472482df01f6002c0e8803d007200fc0138349014200ba005c00d002e002400280130096005471187ef1dea009409b82df01f6046c008805b0036002c16786bd001e03cc201400b80ba002c00a8e230fe239243e5802501c6007422a80590582057a00ec0150122058401781e906c207bc062401b80b6) (ReplayFast.packedGroup 2 0xc0008be5000d00062878003002200040028009157e00340234009800623a40018001000a1b3c17384cd002200240378e970ff61d9c225806b01c603ec02c84550122036412c80c08013000c000800505d6028c07d800b000a0bac0048071018d0026002848d0a1e38643f987c3088a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28210 : (runProg 6 (evenMask 217) (s28210,get4 s28210 0) p28210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h20 h22 h29 h44 h64 h78 h84 h87 h90 h93 h110 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28210 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3769,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1127,(R (R (R Z5459 u22 22) u29 29) u93 93),Z1127,Z1127⟩,⟨Z1988,Z6366,Z1988,Z1988⟩,⟨Z2779,(R (R Z7816 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R u1 Z195 1),Z4208,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1337 90),(R (R Z5734 u29 29) u93 93),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2177 u44 44),(R (R Z6568 u64 64) u128 128),(R Z2177 u44 44),(R Z2177 u44 44)⟩,Z2916⟩,⟨⟨Z500,Z4588,Z500,Z500⟩,⟨(R u90 Z1558 90),Z5865,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6828 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u45 Z3113 45)⟩,⟨⟨Z774,(R (R (R Z5011 u12 12) u29 29) u93 93),Z774,Z774⟩,⟨Z1781,Z6140,Z1781,Z1781⟩,⟨(R u113 Z2603 113),Z7439,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3828,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1146,(R (R Z5653 u29 29) u93 93),Z1146,Z1146⟩,⟨Z2044,Z6412,Z2044,Z2044⟩,(R Z2809 u23 23)⟩,⟨⟨(R u78 Z293 78),(R (R (R Z4326 u22 22) u29 29) u93 93),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u90 Z1354 90),(R (R Z5750 u29 29) u93 93),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u107 Z2228 107),Z6630,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2973⟩,⟨⟨(R u107 Z556 107),Z4688,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1606 87),Z5992,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R (R Z2485 u110 110) u128 128),(R (R Z7015 u64 64) u128 128),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,Z3189⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5041 u12 12),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1858 u44 44),Z6198,(R Z1858 u44 44),(R Z1858 u44 44)⟩,⟨Z2659,Z7526,Z2659,Z2659⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1189 87),Z5697,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u8 Z2062 8),Z6478,(R u8 Z2062 8),(R u8 Z2062 8)⟩,(R u87 Z2833 87)⟩,⟨⟨(R u8 Z354 8),(R (R Z4515 u29 29) u93 93),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1398,Z5779,Z1398,Z1398⟩,⟨(R u107 Z2272 107),(R (R Z6698 u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u43 Z3009 43)⟩,⟨⟨Z615,(R Z4930 u12 12),Z615,Z615⟩,⟨(R (R Z1651 u16 16) u64 64),Z6044,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u20 Z992 20),Z5254,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1884,(R Z6256 u16 16),Z1884,Z1884⟩,⟨(R u49 Z2693 49),(R (R Z7651 u64 64) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4074 u12 12),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u8 Z1221 8),(R (R Z5718 u29 29) u93 93),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2089,(R (R Z6530 u64 64) u128 128),Z2089,Z2089⟩,Z2869⟩,⟨⟨(R u65 Z434 65),(R (R Z4544 u29 29) u93 93),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1443 90),Z5819,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 Z2320 109),Z6780,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨(R u78 Z714 78),(R Z4994 u12 12),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1742,Z6094,Z1742,Z1742⟩,⟨(R u49 Z2532 49),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3380⟩,⟨⟨(R u20 Z1008 20),Z5276,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1955,Z6322,Z1955,Z1955⟩,⟨(R Z2757 u22 22),(R (R Z7758 u64 64) u128 128),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1132,(R (R (R Z5463 u22 22) u29 29) u93 93),Z1132,Z1132⟩,⟨(R Z1994 u110 110),Z6376,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2783,(R (R Z7832 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z225 65),Z4224,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1341 90),(R (R Z5738 u29 29) u93 93),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2202 u110 110),Z6584,(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z2942⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4604,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 (R u78 Z1562 78) 90),Z5956,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6855 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u78 Z806 78),(R Z5023 u12 12),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u43 Z1792 43),Z6158,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2614 113),(R (R Z7467 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3840,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1177 87),(R (R Z5657 u29 29) u93 93),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2049,(R (R Z6448 u64 64) u128 128),Z2049,Z2049⟩,Z2816⟩,⟨⟨(R u8 Z305 8),(R (R Z4472 u29 29) u93 93),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u90 Z1359 90),Z5756,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u107 Z2233 107),Z6646,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u90 Z2982 90)⟩,⟨⟨Z593,Z4700,Z593,Z593⟩,⟨(R u87 Z1616 87),Z6000,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2499 49),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R Z3209 u110 110)⟩,⟨⟨Z883,(R Z5046 u12 12),Z883,Z883⟩,⟨Z1866,Z6210,Z1866,Z1866⟩,⟨Z2666,(R (R Z7545 u64 64) u128 128),Z2666,Z2666⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1193 87),Z5705,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2066,Z6486,Z2066,Z2066⟩,Z2843⟩,⟨⟨(R u8 Z363 8),(R (R Z4519 u29 29) u93 93),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1408,Z5783,Z1408,Z1408⟩,⟨(R u107 Z2276 107),(R (R Z6710 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u45 Z631 45),(R Z4934 u12 12),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1668,Z6056,Z1668,Z1668⟩,⟨(R u113 Z2519 113),(R Z7343 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3321⟩,⟨⟨(R u20 Z996 20),(R (R Z5261 u29 29) u93 93),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1888,(R Z6266 u16 16),Z1888,Z1888⟩,⟨(R u113 Z2713 113),(R (R Z7672 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3671⟩⟩,⟨⟨⟨Z139,(R (R (R Z4079 u12 12) u29 29) u93 93),Z139,Z139⟩,⟨Z1242,(R (R Z5722 u29 29) u93 93),Z1242,Z1242⟩,⟨(R Z2099 u72 72),Z6540,(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2876⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),Z4554,(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨(R u90 Z1451 90),Z5837,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 Z2324 109),(R (R Z6792 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3087⟩,⟨⟨(R (R u78 Z722 78) u110 110),(R Z4998 u12 12),(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨Z1755,(R Z6106 u16 16),Z1755,Z1755⟩,⟨(R u113 Z2552 113),Z7399,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3412⟩,⟨⟨(R (R (R Z1064 u22 22) u23 23) u29 29),Z5287,(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z1964,Z6336,Z1964,Z1964⟩,⟨Z2764,(R (R Z7768 u64 64) u128 128),Z2764,Z2764⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3817,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1136,(R Z5480 u22 22),Z1136,Z1136⟩,⟨Z2017,Z6386,Z2017,Z2017⟩,⟨Z2789,(R (R Z7845 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨Z247,Z4238,Z247,Z247⟩,⟨(R u90 Z1345 90),(R (R Z5742 u29 29) u93 93),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u43 Z2218 43),(R (R Z6598 u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2952⟩,⟨⟨(R u43 Z530 43),Z4618,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1572,Z5972,Z1572,Z1572⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6877 u64 64) u128 128),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,(R Z3153 u93 93)⟩,⟨⟨(R u78 Z816 78),(R Z5028 u12 12),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u107 Z1818 107),(R Z6170 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2628,Z7494,Z2628,Z2628⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1181 87),(R (R Z5661 u29 29) u93 93),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2054,Z6456,Z2054,Z2054⟩,(R u87 Z2820 87)⟩,⟨⟨(R u87 Z340 87),Z4487,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1371,Z5763,Z1371,Z1371⟩,⟨(R u107 Z2237 107),(R (R Z6670 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u90 Z2987 90)⟩,⟨⟨Z602,Z4710,Z602,Z602⟩,⟨Z1625,Z6014,Z1625,Z1625⟩,⟨(R u113 Z2507 113),Z7152,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z932 u84 84),(R Z5050 u12 12),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1875,Z6222,Z1875,Z1875⟩,⟨(R Z2676 u84 84),(R (R Z7604 u64 64) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3880,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1197 87),(R (R Z5710 u29 29) u93 93),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2076,Z6494,Z2076,Z2076⟩,Z2853⟩,⟨⟨(R u8 Z372 8),(R (R Z4523 u29 29) u93 93),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1412,Z5792,Z1412,Z1412⟩,⟨(R u45 Z2300 45),Z6736,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4957 u12 12) u22 22),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1675 u128 128),Z6066,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2524 49),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3325⟩,⟨⟨(R u20 Z1000 20),(R (R Z5265 u29 29) u93 93),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u45 Z1904 45),Z6296,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2720 113),(R (R Z7687 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3682⟩⟩,⟨⟨⟨Z182,(R Z4088 u12 12),Z182,Z182⟩,⟨(R Z1278 u26 26),(R (R Z5726 u29 29) u93 93),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6550,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2885⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),Z4564,(R (R (R Z485 u12 12) u14 14) u26 26),(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨(R Z1464 u84 84),Z5852,(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6801,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,(R Z3100 u128 128)⟩,⟨⟨Z738,(R (R (R Z5003 u12 12) u29 29) u93 93),Z738,Z738⟩,⟨Z1770,Z6114,Z1770,Z1770⟩,⟨(R u113 Z2556 113),Z7411,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3420⟩,⟨⟨(R u87 Z1071 87),(R Z5448 u22 22),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1969,(R (R Z6346 u64 64) u128 128),Z1969,Z1969⟩,⟨Z2771,(R (R Z7786 u64 64) u128 128),Z2771,Z2771⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1142,(R Z5498 u22 22),Z1142,Z1142⟩,⟨Z2022,Z6396,Z2022,Z2022⟩,Z2795⟩,⟨⟨(R u78 Z281 78),Z4252,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u90 Z1349 90),(R (R Z5746 u29 29) u93 93),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2224 43),Z6614,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z2968 u26 26)⟩,⟨⟨(R u107 Z547 107),Z4640,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1591,Z5982,Z1591,Z1591⟩,⟨Z2479,(R (R Z6900 u64 64) u128 128),Z2479,Z2479⟩,(R Z3180 u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5036 u12 12),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1837,Z6186,Z1837,Z1837⟩,⟨(R u20 Z2646 20),(R (R Z7511 u64 64) u128 128),(R u20 Z2646 20),(R u20 Z2646 20)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1185 87),Z5667,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u8 Z2058 8),Z6466,(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2827⟩,⟨⟨Z344,Z4504,Z344,Z344⟩,⟨Z1393,Z5769,Z1393,Z1393⟩,⟨(R u107 Z2241 107),Z6682,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u90 Z2992 90)⟩,⟨⟨Z611,Z4724,Z611,Z611⟩,⟨Z1636,Z6024,Z1636,Z1636⟩,⟨(R u113 Z2511 113),Z7190,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3252⟩,⟨⟨(R u87 Z981 87),(R (R (R Z5211 u22 22) u29 29) u93 93),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1880,(R Z6244 u16 16),Z1880,Z1880⟩,⟨(R Z2680 u84 84),(R (R Z7642 u64 64) u128 128),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3884,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1201,(R (R Z5714 u29 29) u93 93),Z1201,Z1201⟩,⟨Z2081,Z6514,Z2081,Z2081⟩,(R Z2864 u64 64)⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R Z4532 u29 29) u93 93),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u20 Z1422 20),Z5809,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u45 Z2310 45),Z6752,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u78 Z700 78),(R (R Z4965 u12 12) u22 22),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6078,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2528 49),(R Z7383 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3337⟩,⟨⟨(R u20 Z1004 20),Z5269,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u109 Z1931 109),Z6314,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2748,(R (R Z7740 u64 64) u128 128),Z2748,Z2748⟩,Z3707⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4108 u12 12),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1306 u93 93),(R (R Z5730 u29 29) u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6560,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2890 u128 128)⟩,⟨⟨(R u78 Z496 78),Z4572,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),Z5860,(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u45 Z2334 45),Z6818,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3104 u128 128)⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5007 u12 12) u29 29) u93 93),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1775,Z6126,Z1775,Z1775⟩,⟨(R u49 Z2576 49),Z7429,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3465⟩,⟨⟨Z1122,(R (R (R Z5455 u22 22) u29 29) u93 93),Z1122,Z1122⟩,⟨Z1979,Z6356,Z1979,Z1979⟩,⟨Z2775,(R (R Z7796 u64 64) u128 128),Z2775,Z2775⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3773,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1128,(R (R (R Z5460 u22 22) u29 29) u93 93),Z1128,Z1128⟩,⟨(R Z1990 u110 110),Z6368,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2780,Z7818,Z2780,Z2780⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4212 u29 29) u93 93),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1338 90),(R (R Z5735 u29 29) u93 93),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R Z2178 u44 44),Z6574,(R Z2178 u44 44),(R Z2178 u44 44)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u90 Z501 90),Z4589,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u78 Z1559 78),Z5866,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6834,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u45 Z3117 45)⟩,⟨⟨Z775,(R Z5016 u12 12),Z775,Z775⟩,⟨Z1782,Z6142,Z1782,Z1782⟩,⟨(R u113 Z2604 113),(R (R Z7452 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1147,(R (R Z5654 u29 29) u93 93),Z1147,Z1147⟩,⟨Z2046,Z6420,Z2046,Z2046⟩,(R Z2810 u23 23)⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4327 u22 22) u29 29) u93 93),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u90 Z1355 90),(R (R Z5751 u29 29) u93 93),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u107 Z2229 107),Z6632,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2975⟩,⟨⟨(R u107 Z557 107),Z4694,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u87 Z1607 87),Z5994,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R Z2486 u128 128),(R (R Z7030 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5042 u12 12),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1859 u44 44),Z6202,(R Z1859 u44 44),(R Z1859 u44 44)⟩,⟨Z2660,(R (R Z7530 u64 64) u128 128),Z2660,Z2660⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1190 87),Z5698,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2063,Z6480,Z2063,Z2063⟩,Z2834⟩,⟨⟨(R u8 Z356 8),(R (R Z4516 u29 29) u93 93),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1399,Z5780,Z1399,Z1399⟩,⟨(R u107 Z2273 107),(R (R Z6700 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u43 Z3011 43)⟩,⟨⟨Z616,(R Z4931 u12 12),Z616,Z616⟩,⟨Z1656,Z6046,Z1656,Z1656⟩,⟨(R u113 Z2516 113),(R Z7297 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3263⟩,⟨⟨(R u20 Z993 20),(R (R Z5258 u29 29) u93 93),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1885,(R Z6258 u16 16),Z1885,Z1885⟩,⟨(R u49 Z2694 49),(R (R Z7659 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4076 u12 12),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1229 87),(R (R Z5719 u29 29) u93 93),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2092,(R (R Z6532 u64 64) u128 128),Z2092,Z2092⟩,Z2870⟩,⟨⟨(R u65 Z440 65),(R (R Z4548 u29 29) u93 93),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1445,Z5827,Z1445,Z1445⟩,⟨(R u109 Z2321 109),Z6781,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨(R (R u78 Z719 78) u110 110),(R Z4995 u12 12),(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1748,(R (R Z6098 u64 64) u128 128),Z1748,Z1748⟩,⟨(R u113 Z2549 113),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3392⟩,⟨⟨(R u20 Z1009 20),Z5280,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1956,Z6330,Z1956,Z1956⟩,⟨(R Z2759 u22 22),Z7759,(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1133,(R Z5473 u22 22),Z1133,Z1133⟩,⟨(R Z1995 u110 110),Z6378,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2784,(R (R Z7836 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z226 65),Z4232,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1342 90),(R (R Z5739 u29 29) u93 93),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2203 u110 110),Z6586,(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z2946⟩,⟨⟨(R u90 Z505 90),Z4608,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1563 90),Z5958,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6868 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u78 Z807 78),(R Z5024 u12 12),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u43 Z1801 43),Z6162,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2616 113),Z7479,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3845,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1178 87),(R (R Z5658 u29 29) u93 93),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2051,Z6450,Z2051,Z2051⟩,(R u87 Z2817 87)⟩,⟨⟨(R u8 Z309 8),Z4476,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1360,Z5757,Z1360,Z1360⟩,⟨(R u107 Z2234 107),Z6658,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2983⟩,⟨⟨Z596,Z4704,Z596,Z596⟩,⟨Z1617,Z6002,Z1617,Z1617⟩,⟨(R u49 Z2502 49),(R (R Z7081 u64 64) u128 128),(R u49 Z2502 49),(R u49 Z2502 49)⟩,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z5047 u12 12),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1867,Z6214,Z1867,Z1867⟩,⟨Z2668,Z7547,Z2668,Z2668⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3876,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1194 87),Z5707,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u8 Z2067 8),Z6488,(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2844⟩,⟨⟨(R u8 Z365 8),(R (R Z4520 u29 29) u93 93),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1409,Z5788,Z1409,Z1409⟩,⟨(R u107 Z2277 107),(R (R Z6712 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u45 Z633 45),(R Z4935 u12 12),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1672,Z6058,Z1672,Z1672⟩,⟨(R u113 Z2520 113),(R Z7358 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3322⟩,⟨⟨(R u20 Z997 20),(R (R Z5262 u29 29) u93 93),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1889,(R Z6286 u16 16),Z1889,Z1889⟩,⟨(R u113 Z2714 113),(R (R Z7677 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3672⟩⟩,⟨⟨⟨Z141,(R (R (R Z4080 u12 12) u29 29) u93 93),Z141,Z141⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5723 u29 29) u93 93),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R Z2100 u72 72),Z6542,(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2878⟩,⟨⟨(R (R (R Z482 u12 12) u14 14) u26 26),Z4556,(R (R (R Z482 u12 12) u14 14) u26 26),(R (R (R Z482 u12 12) u14 14) u26 26)⟩,⟨(R u90 Z1452 90),Z5838,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2325 109),Z6794,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3093⟩,⟨⟨(R (R u78 Z723 78) u110 110),(R Z4999 u12 12),(R (R u78 Z723 78) u110 110),(R (R u78 Z723 78) u110 110)⟩,⟨Z1756,(R Z6108 u16 16),Z1756,Z1756⟩,⟨(R u113 Z2553 113),Z7400,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3415⟩,⟨⟨(R (R Z1065 u22 22) u23 23),Z5299,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1965,Z6338,Z1965,Z1965⟩,⟨Z2768,Z7771,Z2768,Z2768⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3818,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1137,(R Z5482 u22 22),Z1137,Z1137⟩,⟨Z2018,Z6388,Z2018,Z2018⟩,⟨Z2790,(R (R Z7848 u64 64) u128 128),Z2790,Z2790⟩⟩,⟨⟨(R u8 Z251 8),Z4240,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u90 Z1346 90),(R (R Z5743 u29 29) u93 93),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u43 Z2221 43),(R (R Z6600 u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2957⟩,⟨⟨(R u43 Z531 43),Z4630,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1578,Z5974,Z1578,Z1578⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z6880 u64 64) u128 128),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3158⟩,⟨⟨(R u78 Z819 78),(R Z5031 u12 12),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u107 Z1827 107),Z6174,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2633,Z7496,Z2633,Z2633⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1182 87),(R (R Z5662 u29 29) u93 93),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2055,Z6458,Z2055,Z2055⟩,Z2821⟩,⟨⟨Z341,Z4492,Z341,Z341⟩,⟨Z1384,Z5764,Z1384,Z1384⟩,⟨(R u107 Z2238 107),Z6674,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u90 Z2988 90)⟩,⟨⟨Z605,Z4712,Z605,Z605⟩,⟨Z1626,Z6016,Z1626,Z1626⟩,⟨(R u113 Z2508 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z962 u23 23),(R Z5051 u12 12),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1876,Z6226,Z1876,Z1876⟩,⟨(R Z2677 u84 84),(R (R Z7611 u64 64) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1198 87),(R (R Z5711 u29 29) u93 93),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2077,Z6496,Z2077,Z2077⟩,Z2856⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4524 u29 29) u93 93),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1413,Z5798,Z1413,Z1413⟩,⟨(R u45 Z2301 45),Z6739,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u109 Z657 109),(R (R Z4959 u12 12) u22 22),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1676 u128 128),Z6070,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u49 Z2525 49),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3326⟩,⟨⟨(R u20 Z1001 20),(R (R Z5266 u29 29) u93 93),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u109 Z1918 109),Z6304,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2731,(R (R Z7704 u64 64) u128 128),Z2731,Z2731⟩,Z3683⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R Z4094 u12 12),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R Z5727 u29 29) u93 93),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6552,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2887 u128 128)⟩,⟨⟨(R u78 Z486 78),Z4566,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1519,Z5853,Z1519,Z1519⟩,⟨(R u45 Z2330 45),(R (R Z6805 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5004 u12 12) u29 29) u93 93),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1771,Z6116,Z1771,Z1771⟩,⟨(R u113 Z2557 113),Z7423,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3460⟩,⟨⟨(R u87 Z1072 87),(R Z5450 u22 22),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1973,(R (R Z6348 u64 64) u128 128),Z1973,Z1973⟩,⟨Z2772,(R (R Z7790 u64 64) u128 128),Z2772,Z2772⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3825,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1143,(R Z5499 u22 22),Z1143,Z1143⟩,⟨Z2025,(R (R Z6398 u64 64) u128 128),Z2025,Z2025⟩,Z2801⟩,⟨⟨(R u78 Z282 78),(R Z4322 u22 22),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u90 Z1350 90),(R (R Z5747 u29 29) u93 93),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R (R u43 Z2225 43) u44 44),Z6620,(R (R u43 Z2225 43) u44 44),(R (R u43 Z2225 43) u44 44)⟩,(R Z2970 u26 26)⟩,⟨⟨(R u107 Z548 107),Z4644,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1594 u23 23) u29 29),Z5984,(R (R Z1594 u23 23) u29 29),(R (R Z1594 u23 23) u29 29)⟩,⟨(R (R Z2482 u110 110) u128 128),Z6905,(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5038 u12 12),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1840,Z6188,Z1840,Z1840⟩,⟨(R u20 Z2647 20),Z7512,(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3862,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1186 87),Z5681,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u8 Z2059 8),Z6468,(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R u87 Z2828 87)⟩,⟨⟨(R u87 Z345 87),Z4508,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1394,Z5770,Z1394,Z1394⟩,⟨(R u107 Z2269 107),Z6684,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z2993⟩,⟨⟨Z612,(R (R (R Z4926 u12 12) u29 29) u93 93),Z612,Z612⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z6025 u64 64) u128 128),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),(R (R Z7237 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z986 u84 84),(R Z5217 u22 22),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1881,(R Z6246 u16 16),Z1881,Z1881⟩,⟨Z2681,Z7646,Z2681,Z2681⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 (R u8 Z1218 8) 20),(R (R Z5715 u29 29) u93 93),(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨Z2083,Z6516,Z2083,Z2083⟩,(R Z2865 u64 64)⟩,⟨⟨Z406,(R (R Z4534 u29 29) u93 93),Z406,Z406⟩,⟨(R u20 Z1431 20),Z5812,(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u45 Z2311 45),Z6759,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3047⟩,⟨⟨(R u78 Z708 78),(R (R (R Z4991 u12 12) u29 29) u93 93),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6082,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2529 49),(R Z7386 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3372⟩,⟨⟨(R u20 Z1005 20),Z5270,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1939,Z6316,Z1939,Z1939⟩,⟨Z2751,(R (R Z7747 u64 64) u128 128),Z2751,Z2751⟩,Z3708⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R Z4112 u12 12),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u90 Z1334 90),(R (R Z5731 u29 29) u93 93),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2155,Z6562,Z2155,Z2155⟩,(R Z2892 u128 128)⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4576,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5862,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2335 45),Z6819,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3105⟩,⟨⟨Z750,(R (R (R Z5008 u12 12) u29 29) u93 93),Z750,Z750⟩,⟨Z1778,Z6130,Z1778,Z1778⟩,⟨(R u49 Z2579 49),Z7431,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3467⟩,⟨⟨Z1124,(R (R (R Z5456 u22 22) u29 29) u93 93),Z1124,Z1124⟩,⟨Z1981,Z6358,Z1981,Z1981⟩,⟨Z2776,Z7798,Z2776,Z2776⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3774,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1130,(R (R (R Z5461 u22 22) u29 29) u93 93),Z1130,Z1130⟩,⟨(R Z1991 u110 110),Z6372,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2781,(R (R Z7822 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z206 1),Z4214,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1339 90),(R (R Z5736 u29 29) u93 93),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2196,Z6578,Z2196,Z2196⟩,(R u113 Z2928 113)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4592,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1560,Z5871,Z1560,Z1560⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6843,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u45 Z3119 45)⟩,⟨⟨Z776,(R Z5018 u12 12),Z776,Z776⟩,⟨Z1784,Z6150,Z1784,Z1784⟩,⟨(R u113 Z2605 113),(R (R Z7460 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1175 87),(R (R Z5655 u29 29) u93 93),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2047,Z6432,Z2047,Z2047⟩,(R Z2813 u23 23)⟩,⟨⟨Z300,(R (R (R Z4328 u22 22) u29 29) u93 93),Z300,Z300⟩,⟨(R u90 Z1356 90),(R (R Z5752 u29 29) u93 93),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u107 Z2230 107),Z6634,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u90 Z2976 90)⟩,⟨⟨(R u107 Z558 107),Z4696,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1608,Z5996,Z1608,Z1608⟩,⟨(R u49 Z2491 49),(R Z7054 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5043 u12 12),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1862 u44 44),Z6204,(R Z1862 u44 44),(R Z1862 u44 44)⟩,⟨Z2662,Z7534,Z2662,Z2662⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1191 87),Z5701,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u8 Z2064 8),Z6482,(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2840⟩,⟨⟨(R u8 Z357 8),(R (R Z4517 u29 29) u93 93),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1401,Z5781,Z1401,Z1401⟩,⟨(R u107 Z2274 107),Z6702,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u43 Z3016 43)⟩,⟨⟨Z617,(R Z4932 u12 12),Z617,Z617⟩,⟨Z1657,Z6048,Z1657,Z1657⟩,⟨(R u113 Z2517 113),(R Z7338 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3317⟩,⟨⟨(R u20 Z994 20),(R (R Z5259 u29 29) u93 93),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1886,(R Z6260 u16 16),Z1886,Z1886⟩,⟨(R u113 Z2708 113),Z7662,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4077 u12 12) u29 29) u93 93),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1231 87),(R (R Z5720 u29 29) u93 93),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R Z2097 u72 72),Z6534,(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2872⟩,⟨⟨Z455,(R (R Z4550 u29 29) u93 93),Z455,Z455⟩,⟨Z1446,Z5828,Z1446,Z1446⟩,⟨(R u109 Z2322 109),Z6788,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3077 u44 44) u64 64)⟩,⟨⟨(R (R u78 Z720 78) u110 110),(R Z4996 u12 12),(R (R u78 Z720 78) u110 110),(R (R u78 Z720 78) u110 110)⟩,⟨Z1749,(R (R Z6100 u64 64) u128 128),Z1749,Z1749⟩,⟨(R u113 Z2550 113),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3394⟩,⟨⟨Z1042,Z5281,Z1042,Z1042⟩,⟨Z1959,Z6332,Z1959,Z1959⟩,⟨Z2762,(R (R Z7762 u64 64) u128 128),Z2762,Z2762⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1134,(R Z5477 u22 22),Z1134,Z1134⟩,⟨Z1996,Z6382,Z1996,Z1996⟩,⟨Z2786,(R (R Z7839 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z227 65),Z4234,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1343 90),(R (R Z5740 u29 29) u93 93),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R Z2204 u110 110),Z6590,(R Z2204 u110 110),(R Z2204 u110 110)⟩,Z2947⟩,⟨⟨Z512,Z4612,Z512,Z512⟩,⟨(R u90 (R u78 Z1564 78) 90),Z5962,(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6873 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u109 Z3143 109)⟩,⟨⟨Z809,(R Z5026 u12 12),Z809,Z809⟩,⟨(R u43 Z1802 43),(R (R Z6166 u64 64) u128 128),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2617 113),(R (R Z7482 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3847,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1179 87),(R (R Z5659 u29 29) u93 93),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2052,Z6452,Z2052,Z2052⟩,Z2818⟩,⟨⟨Z315,Z4484,Z315,Z315⟩,⟨Z1361,Z5759,Z1361,Z1361⟩,⟨(R u107 Z2235 107),Z6662,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2984⟩,⟨⟨Z597,Z4706,Z597,Z597⟩,⟨(R u87 Z1618 87),Z6010,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2505 49),(R (R Z7117 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3211⟩,⟨⟨(R u90 Z926 90),(R Z5048 u12 12),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1870,Z6216,Z1870,Z1870⟩,⟨Z2671,(R (R Z7563 u64 64) u128 128),Z2671,Z2671⟩,Z3616⟩⟩,⟨⟨⟨Z87,Z3877,Z87,Z87⟩,⟨(R u87 Z1195 87),(R (R Z5708 u29 29) u93 93),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u8 Z2068 8),(R (R Z6490 u64 64) u128 128),(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2847⟩,⟨⟨(R u8 Z366 8),(R (R Z4521 u29 29) u93 93),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1410,Z5789,Z1410,Z1410⟩,⟨(R u107 Z2278 107),Z6722,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4954 u12 12) u22 22),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1673 u128 128),Z6062,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2521 113),(R Z7360 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3323⟩,⟨⟨(R u20 Z998 20),(R (R Z5263 u29 29) u93 93),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1890,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1890,Z1890⟩,⟨(R u113 Z2718 113),(R (R Z7681 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),(R Z4084 u12 12),(R u20 (R u8 Z160 8) 20),(R u20 (R u8 Z160 8) 20)⟩,⟨(R (R Z1275 u26 26) u29 29),(R (R Z5724 u29 29) u93 93),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨(R Z2101 u72 72),Z6544,(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2879⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4560,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u90 Z1455 90),Z5841,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2326 109),Z6795,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3098⟩,⟨⟨Z724,(R Z5000 u12 12),Z724,Z724⟩,⟨Z1768,Z6110,Z1768,Z1768⟩,⟨(R u113 Z2554 113),Z7406,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3417⟩,⟨⟨(R (R Z1067 u22 22) u29 29),Z5303,(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1966,Z6342,Z1966,Z1966⟩,⟨Z2769,(R (R Z7775 u64 64) u128 128),Z2769,Z2769⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3820,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1139,(R Z5483 u22 22),Z1139,Z1139⟩,⟨Z2020,Z6390,Z2020,Z2020⟩,⟨Z2792,(R (R Z7851 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨(R u8 Z260 8),Z4246,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u90 Z1347 90),(R (R Z5744 u29 29) u93 93),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u43 Z2222 43),Z6604,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2958⟩,⟨⟨(R u107 Z542 107),Z4632,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1579,Z5976,Z1579,Z1579⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z6883 u64 64) u128 128),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3176⟩,⟨⟨Z822,(R Z5032 u12 12),Z822,Z822⟩,⟨(R u107 Z1828 107),Z6178,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2639,Z7502,Z2639,Z2639⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1183 87),Z5664,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u8 Z2056 8),Z6460,(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R u87 Z2822 87)⟩,⟨⟨(R u87 Z342 87),Z4496,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1385,Z5766,Z1385,Z1385⟩,⟨(R u107 Z2239 107),Z6676,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u90 Z2990 90)⟩,⟨⟨Z608,Z4716,Z608,Z608⟩,⟨Z1627,Z6018,Z1627,Z1627⟩,⟨(R u113 Z2509 113),(R (R Z7166 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u87 Z979 87),(R Z5052 u12 12),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1877,(R (R Z6232 u64 64) u128 128),Z1877,Z1877⟩,⟨(R Z2678 u84 84),(R (R Z7626 u64 64) u128 128),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3882,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u87 Z1199 87),(R (R Z5712 u29 29) u93 93),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2078,Z6498,Z2078,Z2078⟩,Z2859⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z4526 u29 29) u93 93),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u20 Z1418 20),Z5805,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2306 45),Z6743,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u109 Z659 109),(R (R Z4960 u12 12) u22 22),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1677 u128 128),Z6072,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u49 Z2526 49),(R Z7377 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3327⟩,⟨⟨(R u20 Z1002 20),(R (R Z5267 u29 29) u93 93),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u109 Z1925 109),Z6310,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2734,Z7718,Z2734,Z2734⟩,Z3684⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4096 u12 12),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u90 Z1283 90),(R (R Z5728 u29 29) u93 93),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6554,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2888 u128 128)⟩,⟨⟨(R u90 Z488 90),Z4568,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),Z5855,(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u45 Z2331 45),Z6806,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3102⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5005 u12 12) u29 29) u93 93),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1772,Z6122,Z1772,Z1772⟩,⟨(R u113 Z2558 113),Z7426,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3463⟩,⟨⟨(R u87 Z1084 87),(R Z5453 u22 22),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1975,Z6352,Z1975,Z1975⟩,⟨Z2773,(R (R Z7793 u64 64) u128 128),Z2773,Z2773⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3826,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1144,(R Z5500 u22 22),Z1144,Z1144⟩,⟨Z2032,(R (R Z6400 u64 64) u128 128),Z2032,Z2032⟩,Z2804⟩,⟨⟨(R u78 Z290 78),(R Z4324 u22 22),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u90 Z1351 90),(R (R Z5748 u29 29) u93 93),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u107 Z2226 107),Z6624,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z2971 u26 26)⟩,⟨⟨(R u107 Z551 107),Z4676,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u87 Z1603 87),Z5986,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R Z2483 u110 110),(R (R Z6981 u64 64) u128 128),(R Z2483 u110 110),(R Z2483 u110 110)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5039 u12 12),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1850,Z6194,Z1850,Z1850⟩,⟨(R u20 Z2648 20),Z7516,(R u20 Z2648 20),(R u20 Z2648 20)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3863,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1187 87),Z5685,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2060,Z6470,Z2060,Z2060⟩,Z2830⟩,⟨⟨(R u87 Z346 87),Z4512,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1395,Z5775,Z1395,Z1395⟩,⟨(R u107 Z2270 107),(R (R Z6688 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2999⟩,⟨⟨Z613,(R Z4927 u12 12),Z613,Z613⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z6026 u64 64) u128 128),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u20 Z990 20),(R (R Z5247 u29 29) u93 93),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1882,(R Z6248 u16 16),Z1882,Z1882⟩,⟨(R u49 Z2682 49),Z7647,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1219 20),(R (R Z5716 u29 29) u93 93),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2086,Z6518,Z2086,Z2086⟩,(R Z2866 u64 64)⟩,⟨⟨(R u1 Z414 1),(R (R Z4536 u29 29) u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1440 90),Z5816,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u45 Z2312 45),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3052⟩,⟨⟨(R u78 Z709 78),(R Z4992 u12 12),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6084,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2530 49),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3375⟩,⟨⟨(R u20 Z1006 20),Z5271,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1943,Z6318,Z1943,Z1943⟩,⟨Z2755,Z7748,Z2755,Z2755⟩,Z3710⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(R Z4116 u12 12),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u90 Z1335 90),(R (R Z5732 u29 29) u93 93),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2175,Z6564,Z2175,Z2175⟩,Z2893⟩,⟨⟨(R u78 Z498 78),Z4580,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1556 90),Z5863,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u45 Z2337 45),Z6822,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u45 Z3108 45)⟩,⟨⟨Z772,(R (R (R Z5009 u12 12) u29 29) u93 93),Z772,Z772⟩,⟨Z1779,Z6132,Z1779,Z1779⟩,⟨(R u49 Z2588 49),(R (R Z7433 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3488⟩,⟨⟨Z1125,(R (R (R Z5457 u22 22) u29 29) u93 93),Z1125,Z1125⟩,⟨Z1982,Z6362,Z1982,Z1982⟩,⟨Z2777,(R (R Z7807 u64 64) u128 128),Z2777,Z2777⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3795,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1131,(R (R (R Z5462 u22 22) u29 29) u93 93),Z1131,Z1131⟩,⟨(R Z1993 u110 110),Z6374,(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2782,(R (R Z7826 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z221 65),Z4216,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1340 90),(R (R Z5737 u29 29) u93 93),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2201,Z6582,Z2201,Z2201⟩,(R u113 Z2934 113)⟩,⟨⟨(R u78 Z503 78),Z4600,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u78 Z1561 78),Z5954,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6847 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u78 Z804 78),(R Z5022 u12 12),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u43 Z1789 43),Z6152,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2613 113),Z7463,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3831,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1176 87),(R (R Z5656 u29 29) u93 93),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2048,(R (R Z6446 u64 64) u128 128),Z2048,Z2048⟩,Z2815⟩,⟨⟨(R u8 Z302 8),(R (R Z4470 u29 29) u93 93),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u90 Z1358 90),Z5755,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u107 Z2232 107),Z6638,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u90 Z2979 90)⟩,⟨⟨Z559,Z4698,Z559,Z559⟩,⟨(R u87 Z1615 87),Z5998,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2492 49),(R Z7057 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5045 u12 12),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1863 u44 44),Z6206,(R Z1863 u44 44),(R Z1863 u44 44)⟩,⟨Z2665,(R (R Z7538 u64 64) u128 128),Z2665,Z2665⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1192 87),Z5704,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u8 Z2065 8),Z6484,(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z2841⟩,⟨⟨(R u8 Z359 8),(R (R Z4518 u29 29) u93 93),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1407,Z5782,Z1407,Z1407⟩,⟨(R u107 Z2275 107),(R (R Z6708 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u43 Z3018 43)⟩,⟨⟨Z618,(R Z4933 u12 12),Z618,Z618⟩,⟨Z1663,Z6054,Z1663,Z1663⟩,⟨(R u113 Z2518 113),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3319⟩,⟨⟨(R u20 Z995 20),(R (R Z5260 u29 29) u93 93),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1887,(R Z6264 u16 16),Z1887,Z1887⟩,⟨(R u113 Z2712 113),(R (R Z7666 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4078 u12 12) u29 29) u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1236 87),(R (R Z5721 u29 29) u93 93),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R Z2098 u72 72),Z6536,(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2873⟩,⟨⟨Z459,(R (R Z4552 u29 29) u93 93),Z459,Z459⟩,⟨Z1449,Z5830,Z1449,Z1449⟩,⟨(R u109 Z2323 109),Z6790,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R Z3078 u44 44) u64 64)⟩,⟨⟨(R (R u78 Z721 78) u110 110),(R Z4997 u12 12),(R (R u78 Z721 78) u110 110),(R (R u78 Z721 78) u110 110)⟩,⟨Z1754,Z6102,Z1754,Z1754⟩,⟨(R u113 Z2551 113),Z7398,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3399⟩,⟨⟨(R (R (R Z1063 u22 22) u23 23) u29 29),Z5283,(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z1962,Z6334,Z1962,Z1962⟩,⟨Z2763,(R (R Z7765 u64 64) u128 128),Z2763,Z2763⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1135,(R Z5478 u22 22),Z1135,Z1135⟩,⟨Z2006,Z6384,Z2006,Z2006⟩,⟨Z2787,(R (R Z7842 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z244,Z4236,Z244,Z244⟩,⟨(R u90 Z1344 90),(R (R Z5741 u29 29) u93 93),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R Z2206 u110 110),Z6594,(R Z2206 u110 110),(R Z2206 u110 110)⟩,Z2949⟩,⟨⟨(R u43 Z525 43),Z4616,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u78 Z1565 78),Z5970,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨Z2435,Z6874,Z2435,Z2435⟩,(R u109 Z3145 109)⟩,⟨⟨(R u78 Z815 78),(R Z5027 u12 12),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u107 Z1815 107),(R (R Z6168 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2626,Z7492,Z2626,Z2626⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3848,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1180 87),(R (R Z5660 u29 29) u93 93),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u8 Z2053 8),Z6454,(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z2819⟩,⟨⟨Z318,Z4485,Z318,Z318⟩,⟨Z1362,Z5762,Z1362,Z1362⟩,⟨(R u107 Z2236 107),Z6666,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u90 Z2985 90)⟩,⟨⟨Z599,Z4708,Z599,Z599⟩,⟨(R Z1621 u93 93),Z6012,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2506 113),(R (R Z7144 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u90 Z927 90),(R Z5049 u12 12),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1873,Z6218,Z1873,Z1873⟩,⟨Z2675,Z7573,Z2675,Z2675⟩,Z3617⟩⟩,⟨⟨⟨Z88,Z3878,Z88,Z88⟩,⟨(R u87 Z1196 87),(R (R Z5709 u29 29) u93 93),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u8 Z2069 8),(R (R Z6492 u64 64) u128 128),(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2852⟩,⟨⟨(R u8 Z369 8),(R (R Z4522 u29 29) u93 93),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1411,Z5791,Z1411,Z1411⟩,⟨(R u45 Z2299 45),(R (R Z6730 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R (R Z4955 u12 12) u22 22) u29 29) u93 93),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1674 u128 128),Z6064,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u49 Z2523 49),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3324⟩,⟨⟨(R u20 Z999 20),(R (R Z5264 u29 29) u93 93),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u45 Z1892 45),Z6294,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2719 113),(R (R Z7684 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3680⟩⟩,⟨⟨⟨Z176,(R Z4086 u12 12),Z176,Z176⟩,⟨(R (R Z1276 u26 26) u29 29),(R (R Z5725 u29 29) u93 93),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6546,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2882⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4562,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1458,Z5843,Z1458,Z1458⟩,⟨(R u109 Z2327 109),Z6796,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3099 u128 128)⟩,⟨⟨Z736,(R (R (R Z5002 u12 12) u29 29) u93 93),Z736,Z736⟩,⟨Z1769,Z6112,Z1769,Z1769⟩,⟨(R u113 Z2555 113),(R (R Z7410 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3418⟩,⟨⟨(R (R Z1068 u23 23) u29 29),(R (R (R Z5443 u22 22) u29 29) u93 93),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z1967,Z6344,Z1967,Z1967⟩,⟨Z2770,(R (R Z7781 u64 64) u128 128),Z2770,Z2770⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3821,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1140,(R Z5484 u22 22),Z1140,Z1140⟩,⟨Z2021,Z6394,Z2021,Z2021⟩,Z2793⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4248,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u90 Z1348 90),(R (R Z5745 u29 29) u93 93),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2223 43),Z6612,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2963⟩,⟨⟨(R u107 Z545 107),Z4634,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1582,Z5980,Z1582,Z1582⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6892,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z828 u72 72),(R Z5034 u12 12),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1833,Z6180,Z1833,Z1833⟩,⟨Z2645,Z7507,Z2645,Z2645⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1184 87),Z5665,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2057,Z6464,Z2057,Z2057⟩,(R u87 Z2823 87)⟩,⟨⟨(R u87 Z343 87),Z4500,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1392,Z5768,Z1392,Z1392⟩,⟨(R u107 Z2240 107),Z6680,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u90 Z2991 90)⟩,⟨⟨Z609,Z4720,Z609,Z609⟩,⟨Z1630,Z6022,Z1630,Z1630⟩,⟨(R u113 Z2510 113),(R Z7178 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3237⟩,⟨⟨(R u87 Z980 87),(R Z5053 u12 12),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1879,(R Z6240 u16 16),Z1879,Z1879⟩,⟨(R Z2679 u84 84),Z7638,(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1200 87),(R (R Z5713 u29 29) u93 93),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2080,Z6506,Z2080,Z2080⟩,(R Z2861 u64 64)⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z4528 u29 29) u93 93),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1420,Z5807,Z1420,Z1420⟩,⟨(R u45 Z2309 45),(R (R Z6747 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u78 Z699 78),(R (R Z4962 u12 12) u22 22),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6074,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2527 49),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3328⟩,⟨⟨(R u20 Z1003 20),Z5268,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u109 Z1930 109),Z6312,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2736,(R (R Z7722 u64 64) u128 128),Z2736,Z2736⟩,Z3686⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4100 u12 12),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u90 Z1284 90),(R (R Z5729 u29 29) u93 93),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6558,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2889⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4570,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),Z5858,(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,⟨(R u45 Z2332 45),Z6813,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3103 u128 128)⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5006 u12 12) u29 29) u93 93),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1774,Z6124,Z1774,Z1774⟩,⟨Z2575,Z7427,Z2575,Z2575⟩,Z3464⟩,⟨⟨(R Z1093 u93 93),(R (R (R Z5454 u22 22) u29 29) u93 93),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1976,Z6354,Z1976,Z1976⟩,⟨Z2774,(R (R Z7795 u64 64) u128 128),Z2774,Z2774⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3827,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1145,(R Z5503 u22 22),Z1145,Z1145⟩,⟨Z2043,Z6404,Z2043,Z2043⟩,Z2808⟩,⟨⟨(R u78 Z291 78),(R (R (R Z4325 u22 22) u29 29) u93 93),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u90 Z1353 90),(R (R Z5749 u29 29) u93 93),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2227 107),(R (R Z6628 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z2972 u26 26)⟩,⟨⟨(R u107 Z554 107),Z4680,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1605,Z5990,Z1605,Z1605⟩,⟨(R (R Z2484 u110 110) u128 128),(R (R Z7008 u64 64) u128 128),(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5040 u12 12),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1853,Z6196,Z1853,Z1853⟩,⟨Z2649,Z7517,Z2649,Z2649⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1188 87),Z5687,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2061,Z6476,Z2061,Z2061⟩,(R u87 Z2831 87)⟩,⟨⟨(R Z348 u72 72),(R (R Z4514 u29 29) u93 93),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1397,Z5777,Z1397,Z1397⟩,⟨(R u107 Z2271 107),Z6694,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u43 Z3005 43)⟩,⟨⟨Z614,(R Z4928 u12 12),Z614,Z614⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z6028 u64 64) u128 128),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),(R (R Z7264 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u20 Z991 20),Z5248,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1883,(R Z6254 u16 16),Z1883,Z1883⟩,⟨(R u49 Z2688 49),Z7650,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4056 u12 12),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 (R u8 Z1220 8) 20),(R (R Z5717 u29 29) u93 93),(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,⟨Z2087,Z6526,Z2087,Z2087⟩,Z2867⟩,⟨⟨(R u1 Z423 1),(R (R Z4540 u29 29) u93 93),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1442 90),Z5818,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u109 Z2319 109),Z6779,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3067⟩,⟨⟨(R u78 Z711 78),(R Z4993 u12 12),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1731,Z6086,Z1731,Z1731⟩,⟨(R u49 Z2531 49),(R Z7388 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3378⟩,⟨⟨(R u20 Z1007 20),Z5272,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1949,Z6320,Z1949,Z1949⟩,⟨(R Z2756 u22 22),(R (R Z7753 u64 64) u128 128),(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3712⟩⟩,⟨⟨⟨Z194,(R Z4120 u12 12),Z194,Z194⟩,⟨(R u90 Z1336 90),(R (R Z5733 u29 29) u93 93),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2176 u44 44),(R (R Z6566 u64 64) u128 128),(R Z2176 u44 44),(R Z2176 u44 44)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u90 Z499 90),Z4584,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 (R u78 Z1557 78) 90),Z5864,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6824,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u45 Z3111 45)⟩,⟨⟨Z773,(R (R (R Z5010 u12 12) u29 29) u93 93),Z773,Z773⟩,⟨Z1780,Z6134,Z1780,Z1780⟩,⟨(R u113 Z2602 113),Z7438,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3491⟩,⟨⟨Z1126,(R (R (R Z5458 u22 22) u29 29) u93 93),Z1126,Z1126⟩,⟨Z1985,Z6364,Z1985,Z1985⟩,⟨Z2778,(R (R Z7811 u64 64) u128 128),Z2778,Z2778⟩,Z3767⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28210 ok28210)
