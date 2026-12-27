import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s41511 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375389) (lf 7231916400593078714404) (lf 57349)) (node (lf 3959676955) (lf 954865386523361338) (lf 3959676955) (lf 3959676955)) (node (lf 4362510381) (lf 7084387480700872769566) (lf 4362510381) (lf 4362510381)) (node (lf 2023575) (lf 1044957721847988286) (lf 2023575) (lf 2023575))) (node (node (lf 9740205143287027277830) (lf 3490127) (lf 97864319959090) (lf 9740205143287027277830)) (node (lf 125905692565637) (lf 8264852992934283558928) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747322053) (lf 7822284277342989189172) (lf 117111747322053) (lf 117111747322053)) (node (lf 193520556769360) (lf 8707745983091911983112) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 5301739535) (lf 878288798419763216) (lf 5301739535) (lf 5301739535)) (node (lf 1062946280693907596) (lf 6862963498122637312024) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8634004080183119200394) (lf 7822347334334842257472) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1908937) (lf 1071971069919363084) (lf 1908937) (lf 1908937))) (node (node (lf 7748434236364146507923) (lf 837756396002107422) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 837768490630152220) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395977) (lf 950363984912433172) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880247) (lf 90170691354660) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1335443) (lf 3326245) (lf 7674638259462424887334) (lf 1335443)) (node (lf 88521357615247) (lf 954870336271843392) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592311) (lf 1135020366398865438) (lf 4362592311) (lf 4362592311)) (node (lf 1777865) (lf 8707493781512778776584) (lf 1777865) (lf 1777865))) (node (node (lf 7379382255801213173892) (lf 3473761) (lf 1071984268622495824) (lf 7379382255801213173892)) (node (lf 15637717129) (lf 8264961079325340647440) (lf 15637717129) (lf 15637717129)) (node (lf 98531217785703672605851654) (lf 7527109351664846848054) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990887) (lf 738678309214519308) (lf 1990887) (lf 1990887))) (node (node (lf 9346855575561) (lf 810731499300347928) (lf 9346855575561) (lf 9346855575561)) (node (lf 1360121175547920398) (lf 8264961083723387158552) (lf 1360121175547920398) (lf 1360121175547920398)) (node (lf 112713566560397) (lf 1135030265090670668) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315497005) (lf 1071950179332341774) (lf 7315497005) (lf 7315497005))) (node (node (lf 810731505810817156) (lf 864785690750451747) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65424767508519) (lf 864793387331960860) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709085556937) (lf 127557510103144) (lf 123709085556937) (lf 123709085556937)) (node (lf 16980484317) (lf 855777398426681386) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 11074084997) (lf 3506487) (lf 1071961176327831594) (lf 11074084997)) (node (lf 123705863954577) (lf 1008919579315667022) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115691372703) (lf 7822257251347178405932) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810587) (lf 6493992579054663139336) (lf 1810587) (lf 1810587))) (node (node (lf 15944059559947) (lf 3244397) (lf 15944059559947) (lf 15944059559947)) (node (lf 1053944578930204834) (lf 1135017066924408848) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57729796874249) (lf 7822347328837284118582) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 8707601870102859120652) (lf 7315693637) (lf 7315693637))) (node (node (lf 97316511015053) (lf 138551552573464) (lf 97316511015053) (lf 97316511015053)) (node (lf 12953460881) (lf 1135017067461279768) (lf 12953460881) (lf 12953460881)) (node (lf 8707854107422429315212) (lf 130856850096136) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040935654) (lf 87970862792724) (lf 16040935654) (lf 16040935654))) (node (node (lf 10671546515) (lf 864790095440904244) (lf 10671546515) (lf 10671546515)) (node (lf 35737953558581) (lf 1008916274136809500) (lf 35737953558581) (lf 35737953558581)) (node (lf 64327403610181) (lf 950352991003951142) (lf 64327403610181) (lf 64327403610181)) (node (lf 3260675) (lf 936846589766008882) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 8707718983484380266544) (lf 11208302727)) (node (lf 1368227) (lf 1134990678644949008) (lf 1368227) (lf 1368227)) (node (lf 12953575585) (lf 1135023665873322028) (lf 12953575585) (lf 12953575585)) (node (lf 6241820701) (lf 8560081958509419560968) (lf 6241820701) (lf 6241820701))) (node (node (lf 112711552835723) (lf 3342709) (lf 112711552835723) (lf 112711552835723)) (node (lf 3020201997) (lf 900803493189877784) (lf 3020201997) (lf 3020201997)) (node (lf 128107132035209) (lf 8265060181606887161914) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577798375) (lf 8560081960708442816524) (lf 16577798375) (lf 16577798375))) (node (node (lf 114910844559497) (lf 109964249595932) (lf 114910844559497) (lf 114910844559497)) (node (lf 6863008549520194945170) (lf 918821190502694940) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8781650092566125297862) (lf 1044951121422778380) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7852679219) (lf 7010555462912068419604) (lf 7852679219) (lf 7852679219))) (node (node (lf 84122774184073) (lf 918841538581725238) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001528610995) (lf 7379472335485979164702) (lf 138001528610995) (lf 138001528610995)) (node (lf 581655) (lf 122607358115888) (lf 581655) (lf 581655)) (node (lf 3244301) (lf 1062957274937262148) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3522845) (lf 792723702155706404) (lf 1106053)) (node (lf 12550627475) (lf 1008913531397734458) (lf 12550627475) (lf 12550627475)) (node (lf 11658630516849915559964) (lf 7379562407478526738462) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 5973385289) (lf 130856045379664) (lf 5973385289) (lf 5973385289))) (node (node (lf 10268778631) (lf 3424597) (lf 1062957271447273528) (lf 10268778631)) (node (lf 12282290311) (lf 8264916043329066860560) (lf 12282290311) (lf 12282290311)) (node (lf 117111478853765) (lf 8265042163909842763828) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101206689) (lf 1071971069650927624) (lf 15101206689) (lf 15101206689))) (node (node (lf 87420906365063) (lf 878304191582781456) (lf 87420906365063) (lf 87420906365063)) (node (lf 4228259883) (lf 1135001674298261528) (lf 4228259883) (lf 4228259883)) (node (lf 59928820162629) (lf 1135023667215499328) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846266603) (lf 1062926485658894348) (lf 16846266603) (lf 16846266603))) (node (node (lf 46732801155093) (lf 864780749256523806) (lf 46732801155093) (lf 46732801155093)) (node (lf 7852171285) (lf 927840484519739420) (lf 7852171285) (lf 7852171285)) (node (lf 53331750395921) (lf 116009618112550) (lf 53331750395921) (lf 53331750395921)) (node (lf 16510681304) (lf 1044925284241702948) (lf 16510681304) (lf 16510681304)))) (node (node (node (lf 872488965) (lf 3162411) (lf 792726996664057898) (lf 872488965)) (node (lf 105014166282383) (lf 138551351337024) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228341815) (lf 6715425585324827770924) (lf 4228341815) (lf 4228341815)) (node (lf 1007709) (lf 7674485120582419595272) (lf 1007709) (lf 1007709))) (node (node (lf 2885804043) (lf 3162467) (lf 2885804043) (lf 2885804043)) (node (lf 1044931881714614408) (lf 7822257235954015617040) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15503843527) (lf 7379562420672666271798) (lf 15503843527) (lf 15503843527)) (node (lf 1925315) (lf 87970325921804) (lf 1925315) (lf 1925315))) (node (node (lf 44531361898505) (lf 819738699561877528) (lf 44531361898505) (lf 44531361898505)) (node (lf 3288702993) (lf 7527109335172172431384) (lf 3288702993) (lf 3288702993)) (node (lf 114912724033677) (lf 1004379691844468744) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307900154029) (lf 8707655914397899292686) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 954862087049461892) (lf 1008900885470511148) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015642841255) (lf 954865381221548060) (lf 105015642841255) (lf 105015642841255)) (node (lf 1008921229322191048) (lf 15973736608) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 25636585534) (lf 1062942981286101034) (lf 25636585534) (lf 25636585534)))) (node (node (node (lf 13221601413) (lf 3277113) (lf 8707800044979138199594) (lf 13221601413)) (node (lf 123708011454617) (lf 138552693776468) (lf 123708011454617) (lf 123708011454617)) (node (lf 864796144299327646) (lf 7527136367765052981292) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1728715) (lf 747672308692598792) (lf 1728715) (lf 1728715))) (node (node (lf 24740957921293) (lf 3375473) (lf 24740957921293) (lf 24740957921293)) (node (lf 1417261) (lf 7822347307946563190800) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877768) (lf 1135023666544410678) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6778560549) (lf 765688906225369100) (lf 6778560549) (lf 6778560549))) (node (node (lf 114908697059465) (lf 107213926793244) (lf 114908697059465) (lf 114908697059465)) (node (lf 92484965266054652776169490) (lf 7822347312344609701912) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1504246261309063238) (lf 122606285062156) (lf 1504246261309063238) (lf 1504246261309063238)) (node (lf 131407344877774) (lf 130852622336020) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 12282159239) (lf 1008905279020490804) (lf 12282159239) (lf 12282159239)) (node (lf 11511056563710617616408) (lf 1008918473160097820) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 102762974726248130400632852) (lf 950357389318963242) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3326211) (lf 104464342564920) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 8707746005082144538672) (lf 13355835527)) (node (lf 10773132750418740527108) (lf 819734300642738192) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 581699) (lf 7527091336166825705524) (lf 581699) (lf 581699)) (node (lf 16980386013) (lf 7674647250169005228040) (lf 16980386013) (lf 16980386013))) (node (node (lf 112711552835717) (lf 3219847) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 1008889885857382424) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262138234951729288) (lf 8265096210403906191418) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911047) (lf 882782497342423052) (lf 16040911047) (lf 16040911047))) (node (node (lf 7674638247921714299016) (lf 116561319460892) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 8929061901273685835922) (lf 138549068546076) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8781650092016033906830) (lf 122606285078542) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1675403390463279156) (lf 801722105317441556) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 119307817394313) (lf 1008913531129298998) (lf 119307817394313) (lf 119307817394313)) (node (lf 138001260109995) (lf 6715425577628246376478) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827033) (lf 950373882396278832) (lf 1827033) (lf 1827033)) (node (lf 3457297) (lf 130855843659856) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 1062939679261130788) (lf 1597573)) (node (lf 10478164980977407000588) (lf 138551552852026) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1423172670111186972) (lf 8265006123018195828766) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 5973286937) (lf 15973736564) (lf 5973286937) (lf 5973286937))) (node (node (lf 9731907717) (lf 3424599) (lf 8560172060188781084734) (lf 9731907717)) (node (lf 11879637157) (lf 7084360451406527102992) (lf 11879637157) (lf 11879637157)) (node (lf 8412670172896167502018) (lf 1135019268363616308) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942187) (lf 7674485122781442850828) (lf 942187) (lf 942187))) (node (node (lf 113810124955783) (lf 1008913528579162128) (lf 113810124955783) (lf 113810124955783)) (node (lf 4228259855) (lf 7527082313574408159256) (lf 4228259855) (lf 4228259855)) (node (lf 59928551661581) (lf 8265060189303468556360) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 765699907113009166) (lf 16040943819) (lf 16040943819))) (node (node (lf 83418980840616371656237060) (lf 918841536971112478) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12148162708) (lf 837769590141796380) (lf 12148162708) (lf 12148162708)) (node (lf 5436416017) (lf 116010289201200) (lf 5436416017) (lf 5436416017)) (node (lf 1007675) (lf 765703206855852070) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1409392645) (lf 3457327) (lf 8560081977201117233194) (lf 1409392645)) (node (lf 8191210140627843104918) (lf 1008916274136809507) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 516155) (lf 8264952087519248678956) (lf 516155) (lf 516155)) (node (lf 1007691) (lf 7674512142180183867400) (lf 1007691) (lf 1007691))) (node (node (lf 13624254603) (lf 3342691) (lf 13624254603) (lf 13624254603)) (node (lf 1400875) (lf 7527136352371890192400) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 8265006136212335362102) (lf 1646665) (lf 1646665)) (node (lf 1597603) (lf 1044923083876270092) (lf 1597603) (lf 1597603))) (node (node (lf 44533509398541) (lf 878304192119652376) (lf 44533509398541) (lf 44533509398541)) (node (lf 401425) (lf 7379562404179991855128) (lf 401425) (lf 401425)) (node (lf 130306960629957) (lf 1004396184519131144) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127393965) (lf 130851413622798) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 2080579607) (lf 138551552737324) (lf 2080579607) (lf 2080579607)) (node (lf 135801968418983) (lf 918839882200645660) (lf 135801968418983) (lf 135801968418983)) (node (lf 1008921229187940496) (lf 1004399484933111844) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2072769) (lf 855780696961564720) (lf 2072769) (lf 2072769)))) (node (node (node (lf 7231862348606289805445) (lf 3244349) (lf 8707664940288851722288) (lf 7231862348606289805445)) (node (lf 1008911880453079192) (lf 684626310076760080) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1581121) (lf 1135012670756880428) (lf 1581121) (lf 1581121)) (node (lf 1663131) (lf 7010528434717234380808) (lf 1663131) (lf 1663131))) (node (node (lf 42334217805837) (lf 3482023) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 1135023663994273808) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035271) (lf 7600923351756606799930) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676933) (lf 8560054939110678544396) (lf 15906676933) (lf 15906676933))) (node (node (lf 88520417976457) (lf 100066497314844) (lf 88520417976457) (lf 88520417976457)) (node (lf 100617462112403) (lf 1135023664531144728) (lf 100617462112403) (lf 100617462112403)) (node (lf 1504245711217672206) (lf 950352989259120652) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 7047094321) (lf 738671706507608084) (lf 7047094321) (lf 7047094321))) (node (node (lf 31337759285257) (lf 138551552802868) (lf 31337759285257) (lf 31337759285257)) (node (lf 1531963) (lf 138552290164764) (lf 1531963) (lf 1531963)) (node (lf 990910679573217428) (lf 950367284923760682) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3383707) (lf 15973220408) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122313) (lf 3408201) (lf 1071971072335282224) (lf 1122313)) (node (lf 88255274414894044026257412) (lf 918813493921284112) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1613893) (lf 7084387492795500675124) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 1044909887320424456) (lf 1843423) (lf 1843423))) (node (node (lf 918828891648401546) (lf 3408255) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130303739125925) (lf 6862900447727854010392) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302231115) (lf 7600959383852160712768) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 7674701295563557027852) (lf 1908841) (lf 1908841))) (node (node (lf 1204243) (lf 16913031196) (lf 1204243) (lf 1204243)) (node (lf 64325255864371) (lf 864785690750451740) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436465229) (lf 950356287928270862) (lf 5436465229) (lf 5436465229)) (node (lf 2023543) (lf 81371645542420) (lf 2023543) (lf 2023543))) (node (node (lf 972861642219094152) (lf 138551552819254) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1126004372998013082) (lf 8264952079822667284510) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1728711) (lf 1062972119417978928) (lf 1728711) (lf 1728711)) (node (lf 3195157) (lf 130857722708076) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 8707745998485074772004) (lf 1597575)) (node (lf 1288063580369010702) (lf 918841539252813888) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 35738356244511) (lf 1135017067863932958) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564368537) (lf 6493884492663606050824) (lf 14564368537) (lf 14564368537))) (node (node (lf 10268844169) (lf 3318163) (lf 8707800059272789360708) (lf 10268844169)) (node (lf 15637815463) (lf 6863008529720864587792) (lf 15637815463) (lf 15637815463)) (node (lf 8412670172895966150788) (lf 1135023666410192948) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990885) (lf 6493920523659648335884) (lf 1990885) (lf 1990885))) (node (node (lf 927828394321764490) (lf 107212584484888) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4228177935) (lf 6863008534118911098904) (lf 4228177935) (lf 4228177935)) (node (lf 100344827939109294114947084) (lf 1135030264822235208) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023324234301610) (lf 1062937482520002574) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516071190661) (lf 1008913529518686238) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638441930803) (lf 927841584031383580) (lf 34638441930803) (lf 34638441930803)) (node (lf 114912858316945) (lf 116011631378500) (lf 114912858316945) (lf 114912858316945)) (node (lf 16846315707) (lf 130853025087526) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4630683653) (lf 3195187) (lf 130853292671018) (lf 4630683653)) (node (lf 88521357598865) (lf 954875284275494988) (lf 88521357598865) (lf 88521357598865)) (node (lf 4228309023) (lf 7822239236948668891180) (lf 4228309023) (lf 4228309023)) (node (lf 1827037) (lf 855771899257929736) (lf 1827037) (lf 1827037))) (node (node (lf 11476885643) (lf 3309929) (lf 11476885643) (lf 11476885643)) (node (lf 129205167038635) (lf 1135012668877832208) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874309) (lf 1135017069474545718) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852597349) (lf 6272631652368769122316) (lf 7852597349) (lf 7852597349))) (node (node (lf 10035389090457605750792) (lf 954870333587488792) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4362477585) (lf 8265006119719660945432) (lf 4362477585) (lf 4362477585)) (node (lf 8707854109071898132676) (lf 936823494854443016) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930401964) (lf 738678309751390228) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10268893331) (lf 837768490630152227) (lf 10268893331) (lf 10268893331)) (node (lf 1107989974220161190) (lf 138551350525980) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1728707) (lf 1004417077119418404) (lf 1728707) (lf 1728707)) (node (lf 3162371) (lf 1062946279820984368) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 1062946276330897456) (lf 4764803079)) (node (lf 319523) (lf 7084234350616960499728) (lf 319523) (lf 319523)) (node (lf 4362543153) (lf 8265060173910305767468) (lf 4362543153) (lf 4362543153)) (node (lf 6510321749) (lf 8707628889501600137224) (lf 6510321749) (lf 6510321749))) (node (node (lf 81000834017453136196747268) (lf 3195253) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59926403964941) (lf 810731499300290584) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912455598217) (lf 7822320309438543102010) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892455) (lf 792710503989641228) (lf 1892455) (lf 1892455))) (node (node (lf 114909770817677) (lf 107214866432028) (lf 114909770817677) (lf 114909770817677)) (node (lf 133602810945683) (lf 819741997224149020) (lf 133602810945683) (lf 133602810945683)) (node (lf 131405666967695) (lf 122604942196748) (lf 131405666967695) (lf 131405666967695)) (node (lf 202317119488048) (lf 6494019607249497178132) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 84628054252196339615170568) (lf 864791194952532022) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3959775259) (lf 6641602572536254922782) (lf 3959775259) (lf 3959775259)) (node (lf 974937) (lf 130856045068330) (lf 974937) (lf 974937)) (node (lf 3293449) (lf 1044939577892864062) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40133852274697) (lf 3391821) (lf 1071986465498300464) (lf 40133852274697)) (node (lf 12148056197) (lf 138548129005584) (lf 12148056197) (lf 12148056197)) (node (lf 46734412128261) (lf 1135009372758818868) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401323098192) (lf 7231979435594699227144) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1140973579) (lf 3539327) (lf 1140973579) (lf 1140973579)) (node (lf 130304007577741) (lf 8264852997332330070040) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980235) (lf 7600977398250670227520) (lf 13758980235) (lf 13758980235)) (node (lf 1908967) (lf 7674728317161321299980) (lf 1908967) (lf 1908967))) (node (node (lf 10403094675) (lf 810734798842003486) (lf 10403094675) (lf 10403094675)) (node (lf 64324987412501) (lf 954857684640038940) (lf 64324987412501) (lf 64324987412501)) (node (lf 44535523123217) (lf 130856850145294) (lf 44535523123217) (lf 44535523123217)) (node (lf 7986798647) (lf 1071986463619252244) (lf 7986798647) (lf 7986798647))) (node (node (lf 2080612379) (lf 918836589504331834) (lf 2080612379) (lf 2080612379)) (node (lf 4362559517) (lf 7527091324072197799966) (lf 4362559517) (lf 4362559517)) (node (lf 2023647) (lf 15973736504) (lf 2023647) (lf 2023647)) (node (lf 3408153) (lf 7674611236765148987428) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 155655) (lf 3391773) (lf 7674638258362913259556) (lf 155655)) (node (lf 10671579283) (lf 954865381221621818) (lf 10671579283) (lf 10671579283)) (node (lf 4362510365) (lf 7822257243650597011486) (lf 4362510365) (lf 4362510365)) (node (lf 9076798002143725928598) (lf 1062972120357503038) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 9740205143287027277828) (lf 3539279) (lf 130854634897464) (lf 9740205143287027277828)) (node (lf 8412526040113556504708) (lf 1134993977179881488) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 8265006135112823734324) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305041) (lf 1071964472581062664) (lf 15101305041) (lf 15101305041))) (node (node (lf 5301854223) (lf 878300893047848976) (lf 5301854223) (lf 5301854223)) (node (lf 1062944631225090188) (lf 7084324427007554584600) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679437) (lf 8265069192104676802624) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 936825696092291084) (lf 1925227) (lf 1925227))) (node (node (lf 1220629) (lf 837756396606275614) (lf 1220629) (lf 1220629)) (node (lf 64325255864357) (lf 864790088797028380) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436448841) (lf 130856044888084) (lf 5436448841) (lf 5436448841)) (node (lf 16577781943) (lf 855774099891798052) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597587) (lf 3162407) (lf 1071953479477887014) (lf 1597587)) (node (lf 105014166282395) (lf 1008911880586788928) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592287) (lf 8265096195010743402526) (lf 4362592287) (lf 4362592287)) (node (lf 14564270233) (lf 720654014831771656) (lf 14564270233) (lf 14564270233))) (node (node (lf 1138699) (lf 3490145) (lf 1071986467645784144) (lf 1138699)) (node (lf 15637815433) (lf 1135007171319611408) (lf 15637815433) (lf 15637815433)) (node (lf 13893181639) (lf 7822257256844736544822) (lf 13893181639) (lf 13893181639)) (node (lf 1892547) (lf 747685508469276684) (lf 1892547) (lf 1892547))) (node (node (lf 26939175854093) (lf 810731500307120152) (lf 26939175854093) (lf 26939175854093)) (node (lf 1360121175547887630) (lf 1135007171856482328) (lf 1360121175547887630) (lf 1360121175547887630)) (node (lf 130305886871693) (lf 1135023668155023438) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429720636300764741676) (lf 765690009763528718) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 954846693886673028) (lf 864785697394393132) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104730989123407855638) (lf 900822184887795740) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912724066449) (lf 129756533358700) (lf 114912724066449) (lf 114912724066449)) (node (lf 139105000063196) (lf 882798996190953514) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 13221568645) (lf 3522871) (lf 7674728333653995716650) (lf 13221568645)) (node (lf 123708011454623) (lf 138552291123278) (lf 123708011454623) (lf 123708011454623)) (node (lf 105015911309471) (lf 8264979109117012951084) (lf 105015911309471) (lf 105015911309471)) (node (lf 1827019) (lf 738665109437841416) (lf 1827019) (lf 1827019))) (node (node (lf 42333143932939) (lf 3309933) (lf 42333143932939) (lf 42333143932939)) (node (lf 1053936882281627786) (lf 7600977371862391160848) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135754527527676485877828) (lf 8265069186607118663734) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693605) (lf 1071946880663191564) (lf 7315693605) (lf 7315693605))) (node (node (lf 114908697059469) (lf 89620801110044) (lf 114908697059469) (lf 114908697059469)) (node (lf 105564995944592) (lf 7822338305145354944536) (lf 105564995944592) (lf 105564995944592)) (node (lf 8707854109071898083468) (lf 1004380791624548364) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407344877774) (lf 882793497827508244) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 12282159251) (lf 927848737702264884) (lf 12282159251) (lf 12282159251)) (node (lf 31339772813337) (lf 138551887462428) (lf 31339772813337) (lf 31339772813337)) (node (lf 64327135043605) (lf 1004396186532397094) (lf 64327135043605) (lf 64327135043605)) (node (lf 3285391) (lf 1062947379332612146) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355786375) (lf 3195205) (lf 1071961176730484784) (lf 13355786375)) (node (lf 1400995) (lf 711647907975233552) (lf 1400995) (lf 1400995)) (node (lf 12953460897) (lf 1135030262943186988) (lf 12953460897) (lf 12953460897)) (node (lf 6241755165) (lf 8707655911099364409352) (lf 6241755165) (lf 6241755165))) (node (node (lf 95117487743109) (lf 3252619) (lf 95117487743109) (lf 95117487743109)) (node (lf 7315234853) (lf 918817891967795224) (lf 7315234853) (lf 7315234853)) (node (lf 8560262142083443769540) (lf 1135019268766269498) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257863) (lf 8707655913298387664908) (lf 15638257863) (lf 15638257863))) (node (node (lf 114910844690577) (lf 112163272884252) (lf 114910844690577) (lf 114910844690577)) (node (lf 8929061901273753084066) (lf 927828389891653660) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8191291231262545068174) (lf 1062965519932293132) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880243) (lf 7674638249566820237332) (lf 16577880243) (lf 16577880243))) (node (node (lf 88520954929289) (lf 927848737836482614) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015911211163) (lf 7822194193255813709854) (lf 105015911211163) (lf 105015911211163)) (node (lf 974871) (lf 950363986791481392) (lf 974871) (lf 974871)) (node (lf 3293453) (lf 130855038353476) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 801730897383931940) (lf 1138821)) (node (lf 12550627467) (lf 138550947823651) (lf 12550627467) (lf 12550627467)) (node (lf 1423172670513905708) (lf 7527136360068471586846) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 5973385241) (lf 130856850686032) (lf 5973385241) (lf 5973385241))) (node (node (lf 110511187370119) (lf 3473749) (lf 1044949469739221048) (lf 110511187370119)) (node (lf 15503646887) (lf 1135001673761390608) (lf 15503646887) (lf 15503646887)) (node (lf 125908377247941) (lf 1135017069340327988) (lf 125908377247941) (lf 125908377247941)) (node (lf 8302034753247350751392) (lf 936823497069035528) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 113809185431687) (lf 864780748316999696) (lf 113809185431687) (lf 113809185431687)) (node (lf 3288686607) (lf 6715425574329711493144) (lf 3288686607) (lf 3288686607)) (node (lf 44535388872717) (lf 1135030264285364288) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 720657313769357326) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801187861) (lf 864777994370547742) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 954862082686615580) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436448785) (lf 122606687879206) (lf 5436448785) (lf 5436448785)) (node (lf 2056315) (lf 1062939682751217700) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1409359877) (lf 3244331) (lf 7010555475006696325162) (lf 1409359877)) (node (lf 87421577519247) (lf 138551350550592) (lf 87421577519247) (lf 87421577519247)) (node (lf 34638576148511) (lf 6862999537914772619308) (lf 34638576148511) (lf 34638576148511)) (node (lf 761883) (lf 720657313366704136) (lf 761883) (lf 761883))) (node (node (lf 9597722763) (lf 3195235) (lf 9597722763) (lf 9597722763)) (node (lf 127554490237064) (lf 8264979093723850162192) (lf 127554490237064) (lf 127554490237064)) (node (lf 13893165191) (lf 7527136373262611120182) (lf 13893165191) (lf 13893165191)) (node (lf 1925283) (lf 855771899526365196) (lf 1925283) (lf 1925283))) (node (node (lf 44533509398543) (lf 878301993096364056) (lf 44533509398543) (lf 44533509398543)) (node (lf 401453) (lf 7822257240352062128152) (lf 401453) (lf 401453)) (node (lf 130306960662733) (lf 116009215262728) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104127590605) (lf 1071953477867274254) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 954862087250813060) (lf 1008913530458210348) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105015642841239) (lf 1008908577555300380) (lf 105015642841239) (lf 105015642841239)) (node (lf 941365585509941392) (lf 950352990869733412) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 25636552766) (lf 130853293522986) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 11074183301) (lf 3326265) (lf 8707908131370195288106) (lf 11074183301)) (node (lf 123708011454609) (lf 138553498271779) (lf 123708011454609) (lf 123708011454609)) (node (lf 105565935583390) (lf 7600923344060025405484) (lf 105565935583390) (lf 105565935583390)) (node (lf 2056403) (lf 7674593206973476683784) (lf 2056403) (lf 2056403))) (node (node (lf 42333143965709) (lf 3408241) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055131685) (lf 8265069165716397735952) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527527676485861384) (lf 1135030263614275638) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906709733) (lf 7010528436916257636364) (lf 15906709733) (lf 15906709733))) (node (node (lf 97317584773263) (lf 98966985670684) (lf 97317584773263) (lf 97317584773263)) (node (lf 92487031319406406334308386) (lf 8265069170114444247064) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12322785372643846045710) (lf 950349690724188172) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 7315726417) (lf 87970863284244) (lf 7315726417) (lf 7315726417))) (node (node (lf 6715326495144419672198) (lf 1008913530995081268) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1405158271937331252) (lf 138552155930652) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 121510330671253) (lf 116009885696042) (lf 121510330671253) (lf 121510330671253)) (node (lf 3350935) (lf 114359947362360) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 1071964475265417264) (lf 11208417415)) (node (lf 10773348927599370608674) (lf 837748699420655632) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1614019) (lf 7822239241346715402292) (lf 1614019) (lf 1614019)) (node (lf 14832804045) (lf 855758700152291336) (lf 14832804045) (lf 14832804045))) (node (node (lf 774698310208405636) (lf 3416479) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390292621) (lf 138548665876504) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262142083443769480) (lf 1135023666812846138) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911015) (lf 936825693676175372) (lf 16040911015) (lf 16040911015))) (node (node (lf 7674638256168252850316) (lf 123156241842204) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1482805) (lf 810742494416699420) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 1004393985898496014) (lf 1712209) (lf 1712209)) (node (lf 1675403390463148084) (lf 855765297222058004) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 720660063086346376) (lf 138550679355427) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 855786745484361882) (lf 6862999530218191224862) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1777863) (lf 1044951123838697520) (lf 1777863) (lf 1777863)) (node (lf 3490065) (lf 114359947657296) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 90167738564644) (lf 1138823)) (node (lf 1302559) (lf 900825489529700416) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 1135012669817356318) (lf 1564735) (lf 1564735)) (node (lf 15101272277) (lf 5239505895649074839560) (lf 15101272277) (lf 15101272277))) (node (node (lf 10268778629) (lf 3359067) (lf 8560226103384309628990) (lf 10268778629)) (node (lf 11208532105) (lf 7822230214356251344912) (lf 11208532105) (lf 11208532105)) (node (lf 7822338331541218279556) (lf 7822347327737772490804) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 106994141370981130044981282) (lf 1071934786035105804) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 711647915559436422) (lf 138549405024272) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4228210727) (lf 7822230218754297856024) (lf 4228210727) (lf 4228210727)) (node (lf 59929625468941) (lf 1135019269705793608) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943787) (lf 792721504877281294) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516071190675) (lf 927848736225869854) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517749035156) (lf 864791188308672540) (lf 99517749035156) (lf 99517749035156)) (node (lf 6510223377) (lf 122607358967856) (lf 6510223377) (lf 6510223377)) (node (lf 16980599027) (lf 792724804620124198) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 2483134469) (lf 3506479) (lf 8707655929791062081578) (lf 2483134469)) (node (lf 8191210140627843104910) (lf 1008916280780783688) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341791) (lf 1135006073687015468) (lf 4228341791) (lf 4228341791)) (node (lf 614427) (lf 765699906710355976) (lf 614427) (lf 614427))) (node (node (lf 10403045515) (lf 3178857) (lf 10403045515) (lf 10403045515)) (node (lf 3959791659) (lf 7600923328666862616592) (lf 3959791659) (lf 3959791659)) (node (lf 57729259987013) (lf 1135012671427969078) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 1062937482385784844) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44533509398537) (lf 878307490654584856) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737416605713) (lf 7527136356769936703512) (lf 35737416605713) (lf 35737416605713)) (node (lf 121509793800333) (lf 950356287525617672) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413930598604) (lf 1071961174448783374) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1677910023) (lf 819754091852234787) (lf 1677910023) (lf 1677910023)) (node (lf 105015642742935) (lf 927847081589604380) (lf 105015642742935) (lf 105015642742935)) (node (lf 696403) (lf 122606552809508) (lf 696403) (lf 696403)) (node (lf 16980385985) (lf 882802294725836848) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 1105927) (lf 3277117) (lf 1071954579660619824) (lf 1105927)) (node (lf 1008911880453079184) (lf 6346364587667236257808) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 4362592313) (lf 8265042159511796252716) (lf 4362592313) (lf 4362592313)) (node (lf 2056347) (lf 7231889363602151653384) (lf 2056347) (lf 2056347))) (node (node (lf 80999653353768227677749252) (lf 3506545) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926403964965) (lf 1135030261064138768) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614601) (lf 7822284280641524072506) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676901) (lf 8707628891700623392780) (lf 15906676901) (lf 15906676901))) (node (node (lf 97316510998665) (lf 100060054863900) (lf 97316510998665) (lf 97316510998665)) (node (lf 133602945179827) (lf 1135030261601009688) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912858300559) (lf 1004396184787566604) (lf 114912858300559) (lf 114912858300559)) (node (lf 202317388120144) (lf 7674584206371291693076) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 10330428896601853558792) (lf 837769590141796387) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4228341811) (lf 1008922871206674460) (lf 4228341811) (lf 4228341811)) (node (lf 972894631594852500) (lf 950373881993625642) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3178761) (lf 10738368568) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40133852209159) (lf 3424585) (lf 936845487301591088) (lf 40133852209159)) (node (lf 12148121765) (lf 927820693310242832) (lf 12148121765) (lf 12148121765)) (node (lf 46734412161093) (lf 7527109350565335220276) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827023) (lf 1062924286098341896) (lf 1827023) (lf 1827023))) (node (node (lf 918828891447050372) (lf 3441023) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130303739125901) (lf 7084261376612771282968) (lf 130303739125901) (lf 130303739125901)) (node (lf 7181295691) (lf 7822320312737077985344) (lf 7181295691) (lf 7181295691)) (node (lf 7047258185) (lf 8560145011103226118156) (lf 7047258185) (lf 7047258185))) (node (node (lf 3422724115) (lf 878296495940796446) (lf 3422724115) (lf 3422724115)) (node (lf 3557187621) (lf 900814488306286620) (lf 3557187621) (lf 3557187621)) (node (lf 44535523155985) (lf 1004399483456716814) (lf 44535523155985) (lf 44535523155985)) (node (lf 974963) (lf 1071961174851436564) (lf 974963) (lf 974963))) (node (node (lf 972865490711134344) (lf 864793393975787578) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1126002723126591642) (lf 1135006072747491358) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2023635) (lf 130856045117488) (lf 2023635) (lf 2023635)) (node (lf 3277077) (lf 129753110446188) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204363) (lf 3227941) (lf 8707800041680603316260) (lf 1204363)) (node (lf 1288063580368977934) (lf 927847087293972544) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4362592315) (lf 7822338308443889827870) (lf 4362592315) (lf 4362592315)) (node (lf 15101272265) (lf 630578718380752904) (lf 15101272265) (lf 15101272265))) (node (node (lf 110511187435657) (lf 3375457) (lf 1071971073677459524) (lf 110511187435657)) (node (lf 15637733513) (lf 7084369458605781860368) (lf 15637733513) (lf 15637733513)) (node (lf 1630279) (lf 1135030263480057908) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 7674512144379207122956) (lf 1876163) (lf 1876163))) (node (node (lf 927828394321764486) (lf 734173610880778264) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11142112670088564097038) (lf 7084369463003828371480) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 114912724082885) (lf 8265069198701746569292) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 130852622286862) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235077) (lf 138549405138974) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772796967) (lf 954863182198259740) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085573321) (lf 114359947386960) (lf 123709085573321) (lf 123709085573321)) (node (lf 16846250171) (lf 792727003643379754) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630814725) (lf 3227955) (lf 7231979454286396899370) (lf 4630814725)) (node (lf 106113677910169) (lf 1008918479804039244) (lf 106113677910169) (lf 106113677910169)) (node (lf 516127) (lf 8264961094718503436332) (lf 516127) (lf 516127)) (node (lf 1810643) (lf 936836692550746120) (lf 1810643) (lf 1810643))) (node (node (lf 13624500363) (lf 3342697) (lf 13624500363) (lf 13624500363)) (node (lf 129204227498123) (lf 7527172381168909221904) (lf 129204227498123) (lf 129204227498123)) (node (lf 44535120437257) (lf 7822338321638029361206) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258181) (lf 6493992581253686394892) (lf 7047258181) (lf 7047258181))) (node (node (lf 10035389090457605734408) (lf 1008895936929988632) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12953460909) (lf 1135012669414703128) (lf 12953460909) (lf 12953460909)) (node (lf 8117504253868195217548) (lf 950373879711924232) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298226494919463764140) (lf 765699907515662356) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671562903) (lf 837768497676632116) (lf 10671562903) (lf 10671562903)) (node (lf 1107989974220161174) (lf 918844280247222300) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1990867) (lf 1062965521542905892) (lf 1990867) (lf 1990867)) (node (lf 3187075) (lf 130853696176176) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617368583) (lf 3440961) (lf 130853695324208) (lf 2617368583)) (node (lf 352291) (lf 7526956208386795044880) (lf 352291) (lf 352291)) (node (lf 1441187619047669808) (lf 1135019267826745388) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6510321741) (lf 792708304966385672) (lf 6510321741) (lf 6510321741))) (node (node (lf 81000834017453136398098436) (lf 3228021) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3288703013) (lf 819738698689249304) (lf 3288703013) (lf 3288703013)) (node (lf 128107668906181) (lf 8265042167208377647162) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274535) (lf 7010555458514021908492) (lf 7047274535) (lf 7047274535))) (node (node (lf 114910844559501) (lf 105564055535644) (lf 114910844559501) (lf 114910844559501)) (node (lf 102816619585683) (lf 837756396002066460) (lf 102816619585683) (lf 102816619585683)) (node (lf 113813078204559) (lf 1004407179904008204) (lf 113813078204559) (lf 113813078204559)) (node (lf 1657384043480219696) (lf 765693304271880212) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10330573028832560988168) (lf 864791188510081078) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8254873643) (lf 6715389548831227346974) (lf 8254873643) (lf 8254873643)) (node (lf 729111) (lf 130856850374698) (lf 729111) (lf 729111)) (node (lf 3326217) (lf 1062953976402378814) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9739988966106397196292) (lf 3457357) (lf 1062946276868194352) (lf 9739988966106397196292)) (node (lf 15369412773) (lf 6715326490739862650896) (lf 15369412773) (lf 15369412773)) (node (lf 97926681079912863791333380) (lf 7379562419573154644020) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401323098192) (lf 7674701293364533772296) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1140973575) (lf 878285499884830736) (lf 1140973575) (lf 1140973575)) (node (lf 130303739076749) (lf 1134993977716752408) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772278987) (lf 7822338327135587500096) (lf 15772278987) (lf 15772278987)) (node (lf 15638257865) (lf 8707745985290935238668) (lf 15638257865) (lf 15638257865))) (node (node (lf 12013707411) (lf 878300893987373086) (lf 12013707411) (lf 12013707411)) (node (lf 3825639461) (lf 1008900880973791260) (lf 3825639461) (lf 3825639461)) (node (lf 6510223439) (lf 116009215361044) (lf 6510223439) (lf 6510223439)) (node (lf 2023667) (lf 765702107344224292) (lf 2023667) (lf 2023667))) (node (node (lf 1946378259) (lf 918841538850160698) (lf 1946378259) (lf 1946378259)) (node (lf 3959857197) (lf 7822239229252087496734) (lf 3959857197) (lf 3959857197)) (node (lf 1826967) (lf 14966227000) (lf 1826967) (lf 1826967)) (node (lf 3424537) (lf 8707628904894762926116) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 155659) (lf 3440925) (lf 8707655926492527198244) (lf 155659)) (node (lf 10671579275) (lf 954870335869190202) (lf 10671579275) (lf 10671579275)) (node (lf 4362444829) (lf 8264979101420431556638) (lf 4362444829) (lf 4362444829)) (node (lf 1777753) (lf 130856850538558) (lf 1777753) (lf 1777753))) (node (node (lf 84122371432583) (lf 3375445) (lf 104461389774904) (lf 84122371432583)) (node (lf 1368103) (lf 6715389541134645952528) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 1135012671293751348) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101304993) (lf 8560226073697495678984) (lf 15101304993) (lf 15101304993))) (node (node (lf 87420906365067) (lf 878301992559493136) (lf 87420906365067) (lf 87420906365067)) (node (lf 1062946280693858444) (lf 7822194189957278826520) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 42336231399437) (lf 1135020368680566848) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742763) (lf 8707908114877520871436) (lf 7315742763) (lf 7315742763))) (node (node (lf 29139004497941) (lf 878304192522305566) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557072917) (lf 900818886352863260) (lf 3557072917) (lf 3557072917)) (node (lf 44535388905489) (lf 116009483894820) (lf 44535388905489) (lf 44535388905489)) (node (lf 2023657) (lf 882795697656070180) (lf 2023657) (lf 2023657)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 1071954578989531174) (lf 7158066364012550996100)) (node (lf 88521357582479) (lf 1008913531800387648) (lf 88521357582479) (lf 88521357582479)) (node (lf 532543) (lf 1135023664933797918) (lf 532543) (lf 532543)) (node (lf 1777817) (lf 6493893499862860808200) (lf 1777817) (lf 1777817))) (node (node (lf 1006739467) (lf 3514795) (lf 1071986469256396904) (lf 1006739467)) (node (lf 96768164659336) (lf 7084387473004291375120) (lf 96768164659336) (lf 96768164659336)) (node (lf 15503794375) (lf 8264979114614571089974) (lf 15503794375) (lf 15503794375)) (node (lf 1892515) (lf 765699906978791436) (lf 1892515) (lf 1892515))) (node (node (lf 44531361898509) (lf 819738698689306648) (lf 44531361898509) (lf 44531361898509)) (node (lf 1360121175145234446) (lf 7084387477402337886232) (lf 1360121175145234446) (lf 1360121175145234446)) (node (lf 121510062301381) (lf 1135030265224888398) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127639757) (lf 7231916388498450808846) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 954862087250813074) (lf 864785690951942188) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 93696104730989123407757334) (lf 918836583665713180) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085556881) (lf 129757338665068) (lf 123709085556881) (lf 123709085556881)) (node (lf 25636585590) (lf 936842191719497770) (lf 25636585590) (lf 25636585590)))) (node (node (node (lf 10000375941) (lf 3178809) (lf 8560172049193664806954) (lf 10000375941)) (node (lf 106113677861009) (lf 1008922877850550356) (lf 106113677861009) (lf 106113677861009)) (node (lf 864796144299327646) (lf 1135009372221947948) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 2056415) (lf 7674584199774221926408) (lf 2056415) (lf 2056415))) (node (node (lf 15944059559941) (lf 3342701) (lf 15944059559941) (lf 15944059559941)) (node (lf 8633913990596238000266) (lf 8265060158517142978576) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135164195684672269221896) (lf 1135020368009478198) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564549) (lf 1071947980174835724) (lf 7852564549) (lf 7852564549))) (node (node (lf 88520417992841) (lf 107212987154460) (lf 88520417992841) (lf 88520417992841)) (node (lf 1466419) (lf 8265060162915189489688) (lf 1466419) (lf 1466419)) (node (lf 1695823) (lf 950340894631034892) (lf 1695823) (lf 1695823)) (node (lf 16040935630) (lf 936836693356052500) (lf 16040935630) (lf 16040935630))) (node (node (lf 10671546503) (lf 1008905279020367907) (lf 10671546503) (lf 10671546503)) (node (lf 35737953558553) (lf 927853678659469340) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762974726248130400632900) (lf 950356289807319082) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3293443) (lf 130853830393906) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134610055) (lf 3227973) (lf 7674728336952530599984) (lf 10134610055)) (node (lf 1466531) (lf 774698303697944592) (lf 1466531) (lf 1466531)) (node (lf 106115624206496) (lf 6863008549512073887796) (lf 106115624206496) (lf 106115624206496)) (node (lf 15101305045) (lf 1071953477464621064) (lf 15101305045) (lf 15101305045))) (node (node (lf 112709673787525) (lf 3449251) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926403915789) (lf 927825091356753944) (lf 59926403915789) (lf 59926403915789)) (node (lf 7969930299079227113608) (lf 7822347331036307374138) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257831) (lf 1071953477733056524) (lf 15638257831) (lf 15638257831))) (node (node (lf 6493974569610265067656) (lf 113262784528412) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8929043885775664726162) (lf 954849988058529820) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8781650092566125297806) (lf 1062972117002059788) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846315699) (lf 8707655917696434176020) (lf 16846315699) (lf 16846315699))) (node (node (lf 88520954912905) (lf 954870335600754742) (lf 88520954912905) (lf 88520954912905)) (node (lf 138001528610987) (lf 8264916051025648255006) (lf 138001528610987) (lf 138001528610987)) (node (lf 12618104419557378146326) (lf 1004407182319927344) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 3375377) (lf 1044949473497514064) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 801730901410463780) (lf 1204357)) (node (lf 837756402512576650) (lf 138550948683834) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1423172670513905692) (lf 7600923336363444011038) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 6510288969) (lf 130857454788712) (lf 6510288969) (lf 6510288969))) (node (node (lf 13490004103) (lf 3539285) (lf 1062963868517138488) (lf 13490004103)) (node (lf 15503515783) (lf 6715425569931664982032) (lf 15503515783) (lf 15503515783)) (node (lf 117111747289221) (lf 7822338320538517733428) (lf 117111747289221) (lf 117111747289221)) (node (lf 843877) (lf 720654015100207116) (lf 843877) (lf 843877))) (node (node (lf 113810124972175) (lf 878307490117713936) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228259879) (lf 6862999526919656341528) (lf 4228259879) (lf 4228259879)) (node (lf 59928820162573) (lf 7600977402648716738632) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 6272559595874242691086) (lf 15906726059) (lf 15906726059))) (node (node (lf 83417800140907063963435012) (lf 878307491057238046) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 99517749035156) (lf 1008905279020367900) (lf 99517749035156) (lf 99517749035156)) (node (lf 6510223433) (lf 116009886548010) (lf 6510223433) (lf 6510223433)) (node (lf 1007731) (lf 130852890869796) (lf 1007731) (lf 1007731)))) (node (node (node (lf 2483101701) (lf 3359023) (lf 7231916403891613597738) (lf 2483101701)) (node (lf 105014032031887) (lf 138551552901184) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341815) (lf 7084360466799689891884) (lf 4228341815) (lf 4228341815)) (node (lf 1007699) (lf 666607515399782408) (lf 1007699) (lf 1007699))) (node (node (lf 10403029131) (lf 3228003) (lf 10403029131) (lf 10403029131)) (node (lf 127555161342088) (lf 1135009370342899728) (lf 127555161342088) (lf 127555161342088)) (node (lf 15503777927) (lf 7600923349557583544374) (lf 15503777927) (lf 15503777927)) (node (lf 1990851) (lf 882793497290637324) (lf 1990851) (lf 1990851))) (node (node (lf 26939175837705) (lf 837753097467224088) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362477585) (lf 8264979098121896673304) (lf 4362477585) (lf 4362477585)) (node (lf 121510062301325) (lf 1004393985495842824) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127590573) (lf 792711607527800846) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1237015) (lf 138550008184867) (lf 1237015) (lf 1237015)) (node (lf 135802505322675) (lf 138550947823644) (lf 135802505322675) (lf 135802505322675)) (node (lf 1008921229322190992) (lf 1004396186398179364) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 210014909153342) (lf 93469226729514) (lf 210014909153342) (lf 210014909153342)))) (node (node (node (lf 13221666949) (lf 3178813) (lf 1062942978333311018) (lf 13221666949)) (node (lf 864779649745617040) (lf 138553498271811) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 105565935550622) (lf 7822284272944942678060) (lf 105565935550622) (lf 105565935550622)) (node (lf 1728667) (lf 6494019600652427411464) (lf 1728667) (lf 1728667))) (node (node (lf 42334217707533) (lf 3441009) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288703019) (lf 1135020365459341328) (lf 3288703019) (lf 3288703019)) (node (lf 114912455614661) (lf 7379562422871689527354) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241477) (lf 7231889365801174908940) (lf 15638241477) (lf 15638241477))) (node (node (lf 114909770817679) (lf 107214463729692) (lf 114909770817679) (lf 114909770817679)) (node (lf 92487031301390908245950482) (lf 1135020365996212248) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1504246261309063182) (lf 1004392886252634124) (lf 1504246261309063182) (lf 1504246261309063182)) (node (lf 7315726385) (lf 6493992585651732906004) (lf 7315726385) (lf 7315726385))) (node (node (lf 1253401) (lf 138550545121315) (lf 1253401) (lf 1253401)) (node (lf 1405154423445291032) (lf 954876376337989660) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 990910679573217476) (lf 950363986388828202) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3514795) (lf 127554087092280) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13356032135) (lf 3162439) (lf 8560226095687728234544) (lf 13356032135)) (node (lf 10773348923200854310916) (lf 864770297587531792) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630403) (lf 8264961099116549947444) (lf 1630403) (lf 1630403)) (node (lf 16980353237) (lf 882780298319167496) (lf 16980353237) (lf 16980353237))) (node (node (lf 918813498284261508) (lf 3359103) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130304007577771) (lf 6641539518842936737816) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443753096) (lf 1135030263882711098) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15503777959) (lf 1062926485121597452) (lf 15503777959) (lf 15503777959))) (node (node (lf 7674638256168252850312) (lf 123158389325852) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825639475) (lf 819749693805658140) (lf 3825639475) (lf 3825639475)) (node (lf 44535523156041) (lf 950352989393338382) (lf 44535523156041) (lf 44535523156041)) (node (lf 13724904574675183108148) (lf 936830091722686484) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7969714099905612644488) (lf 138550680248374) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1126004372998078634) (lf 7084360459103108497438) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2023641) (lf 1044957720908464176) (lf 2023641) (lf 2023641)) (node (lf 3522833) (lf 1062977066146562152) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 8707718976887310499876) (lf 1204359)) (node (lf 1288046537603203086) (lf 900827140743299136) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 35738356244535) (lf 7527172388865490616350) (lf 35738356244535) (lf 35738356244535)) (node (lf 14564368585) (lf 720652915320127496) (lf 14564368585) (lf 14564368585))) (node (node (lf 110511187370117) (lf 3391835) (lf 8707800055974254477374) (lf 110511187370117)) (node (lf 15637733541) (lf 8264952072126085890064) (lf 15637733541) (lf 15637733541)) (node (lf 8412634141899923931268) (lf 1135020367875260468) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 720657313635139596) (lf 1892581) (lf 1892581))) (node (node (lf 7600770206283894702214) (lf 138551552507920) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 2886000655) (lf 8264952076524132401176) (lf 2886000655) (lf 2886000655)) (node (lf 100344827939109294114947140) (lf 8265069196502723313736) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846250155) (lf 855771899660582926) (lf 16846250155) (lf 16846250155))) (node (node (lf 117108257235091) (lf 954870333990141982) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148048020) (lf 900819985864507420) (lf 12148048020) (lf 12148048020)) (node (lf 114912858317001) (lf 14966587448) (lf 114912858317001) (lf 114912858317001)) (node (lf 16980599019) (lf 936839992696242214) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630618117) (lf 3522863) (lf 792727000690589738) (lf 4630618117)) (node (lf 8191210140627843072142) (lf 138551888470088) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228309023) (lf 6863008545114027376684) (lf 4228309023) (lf 4228309023)) (node (lf 1007643) (lf 792721504474628104) (lf 1007643) (lf 1007643))) (node (node (lf 11476787339) (lf 3211625) (lf 11476787339) (lf 11476787339)) (node (lf 90068884532266470469812234) (lf 7822284257551779889168) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 40136939708425) (lf 7822320307239519846454) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 130852622270476) (lf 1876069) (lf 1876069))) (node (node (lf 10035389073414974177288) (lf 900827138058944536) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4362477613) (lf 7600923333064909127704) (lf 4362477613) (lf 4362477613)) (node (lf 130305886822541) (lf 1004399483054063624) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413930598572) (lf 8707800029585975410702) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3691192343) (lf 819754099167117364) (lf 3691192343) (lf 3691192343)) (node (lf 135802505322663) (lf 954868679756480540) (lf 135802505322663) (lf 135802505322663)) (node (lf 679955) (lf 1004407181514620964) (lf 679955) (lf 679955)) (node (lf 1843393) (lf 936845490254381104) (lf 1843393) (lf 1843393)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 855780690384846896) (lf 1006706695)) (node (lf 1008911880453030032) (lf 6715299469142098378768) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 4362592305) (lf 1135017068803457068) (lf 4362592305) (lf 4362592305)) (node (lf 9224371956932425629850) (lf 7674611221371986198536) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 81000833945388945089052676) (lf 3539313) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3020251149) (lf 711652306021744664) (lf 3020251149) (lf 3020251149)) (node (lf 119311039013061) (lf 8265006138411358617658) (lf 119311039013061) (lf 119311039013061)) (node (lf 15369543845) (lf 1071950179198124044) (lf 15369543845) (lf 15369543845))) (node (node (lf 114908697043081) (lf 107214597963804) (lf 114908697043081) (lf 114908697043081)) (node (lf 102816485367955) (lf 774706000279355420) (lf 102816485367955) (lf 102816485367955)) (node (lf 131405666967751) (lf 950356287794053132) (lf 131405666967751) (lf 131405666967751)) (node (lf 202317388120112) (lf 8707601874500905631764) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 10330573011789929414664) (lf 878304194132918326) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4228341803) (lf 138552692867100) (lf 4228341803) (lf 4228341803)) (node (lf 990909030104334484) (lf 1044951123436044330) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3211529) (lf 882809991307231294) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13745036271621) (lf 3457353) (lf 8707908134668730171440) (lf 13745036271621)) (node (lf 11611185285) (lf 954842291477118992) (lf 11611185285) (lf 11611185285)) (node (lf 55530505183301) (lf 7822257255745224917044) (lf 55530505183301) (lf 55530505183301)) (node (lf 1826975) (lf 130851010969608) (lf 1826975) (lf 1826975))) (node (node (lf 918828891648401540) (lf 3473791) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390243469) (lf 7526983234382605828120) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893214411) (lf 8265042170506912530496) (lf 13893214411) (lf 13893214411)) (node (lf 1621353597059760200) (lf 8707718963693170966540) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 82814444134824463330082835) (lf 810734797835231262) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3557187605) (lf 918828887084204060) (lf 3557187605) (lf 3557187605)) (node (lf 53331750412361) (lf 122605076414478) (lf 53331750412361) (lf 53331750412361)) (node (lf 974951) (lf 1071964473386369044) (lf 974951) (lf 974951))) (node (node (lf 972865490711117960) (lf 878307492936286266) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4362559541) (lf 6863008537417445982238) (lf 4362559541) (lf 4362559541)) (node (lf 1728663) (lf 130856850423856) (lf 1728663) (lf 1728663)) (node (lf 3293461) (lf 6494019616045590200356) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335435) (lf 3260709) (lf 936838890231824420) (lf 1335435)) (node (lf 10551816850382935736334) (lf 927848738507571264) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592311) (lf 8265060166213724373022) (lf 4362592311) (lf 4362592311)) (node (lf 1843417) (lf 7010393326728413020168) (lf 1843417) (lf 1843417))) (node (node (lf 13490069641) (lf 3408225) (lf 936856482417868868) (lf 13490069641)) (node (lf 11879620745) (lf 7527091316375616405520) (lf 11879620745) (lf 11879620745)) (node (lf 5302198343) (lf 7084387493895012302902) (lf 5302198343) (lf 5302198343)) (node (lf 1876131) (lf 8707529812508821061644) (lf 1876131) (lf 1876131))) (node (node (lf 927828394254614662) (lf 878288798956634136) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1360121175547920422) (lf 7600878297068635340824) (lf 1360121175547920422) (lf 1360121175547920422)) (node (lf 130306155323595) (lf 8265096220299510841420) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742797) (lf 1071947980309053454) (lf 7315742797) (lf 7315742797))) (node (node (lf 117110136316053) (lf 138551552622622) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638441930791) (lf 1008906378532012060) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912858284177) (lf 116012436684880) (lf 114912858284177) (lf 114912858284177)) (node (lf 1135045111048913082) (lf 801734202898137130) (lf 1135045111048913082) (lf 1135045111048913082)))) (node (node (node (lf 9463472261) (lf 3359031) (lf 8560145027595900534826) (lf 9463472261)) (node (lf 123705863954585) (lf 138552156905548) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691405495) (lf 1135007173198659628) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810635) (lf 1062937482117349384) (lf 1810635) (lf 1810635))) (node (node (lf 7453250302387237781643) (lf 3178861) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129205167022219) (lf 7822320286348798918672) (lf 129205167022219) (lf 129205167022219)) (node (lf 57730333745221) (lf 8265060179407863906358) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258149) (lf 7010501415318493364236) (lf 7047258149) (lf 7047258149))) (node (node (lf 79724190736521) (lf 1008913529116033048) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879686289) (lf 7600959361861928157208) (lf 11879686289) (lf 11879686289)) (node (lf 8707800064226900869260) (lf 1004417075240370184) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413527748780) (lf 792721505279934484) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10268893319) (lf 837768491234181172) (lf 10268893319) (lf 10268893319)) (node (lf 1107986125593821334) (lf 927851479636181020) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728659) (lf 1062972118612672548) (lf 1728659) (lf 1728659)) (node (lf 3219847) (lf 96767761612848) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 7231979457584931782704) (lf 9597689991)) (node (lf 417827) (lf 7822104113566684741648) (lf 417827) (lf 417827)) (node (lf 106115691323553) (lf 1135020367338389548) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510321693) (lf 7231916385199915925512) (lf 6510321693) (lf 6510321693))) (node (node (lf 95117487743115) (lf 3277173) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288702989) (lf 837753097467166744) (lf 3288702989) (lf 3288702989)) (node (lf 119310502109321) (lf 1135017069742981178) (lf 119310502109321) (lf 119310502109321)) (node (lf 6912794663) (lf 7231916387398939181068) (lf 6912794663) (lf 6912794663))) (node (node (lf 97317584773257) (lf 107215269134364) (lf 97317584773257) (lf 97317584773257)) (node (lf 133603213631667) (lf 864777994168942620) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405532717199) (lf 950373879980359692) (lf 131405532717199) (lf 131405532717199)) (node (lf 1990771) (lf 6567833605142233874452) (lf 1990771) (lf 1990771))) (node (node (lf 10330573028832560971784) (lf 878307492667850806) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105015911276715) (lf 6862963501421172195358) (lf 105015911276715) (lf 105015911276715)) (node (lf 680007) (lf 116009886187562) (lf 680007) (lf 680007)) (node (lf 3178765) (lf 130854635700286) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740205138888510980100) (lf 3359055) (lf 130853695815728) (lf 9740205138888510980100)) (node (lf 99517413499013) (lf 7084261372214724771856) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 7527136372163099492404) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 193520556802136) (lf 8560145008904202862600) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 2080514063) (lf 89619861569552) (lf 2080514063) (lf 2080514063)) (node (lf 792728653582860428) (lf 6641602569237720039448) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893197963) (lf 8265060184905422045248) (lf 13893197963) (lf 13893197963)) (node (lf 1908965) (lf 8560226075896518934540) (lf 1908965) (lf 1908965))) (node (node (lf 12013723795) (lf 819744752982736926) (lf 12013723795) (lf 12013723795)) (node (lf 3825639445) (lf 138550008184860) (lf 3825639445) (lf 3825639445)) (node (lf 53331750412305) (lf 950349691261059092) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023655) (lf 792723705108496420) (lf 2023655) (lf 2023655))) (node (node (lf 1946378251) (lf 927848738104918074) (lf 1946378251) (lf 1946378251)) (node (lf 3959857181) (lf 8264961087021922041886) (lf 3959857181) (lf 3959857181)) (node (lf 2023623) (lf 950373883335802942) (lf 2023623) (lf 2023623)) (node (lf 3490073) (lf 1071950180808736804) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490077) (lf 1071953479343669284) (lf 77978150488493595035746308)) (node (lf 12550660251) (lf 1008908582051905594) (lf 12550660251) (lf 12550660251)) (node (lf 3557138461) (lf 1135009371282423838) (lf 3557138461) (lf 3557138461)) (node (lf 6510288981) (lf 122608298131518) (lf 6510288981) (lf 6510288981))) (node (node (lf 9731907719) (lf 3391829) (lf 936856480001851448) (lf 9731907719)) (node (lf 10847144912192639614982) (lf 7084324422609508073488) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125908377215173) (lf 7527172400960118521908) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101272225) (lf 8707800026287440527368) (lf 15101272225) (lf 15101272225))) (node (node (lf 113809185431691) (lf 837748699420712976) (lf 113809185431691) (lf 113809185431691)) (node (lf 3288686631) (lf 8264916047727113371672) (lf 3288686631) (lf 3288686631)) (node (lf 59928551710733) (lf 8265096213702441074752) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960235) (lf 1071986463082381324) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190542357) (lf 864777994168983582) (lf 46731190542357) (lf 46731190542357)) (node (lf 7852171301) (lf 918833285130780700) (lf 7852171301) (lf 7852171301)) (node (lf 6510223437) (lf 122606553661476) (lf 6510223437) (lf 6510223437)) (node (lf 1908953) (lf 936838893184614436) (lf 1908953) (lf 1908953)))) (node (node (node (lf 1089541) (lf 3326247) (lf 1071961176059396134) (lf 1089541)) (node (lf 105014166282391) (lf 138551350525987) (lf 105014166282391) (lf 105014166282391)) (node (lf 4362592287) (lf 1135030262003662878) (lf 4362592287) (lf 4362592287)) (node (lf 761931) (lf 639585917635510280) (lf 761931) (lf 761931))) (node (node (lf 2885787659) (lf 3539297) (lf 2885787659) (lf 2885787659)) (node (lf 127555161342116) (lf 7527109330774125920272) (lf 127555161342116) (lf 127555161342116)) (node (lf 13490512007) (lf 1135009372893036598) (lf 13490512007) (lf 13490512007)) (node (lf 1990891) (lf 792721504743063564) (lf 1990891) (lf 1990891))) (node (node (lf 26939175854089) (lf 819744752580083736) (lf 26939175854089) (lf 26939175854089)) (node (lf 1450033) (lf 7379535382582227583000) (lf 1450033) (lf 1450033)) (node (lf 130306155323589) (lf 1135030265627541588) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639725) (lf 7674638246268285353998) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7822230218758660702340) (lf 878307491996762156) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730988573316399126) (lf 927843783054671900) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709085524113) (lf 15973638304) (lf 123709085524113) (lf 123709085524113)) (node (lf 210014909153342) (lf 1044928582776586282) (lf 210014909153342) (lf 210014909153342)))) (node (node (node (lf 11074117765) (lf 3211577) (lf 8560226092389193351210) (lf 11074117765)) (node (lf 123705863905425) (lf 138552693514324) (lf 123705863905425) (lf 123705863905425)) (node (lf 105565935583414) (lf 7379562415175108132908) (lf 105565935583414) (lf 105565935583414)) (node (lf 1826971) (lf 8707601867903835865096) (lf 1826971) (lf 1826971))) (node (node (lf 42332338626565) (lf 3285391) (lf 42332338626565) (lf 42332338626565)) (node (lf 1053944578863022218) (lf 1135019265947697168) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99135754491495030974873608) (lf 8265096208204882935862) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7852564517) (lf 6494019602851450667020) (lf 7852564517) (lf 7852564517))) (node (node (lf 97316511015049) (lf 94568939094044) (lf 97316511015049) (lf 97316511015049)) (node (lf 32439284441139) (lf 1135019266484568088) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535523139599) (lf 116009215295500) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040902862) (lf 1062937482922655764) (lf 16040902862) (lf 16040902862))) (node (node (lf 12282224791) (lf 1008905283517022260) (lf 12282224791) (lf 12282224791)) (node (lf 35737953542169) (lf 954875276826345500) (lf 35737953542169) (lf 35737953542169)) (node (lf 102762089264516544363790356) (lf 1004399485335765034) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3318163) (lf 97867273240626) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 8560172052492199690288) (lf 11208351879)) (node (lf 1351717) (lf 810727101253779472) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 7084369478396991160372) (lf 565315) (lf 565315)) (node (lf 15101305037) (lf 801715504221143048) (lf 15101305037) (lf 15101305037))) (node (node (lf 112711552868493) (lf 3187075) (lf 112711552868493) (lf 112711552868493)) (node (lf 7315234829) (lf 954846689523630104) (lf 7315234829) (lf 7315234829)) (node (lf 8560226109437932765320) (lf 1135020368277913658) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577847527) (lf 792710508016173068) (lf 16577847527) (lf 16577847527))) (node (node (lf 7674566190327676371080) (lf 116559171977244) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8929061900174174208146) (lf 1008893184392282140) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8781650092566125265038) (lf 130856850128908) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1126035163082014898) (lf 1071953478269927444) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 119307817394325) (lf 1008906383028650038) (lf 119307817394325) (lf 119307817394325)) (node (lf 102816351084699) (lf 1135001674700914718) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777875) (lf 950367285326413872) (lf 1777875) (lf 1777875)) (node (lf 3408145) (lf 1062963872007028816) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 936838887815708708) (lf 1335429)) (node (lf 1946329101) (lf 138550947897402) (lf 1946329101) (lf 1946329101)) (node (lf 1423169371576303644) (lf 7822284265248361283614) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 6510288921) (lf 130857723224172) (lf 6510288921) (lf 6510288921))) (node (node (lf 84122371432581) (lf 3359063) (lf 7674728344649111994430) (lf 84122371432581)) (node (lf 1035927981061849222) (lf 6862999522521609830416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377182341) (lf 8265060178308352278580) (lf 125908377182341) (lf 125908377182341)) (node (lf 942183) (lf 6493893502061884063756) (lf 942183) (lf 942183))) (node (node (lf 113810124955787) (lf 918841536031588368) (lf 113810124955787) (lf 113810124955787)) (node (lf 3288653839) (lf 7084360455804573614104) (lf 3288653839) (lf 3288653839)) (node (lf 59929625468997) (lf 7822338331533634011208) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846282987) (lf 6493920524759159963662) (lf 16846282987) (lf 16846282987))) (node (node (lf 83418980840616371454885892) (lf 900827138461597726) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12148162724) (lf 138550545121308) (lf 12148162724) (lf 12148162724)) (node (lf 53331750363153) (lf 122606956314666) (lf 53331750363153) (lf 53331750363153)) (node (lf 1007723) (lf 90170691846180) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4630585349) (lf 3408175) (lf 7674638261661448142890) (lf 4630585349)) (node (lf 8191075032088930599054) (lf 954873085252239432) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228341791) (lf 7527082324569524437036) (lf 4228341791) (lf 4228341791)) (node (lf 679963) (lf 7231790284410349322248) (lf 679963) (lf 679963))) (node (node (lf 11476770955) (lf 3309923) (lf 11476770955) (lf 11476770955)) (node (lf 127555161325704) (lf 7379562399781945344016) (lf 127555161325704) (lf 127555161325704)) (node (lf 8486430125394151096454) (lf 7822284278442500816950) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990819) (lf 936836692819181580) (lf 1990819) (lf 1990819))) (node (node (lf 44531361882121) (lf 837753098071392280) (lf 44531361882121) (lf 44531361882121)) (node (lf 532529) (lf 1135009370879770648) (lf 532529) (lf 532529)) (node (lf 130306155323533) (lf 950352988990685192) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307497500845) (lf 1071954577378918414) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1677910035) (lf 138550009159724) (lf 1677910035) (lf 1677910035)) (node (lf 100617327796375) (lf 900825483422728220) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008921229322158224) (lf 950356289404665892) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2072801) (lf 96767761121328) (lf 2072801) (lf 2072801)))) (node (node (node (lf 13221798021) (lf 3195197) (lf 801737494453698608) (lf 13221798021)) (node (lf 1008894837821472912) (lf 138553499082848) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 105015844192414) (lf 8265006130714777223212) (lf 105015844192414) (lf 105015844192414)) (node (lf 2056395) (lf 765686707202113544) (lf 2056395) (lf 2056395))) (node (node (lf 42333143932933) (lf 3457393) (lf 42333143932933) (lf 42333143932933)) (node (lf 3020251173) (lf 8265096187314162008080) (lf 3020251173) (lf 3020251173)) (node (lf 128106595147973) (lf 7527136375461634375738) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 7674611223571009454092) (lf 15638241445) (lf 15638241445))) (node (node (lf 114910844559503) (lf 100059182293020) (lf 114910844559503) (lf 114910844559503)) (node (lf 102816619602099) (lf 8265096191712208519192) (lf 102816619602099) (lf 102816619602099)) (node (lf 1504246261309030414) (lf 1004393985764278284) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 7315529777) (lf 6567779561946705330196) (lf 7315529777) (lf 7315529777))) (node (node (lf 31337759301641) (lf 138550545244212) (lf 31337759301641) (lf 31337759301641)) (node (lf 1405158271937314840) (lf 1008919572671741980) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 8117540287063797563540) (lf 1004407181917274154) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3547567) (lf 129753110380600) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 3375433) (lf 8707800048277673082928) (lf 7305658333200028598407)) (node (lf 10773348927598900822020) (lf 900799095143366672) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663171) (lf 1135007173735530548) (lf 1663171) (lf 1663171)) (node (lf 16980353229) (lf 936823494652919816) (lf 16980353229) (lf 16980353229))) (node (node (lf 7527046280383705464964) (lf 3383707) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 6715326495137909162008) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 7527172407557188288576) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 7231979437793722482700) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7674638256168252833928) (lf 16912769052) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 31339638579237) (lf 837764092583575580) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750412365) (lf 1004396184921784334) (lf 53331750412365) (lf 53331750412365)) (node (lf 1675403389523623988) (lf 130851816275988) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 972865490711134356) (lf 138550679461942) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1126004372998078618) (lf 7822230222052832739358) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1777815) (lf 1062965522348212272) (lf 1777815) (lf 1777815)) (node (lf 3391763) (lf 130857454272616) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 7674728330355460833316) (lf 1335431)) (node (lf 1288063580369010710) (lf 918839888039215168) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 4362592315) (lf 8265042151815214858270) (lf 4362592315) (lf 4362592315)) (node (lf 1777877) (lf 6272523563778688778248) (lf 1777877) (lf 1777877))) (node (node (lf 13490004101) (lf 3473755) (lf 1071971073274806334) (lf 13490004101)) (node (lf 11879637129) (lf 1135006071807967248) (lf 11879637129) (lf 11879637129)) (node (lf 8412670170696942895236) (lf 8265096207105371308084) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925349) (lf 6272559594774731063308) (lf 1925349) (lf 1925349))) (node (node (lf 927820697673220230) (lf 89620398440472) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4228210703) (lf 1135006072344838168) (lf 4228210703) (lf 4228210703)) (node (lf 100344237589254090412032012) (lf 1135023667752370248) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15772246187) (lf 936836692953399310) (lf 15772246187) (lf 15772246187))) (node (node (lf 117110136283283) (lf 1008895937332641822) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 918834384642424860) (lf 1499191) (lf 1499191)) (node (lf 123709085573325) (lf 122608298491966) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980598971) (lf 1062940782262845478) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 2483200005) (lf 3162419) (lf 1071954579257966634) (lf 2483200005)) (node (lf 8191210140077751713934) (lf 954875282128011340) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 516151) (lf 7084369473998944649260) (lf 516151) (lf 516151)) (node (lf 12765696388744587329562) (lf 87970057486344) (lf 12765696388744587329562) (lf 12765696388744587329562))) (node (node (lf 13624270987) (lf 3260777) (lf 13624270987) (lf 13624270987)) (node (lf 102815948431499) (lf 8265006115321614434320) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729259986953) (lf 8265042165009354391606) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315726437) (lf 87970326413324) (lf 7315726437) (lf 7315726437))) (node (node (lf 10035389090457605750796) (lf 927848735823216664) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3288702993) (lf 7822284261949826400280) (lf 3288702993) (lf 3288702993)) (node (lf 130306960629901) (lf 1004407179635572744) (lf 130306960629901) (lf 130306960629901)) (node (lf 1067481769849749676) (lf 1071971070053580814) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3691241495) (lf 819754092724666420) (lf 3691241495) (lf 3691241495)) (node (lf 855784546461073558) (lf 1008911876090232860) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1745107) (lf 950373881590972452) (lf 1745107) (lf 1745107)) (node (lf 16913268928) (lf 1044931881311469616) (lf 16913268928) (lf 16913268928)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 936845484885475376) (lf 2617319431)) (node (lf 303139) (lf 6862873421732043227152) (lf 303139) (lf 303139)) (node (lf 35738356228145) (lf 7822338316140471222316) (lf 35738356228145) (lf 35738356228145)) (node (lf 1810525) (lf 8560054936911655288840) (lf 1810525) (lf 1810525))) (node (node (lf 81000834017446539126980612) (lf 3178869) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7315234859) (lf 774702701744455704) (lf 7315234859) (lf 7315234859)) (node (lf 128107132035269) (lf 1135012671696404538) (lf 128107132035269) (lf 128107132035269)) (node (lf 1062977070777794724) (lf 765688910251900940) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 97317584773261) (lf 102265520603164) (lf 97317584773261) (lf 97317584773261)) (node (lf 133603213615283) (lf 810734797835190300) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912858267791) (lf 1004399483322499084) (lf 114912858267791) (lf 114912858267791)) (node (lf 202317387923504) (lf 738671710534139924) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 10330573028832560988180) (lf 864791188308672547) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3959840811) (lf 138553498271772) (lf 3959840811) (lf 3959840811)) (node (lf 729159) (lf 1062965521945559082) (lf 729159) (lf 729159)) (node (lf 3227913) (lf 936853186835775550) (lf 3227913) (lf 3227913)))) (node (node (node (lf 40133852209157) (lf 3375437) (lf 1071984266475012144) (lf 40133852209157)) (node (lf 15369347237) (lf 1008885487810871312) (lf 15369347237) (lf 15369347237)) (node (lf 46734143692805) (lf 8264979113515059462196) (lf 46734143692805) (lf 46734143692805)) (node (lf 1843297) (lf 74774575775752) (lf 1843297) (lf 1843297))) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 130304007577765) (lf 7822131139562495524888) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772262603) (lf 1135017070145634368) (lf 15772262603) (lf 15772262603)) (node (lf 15638257865) (lf 1071961174314565644) (lf 15638257865) (lf 15638257865))) (node (node (lf 10134659219) (lf 810737553727979550) (lf 10134659219) (lf 10134659219)) (node (lf 7852171315) (lf 927836086473162780) (lf 7852171315) (lf 7852171315)) (node (lf 5436465225) (lf 1004407180038225934) (lf 5436465225) (lf 5436465225)) (node (lf 974903) (lf 1071971070456234004) (lf 974903) (lf 974903))) (node (node (lf 1269787) (lf 900827140340645946) (lf 1269787) (lf 1269787)) (node (lf 4362559533) (lf 7084369466302363254814) (lf 4362559533) (lf 4362559533)) (node (lf 1827015) (lf 122608297689144) (lf 1827015) (lf 1827015)) (node (lf 3375385) (lf 7010528450110397169700) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597579) (lf 3309861) (lf 1071950180942954534) (lf 1597579)) (node (lf 88521357615255) (lf 954868685058244672) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738356211743) (lf 1135019266887221278) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101272217) (lf 7674476113383164837896) (lf 15101272217) (lf 15101272217))) (node (node (lf 13490135177) (lf 3440993) (lf 8707908152260916215888) (lf 13490135177)) (node (lf 15637815461) (lf 7822239221555506102288) (lf 15637815461) (lf 15637815461)) (node (lf 6912860231) (lf 7379535399074901999670) (lf 6912860231) (lf 6912860231)) (node (lf 1925351) (lf 1071938084570038284) (lf 1925351) (lf 1925351))) (node (node (lf 1187857) (lf 878296495538143256) (lf 1187857) (lf 1187857)) (node (lf 1360113478563840014) (lf 7822239225953552613400) (lf 1360113478563840014) (lf 1360113478563840014)) (node (lf 130305886871749) (lf 1135023668020805708) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315693645) (lf 7231889366900686536718) (lf 7315693645) (lf 7315693645))) (node (node (lf 117110136283269) (lf 878304193461829676) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772698647) (lf 138550679355420) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709085573265) (lf 122609506451536) (lf 123709085573265) (lf 123709085573265)) (node (lf 16980599021) (lf 93469226237994) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 10000343173) (lf 3424567) (lf 8707718980185845383210) (lf 10000343173)) (node (lf 106113677910161) (lf 954876383787122766) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115691405471) (lf 7084387488397454164012) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056413) (lf 130852622237704) (lf 2056413) (lf 2056413))) (node (node (lf 1155085) (lf 3195245) (lf 1155085) (lf 1155085)) (node (lf 837764100167843978) (lf 8265042144118633463824) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 57729259970569) (lf 1135019268497834038) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852630117) (lf 7674584201973245181964) (lf 7852630117) (lf 7852630117))) (node (node (lf 88520417992845) (lf 138549405089816) (lf 88520417992845) (lf 88520417992845)) (node (lf 106114751766673) (lf 8265042148516679974936) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898132620) (lf 130856044789768) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407344877774) (lf 801728704534691860) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 12282175639) (lf 878304193998700596) (lf 12282175639) (lf 12282175639)) (node (lf 1107989974220062870) (lf 954873077803057180) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1744981) (lf 130856850325540) (lf 1744981) (lf 1744981)) (node (lf 3252619) (lf 855781796473192498) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 7674701315354766327856) (lf 10134560903)) (node (lf 1351843) (lf 8264825971336519286800) (lf 1351843) (lf 1351843)) (node (lf 12953575601) (lf 8265096202707324796972) (lf 12953575601) (lf 12953575601)) (node (lf 6241820749) (lf 7674638242969750470664) (lf 6241820749) (lf 6241820749))) (node (node (lf 112709673787531) (lf 3309941) (lf 112709673787531) (lf 112709673787531)) (node (lf 7315267629) (lf 864774695634042904) (lf 7315267629) (lf 7315267629)) (node (lf 128106595131529) (lf 7822338323837052616762) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 7674638245168773726220) (lf 16040927463) (lf 16040927463))) (node (node (lf 114909770817673) (lf 109962102112284) (lf 114909770817673) (lf 114909770817673)) (node (lf 133603213598867) (lf 900806791724777500) (lf 133603213598867) (lf 133603213598867)) (node (lf 131405532684431) (lf 1004417075508805644) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986913395) (lf 792714902036152340) (lf 7986913395) (lf 7986913395))) (node (node (lf 88520954929301) (lf 900827140072210486) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015911276699) (lf 7084324430306089467934) (lf 105015911276699) (lf 105015911276699)) (node (lf 974919) (lf 116010288349232) (lf 974919) (lf 974919)) (node (lf 3195149) (lf 936856485370658884) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740205143286557491204) (lf 3457359) (lf 855781789896474674) (lf 9740205143286557491204)) (node (lf 125906229502117) (lf 7822131135164449013776) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 7600923348458071916596) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 193520556802128) (lf 7674728314962298044424) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 43432789811215) (lf 107212047613968) (lf 43432789811215) (lf 43432789811215)) (node (lf 1062946280693907620) (lf 6715389545532692463640) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15772246155) (lf 1135019269168922688) (lf 15772246155) (lf 15772246155)) (node (lf 15638241481) (lf 8707800028486463782924) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013756563) (lf 878301993499017246) (lf 12013756563) (lf 12013756563)) (node (lf 7852204085) (lf 819754091852234780) (lf 7852204085) (lf 7852204085)) (node (lf 5436465169) (lf 950352989795991572) (lf 5436465169) (lf 5436465169)) (node (lf 2023607) (lf 801730904363253796) (lf 2023607) (lf 2023607))) (node (node (lf 3959660571) (lf 954865381221548067) (lf 3959660571) (lf 3959660571)) (node (lf 3959791645) (lf 1135007172259135518) (lf 3959791645) (lf 3959791645)) (node (lf 1630359) (lf 1004417078864248894) (lf 1630359) (lf 1630359)) (node (lf 3522841) (lf 7010555471708161441828) (lf 3522841) (lf 3522841)))))))
set_option maxRecDepth 524288 in
private def p41511 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13b60e483be897b006c15b836687b31c1c74340059cde0f64718837d05220012206c70d05850e861898e55063244721cfc839109905c63898e88800b3a2c72584ed000a0a7c74240059cde1ae41ec8e310db6001437a84b1081a1dbc46e87c310ce0e841cf87bb096605c473f44b388d6013c36a849482e30f6471884b1081a05c435c8d391a76119c2388039097a12cc23f85e5111e1f4444d8c2f0f7a3a1c28787210cf231843d78c5e8f7b1b4c46187368f770f6471885030f7639fc233803908fd1eee1ec8d3b08d6013c36a8e83092d10362df85c31cfe0d36235804f0daa125a002c1711cde1ae41ce8e7b069a39a41ec8e3104be22d43de87df0fe2213c45f88d90ede1da42df85c30d221d7473f846b009e1b5424c8503000a3a1c39182e705ae387c72a8e89015e06361ee8746800b140c1cb85351c3e083c002840d08220f4416a83691caa006c38682c4800b083c0188e6f08a20f140c6800501aa047c1a144ed9c9609641ec8e3102e20a7c74286b90db61fd42df85c31cfe11ac02786d5092e12c437a88b3116e1eec3e18823109213b402d87bf1c511fd63fa8e4a9d0719ac30b85d08feb0a7c74281710d7209643fa87bb104613b402d8e290f7e211c3de88d90edd1efe73783cb08a21efc71d4c2f8c2e174a461c7071d051fd635c88d70edd1f1e3e387f49073239c414434d82e239bc1cd82590ec20f647188173069a20e43de8825106e1eec422829f1d0a13b41e5805b1c76114471487bf82960d0a1ecc17104be012c1ec8e870da60a0c14f836b07163a147348e8b0d721efa41dc7071d1120ae41288e910710f6641583d88f7f1d8412e87bf1cdd0f661ec8e1f009605c41488e4b1076395446180eb11b7055c71d48c38156447a41dc17104be42b41ec8e1f015e0b0a1ecc82b05ce0f62415ce6f06d60e2c7348e8b04ba1d8435f87bf85220a7c7258e8507361da446b87bb104620dc27680030699150e00982c287b302fc02581711cde097c14186d51cfe3a2c28883d88a7b17bc1df43db8a8618f429e43d98e360dfc6198c2f0cde150a0b8c2c905ee0bd41748e871c3e395438280a7225e44b473f86d507b20a4414f833d0676392c7378e850db60f6c718817103521adc23585bf1d160dfc3b788d911b61ef43df88b511821bd439184b10a0612520b8c25b02e205ec73483d707360ad441588e306da20ec1a447dd89f214fa1edce850d6e11ac70f82c90306083c01883db0a06125424c861509d617fc8768315062638ec7148e7b0a0f08a412643db814e1c1444943d9a25a39fc36a82f71d0e0bd470f82e91caa44bc05382c906d644c474586bf1d1638c4018820f014e1c1412d82c91a7234ec3ee87bb10520ad41ed83d90a0e224e39180d90fc7230c289c8990fc5141e107846b0a06144c2838495093218dc30a88930ba21f443368665113619fc5eb47dd8062083c23587dd11ae03642818499226716fc3b7513186d61c1412d838b1cd23a2c1eb86bf0ec20ad441487bb11ae1da2896c2f51c3e0ba472a80a705ee3a1c382825b05921b042889131225a39a41eb82b5226620a2896c03508ce0e2c8968e3090cb1f844718864a2630bd470f82f71d0e144436082e91caa1c14164825f05220a7c19e8e4b1cde3a1436d913122671eec45e8722a2633a1c70f85110d8211c423380a70e0a096c41488a9062a0ad43498e2907a20f5c3ae8e891cd20d9c00a801b02f6045c718855d041e0df429e8b86a25f029c1648027009e012c73f8e3108ce1b04288912d841e03643f087bf10ca11fc2e18e8aa257083c06c5129815238a40a091278686449622e8e3aa247238c40d51218e2e02ec162511f862a38a2456c7bf115a1a4a88ece291d1202d488dc7130585446641488e711791cf633286130d151ce639c86970e79445e3f2911591de202a08dc5e5101e239444841198232004c08d5113816a1c3416351118dd61c1c3a4487591a221d2887ce4b1cbe0c1c72a510d8ce2186c2d3868a9d073a2425c8e82a21719c42db86130c054426338859709ea158a883c0ed0cce094a867c673219d441680285092005440e05782eb01d5136e26d84cf0c0544063898742a1ff0f741b486a7058d43f638a82c2a1f71c4439f50f987e643de3cd87990d6543d6862823721e7081401250f1894a129c14744ed8db60a1a273c4ed0bd6139a388c7110e1e1952877c4fb0caa1c3c2b450ed8c4607c286dd0db0f6d43ae31181f2a1d32274873c8eb110d439610280bc911319842e38211100b22244728804a1c71974108867b21c3200c475889ca1bf13c428b50dd89fa15a286dc6030caa1df43bd87950d65220612f826105551f363e68880a1b31b7c3a050d7833a07c286ac5e30f4d434e33984a309ea16542b150d18ce2166c867c4a30acd433625186710b36158a865c7970f451d1e38982c68e8b1d1c34f8744a193202c47787f6a18f18940f943ed8f4e07d640988a511ed07ae0fa85ef03d50fae1f6865307d543160e08203046d430e392872b0d65310e6218bab07ee2dea621c3f9080a310a860c3390b16032c09b50bb83f242ea85fc7270e5a1aca85ec207046142ee20f90b6a173181c32c867ca16f06dc10b50b58b2642ce3078680a163183c33c50af815a02c432a50ad8d561a5c0258282a15705ec1b250a984ae09b2853c04501d9) (ReplayFast.packedGroup 6 0x14722837b01ea397c72a82cb08b222dc40d88e310a2102a0b8d1590e6903d673780051c8a0dec0028e450742387c01980f5079e095c0b883d107ba456c72a8269014e205c40d88e711c620a43f082b50e061c147438e8911b6140c06b811f224d236e8ac873682e305c446d8e5482e30f3c13281710581236e07a845f079e0d0c71d814b1c520c547258e890752443c88f4507817219521d0c2650742141c13283cf0742452472a88db028203d41e7912691b7236c74383a1116e205c473882901ea0f3c1328d3d1c5202a418a8e4b0752459474486eb051e1d0c00a806d06d2158c34c85230e6d236e07a826511b6004c055910691b70f3c69d80f511b634ec1d080f5079e099418a8e4b07523a24375828f001203bc1a084469a771c140028e450d8622dc40d88e31182140c39143a181ea0f3c0028e4504ae0f441ee8e55059e22dc40b88e710520e84743870522520ad246dc8db1c510e8669e8d3b01ea0f841ef9153079e0e82883ce29062a3a2472586eb07520a3a46dc141223a03ba1d0c8db01e103d61d080051c8a0b3c72a83a122b6387c1e78265000a391405782e3227903c6078800b01e920ee896881a874320ec1d08e7b079e39bc0028e4506f6114c616834f086e30da2a1c6eb0e26150c14743a19cf60f3c7378265000a34f41d082ab08a6141c41d8c3f134e0f5472a82c1057e443c009800b016a10bc1d790f517bd3a2e38682c087430f3c1328299074120ee2318e3a8a0f00148a18e44870739bc0028e4507063a2a1e7ce891076395416482ed1d0e0bac70f8507039a001472282571cde0dec361803304e2206447488471cde0014722837b1a7a441c73d8453079d441e389826507ba0b1c3a08745016a02ec374856290773a2419e833b000a20ec725915f062a38a41588d3b1a7a45b43838303015638ec114844b02260f7c00491070e2144963838302907720ec28381cd0592001472288b7103223a44239125102e239c414833b04ca095c14780671c5202a418b8e7b1d12111c1e882b50e061d02892ce6f000a39141bd839707520f242298e7a90771bac74445078a0e392c41d8e89223f1bac3a048b7800a44947224507916e39548af8507223d44964708e8a8a0f44942838e3aa2db43641555169822644ce032860290a7231c429483b916e395441d8e1f2266392c1898e7b22d20c547148141224a45b4221824d1c7545b671d916b8452112a8b4c8b71caa44cc72583131cf60cec71d83151c5208a422651339cde0014722883b1c3e0dec17c8e870d8622dc72a82c904ae09ac38182c9000a391412b881711ce20a489982b507a24592899c81911d2211c73780051c8a0dec34f8265015238a4033828f072e0ea489951658e0600147228257056a0f548b48e7a9077459441d8e86a2d30ea4887516784ae09a28b2c8b7000a02fc38d83028a0f052c28351638cca174273fc77f11bb18843808788916f0b2417682eb1d0e387c8b18e7f1c62459410780051c8a095c36180331cde0dec138881d118e237440d88e30fc2099434c86a70d5a1d741638e8b0016028c3b688b701b14596002826522ca0e5425e516584ca1d1c74451339cf6114c1e58e6e9cff39bc0028e4504ae0b241768e870d860bac70f803306f609c48b1881b11c623041328e8b1cfe44ca87fc26507520da487f86a100260a3a899c17b000a391412b86c3006639bc1bd8271103a231c46e9133034539fe0028e450d86002c0268e7f0a221c8c38182c6a2c7001472282570d8600cc737837b04e2206c471885107a20f7473d84530815458605a82c2a2bf0c4c73d511d80124474089515d8caa42bc29080f290d32264434515b800a0b8472251598d2a1d028abc6bd2151455607991538a4614dc32a5151894a13aa1d0c3a11c95453e0bd914d808a06828a5c6db0de9450e17082cf05c6387c72a8e87015e1c348a15149815e0afa8a3c7050e45451625886f4a2870bac1625141894e009289fc0a701b144ee23385c308f9443e132869f0d4e0a3c00a83689d0b0994009801b051e1a841b4418d9cbe0994725830f221e0c347148e891cf602d40c648e184ae1b1c1c3826a8f97185430146ed8dda180a3dfc7cb11c10f663838734800b1efc0028e5f1d121bac14a8e850e9a0f643a051378416082401250ad80ce0a3a3dfc7bf000a443a3efc8e90fbd3a0e35387408f731ee400347bf800a397c7378459227642b40028e5f04be1efc73d91371c963a0c00980af016a387c0b48e2902462a1c74487130dd60b0421e828ea27b103474347bf9d06001472f80b50f7d3a0e0b88e832277001472f82f11d0e44dc72582950e9a3a1289cc20907dd44de0028285055a3a2489ac71321b144c612c839b069544be3698734a25b238c428511d845238ea856c2c9000a397c12f82dd059a0b7c70f8e551d0e02bc2064e8384be0b0a734c7150ca912662358535093134e623386c50b8611fa462c6150ba120de298851f0ca91ffe47388368f9f1f3c3ff47c78c9e14fa0c7c76d031e1f1c46f48b78a0622da461c693117a239c45448bf8f0a180a45bc5bf0b86126473f48b188d61262433c06d0c051f0e3e188dd0ed1213e433884d918e2372411ce891c5202d43a347f58f9623123f8c8e710451f4634987cb11611efe1888e288f7b1ccc3ddc7090e161952287c7070e81)) (q (ReplayFast.packedGroup 6 0x20a633a882886c309941b048518cea214269cc0391a710b2e13082caa2c3098c8b047fd84c61ff2889c263222543c613090f0a4d71bac88050fd84c643f286ec67321b91d1e13187468507097c141449188d6124224bc46b092d1d9e2dd8766830316f40c0428f84c20a3a15fc263057d1a2e338868a8bab16dc2ea45cf8b6e173a2e9c5b70ba514062378500892711ac249449588d612522b1c6730ac512be23684ae858f098c16342c184c60b02162c26305890b0e13182c28acb19cc2b245618ce615822b3c6730acd15a6339856886cf09941b3436984ca0da21b2c26506c90d8e1328362a15709948555269837e431a11ac675046908be33a822ea17b19d485e42318cea08c2119c6750465493630d924ca3ef110c8fb43cf84c60f3a890c2632241431633a90c4a4cf02fc09d42378cea08da932c3530d65498e2528602a4c3085492fc6330a954976251859d09d5496e27a853ea4b345b401252578b4613922e6c5b70b99495633984a30c05494e0f781f3032a47928b6c67522d9494622181c70775493e27780bf0a7d493633886670b421a2a466c435186d21ce466887290e321c4261524b820a0424012524983f242da923c4f50cce165c29c5245847a449a921c671047a2142920c1b1042d48fe45b845aa47b1e543c986b2a477190491cc6530f4548de472887290c346b40e9480990c22022476c8ef11da1e9a91ac8a32467226c918c8ef11da48be3c884310f5148b63c8842d0eee1e9a915c3fd185948a632e879103fe10cc8b7d16f244f176c2ec91eca44b032c757518f8ea6152438d918ea33f19d4251859d233d476630c91d8a447039401245c78b66171a856c1872159488643e87e4a3e3198c8f848cd91ca233290fc247221948760c191838c2e460a90dc25f071d486602581a2a42f19bc3368c4908e631323e2c00711321f1290ac65d03f246da88dc2632235484e0d881d68ba316dc33685d0a423082c27c86548fdb21843f6487d91de21f2907c6df0e7d48363cb917a881b00f407541dd84c610320e9c1dd0bb6074a905d15b119148263fd885aa30716dc8c151978b6e465a903c0cb0ae604da411c5b71045233e46888ce8b9b121c2e648c58b6e19b4462520590ae116a8eec60b23b947662db866d23b1480e0dd8675047208bc0f981ef020a064c8f2483590c220d2900c8f51063234441851ff8cde1e8a8fec5b723b147ee21991eca3f3067c0cb8024a3ef19d40e38207046d47d63c884310f4d47ce33687a2a3e3032c10851ef89ea19521dcc71b0f450ede1db8601077147b61f68216a3d718640f751e98c7e19041f751278cea449a46dc21711b6116a8b8c6410c7245c28f3c09b21d5479604780850049478e2d984730b8920f6477883c911f23bc44785e4a2cb459422d51298c6a44a22e8c6190ba1217e430885ea3c323d443fc8d110fd477e03c81daa3bb061c0eb50b7886a42da8edd15f0cf947660ce85d0a3af10ec3d446798c1a163433c51d5821a434a8e9c34f077947462dd8654a39f42bc01251cd8e8a36a28e5c6030abe1d128e4c04b0049471e2f081d4a38b01e40ea51c3893613228dcc6752371470633a84412382017411a51c18cea11048b98829237f080c01251a9a35242da8dec60d0b1e19ea8ddc5f90c0246e621f90bca30719b42e848a38cba4472405c85710ba23bc452880b1146460c10b51638c3a16dc8b151b7a23a06c48dac8a7042e20564308814a367199c2d2868a907f239441f51b18cba183c88e91af83ae46b644f87fb91ca1fea8d5c77d0ef61aca8d4c1f52251469e42b885d11de229440588a3042e18ac33e48b7916e23b28bad175101546962ac8742a34701140d091a1803603ca617c5b7185d467e0868562a33716dc8cd519d8936180a8cdc66b0ba146662db85d0a32f12042e651958b3213d429d51938d961cd28c8cfc908b23ec28c7c4ef0a8146362db85cca3172294451418d8e0e06321b0c17b06c1432686481d6910f06c44435189894e180a8c3c3c508b5461607e821aa307176c33e5181916a1bd28bfc32f08b545f61a783eaa2f70d3c1f751798c4a07ba8bbc3c3074545d6477889aa2e719d42209171838e08c28b7c67d113623bc40588ed1c9534ee3128d3aa2db0814082822ea15b182c2d990ac9087218442151659146229442e515f9136456e47788eca2b31dfc0e39149869e0eea8a1c77708421e9a89ec89b217144b60ed837d03a944a63bb84390f4d449e22181c721794476307867ca21f128c27548878832080410b4871910e23ac4384e298c4a38a2883c5b30c0e172487490b8a15b17240eb8e87910e23ac3fc4e4ba1aa085a722c88711d62032714c23b1a7b06ec0f74d3b837e07ba409c8a51025200e475880291b7202c45bc8ef10ad21460dd90bc89ff082c27f86548e7b19c439e4829840a08c2136c03b04d9208e33584810b9d206e27e90cc8ffb02bc88d47038e261d02376c77d0dd9115e02280f2874322943fe4269815e03aa0c6c6cb0e6d03d607a818d04d203d400283a11cf60ea48878e8921b20aba1e7c70d015e0bcc16243a181ea397c1d083091ca90e8613480f51cbe0994188882284d339bc0028e4501ea397c13282691cf6115c1bd82db116e20644748847061a0c447258e891c521bac033828f072e0f2a165c6e5215909a61e883dd1cde) (q (ReplayFast.packedGroup 6 0x212a950c1f921c6085405f80f702cd4a7e24e854ea53b2c0c0c38b7088571e4421591eca53713c42a5529987263f2a94bc1c103014a56375828ea52712cc1ca486da1ce171a3e2c7c510d94a46920928f902623dc3d5528d8d9a1252276c28909d94a1605780f2a4ff013c36a8282a4f7226c340487589e2152223bc38b052a0ef21c9c39324f60e4c0b1815f10ea11dc5b88b030cee197430791c1113a227c43c92370ff649fc30b81830c6e19ac62485d308e20ee462384b309961bc415751c18cba42c21c9c393238149e61a783b687272dc423b927910ea2c0c30790b1113e48dc3fd839324ff4a040ea439396062dc423b92792162227c91b860f10ea185c0c181850c6e30b431e866b0ba611c491c8c47096613141c9849b093a03d462581450ac548e604e927e90eb21d491c927b8d12313a91ccb7108ee21d40b1807124722c0c32e90b1113a312443c86770c2e0ee494286fd2516460c336927aa51719dc3db5283a31a46640cf84948773268c4d3859d0e02312c27886170f1217f43be84e90f6e11c4243866d0a2a48f41dc5281960617840da8c3718a219b473f9281188d48e65b8847710ea2c0c307865d2162227c91b867704a219d430b85b71346269c33585a30b32311c625849d231a11c4293848b0a36130c37887890c0217f486d92390f6d4a0630b877f231a1e2423886f1098521d65819107189e183c43a527ba512463243ac47710ea2c0c93d80710c2e4a0c0e781b5186e1dfc7b68c51250219b48c687890d9a4a260268494a5072dc423b8b0324f242c445088cf00e24a046239283064e4a2425b8758a51342c444f92371136185c94386f1098611c48c6866d18a14a1e8ad87890ee2223c31687a4a50711dc0388b7124f22c0c858889d10f24a0462388750cee09446249283093612d424e8c4b021a158c0b484ef017e145a941c47716e249e458190b12502311c44f92370cee185c94286f1098611c494152858c2e0abc2599283a31a19b43db52818c2e49fe380927da4e613aa93dc18321eb460c628487596e211dc93c8071160621d4623861121e949e632e91c0a1eb470403884770cee094458190b1113e48dc44d866b0c2e46342388875188e471c26186f122b643d28e3c49b093a312c086918f89ea158a87ac6170f121dc43bf8c3721df10dc3d54e8b8e3614fa43ac48121ad18de30b8183233111de5b88b03189a182c330818721ea18dc0af816308ee3124745867b189e09042d38bdf188e06c423981d51d0e171a23bc637029a43d45b88b03189a061c330860b134a26842d285a30b32313c1288c47189642c424e889b113a227c43e90e70ff6171c0ea81d308ee06d40d781b3186e47dc61f81ff07fa153c87183cb014a21163dc88448c6f43d45b88b03189a061c330860b0c6e31248c7809d188e11cc2e3888b111a21d43e791c7098918de8e090f516e22c0c62681870cc2182c2d986772162094444d889d113e21f487387fb0b8e075423885e1036a30dc87791f7187e07fc8718c51017e19bc29d87910c6d43d65b88b03189a061c330860b00e243d4624918f02c63a2c33d8c4f0b4e167c6238c4b08e6127427885c7110a21f42a44e8b98922c0c62681870cc2182c44e90e70b8e3a2c2398c4724ef1884380927589d249ce2fe8788a31f2dc458181870cc2182c8c785c7110a439c88a889d0cf6313c1208bdf03f249c60d892618876085a8c7c47108e6435c62350f596e22c0c62681870cc2182c87a81590b4a168c2cc8c4f188e312c858849d113a439c2e384bf030e198430590b1113a439c2e384711142233c44d887d18a219bc8c752538a3a195287ad0f52383313c883c7af18a143fe46787528c6f13bc27a8637189621fc2a450f580e22dc45818c4d030e198430585b30cee42c4128889b113a439c2e3847121ae311c25a90f5017e04fc87181ff187e47dc61b81b50eee223a87acb711606061c30586612162227487385c700e211c486b8c47097e12d41ed871b16e22c0c33090b11142233c44d887d0cee09448778169064e1d6a877c0f7021a153c62550d78e02139a745cc4d160611c42e38189185a3a2c15787010d9a1242745c27b04f222c2477c77f0f1123ae081926091d3128c27148e7807e010c2e748e58392238e031860291b3122c8c648d183860092463c5150a9221f443b48bb8c32494a457c7070e6d22ae0e391c0915319d487a48898b662222452c659220d226633990ee84db1b24136489787ba43fa44ac2631d15150e1318542897b007425e434b8c32435a12ec25d06950d2612e8348856b096c15a447b88ce11ea23ec46708f911fe233847e84d7095c135427184ae09c22e4c5b30b9117162d985c484df095c13747eb914a1faa403c8a5100d1f5e47187d68fdf23a43f7489191d22362431c8e910c52066474881890f7234443d47e991a21fa22f2c8e50bc91f2647587c882eb23ac0ba487991d621e2416c8ef1059215642a88ba90d7215443547d991321f62424c8c710911fce46387f28d27239c34944a191ce12823dcc8e70f711a4e454869290db22bc34947ef91561a4a31bc8970c6d1f2644a86368bcb22442f244a190da12820bac7ef02e9001e3e480068f831f0400351fb8f2208048fd526f8db60a1e12c8286a32f18543359196a4db06ec11845cd8cda17328d9c6712365) (ReplayFast.packedGroup 6 0x227c91b889b22b621f488a89a3134e1edc90b8c5117be08e45438c4b09ea4a7495291c30446081c61f8791245a0ff43d28c37185a1dc4276819911514a762c684bf25c5312e5438c4f188e16342d78c4b253a127425f854f024e1d62628c9a3134e07e485b9229186e30fc3bf87970f461e24392872b0df21acc466c35d0ecd07a646681e907262dc404c8a870126313c5818c470b1a313462485b101e2124c23980cb1df107a61c988cd01322a1c04981e900e231446278b03188e163462686070cb219ec45088cf114e1fb444f92370cde4ae427a92a5262e15a4198813b0eae02fc38d8541092e4c7e34a86970e814ae66278b03188e163462686070cb219ec44f92370b5e312c24e84c508e24ae298ec1bb26254c6e2f585ff03e123361c99313119a06ec08f8252919b2dc41c98c4d189e181c543823917be07e45818c470b1a196433d889b222a233498953198dfa1aca98bc5fd09364b8298ac4f50ad14c4e31281f0a6231b54458530f8c0207ca986c87f11414c2e0dd81f2a61317842a553078ade21d2581cc4f16063132466c1ad037e233410b4b038726027c32c86070e0219f444e90e71606060c982c5c7260711c493b53018ef60d8a97dc63304294bce25185aca57b11c42e34b03a5e643b24d0c061054d0e4e88383928c6f200c1084393934231343db866d16062dc41c98a87189e164c8e0889f113a183c30b8637231a11c44d28c49232e311c03c92fa934b032c96d49a196e22c0c0c38c4f0c1e0e4c5438593257a07dc87180c501822c0c3078b71030e19741c98a872382227487385c708e2172444f87fb134a26849808c4700f207540e981b5035e06cc1bf8845908a0f2a95ecb03189e183c5b881870cba0e4c54385932382227487385c708e2229c3f6889f0ff64af49808c4700f207540d681b117be4a941175301960649dc73f8071186e06d40ea52ff8c9e1e8a97ec87f11ea1eaa97dd2370ff64aea97cc04909294b2696488f4a5ef15248f087a4a5eb0d0c15752f38c424bc630087888f83214c3e052ef8c9e1502976c701251910ae100842aa5d7017405052e990fe20428c4c06523114b9e91e8654a38719d497386550f2e30fc9168c370efe071c3c486030de2470a973c5f325cb1e2437892e386621d62970c7890de2132296fc6f109d14b7629c8049092d4af688392bca5b7198c4018879042218cc28b52d98dfe22c296bc04501d54b563c083530ecd4b4e31887a4a5a318d43d352cf89121392966d11522b644a689490b6a597081c1a791f707de0fac3cd9160a59321fc2a652c787d219521f6c0fd08760fb410d52c5840e08da961c03f01414b0600d81a0a553070c95452bf816a446a95ec39304a94aee30b9183030646340ea84710bc2131295cc8a1119e229c3f68a87066204ec05f83db256f1c6c3ab52b58946158a959c1011e6d4ac62888756a55f13e429d52ad8086124a953c5ef046d4a9607b92a3866204e2950c6fd0f114a7654383430662397a94cc4f70ca923460e488d08727441c1c9528788764852874c1b103f208522e2d0e90b890e4e62783930b1a15ec6238c4b237f02748df52818f4a178c0ea51bf8c421c0492e50f58b8e366e873889d0cf923ae2a78871a3c21ea2425c5c721ce227433d475f8cbe11cc43885c6896f1f344694393a20e0e4a1dcc1c100490e4e5818c4f0c1e12dc1c989a3134e366c859889f0ff60ee40388087012205240ea81ad03622f7c8b691bf045d0ee66278d9b1606183c859889f246e1d7c6269281189e366c3af8c4d16e22c0c30784b72166227c91b889d10f2226c1c9884b17be23ac62490f50772185c628866d231a013424a86950d2e1bf42d48789021a18042fe8741045e19442b443b9989e19741dc5261846a48ae1178207088d23ae2d18c470b32312c24e866b0c2e463423884c30de24a1a425cb71160642cc44d911503f249823afcb030c1e42cc44f87fb1136456c1c992a5160642cc44e90e70c1e2dc432e85c708e249dc623847318920e4c4d189a7097e212c3af81ad039e06d40d88fcd186e2f7c37c86fd0efe449c61f83fd18a230b490b923d08ee0e3c3d1835321851d7e581860f096e42cc44f87fb113a439c5b8865d0b92171c2389277188e11cc62485991896127436285b3113621f488a83930ebe075a425cb030c1e12dc859889d21ce2dc432e85c90b8e11c493b8c4708e631242cc8c4b093a1b142d9889b10fa44541c98f41039e1d7e447875f11d6212a7a1c4731e85366e0c18b0316e2061c95144b7a20e4a9c1c98f45253a31345818c4f0c1e268c4d38b712382227c3fd84b71c76075404381ad036a06c461b8bdf224e45b461f91f9245512de5818c4f07264a6494e8c4d254e3d145b891c1113e48dc44d91150c2e183c03881cf25422f7c3db866d231a12dc7f5804d185a06841b8817b1f8112de30b9239188e366c8c68471096e223c26192ab8ee2471e3788788896f311c30b84b7238e3f9437e9282a5530d440c052a783064a74951d0f518994a7662792a3253a1964581860f072619ec44d889f22b61fec952c1d50bc606d40d88c3717be449c8fa8c3ea5474a7462786590b662c0c3079299072601c40e7867b1136227488a90e70b92171c23886c521ae311c25a888f0ebe2dc4950884b97be1ddc61b9127187e0ff43b483cb0f7e)))) (q (q (ReplayFast.packedGroup 6 0x4f369a3867ca797233c3ab53c987d60fbc10582c2a78f099413183eb137518de31b880ca78b203406586630c6d4f0e3188548a78323d443f92b8a77746349dd9198a77f081c12753bda33246340bd93bb809a06829dcc63f0c820fc29dbc439251e49229dac4a30ab213aa9d9c6ed051d04d6065858502694ec62ff81c50ac64ebe27e80249047185441153ad8e1614029d5c61509d54ea61858faaa74f0c3c7cc53a5808a01242e7524ba72e492c879d397046a08cc0e290f2a74702440438024a6c7011c9b153a18156045a9cfc57b03554e763c881aaa737193c29c5399840e08ca9bbc5ef0bfe13a27bfc4ab0216158a79fcf3f06ea4dda79fcf3f070a3dfa9cbc203038208c26cdc6591b35436e86d847aa52f080c94b5395838246e29c9c2030ca94e462ac85aca71f06d48d8538d807a03b29c5c56f271313c42a653878f2e0fba9c2c0fd066204da9c1c76506c90ee60e283b8a573160c95c5381893a15229bfc58310e942b633081b521594df60fc9240a6f71a9c39b53798a0219529bbc3731e714dd689187e0a6e70bf48898304a6e34dc416d82cf05c23b1a9b8d3711d760b547fa5371859a0b7475c536f82ee072a9b6cee705aa40d29b5c437087610c45fa50c9836243249205369809a22c29b3c6290cf94d663d5915f0cf51b8637186e10c052cfe303860b0c122cfa41dc26b082320ec2084fc7a6b23f1a9b2c777035706ac33d535986ee4d629b1c6d305f60a0a9adc10d045d075e0da81d69f8f4d6c7e3536188e6171a9afc76321554d761f790fd07d54d6e1b98f8ea6b30e1c7bf535785e607729aac33b06094d4e15c86b29087210c47c4e239d1a388c0968f12a69f164c33f534d813e06fc8755345a68a138a99ac18523614cbe0c2934c91db06dc99741ab91da226a0d2c1ab001a0692965c18723614a96986854ea5231b94147519d88764a42870c00b014103060608e458f6a07a25f0d249102623dc21c87770f5526b610b8e450b91211602380ea836702d401241af811a0092060c1e90f620302062c441259503066308b09269e438499a8be118c607a41cb81870cc2228c44e889f114e200c87387fb0fda171c2338be7047e26b45458593220e074c8ce81d5188a06bc0d981ff07fa084406280c11089467695291f6a20f01e473f8c5497c34d3c870933518c6061c33081e91146227444f90e70ff62f8461e8a8b036a46c40ea8079233a31525f0c661030e228c44e90e70b8e227c3fd889b0b66047c11f910717b646c40ea919d17c21ddc25a888ea25f1c34897534fa66a4d3c582928718bd4d3e99a90e116124d3c0f4846126a6318c330930918894d4e63181b1030e19840f488a32362227487385c906fe30cc3bf9129069e1e241db9351852a0e3a9a7d34f250e30ea9a7c439242a318a9a6c3c303ad4d2e05782c2a69342e49a3d2cd11354d1602188b0a68711bc32a53418206085299fd18b21714cf6238853aa677229c99cc7ed0271461621d9184a66f196433d533583d24cce3d88b7ca6631bc43ac532f886a4612995c71701760b0a894c5ef0bda10f48a44841908220fc40988f322514836103920ca4330d3c9068391071e05e490c5309840210cc3c8916ea60b011c14146ff8df61bfc35952fb8e0e1aca241c6ff0906138a97ac0ff25f6153296cd22d16dd467603881d12609441e0da81b1150a08fc5ed50e1a1c22c143078c5ea1c3182c3038b06a1b721ac4104c518da21252627c02518930814087822e988f07e410b4c3f895e180a215c1b7085530b627292d909d52f7e984821483d3441c0f44b7181fa0862543c2a10729269e870867c9347462c33e44c5815603aa261c1bf03e50e4e251856083d30e4c0f4932b16e21edc0cd91d9185a19b430c918d150e130c24a86d107fa432c61f44c3989e0e4c0f4932b16e219745438c470cf2227c91b858d0c1a18643db866d231a11c40cd81950b6e268c4d3848b18922f7c26184c49893313c1c981e916e219745438c470cf2226c88a87b70cda186462844c58cea06ec0f9807101121314012849b040a13e486d44c3872607a4995819b0f6e476430c866d231a122c1418c4f16e219745438c470cf2227c91b889b222a163430684710b6e07940ef8c5117be19d411c92f50de21e148ce84c2950f0e4c0f486190f6e19b48c6847126562dc4627865d0336060c8ec85cd0e02120404f82830f120abc62486010bfa161c87584eb02c619fc543932d934a2272995c1e923061eda994d18b0cfd4c9e04481bd26254c963bd8766a647012424953218c0207ba98bc0ff04314ae624e8874a53b1964303858108e6212a90bc10b0049366e6cd85c89a7b125c368853e989b019c1474c37a5de1e8a581c09903d507a61c986250f6e07a46278b03188e163462686590c0e268c4d3867911362274453911521ce1fb461b81830b8e11cc90b8c491a7a2a1c5b88c5117be06ec0f98071011200fc952822f040a05e401248c391861c8a69ec1830726189494e8c4d0c0e196433c889d21ce171c2398c49242e226c88a83930c4a31445b84c37989a196433c889b222a0e4c3128d3d072634ec61b90b703f22dc269ecd3d17bd4a765ef91c38376312e04c81f283d331345818c47189e181c2c686590cf6227487381e90306171c2398c490726077c0f381e516e2228446788a70fda) (q (ReplayFast.packedGroup 6 0x35de2288e0d1bc21a440a58e011aed37863488451112e3784706814b08a635d2a3dd47d1a9151ae0a581189b6736cc6ab82db1a9936ce17082dd1b611efe3df88209b2b19c433a8db304a534c633885fb0cea17a4a2a46919b2a1a44a268d308d231a442288e009b6b0b846da544b869e1132700c67528f537ee2fc85e91ab30a7c3c446918d22356c2298d588d231a446f086911bed36ce04c82509a6f34dc40f469188a21a447064d378fb201ea348d47f02c6057408f836b1b6600cc3488dfb1bfe34dc70080550982512c03e8e078fb2207a6fdc45128d51a460528451289a35043658033023e0aa41b58dfb0d8e09c440b881d103e20e442685130ed2035c06986910a060fe415a87370e1a376a6fdce0708a637eaa40c69f0e6d51fe1708db29b6b0b9c6de4db38bf217a43c48db308a60a7c6da4db3853e36caa3ec2e11b0d36566fc84510cea36542298d9728f751446c5844b1b860a441c75111a22209c2a3cc1451c1951de07f8d68a8eb17e42fd83bf077a362ca2854739b2e51be21884250cea10ec600546b8cea1094218843b086e30045fb830d8c8e19148bd42a985520c34a26946e85530c3415480bf04e60cec17e8465289a51aca27c0b5289d51c6090805500f50c5e6ed83171af110ae3bb842aa89f19cc33a9449054a0514a27546d896216a26f0c45508a637826c5c67507ba112a44bc4531b290c36339830d067a38348e6430d9c2209cc15480bf0ce619c433a830505fa0c34706825128da513404c8019003e008c152811d112e51aa186cd9328e20d3c1ee8d97061a0c446d48d8b189a35a2a38c6750896444c6cb83111ad151b638682650ce219d4706825101320a9415786cb0dca1acc1a983571d0a0b1aa35cd791c0a0c446fa5463a8421ea2a30c60d19e5517e3b08768a8b7109c210841b17e949ae2128df79bca11646fb5111a6ea034a708c273071d3836338867504a537e66c984591b29370e32386450bf217ec33a83ef077a1132698cd311be935be0c982509ad719649844d4388960eea694c697058d138633a844a855319cca35946109c209cc6948071064e350c935945b0551353e02b82869a870b24a3084e106d6517c016916704e634a4179881d109a214c4248e0f0d8634c47088df9072a0e3c205817b07961da41e883970eba0da26a0c6450ce218e46964d3188b237e2696c7a30f6d34a619382ff05fa19cc33a8d410156047408c8067027e362c1838d8e89c3518419382730ce619d427082ff05fa35040558d29023a34c403383071a5935063398d412222350c6b783071ad5350e1858dc29a83376c1858d789a5319cc33a946289c3518427082f31ace34a433986752222353c1878d43016a51b2270d461064e09cc3398671060a51346a08e0f0e9a1d3c7068e0b09c205542d7546f88c236a2a36c05d0239519608f80eca8c35194a3082eb0ce651ae3a28d66a8c35194a30946728d35134702546788be514633a945108995196a268df4a8c704f408c546184e6191c322841328c20fc41f7834f28c637d4a2d926b054d518e17682eb087610dc33a9355084a2fdaa30c27328c2518c17682eb087610c433a842526aa3002a31d4611aae02bc3a38df4a8c319cca3087451be9518633987450ce619d46b38ddb062e35e40a08118a8bf09cca268dbea8a35144225545d8cea4daa935c67324d5516e339920f8e26483aa2cc0b50e8d515e0fc865d042151560f88250a8a7226c99b54518c8e1914a2853378c0e4cdaa28c34f07e5370e1878dc2904f2154413544f80ba0452a26c6730e89512e0199166a89319cc33a80b500ce0472a23d0c508c208ba432c43108762f7206ac03508f6219406a544580da019c2b154438e1a0bb48b051a58e0e1bac8d25441806642a2a1fc4d9096550f601584bb1a7201f4435c86b0fb550ee30f824723654f5e01e813d27ad34362c38d0ca87315c42bb8d109a1b15ec2c68d0ca86f1c1c39954358c2e50ce336918ca863043c87252e78cde4b9a26fc4df0d9a010c24b54178c4a06748cd94170ba549d63109274a85f18342ba867aa85b05e40598024a857183434054299662465c59951b58bae17848da867aa84f071c220823f046950962bd94210f4a17642ef867b28474c342a4542191ea23dc43f918b0a92175c33d541fa5721ddc97e541d8c32023c0cd81eca83718342c681aaa8330b0416380af060944c63b09130a82f1dfc0df878903e2505602186cd09be1252a09c70d0da60bc439b4fef9fe23eec3a68feea8230bbc02380f2a81f05440af853aa81b0b1c17e540b919e2282a04c66d0cde22c2a03c00d01d9501616a82cf1d7d500e76782e11ff150061ca817b06d14ffe9ff82d505c23fea9ffced3059e3b029fec14102b6158a9fdc00b0036068a9fcc009002a068a9fbc2210166044a9fac01f002203ca77ad3f5207e0b5477a53f585ae0b9c7654fffa0560b3c7ff5015a7ea0b6c16f9014a7eb3ffc1719060a7e728cc2bb8a40a7e31fb445353ef819604ea9f6cea5059e3a829f5d0af25ad4fa638982c0a7cf006c0d453e5808a06a2626c6eb1899296e2c9858714b54f8e0268024a7c315349efc6270cf54f7632d867aa7b7196c2c3867aa7b304440878024a7af02ac07653d5815e03b29e9c26104be0aa29e8c04b0ba94f3e025804f0b9d1d0e35186a90e85) (ReplayFast.packedGroup 6 0x52ce0809388a963129c27554af8ade4f72a56c6d3050503be05780eea42f041c90b54ab856e0fc2a54c28b0559529e2558568a94b17ac03754a38ce6128c3e549a193420abaa50ccb900f22a8aa4fcc9f00f22a6229ec5ed0a7926864d080a0a93b1a5414752f389d24bcc273549b85620fc2a4cc6d126d117162518d968b03160423985c50cf5525e2b28569094616c2a4ac061051d524e12f838ca92346b488e548f8c6a0862a46c8e703d9522e9c484b70ead5226004800b0225521e30d859b221d1fbe0c18394835f186c2cd84a309c613ac02181ae8e3b1c7c38e87eea90b40141679032a90709cc152547f88da16e4301547d8e421d5aa3dc0dd01c60092a3cc4ab0b5151d61aa8180a8df179c2fa81eca8d33b9c2e18e98830306e40c05001a0020b8c83453218bda4c82a33c1bd00dd5176132826107795156253806e9597162c2c38571159551462d9865f0f9151364b38969004925464aa89510049020e9c484b70eb102060408001010511d62c1871f08ea1452625c1bf189525fe4be897f0049511e4cd899d00494ad62ce92b4a873186c2cd868aa863167c34585eb0bde158c328822ea6c3197c9b0532f8cba4f32898c1b5265d1d7e304875ea1df15eca1c437186e244c22dac77721dd12860e0944682eb16d40ba446988d2128227ec4fd286150460579410a41b02d415f426d8886483212bc25704d9212e3038659109550160dd94048b9b18542e653c3a7861ea29d7c5670aca12ac9d754258cf2163445088cf0eb536961a7827b04f23692a02c23b23711f2e2db87caa70315d49c05403813e0d2a463c4f1118d4f2610386750f2e19bc32a537f840e08ba9abc0792545464611c81bb03e645b48f24faf8f22509222ad19108a611547d753198ad216a298bd049059a41ba935c9b10e4228f28e6c777283546de30986652319383623786a908da1a8c2cf8e0c9b7b168c6de51758f222842706c7410ac1381e3a085689c0b11ac236862309d1380ea0294029bf710cc7254df18bc6085a6f2c26705c64ffa1f1c3e30ca93786a0c82fe935b19844d64dcf88664c5a6e1c6270a9936fe43d88a09b7b11ac236809b0c4613926dac6250b7211b43bf81bf0c0536c60c4818512d126b60c581f9135936b6139833b055d36a650c8473144136961db8289051644dc87b83ee9b2f041c27e85629b2b1274331861108e6061c2e3888510fa4dfa6c9c6f926311c3e36f870f0d65363e8af922c9b17027c6b3c701055d356e3388675049d0c366ad830d1ace361e33991cc9ae719fc8ba82189adf23e43d54d698c5218d48db4d6788c234c2186d44d061a38126adc3171a9a36cc05793571a8135366a682cd05b636b26a6cdb1059e371a6a0cd4105b60b8c6f84d419b620b7c6de449980921b4424c4d31862e0aa434881e91a6236cc6a08db1059e0b8c6e394491be1350618b82a90d2207a46988db31a820b3416f8dad289236f26a0c2a90d220b6c0f44d319ace35046ca8d309a830e2c6a082a90d2207a432386450bf217ec1f98d5b09c20eeca2e8d4d1b9d35061548d69112a35026b4c5f90c8a0e2c3b3827b04be191c33a83ef1a821c346b4801f0d66370c145844c9ad30aa40ee4d6785521a440f483171b26352416682df1b1e51246d24d5b85521a440f483170c8e19141f994510bf217ec1dd945d1ae637926a4cd9305ba35226a6c2d51ab52196038813a862f19cc323864510ca353420983f128de359c3a283169acf19cc33a834102313536a34946710cb35a4a2688651c09225e6b382e11b7d219644b88651ad20c34154944d0e1a0b0432293c906ae0b0c00f8d4d015e118ca3d4d4d853e35ba432c89708c635a46cb8da5061a361c1738d49008e0d04881430d855219d421d8d4d061a21926bcc38b07dd353633a843717b5225e1548d4d112e1ff46d44d6f8e1a098c2fb85f905221b4c37786b2912f35346b486450c8e35bc1f78d41289a0aa438682c3003e0d5c13185f70bf2225c369829f0d660a443774d6f85521a446b781e89a9b0aa434881e91ad238340ab8d4d1adf51bc1608d5b0e1a0b9c7014d4d855238340ae81570d2207a46b482630c8e19141f783571a620e2c6a6870d0586007c6b782ab0d961be43594d6f8bf217a414c87889acb040c6bc4d4d9b6a35341718d649ad335bc22f8d689adf117c6c5838e912f0aa4348947b03d11a466b788970d2211446a0838f069e191c3228675089a51241f84d6f9ade37ec6fc4d879b4a0b8c6c34d6f9bc235bc35488970552191c3228e0705860fca703ce0724d6225c228867528953786703926b0d22114405794509adf35bc703926b112e51d434884510ce217ec33a85e91bc2054409f9479004a0114a2a54798bee17ec33a806f051211326b7c89708a2191c33885fb0cea0d546b78180a8eb191c322944f84ca098c1f95449815e4d5a703c69102ae378244bc4510cea112c44b4e01801e03ca6f0c4511c19225e6f088971b2d35ce16f82cd1ae537de30393cc9bc31a4422886710cea49ac0ab82529aef381c1374d75815e0afa6b9ce03079e373a6b4c67505223802348c6911bc235cc6b48d9708a217e42fd867509c211341a783bd289251426b9cde10d2211446bb8d7328f234c46fb86470c8a19d46ba838b09c20fcca248e01a8ea11326bad44f28a135ce6ba84591ae5))) (q (ReplayFast.packedGroup 6 0x58ce2c99631a59a589286ac219043618d486a562f8b1e50aab16c57d0cfe497c44d562b9b260aaa8d7d1af0d0158a62bd867eac4f226c6f8d11522b61ea43d586351be1469e213885710ba469c8ad918b26ce43528c2d15b222a10ec86a9184ac4b226c33f56239b260abab10c6cf2c3f012c141561da35a0752b0dc7990f36364c87b96198efa1e22b0bc46f08d61502748ce91025a3c9ab0ac5bd0b760d92b09c5f10ac51a4e3498768ac231eac2ef93c2a84b12fca1255f3820657cab07c07124ed152e986854aac1b12a42b154a789ea529ab05d0d318fd472627691c92c0d57062c695c0ac1318843c456079b260cf41575605887635a66b487a911ee580e8c58813223a18ac92051ed8c1e06c421c8777279a35a431591ecac03185c8cd55fd8c421c04afe5329a65223daaffc6212bfb128c2ca84eaabf7006400f846d0226158a92fc87d222a03fc10d82190bc2497aafcc1b1043557d604f95f4aa2b1c6ca8a55f78da609cc39b552d81fa54b22e2c59d0b8903be02380eeabeb188c9bb81f0abe7108c10d55f184e60e32af7c57b192502f627c80bca68716e49a151efa3de23daaf6c1e5055957ae2c98680abd302fc43255e7a9f6226aaf2caaf0afa33c2af1c58d0b262abaaf0c58f0aea2aca6a1c1bf1a85577e1ad8180a9270994a4955dd9572476455a55db89ea1592aecc7310f45575e97f853eabab16f42dd8368a3df462c34045cf8ce647ba246c48d0b9d574e21d87aaaba317f403755cf90c622d295bc4f50b2a4adc29f52f581fa4bd42f0854e9d171d5c05f8e8aab9b03f49ab55cb89ea16541c955c980f204e29efc811222a21fc44d93df0a95474635990f723a1571e315867a97bf13c407f8bdeab8b085497a862b10fa226c85853e19022445443f889b27c1570e1ff8cd4934f19744d39456ab8315ec67851cf8bea06f48e755bf8952180a97ed2fd10e956f62da8c66ab77013427254b58cb652d2987c5ed261d56e61ff81e8ab6f1cc40f445c9830e1722217c42f193955b639880e72ad956d600780210341514685780f28a0b1414a2855b3813a0cf4aa655b1a332175430a84b2ab5f13d47bf55ad8b1a161c67755ab8da222c2ad4c33d08a9569e0bd95a5809606a2ad1c4731475568633790caab3f1c6c8ff559d851201baacdc85d231650aaacbc58d2b2d56662c68680ab2f226ca155491a192484c3159490ab2b06fc2245593893a50ac44d887d260d268e4d1885cab2319bc07387312aa9563e96a958da1861e8aa7ad4f51651562e08e874902063c6aa3ac19328e95626311819b279d561ea058758ab0b07e40c290c8ab072b6c2028afeab03099413183eaaa9b168caa6557f884645faabec4f51d1555ee7bf9136aaf310ec10c557782061542abac6d1231955ce02281a2aae3220c40a8214aadf1b4439a556d84e60cf4182518f8b32463aab5c69f0e6955a63558734aacf123429d513380d244caab2c05d0049558e5d6842b173d55860d881b71645222606584731111547e66e951f19c551d610494749a7b34f429d555f81320cf40f982af054a06f4948555d812606640f548db883e06dc46d555b8b4a1cf2349c69311ad556688b8138aa33546410c5557865a04e2aaac4f50b3214faaa9c067022555469d280eca79f122447393a5279e0142aa7c0e707b55536073816eaa97165c34555498b4e1cf2aa3c61f0d155516055816ea84718c424e85752845550e2018bac896f1d6425b854e8aab1554301554188460862a9fc6310a291f1603987c4aa7b4c44274529b8ade4a6aa9dc7ed1119498e3c1926281df0bbc07755398da21242a9bc1bf03e154d6251859d185943b604f90eca40348041905533866a51f2a93c4b32a4e1252a98cb2b2a562c12a97c7170a0154b61968136aa570d3c70855298c36128c2cd84e4a28311b48a055278da20bfaa92cf370d123c6aa91c0fd066254863f28136a68b166c251861b268a521aa73c8d129ce49523efc7df0fa9547e2398ceaaa3b216c22d551b8de20aaa28cc7210a31546688b8136aa2f167c7bf551588e21452a89c59f0e79544619c88daa9bb09cc19e94dcaa17542c012544b87e6512c1f8550f8e5a1e8a867c59d219d54362b881032711542e4688289010e042c255806eaa13027427545dd8bba21d2a83c3852025541614784a90dd615a2a64c6952991540e15282cb055d381e351846d0d5211bc70354ff815653faa80c1bf077d53fe02e8112a9fb0efc1db878106cd53ee8ad87aaa9f3136426b82af2623013c98854f78926124425980430d9a0abaa7ac473165521064208439074541561989054a9e7012ca5654f1830653be1398394a80350041c754ed8156044aa75c6970d321e72a74c17b06cd539e3c18781217d539634e86ab0e6d26864d0808d055d538e3908337019a3b8aa70d15b0b69537e05d82c6a6f71a649bd54dd810e0a2415254db84be098c17e54d986ea413aa6bc5ed0bde0ef2a6ac3dd05fd4d561399354a51b135c94654d382f60fbaa68c2731c22533e1ee82fc8aa7154c32a54cd8da21c2c39954cb8e1a1ccaa64c69f0e65531e38682c6a98b17b42f783baa98703fc2a554c19f9e3d1c0e88e3ca97f0bdc39c5495854e525415743ad875a0eac30154bd85f21ce2a5dc5e90ca952e636885d4a96f1a643538732a96b13c42b794210f55) (q (ReplayFast.packedGroup 6 0x4642b76c18323e15bae0389312aa5b21ac33f4b7196e2445ca9656e9819204ea5b8c42316e15b9e21294b4adcb1874345551d8ff65472b71c62124a929d632d856f14e95b862fe84e4adbf194432085a3090a039429d56dd8cde1cc461b56db8c4213aab6cc5590e89593e0dd964eadaf0e2c1b056a784ca09841db564d8d765932821c68f050d395682184bf1ca955feb53957eadab10ec8eb81f5188d5b4e04f90eaada306e40c9917890c3218433e56cf869e10f493c838f05221192b66d1210e1a141c16256cb8b760d9ab64c1bb045d12de08084b6ad8f02dc08b56c59d4e048471a56c3837a238a888c2e50d864442ab5c6952ad5018e2698063095d473e0dc91ce8aa708b42a9515988864562b60c61f048e312ab5fc617092d5af60ab8141045d26b630581b103f2062c864837f13595aee0869426ad730814117550781e219bc8574f519ea20e24a83500b870e402ab5bc37720255ad60bd90ab087a0d9a045c08b012a5ace012913729555ab633787312195573e35990f728d70d5c99246b9845251aa23ec02b0d7212fc2e1847d2b9e1bd2b55c6c305ca5102b51c1bb047a4dfa964c10125921e92b36c87d22b621d42ef87a4ac071dfc1dd554b837e0eeaa31c6672a952b462c3867e959f34ec934803f03512b263728788957b59b411a4ab5ac0623dc9174a9f835207c253fcad114ba1ec455a4a7589e2518a52eca7514ba29fcb518a9f2d5a2b3cb24856b0b1a15ec55e8ac90c46128c380809f09d529d653f96a3153e29d45678aa991462a4ea70889a94ff1094b55889b152637c453f4a93ad662aa453a8ad104da100c54956b3a4665aae21296ad2d462b3c33e85d92d565ac640a96af91f258dab56d6a3159e197453a56ab95a25a8c567867d0bb629d41fc8403188e2aa4549826d14fd5aa62ef8550ad4f37c442b56a5a5321acab50c5972bb5593e11e861f2d42593a8a4c77f22915a8e3d78ad0ad4359ac11852d18af6469eb31889a9017215c8d3880b22b61764968569f837a022c8755227a44e37ec44d569d81c203a4012569b87f256e2a5cd4b90baa466429a861525f13d2eb4d8f4106fe3d2ab4dc37d07123f4ab4cc6cd092d1f0e40e875d0f855a5e1648736909f213c3b753a787a60f5c7d0522b814e1c1415a500da45611327b4cfbb274e3c6a7a7c0eb015a08ba1b9cf4f070a0e1c1b98f689e9f3d3c1ba838920193d3e7a783771ead5a560928ea6a7ff0fe46224eb9a7fe0b9c16b8eb8ad271af41375691a12e1a247ee41d7878a075ab47c103036e086a8efc61123bd5a363119141004a022c272568b8872507ab44c203045d55be3508366aa4303fcab7952097bf21f488a81f917bd17962cf85e4ad0f06f411c8109045d451e04d86230cd6120441185a32b1213940ca914101be4aba420c77710810b4e1699146ad075a0cb42d2f30b615a0e310861d0b615a0627d8568acff005400d8116a5fb15c497e567d82f20832b3dc275035159e632c865b0cba2f1ab3bc25f04c20a92b3ac2ff0f46432c3ca82c6ace7198c69054578cba515c401889d0cfd35ce0fc8d72ace31624066966fa40e21ae9f8813681031aec25f808110d611eab36c6252cd707cc0f7805d007e50b2b2dc5bd0b6e06a2a46c6190336523275dc00b022d1326b2d8eba839f18442f081cf099147f630c91fca79f18549e75669acca599e1a7838eaccb10f46d250818e2a0b12809d013201a0dec840501386da0dcc8094d9f9b3a367c32a566390fa456c31656618e1a1c241f8565f8ac21594255811281a700c410780d2acbb029406b565b85b60b8c1708ee29d77596c16f82e71d75596e80282dd1d8159667c78f390b863e1261fc6ed187d595e3bb83a4acab1c541605639837608ec87548e98b2a23a2910d0d301ee0ce4b1c52078cb6162433f45499192234c43e918b0cfe1a0431385d70a9115ce2788573020215349109206aca705e40d05637884a1eaaae4c23d037648acb2753578b224d5aa18c70122ff027ca4347a78b1e5722317c41d22fd18b62a7854d0bbe4b4a2f2c10d2862090431e86410ac617fc117411b82361e9c47988f70bca204c317821c823718d4316811b0439530e2be956f113658dca615651843608642f085e30c6618d42a891e10f59593e0dd823d0469593625f847a989b0ea4626564b85e252b2b24d3290b693dc608f95e30b2233d27a8cf71070e3d42901d20304064642b23c70d22c159161228c4aac8707cc14b8464ac83197433e50d5884e43524ecc9d92bbf06fcae3c77f28b9489e1008791244e1a0286ad15b222a4352ab8c21b0432176cae3556f90fa445497a53e190224f8443f85d70a9d530e33f86810c4e55c292fd25f1136530a9b7c06526dd236630b88d8a71315c49c45431848250c2a6fc2092bbd23363c088cca99b147ca6653618c124d82250c20309414f7e38b94dea57719b495d4da584be36929d8c1c1276146d6ab7853a9b9f10cc10080ff0afa373c8da93de8e3313dc38c563f8e0213a2b1ec89b230b10ec8c24dfb8402456c88a87911bf5589e21d9626ac77109c6f85639826e02fc95b562d87e20efca47c6eb0e05461688a948f2309530e07f857d2c5a1a0431586270bae086497494c2aaa702d4aa955718bb655c2a47c0fd291d58de315867eaae303fcab8854cac6b108c19680fd0645) (ReplayFast.packedGroup 6 0x10942f195e68d070f141e38c3d18661a0c5f3915927fe2df2341c1d318c65c645be41d38f6a07a419787b503d21a0c5b88a8b048e2c245be824117ce108c0fc81b12482204443f96d5233a18a431885d90bbe074cabb8c5c83a72df43418b71151609045f381f9048e2c24bb5880d1006084405f81b1101e1fec0ea8811119e1ed40f481d3078a30f43bf861d0b3e46fc62a8d6f238e1d626b7c5830982316c3aa86672af92dc63da81e916fa1a0c08f8d6f17ce093442d8c5d16e21644a188c5496e32df408f8d6f17ce5d645b8951918b52dc65be811f1ade2f9c3da81e9230a232434181f910b63174344868509ea0ce47458b7090b715fcbb446838d062a2c42d8e448d072df4341861d2366316c2c184b12eb2432462e859f0e7a31842398fdf22ba4c8c7a2820f1d5d432624e92b9283e4bf4441887f187a178c40a88f5188e1ea45f38791224e311242dcb7d023e187434185912eba0ce4228885a9adf1ed40f48d6f047a2c240e983c5078e30f4619915927fd35be3da81e91516187434183390b225d7442dc85b0b2e5d8a42dca8b03d20ce462d80f12341074e30e8d6f17ce074c3fb87fb10fa216c8648a8b06725d6422d50c9848217948d9868318ba4ae462d4d6faed607e40d88427188e432440a85d91add074ebb581d300e21874bb68241151601e462a87010f121a242fe9702aedb5dac341861103ae30f489393feaed7060c0c3916318c15d76545868b0cce316c5be80f124495d6e8ad887d0afe5842bacc7b5084a07a2529c0f723ed1a0e3da975d14a607a4bb697592ed61ebc30f924d01e22a2c34194390d1631742b597688d074934341975aaed7169c04d91e70bfe5c0abacd76d2ed65d6490f576b94ca49345ba81e9084e162c3168b770b360d0cbb5576dada606ec3d78be6aeb72a2cbad8c5aaed70ce47da5769884e18b2bb3c1bb23cd5d960dd8447046118b631680ff2ca1294e529975d8f5e31528d0c0cb2eb9294e3da81e923422c243349439221a294c19c97638e8a0d0c7dd5761836203fc213862d0435468692687b5234244343d780f103d2316c5be8a8b01960ce4baec3431d4d46863da924d0cd25d64341975d0cca31840c38c5b2ec246fc62e85711e8a01148d081a2aec319a4bac81e9249a1a0cbae8c5b0cca195c31d861b2ec215c48df8c5caec331840c3860b18b61ce47f38eaf1e8a1444b8d8fdf111a4da402687cf0d2a1a5c0d181d71fd205dc61e873f2ebf1dfc92a575d98b603c4545975b8b164892bacc66916f95d3e0c39360a4270f1c0c49212a38b18448e2421d836203f4ba7821caeaf098412f82a6987f219c61f50ad878a42b2baac18700f24d84a9dd53b27dd54660fc80fd2a315bbe33a96ef272716f49c957518efe180a853c0ab214d5d3e88b9356a7c7026c8f3969f03d606e49f1564d805e5932a8cc33101965462ba6c09904a55a3e00c8023039651faa2fc4352d1d457602684929d0f183c89841d99d0e07628a5c1f9219144ee19685729a9f597c08c48d78a524a32459c04922b9209e1e883688fb718648c6402b85ae5d347bd82df1f3600ac14e9277116500e601c913a80575d347bd802b1c660a74ba8402b9f3e3eb4ba68f7b00563e44148975080571afcba68f7b116612c402b88271e7600ac0e8807f0fb6215416f8f9b053e452c7d348278d7e5d347bd82c9009e1b5414188b309620e2c7ce82df07363e6c14f8fa70db6209c93748b3ae9a3dec164974f1c665d4414f82911f4e3e447cf86b70db622cc7d186d5009e125c14185bf06d63eb4a2f838b1f3a0e6c3b78d4f0fe2235aa2fc04f0daa125cb0084b291675d44ba68f7b053e3e9c1488f910db65d3c71988b31f5a0dac25f86b708fa1bd479d88b507162244a2f8f9c91675d347bd974f2ea20a7c7d386b705223e4436d8e33097e00bc02b8f9f1f5a0dfc37a8c8b116622e43d887f10fb231ec93783c500fd5d4e33593d0ae9f5d3cba8c2df1f355d3eba6829d1ef55d3638d9744ae97004c075574982b60d0ab9cd7391d4a0b5c75957479ef60b5c7c5574585c60b3c7d4574380863142ba0c2d505c23deab9fd73f178d209e41386f4ae7f033453f573d85921ce2b9dd11905925ce439c87b106855ce617382d51f5144661bc911905ba5cde1668ea4a2330de47cd82d51d4d0de616480f0831f12c405041738b8600e40b9876106f2063a627c099218d0ad615a86c322320b4a2d5c1bb2aba5b4c0f981ef0b5602240c98c4eae6b0f1c99a57338482449a84dce89097e426a316c81511f2204443f80ff0c595cc6b7881f523ad5cbe24e88eaae5b019c08b5713ae264d829e8c04f27a15cae12a825303764b12b94c3b90c0515e624e85790a9d5c9e3c887a8a34f469c99b56a98c625aa2b92c7772e395c8e32c8c98ae4320d4441571f804a16f492a559bab36116a96ac79325a95ba619496e8ae3b50bc44d887d22b64b4e9699380ae37061c2e35719884e4852b8bc4a30b3a5c5631084e4abcf579c4515713910a21f495c5711867e5c3e11f8464a58f0f9c96345c98cc21722b86c32708c95c2e01e80a12e13004c07657078cce165c29d57058cc2061c10857038e025b6ab80d1f923315bfe3368654adfb11443db56fba40e162499656f9837608e49bf56f78202598ab7ac62524055bce04981f0ade303f4abc56ef8c4a))))) (q (q (q (ReplayFast.packedGroup 6 0x293ca1a8a44943b11ac0088023003e0064a26943512e127f68c583f9217225b24f1c46b236d24de9f8893693871dfc99f49938f2e4d0a49bc9371485259630b877f28fd24de9e2893725ea2874520860f12ca228cb8c889f13261feca8c89fd0f2e4d0c3368a3f030e075c4f1826d1385546697a83f914394f169e28a4127e31ebc52153c5a78a278c9f88a3f27ff2a4c85c53f188d650d452153c592ca4bd450e8db50d22270e20189c2a68719d41039342a68f18649a3533f8ce21874a3f5323ae8a5d1a97ac7b114854abe3bf8675038e51fa951c1f9278a311a948c64b0c8a180a904c86b0cf548169f887a69b1f363c85a41d98c1207649b051eb8246385275dc1a900123aea43dc87b0a2d45de0ce91eaa2e70f0c0c28f40a20f4d7416186a706c9391637087889adf1ec40e94c63854a4a441574c618682119262ec66f0b9d316e0dd8c4e98ab50bc24e92a4988b053c7f448c583a623143d881e8987b1e4432d85870c1e06aa462c4250d06074c5bd88c5038e449c5b7922f11ee462c61e8ad7188a0fd45b54c45a3b22de48f386590cf22dca61ec60f27b642e4acc8c3396ea2de48cb8b72918b2db46198b6f245a23cc47b87fb231630f456b860f2172075cacc8b79030623145b94c3d96da30cc22881bb128e25242238235249603dc086941d16ee2df45bc4c338b6a23d447c887f10be2f9c56b96f901ee04345bb857b0a9e15342eb86310c4e4d925f3c3c50c5d2df62bd91a6868f10b43bb834724592dc63bb8b09886e52d2545d33f11ed26c61178651233d26be2c595189087116c90491de90470ce4210975b24091a4e27584e7090a4502341c7af03a517262e4971b04331b1434941d39c8a086458481d317ce4a1c5be41d383a630f43418c4523ee03dc893821916122df445188a70fda210c11f8a8b135e208c95149af951608640e98c3d220e2c22421c1d3187a45646198219161207a41e38b708d072df410c92351611074e0e98c630d062f9c10c91ed16111a0e722821916121a0c61983c3036a35ba1a3c843068d208e2c985870af616345458c5b18ba475462a468384322c2441189af047e1a0a4d7cb7d1046086458489b1135e3184925841303a6318c8aec7772bcd39160e98c628d071a0c0f44c6198c2067c7228c551d17185424485d29c8b12c430b8e4498c32df44118219161206d41cb8c610c1619840c381d318c6228c965889b113a227c1e2915b21ce1fec0f483411d165c6c0ea8c5500e211cc8ae8c5b01ca09e4a818164a2bb26c44d7924b087e4c8a745cc6318c242e444d915b04322c2446e922d188a1a0c0f480c12375208e10c8b0903a6318c3078a8b036a2df432e88a3113a227c87387fb104631840c3971b238a0754238960f18a9208e10c8b0903a6318c5458b7d1146227c3fd81b50c2e208c62a91c5030639168cd92930ba5208e0e98c63151619748cb8c5b0b1259221a3c1b5068e45da10cce4517ce08640f49405188a3a2c61e81d318c6208c6c790b89d173a2c10c81e89d1739145f381bb136226bc11d8441157a45ca722c82303a6318c7458a8b17bf58f485c48239d162a2c0e98c631c8a2f9c4118c5b0b12481c44d915d18ba2f7c5be515d83a6318c7458a8b1c8a2f9c4118c5b240e226c630915d18aa18642db92cd187a06fcbaf48239c8a2f9c630915d18aa2df40e98c630cba208c0ca819b030619ac2408e8b151626c44d793ff0cfe515c44d80bf222a21f4957859525ea31729ffce8b1516074c2c98c629c8b31848ae8c550c3206ec5be8e4504765014622957d18b64ffc411557d83fe074c6318e8b1516481c44e880323e2060c0f74e4583d231845be957d1c894abe957968caafb06ec8ae940318a945767458a8b03a6318cb178b7d22ba2f9cabe81e90376074c6318e8b1516229c3f6858f0c32590c0f880712c022df45458c5b065a4fbab21c1e916fa0674722557d83761864a02823b188a07bc9ffc19d2af908660e98c631d162df410c93fea68f06742e95323a45a31128aece8b2c7a2a2a745d6431d1607a48ae8c3d26464d1cb6796ef887a06fc567835b2c05590e74581e922ba30f430c9644a68f31140e98c632c862f9c9148b7ca2bb2df4b218be703a6318c32e934722b9590e0dd9323136226bcb21810d045e190432886532ddd590e0e98c6316fa197474581e9280a31140dd84310f224c8c62e87a911ee462ca1791e718a955f61fe8c32aaef1ddcb73513dac7644f2991c24503d23a2e7458b7ca38f590c93c4e8b9d1639128aec1d318c626bc85c867d0cfe31843068c55228e4572745c1d318c62df432e8e8b113642e433e867f18c218340ce8c55104645762c38c5a9d1726c44d796f517ce108c5be911522b6311c2f1963684332df4545915d1d162f9c07e81f90846086488a84031136471c619515d8cee2df4228825322ba4564722515d9c8a2a2c8e3889b22b645728e3d0b9240e318462d91a1833a58028aecc3d21931ddcb1b4e8b96fa3a2c54581bb0c4a26c44d7937f01ee4324a3a917903e606640ce805d18c2009485c810f113631742be9662a19339145be4e8b936226bcb7a8e45880630ca341c1d318c61a0c5b88c3d08421ddcaf38b7c86eb06d430786811136227c41e87fb07460dd40eb4d6fa66a2df25b8c1d318c62df4b8c83f917ce31148ac8c33266a) (q (ReplayFast.packedGroup 6 0x15d44ac89df202627d433d889b10fa456c80f900b13a9407e6da8691080626fa809c625048a312c33b80f5123a277c6de89d5126e03d4b9289f6a01710849e14fd182c6055c29d4f1b820655e248ec677123a277c49b857b12ff589c33f497b887637c248ecf1b12fe0044011894512f63f4448e8fc5132a068c0c386a90d461cfc7a44fd18c4a312a4bdcf1b12fe25ec78d893892f7251433b898d04a236d4348840312f537de33b89df1bee28724bfc97f126e19dc4ef846b201627c47e8943513ba44f44f2500ba59a226cb144fd18f6227c24bfcf1b126e0044011801f003225fc7e8893913193f4633b89df08423f446de898f093a15d4a17889b10fa456c9e14fd1928a24747e281b5078a4b2c4ca4fc588d63efe30b866b23193cbe22992ca9e4319ac2ea4f1b926e1aa43518f1b0e92449c23785b927923c844b88f2f13ba501421f892b2732228c07b92d09e6315ecb314f2f88de16e49e48f21145a10fc21b8fdc9e43449c23785b9279219dc4ef897113e23c844a08dbd2e4a28d2790c9f1036a0f148d892cb030658045244f1d830e075a78dc23f0cee11bc2dc93c90f6d3ae60d881f92681383e0d880ff0afa4f84ae24e0b803e006408b91f69b9f3d2455ac6891eed29d6336846b231927f65278a75147925ce81782db1ff124d611c9766923f568c52246398af6564a2a3c2412ab50c9603c83250c422852192c46b08da01c403c963f142903d631c854701ea1ec44a040f5926e55f42a38325123e15f430786811136456c9168dfb0c7224e43d8811f002200644f892af0882071c3109603014224d407a49398f62267207ac5af01e918e64fe8a2d123e151c4fe89330c1e0c9449b857d08d650d45108659266e373c44d898d22b648b44ee92af0c42285431c895c8b03181c2c04935928201e451a491f93fa55f43d64903a74e3efa3d6d745144918e623585750f5a50d451643258a8e55f44fe89370f220c9451289330c1e18e44c6890313ba1ddc21689df273d240e33a8a25038e4abc4b28621142a15d44ae87ad9442183c23581ff030e438c42580bf1b5228b4b6e969a8c73151c4fe8325126610cc1009241102a23e4b9343258a8e55f449b86a90d4610c43a486390f5a24f4481867512e603dc19281c7255e25943108939126a15d48d3432588620f4435680230d4600641b4892b051e1ddc8fa88f510620c94159891f067e2ad41eb9024956b0c1c829839b20b50c9635483d1003e0b1c1928ab5206d25ce35483d1003e0b1c35680230d460064a13836912560a3c7078973206e407c55ac39b207125ce15983150616247c19f902292071a8c354874907a2007c1638547126e006448e811d02062ad47998f210566247c19f8e0a8f5b1a8c354874907a2007c1638937086255f400c87ad023a2ad448189731e663c8422e8e0b9e560f5c1838f2f07523c724b9c6a907a2007c163810312e61184820497385660c541858973067e418c81183a907ae414a55ac6a9003e0b1c3518019051e113c7999027062a4102481c7ad0d520f4400f82c71f563c6c1598103275225cc19f8fba8f5b10c411f87ad08823f723d6c23f07a21ab401186a300320da414787ad1fa23f141cd8f988f5b10c43c880110046007c00c89e90f5223dc8c588a312a118e63d6863912011eb6abe89110a8e23ec358c431156918e62a386a30d521d2421886390cea23ec0088023038e11044b288ff14fe068c0c38f728c7355f4488854711f624143bb91f511ee462c47f89370af647022a3d57d07a224dc23586a90d5a008c00f86a3003218943588639072e0da44ef8e0b0cea06eca3f87711d72244447f81ff0f2210b43d683fd11e2240c9a38a7f0b66181c3e4828f022e1d24707854703553ae61e880230d5a18e41cb83690d6224dc354801f0d46006414781170e920404707cf2f1e620e6c78e4e0baafa277c31c86b1126e382c21586389c172664480857d148137966f28eb89c0b404c805837f20252906994922c8c731ac4312957d13fa24dc00f80190c7224344ee8db5255e263408a825328ed18e6358957d126e1aa43518639148236d43a48a430b5e382c2bd93f29487027c3808e049483104c49b80110d52008c00f86a3003227a4482857d24be25fc11d81bb0e7e5b4c08b8a408c7324dcabe83d10d6218e44f489050afa00443548023003e1a8c00c8a4312fe08ec0dd873f2da616bc7f4463988d6004423786a90d5a008c00f86a30d3606fc6da877f077618e41b387b105521d2407587350a8249ac7074a438866497a517c46b0022008c00f8019132a50d4a2349df948625b43308a3e8d6348c444d957d126e27f4a2982450c4a5d142bd933725ea19e47d786b109e2277c0df92af23ce263c914896093bf277c6de89e08d6348b42bd93370d6219e4a1084f1145e25a44b1914712c128be9148a2f013636f4b1c87b1183d28be2358a2f286a28d2ba2c7b1149d590e3129644a8a711ac5128a2d286a288432c9453142a36f450c960f89e23ebaa29ca2508d628b4a1a8a210cb2514c8ad960f26122632b07c625255e48b44ee5453944a15d4a298a20aafb27f49f8c7b527e1546612091b2a7e31ebc51653c593c628829a1c23918b54cfe20d9726a5eb197450e4a438cba196450e4a418b5e4aca4fec3f912e2287420d972711ee1ebc4fe4a3f88d6) (ReplayFast.packedGroup 6 0x14d49d58c50891b19ac2464a5b8cea19542fa82309487296c52f858b168928f6131800b003e02d487949e5a41a279251acfe70a223f7a519c42d239927f63a78f6693cb08cc10282be93ab3b141878e9293333e641838faa930b19746b9493d887e04349cc49378bfa5b6a498c62504764c2a495c1a9004a06f445d491182065502484c0c9026d1d261c585d48e87061c6cd41158cda264a07fd72b273103d607a80ff0e861ebc4ce40ff8e861ed43a4874301fe19a451640ff8e921d0c07a89370d52007c351801912221cfc4848115121a03fc2bf9524921318743388909125636d490f943b13ba2854b458a18921311ac237846d0ad615c42bb868b1432242450a492ba78a24cc4ae85bf0022008c0c381a31b9d24463da87428e931d0c49b885b127a24dc21387430e92270c0d695f30c3a11ac237846d1022205443f88f90f56177c9e1856b0ae215dc3d78a3d146a46cc3338909a81e13923a4c7430e921ebc4f8462d8afe18b23a4c9370206007c07a8019023a107c22886a90d461d242268f328f5b06c4b6a47438e861eb4484874301ea266449b86a9003e1a8c00c958a92131d0c4b680f51332114449b86a9003e1a8c00c8251121227a46da811d0e923592484c74301ea266447dc42724921ddc94740f58e8603d449b846f0b72242449888fb141224444b68a4f279244ec51d490580563ee247dc985047a278c30e92af1262242449b86a90d461cfc495890514ba23ec47f899f88421ddc48fc3c5036a247a495c011047a008c0d1857f06722ad44cf892b12321084bad87e50202083c09b499f904625540c389e4930b24c448487af01ea284449e87af0c3a4abc49b8a4313e22504411c3c5104524f63d789149263242449e87b501ea27d44c28a43126624340088023003e00644ae89e31442068c0c38930930b243449b857f0022008c11e893313c6068c4ae8a21030e1aa43518689133d24f63a18a250e8625b407a8a09280a2424488846f0d5216e4351873f130a24f406589d4930b004423785b9003e2614076493d8e86244449b857f12da24f400880231e0216b47e28a450346061c74f49f788c63b92484c74301ea24249f88a09144a10fc4e5c23f18c1242635486a31212272c39f87af0022008c62d89e3034625044b887af1e92061c52449cb921203d43a18a09224e27a44b689cb18b624f2484c743048208e449e896d121227a44e5c77708420f140da8a3f123f4774a7d87f6921309043a1896d047224f407a8a091212140c23580110d52008c35192af22b2185c31089cb03421d245198185123e3dd2484c46f0b72242412089f6921311bc2dc890913ef28244eaca3b130b4f2452749098c3a1ebc8d98a3c92031874a8c4743926e24043a18909130a03d44fe90230ade196c2789421131e1eac21089d5255e1884ac989f6a04724dc07a856f13ea24743d8917493fb24043a18909130a24dc2b7865b131e5b9ca5a8413086e27f407b8e0bacc658924fed1f7273208fc4ee498f8ade196c2ec85df0cf64c3443a4985931e26124f0c0f72df1263e2bd8936930b03d44fd89370d521a8c39f8985143210944c796490cfe278444d91f7132303dcb31498f8cee195c314899313f9261611f843f224e3f7421b89e0921324044848937127315ec7074909926e264449c898d0ade2424517490fa85658ec44d474392021d0c487491d8cb613c4a10966d0f4a226c2ec867a921f24dc487857d0cee11ac23685ad123a261407f8991131a28bc19c8639266e263c450862109c6233c99849858cee16b400c801f022a24dc487857d0d521a8c39f8f36923b19dc2d68019003e045449b890f0d521a8c3d8873f123a03fc4ce491d8afa3cda3a1c901121e24dc3a1891d280a1ec42be8a3d1282196c4c290b0923b240449b890f0afa19dc008801f123a2864076895d01961aa435185ad0e7e3c0248ec9010e8624dc487857d0cee11ac00886a9003e1a8c70594352cf203b448e85ad0e7e19fc44d902313c21084bad50238afa407c0088023003e0064b2489509c1724043a18937147a382cabb89f08e8719dc07a846b08da16b43a189f70c421c04271501f81963c02521c1bb003e006452150138c4213a2785c41d230d383e081843b27c2594248ec675224e36d412a490f922a24dc487846b286a29fc48e87b1121924762b78909a66e226c43e93070bbe5b9a480ce0f123a11ac48a943514fe2424480893702062df2484c909123a11bc2dc93c91229383e33b89370afa277c4c2867e9b7b1ddc9694a43822e4dfa4c2d6f7113524c608b893702023c2a484c91d01ea24dc484857d0e8627dc6de889f0ff6290c49890131c1e2612809c60f0c4211ac23692af13aa06d438084e900e207540c18f21140a061c4ac4a4381ea24743a18a4313ed36f62359337140a50d450847438cee03d449b89090afa12c42d780f5121224dc00f8019022e1d0c959499f8e7e3dda48ec0f5123a267c3d88a10933f247407a8dbd1262183c33b893713ea404c3bf895913be3f145028187203e15ec33e92cb1096227c45083c70ff6233c4df81d511ba27dc25f8a112ada267c19a8758a03f25640d88985255e18844fb85752382226c8ad887d0bc64b4a809c91d01ea27544ac891d01ea36f449883c5036a3f149658a049b7b247433b80f5126e36f44fb849d0c1a))) (q (ReplayFast.packedGroup 6 0x363201cc5b7007600cc6e884991aa100de0018dc1070234bc03080651b8a0dec16d8dd50d7a09ac40f851304c216e42db85bd006e010c12e84d92b5612640128dd30a063544051813101ad00de0018dc1070234bc03080651b8a0dec16d8dd50d7a09ac40f851308b2098413385b90b6e16f46e880371aa20bf4060809303ca57d40128d7f04de028c8954037807a05449188d7f007212c425c8dd30a5e00da01cc0651b8a0dec16d86bd04d6207c43480391bb90e06032826700e20aba032c39d09be000c6e08dd90dd6192c32485f10c760e042298d8d1b9a01942b187410d121c1c6964381800637046ec86eb04c216ec2dc85f30bce0e0438383cba5421aca1c0c0031b820a5c697802d06f6478c8b3881d1092214c20583d10b7616f41e58827072e111c1c044df8e8a37621cec4631b190e066e684530be617d46e483bb07a60e6464e436f809a068a137c5030a16374c0af803684bb010c2db84970da2016e3a68dd6806f1a242d8400386f60974001803700b601946c6405b873a354440b839b1b92099401b925f050a099c15240379ada00dc1878dc4806f00dc95982a31ba900de01b826f1ba200ec6b6805b00060e746a8881f0fb2192c31d8d2f104a0dbc09481271ba636346e2845d06860be426f436f87020dbc03d48258b6e16f408f838100f635fc0e69572902f36341ce8d51006e207442488170fe220941e481cd23a635fc4da81d11a5e497c6b6805b24de375418782a31b89209601b88170fe2000c32586490be218ec22884591b8a01946b6805b24de37646ea90d90e8a1c1c2b184df8d1234b21cec037103a212440b87f10006099c05f839d09be0e5c41244df9b1a0e7413385bd0b76137c6e48365072a00fc2db9226904b36341e5845108b23714032815d1ada016c1a182871bb20c0c36c850e89bf0a142db85bd0be617d41a2839b077a137c6bf803f034607946c647ff807e596a26fc183041e0e545bf439d806e09bc6e8803b103e1f642898003050a34bc02b84df00fa363469784bb1ba6137c01d82670b6e0b84152816300ca29fc6b684732cb90d2632485b70c760e72137c81f0fb209bc6a887ff0b6e0d244128d2f09b2125c34a86970e823762412c033000616dc2de805709be0e0403d8d7f039a068a26fc12109bd1ffe0018043009a34bc6bf805703a20e048ba84df825a35b46c680651b890d261378d510066374c1a48043009a34bc6bf8057025e0e021a4cdd31aa2208442a881f0fb219242db863b0692375436d86f509620e7669e8492869316dc26f96991a5e12c402b91dc84df208442a881f0fb216dc02483491ba609bc6ea84df2d3234bc258802d00ae01fc55a836f839a474c6bf4349809216dc46b85291baa124c36d914484df16dc24c874b1bad00de12e80368007000c12ec6c71bb9000e0018825103217cc2fa8285077e097401bc26f004e00b401b8d2f1afe48c46c640038be617d414283bf04ba37341ce85b700061ffc40b834924de0a1c6ea868d04de00ec0168dd109be34ba1a4c5b70002015c13796931a5e1b246ea84df1ba109761b5836f2c2a3722001cdcd073a17cc2fa8285077e193432585bb0b7a0dec1f883691b920f4c1a4825d0006410a959c6f10be6179c3c4525f807a16e42de80ab2ac948c62db85bd244f07940d149b58be617d41328261292651746e48dc1073626d28f1c2e3059e375a8e9c5b70b7a55ca69bc5e729750e06016838103a234dc1375033a0660b9c16b8ec6a0673b8c16a9032a3a30b241a14065845211740a58065049a094c30f83e50f1145ae00c801f0225449630491e29eaf188c04f910e9ea33d442c58587157d3d4655d85931a21156e33985f10ab61952775c45b116e1ea2284ceeb0a123bb2774ccf708e63422284c5091dd13816b5b8e049e931d0438191248d7332642398c8a816f3d441be837b06fe3d5a032c45d02960a7c15183430d7208a412682530c3e45ac0f885f500ca4fdc08980ab016a02dc18186cb243e3d228b5d16b08ba052c114829f0686522435c91d1015602d405980b706061b2c90f8f490c96512cb2d51d188ba052c114824d03be45ac129829923a2489c2f991d30899489e114814b022601a422e824d04a6187c35c867307ca180a8e8c11300d20054a4481a907ca442a8b5c45d22d53d261298673244e1ca42cb86671e921584b2f84a9003a4744225522784a619cc34286550f7a1e5c225521f8e0e43628fac4b118a10f963bf844c87c70f941f151e180524776097807ca39b05ec0d151c1a8d23b728d8c4272afd242619b89088823104413848278796102c1cb8826a30f02ac0a185592e59202e213880aa22300cc8884081805e020220cc419244d45d601494708e87181c3a141738d8a05ca89dc60b2e350b4e36182d28b03196c2c0512f85e244ba858c13d29fd00e63628038a0b71974b394f4988de3d22703ce0701e9383670680f4a0a702eca9748d98cd62362194c32d065207a281cc66f2b1d40de30892baa04f312caaf49a180122682812c5712915020e2b88082a047183ca484841836e21027bad4f929ed3d26afd80f49e671834acc4ec58f4a47842bc4e9f8b1259ba6e7c7e50fd24454450957091b70ce446d845b0c5621746cdd18b269d35ce0dd941d2495359601e84c4919b1e644664ab583a201fa52ec0490932) (q (ReplayFast.packedGroup 6 0x4aee16d82e329094ace9598ed905be3bb2959c2e705ba416294acb6702062f3a89cc355227149663cb9654a40b02bc92c51258cbe4492593d4f5164d40ce00780210346524a700c01d1c013d7621892049daf1e0c1c882790516068c0e183bc9b8f4db416e82cd1dad355e6e38d571ebd371ea6c8d5786fa0db47ae4d539aa6355c16a8dc69aa70b3416e8d529da740cc16682df05ba3b4a92fc01b001a03ca92cc03d01e548c62db96fea44f30c45b58c2b24522f62905c015001206a2902c43b1809478eb5396bb01ea492a8eec61923b93ea60158fa89e9f00f46b28f4ea3c302e411751dda4fe50ca8e9c66d0ba91efe0bf820c8edf1efc3b75155801a05fc8aa51c78036003407551b580164f9a8bac1e5007e06828b0c3270266049c74851459fda3f8425c8fe68e7f1cfc7f7512b9ada594c9bc512386761192889c593267642d2435c59310d642d286cd129037e471a854c6672a8d410e1588320a03f081c1f84fd38e8a4c7c9a24f8f8b16407a79cc01b280d3aee08790dc9d071a847414ddd91921d5a6ecc3eb27060fc26d5cdab1f020e147a04dab86f60df479c4da19b420e1c1bf8f809b433f4c1bd8f8e9b3b19bcaec490392064e9c1ea8f9c9b33205447c85b49b131e44b984d85848a023c0f54d7b86ae1d9a69fc5a30e620f6a475c10111d52af611d81bb157a49b2695c4950ba5315eb3f8eba982b00241a0827918c521b6328864101ca1664086853b0086059a3f0c09d24ed1f5e3eb93128fbf07c43ebc1eb0376094a3a9d20b0ea51ad661f83bc886b06948e6838e885f0b0c99582c1041619521a4d45b069210a421a8c00869310bc5fb42e58be61c448d54267a36e4a248b140db847a06ec8bc40d7816a045a051cfb51c7604b47574061853a149c03040378c06376460a814b0c06051c06d8037009a07cc05140378b6e053c0a3803700c30d3414f84ea806f052c31d8141029e192429f94430006140c08f80370532099c0538da11b0a0b446d59156806f052c0a38d2b04ce052c31d8141029e192429f94430006029c281811f1b4e00dc1a484b11b12015c0a5814f023e367403080d6806f099ca218003014e140c00780371b12015c6ce80611b42130406bc0d70fbe478206dcc150296180c0a78141028e315c00780db1b3a14346d1825d006e369a06dc14b0c0630542db931101b601866c282d105ca0184a218da281b7052c0a0814f028e315c0268027023e1ad43f080db041e35ea35ac86d029605040a7814718ae009c2db811f22461f5c69586b509221a5c19e91608d6b16dc98884eb0532362435a8d8498af16dc616834890db047c0a3814b029e050443646b580ae01f485484b10d6a1242436c0030b6e4c44238863b0d1634fc1818c5918ae2dd4b3c86070cfa2274107886c9a7f029c2db95ab2a720974007802709620a6401b80d70fc21f5c6c48d3f00ae01f260ac14b029e180c60a8d9c9a1f1a54a404c158c0637640a0814f0c9218ec29d814709ca052c34583410b6e34ac6cc84bb0a16343c6778d111a1a043489e8c149bb305040a58d469baf19bc29f4dd582824e826e9c3590ecd374633585ce9b9b185c3014dcb8cd6496a6e4c66f0a7528d651a8eae9b8b02dca748e048c27184c9dd4dc1898a00249d04daba6ea035a6c6c28b077d35fe0c58185166d35b600592c09ab35a1c92c4d5183122ed2697c3fd19ad2ad6366918c953f164c55148d7a40a235a4dac245037e479a46bc65d237921261fc8c7883db47940f648278f120a8405b482585fa4dc40e94817a36a1ce23ffcbc324422f2a26fc3f52a850f4e2de96ca8793165c27a92dd24b50e7661f83be87030dfc1be88a4859708a40a6825284df0f44889426b89b24ab2133c033006235f212ec5b70be2179cad59539008613aa060c3a9252901962f987888007000c6d5806504e6000c6d5825d04be17cc2f380c10f1109760308dc50c9618ec6eb87a305be074a060c0371bb1028e2db85bd034501960018dab0b6e16f4ad285bd0b76192c326806507e60d941f8843d075237040518d5100c237146e584591afe0df41078b82814701846e280031b56097c051925f061e35b2051c0031b56011c0308dc51b9611642db85bd1a5e028c0d38d7f03a20df458740a38b6e16f42fa85e7153d01962dd85bd0be617d41b38dc900ca37341e98dcb07760db41cc8c6480cb16ec2de836700ca03046e58d511b92000c6d585f30bea0db41de80a3052634ba060c0031b5617cc2fa83bd052a0972032c5bb0b7a0d9c6e480650b7616f41b38dc9018235446e580611b8a11640018dab04ba0a546e0839b18ce11846c6425d80c237140018dab26c6375c3a68dd4818316ec2de83671b92000c6d580c11a5e0a4c6e08dcb07360db43ff8d7f041e2dfa060c5bb0b7a0d9c6e48065014701c40018dab0bea179c6e580a31afe07c410781d115b1028e2db85bd2b4901961b68dca80c3000c6d5805b8be6179c6ac4039808656aa001c0031b9500de36f80a28007099c0018dc104c20dec0328dc508b20b6c01b86e500722074424805b1ada0c446ec8dcd01460bfc0308d8c814716ec2dc86cb25f5018623081e880b7371422c85b705960e5c14d83c91a5e07340e88d7f1b1a474c17e80c0807301946e282db06f6459c13580390d86375a01bc0651b8a375402d8039006e) (ReplayFast.packedGroup 6 0x25a422094272d7608fc925823101ee2f34b6f84310af65cbc5df441597361054a10c99517692d0e5b291fb14fe26545da841917aa15ec1fb8b42a3f737ec44d95eb0bb617648fd539f813655325a1cbcd2b222de220acbd5082a1e441a38b4307ee4e7c5c54dcfaada2de24dac31f146e26d46e7541d821a03d2a07c6752bbe36d4b7a4dcf87f234246e795b8a80f18943c481f105360efa6e7d2330cba19e49f98cf31b9e29fa9f9c65d269d373e39880e72b22168c6eb8d0109de3eba4dac31f1b9e26d29f1c6ab0049373e6e78a7f243319742c98de3a46619fa6efccc90cba164c5204dcf8f624d0c9148c249ad3291c52496f4936b0c7c6b49235136935a618f9235278926d61fc8b3691af0fe4657431f946e235c18f89b499cb164c3f2889b119258bc9a78bbf1407195c91049b5975226545da89b5037e18945018a7f0b2633945b28675040e47dc2218bd50efe2ed4197866f0f2e34742ad8ddf0c05339633b8213084603f41298dcf2aae01c49344a03975226d45018ba917aa26545da89b526f22e2c2008b792b22337e49c8bcc936b2e6c4ca8bb5136a29fc5ea85930cde1ddc2da964911ea23dc31486270fd2233c8c592c92c5e2f349108bbe936b2e6c4ca8bb50b6a26d447b8813231606dcaf98f33179a46fc5df4a0396ca27fe11c9126936b4d0c5b2431f863e280c4ff865d11ae28dc4da8c0319ca334c66f867f113622848ad88cf11870cbc21287ab080a1ea43ac87570ee61dd43c786b7118533964da8af71805337e2c9858d0af629fc66c91d519c92bde5028a010cba2af42208ca30b6a23dc8c5867919b224d466f49b58cba07e44da8cd3084633ac202866f18821cc43d1878b22dd26d632e8af7194610ec6f8889b0cfe19e42c98cd9136a29fa57bc65d2492445444d8a05140219fc33c856b0b2615ec66c8a7f19ca026c12284a30b8a4f8cb8a431f91ae28dc6b493ab15ee4a2c18f8de326f22fba6f1c7970cde1dfc31281bf0cea081c89391f7088608e453f855b065a180c68e8ddf9bbe114c6f14d1dad5a0d0a18fc7970efe06fc32e8c0f040e449c8fb8443047203dc1df8a7f050a164c198867f113620b4a4d831e95ef4a2c68e865d2d5a48649f98a7f080a2bda9f9d343080a2f8a90cc65d143e288460796f524313476a0393f314fe197468e5407a7e64d0c5f753f38cba303c9a19219a43229fa9f3c403193134762018d1ca43332ec6574d699ad2235a76bc0fd0b260cc4064952c9ad335a421e81bf2292580c1ad8acf1dae50143d88c249daf091453f8c1b8cba306a6b4c7b1280a30943d88d2397c2332268eccbb18d52bde65d8c3891af347446b8ba9132a2ed433b93e715ce2ed45b284271ad126563d88bd491af2bdc46b8995146e33ac66988a31136456c3378425080a1ea4620878b2bb1265646b8af71a3a26546919159034a45642218d09084a3b5c64c4d239a3a2bdc46b89951a465c646124d23a50e303a4cac677146e265489391f704da110c12a80f7021a0694451889b1a46109476b8c932bde598a76bc185078e3daa691cf311a0126563378d23069e4b5481990cb24320e3c2098ed7242a26548614d23a50e303c5f7c40317dd235e3d888d719d5345e03895fe91af1ec457b8d1d146e4fcc893823f23ee03dc53f8331216a164c88988d71136598c0388d172bfa348a9f9caf70f624fc69438c2495ef347459593c5166e19dc57b93e7a24e47dc2218255029604342128745065e418a9e2c7b116a12bde57b93ab887637c444d96410bb617649d3d28f188d347668e93a6a447037c9114be7914e217c5f353a9984a42ec68453a799922f545548b50a70714a41824d1f9a3e2b9c32e9649163d347e2c9857b14fe2d2449ec23f1279347651b87b11a3a347c9c18bb5173628e419a8339273f2de4ab68a7e947310841e2860f14714e0e68f8aa9194632bcb56840518714db6210915c9a3f2b9c5958b37080a5ab45824d1d8f6228dc68e8d1f17162ed45cd83c30eee10841ba84010b2615ec5bc8a7f2b222f3268fc7b11a3a347c6578e87880631aa68fc8a3114e217c44f87fb1d0e2f9c6404d1d95ce2cdc2018b1299f72a4caf54cdf94fe32ee2c99648991b1fec7434bc7a46642d25a1c60f22860f1488b81b511e623dc3fd918b03b604cc3404a37968633ec51b8cdf07f22f1a60dc5932c7a19fa51bcbc7168633ec64693831836456465d936d1a3a2f1c51b8cfb16871ec468f4a39a22e116c4d1c629134528de33b8c8d1a3a19749c18c1b147228dc210915d2c922d0c2c996f514fd4e0e5e3938317c232ea9c1d36d1a3a48a466f971916864de4646c40319194de63bf8625037e0d3c1c8838f08ee1e229b6c7af1a3d445e8a183c5247d43a62c880fd2b9a445c8745341860a0bf4aba94caa0a7414c1f1533b9aea1322994c4b323194c1e33385ce8ab701a42f886550ab65b1a795d06304523caa6bfcc85109321245c74d519afe354456f52bb8a1a1422804cf7f09ea4bd2430c60f10c13d367a68389201125ce4b982cf25754bee1228b02a5eb002400980f2a5bb0b3c16d83851eb13b6674c8e1903a23b62969c79707e54b2e81882d51dc14b0676e82d520594aee4b982cd2005401680282cf05b63e6a802cf7d059a3dea7fdc46d08de158407a4ff5a5763fd416682df1ff53fd680282d71fe9)))) (q (q (ReplayFast.packedGroup 6 0x311236ec5b3036a182c3bb8f1d0fee223c21083c5107a595c36e90ad07461d843fc90e722b619842019593228506beb7e850d0b7e229419c872f164610843bb8403162e563c2da93b711e223d457d90e70fd220c4467820704e6546c5a681af168e032c2c5813b25c601c437894871682120e3f79360835f09cc49f89410c3a19c433394630b2e37c42c88b410e02128c86984832b96089408782e524aa16f40d74df189ea0ce43ab871b0a7e03a4567c43507291cbe28696fd114a0ce422884032b1e2b3c6378df10e5e09345ff924d21d232e26f8c61d0b7e32fc065858b0ae65d546628cb90b361c047e9910f1e024f5c868472f840e0ce4567842513e227b430e85bf24ca37c41398e11072a0d5c1aa83dd2ae60c0c394872f1b2654368d58788a4cb199c4f889ed0c3a19c42b585910afe5b9465c8cc50e0223a425190d30906572c2428225021e0444172971e9be3199c30e96910e8a4c7c2cb8dfd2c36173a567c4211e3a0f14a8e48a594c2267c5514219a17222748738607114a08642e347c9a6be180a286c50d0f925bf4b6084512686112412395a92b1d1ad60dd86250efe503c69d8acf126a16f40bd86b48f931434a7b83f9030e1434b7e8e0d0c3a28344cf8ca70efe1f2460381f9084e100c92088492b1e20344018273067a5c1405f830505fa1e24950838f0e1a1be493247c98bca090467391b30e8a54343e48ce28d731694aa7450dadfa1434b6096fd0a1a383430e8df10d72563a412c4270bb61764b5882168d73109c19e86b92a56526a35cc40303f21dfc33085bf030e182c0d8937d101a203c40190e70ff65c1489d81d5017e11c403894db24ee23343c48d930572209418082730e521ae46484df1adfa1434b99958f2a5653d2622ce112b1d247e14582a68a1b5bf4228891f2876091c6f88cbf084a0cbc622844d1f623f743a2931f2b1e167ca1b96e51fae3f6c9dc850d05d63aaa622d43b197e091c2f295c90e8a33147dd8571188937c6b7e891f1be216d447b8813080a551444481d29be3091c30e84510bca57243a2832f1f76051c985491fadfa1874330891f13d627bc591860b084a568c5ff81f92ac226b48ce8df12b4b5b543ba8773110a564aad1c5e504821d1466291b3197e36542b895a31971247e3bb96fd2b4a4edc48f55a58bca09043a2840503a60cbc19e8fba9e3b182c78e491f8eee108448f8afaab47169c7f45599884a1eac3d487750ee6564e3c785c89113187c12394848c131824444558f880a1a0aac5c1992de5496e333859724b555fe9d182a4aafb052c12a55798bea42baa2ac1c528a947863a3945923c155de1fc840317d555960c1820f10ca4c4aaafc1832dd5546e080857f064604e43ac828500e2546aaadc451080635faaa6c40318dd551685d94f4aa87193411755418c8208baa9acafb14c226bc5a3552f87f2100c586552587f22ab2a8cc3f91631073e8e28591039d54366738cdd2e26338a8c7c10d231d53fe1fc8b2ca9f709e4b1154f988062c52a7bc3f9165d53d62018bf29e5f06c47979214879723341e554d9865e161c3ac54bb87f2301aa4dc403162d524662481110049522e663826d192d177627885710cc607fc91787910bb915e60808578a90319a43454ceb87f233aa9c2c0f701fd4ba6084806ea49f15fcb484eb984da47dc07b810d1146226c43e938b0806324a691c3310ae5328e2bf81010eae153409b871b249d235e46b8ca2984b156c3014bb5adbe44da455d50d25d23ae218fc7b117aa1ec418f44158c46026ca9a431f882a2ed44559405063e28dc6918a7f0196162490388a70fda4e146124dcf837e10f48a44d2391562ed4a028c251a462ed44558dcf048a5bba6e7d405184a09146e78d22a7ab09cc9aa8ddfa7aa0bfa6c2c1bd03e53266aa2816c95ef1c840e94a4983323612523cdb5157922ae4559481176a1ed457b8ce891571ec464c9481176a1ed453f823b1c5224c401f8a49148e349c4558dde99331ec45da9481063e28dc5248a47245e0ff447b8c992316480c302861f27b6349aa44d63d240d52063d88ceb184a1ed4a40548584e6409aa40d2291a4d51de0049708a8e33ed47f394698e9a3f92a2dc43b135d1f262d385711fd1177647888f50f9221fc2ee4bb58f6a2ed2a29c7910f592ed63d88bb517a94bde0658e9e9a3f525c2d64bb58f62514c5da92f71a4e347c69394531146226c8ad85b51991514e18f8bb525ee349c893823f14fe47dc07b9447946e509e06583311d3d4bde97b8b50a7e302fc9aa53c58c9e19441f752f7a7e2349a5dacbb517a62b9c3078ba917a60c7c51b923327b52ed63d88ceb278a48d45da451981a214625a1c23f067e2d0a86cc3110ead41560fc919c9b9f10f486c4ce5886e41525dac7b11a4d2d0e2208464896f127419884b6863f140c18f8414932b1ed4127496984025cc220ac7b10f6a349a18fca37063e26d43c88b43082a2b9c6e78b9b0eee48b447b915b231626545da8ce514fe259c4b496f5288d33962c98ce5269e57ac5e686270bae4bda6e7c41515ce2d0c3c88dcf176a106c91788f722b6462ca138a7f281e511e1fa8b8aa84f164c67295eb179a175c4754dcf96861054573896712d2110455e4415882a2f1c53f4415882a509c5da8bd508361e441978eeb078e0fdc6e78b8aa84f2d0c0e3879112ce) (q (ReplayFast.packedGroup 6 0x27244e28bf103624154b1d95a484b7114412c8251035e16fc28685170f2e0e8485c889b22b60cbc2da913d04b62bba1d0c1af08a2096428685170f2e09442df832f04b60e84590450d86d6096433081870a1a172485c8f2f1136456c1fc898313021094b1b87a90eea1dcc3c782188b9314344928a43125e27ba286c1af08a2096412885bf0f2e267c197840504b62c1c507850c84b71dfc1a78391071e012c0d182090386512c1de8291291e3eea12cc25b04b254bc12c825b0cc2182c4e790b9113622748ad90e707f244ec23384252c6e1ea420187750ee61e3c4dc85c884b7081c0d7879704b2198412d890729f242e444d88a722b6217c212832f2c6e116c20287a90ee21dd43b9838115fa1e3c49189211616086422181c72c5a083c1f8906305d63bda483c4030eee108458a88c395161eaa12dc2590b7e069433081870c16267c46190b911362274416915b21ce44ec2338425065e58dc3d4840304b5230e2288425065e100c636844323ee449cabe8f6084b30dac33088c30a2e061c3058a55125a24bc85c889b113a227c416915b1006439c3fd83f92276119c212832f2c6e1ea42f187750ee618d43c781d50b925c1412c890702420c8a497c517035e16fc19783f91556310ca778e11125e01348e6492f8b7e39fca778e1119b647342c89755008a2672496c8c3124a145c1b589ef2172226c44e83f922b6439c4e94517924a06bc1b586610b7e54643bf94ff2172226c44e88a122b621e44678425245e58dc20287a9125e24b43ba8773160218c43c5878f1b3a0864594820f0b0e536428b86f12c122c9a52ac8c306d619843058a432172226c44e882d22b6439c89d8467084a0cbcb1b87a904b71dd43b9878f04b617224e9c6612276119c30589d32b31290e49281af0b7e27bc1fc8c4314120d4681992d51c22537419e827329de0d448e6947b012253ec39383049253039cb6e4925933e0fe43e78b2c91870dac0d7866104da0e84521832f160e2c842128a551252249430390b90b26226c45388a126b2456c42f88cf0eea1dcc461845b0eae1c7442383cc960f0cbc22881af06d619840c38405084a2c1c12a85bf154230ecb568cbd0196162cbaa8cb71c2209cca7788dd06aa1df4ab98f491d69290e0d7826d074216fc5218a0f2b05290e0d7826d07420dac3308187084a0cbc5218b07a172579c44d889d0eea1dcc416915b21ce1ea489d878f08ce086412dc25904b60c72521c4050b7e283c61d43a1835e16fc2288b0704aa267c19784050b6a23d447b87e9119e462c1d090b92d5a297c5218b4525c61d5c9f78e1129de1bc438d807106aa4734ab9804d2d0628d2583c5bf080a16d447b83a1141f09cc19e8e1129de4fe48e6803f18c5282e37490fa93df0fe465246918cc21ddc21086910c0e27ae2c993588d230e5c348862507f2281c50489eb1b3a33842c58a09140e27ac6ce8ce104e653bca0081830b761dec30188dd0f12126c66d86f10ebd27ae32587950f26500413f923d235639124e7c3f9080631da4e6c0bf08e214444ced6dd19c122965038a092de91b760cc86dc911b06f404281f2901311cc28b48058f2e51aa3e7d0b91136456c86446dd84fa0e522b9c66f232914365ed8f2f18750e868c583a121723c7458341cf8e3656820d7c1af2dfa143419781cf07f20cbc2df8451155a556c36e877f037e15cc603844b03f25bc41df8811050a20c4b1a4573837e2834508861d047a036c93496d10306066403887cf19c6162c2b993ef19ce1f9c62489a5004a5a7ca8f47cf884a199ca3196e519ce15ac080975b0fca555a36eca0d1422329c22387772c9e4edc60341cf8c3a0fe43308b2f155a282c50781870c161b742128ca70806073cb1b87a90f9e1dd43b986350f1e47c440285c8839f1dfc0c388f311f248dc3fd885f08b61e2473f86f1039e33723e7c1870806109430586612c6e1ea42f187750ee618d43c785c91116223446787cf1012230c0ea812f2e091fe6aa196c287935ae401241af835e5bf428687f907922294a7a81f910b6100c4e789cd192a5bc4a2d9185102a232447c88c30b2250c464548a58ff25a8c0dd9245047a03dc1e5c3cb218e5b4c03888a487971f948ad84030b6a31ba1e4c50d2dfa06bc3fc8c4507920f2cac7952b10b607e44f589ef198a5bc4a2d9185286220544648cb911f2164446143cba8ea18745ff899d13361dfc0df834f2b160ef414582890796009489b8697057a43e21e4c7f9188a0ce4228839708421ddcac7844d04e64edc2df85b511ea1fa441888cf2a363084a188c190b225a443ab931f0e360f2460f849108e63f54344908e8793199c1e44d138afe5d6c6ee4c45a8ea18748ac92432d4606ec11e80db08264c2c0cc80712da603dc45287e522b65d6c2da8cc513da27c4a4848a58672430409c856b0b225b943338d128ff31fe44528a8317c21cbc55148a5a8ea245448991592d4606ec11e80db154603dc0cc85b5292223d4566887f27122b1c333924d2dca2b042b5929e835f1434b7e81af114a526c530861d08a245641268afb084e216c5a694632a69229628696fd035e18742df8451030e229462281a51b02093420194f5084e06c442d92a3192a518c6484d818efe1874338844323ee071c2128f731b02472a622d6fd0e5e06ba452c72f0ff3100c54b472f869e) (ReplayFast.packedGroup 6 0x28045028b2b2dea31d2483c3f9120d24b62108777051a0f140da892d07f2210445197350306226c2028c75107a31041d183452be124b63fc828d925a28dc4c1828d12ea267c4ff91f7021a26745a4499f963e07bc660899d931e5b9a4baccc713fe2d3a146c983051a25d44968a370806325c75c8c6a93070a344968a370eee25e42018c97162607bc5848c92851b25d43cb820704da513c1468983080a283c61c498392ea1e5c103944f051a24b451b866312f22d3c4c0c5872c9125e61e284210eee18be31788b7916e1eaa4bad3e722b233244ba8d6916a125d6210915d1a4d24be2018c96925b140c4da8d272d5a101462f47bd8b6e55d43de4501837608e48b68675040e1e5c0f796870caa4f8c28049298f2e081ca2786750cda081c2db9183286a013430b8805219631443dd957523561acc492c6f70f1106060c080249177577c6da88ba92474c3433f4181832a0602490c04f09cd241e2018c74919706ec11c9176914b27e459489fb2de921962b180f490830f149c74807a86a20dc86547298e5250323fcc3f919d11d563dd87348d230d1442045c9837619d462494910ff2009212cc64d046d06be21286912c6d03e60d787af01f1086661291f683df0434b7c40f9835e198422882590c4a03e42e484250eaa42e489e889b080625e44ba915b2c6e16d43d487750ee62fa43c781bf03de08623aac403139e0cbc312845117e207e4412963b080a200444288c918622f84636877f037e1d540f7c18303de5d340f847558cc208442e387892d5a1bc4647850b0eb1172607c82590c4a19842df81bb0b920cbc21289cf21720fe444d88a7080626e44df915b0fda26ec4de96370b6a1ea43ba877318ca1e3c10c86b50306083c54781f10b26219235ac1bb0cea189411c91910d6a080c9ad45c981f2096431281af08a21e5c103832f084a1d5485c889b080620b48ad96370b6a1ea43b887750ee61e3c403844313fe49442e483f0900f42e445387ed037619844d989b70432060c10781ef03e208e40388a8d0b2604ea3aac425065e081c3cb81bb08a21d543bf844323ee449c4ff83bf01ee0a1419188330fd6100cb168a951e56430468e8c8e8eab06ec9a18403065e18946368a950b6a23c447a87e9080a30c43aa8183041e07c4038809f027616446444755952a439cb568c8f0b164fbc9b089a500e24c0c6444691ad521ea207cc2590cc211441b580f92172226c8ad86910eaa112c1fc84252c6e16d489e87a90ee21dd43b98bf5130626043c78219037e060ca0347558d2203e485c88a1119e226c8ad8259035e18949bc96370b6a101489e877117b61e24b5686f129b22fe2348c0f921722284467889b22b609640d7862508a21a4419783f9084a58dc3d487710f161e2437893430eb21d54a6c85930e362a9c3378d2c8d2303e485c88a1119e226c8ad8259035e18943cb826d040e513c197828d2c6e16d420287710f121bc4a6c87590b262a14b568a9c8637081ca27885101fe0fc40f280f705620ae418d8d93050a0aaa146c28d2df1145e3bf954a851b5074b7a40f9835e096433080f9051a3d7419783f9180a07e4412963b1886200444288c90a2e060c10885c70d2202fc2388aab2dba26bc67047b98efe06fca0346918cc208442e389cd08e21d5c494850b19c10a360e685bf08a210941979379089a0a341298fb11fba10141a1931f2d5a53bc139936903063e0c7ea87b904ae00ec3bb85b5103e4edc47a87d9183a2a043f480cb0b164304239813b01f601fa146c691030653bc202828c8d234de4202828d2d5a1a443dcc32f0cc232f45fe81f9104a58ec4008885119208442e3850b25611a462df87770b6a4edc4788c1d21ce4d8460b809b0fc22374380833d1eea24da146cbe526f22f8461d40f984b206bc07c828d0306145ea778c42851b06bc12c842507f203e44528aab1412281c0dd862518861a444f7877f25aa1e24378828d19c2162c97188c911a6456c403850d8f5218d48f8428d9b3a1e546c940f98c4a1e5c1368207289e101414689e918765bd4b568aa1197a162c23394f101f1119e19788cb11e21d64955963681f31014212880323e218d43d488f50fd220c446780f8851b10143cb8207289e0cbc21281bb0c4a11442da88f111ea1fa441888cf268603e40c1820f22f24c4c1c880710b920fc41148e0729de2a2409d83a10b16316207cc797040e513c9a190e7100609b419781cd08a21434b5686dd0a2e0a34065858b218226949b091f102761d6407c80fb08ce11c423c807f03f601c437892750fa628c43dc428d8dba5ab43cb8207289e4d0c136880528ea06ec3128a3b29de3844139951b1a36172414680ed0026312408780b12a0a079412d82ab0b221c04688428d89fa0c0c0128727217e0224146962a8b930ac41ee93850641145e31285bf158a09cc9b08abf0e02237404f82ab0bfa30b4142856b063a0ac412d450da1ce18941a18a8913560e840788c590196162c4d293611d4e3a642388c5303ca49da1d0c8050cde432c39590c30e4a46ac37c878884b71d5c3ac871b0de20c0c3c482ab01da1df4009828e84b3096412d83a129f242e4453885f084a0cbc22d913d07022bb21d0c25b04b219840c383a121723cbc44d889d22b6439c89d8467084a58dc3d484030eea1dcc3c7897504310e8630586610806))) (q (ReplayFast.packedGroup 6 0x523439e80db0b6e187433a877f1386577c69d9269221606542e484d3187e018cab783bc879703e414680ed04b60f2c233877f038e442c24d861d2a4a0fe4a7b91b711de11c437884cf19ba01e42c884c710e64b8a233c32f29ee10941fc8ca7078a48fc2da43cb81f20a3407683a399d6096e12d83a3037608f4b51924501b603dc20183cb152d036e0ce80da8747096c1d186650c3a119c0e384430ab74ef4b014467865e526c3fc954c874745641038675065e46dc23891630306278c1d1842514c224fc591958f0b6a23c447a87e91062233c139951b169a119c5a3858b1349119e2db861d11b2586c98343a3865e46dc23891630306199430e958f0ab6210c1d18cbf0196162c96d846687471ddc21083c5036a116c42b883d07460d1470848438b6e23643fc89ed0f7a38443c483570df222923fcc77708420f14317c8b708b5156e2128aa30eee0f14317450dacfe43121a8c4a92211096e12d8a7f188a4f9a12dcb5106a245649f340ed851a03e412d96fd0ff2197407686250a1a47641fc855b1086100c632877f0f12164c9a786f110b3502c9714843a306060c1fc943508e2197420184051856164c9a7889b113a456c4d2914311ae31ca2add1d908062a3a286c0ed0ff2143453f40ed8ff219d42288255108616dc30b866d230650d453a804d07f221649de93bb1ada56d4b29801502ee08bc494877f0c06045c2ad84a90f2a48f416388d92aea1b540768fc71bca0c0c6154929a306060c49483f9136d24a61fc840310822c3242cd18303060fe4a1a84710c2e29d4494885913062c64451889d113e48dc3fd8593134a32848cb8c9f293e40da4c1c3f90cba21042028b010b264d3c44d889d22b626948a18b2911af1e2c6ce48599532210452b48438ff229fc4da920707f22cac45387ed0b1211449b688d7065a4fbc03c8e7f19b11fe64e78a3f10861fe449489ee908726ac3fc83f9130606d41e291830306108419c8843222e116c66d863510b2465c40191f119c126ae1fc8aaa8637185cb80425b851a19d407c82072dfa1e5c4d986250376096c18d85b70cda460ca1a8807030611c410c89ab0cba100c8658a8d106e164c9a7932d18d126ae403840318d90866103867504310c6e12d89b314fe0c6c286c9b50b12481c44d889d114e456c40187ed0376109419695650a190c6e201948a84b726cc0dd86250f2e081c33a825b0b6e04543369183286a066ca2790cb2aea20dc3dd8c512356136c3c4425b936606ec53f825b136a481c44d889d114e456c40187ed228618d48f889b50b1226aa12dc9b314fe10843bb83970c4a1e5c2288a45065a100c2028c9718be20146ce86dd146e58dc2c588f50fd220c446793ef04e653bc708807106360f7412d49b38f2e081c33a845104aa26e44d9845104aa449c53f8cc7163e19744da860f1146032c2c488a70fda0cb490493ef01ee01e49bf8cb50c0223724d9c45104aa1e5c1038675136626e62db8617022a19b48c19435100e1954ada8d6d009a4eec1dc801526fe045c2ad84fb0c0646acaba90ca936729fc4d989b5240e226c44e915b1006450c20184050c6a4db45898b0529e247c24d9c979169d26ae1969564925b50543c442198efe0862491c6ed114b16dc46c866b21ee5a923dec77d235643dc94c448f8ade248c9c5428d81f20a342478901048217943d7861d19d6552433287bd114a556c465d283156a23ba452cca7198a32fc65c841b27825c9a3dec3f919ce338c4528cdc891f240412085e50f5e5ccc24787bd2a924d0c5a68b4716822c8c452c421283d1ef624787af26862d42247d7330f5e11441a888a52a9a19d430e87af0cca081c48087bd04821cf4aa485e50e8a5ccc7069283236e1a7455a848f1fde492c0a7900d0c024a82452c2412a9224042f287af084222942018c951922507c64548a5848219d430e87af0cca081c48087bd0e7a55242db8e0d0bca4ca494191b70d3a123c92590532b1e549c0ad830286a325e4664428d8cea03e41468351125a232c45289ab07f226cc0dd823922da22ec4dbc40318c926ce452892d2a5d26ae452943508d624b4228839707f2100c58689bb133f08e42238d72914b50d4235892d23b224a4a8c91d9125a260c32e83f9080a2c04ab689811149260e8ec94fe91970a34496955b051a24b446594f6925b185c2db8675040e5bf43cb81150cda460ca1a8655009a201c49693bb277a56d40bb8403080a4b4c8658afd057255d428f912b2356528c24a492da30650d402682070f2e04540dd82392d0e06548b6944f00490d4607c828d0c2e0d441fc8403080a5bf48c19435009a24b4451936d1136456c4cf8c6518561dfc21289830f51267e451889b22b6460ca1a804d0c2e29d44948c35084a58dc3d4877113071e2c3c48d9d25d924b630b96fd14ea0fe44e7892912f23292494d4350cda185c2db86750efe071c47786e128ba1b3426d923d20724a0a1a8c1cd01f20a3430b85b70cea081cb7e8797022a19b48c1943506a2513c9dd93bd0f4601340bb83ef25a655d441b87bb18a2414c8d594a2920f1dfc30b85b71cfe0e72403c11506a3081c2db86750f2e24a43368806851b1144146892d11ae0d441fc8a01140a1ad45954351851a241c0e6828d08a224b446b83f919d610145028351188125d69e087a8925b0a3449683f90806) (q (ReplayFast.packedGroup 6 0x32724cbc78106ba49424c1c4412d4e19d4523487190e24e223c1c7831b1917362e6861524c603e24bec8d1294524b6139892c92ef03d40868e0692cb3144182493f84e60a9a494c00b125124ee8cd84b2925f11c445b492d886a53ba494c4f91a7903e691e80f8924f4d4c1f843f989ea0fe4973491d8ade2472424cffb275d018e922806289bf137c424491b81ce34fa483c13f098923ee0a7939091b700b48ab48d78f3235ea09ec13d1ac922de330913a851b186414648a5a74647222d5d1c30b550dd61e38374811756040454873acee588a412c5fb239d154e3398552824f388cb62812723d51cbe8a084ea8c270f9c32a455786aa4a5a263c19f091910160ca94de8807169433285b709ea4c1ca8b82092446559c89b43f98ce61e0cadf42678afa382a10ec5570c0507b60dd823922da07b207cd0bf23e503b6b008d2a81b7099c3bf80f901da08740df910b282e19942db861d0ce2036c2289163236e1e240cd8195156a133c37084952876131c6a183670eca112c74184ed120e5a84a3193f7260d087607c80ed13c6036c13386650c3a11448b1821d0c264ef4ada801502ee580c22588cd22c646dc026877f0c3a19c42028788843b1144201872f08965a9c3d7872f084e18744779163236e01344f181f90efe39fc37c92ed09da47e41fc958f29ee337413980e1065e08747a49525067a418a402c78b23ad101637c840525d91cfe0e482890779131e6da95df037e1dfc46688a5226e13b414483df0779100e20187af29e9100e3d7958f2a5652ea133c0ed01f2036c133840311f619948fe87af2a99101689b88a488071ebc33291fd29e90e86123951284cf03b41d082670f5e23ecaa6426781f203b406d83a122c6060c3d7845103f2199430e82670e7a093447d84032ac232fc2138663188e2034ac78803042202fc19e82732681100e47d91630306465cab08b231972109c3088c47101e1fec0ea840500e21a0c073833d04e6540c0b44267a2c6060c3d7856b04ce23ecab08b231546109cbb092a3198a165c65f42678d1246dc8b1819f13c6199430e85a70b4a099c24a932902c21a5c34c869d2c0e563a1d0c0ed0f5e0e821ddc09d21ad0e8606d8bff12f22bea133d1b70b3e169c2d2826718a24a3434a86970e7d03e607687af01f203b41d0958f27ce54ac67543a181b603e42288cc9275220543bb96ae81db5bf406d80f901da0e84263882507762014201918307f207e430b877f0f1206fc32e9435009a19b42db84511086109c8b784050f16489c3d18d9d18e63144946858709b6112c6ff48438c2e1dfc3c495df230650d4026846b0cda233497686f92186432a402c3bb08060fe45f58841080a2f621ddc45104a2210c201877f230619b430b93bd2b6a50d4235804d1ada23441dd83f9161a10144028afc8777485420983ba9087100c8c195b5286a11ac0268d6d11a2594c3368617277a16dc1fc8beb119a101486592d317b255d417696ad217e4a246fc9262904b131c07688249083185c336877f0f122ad4aef943508d6460c46696ad21964a2437b90be904b20944e79183286a01343368804904b100c2028c30900b5ab486586919cfe3142263c4c7100a03b45f744c781da24ba1d0c0db2dfa03e407683a10d22131c1fc8841104a26da420c1f90cba50d4238866d084e45bc3188825080a100c3cb8c292d5a31a43d185870e3619fc6df8514904b4cbc0fc8824898f55dc3cb9183286a0134235866d0c2e100c4bb84050f462f64aba87270e62131c6284691939e1e5c8c1943508d619b430b8403080a1e8c4e38c312aea1c9cb569289098f46ac46e43a181da24bc32e89b517de161c33f889b222a42ec74340ed81da131c4209183033e185c477866d156a505c53a94350cba4bb437c86910742210c9849719080a2c02421c61714ea1a441fc840517b90e861a7921b0741210607684c7136a19742c3867f113621041fc93792c76300a420c65d1082101498497192a6121062028be32a560fe460144c781da131c42084230cba4c2490a9183033e476430b8a75286a19b42028be11632249c57f90cb07421c9caba92ed2a192106212918307f250d4238819f23b2185c53a866d0cba21044be8aef17ea0e8430788a321964bb45fc889d0e361e242c388790ee254fc0d54841a306060c1fc91d90c2e29d432e884112362bc41d0898115e9131e07684c7100b109c32e89b50b0e19fc44d911522b6311c2f195d2898f26d432e898117f503b651f80ed098e460c0cf861711de19b455a94350df24bb43488405188626a41d046919c223674132923c89a748f481c44c781da0fe42028ce92a56317a076ca3f098e134c20283f9084e460c0c191d90c2e03b43488b2114be24eca7f81b725460e845a2469183f2460c0c1861724822034401869123e220144f38ca5074232f2402c1b103f20f14a88469195422a241e286911c2103b6269840523b203b45f08b2081db109c22891d904a2113422a8fc9067a03b2269d183033e50d43368617132e0fe42028c0517ca201486596ad217e31443be8924898f308c5f08cc6883f107c46d44678c4a06748d0934703d64c8449643cb81ea19cc4b243a3999610ac676428d83361232076c3c51875036e07687af01b5096e210911681b703b414680f904b60f2c1d180db2ab5018e11e81bb0cca) (ReplayFast.packedGroup 6 0x22ea35ad5df0d690b962fc82e495931df4564448f8cb6123a465c617119512de2c884b6992711048f1406180c24c4262cc8d71b261e225a1c27d072a011417e45cd8b6e4b542e649ed8b2627b2062c7b1018927b619889ca8f8715ec84b40c5818a074c3e189ed163a228c44d915b06622844917915915592c761988a6093db0c9c32e89ed2e22104c21f8b431146226c8ad8c928f8703140e98b1d0f8620a4451889b22b628442c988a31142233c45387ed067609cc4e547c383a62c741b5823f2e220cfc21f8fbd04e63df4a0088e10d8e1f0a5a1c33f16462cbc3bb879128362d04139809d1acd2c768ac8b430efe2c74451889b114e22848ad87ed119e48bc556859325c61d5c378871b0f12188466e807927e204ea58ecb2f243229824e5c7590eae1bc438d82af2bd20c12263c4411395031619584c7018a2c7421f88290c1e228c44d88a722b61fb450880c90b26349c09d80f7258a18042da88dd294128462da8aa29053197461a8b22818b1dfc22084ed2d4e0b2406281c7098e20a4231865d1a2a183c45188a711421fb44678c5907fe03242c99209142203dc09d92e3115201c43788279055d34561ff8b2e90531dfc22084ed059203140e384c722e208d44148d1501ee0c7c30383ff155a349e32e80c90b26482261accbb14c12c7632e8b1d07fe32ec5564b1d87fe329a263c23f18c2110421f84c707fe349a263c977047e0b241ff8ca723724e5449e91bb087e081c2f781c52b024e64925846501ee053c2638dd50e7232fc06885871869131eac09223098e0c7c58e88a3113a439c3c488b708e20f6cb309192963b2df458e486d89ea16647bf85cf040a080c43680249b9704041904dbf80563f6a6c6cd8d0b1a333225ac5b3030e22dc44784b503a936362bd858719a247546674d8187fe16d464e4d7b8f22163433c941b113e1dc42ef923725c1339e9ed8ce68a9f0c84b90854e9ae713d42cc95551efe488a6b8d601063d202e213880a9ad3476c9164a25a50e2cba1e4c1bb2da20f224e3c1bb138e49b24b6c96d01b628926b2ccb101b62e7260ac091182934fe90087a896cf304406d8b669017215c405911522b618ac3148e4a9a57589c85c4d2795522cba68ecd11063d34563bf945d07960c6a688d2332171339e5998ce7166134367b290690b8641ea675c60728c106ce13181b311512d2e0818b4a99d319fc2c3942899cf4fcc33d8a590af6475459a4ce18c2e23ba66dcd370f1133662c7858919dd33266569389198f32b40808a9a918f0d0c74c488b824235c232fc4730cbe231a43dc88b0c6621ea660c1832306354265ec3c5078e2dfa65bc79117592d262df80db030e2d22463c49d118d32d60f29198994b1dfc0df83bc840308045d04ca197a2036c6824c139826036c5b44c9fa45e2c9264bd22d1955324e3d487ab0f221ddc6534c898efa1d02607c6f111dd182e305818703a91f7638d87dc96cb303c06d8b649813036c5ad4a6b954a036c5354a6394fa036c5314b5f9812036c5af4c75955e036c5374c73a67a22da636cb25245a2c6a635c3ff164931a60fc8c0098bf187c9854c5987fe2ab24ffc33701923cf44ff8ea692eb1e444ba497d8b8a25f2629c3431e79311624297149883071ca2e9491045d30ee1a18fb8987315fcb314c358e423bfa618c12b0262384a616c12f1d1d30ae6158e93025e3cda615c12902423c02614c587156103c629780f0984b1c1c88f4c23852605a260bc22304a125ae60b896a95ef098c879900d15ee111a60ed23d0ece42fa522cd0d1489305e06d8a22980b0704b44486588da11bc4324bfb8e1a2fec44a4c0380264382160c43d05812fee3cb842e97f30bbc6ba4bf5a4164c9a5f7c0092e952fae16482c297cb1804ae84be382a24e32422c0af05de21125eec4b10b61238e02f88e297b70b240754bd980ae00a25a8d32b0e8a1c0c95f8b28969f185c310834c8f8f18fc3e34b4d8c7e4bba5a4cd51161d2d160dd8236965709541194b298dd2158a593caf122d12c862c88f50963f50041b14b1988ba4c8a584c5ed2dc12c1e2db8dcc960b1c4c88085c5058d2bfe2598dcb06992bde15b83b895eb0b241604af18cea5ca2577c3b9046d2aee15386eb29292aae46883bc954f011c0278540805300a403e4aa18962125254ac2d1152905c638382ed112a10bc3cb8170953b029c16c80d8951b1c4c5464a99952a4dd4a204a95806644fa546c2eb26952a2e17787fc81e3056c17c80f09513019c06b4a858b26161c2c68aba95031b4497c4a758c16484a2acc5592201297e67e8d0708e633d252bca57174210a45c94a3f884a28fa52bc417083a2e4252ac331065e29b2523c347171929168778d150b06346a521c583158928fe2188ba094774f7c7344a3195ee3482507ce951d5a170c75b4a078d321a9c39a4a058e2a1e72500c0db0cc633fa4ffd1c72ae527ee16490cb0f4642047fa49f98342594ca6949ef8f6647424f6c4412e1d27a611f912693cf166427a957b0b9d274e21d928f1e35273e0bd93e4939b1c8467f49c981b603240688ab0938f59ac11a41c3a77a4eec0e19602938b409c0dc967a9387165427249bfa26e009487b94aa937b10e48d449bb887a11924dcc18b26c126de41281f2924f43dc49349b38e6637824d5c3bf132e248e2db892292eb10c44ba49a9a262)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x449c64f450d818a070406d8b0f1146226c286915b2b7914360e080db018a2c3c451889b01f619dc12a912703fb456c0fe41fb86623d9a0e0c7b103f6228c44f87fb122603143e08915030a101c0e9860f226210fc45088cf114e1fb407d89230c2e250454f89f106620cec4e582750a1a070496280f726ae4bdc8898cb9197e01c424084a313850706ac08207038221841dc450d8e8a14340d08f669283185c21f9581255e11e2491c1fb030a101c0e980c5063e0694198833b07023d7a48ac8a31142233c45387ed1136456c32e859306624b8c2da86f118de47dc07b826726ae4bdc8898c951916345c64849138f8203ec0fd88a3113e1fec30780c5152e44c455191f7113603dc7988acd021e04440e38915122610fc10388a1119e19d4b01877f132e0d6c1df80251282185c23c94a31246074c5428ac713530caca3e4941952e069420381d304ea02da430c2b71bb111e630b85b7087e081c33a81c70efe0efc4cb86ed08f11f063e08593128207ec45188a1119e4b8c37883fd1146227c3fd860f2262329c3bf8861063e260630b878890c30ff4451889f0ff6183c8988ca70efe061432e87890c42337403c838110c125063e080c503f62f1c63c47c183f6228c44d915b01f603143e0882987fa2ab23e0d22f151d156e2db8dd083f71ec40fd80fb105107ee0fd843f040e03ec33a81c723ee1dfc07b89972d4e0efc3e089410ab6185c4918b47163a4bda2adc31f0c0e19742ad818b03f642e444e90e70b8e11c445088cf114e1fb406281a50f821dfc21f81c7077e47dc07b80fb0b262c7405b813925c60a4c37884bf24ea2d023e0c0fb14c1156e0628b1688f34a8449341fb83f61ec459741fb87fa03143d88b16839f15ec2c68b3c81f711e40fd88a3113e1fec44d915b0c1e03ec06280db246a073cade8185226232cc3cb80db040e228c44e90e710f219d432e855b195a04343e0893d19562604657866d246250d486584ef2a29260606d9361237e32a249ec66f231e17c42e747c18b1a161c65490d31955156e45188a1119e226c8ad887d0af63cc4b0880f70622104c3ac92c50de2134e2f792f0839f228c44f87fb0c1e036c4d481ce88f3031407d81fb2516071c451889b08f247dc221912701ee05340a5810d1e62036c3a28c7f030a134c7bb81a50c2e19b42ad44d381b6161cae08cf9232e06944fe8f671ef20cacadb4479818a03ec0fd928b1146226c8ad80db03fa036c1fe8d8d038e228c45088cf1136456c43e80c50efe11e4668840703d2564466784d319a6185c8c194350cda528c9dd817b09663812269c3fd030a228c44e90e70cba036c45b838126c211c44308ccd00e25c5a23cc1c70cba382c07b96110826436411b871b247507f69178c7083f7036c07d865d03f6360458d85b511ee462c33c8b31232e260459941fb81b603ec32e81fd164a47dc07b810d03f62cd20fec1c701b61974917877f11ee462c67386790c0e2cc459b919729462ccc2ee8b3481f71ec407d41cf9146226c8ad85b5039d03ee11f80fb1146226c0fe8207087e27a449e823301ee5384451889b1e6233120fec0fb098e2aa406288a31136456c0e783fd194d073e9178c6481f703ec0e7843f2e21073e0628b1707fa2cba07dc23f018a131c07d8207087e4e541198105039d07ee2bd8e0a81f7031407d41cfa20e376207dc0fb1602101c58640fb87fa0ffc57e40c589a6384c67481cf018a37fc13688a31136456c1e882c906d6201cb5685b511462274873880301b6275c4ed8a9b195e32ac1988187116e47c497b8479081607f40fd80fb0f8137fe26981cf1c2633a4451889b22b60314b5685b5100e09b4451889d21ce036c6578cab030e22dc94e84710fc232a26fcca9b187232b2674c0c501b62cec2699159018a37fa2e6c14504a9134e06284d30b9a48d406d8aa9193931b61398e1128021d8c46e4965896625922e6c4d3018a197406d85cd19ce19e43038ce9166d173644d915b18d9134e70981cf018a036c0e384d30b9a2c9466988a3030e227487388b708e253bc73f892d008a3334b6e8df1a53a333a2e6c1c70efe517491a81c7039e031433a865d01b624cc91788f72316339c33c86071662173459b4ce78cf2339a635c977121927fe3c987952802364c13d950c839f31ac709880722b203146c088a31142233c44e90e71136456c06d81e90cee0cac2da8caf030e22dc23881cf19521f8412a834313fd073e2c6929d0eae073c6554d818cba036c6fc8b1a98d7036c06281e918d637c406d88a31136456c6c04e138cee03143db4df198d603140e38e131cfe37c4269ce7f0efe5174336943507963384465848b0df2134a6f8c8a31142233c44f87fb113a439c44d915b0c1e036c1ff8ccd19a60cac2c68187116e37c43ac878b097e4a02709c0c51bbb036c6ee4c6b818a31aa4ffc9ff153537fe32e80db1636201c6fccb370c0e16d421b877711ee4d648c5858d19cd37c6a3e87572b3e333a635c0db18d537761ff8cd69b970cc46e54cb58c3232d265ec8652761197e06d8cbc8adb15b432f4b21823e2c826eac1c92b3937368048bee992708fc6494c5f847a317a5b2c31f16c9359e8ec91dc950314d45404d278f264c92452c77f1149328e1988ca2925724ac0d04219838e0862280c9930a011ef62f987bc9a2b006c8aa48bb837e) (q (ReplayFast.packedGroup 6 0x32c0fe4115826a12bc06281ed022a07bc034891301b6070432e8a171976101465549138b6e13d49e484ae901332ec65546b58b6a32ba1cec18b253904d60f781ed018a0e7406d865d038204d48fb86b50cee3dc40dd92c5082633ac33e88a1119e227443c889b22b6244c06593590f521ddc3188809195d1ad665d8ca8826b07040f780c5073a03dc35a865d01b633ac33e88a70fda19dc7b888a1119e06eca238913253a557c09a49138c4a32ec9718c0f195521b635186a90e823fea35ac0db284e33ba1cec0db038207bc03481ed095e19bc3cb82070b9e0e742f984f51a6e1974675867d1142233c972439d8cee3dc2034c1ed03de070408f80db126a12bc3cb865d0cfe226c43e82070cea19dc2d7839d246213bc0348a1b2702284a034c1ed040e12bc3cb8675246219b432e867f113a03d406281bb0382036c3a28fe9286a460c2388183009a06540f289a51d1201a41338cf880d313e446c8521004a1ef46158069160d0e7633b81ef023e16bc0e080db126a07b406281bb0cea1d1470486250d6a1dfc221839c8d6b070406d8ceb03de047c49a81ed018a06ec32e886d01ee331c962877708261ad2436c0db0cba19fc44d811f197637e20f7c1ed0382031406d886d03de31ac4858aaf01f62a3c2028a9a90db07b406281c10cba036cae0886d1436284c485942f2df2264444d486d90da12bc33681ed0f2e031430c85b70382036ca1a9183133e01340ca8501155e0864489499f90da031414684af01ea07b410381c101b6460c4d5819515fa2abc489ca8f153521b60f681c1018a036c07d8a1b143e242c4f08b7c83fb18642e89433030611c496d41ed83fa070406d84af03da244c6699435230611c40c1886d199a465cb7d8cce90db07f40e080db018a07b432e886d2379244e0f690b9018a07f40e080db10db164c45088cf1136456c31285b525c6303c64e41ed83fa070406d89f3018a03ec2df899e81f72b3425781c1018a197406d81ed040e1e5c43681ef18d629fc548860701f6025473f8a9b0eee10dc2169358812b128c337859521a6173c088810f0b7a009404a8c4481f7062c06281ef038231d494e80c503de070406d8ab12d5a03ea436c4af03da2b3448980db03822acc53f886d156215bc5b891a714a62a6a436c0db03822acc53f8a910316031432e866f10522a6c3bb8ac690531e5c31291f70432315c3a28d828d6b57049ac41ed818a189456681fd038206ec32e80db13ea29ac6698c7104721ab40c586b5193a19043268653040607b40d48b01105221b46f88ccc96033344b928ccd2dbe2dc46674afd837608e46ac4acd83fa070406280db13e22a94aee915927fe2a6a563c6070cee2df42bd80f726b2104c07f4a8f8cba2a4c33c4a878cea36d42024a1184ce3402202c625037647dc2028111021e00940cd96f2935719d4103866b11b21ef431281bb088626aa4cfc0db18d629ac66986ad133d27f68ac89dd28ea18940dd8111021e562c01242678202099a4f8c62512ee480a4e1c183104e07c24d8c19d268e4684949499981b62ae249ad5e12bc9244e9a180c488ef0cc40808138885b164c61441fd885a11dc1e881c101b60ff454893f303fa226a23bc42d122611dc1e881c118da5a6a491c2652435244e73f84769177377c1824477818a070432e80db2bc619fc44d889d22b6200c8738477095e476467588bb12260ffc0c194ef03d1244e0ff865d01b60844b4d80bf23e2325c4da92bd2db922ee9168a9a88ef031431286770382197406d95e30cfe22743db88ef0de24b54aef877f0cea36d445088cf100607fc0dd86f91176060c23b82112d3602fc85f8305064e1d6245dca872a6d12be0e0928a885b0f440e080c501b610b412f86af2bbe0ff4a0089c0885b03140dd82390382197406d84af0d5a0ff421646b584725d92216cc67245a1ddc216879111ee506c8c58c7b0d6a31fc414c10d13611ad67d7857b09e24cdc63e919719011ab60dd823922da19d445d8db50d6912be312823908ce503cb7a8a21126a4c2c4ee8a150c0e01c42168d7a838320a422f80c51332024c0448071037614340e086750c4a38a4257965b2766244a257c0c51332024c0448829037608ecb69850d038245dc18f90b9114e1fb42578293124512be11d81bb2da21894a028675071e50044e182650f0a1a842dd86ad0c06172425748298a1a266403880c5047606ec11a80f71051270e31287890ef650024ccc931018925060dd90c6925726647dd4913818a501411d81bb27e6164c19888a712264ce2491c93100e2501411d81bb0b260cc409c845f122703dc7c98f69062a47847cd4829a7e6164c45387ed2e1a04e23e0c009002a24aa286c7b1018a1f04a02850d10522a5a3e0c50d018a070411d81bb22ee0c7c85c889b22b62842286c0c50476316a0e0c983018903ee20381e8818b244c28687c1030a183c07d80db0382228c1fe889d113e1fec8988a9b193a164c20381e9018a32cc3cb94351b3a11c44d28caa818b0704286867701f6031412a8915834a3d2a489c77f0cee03ec0e08255224e14343e080db11460ff44508aa5119e164c97186f1130219dc07d81c104aa449c06d87c10a1a0ff40628185034a334c1c08f408f8303ec06d81c114b24fcc44d87c122b616d458d47c181f6070406d8a5927e6226c8ad867704aa) (ReplayFast.packedGroup 6 0x2a7c19d940512260a3c89b8827236a06a4089817b21f21c0c7b445b38c0e16ca413c62503d64c84413435f8f722a7c1af8930949327645eb435f97ea0cec6318093016e38140d4835f2d691ee65fa862506761194556823b04be09dc13a89fd155e1ee4524811513b1292653c8a4917ad1ee648987b8955f1be4b0c4aad86761194556920b03ca318a556c0b7153d2a8e1538ac929292a7e5c78115193528ee51d82c6951f09cc19d839514f64fec21a95731686531c9aa49319c0a0d8405b490b88da11ac271443996fe10e45ab4861811a52c23dcc86121ee44dc01283ef06be249a37ec0891b09060689b90f9056e0602376cdcf22b2093a202c1bf0f061dfc27686250f12145c1ad95810dfa43dc3dc819b12150f261398395071e10149618a8f2399025611d833b04e60aa44988a730c4a06ecb6884672aba02241e49757292a0a9c34a869f0d461df43768de10e66009404a863b2d3a16bc49443c9ada206ec31282a90f0a248ca3f85c907924e849b94991886e2642523cb9d148e2eaa547c273067650048cb94b727a929ee1ca817b071d27b63f688cf13d926feac0827704ea26fa539c09f1261294e52985ff095622a2529d0dd0ad2194457743a38746309a524ccb7149218ac4de8b9e94934c24b198b90944b309c0ff8d88943f47ec5b44a1b8cba30d250bd31f0ad128465ff8aa3153e03f4506c43b130927f661384af16d116ce32c85b293eb53541c749e1826a27621a3cb9f171e0d1c57549d999da0ff464d49ab8ac615942548702933f16d45bf49938a4e4e0a430c20b003621824c8c43b14f525fe5b48aeb23da2e7a49dc43b2b0916ce2d993cd154524d600f80130016006c48549258af6164c5394913a2d6381a13fc19d08ce47f41ca839108c2118c13f93b892175604b594865a1620554432947a911f183c0d8961d223920a61c5893b0ba501b63c286e5051e01ac0368b069013381c0a6886c84ff0ae41f383571246185c1c5827d04fe0bbcb0085d312ca11ac49391ab12491d0e29c94490a7512d621e834f076e4d44670413580d212d4603813519c6197435ac58712fd1a3ea5b9400896b48a40348135183e19742c38de2826b04d460d84af0cba04d491484b5155a28348a3868f19b912d625a81348387185c0e1413580d2301c257866b00d21ad48fe81348d6b01a491a8afa8d1f589c33c44b5a4522892257c7b1022910b6ac3867c822b12d418f865d085a181c02c867d080e074c45088cf07fa01a408a8593023e19dc23492e3087a1dfc37887890c4a093c891442d80b20c7c303865d085a19f4034963d17e510b618f860700b210b4034865d0b6611a2216c4af1b9e12d421645b3ac7a19f2280c65d2c4e19f2257c31f00b22f7c25744b5863e2f7c02c44af885a01a45f9867700d2016408f824f2d9e01a402c865d08d332ec5ff442d863e181c32e867d1136456c034922f180d07f6337958c80b30c7c695806903fa0c7c695805881f719e460c40598f62016418f80fb085a01a432e8bf317fe062c3bb8607086e16d49ac88f10ad615ec2c690e7184230642e3809b094611c4b8a442d8c0e01a432e867d15f6227c3fd8bf322622ffa07dc31f00b203ecb2181a5087a01a45f98f4b08c601a40d28afb17e6061c3bf8381266a3dac7af8f6f035a0c241df948f1eb51016020803f0729016602c831f1a5601a40fec7b11505016602c8d2b063d016607d831f0c0e01a432e81ef00b210144918777048a189444696d1149210dc9ac856b0af61634436802503fa17143d88c2083fb1ec460c405981f607bc1b5831f00d207f420288a3113a439c45b889f0ff6061c30381b503aa00bc3a186c5113616cc3bb84b5111e016403e87d30faa218c448847b0ed21a3c5b88468880b1ec45ff41fd8f622bea0f7c34f071e07b621e877f24f244a414a878881f7347407d81ed063e181c99787b1194e590c55641ed9a3a01a43d88c06826b0ff45f9411580d2301a07dc7b1063e01a46888a25180d03161738756812b18940dd958b218e5b442e44069812a0314034862303da070432e80db01f612bc08a866d0f2e047c2db91970432202208ac0c5240e162406581fd113903ee04a80c500d2188c0f681c10cba036c257866d2b1203ec281866d0f2e16dc8c181950a0208642169649153503ee06d866d2b1216dc8c19197032a1404558409583da03ec04a8115136a481c44d915b0382036ca238a530d69045608a80fb026a162485c88a1119e229c3f6889d21ce181c04a811f018a01a431181ed0382197433b80db19764b8c19886f125ee4fbc07b807123ee4bcc63384710316171a08ac0fb026a162485c88a1119e226c8ad811503da12bc3cb80c500d2188c10381c10cba036ca2781bb19764b8c4fe86f1258a1e2420987710f5504d60e0809501b603ec034865d197639fc655411581f6070432e80db1422025407d81ed0cba42e444d887d04ce070406d8cf90196162408f865d0cee16b43a28f01197651dc66493a123ed025603481ed040e070406280db0a0626d485c889b22b612bc3cb866f1326045404a85b513b1045632e80fb04ce140c4da84af0cde047c0f681c1018a036c65d8cad04da20a40c58c7e81f701a406281bb0382036c07d890b0472479a034c1ed018a070432e80db03de01a409a891319b219fc44e84af022a))) (q (ReplayFast.packedGroup 6 0x1ddc2e98cca89b70c7c54f89fd087624c2234c3a3012a01b412281150cd60eb4234860f1146227c3fd80fb2262136c2e9c43d0385136e9438bfe88d32bec5a083bb92f6565a1d6c4810b460eea1d1c09500da092c1d18bd6875725ec44243a3812a01b412281fb95d6046eb028b6881f74a1c5f9406d82360aa407d83a3012a0cfc232806d089e1dfc13994dd137616dc30b819719c24a84491838f0df20d4c1d483ad054a11b443291f90d660aec17e41b781ce4dcc08e816b27f6264c7df41819342309a036c095067e06dc0fd818108ca10f408d82a901f60e8c60a82730346185c70889f507ba532417e949501ba1e14036968f2afd06de04a80e7067e1194a68811a8303046c1aa8e10823703ec3da811b13c226fa0a4c00d004605ec555411d8e520c1208dc095067e119421e80fb0f6a046c234811b012a0cfc232843d01f6104c4e588a3242a227c5f98c8d17fd046e3da8bd701f6025419f8465087a25fa07dc0fb012a0cfc2329643089d03ee3128095111a0e8c19f846508261ed421e84db032a066c08d80fb023a07ec5278180823b16dc312888d01ce19ac9cf94db0756174c2b58599029203dc07a811d03e644dc27c85fb0caa1e2c68c972f1a4903ee0cd81950b7e025419f8465087a1894446841301f607ec0c0886d1c0e15ac07b8985145d03ee32e80e7273e536c2e980f7075615ac2cc898518424b4407d411b8746136c04a833f08ca10f4312888d0f6a06dc08d8bd6836f16fc04a833f03f628740c0c19b032a0674012947b056e0bf41808277299252dc855818082370e8c26d819b032a025419f8465087a1894446841301ce4e7ca6d85d301ee2da44b88b9f1786485c3bb81b70c1a2f4424e811a89b70254312948509b5174e073892702c9136e04a86250746271462743ab813205ba1d1c095067e11943da87b90c2e1fbc413813513b20aa4b0085d307220e5425983a30b6e1dfc67083ab09b5209e41387ef0f6a26fe5eb86b195d62eb43588b68904f209c3f7c095067e11943da843d0fde26fc5eb94ef16a6326c8b98cca937f1fbc04a833f08ca10f420989bf29de272c90a8bf322e62ffa4e5cb2317c22bea4dfc095067e119421e87ef12fd26f68af87a893771ed44cb89bb0f6a265c5eb49bb93fa2686676945316a51ee64dd89a10f722a3a4ddc7b9104d26863dc87b51492265e18f8659026a2eb498489fc904f025419f84651a76113a3dcd4ef012a0cfc3da87b908ca10f418f84130fde265c59f89fd104e24c454f4827822a59e441349978c42027438082ad154643c4a9e47b9812a0cfc23280e70f7209cca6795f0924f039c70391e5226e0adc05e47b98f72025419f8465087a0c7c20987b50fde2cfc4fe8a9f1262045432c8827a79a2e7a3f7cb0301291ee6ad980948f073cd484a831120dd1bb65908a8514862afa2d9c6f9295113b637c82ac88f3192c32286e1247902563d88094880b2ba459683fd16290fb69178b80879318a44de43c386ee413a19dcd9911d909feaac95f883f71a7412f82630d565604399845f05fd07063f7929c812b1ed413f833b03f60254202813504e633b4569877f0382071c22083bf08620cc48318c25291e0bfa0e0c27f067607ec04a8405026a33b45128ad2812b1ed413f81c1026a07ec04a827316a61fbc5698ccb036a33b419d922d11e61fec8e28d190e0236b44d083c883831ed413f81fb04e60cec1e1843f0382081c5698a4f1996560421b833120c63a0c98f8abb0dbe249a1e1c33b012a09fc127846508260fb4508409586761ed413f81fb04e6362c4d88115104e33b4665922d11ee204c9248095184d09fe3da827f175a29e40fd8bd708f20f0c5eb941713060c7c6b58b6888f32f5c13f8bad14f207ec5cf84791b1e2baa23cc2730676362c4d88bc3063e19645d68cb7146509fe3da81fb067609fc202c6ed137509fe5eb8a79173e09fc575835f952642d213fc1fb04fe501418f85b313f907ee3da81fb14920d7c0fd813514f22eb41e1cbc715d50d7e0fd835f149204d45d68a791306287a0fdc35f067610f44dd96a7080a093c9df81c7132e1e0c1e18bd719362b4c5278b53124e061434b84790e8206940fd43c386be10f419d89bb080a093c0e387832d4e01a44b8877f2c0611e4276835b0785101619d835f087a06fca0287830efe145c276891306b610144df89fd1b160f0c5698d19066225ec2c887e51192272a1e1c31f067612bc85c897114f2229c45089bf13d90d7e1af83470786104c21f83ed17ae11a66138ccb16a61ddc82a43ed87da11a45ff9215164511a632e8a1b0f72485423443c3867611941278a830382326c6658ad307862d4a541ca79173e2e3c57583c3878633921afc35f0c2e209c524813512de25c453c8b9f175a47ec9168b6911ea08ec53981bb1c5221fc37e8bc3033606542bc802518922f42413d405104e2f5c508cc2717c2332a413c3ed142219743dc963308d11ee65f08a8287db29e45cf8b690b261ddcb1881b70c520fb21afc35f0f720d1e5248135068e2eb23dcca9f063e209c209843f13fa1ee4498cbd7135a2d4a413c1a5153e0c7c19d87b917ae332c569818b086e0cc47b047b9863e12bc32c8a7919762e7a1afc31f0f72104c230835f104e292409a86590c0e29e45cf8593196e4d92413c62504ee2abc13a825f17ea) (q (ReplayFast.packedGroup 6 0xbcc94243038606379408e468389ee1eec29c460588761094600457d8f2e50d434887a28687181c32c867d114e217c19c838108b50ca62b2856709f617f462c42678efe23920f4c70125e5047608e80db1ade07a20e9d4e1110906be0e384410469047699981e9084a35bc49881e9023a161c2c681af16ea2dcc5aa9197227a21da0d7c2670af6161c2c68b7716ea47545b9411d84ce25244a381af023a2d540e996f515ad074e30786811136456c3d487ab0f221ddc0e98b6f04da2db208ec11d035e074c8ec88772c4e4cda0d7c1e916d6099c4a4894706862db40d78b551c1e2ddc19486050c0e183443b8b730efe183c4be859d09462b5c04792ce8653589c34041af84ce0ca42ec868107ea226c5b7887d22b647dc07b810d035e2dda194c26706522b5c307868111360d7e8ad963686872dac133877706ea2b5c1a1832916a90d0e5b583c123610ca611c88c484cf1e942be8b5506be2dcc532868316f603ec0f4962f1136456c19482670686109491787a916de1e2c10391f70886043c831911b07e115f61af8b7314ca1a0c5bd963d2c5d0d7e532857d11360d7c8c28b5486bf1a0c5bd8a6504ce128c475867311da06ec58388770c0e0d7c67d8b6c86bf18843418b7b06be07a42be88a70fda2284467826711da23ac25186730376180c532863b0b26488419483431bd2226c8ad8df3272247dc9178b6e91db1884341835f03d215f4453885f14ca0ca413384a311d619cc56b82551e162db40e38603068636421afc68316f6299407d8b6d0afa226c88a915b11da2d54493835f15ad249ea0292d891d71dfc3d2cb6d152615f63418b7b14ca164c99b962f240e30ca133cb7714ca099c56b868316f6530c2be41f5a3ae07d4b28457d924e2d52133c57f020215f45bd82672cc61f9446488eb1d8a1e949648b7311ea13c443f8b750cce168465148eb820215f45bd894b16aa099c2ef877711d62db42128431038e07a45b78243237115f62be89778c1e598c93d42678c521a0c1338b7a9297530c498c68316f5249e5328101124e07a4a02898316de2db43c887771d8a29cc5b9492794ca1a0c5bd89058afa109413386290c4e23ac2ef92c890ef0c7c0f480db16f117ee2fd861290d71c84432ccfd01b62f22413c0db17891fde06d8ba307ea2e123f7c66d156a122c36b47c58cda543a3dcc57f2a411e9e511806912b51ca64e080db12951ad613193528d63320c1fe8cd487f7101c1fd840117411a3e06f84f91bad18de83b90710e9641e2309d0a10e9e42922fdc751214514360cd91828a0b10ec5ae44db8516535a263c4c705c60b8475944c79d420b9c7c544b5859a3a5c2e18ecc83f70b7416a8f590b8640b20f7c905059a3ea207dc7b101f604d45d681fb15d607bc2638bc714f107be0fd81ef01f604d45b48aeb0c1e2eb433b8997261237ec32d889b17961a041d6858d178507be07d813516d207bc5d641fb81f604d45d689830c4a2da4b2281efa3f629e208dc11b05b60b8c7dc411b9efa0b7c7c540fb8f62046c21e80fb18c207bc404966483df599c07dc1ef023627a40fd81ef00da074c20380fa83df590c08dc1ef0f62046a1d1c02b2289046e1d18a7900da074c21e8677066e164c25a8aeb216a226c45388a10fda233c08d824f23ee03dc4358f310f4e59c405f8bd117862f2c95b85952b962d449dc44b594f2164c03681d3066e50145b4918501fa1f9446480c5026d11a616a902a8237449c08d44059d4e0b6c75043a38f6201b40e983a30cba01a454b8ed717e50e8e20381d284d313241348ff4868f4cec7fa433fa4fe46320e1d74127d906de307860d15c10476b028ad681f701a407d8b1680db1ec403640958cd61f6a036c7b5012a01b4b888441087e04740e181b7068e09cc3479354836f01b404a833f2e22047421f81b7038625dc20984410cea038c06e83b9068e10145eb8ced1a421774692810d094251ec04384ab074636b43c28b06880b047c2868b9f15d62eb45e5877718790e8e04a9711087e2a3a154c587174906de34e825f0d5626ca08ec095067e01b411f9711088210fc0e1834704e6039c0db96010239092e20289e1148d070e9a180948303439c40197050a0a22da067c1f90c6e4df2036c1c3012a01b412583a3048a06040e183a3012a01b41258245184e293c5a984db03860254036824504962d4c1548d21184e0e8c82d8c9b030a06c40fc8a4d149610ec4bd90550f5a22ac9be87f7100221dc2ec87750ee618c43c78d25101a0754108914b019e030c1b68175237e346423a87c483870e8c08a813505520254036824b20b6091423488a31136456c2fd81c3096a16d45ff41c3855217ec1d1811500da0254122824b20b604d423488a3113e1fec3078bf322622ffc4cd85bf145e0254122843d0efe185c46681c30f124ee415c8d928bf70e8c0368095048a092c154905b250e11a65a386b515f50aa604a806d049609141d182a908d2060208ec11d0ba74fec1ca446985520e8c234809500da092c1228809184e2d4c26dc43b26fa205447c85b52cd2332a154c3a308d202540738135022a16dc30b8fc50cd623647df82a9012a0cfca6d827326aa3844b0d82fd299a184a234c09500da092c23489e117ae0254036824b08d2278412286b088d30e8c04a806d049609142348b5309b6309c33581f9233a) (ReplayFast.packedGroup 6 0x449114951802246aa4a6c01115790b9600882e4929700449d145ab802216aa4a4c011242d0ee600883b8811700440454825802220924a3c0112b9d2516008968c914b004445249438022586a499c011207124c600894e6924f0044a854919802251ea468c01111a11c3e008870e922f00446d249138022364a486c01125cd242e008942c91ff004489b48ed8022492a475c01121e51bfe00886fe918f004491e48c5802243da454c01111511bf600890f88d670044861444f802242fa122c0110d6500960088024822b09141a0811508ca590c9a1844e822b004404c8245218e06e431286fd24d24c3c1a0967725f6045460a8c6304f644dc012838b2c36316415e83f291871a74ab4488fa892395a255c4ab05c60b9c75f48778022054c07289b690e741d41738ee090db0b5c816480ba62e0b5c16f902e901301b41a3811c8f8306840d2804d28651e962ff85ef24ad1abe1b580b71c0a05ec35781a08e73446c181473786f60dfc80e46af8d5e02da399cc0b01b62d82394ca3117ae01b406d8d0a8d5f077c6d046abab8233d42bb8d028d5300443018af1044a4392352d5e31ee22ada351c6250f111a6e2f985f922a500ee364803b0972436cb49422ba732296c11590bc8b733ff41708ed48957406c1708efe88df0b9c757446d80da0cac08e446b9b6e36e432a446780da1ec439c441f9596107c2bd857f1589107e5658ac30b26346a161c03f2b7500ae0158fe685671dfc223400f8566003c16189c08797036c4ab4325a17246b453a400f801e036c4b7400f88ce0c9406d83cb0cee0acc12f8021001e007413280171286107c4a895df0342094479f441f8022109c40580db0d5e1aac12f83c1083e47b422d88fd122e0c9c04c887288cf036c131826508d6119c4ab446b85660fd43944467840e4b4a1e5c2b308ce0f2c3d78a2888cf0f2c06d87af12dd0f2e159896a867b098c12f94db26e2047217fc2ff1fea0472192c72905670acc161c25f04ca3812159c06d023a0b0c9e386ab04c61a943a082b308624102161c06d023a1aac131825f0d3a1ec439a8b191fe9096eb56811c83d33c2c4d1825a835b18fc9cd41818956042ca334115848a01b41a092fb0132060408a81ad18c50766a7487650f4507563d887af1906036c5c641ada93a587a0c0c01100261f0208ac2ad2c420a9207ac06d023a0ffc63b87b318f103267fa80a188c64c8a00fc43f203d0046050806d003e1aa434d80110e6e4fd408a84668023004406480f48143004407a80a10193166443640a1822a028400886a90d4620243a0832f1f75028623580c9286a02844b68a1912ba28842c38069266e589c4c6411590da00440a78e06819302843db40c5867a0472050ce0d0021008e0c0880c80230b0c08a80111266036c48c4019897239f2008c2c3003200440118183014236c44a694ef018902862df8a1c8047060c23580db030e30bc510401991fe036c48640118586045407a8673002216e42368019004601c405086210e02242c2b5859b12da277c307867b113e1fec0ea81ad036a180c3bf895501b62772011c2c30192036c192802312da277c034888f1319008e161811501ea11ac008802313c654a40d18a151c5e16446d485971c610326161811501ea11ac0088023003e00644ae80c904aa09344f1861d2a524abc0d1944d12c2255403c8591078a06d471881d90b2e258a064c11501ea11ac0088023003e006406489e30c3a518ca9481a3289a258c7a1896081930b0c4ae811501ea11ac236896d13be183c9a7889f0ff6075c4aa80c912c218840f484e4819300440118079238a38ac0d683cb0345031616181150022008c08e87a50e66068c06480db123211bc12a8c530192036c08a89190046004439988ff0586068c23789df12da4d3c45088cf114e1fb42c9811d0f4a21dc062813a90ef032406d81151232008c008873311fe0b0c0d1846f12da164c12a80f508d601c40e880791f96258431081e98b2a07a2237c8ff0022007c075811d0d521a6c43b873712c611bc4628721019a0a7474e8eed03a23882064c733022a004401181a3003e03ac161811d0f4a2434499895d144203240c388c68e671aa434d846b286a1cd4161811d0f4a04544f18fc504aa49ac61d42c388d60044354801f0d3601b407582c310da23ac4f18fc5286a1ccc2d883010e025a0c14e88c291d71ec434d806d0d521cd43da88eb00da1aa400f82c3002203ac180829d053e21b44898e07023a11acb41961711da249c2188ef504525ce2493c959095e2822476c43f277123ae354806d0d361ec439a88c380da004400f80eb118911be47f94e312c5119e1618300822b11bc3da846f0f6211bc036811d118625c4527811508ce101c4e8446f88de28b423780db12e111be3d7846b286a03d43398db512da11bc47580db131a27749a48a2091d71ebc237896d01ea19cc6da80110046007c00c89511bee2512237c8c30f5e25b44ef80f50ce636d4008846f0b72008c00f8019037601a447f895112ba287430390b91ad2229c4ac87ed27924dfc4b180f7065a1624472c13900e2431a461c62501ea19cc6da80110b72008c236801f0032244c0dd823d0476180c4b6877100d225444ae842111862872462c6a9003e0b0c18143019da60c0408e487781ea11ac23797068f4b0cdc19a890c8d23)))) (q (q (ReplayFast.packedGroup 6 0x3f4428186370a5e41c483e8f671cca50f483546379b8e07ec3b588df10d20cac7b38d3920d5184e22388ec8bdb24cc2568dd4845b50d4337825f04821694345943b11da179c2f585ef22da184c31b879f0aae34dc59f93c9045a021c6ea84468aaf291c2f7916d0bda097c4768651045e04240128a4f1ba61acc2ab91cd25a6136c22345578aae4aa422346378b4a06b44ec46138e621ae22a3c25f0cea0d342db85470cd61edc5a796010c26006c27c8205136e19543cf868f0c6e09cc3e04613869a151c5a787b70daa097c33a83b90c262d44541880708f220a44cd8d2723e61acc3928b53895a2d1a5a8cb4f0cd600541399343277518de2db851b2792149c5a7825f0cea2a0c8f984791335184e12f834d0a8e1edc33585b70daa19d418d80251506080c06284f716a117ee31b85fb0e9a184a5a8c5470f6e096c0738731058e0c02358c0db00d21ac227bc69f09ee24325a3c951160d02f606f820501792d0e37782449683036c0348d0a8a732a0c29c4b3d9bba2cf45dc4b3f8cea4e4c29dc25f004a2554027853a967b0fdc5d64b2faaea1cea596c5f5085d1df63bd877d164f231c22787a29647189435188ef260127a630b8391072a1c04414447991b2185c2db81c719c211e4370893285930b244f440eb859203aa08ed5f102391ce6164873896430b2492c4b1d85925d221ecc2c907b1230e16488c2868f0b241a347c58f8a047235ac6b502390cfe164833e84d30b2413446b98d72047258cd373023926ce4d9811c917722ec08e49939326047249ac935023901b6036811c92cb259408e4b1598da0472588c2c92ad51036164840c961b0b245a8497d92fa0472581c2c917dd2c061648bfa85830b24160496d92da04720c6c2c90319281e1648a0695fb0b24b0f4afb8592359a57bc2c925ad24fe49f811c925b24b408e40f981f20472420c84102392bc6a95811c8eab0b243aa46dd8dba04720eec2c903b92226444811c95df0b24a284ad78592497a566c2c91c012b2e1648dcc95930b2497a4ac78592343a562c2c92a0d2b0e16493ea885f0b24217413d859204f255fd5910239246e48d811c957b0b248e34abb85923452557d4ef0239279616489e4955b0b24b664aab8592464a551c2c91e9d2a5e1648d7495273d2408e49078592241a40bc2c9102d2a3e1648dc0950b0b24b2348b3859222ca541c2c924fd29d6b6e811c94e70b24982408b81160472532c2c92101296e164965494a759d408e4a4f85924caa526c2c926b92296452811c949755b408e493192620472524d4dd0239291e16494ac94870b24a79489585922252519c2c926f528c616494e4945f520c08e491992320472516ce110239289616493e894430b2495f4a1f8592446a262c2c909892876164920c94370b248d144578592115a2a1c2c90a851ff616487fc897b12f408e4a1985924482457c2c9115d285616490fc889f113c08e47278e4e047217dc2fb02390bde17b811c84eb09d408e427d84fa0472141c2c905050bbe177811c85eb0bd408e42f985f20472179c2f3023903a6074811c85e30bc408e42e985d20472176c2ed02390bae175811c85730ae408e4a118592310a15dc2bb02390386070811c84e709cc08e42bf85920afa39dc2c90e7503ce16480f2858b0b241624305860a0472396c72d023909de13b811c85030a0408e42fd85fa047239ac2c90e69037606e811c81c7038c08e42b7856e0472504cd9d02391cc6398811c93ff252442449f5925e435a4f6d0e718e5039e073811c93d319343238653015a4fac20681ea81d72fbc07588ff015e0fc24f3d6b90049278e48989e192a21e224efc003059a0b3c6d749dd93f602bc17f49d98cd21e8a4eac2df1e09274675382df1d65272e4e381eb05ce3f3c7a394c11fb60e641078ada938f0b9c7e141d183a227164e282dd059a385a0e8c1d105ba0b544e341d19db20b3476481d11d2d271e81481d11eb1271670c82d51c99270616e89d4937f0b5c815407f937e01fc83a49bf859a0b7c82544b5896a0b7416f8efb1e12170c74e46c9941e0b547d18f3b0b863eb20fdc1fb1b8d12d668682e7238107ee0fd84b52381007e3cb801e80ff0b5c818405988762fc2013c06d023a3fd426480af022a047c902845701e6009c024811b027e056403f86c905be40047209003220a12ec6478b87190e3a2c02c46c980da04742648ff5240a02fc4df8e47203640440e88b150b0e2c4203fc06d023a270416d90011eca3ca48378e630d92015425d905903a235dc03f49c180da0b8c08e49bf9d82468c7aa445d937e1ed408a843b13822d4c22e86290f59117608a87b516a64df4408883100da047419589c5019e02fc16a82e7064203dc0818d250b3213d4aed89ab263e0f64b9c830108ba40fa4e2c183030e35c24dfc9bf13831ed45eb49bf8f6a309c036811d06821ed411f8465087e0ca61ff8cec802300441944479802211e235ac0110d6926ee0088a52936f004457e49b380225a720fec01103f9268600893d8836700440d9499b802227fa4cbc01118b1263600889c6930b00446b94983802231024bec011183925c60088b2692db004457b49638022279a4b0c011155525760088af092b3004457740f9802203e21fcc01107f1100e00884028b9300442e4431b80220c6a3dec0110f79255e0088bb492ab) (q (ReplayFast.packedGroup 6 0x11445c2858d121d11461f680db08a2226c3ad80db07da114444d8ad1232e2e1a228c23101b658ec5ab43ed81b62e3c06d87af171908c606d823116fe114456c83ed171a183c2a38be70d01151e2c385930b1a15ec5c38a67170a47545c4445181b611449a18a668a2f2324469887d2316151a228c0db04622dfc1f68b8d0b2632ec67d85b5120a195c32d860d11ea2e245c38b850fd2233c91043ed81b61ebc5c7423181b60fb48fb87c30462299c50181c70cea11443bf851704aa187421287c10abe164473f8b848abf5a44b6c855f1bfa180a3e0cb890e8a493a28bc1c714061dfc1df828501b60fb49228b8d23ee03dc1188a670672003c482842517120c8c54387c110650fb606d87c308a208c45338bff171a071c3bf8a0304aa145c1e980db07da241447b8b8923165b8c7998b848f871144893840f01b6105c0e38a03046a03dc9cb823114ce0ce41f688f510620c8c14294fc8463280c0e3800f01b611443e1840f08361e4442788ed22e208c411a865101ee043419783f717121d14071887120c62e1c0a78d7f0e6214fa427c0db0f86090411c8b8d15b2183c06d83ed11ee462c79993db21722e144278b868f87036c50191f7224e5ccc086814d171a2e243a284250f85280e06d844317f62e145ff8b8d08a2103c3c883ed11ee462c5018b89123a15ec5c39337109d280e06d844317f62e145ff8b8d07da23dc8c588f5119e1fa42518ad1170e463c533859314064d3a568c65b15a12ffe2288bfe97f711442218bfb17ff1ebc6bf4bfb81b62e3479980db0886226c8ad83ec97e715d48f787a897e345b4602894a8b9b47dc2e6912695334a5c01249439246250a27bc69709ed184e49186128d73114435c42d185a22a625f7c92313c103b630b80ec8293006c0a44bdf86d63712282c4250a0927f64fe8c1288ef15fc23b4bd1a8320bfa48fc6f9123d1fbe39587ee940b071497447658eca28125e4c13f214d0b06160806c830302140c04abb97d601b217ed37105f9248e491800e94a7524c00749fb8662546a1fcc67307f125b6036896c92fb27ec52947bd8e5a25f22fcc5f90f7913262de8aba83eb040c0fa430589920c125deccf101b62ef25e3d02f062a40825dacbc301b633da5d5c06f00492e761c58a42971739cc16b8e4e940b0fa45024b7196e236bc16f8dba96e30b6c1718dee8247048c5b88e8d02623c4a5b8c12b2d2904a65278a1f2cbd0496094800516e204947124ab3971641ba094c12915652e465c882df05c639025c8ce6305b6391a5c5c2e3200510165c582dd08092e2e20282e11ef92e060bf839096f73bfc16f8ede96f302d45268a1c87e723fc1f94b7196e245840024b77949e19525bacd351a6619525b9cdeb1bda19525b8d16118612dbe1fd840f07fe0fdc5c14b6d869e0e325b5c77f0d452d86658806917252d5655b806914d92d4675782e11f0d2cfe88a889b102221fca5785d725350e6e7ce839b1f3d1e763b2879c9627079412a4637897e12e473741a78c4a069a092c12b024a3862094c1290c6d2ace7488133185928662188604936b036c4da8d068aab19cc2aa4a118a56494a091cfb51d5e048c78b499b8b0e162c55b48278b0e15ec413899a937f26fc681857f156d26fe2c9857b156526de35580db09f1266e2c3857b19f125663dd86d10e75237e06d8b908ef3065401243a58ef21b6c1d2486995061502427d19717151f068c5875ba1722e2a36cc6070c1e2c4a207cb8101b631c2205c40f01b6102a31bd1611d22048476f462799aa036c5d545ed8da61cd2250c4a120c20b3481f44a185be26fa23ec3b925d20092236c32f176510a62148cd4858b2844ae18bb6835b1b4c1ec40bd835a08fc23682c50b32043427a918f1efe26ac25080bd0a7617fcaa042c5835a0d043a2823f1f7506b616287af035a11f403480db04ea09e42038c8288fb0b140d6847d009e50d4023857309f217b43b58bb717662ebc99b8b7d093a226c07b887d22b636f49e18b9323ee28fa2f6c2c5035a013c0238573286a11f42f6832f009e011c2b984f90cde1d5c38d8c368bdb13e4464887d22b6155c5db8bcf17824cfc24e966320162eac07b91f71ac9155e469918b119221f499b8bcd177e151e33c8627270113e627c8bcf0aee2f0227cc58d0af62ef226dc75b28161a0223ec1ad009e01042d190d6835b0b140d685a30c4248e2162c9010f6d06b62a3866f035a1cc40738c36845b06dc34041ad8a8e097c116866f0f4648ec0d68b4d0286056406f83b9045d08b62a3822d286a097c36987250f3e291c4a88613058a194429184f90a3a0ee423e8025129604242f681690c6e0a44a52899688fb097c52386d30e4a254430982c509f213d428e85230ca227c42818dd30d66244c4f0855708fa0d5452792d288fb1b643288a4704be286423e91cd09b60cac31b874502961f0406d86ab20e11f0631b8a570452052c2348eda8d73036c6b283c515d111f61b592a908fa05746e381fb0d720cd43b5d42100d2341a35cd2c10d8a213c23f8d39006a3a6223ec63702961d141958dc720ee3d9c732847d20d518de2238958858b19bc33a82c50caa081410180248c27179c2dd89e2858b27c41b587250cde19d408493f9010e0e442f682c50caa34dc4cb95d4858b021c02980150026047c10382c506d21d743098e830656) (ReplayFast.packedGroup 6 0xb741668eca81df03bc036801f13be04a46a6822b07c20bf43da845f171e1b2c1bc85350a5e118455e872b17b602b418b90af08c60e540f284e70a5625ca231d4eb16d6376222fc01f00da0bf41bc852f12e614d401e804526361ec4b8a852a87c308ac03680ef003e0bf409489df1a9a21c45c7822b01de1b2c34a801f16d65252115c01f00da03bc17e83170252277c6a6845f08ca08ac56186530f3e0c4ca7583e1071e243a22fc12913290c4e18b87bb0eaa5a5c3cf915284570e544874129825208ac1ca424b803e1192115c01f05fa045402284350f6201b4077801f05fa092cb9e4129822a007c077806d062603bc094822a862f1e8429b973c86270bf450d81a5049714d47df422b822a1ed403687b12e7a326cb0080fb095e1b64b9187c28253045400f82fd01eb0dac702914f016d03be17f801f8682007a050cb4b15f101862b18565007712a43a0401f81de19cc3da803b00c2117c231806d06f22c0c27a801f015e2a3454b9103142a2bdc05094ed02524c546d5852d0bd617c432a848d07ce0e3406bc7b1153d028654b822b273214b406b401f80da00ec581806108c6092c05594ed15ee02840788dab183a007c0348593072a299a00fc06d08c6018401d824b01562bdc6d5801f0f6a0e5407a401f807601b41bc80a10a6e2c0c12594ed01de19cc231801f237246ec10385ef0bea4a843aa424b88c601b4030803b01de0de499184f501e2158caed86e90a1d02860368061014103be3d880ee835f1e5c07540ef81de1ed401d806108c601b4991806d015e440c206804924ee16bc2958c0a81df1ed401d806108be118c193806d0e365124a5e88c30a5e14d429b8a8f01de253411a88eb273206bc2f785ff007a01149d284e5072a155c12540ef817e0c4c03680ef18390c4e1898fbf095d0c4e5698c270f72349201dc7b500760c5c189806d00c2118c29f81c3288618dc86987448c6f070c33788971b4e2c0229fc03b062601b40308463162214fcb4f809f269a0a3c38082aa8a7f0c4c01d831700c2118c03681c30e1a077439a800b0da2465c18f8435183d00ee036806108c600ec0e140f581ea2e32295c52b0b26164468c452b95821634569403b86261c34036853f0f422aac58883170a6214ac2319443149e140c0308703135618dc0778c1b1f1a3f8c203803a8c6f01842318b5100d9155e25780ef0aae1d5a29fc313288601b43868a4f062e1ec455588170b5e19cc29f864b02e24c542b0c5eb24e514fe189870d00da293c3d888170b5e1cd40ee80b9062e34dc2e785f3254114f698f88ae862f0c4c036973d0f3e1e84030846300da070c5638a4f03ba510c38180b917f50c4e036806108c6131a115ca4f13ca28f450a822a81af293c1318a1d016a353c29e90bd001217fc2b080d680c3118c22f8061062e0a44036853f05ae3e5c03683131b7d14fe2318061062e3ea40364319898218dc84343178522018422f846300da1ec40d68f991f560c4c7ee42bd85aa3aaa077cc29124a15fc5e74061868201b415e8a2108c6117c03080ef28260a4418b82e71d4601b4231845f05220184a0980ef057a288418b82e70a7e0c6474643179f2e14fc18c8f18857b01b4231806101de504c7f882e71d6901861a0806d108a01842db866b06e20c5c15e850686e3293c4278868857b16dc036829f04f209ec15e8a1f06e10af615e83998c2e2fba1b8c31707a201b4527829104be117c23181dd142a305489c8655004a0f9c029853f1d6a271c17383991f2e3fb47f9926f10560dc229fcfdb05ce3aaa29ed0bd147a0ee21dbc31716010186231829d053e018415fd30f0d4501864c8806d08c6117c422829d053e0a440308895057e4fec29e83b70a7d14f615f801b15ea1a9c148853d06d1018618f806d08c6211414e8a4f00c2213c0d28a830a8219bc7a58a0f162e0b9ca60406180da097c22f827900c20e2c9fd93f911fe2932030c45f00da245c13d831f132201842318845053a0a7c527825f0f6244bc4e58a2507d230ac2928a0f05ce3fc2615cd370bf21e22512c45f08c614fc03649cb80da117c23183e70a7d26463d8806d08c6117c4228a1f01720c7c51e800b144a2884030829d225e1d1498f85950506125c48b8b4d1af2283c1738fdb1e3238f4090899080c301b4422829d053e0184337866b225e0f6c36a804f092e188493e453f93963ad2030ca4f0e8614fc541870d225e077418b879f017210bc9188d370be2018229ec53d11dd30a64928a76983f59641708a0e983b3e941678f8698373e241708eb0982b3f3c1738ea898173e1c1718fe6975717d42f885bd175501be2f585ef00dd301e60382d705c63fe2603d049059e406a5ffceff05aa41225fdd4971a3e2f9e20f8d9e971f0de45ed8537015a42bc5c4c79f0ea92e166b182e11b750f8e52783e30a0d2e0e76182db1dc91cee38686d30e752dfe1668ee08a0f293c52d8507057d2cfe1188b8294070c7c640490f83de243c16e82db059a3dec9b18ea4921f3e6c16a82cf1d4e4d8c7be48ed85b63fda438c03d008a07aa427c1dd0016592a011c1f900464df23e1cb57279a2dfa3e0c45320bd1d6e210845b10ae21748ad918b26ce450a2b7c0af17d5157e1e291648a8f047c1bc44518e1a5a5a1f6c4f10ade108c0818b3f043655c42f0854a8463036c1188b5707da))) (q (ReplayFast.packedGroup 6 0x352410b8405225e01b43d08b008593351c16e8d90842f085c7dc82dd1d65085e17389d082ff0e2cad340f5a62249341a640a1887e05fc01380f5008e0994056802500da17540fb8467173a14dca5c852f0a6a4d8c05f801f063e2c0c56587b5022a110405e820d07be119409f82c908be028494a9705100244548ad82170b6a2ff210bc1b1042e10dc0818cc288bf0c7c25790b91136445422f853924e22d6229cc31f2172226c88a90b70f6227f222fcad5216e2b6a220c17f069e324c106443f804e01b423380f5289214dc369801f0f6206b429c832b08bd0b2616482cd1e5a3c942e18f0e85933c7c79185c31e1908de28f8527106e48c44ca8d3c81eb1ec4046c027046e03d41c58467011a580473f834c811b009c07a801f00da08dc02784670a4e14c41c582650bda281c89787091aa625344ac817f06d2082c47f804f169e58041a6808d0e021cba094c1290f8508de07a80270716119c11b801f00da0c7c160d12f03f508de335874881eb119c013806d148e5d4c5218a83003e18dc427806c804f009c233801f00da03d42db866b058211841648675047e08dc17e853529720114561918d098a194c953423785820b24230802708ce03d4335806d0baa10fc8c685ef046d0b2607a802701de0b2421fc06d0baa119c33585b7003e14d428f8db30caa0fa446142c981de01b434280f5004e119c335918d0bd201b4077870d0b6e10ba11bca85046d03d616487b5004e007c03687b1140e1a0c160843f01de0bf411f80f5157a55cc1ca8917193510fe3d8806d004e2c44233870d0baa1d94555843f0a461a6c66d443f88ce007c03687031b66173c87d86a68583009c3d8806d140e007c232843f01de1c34160443f887e110458f42c188ca0f741608b1e8d07009c16487b50f62267c00f84670a6e01b43aa82fc85931ed40138467003e01b416487a10a6e19ac17e870d15562dac5038b1f07ba11944cf81e5055d0b2600f806d05920bf4341868587d2296a341c0270592007c17e870d00da36cc381842e8593009ca2484670a5e14d4164801f00da353407789df0d0650148a9879f0f390b2608a801f00da19042ea80ef05fa08ec16445d58ca6191c326864107ce2ab2013c01f05fe0c14057806d0baa1ecc4ee866f08ae0de405b8395004d175600f82ff10120f741f383e9060a02bc0368b711a8217540228af708ae045421a866b16ed175600f806d16e2350418286850c7a22cc2ea87b5133f02dc1ca8a9e8d0b0e5405b806d003e40542328b711a820c1432a86570d0a2cdc64d899f022a08ec31283790872466c257499f99362c5c307867d1136456c4cf84af00d25804013824e966f03ec64d4809803e202257ccd6d012a46d2374c041148d1b6e46286e925210876339821c8a17142428592bb21111aee35d86da95eb183c8d74ae78be216ec5a14959906e2562569c06928412b063d891d0957310942188cd4857f026415f462b81ce0c121afc5930c5624f45d08339083a33ec2ec860f0c0e183456e8ba9174606ec55c835f10ad2ae649e8ba108b60f04a018b3e8c572d6c1e4d6310c560f2249ec7b1175913e65af8c75177613e4103893c956f2b7c0348b38840308040ff8c68840308045ae477983361de2559c0992719224e02386cf05051b060dd9594877b1dfc1de4035806a1b04288889290ef055c43b46db897e1b6a43dc7bb2d2d182606586630c124d84239887a954b40ec72884bf20792a6e19b833513310f0e1bf83c283b3432c0ec4a9784be098c17f4a7d8a5e5cf2536cab305be0b6c80d46d98db23b7a46cc61711b255d4aa8830293332b4c53f8a9713322a94548941715821eda4ccc99914fa29b45f08a9a954b2b9c54b8ab714da19744cc8a7d26122a941298ad314fe2ae41b5943510822a0c6d04ae794da266453e8a97156e4a1c5284ad394da2a5c55b80691a5629f2560ca510f5e2adc4cc8ac083eb10ec0fa4a978f5e2ae23a9c7530f55266654b899914d92b06b028a7c952f1ebc5aa4a8fa5aa113a40bc7af190911a623488169243010449048b5939222d2532c79714c922e63298aac916b29b40668bb08b13162409d87e91142481a3ecc11f13c91b6e36d86f5097e22d445c88630fb259340668bd894c302bc0794a2982b60de2381c70305ba0b846d747078e0e2f422a8c87f0aa11c1e389870705fd25be4b780db1451296644d8ad094a3298452880db0f622962533c1bf26260d3c5b682931949270e3bf81bf0c4a196430390b9113a439c4e185c6947b02240124a2582ae474250ec0db16be44f45e04a1b863e334a4f2c01f23a1272e2f885e70b4654224e3c9c71ac60b7c6aa49c785ba0b9c6f749958be623724c8c2510b4e09324a6c00305aa0b346aa4925863e2cdc06d8ae6922f03ec1b248eb84622c3a434c2cf1a951ee64348ff705c21ee2461c89500d921a616a87b89057161c2c98a7088d30b749604129825211a240bd2c1059a3b323fecb7f1da11f0e0948eda8f733b2c1678ebc8eab4fec0ee47039aaa0b6c6a546a78d4e0b7417090068db30b8480146a7970601b234fc00b03b918de0fd831e8bd705fc0bc83908b7323fc059890b170208322abd73b1d5d14fe2dc82d5059e3b0a29ccddb059a37d2254c7fd0ac9118e00182cd1bd1117e3aa83d91be50f86523853884571a7c34a83988253) (q (ReplayFast.packedGroup 6 0x35e04a838b003e028409a830107ce09e413d825f00da0c7c25a9311092e237438085f912a2149438985fa812b007c3d880d7012a1a34036409581ae025418f87b100da0b041c092b285830b0403640d7812a035a160ca8314860b0204ac33f061a03e402b83010f6202541f443fb8d1a326a1f4c06d150630ba04ac13507d201b4541804b15fa05ec4fc86990d9e45d404a8115280a079c85595ed01f6554c39492f32d0a14ac3c1433f80da03e409a91e90c2e0cfa186c06d1506119c5218f2080b310e4257805885670acc2328e6285670b5c16f8e4c847f11ec73141c5883e06a60d482e716f506a683782dd1dfd068e17382dd20c104d63d881a301f62f5c3d8813483471ec402b813517ae2e7c49e9563245a2da447b823f0476462c53c90b515d503e62308056819303e403080c901420e3a064c0c901f3018453d8017056603e40d185730a7d068e00b82b3035103e600b82b305fa47440308395009a005c15981c5061a068c3cf88370a4e147c491866f07f63dfc4a4817712c60094499820501f10fee00b853f0567248c0d18535286a0184395872512a20acc351957307290ad60ab8c1c8567005c03081a3056614d4a1a852f0f5e1e7c186866f0f0e0e54ab98045056a2bdc0128877159626dc4b942b58e561c9406f861315890ace392872b12a214d4a1a852f0f3e0c3433796090dee0e543599573008a16ec8578944840716f41018312851733d40348bae838709440e1426781b601a468141d5a5860aaa0d1c2ff0606005c51281a28393188437b915082ef13d4b0640f9869211243dc40618f5e03e400b817705fa0184089ce0302c6070a030c17706061e7c3928017038a03e4089800f0ad602dc0e484f51efe15cc62e804d121601820e4c0170a7e05de3d8801702ee1e5c5b74177a3fe03e40728113002e1cac3cf8535039235344ef831302ee025405b41c98f62148c297879f01f2044c00780170cde055c200840707f62edc0e48bb30af630720e4c0e527fa17c44b140f982261ec400b866f03921e7c07c81d515364b747a641d58e920bf20e4c2ff01f31ec407c41a9a3a20bf2089c7b1002e044c8e881a8838b000c16a88688353044c3d787b1002e0bf417f852f12e608c464185931521044e3d787b1002e044c17e82ff0a5e25cc1188c830b1a15ec8028c7b18fe04fc8694113802e06a40a0815726461ec400b852f022630720d4c7b1002e070c0a581630226380a064c0c9002d068e991801682ef13240bc837282270754118858d0af6582c63d40f9a3a2005e00b839504b6005c398830301f2039c03687af04a636ac1188a91081e2fb48fd8c8281f3005c03687af016e02a2035c4ad0c0601ac377403f870a0df480740178e620c0c01f8017001e26cc07481a91411005e504825b0f2a1e4c00b89232802244c5b540178e6228243c98795022600fc18180e9034605dc2458017124626ca00bc675002e07145a980f8822700fc398830301d2039c03687af04a6248c4d98a0904b619ac32586450c9e1e540d48267034605dc24580f90a5212b45a381c926de158c0894267837a18948638267280106a63ca86450352453430c87ef037a2d4c463417781d23efc0d1403f8f5e00fa089c44906921d147ee40a9967e08c40348c82807f05e428187310606039c070801502f64b4c054806d1a4e00fc12a81930d622f7c59f403f82f6349c0bc80210b7a19d427b92d302ee0054398830301d2038407382ff00da19bc602939727420acc22384f5122600fc1458297121a431c46c8434815301b412981130896240c3028fa11f063f6c78a870501520ad21dbc05b0da618dc1db83708dd751d451e45598dd6461c2ac83028ffb036c5e047d3949e0e4a3e5c5ef0f651f0e06d8bba8f6712cc98889370f951e760aa943f06091d9606d8a788eab1ebc53c408d811a015c23091e88db31b6416d82dd1d7d1d266a689df15851cd611f80568d4f19b49188d371a620cfc6a646a19ffe0b3447646838282054c0374329948a27fc376413580da04d419444df9afe137c341456f808e0a0c34b856f121d1a6e129811a85c72e1417182e71a951a362038bd6834320dcad54095834202540d4468584a202f412a46839a5e2ee2335c6a10d32231c504435386a60e3a01fc961007e0aaa283c70d155623ba104c01b149e141c50a82090ca918de38687348bd308c440b453f8e8a14fa2eacbff05ce0b5c767453991c6009229bc3490853295c06d806908522d8200cc0191cf6423c25f90928033006473c84c12121006625d801887c70f8c03644c585ba388223dc2df05ce3862220c2d7205d0f7e22083de88cb0b3472c445f81561314084802487bf0f7c83d444185be0b3482643df85ae40d21cdd02f05aa3b7a143c7fd05ba4b2a03ec0470da62e3a02bc01f00fa015c1ef80af15761c4c7dd407d87be015ca2483df00ae02bc0368abb0e260b7c7f84057803e01b40f784670a060f7c29785350142401422082cd1f4a3e8c2328e33026612ec02b8f91052a117a02bc02f00ae0e6c03e87d30faa1fc443182870d1a11ea232c2a108bf1d447d34441803e01b41ef844105263e4c22f813d1e25117e00f83151f351106036801f03de110414a921f125511061568c251f750f7e00f806d07be10fe21f82dd05aa3e6a21fd7371d4d0f7e036801f0592) (ReplayFast.packedGroup 6 0x27c45df930b2aba31d432c86070b2635a40d58b950ee2172410c424983da0c9412491b0864b007c0db81cf03da036c5d18b3f15c235ac1a1424983da06dc12a80db07822e8c5708b951ad610643128c4b04922efa0dbc1cf0f5e007c1b281ed01b62cfc0e781b707c619b4a1a918321960134628840104b506de00f81b703da036c1868365167e095489381bb172a0f0409a8c4f14dd06de00f81ed01b60c341b28b3f039e1e5c12a8ae1036e0f1c1928b5f224e2e543bb84210eb60dd419c858709f10c960f683c7061a073c06d8427064a408c90e8bbe86cb007c0f680db07ce2b841f48b5f06ca581418643e9839e1ebc0f680db04aa449c5ca81cf061a201c3e78bbe87cf007c0f680db12be073c12a91d9177e0f9c8938851172a104c3bb8365061a181c32c89f113d631d21f3c1cf23b21ebc1f1c01f03da036c50e8bbe86a7007c223435188b6268c775428d86a6091212ac365003e07b406d828d17460c3412a8b5f04a228744bd8bbf113626c45688b3f1776100412d81ce84ab007c0f680db051a2e8c1868255047231d44828135049e0d445ca8cbb078219641188bc3100e2efa1a8c01f03da036c4af9159150e2cfc1c08bbe84ab007c0f680db051a2e8c197830d15c2095451c8b9523ee043410c428d83da0a3406d835117850a361b2801f03da036c570825104aa07b4186828d0c1e036c1fb8bc307c62e546b4865b14962eea1f1c1ed01b60c3410c8abf177648cc568438d84e6292448f8a7b1232113c182436583da036c3d78bc286a3007c3c88351047a091c5af896918e90d460f680db061a0a348ec8d11177d0a360f683d10fed07b600f8cf70f5e007c0f68b5f061a2ebc3db9229199a1e5c00f830d03da2d7c5d79229199a1974509928712f62cc444d867f217215ac35586a501de33cc27a855b051a3dfc47f4343a3b22efa1a0c42506850c3600f87fd19e90b064bd95228433036c1278bc104320b0444d421981b62f040768bc301b608645d19337177e257c33a824f0f2224745dd84790fed086699b8bbf0b6e19fc1168bc30cae1ab4312879704310b0606d915b1e624cfc07b91f717450a2ea808625037e30fa127c01f1779092e00f82548493164c415919714dd07f63cb9183286a0134336877f119a26042be86f903f9090e3cb83f2847700f402083048423007c5a08bb883db007c14541e3803e04fc5e487de839f007c5da41cba7be0c0209ac339084a116c775885d0c52366a08ac01f176201a443240fb837a219a07cc949109214f40bb850f2bb503be00f95ad0b0e16343e140ed803e26da075c2232615028600f80a081af007c129843e8143094421f4095803e2cf2036c01f0889015e843908d0a221422013c58107124a7200fc0f90f6a04d4013801f01ae0fac3d8912f0f6a009c00f813501ae47a49e280570a821b545a789430619016678482df1dcd015e02b8467003e01643da8027012a31840368341026a07b406b83eb0496150c156815f1619015e3da8027003e119c06b813507d644d4125401f804e016400f8a8b28920d0402b81590bf6009c036801f015e2fac34b8a73008e2a2ca08805900ae056409f87b10f6a04d4527856503da02f405f81150e0202844bf84af01da060c32e8059022a03ac07788a3039e19fa077c65d1136227443e8803042218cc6109381183103aea2b89a70c1e073a050c45d00b1007e3d880a1004e0164036801f00ae0564075889314e64c7c2fd40eb803e028403680f909421ed409a93b907d603ac0138059022a45f41c580ef2b6208ec257897e81df1ed409a80f907d60d5c1aa93b900b2015c0ac801f04be26143a285fb0d9e1e1c48989430e3102863da81350142072a013c7b5004d02366a282e11af9009e075808d004e0e3a075c73500b1023604680271c09023602c811501d602340778b5717d22aa457640ef80b20454b028b0b17c22b62046c08d00d903ae03680fb011b1ec41fd40598f6a007c02c87b1026a03ac04680f9004e0faa046c06d16221c34a248aab0e0636cc04683e3004e03bca4a405981d6007c17f8305015e01b402b8135160610346318059087a4efc0138a4c81df53142834059826a5014077862501d601b41bc80af081a2bdc5ed81f1091a06fca2480f900da4054013838d06e60162077c0eb01dd072e07c83ea81d703e407541af84be06b43a28e8306a21aca075c0eb0f6a04d2075c1af03da09ec0f1804700ae097c0368907108a2c0c55e837901d60fac3258645118a02841278057003e092412186890d0e072c0bb86e10e8a17ea127c06d03c606bc02b8047120e09ec12f80eb0f321e6c02b82c1049e0cfe489831f92a21a8a160d2c50bde250a11dc437199506be0f1804704be01b43da8a730d32211455e83eb035e0d9407d83fa83c71ed409a80d707d60c3438a806d0f62025400f85ed04f6097c4a88799122607b411d8057049e189412585430db6078c156423b80ae01b4121823b026a035c9df83eb16f2015c1218135061a1e6404a827b04be4b142f7860105821c3c3c442c180ae090c125813501ae0fac04a827b00da1ec431b424b803e0b04125430d803e092c06b813507d601b41f7820b143e077416041c58b5a071206bc0950716007c02b80a1060209ec06b89e90c2e2fbc38982c180da0b044fb82df1e0d0b0617382dd20f1))))) (q (q (q (ReplayFast.packedGroup 6 0x43d24ded3cb114126de4e08df2936b42141bb907e9367419425f906c857b0af47d043d9915e03241ec4989815e26224d1c04f0daa0a7ca0487a30f2a109c5f7499f82c6131a4cdc20508fb450423e494984be059c07a894901d91a4e012806f0d252616325864513091a9e2f885bb0dfe13aa274d73d158e231c353445f89d203e218bc43d06ad080e18b820308be05b42978a7d159203cc3cf957911f9209e41388650ae2181630280db179d1efea2480c886af1acc1c883570f7d266632187a707c1264648c84609317231c8ff498994ca13e23e9ca210fa5261e2dc82828e1318fc38488c7165d26163298b8893031e84381497f8cde25de53287a292df1e5c27c496b8496085a091c16b024607a24b4c94903d105960b2812703d11146365845092c306ec47e495f8d2203cc18b973d122335344ef879f215d21b6436906891fb30144f348c382a6051c0b0815d018a070c5a88a4f135603b207ac73d01e920de78a81211d55205e3258a3a900312fc07c470385fa36cc3818b008eab1e2c504462f860a532c17e4445858e0c0a1dfc4a301f107a60f48910846b0ea411a41e981b61d54222891101b629dc0f4881712f644f444d8a7f15a2257a0f4c91101b620dc0f4823122b229a453b880727fe29fa0f4c837040e1e5c48880db14ee23f40f481bb0c5e29a43bf91f708860efc1f88a89291e2a1c21288c3210518be488877708420f0448880db100218ba0f4c8371222036c53b8a510496183c8938a69100207a241bc911106e25844b1c3f50461258641b891101b629dc4b08a7f0f22106c4de90b892c325843d3891101b629dc8ec866d14a2183c4b18a710cb635a453481c70efe33844659435099e2c1a4b1c91112c21e9c06d88fd232e03e44b1889b22b648b423c8a6892c7244406d8f3314ed258648880db14ee205c9848dfb1ad6196c44d8a7f12bf29c48cb8f3301f1256e30d80f891870e0453f46b58af625da355c8c30d76164c35543198632422a33ec67d01b62d8a140c44f060a0c0414086b48b032b8c06d85808a1707d442840578a16015a4acc2ff02a60c0a00fc01f168110a600f842889c3007c2704945803e28620e1c01f038514de00f85368d37007c34d4685803e1a12054c01f01511a9e00f86a69287007c55c45e9803e17a2100c01f040124f600f8c168d83007c3604933803e51ca495c01f1369246600f8ab68faf007c3eb4917803e2642475c01f11d522d600f88b49223007c4cc490f803e25ba2e6c01f0b99242e00f8b60920f007c59f48ed803e2c4a471c01f16dd1dae00f876a8c4f007c3134733803e1cca46cc01f16cd11b600f846c8d63007c35848c3803e266a413c01f104d103e00f840e858b007c16248b3803e26fa352c01f0d49224e00f8b1c90ef007c4b54865803e2192282c01f0a0921ae00f886a90d3007c6b24867803e330242ec01f1941214600f8c12909f007c5a44845803e3ba241bc01f14d5205e00f8a629013007c5004801803e29523fec01f147d1fde00f8a5e8fdf007c4e647df803e272226fc01f09bd1f0e00f8d508597007c16543e5803e0f923dcc01f1a5903fe00f80fe8f6f007cae447b5803e350a3d8c01f28951e9e00f8d3084a7007c129479b803e28aa3ccc01f144d1e0e00f898a8ee3007c4c34765803e256a3adc01f13111d2600f8a2284a3007c128424d803e093239ac01f19651c6600f89da8e1f007c4eb46ef803e31f236dc01f19551aee00f8cfc8d57007c558468d803e2eca343c01f18fd1a0600f8b348cfb007c6064629803e32b2302c01f1a05180600f8cae8bf7007c68345f9803e34122f6c01f1a15178600f8d088bbf007c67f4581803e2cca2bec01f167515d600f8b388ae7007c58d456f803e2e822afc01f1939156e00f8cce8ab3007c5924551803e27ca2a5c01f176d150e00f8b928a83007c5d8453f803e2b7a295c01f1771143e00f8c848a13007c6414507803e2c3a27cc01f0f6d112e00f844a89ef007c5ae44af803e3042256c01f17ed119e00f8c0088cb007c5f64461803e2bca226c01f0899117600f8cd688930d5c1f94447938a12fc2344445803e1d944cc443d82f255ca21cc01f04a2046a20fc01f1506107c6988836884f1884b5f441f8b6e26541a644199d663e5c71e8fe10d763fb2206c11b0ade085a10cc01f022a086407c43fb803e1e9a1f4c01f24c1026e04d80f887cf007c59d8d091b2a34121f1c4e701f10d2600f8349089212821bac01f174e036c6684365813e03e21a1d3610712449210dc423020615ec9f0821b122255c42f086330a950c962ba8c5483eb07d431a82c2861b18342ba8bf328461a0210ac1f90cba4f8410a85db0bc24a9433d42c3820607d478d89d30c6220442ef855084fb0b0c9e74267840e110c8bd42558cce5b92127c4010461092613982ae845b007c5a28b2a8433297c2398ad283db007c1338bb2839f09f418241b7a34a15620d5c55f2165067e07b8010832f09cc18140f9839e03e43d7830c81f303e40f681b70fed03e60f681b701b62e8c91981ed0356036c0db8ba30432093c4af81cf0c1e073411690b90cfa42d42b580ef177e195c5379601032e2afc0cf80f9130908662bd933f22be42ca0d5c01f03da06dc06d824915c22d7c3fb801f03da19dc31280db036e2e8c20d879112be073c12a91d92da2) (q (ReplayFast.packedGroup 6 0x7e403182c310b9018e10980070b42095401194310499008e00385a104aa187425b885d2b96434c09f8145276a487c92d40078022036c487806310ba07dc2f2859f10a2008c22e80070cce13d4a1d857d08764df403988150bc223e4402840280e7061c330937d019e203405f89ec800f018c42e81f70bca214407c801101b6177c11e857d048e4df440690e7000e5d3c2f0400780c621740fb85e510a2004406d823d0afa091c9be881511f2203c3fd880d10f203e430881b10bbe20240fc879b0f3219943d690550b6a18c43c7878d0eea1cd423a87d11196143c49d8185225a0db4067807700e605d40618006848f018c42e81f70bca10ec428423d80c621740fb859f00220e8406d85df108a091c07c85831fd2091c98f84911fbd008e031885d03ee1794428859f01f2004406d83d1086608f42ef8583004615f41d088450896423c84b931f0921008e06d85df08661e4401183fd0856178428787350cca232a11ec06310ba07dc2f288510f22004406d943b0f5a15f20fbc1e901f207dc00880db22b648bc22e85b50e6a164430e897b10a249148fb857d01ee4d5c3f688d5083507de0f4833101f21644031885d0022036c3f288c90eae1c6c0fb823d027601c403c8c5f0af908f606d80bf0196496c2ef41f78022036c428945b0582177c05f925a80c703e4338801101b615142bb81f70bc216dc11e81e9020215e4b31887f0fca23d42da87350efe11dc03c857d00c60a2c42884130c5908f600880db096e177c95c85dd10fe117447a85b50e6a5b04b99857d115621420fbc5450022036c2df81f703d208f425b85df0ada1fbc44483e6896f2404285423d83ee07a42df85450e8a15dc00880db0a1e062cb8985df0b4a50ec0d28f7683ef004430e80db096e15e4378887f11ea16d44778734833f528c42e4011802214ac0cf81f703d208f45cf863510a2449c1978745175a3eec1fb80c48c6b067c0fa885c847b14ac0cf885d219223e442f88f7102607dc0f4832f28be3c2c428934315d507de0cf885d002214ac42d885103ee2e7c21088232eb62bac3f281bb218e01c423b41f7833e2174295885b10a215fc0089127175a4cfc47a887f0e8a15e4a5989051fd203e45e585a117ad067e27c852b065e067c0f480110bca167c428825512f62f2c46491bf03ee03e42c18fb483ef46fc06280f90b0651f20cfc19f17ae07dc5cf833b047a21420fbc1f7119218d20fbc01122b625ec91781f68c6b004430e94631796162c20dcc0f25c508f6295833900220e5c3fc85b515d623d40dd861f0f6e1fa4a3180f71796162c47241f790a2449c5d6419f8cee13e2008c52b002207dc5cf819f10a208e411e81e917ae241442e85b519f632ec2c988f50c1a195c32d87e9119e1ffa0cfc1f7173e00440cf8247067607a20cfc1f704262e7c5eb8253259a067a1a0c24703d107de008834103d208e4428824717ae07dc1a7c3bb01f10d0600881f70a5613e407c8591067208f4428918511921d64196c6f116d507de29581f710a2004419681e904a6216ca18885c865b1dfc0fb8851002206fc295890f048e2f5c1968bd5228e528c5e583ed10b90cb6008824717ae07dc428913d0a5507de3bf8011047a2f5c11c81e90c4606fc2958425120a217425196e329464a440fb8bd504ce42e45d6889b22b65c9a0fbc907002208f45eb823903d214ac2db834117a9067e44d90b915a23ccc5ea8bcb075a03e2008c011173e2bac295832f0ff214aa008c19f03ee0044575824103d214ac196852b084a47dc07b82070886071c8a48907078e116c77588570f1620b482183f083ef00445758251049647dc086885d01ee1ad45eb401189f22eb4575852b121e106c1978011245e214404a84df11ea09040e3861d0efe1fa441888cf03d24a8413989fb10ba07dc07c870124aa528c9a294870b7a434c04b89a083ef164403c93570eae04ec07b871b017e0c0c34493df1355067e428801195d614ac0088bad110e205447c922e802314ac2118213049a0944575890f065e23141e389070c3a1dfc1a7873f03ea21742cf80112482204440a883111f21ea43c58af1071e09e41f982b1161a067c1904011869e1dfc950821303ee18d48eb88f7102657e407b801115e22c343d886fd0c9e2ca2462d1b10a551d469b58fd68bf3180c92a8a0a8adb17e42b685de834f05ec0d3878911de4d7a0d3c617034d1b8e5808945089604a2350c94508961a822b3c62301f1112612288c50891141e17f84f912e61acc413428d8a0e241c0c38a0284c31b9413082fd060a1c34365828c8a731b8c36f8566895b2d6406d84ac8a43264422bc0db15a90c3eb688625111a009214dc305008a039c9eb815505fe02bc5f184571fce3c5c7da874d1fca0a6c187445785fe0c14057804501ce2f8c0718a970f4e14847dc8da30ea2115c7f645218f4e1d2c3a78d911f6e115e3c2878714f614e2187c30f1f290116182804505fe02bc02480f316e21e9c22b80950a661484963838e808b011422b84f8808b276c8db830513ae0e54022843493b70bfc18280af15ee0e524ebc24702351a6e103869a88af0bfc18280af14ca47fc22b8394939b400416f89cc93a317c44ca9318939b400416d901885af130425c8e8105ae394a00cc01907c527266ae82e108d5270680980f88dd7024c37549bf8cb2) (ReplayFast.packedGroup 6 0x98c06440d5849e035420386870af6142206ac68d0af6152a067c2c50af60dd41ff83f70d19033637f86fb0b762432022c04513de0164022c7af237e209a011c63d0cde19a4011856b019a01144138029256a128c0a39702808b1e84336866f008a4c4401180d5028a03bc07c81530972033a0a9c87305ba2752077c66f0046011433693110f420354077809d019905163d0866f00460114336931101aa03bc066941102a207ba077c56b09ce03e4077941105ae01fa06ac66f004619a406a802881df033c25d823f08f61312067c0cf05ba0b9c83440d5808a0a84336866f2622008c2b590d6819b1e84336866f008a008c33481e9019a03e438081e9019a03e41bc856b262203444b5809f09cd034614e829f09cd03362c7858510c902062b588af0aca209a022c7a1004619a4337804500b307a4355858b01b620ac432404580b2008c334866f0c7a01141828a9705fe2b5c564813f02a202bc0128b910092273425d80f9256a209a02cc0590f42046a02cc7a1004619a4337863d13ca01162b5882700520e4c95a85c502821ce2014c0f901de160c4324023804602fc02287a100520c144cf89e480530114014805900c7058c4f2405980520a7c01487a100460a74173866d0cde02fc988829108310156269822e805319b4337931100461e840228669005201640af80bf042d00a601180bf0f4219b4337931100aa00a410b405585ba0b9c83d9069017e0c0425a8f65041e05cca10905107ee2ea495983dd08a6068a014c63f0c8219bc3368669004601143d080bf00c6047c98882e705ba41a411f802901b6034408a8865146e094430381cd0102136a014c023017e19a43d082dd05ce41ec336817f20a2011431f86410cde018c0a68f29014a08fc02a811f262241a43628657019a2f4ca128028819b047c362802305ce0b74334866f0b82033423980298ec20ddc01487d511221da2066c86501aa12fc26d4063817e0b7411f82e7262207a43ef88b52e7e0334090840107ee12d45c38ba51f723ca41658d7880b302fc3ef973f096a23b410b40458f42008c05f81a909560a74336866f004602fc2559311000a0b9c84c804509ce200484f4045804602fc255829f0351008e334866d0cde1904022802306f2018c08a81450f42017c0a996bd00b217bc2ff872109ca086484c41458cde0de40ac8a290f4219bc0a24175a82207ba031c7a10cde008c1bc817500be055c031418582ae00aa0bac7a10cde0de43348159145207bc514837902b25044057843910e203ca0a2c1ef021f504408d405f94da5044405405986f2056c988804914c2301a011c0591582016419380450cd219b43378023284215042a593370e4226f2011c059064e017c334866d0cde21ac3908a370cda19bc32b8607021e1e840c18023141e4c442634059808a19a4336866f0f420c149888059019e0cac771886b0e4204543998541146e170ca2b410f80d24cdc4d390e3113a1ccc31988790a31033e76e82df1df5030e2039420808b19bc02283790cd2030c0f483330f4225ac77183011dbe195c31e863b038a16c443586232a5a3a9c07b8253292e06ec3898c890aa9030e02289e480ef3be470f8efd00bb139c40040458cde0174022815702b61e84031cc0b282200aa022c05d0f42036c02283350cde5044031807388824c5a022c0450802241a031c15903dd0176334866f066a0174435805f80e61e8477181631dfd0176336866f00be018c51b805d0e4201ce3d08eb280bf036c336866f0c8201cc03b96c901ee043402f8a3716fa2f1202fc33501b61c8402f90251799017e02f933680ef036c03983350cde19047578ea70f42053c7598233045e1c8420981c70b0206ac5cb4063a66e226c337806312f61cca039c05d266e227c3fd86070046060c336866f04720694031858103ae2e5c13683f717490176334866d0046060c02e8bd3284219bc0318a3680bb036c2fd806928ae2d92011c6690cda008c02e807301b601a42fd40738cda19bc0118a370cd22f4ca1080638cae018a02ec66d0cde008c51b86690cae094402e8bd32842018e33f805f9142233ca99405d8cda2d94334865701b617ec33f889b07fe286c2038a030cda299c96686008047008c0b18f031d361e842e184ab13463be2011c66d0cde1e841829311096900460378be50f11001e00880db000e17b41088851069e004406d80070bda084442885010022036c00385ed04222144943857d00461cd40df877f03f2176430389d3033e1782011c01101b6001c1088be110a1001e00880db0046177c02e885d000e348c0f4400780ba21743a2801101b6008c2ef8571000e169c7f481f50482214202ec0070b36128c00880db0046177c02e90d1072618f4a1c9703028a4f5c7c781e880bb001c2cd80230c3a243c98f805d1036433431e86490c9e194427d82e50e825b8c37b915100be3f4c473831b197a234401284df089a05f41f7405da63e004406d80070b36128c01185df0c3a19c448780631fa6521c2db86650e7a09f40a2805d03d24fdca2d82e510a2043c4b840638e02001a011c0070c3a19c448786670b42095403188510046572c869931f0442089417285f90b7a268424288e9243e491a011c02303d2001c2d086670c3a21742bf833102021d14b318f370e022184464811727421f743ab40638022))) (q (ReplayFast.packedGroup 6 0x13a206ac06f0076035207fd36311ae1bfa06ac79f02861b2c03780110046035412f804726c6265407f86fb0f4e037c8a991970f4a43ac10183168287008c037801127a6139c9bb81430a5e2b1ca24814701fe40120a3c0110ca61e5c463822f0da61a8207fc99501fd051616d8f8482833e2416d8fb681e33e1c16d8fb481ab0044802406f8022085c008802300de10fc1648b0081a301a43fe812880df00446a44063906e38e2028c5272b550116273817f01f100ee05781dc806f14a4458401193ca00440288037007606142ea403b802201440ad81632e71004602880d101920a7c00880d113ca0144064829d006e168c273851f0a6a0324490872b01a900464f2805101a2032403182790522051407880f90f4e0a7402d87250e5603bc011879f00222e740a080450a4e053c50880bd007623fc5f794d726d601b455282d51de63bbc25f8e1c807701bc01d41418f4e016c29a91530bd62554341803b911a46349fc40118f3e014406880c900c609e414881450f4e0a74392872b01de0e4401d804501be13240a08011004900ee02880d1019203c4281803b1126149c2d291d3017a1b245b2892b19be2f4a0a2c051028a0342078c05101a2032414e87250e5603bc4f2816302ae0a7c022c0f9006e05fc027804480c7014406880c9053a00dc14f9363150603c407c817f00c6014406880c926c62a0c521824f148e008c9e8815281e3014406880c9053e291c49085a313c9034607880d115060a7493b80f101a2008c5188ac70da6231c541829d053e016c07f8051007600dc07c817f0f5e16a2068c0f104f21ebc06841138442088c45440d181e21b4c14f802300b628c456388c701fe0a74028803b006e034407c85a9092a05fa068c02301e2016c5188ac70da6231c07f8051007600dc08985ad01a256ac57d824b0aad044e07886d32d2e016c01187a70f7617ac07886d3053e0a44b4b805b00461eec5188ac7118e03fc14e80511336044c05984ff128a051c0b1844b0579051e27381672b562bec1284113946203c414e829f004a450408984e70f961cba089c0f105220a740a78be511b903fe02393630f4e2bba078c051007600dc3d780ff022603c415a4113806e00ec02887af022603fe1bc85ad1c05023633a80ff045a22e42fa825880a3014403bc023164251243d14051804601ac02883b7282501460118b2100d601dc52781dd017234dc005870d13ca014401b814702c6225c21792310bea02340f985d2811b596c127946f011a1f0c146414783ba02e45908a4f004611ac4e482e11abe2c0203bca4f03ba02e469b870d28862794131816102ba0a7404e80990d16230c33a8b2d17e101463a2803b804619cc4f2803b1642014403b8599028e1c4c217805b0a7a0b8a0a3c9e500ee053c01d8b21149e19cc01185690be22c043d1407793ca00ec028803702e6052c0a394430fa612ac57f829f00ee0b9c7f34173949e26aa028ca4f0282056c254403b93ca19cc01180510282056c565803b01de13d407280c912aa05dc1f0805b04f617ac486403b93ca01440ad8acb028219cc0118ad7159a05cc02d8047004a21245778d970f2a00ea0b9c05113ca056c0ab8037183901464f2803700a20a7c089405193ca05cc2cc859d029e05840b1859f030e0c0c5638a31057e070c27e819f00a201348c1953880a350d4028419f980a0ee449383e880a3002402881a505560e3c14783af0469061e4f2817302c6053c2cc973904be28cc56386d3115e09142b0968082e7279433980370baa380c12f829d0da6061c251925d09ce24842f787b32b5e05cc869918f130d061e2ea8e030da603e40bf84b3009e13d406a417f82fe01dc16a8e5482ff3bf416a904682e3008c3d190cb118e09ec47141539e961b2450140d581de17546e48725008b109c4f04037808a03e401b859103d100de01b80450f5e00a2035c02316421e8a01bc56b006e1a3c4bf806b0ad600dc02280f9019203540ab89a30745035601195d680d715ac01b868f12fe051201bc7af006e1cac022856b00460354076867302a601acaed864d053e05c41ec4153a886051614f80c8806f1cac0118985006d0356011872b130901ae62e84f52c2500de03580450ad603543d780ed18ba13d42f385f50be617c401b856280d7008c326864700d60a7458080c880d7051403581dd019101ae0a28651008a15ac011806b02ae4d8c14885eb0a762b2c34191b301d901ae39281450ca2191c326872b01de01142b580231b920d34541804f052217ac29d89492b5e052c076806f17ca06bc414876700d609120a2c6510c8e193401180450ad602cc85780b921ca24a40b380c915f6033e3d78250808b15ac02289e5013a03540a2815302e61ebc067417381920a7c27385350daa24840118985046d033e4f2809d0ad601140a280c9053e139c0a9851f1506248407780cf21a656bc8cf85b8819f279404e856b008a03bc0678957094e5c0a0a9c04513ca15ac011868f2bae01140a280c913ca02742b5829f09ce2a0c490829101de008c0ab8141221a434c34980cf002a0d541214145808a279404e80d501de15ac0118a4f0e8612140a285e70bea17cc2f889cb0d4e00dc14c870d0d1e2eaa0a2c0450ad6008c5278743090a279404e80d501de0824580868f22825c0a06ac6710ce61e9c06a40ef84be) (q (ReplayFast.packedGroup 6 0x49c046851d044619545ba888b1aa901de01b8011005e094c0b28a85042d01ce542816480cf092c21f405380ce014c01b80112826354c4a680230da65a5c3dd870b0f3e22bc0178073040e01dc2d68d1f058a154c068407780a600dc008941300de019a039c053006e0044a09802f01ae01be344843e80cf014c01b80112826354c4a680230da65a5c3dd802f03d2049488c822100bf1ebc06b4053804600dc008830100a602d44bb4053806e00bc0f48011024a049c34480530d9e1b54b414053806e00bc00881e9024a049c344830100a6194405c8a1f1a3d014e01b802f03d2004409281270d1216c40e284a3138e008c44c8037005e07a40088125024e1a242d8825f004601ac4a886a3049500de0178379005e07a4008807700a61e9c01b852f00fa2654231859101f100de01781e9066e008c3d187930f2a097c02f80f90dfe465c93a804704be1b5401b81c9118d017e03b8011005e07a402f85290b2201ca02fc0230f461e4c3ca807700220acc12f886d097e244c03f405384be4d8c539869502e10116017837880770a84381402f8076017c34f802e8077017c037802f28260114150829500ce1b2c008802305061e9c54281690b322c0490789b6805f011403782a100ce00ec00880230f5e00bc029825101020282029c05f0022019c19e806f0f3e02ac0178053129a354c022802315f601ec0fd808704f2093c0618a02810f1b2c14186f9010d01ee02788ff0341014e0258b9d07e500be0228701008a01bc14a87af0076004403382a1015a09440c081bd15f6073402f86cb00120a0c02980ab1b8e27144a68d53067a047c1a684690d8a00bc03d87d510c602c4281872508fe07ec0f386e1128d02c615085a90f0e1e148998168815b0424a2a8a0502d202f4a3c40ab808a1ebc16286f100be1c6c38080f90b1a50ac87f88a081430044033894d1aa6017c022806f067a1b2c01d8023021e1eec05e9696810f23fc3dd84488103013c02593d103f60744492406f80be019c008898080cf008c02f80450102097c9b187a7052a011c037803b02a204fc0ac86cb00221e7c03387af0df2021c0c68aef0652504c2314087a6c61e9c023825f01be148c39280bd175624344a3820c8103017c0408ac700be011401d8159027e0204043818d0d9615943859696810f02ac02f8045010200ec0ac86cb00225a5c519870d0f5e141a037c03b02a2056402f80450d96008c03780ef01be14d4291872501ca2c240439363052a03fc4cc80cd00ce11f4106408780de02063df805e80df004402f8045132a021c03787a726c611446a6406f807604fc02f8045031a433c0ac86cb0022008c857806f275a011c22889730f5e0202043c79f00bd01be0118aee808b017c01d804502b205440378a810a6a126402486d114ba09742fb84a5159a1854011870915dd01be01d804502a200440ac8051059a139c07c805f00de021c05084bb2892411a050d4492089021e0a882cd111d01be0a882cd02b2139c07c806f09721304a248e5280df05440ac94491ca9014627380f900a201bc4d98e5e80df12e42608e5c80a3139c05680f8808b004402280230e06017a022c045013a01bc02280870fc2017c00885a32826354c4ca80230da65a5c3dd870b067a00ec0278051099a135454191d9122e24f4354820702521dfc214408780be1e7c0378045132a1b4c008833d0076008c49084e7126e05a452387a7010e107c43d40878f4e08841288623231216e2037c045132a017c008833d0076008c33882410b4e186c490879f148e027443084e7126e05a48a8806f046e1acc0598dd312ae0832037ca470da65a5c2dc87ba808b017c3698011067a00ec05887af008a057c0378725063e1a12037c0f90966504c223404581621ebc02f86d300220cf401d802300de354c4a680d5008a010404380f3014221ec087c21f022503ce00887af017a0282022c0b100de03540088d5300be1e7c07c803b004605a44e284c1008a013c25982370442033a06ac0f900222bec04c834d088d01be02f801101aa1ebc03740ada0da02b473040d5950a308a058c011050e008c058837100220a1c02f80230f4e035416e8d611601035602f8011004637ac580406f8076017c008806f055902c602f801128260a1a056c4bb20cd01be04c8251017a504a035c7b90dee231a02fc01100be0196035830080bf017c008806f05fe008c86580bd00c901be056805f8046017c057897680bf004401d80b100be0904032c44b128a128202fc01105fe011c01d80f302b201bc02f403b802200ec03281ee8163008c865406f805217144134065807601bc0328011021d0196032803b00de02b606f897e80cb00ec00881ee807701bc03280df03ba0194037872b01be00ec01e81550156008c06493631332252c033c5bd0bd60c4a032c06f007600f4079869100ce0a849b187a7015a02c4011879f215e34dc03240678022008c488403b80de02ac01d8066815703bc56640678156050c064806f01ca008c2978999002205b49b187250a461cac06a8a81286a0c3c05e879f0c26195421e898706ae019c2764143815601bc00880f3008e4012055c06f0022002c06f895f00de037c0088c99015a02ac058802326c61b4c3d395f7115e1eec3d789d081ab01bc00880d50a6a126402486d1159a03cc34880b1015a) (ReplayFast.packedGroup 6 0x21fc3f48831119e01ec07c808103d21a9419887570e364b8c37883fb010e279400b830305620c8418e80f7050a0aac038808d0376024c04483e9115223b41a983dd056e2a62046c1e900d2036c2ba824b036a471430583e912da060c2fd85ef0919005e175801709f1021e17f82b1063a0a141534081817a001c0018731018a18aa03dd0e710f2036c034805b268602742ba807b022a0eb42d189f50ed501ee8df8605013a1c0428186630ae24bf4278849b0a32404c062847121be145405f871b0e5200f4182405b8e02188487380db03d20cc402d81150d56348c9f781ed000e01c4887968308e200f44d2818323060e543b5818b0151016e0f4833101b601a403d8605116604046898dcb121204dc2a6871b056202fc2778303060209cc02d86b100fb4f24003407b80d2036c2ca88e91eae11c42408575116e1daa03bc3fd015101ce033807311b216d447b918b00ee2b44399407781b623642da88f72316228c23093f303d2197433c80f90eb6140c8a390b9125501ce5f0806781b601ac434890b00ce12b436d806f92f62962033c0db10d2242c256805f0c52019c0038003157e434c0f480f70b262832035c7af000d019e03384ad01f2001c1dd87af10d1019e06d80070f5e242a032c5a101f1017e2bd81030429013e0018b268047008c7dd403d807a013c976403d84be1b54988804f281212cc30a803c80a7049401fc16903d100f6001877d0f1100ee98884b30c2a013c36a940904be000c17b87af0efa01ac3c440239c7e04b475a40118022008c04f84b2806f00fc01b837b1ea500de01f8f6c80470044021802323b2027c24940238022505400180230e4e1cb401c861917dd008e011804309b209ac24a866d0d32432c5ef8907046217a4054840f0a1248a42324023802202640088043000622ec0118495255a0a5c34a86970f8a19b42e88619196a1e5c34581d903c21bb41de87410a6e0d4c84b4023813e0046021807108e2000c00880370076008c458849304d61a5434c81a5007a014c0f488bb064e02dc48388eb0462280c37788b70b1654ea029c1a512b2171415b84bd06e6241c1188b0514061bbc343884f0ae23dda01ec09d03d24e341818053049636ac483823100b200f2029d23b0ce219a44ec90cb102d008e33680372196008a01ed2250ddd008e01b8011007a19b402984d909ba00ec01183031e724eea011c66d004619b42db923b233235b451d4053806e004402184952e16300c34b90cb088900f601b94150086000c04e80c512ca1e740a8873d005251c201dc0370022010c00187a70076125495687c5247616dc3368797007a031414d403dae16300c51d830280770044021803b0cda2b3a01dc0370006432c58a941509ba23ba01bc0392e861854001872d0e4e50545f7402f9c0a1abc3e44011a82a000c36a931109661854008872717dd008e33886430c8a191c3398d5b17cd004625980430daa502498894150c2a1e8c3ca8bee8007000c0088065006e0044001823b005e09a43d780230006004401b802f03d20a843d190cb0f2626241ef803b16d60cdc1a481bb15462af40f2836907860e44054403b8f5e008c00187a3131200bc008824b03dd000e001803b1129000e3cf8011000600f402282fd006e1ba44a68d53005e008c02985eb0f761954afb84f50f5e019c04f80ec80a71ebc0088003007a011417e803700820cf4017802300a60094033805915f6027c49440538022000c01b802f0112019a01ec00300220bf401b80410dd225346a9833d005e008c01e879f00a617ac012808900ce004403740538f762844afb403d8f3e000c008894d1aa600bc01e8a11040a017a01ec00300220bf401b86e9129a354c01d80232bee1eec10286e2807700ec0088003006e008c3cb803d0dd21b4c3d3805300e6253490884ff2d2d01ce10586e90f4e1b4c149833d0e1a02ec32a85f315ce30ac4574053807a00dc374801100060cf437581dd0022000c01787af00cd01161cd82dd059a3b3a01ec0110006260201dc011000600dc011803a8007512401b803d005e00440118045019214bc29a8523133201f41508995000603e4166864d0c96379c6f484b916e500de3d78053006e00bc03987bf06f101ce0398797006e00bc008802316e20bfc6a080770e2e1a6c32a4077806e004417f8d4116e201cc0118797085d01ce01b8011068e014c01b802f079e03241bc4053806e00440118703060900de01b802f03d2004419b8073060227143cf80770102014c092807f073601ec114857f025e0fc4094837507aa3b1a029c08100ee00dc008807306021e7c4a68d53005e014c28e8a11279210fc34482230b5e04a473f8536810301dc01b801100e60c043cf80530e4a1b4c4a6802f03d20cdc12f8c5d00f6165c03389510fae06ec31280eb009608742aa89ba80f70494110807e80ef01cc00880370602014c01781e9066e035c03b859700fe0e6c126859101f245fc90f95ca80ef035c03781e902320492039c02300ee01cc03d87a280e701dc01781e9006e0044040868900e50206542812480ff38d4051812f1d4d01ee029803700221f1c5328689016a059203bc053006e097c0178011004601dc03d87a312d61e545a687c715f606ec31286d5069a13344a8929080f701dc33a802f03d20cdc02980370022008c3cf8a85024a)))) (q (q (ReplayFast.packedGroup 6 0x2140f44187847207a2047c08f03d1041e08381e8830b0c641f141818bee282a0bfc923067d05de00187bc82e7000c54741718c0e26fa0a4c12913150086010814882db000c51641698e760bc20b0c2d92455057e001866a82bb13844994157800618da0a9c003035905460018a74829f04a46eb414780062aaa0a1c003089d025600180948277000cb9e412f80062822096c0030e4d04a60018730824f000c3964125896216ba08cc4b1092104562588496822712c424940f989d603e2084c4e301f1040e27280f881ff122407c40f38b2a03e2077c4d701f103b626c80f881d7120407c40e58b4603e206fc59d01f1035e26780f881ab133407c409d813a03e204bc09701f1034624380f8819b134407c40cb89aa03e2061c61501f102f625280f88177188407c40b98db6036c5cb40b38ae6036c56d40b188ae1182056c55b01b62e92055c55901b62b72054c8df0abd027e604846681331a0406d8ae4811718a406d8b9881031c3c06d894e80fb0f2c2a8405f8e32036c4a9405b800624b2014c0ef07f1007e001877c802f001c06d8029003e016c232808100fa036c014801f00b61d6c02f867d002e210c00187970f8a19b42db94352306185c6b6804d04b6432c498849480fb00a400f8b65000e000c03e80db0052007c02d846504b602061fe846680fb036c014801f00b6119403584af002e01f41ce80779cfe03e202dc0db0052007c03b846700d612bc02d92350a41016e003806b0052007c02d8b6501b612bc85c889b22b6005c001922f15e2119a02dd417002d00a601485d90bb610ec9d34029802e02043bf93ab037e016c03580db0052142420383fd000e189c42083ab01b614242fd818b0cc20ff43138007080e171c12d87f7132a5b8a014c06b09f210ec9d581f900d6036c001802903d226bcb9887550d7500a600b808116d61bc400186dd01b601ac9d594170bf606fc02d8abf082a1aec07c80290fee25ec43788850996557c9b04081800e01ac06d8081087615d40d88c47102a23e400b8003245e189c0458af10a11022e21d806b01b61d2400b89ad03fa17ea040d28700b6001c001897b11364fcc56881e9157e160203bc017000e000c578405b80be01ac9d5860480b323543ac401f80d601dc06d800700060fec02f80690c0a005c00f80a90d62449c8fb8443040e1e5c49a9387049603dc088835b004a14342fd818b00aa07a4198805f0c0a036c35d80590196182409b80f90fce1fb4251808b0c464b6c46a847125be4b8a02ac00304b5007e03b81e901b60cc40038069002e09b4313922f11ea233c02d801f0d4a4b8c3ab86f10e362dac91d824b00a9007e02d80db00d2001c00b826d0c4e48bc47a88cf11e2200c03b81e90662017c30281c721a61aec02c87570e36007c125923b045d016e0348007002e09b4313922f11ea233c418894300ee07a4198805f0c0a03dc0888323050a02040348627245e23d441887e910fe23c44a1807700b502060f48003002e036c35292e30de22dac557827303a901de06d800700060fec02f80690c0a005c08691f70c4e01dc96a838d07fe031202fc0db00d6017c040825303d2348c08a85451166040461c87e51212026412d8006813301ac06d805f0102094c0f483310a8a22cc0808c3911921d5c38d87e5026e02fc48480690c4e250c35887911a7e0ac40cb408180d6017c2a280db1166005c3a28fe91cfe16ba02fc08100d2036c02f87830ee215ec03585450e8a026407c84f9013e1ccc247891d131e52d456885490f1a0c4486c889b0eb21c7c43e8875093e028638e9180813f000c03485a31236039c780919708e2083c4258b648133020402f806901b61e0c3b8857b0cba01ac31c849d285e0c9428b971d11361dd43b9887d22b64e049e184f3062243643ac86f3115a230427c808d80061c8a040c06b002e020404c91270c4e02340034099802e020435681c700d6036c3a48545000e000c3a2808d0c4e47dc221820722b217343cb8105021204fc0a5814d270e0fc4054835d06b60ae443381b30502072407688a51eed023603580db002e020400186ad123219d43a483d10bba10c4b9386b10d7623c423c80e721ce17ec4978a74810f1c0407c408181b601ac0fa84ae80fb036c08a873280f703e42d381e880e74d0c0f44067813207a200bc06b002d01061398304803f07fcb7690ec802f019c03980db0b6a23d446788310fd221fc479883f0ff623c487384370eee01ec00b81150052007c4d4802901b6045407c8069008201f4241876a80fb03e43bb80db136215d41c78395036a0d140c183a7238a0a140f480c5054e0a94378829b0e361d4a020c0db022a03e403480a90d62001c3cb89b90bf650d48c187c52511007e06d811501f212cc0038003286a09cc3b589b90151005e039806701b61ddc21b85b511e223d443f87e91062233c03d80f900d202040f486a5066215e4971875703da1bc438d84f5002e010404381bb0c4a07c4025807d04e6000c00f407d8d62596c03e408783d223d43f488f30ff6036c2ba81b5238a01e4107813a808307a406d83fb00820a7414980870496300c97583b907d1021e038808724ce0c02043c089037601c403480db07f60ac419080f712c222a4af6835307ba5ba46ab82b70dd6142200bc06700e6036c2da88f30ff61ddc21b88f111ea) (q (ReplayFast.packedGroup 6 0x13402185bf1e8a38ec1c2820f01a601e40c8402b814a3e9402380a3000600ac16a829d1d5e0a7c02e8535297d028e023829d008e0bd47578e3b01d23c5c051805d01ea3fa43a284f90aba053c01e40a3853e011a02ecfe51c7601747ef40479f6a011c06c80a305f63f9c0528fa5015e0a5405540af815e3ed206ccfb5014a3e9414980ab860e3e52052c0ab01b22d4405282ed1f6a3e1c0918b1907a23abc084881d10a63f2c1bd8459002e1022084c03301e2459a074c0f70242059a052c0d91f0e3f2c1bd80e901560292074c0ab01b22d447c38fcb06f63f9c75796ab103a214c7f4945907a2102a06cc0ab01b20ba41788fb501463f9c15080ae81b30364055c0e91f6a011c1798fe7015644d40574103802e1502078c37b1f9503a65468fe8814b3c5c09180a505d20366001846f225e3f9a052ceaf014a005c7c38b5100660bb47f391110d8604841388e3b103e144c06c8503146a004400340db802e241a051c0a302dd02be3a79468808f036c02380af01d210fc29a80f1013a04f41668fa502563c42078c08707c503a6a248a850245036e07880db02ea085a06dc0e901e1011e06d804701e304ec08d404781b603c40848217081a040c023827b1541042606d80f1000605a4369843f008e2a841668fa3097212ec7d382a11c6503c600180f105be0b347f381691f49036e06d82df059a0b747f38fa528923aba06dc0db015f085c0f780af143e02aa081c2df228a3f8415084bb1c79036e06d80e98da6055c0a982cd1f55036e802840502361c3429a8147028212e40a240ad9f4a0f5c7e040ab9fd23eec3a78ff08153385471a816f026238ea03fc07f02dd02860579464813f005c282409592060fac010407d877e037c081406d8212004407c406592b60194345402180d613e404f806b03a201b4054807d0efe008430b9183286a23bc950804d15421be40a44021814201ac0e8806d01521dfc0018627004207340e48095078e103c13981af159e0e54056804d01d20542050c06b0c4e027c799889b22b6074406d85e30ffa1eaa04ac06b0c4e027c799889f0ff61634010860f23be076c57a807103120254207409f83a201ac0368077015101a619784250f521e34b1b87590eae1dd435b80a0804306340558021013e01a433b856f00da02a4010818b96d61bc4043858f10b258ba04fc0170ade19dc03680a9013e0684934409f813e01f433b80210c4a1dfc0cb81c9282e07840d08d3b032a066c3da836709f22dac0c5943283c3065c0e481e103ca460c00341e1813e065c0e4877f0c4a01f469d898d032a066c20983650b920c341ba4197813e181c32c80210b2619ec45088cf065a4b8a04fc677032e02a204ac1d1012a072430b806b00da02a44778021015616dc313807d0f4e581427c809f25aa19b40e38ab50dc2013a0e4cba901b6286a0cbc06d03a102560e88095031b01ac31340958cee01b405480210b7e02540628273145e2b3c15780e304c101ee06282488043005c033807b0ade01b40548021012a01f40628a2f04e60a2415781c901c603740128193032d0086207807b002e15bc03680a900ce025431380c5004207845d4818d015a49a40c3809f07da0dd40e590b9007e226c07b90d4839715ac99b889d21ce0d0c06f418d80f6005c2b7806d0152189c03381cb031a0dd410d809f030e49a20e5c0070252072c0a741e18042019c04a81e104ea031403d80170ade01b4054862700fa1864a9b84c3032a061c04f81ed015a07cc10d837483e706344b4803e83db019c03d80170ade01b405486190986061c04f9537032a008404a81e104ea03140df862700fa0fb41ba844b29fa0a240128107007e07761dd80de8043019c04a81e1018a01ec00b856f00da02a4313807d01ce03745fc82a9065e00845d4861903d2130c144813f02b22f1c793402180ce0254073807b002e078413a82770ade01b405485bf1162077414a877f032e00849f241dd802e15bc1978067012a031403d806d0152077402841e98c321de4a9b41e1812a03142078067012a0abc0e480e700f6005c2b7806d0152189c154832f03ba400c1bd905683bb056493441c98de2005c2b78067012a01ec3138b19060a059401f871b030e15ac04f832f0436136c1ba860d01bd065e31295368317057c976407b80ce0d040cb80ad039201ec0c583750c3e49a4054930b2d16027a0e4c197015a0d0403395470c8249a486381dd03921b042c1875083bb0d0403d95470cd2001a0cbc341032e42a20eac00301ce053a0e8c0170add041608288fc838b0d94863406d8c4e071431380db00da1f3c5d4406d800e02541cb8979015647640e8840f230614dc1b0807300da26d20e8c3c1081e09cc0ce839483930d4c93641c581b60d7a0e1c087036702ec0d8c3bf01f106be13981c1031f02ec0438788823f047c0c741ad823e2f72092c11f0249068e08f85ac822f047c08b41a1823e094a0cfc11f049505be0b781e882cf059c0f4416b82d607a2072c0e503d1037e06f81e8813b02740f4409b813607a2073c0e703d1065e2d281e8831b16640f4418b8b3e07a20a6c14d03d105660ac81e882c7058c0f4413f827e07a20adc15b03d1052e0a581e882ab05540f44091812207a2062c0c503d1042e08581e8821b04340f44105820a07a206ec0dd03d1038e07181e8810b) (ReplayFast.packedGroup 6 0xc140aa82ae81af013401c80d700d600d4294851b13260314092867306060ae413180d9258e179c2f989972cb503667e38a2d01b5035e01a804d007201ac06b81ad0a520c0c13182c70e8e1a5c38a81150b6e04942e781792cfa00944d094a6814300d44c980a081af013401c803501ae14a40ad8aa11a520bfa06bc04d007200d4063c0c5060900e6368803881430c1417f80490141029e55080490c5d023612880088077068433a810f0ca900d61398007001a00f2019c7110dce0912009c013020900c63c480d70c05005e2b3895b04a1000601980351cee045c06182f705d20bd47398e4f1c361afc382803b1cce005c0008031018e38b439188bd0fe220e414f829102c239c472483d124de0e5cb6b403b86ee0f5c205839f02c1005e08b803501860bd470d82f71ce60ba472787051cee029c00b8e6d0d7e001c382803b0a0602343f180e4818739d473b8e43070e045c01a8033018639ac470881d10a6102c1e881191c9e03641eb858b1cce39bc07881090555046689a948f0555030e73b8e43070e1b1c08b88e10186207442984170815045e001800682130ea41a9407b903a214c20540359cb60cc4019c07b1c9e00cc08b81091ce60bc41578117006a39d2084c1170212396a08bc1171cde058c71b411780f6393c01982ed1ce61d2c73a91351ce104263a68e75006a39c2019c0330212386a019c07b1c9e0b841738e43006639ca084c07b1c9e04245468e748213396c16f94491ce501ee158807b17160b3c72181531ce901ee0628e75006a0abc73b8109022e38b41c4807a822f012c1c581a6821339dc73a80c5006a399c1bb807b80f6036a06cc2cf103e208428987f501b2386c17c82d31ce503c6b6c8e27006a393c14c83151c9100d607880350212056471b41098662396a07ac1ad010d03c672d8e6f0e9e487c7394035a43e44d41804017802e00d2074c0172529039e00b846c81cb005c54e40d9802e2a52069c0170ff9033600b84108193005ca2640c3802e20ea05fc0170ec902f600b8b9a815f005c34640ad802e2f32055c01717a502a600b8966814b005c57440a3802e150a047c0172841021600b853e80ff005c27b406d92de28ea030c1ad031d015600684f88053000c036400f833e0022006c017120e00343d781290006003c0af8055025e011c010879503aa244c0308b230051018600b819f0012164c1fa854a805305fc13b8e048037005c48381a5033e3cfa00ad31d034100363d78017001e057c00a800d120e006c70280e5025e1e5400182ef05d209dc0a8817f01da008e0cf80228037005c483812f0f2a1914325812924760154007815f002a0034337801b06e628ec8da8af91ada122c0bf401b825e1e540948047001e057c00a866f00060bbc553827702a2045400d960102fe35b200dc66f0252005409786450c9648ec02a8a3a802b003433781290006003c06480150052057c09780470f2a2a9c13b801b022a054417a817f002e241c0d283311aad00a630b80c9025204bca1987950a521b54180829f17dd006e094800301ce0314180401581760324007815f025e1e54001800f04ee278a006c0170cde000c007815f00aa0d9c1b18015001a241c01480bb0036013c213862502a22f7c07382f5023e16ca014c00f02be01541b3817d0cde04a4097864506c60f4c91d87af000600a407280f30efe180c06680d5017a06045b581510292067c36b82f51fdd00a6337812903b24664007815f00aa0d9c0be800d06c60f4c91d87af0006006c014811502a20494073401b8036000c13b812f0f2a0154163806080db0bac17a80c880cb038c0e7405d837a02148634059ada200940cc808f03d5011e31e92fe8087460c08c40338da6055c1784023804600ccb6c81648073149c5504033801202a403f813302dd00b604e816e8057005c2a54009801202940158c1d1f4a00b47da80c51fd200e47ca83151e2e00cc021805d0de21b7c3ac8a9311a602fc3f58136808701c49eb813906061fb438d88d50ead00ce06480328073002414c829700b900b6197802c8067095427c402d805602947c380091fbe307412b881d10a63e94078801706160c2418384091e2e3f5c7f48f95189a02b2004c02b014a00cc00482ff0a6a0bf2004c0a5005600cc28180090de230747c38fa5064e031415182991c763f2c7ca802d06f60c548b3881f0a26005c54a81370fda0162019c02b014a00e40048033060500e600480a50056307401c82f91fd21b7c54940398012029401582fd00670124976400980563e1c7f286bd014a30747d2804301460c0c75786d1014e00cc032804704e2207c289806d11624da401c800900163d1471d80d301d23c5c0d9811680db02940158c1d06063abc7c38fe50d7a00cc138881d10a6102c0568265109a02ac06185bf00563e1c7f286bd025a01b47f580bd0eda1d7412240aba86e3fa2032c0a3005602941818fe500860324298806481473f9402180a50056028c064853300cb019427c40a39fca3fa498f8049008622c439e80c30e8a13e41df806c808f00ac0788f86808700ac7c386bd014a30740218049008e044c2df8feb070e01e63b788e0808f029401580c9000d010e052802b183a3e1c7d283031d5e1b44a20881d103e1fcc28980430a06005c168404380563e1c01980a51f4a029c60e8aa10232))) (q (ReplayFast.packedGroup 6 0x108c0828087001e01c41b2827f0149003e08281170221000e072858b067219d400181c70efe03fc0cf800f020204141df80bb0c0619346c88da701ae08ba07fc003038e0e5c33a80e50b160ce40e686250062041408a80db282e562c05580ff08e6419484387d9079a09cc42390171032238484e41158cea000c0e38031020a03942c583f501c318943bf833900aa540406a829911dd03563e09056800703840cf81bb0c4a21a433a80e50b1600c408280d50112079408a8003053a031a001c33920ae37a400183c1276624fc06d41158542031a06ac19f00624c4c08b804301a9044e378875f093622fa06ac18301ca035405581d326c10356a1a84f88087013401a80d5008603fa018c625010e0d9408b811101f20f8c2fe85f1006104460808015077e2702070c86901ca162c0048105018625e405240c383760712024c0070212030c19c8049022210840d580cd022604d4b2483c101c2022c06d411394820fd407091d901b5044602483c901d9042603580e48187001c06187af01c9030e05c80c303160332061c0c300d6041407ac0770171003600680f4820b00340d64103801a51b2080c00d034503fe0068112807b003401e4011801a004205cc00d017103ce006882681e300340f140ef801a2aca076c00d0e6503ae006813a81cb003443240e1801a59e206bc00d11f5035600692ec81a7003451b40cd801a1602065c00d0205030e0e68049000e1ebc00740b7816a036a024c00d0b16164c0358864800700342a38002808b026c0164029801a47d2001c00d0006011436c8169035100761bf9072801b001c024866f0252003401495d6801b000c0248129003a0384337800d04e625f2024c007022e00341398049005214bc29680e112f900864218020816b099c01040a787a214da050c3d10401027e1e88706812b2bc4010408b900e008203dd2d3004101d6466802080db4b140104063a6fe0082030d1f7004101763cb802080b30f44225405588860082027c08708bd01260358117002a054427c403980ba0162019c32f005500b6128802c805f045c0624023886a031a00ec3db006a0c1200dc1a100110056035801501de035407680cb006a11c400e80230142006c0178033034219d40dd803926260aac4408183009a05c4021804f0326012407989050159013e5fa965b2ea24eca021c04d033a036c0d38e04807300e443480ef16d500e643b802f006606840dd832701aa03b42b58471083a4c4c0c1804308b60f0406d819d032602ac02480f30072181415881011b96153c41788330bae439c3e68dc30b8d012602681a31162268427c8047142d010ea708856806703b4019804312822362021c0ed0196130c19d8868806703b4238894103d64c3c0c1806102e203ac0798b65043602b2017c0d501da032c01980a3005e4c2c19d807e805f00ac0d081bb0cea11c40f88183009a05c404785b7033a00bc06d4033805602fc07780d501da032c2389537098606fc0c1804d055606840b882890cea023c0f4810f0b6e034407580430c06068c3c080331d75006e011801d002a03b42b58035033e013c024802b010a42cc44d88a7114220b43f688cf13f602bc33980f302060154051801b1f9238e47ed8f8300ea1c7c1bd80cc80ab196c65d4049809e005407680ef006a00740cf804907a201547e48e391fb23e0c1bd807b11b5015600e819f00aa361c00d4055809e005407680ef006a007401180a1064e01542b586b900c602cca70889b266e2b4449280eb0b01018e2b583c52166017c040889b114e2284416915b0fda233c4fd808b01e601a405c4055833e030c7e68f811f9e116c09a86b711b6215c0528869104220f40da8855074a1bd2024c01d033e057402483530037005407680ef006a0aac00e80d501960ecc1d483b50c0616f42db801b06de0472024c04f002a03b40778035055600740cf802301423f740db8063009214a41759465012a3a141d88060809f0074212819f0ad600ac04290b31136456c04f804f224e034a027c5b5014500ee8938020805f0dac01780b68047005406580ed01de0074293803b016a03fc44085b700aa029c33986d101aa00d406b806d0b56008c17680c709fa172c4ae877b045613e4440804e81af16dc0cf81bb0696180c06d877f1c0a1d8c8559312816b029c00a8527003a03b4a4c80b5263a067a05ac52729320392053c0150a4e007401a81a1016a526405340b581de13e4368812d073101b66d080da80ab005407780ed006a0be415740438b96031a01dc5270346007201cc5270a520c0a00ec01501da00d407780c5055d005601a801d002a05640b18305007201344c98042802b0074035803500aa005408a869d02261b3498f8125007214a4181851b0a4a068433a819f01ae043c07880b5134216f4036803a81e34c542fe86a2802b0134078806b003a00540cf405580d606b4078801d00d6067c0d081bb06960152078c01d00d6067c01a80d983ca031e05b80d8814f2abc0634043860a1b4402180a6803b0074072c0351b5603661ca80da81af06b40928111294d031e6d580da803b036406b8035009a00e4063852906060adc15d801d000e00340af891328022dac67093fa818f036406b804d007201ac01a81ad01ba031a06cc04d0a4a172c08940d780d6035c0d6804d01ae4a3401c8035018a) (q (ReplayFast.packedGroup 6 0xa4079800c8017008400e8031030e008c43b800b10ee00c401c4023822e001c0dd8031030e008c000803518920054a1a80a9007300e40154023804600c40c3800c806b00b40c1803100ce07aa00ec1170042236400e8b65005a060c557802b802e036a014c0310051008601880130052008446c40298ace061c0154021804219f2009c0df00010046009806b0022029449c80988023045c00880370062084c03380c5005203a43028035007a220c378883506460a141564029ac4e007a009c117006201ac00080df0ad6005400983bb000e045c01880c5286a004401b8213015625ec01488c920ba1d641f286f10d45004e03580a500620774000400f801e004a001c01300d2000a029c1cb000501464bc8012809f004c4ce8002809b197c009404b92ea000a024c48f0005011e31c8002808b075c009404388aa004a01fd361000500f60418002806b4e24001402fa572000a016d29d000500a62398002804b196c00140238b06000a00cc5870005005e1fa80128023108c0094005884a004a000c0130002000c00c8005030e005c2c1802f000e045c008803504e650d406d81a5006e415c1be8f62802300bc0128019000a061c00382af00220244a1a8022804b004c00186f10032001400b8583005e045c33987870f0a00dc6f4907320ae03541bf822701b6180c55782730936060c801875f0d8e01e2002c019002e001c00280cf0682236400e8b6500064a740c18117004a009e55780da804b009c001401d800e045c33691d901b650d48c180351c0a013401481d88033000c00e8016800b0014018802e800b01ac0028031002f02740e140058006160c0048003002600c4002811701ba084c2c1808d01de59dc0718007027e006401682ef04e600d406d943517ea48ec012801702f60fd403d402d855e0bfc0038047226a159200cc00301de59dc00381170b0619cc17d8127025a00a43cf87a1055e0a943ed8825018e14e40c181e70c262544489811302ee03ec0648359139d0016001803104260cf4002830505fa001c035803d04de00642c1808d00ce0abc15295030dca01d40a140198062084c002806b060a03ac1df802d010e006201ec16b007e03641284005800a00f40034005800600c41098005003a001c024816e800b001c3d780050426094401880670426094419e803100a6041c0858017822e09d401281b9262500160018013067a00c410986730096001c02780170b0601ac12881e503be079c0028053020e042c01285bd02f6011414a86e11a4e32942128143089a010a022c01300a211640c24017809e001c0188213002e01f43d78044809f000c0038031042605bc0048583009301144ad94808087000c84790950a223bc201bc32f002500c600080128057026c985401f95a2000a00ec583001100662b383650039004e00180130f2201ac015865b003201fc21880a122dd0066001801300d600ac01080af00620efc33985870cb6001c05f8019010a06ec01b80a3014e1ddc9ce8607011e19b4a1a8b0701a2007a01bc019010a06ec001801300d600ac01080af00620efc3398587245e23dc8c5877f160e4cdc04740318006004c035802b0cb648cc33c40218006196cb074013800601ac015801300de01fa009c021003202140c380128043000c035802b0b0e196c00c8085000e0174198948900fe2b44b2488a11216233c01080b500c21d5c04780db01ee3a7c28889c28027000c035802b0cb60064042801311ee462c33c80c2803b03e400a845e8033000c00c81cd00d6067c01582510b0e183c9ee889b10fa456c00e8031245e0182018c003003201ac0e682510056161c32d96491215007600180f7021a4e240574019800e1ebc00c807f2c0a00aa00cc00300d600ac2c3860f27ba226c8ad80138b6a48bc01d890a801b040c004400381960124006800300e60332001c00312f203d2001c06b01ca183c003800d000650ac44d915b245e25e4007805d01720f1c05b400d82120034b0280ec801f0cbc2128350801b003407680cd0172003c69580d2801f001c01091d912c5003633b800101da03341e4856b000603cc312809b010e06c2005c00b0376004a001c5830b1a0392000c06b001a067c312800f001a067c0d081bb0cea000c2c98117067200c401b81f10086007406d804f0032114c0c280008033045c13982ab1e66228446780190eb21d5c84d871b09f21d14023816d288a0302027c00d033e06840dd86750062000c79988a1119e164c19c9330803b00340cf81a1037619d40188117006e07c402180031e66229c42f860d001e164c19c804f0de2136c38d801d08b6104c1fa806d009203c402b401d803a0a7c39b404f801a067c00780370006164c1c181a1037619d4018811703e2010c0c283f507820e040708007286a02f201bc003001a067c0d081bb0cea00c479988a70fda003c2c9833900e202240f280930272294c07b810f168a104cacd804f01b60df401b829d1ec5013e08b8aae803702e40e080bc801f00340cf81a1037619d40828030801b000c2c98009020a00342b38101077e045c00a8365009d003600d81170006164c0048015020a003427c800f286a025c14e802280370ce400181170b26002400a8fb3020a003427c800f017601c402485890a223ee4093812d17dd000e072858b0672000c46c801b01fa) (ReplayFast.packedGroup 4 0x6b000a045c00580070026000400f860f1136227c450915b0ff6233c0048273155e060c022805f010258149178003095a022c00d40098016183c000804d001d0016005800100a221a2000c117000e004400481c72b8e00140008015286a00ac0068117000e00c4062827300b6247c0b98064800b045c0088037002e001406d8183155d0016002800b003e2274873860f004a006421686f119c223bc05d8047007e02b2008c009007601840028019006204340a5814d0e8a007483840058012004402a8061007600cc018801302960534002905e802300ac003811704e600c40628877002600243bf891f006601dc53d8173009648ec0328011013e18144c1815920e1002600681170062002412880c500b2010a004c00d04a2002408b80948013004c0048117001a001c06d8015286a245200ec06101ce03dc02440138ad600040794011822e0314020400d839a002e005806b014a00c40068013009e0262006c00b002202c4018806b014a3ccc44d887d005e0264086915b245e16d403080b2801700440358007022e002c00688d9003a3ccc44d887d006200bc33e8001002a50d45b2802d0306014c013401d8016003446c80310026013c33e400d8062061c0dd8063021a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41511 : (runProg 6 (evenMask 217) (s41511,get4 s41511 0) p41511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h62 h63 h64 h78 h84 h87 h92 h122 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u23 Z2796 23) 56) 63)
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s41511 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3451,Z7427,(R u1 Z3 1)⟩,⟨(R u45 Z634 45),Z4530,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 Z1530 30),Z5258,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u107 Z2240 107),Z6612,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R Z166 u20 20),Z3686,(R (R Z7695 u92 92) u122 122),(R Z166 u20 20)⟩,⟨Z928,Z4779,Z928,Z928⟩,⟨Z1768,Z5611,Z1768,Z1768⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6865,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u23 Z310 23),Z3984,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R Z1145 u94 94),Z4955,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1939,Z5768,Z1939,Z1939⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z7024 u55 55),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z455,Z4209,Z455,Z455⟩,⟨Z1321,(R Z5116 u78 78),Z1321,Z1321⟩,⟨Z2060,Z6202,Z2060,Z2060⟩,⟨(R u107 Z3041 107),(R (R Z7297 u16 16) u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3496,Z7506,(R u65 Z31 65)⟩,⟨Z752,Z4568,Z752,Z752⟩,⟨(R u63 Z1579 63),(R Z5296 u62 62),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6727,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩⟩,⟨⟨Z189,Z3761,(R Z7834 u55 55),Z189⟩,⟨(R u84 Z1031 84),Z4844,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1807,Z5655,Z1807,Z1807⟩,⟨(R u113 Z2512 113),(R Z6917 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z354,Z4069,Z354,Z354⟩,⟨(R (R u23 Z1172 23) u55 55),Z4997,(R (R u23 Z1172 23) u55 55),(R (R u23 Z1172 23) u55 55)⟩,⟨Z1976,(R Z5830 u62 62),Z1976,Z1976⟩,⟨(R u56 Z2750 56),(R Z7104 u55 55),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z506 u78 78),Z4329,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1369,(R Z5138 u78 78),Z1369,Z1369⟩,⟨Z2086,(R Z6274 u16 16),Z2086,Z2086⟩,⟨(R u128 Z3198 128),(R Z7324 u16 16),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3578,(R Z7609 u55 55),(R u65 Z64 65)⟩,⟨Z812,Z4656,Z812,Z812⟩,⟨Z1604,Z5458,Z1604,Z1604⟩,⟨(R u109 Z2317 109),Z6781,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z249,Z3813,Z249,Z249⟩,⟨(R Z1090 u87 87),(R Z4874 u62 62),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1856,Z5687,Z1856,Z1856⟩,⟨(R u49 Z2528 49),Z6942,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z382,(R Z4116 u62 62),Z382,Z382⟩,⟨(R u84 Z1244 84),(R Z5027 u62 62),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1994,(R Z6020 u55 55),Z1994,Z1994⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R Z7178 u16 16) u92 92),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u107 Z551 107),Z4430,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1414,(R Z5160 u78 78),Z1414,Z1414⟩,⟨Z2169,Z6350,Z2169,Z2169⟩,⟨Z3323,(R Z7347 u16 16),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,Z7663,(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4749 u62 62),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u128 Z1661 128),(R Z5497 u62 62),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u45 Z2336 45),Z6824,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z283,Z3849,Z283,Z283⟩,⟨(R u30 Z1112 30),(R Z4912 u78 78),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1882,Z5727,Z1882,Z1882⟩,⟨(R u113 Z2603 113),Z6977,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z398,(R Z4156 u78 78),Z398,Z398⟩,⟨Z1301,(R Z5065 u78 78),Z1301,Z1301⟩,⟨Z2043,Z6082,Z2043,Z2043⟩,⟨(R u49 Z2902 49),Z7230,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z593,Z4484,Z593,Z593⟩,⟨Z1505,Z5213,Z1505,Z1505⟩,⟨(R u43 Z2223 43),(R Z6456 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3375,(R Z7379 u16 16),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3458,(R Z7432 u122 122),(R u65 Z19 65)⟩,⟨(R u109 Z663 109),Z4536,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u30 Z1540 30),Z5268,(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u43 Z2244 43),(R Z6662 u55 55),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u84 Z175 84),Z3710,(R Z7750 u92 92),(R u84 Z175 84)⟩,⟨(R u84 Z970 84),Z4808,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1772,Z5620,Z1772,Z1772⟩,⟨(R u128 Z2481 128),(R Z6871 u55 55),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z331,Z4008,Z331,Z331⟩,⟨(R u23 Z1150 23),(R Z4964 u62 62),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1955,(R Z5777 u62 62),Z1955,Z1955⟩,⟨(R u113 Z2712 113),(R Z7032 u122 122),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z475,Z4214,Z475,Z475⟩,⟨(R u30 Z1326 30),(R Z5120 u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2064,(R Z6238 u16 16),Z2064,Z2064⟩,⟨(R u124 (R (R Z3102 u92 92) u122 122) 124),(R Z7302 u16 16),(R u124 (R (R Z3102 u92 92) u122 122) 124),(R u124 (R (R Z3102 u92 92) u122 122) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3517,(R Z7568 u92 92),(R u1 Z36 1)⟩,⟨Z758,(R Z4582 u62 62),Z758,Z758⟩,⟨(R u23 Z1583 23),Z5431,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u45 Z2300 45),Z6742,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3765,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u84 Z1038 84),Z4853,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u107 Z1827 107),Z5663,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2516 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z360,Z4075,Z360,Z360⟩,⟨(R u23 Z1204 23),Z5004,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1982,Z5956,Z1982,Z1982⟩,⟨Z2770,Z7114,Z2770,Z2770⟩⟩,⟨⟨(R Z510 u78 78),Z4350,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1397,(R Z5142 u78 78),Z1397,Z1397⟩,⟨(R Z2096 u120 120),(R (R Z6284 u16 16) u55 55),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64),(R Z7328 u16 16),(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3585,Z7619,(R u65 Z68 65)⟩,⟨Z822,(R Z4688 u62 62),Z822,Z822⟩,⟨(R Z1621 u127 127),Z5465,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u109 Z2322 109),(R Z6796 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z261,Z3826,Z261,Z261⟩,⟨Z1095,Z4883,Z1095,Z1095⟩,⟨Z1862,(R Z5696 u62 62),Z1862,Z1862⟩,⟨(R u49 Z2532 49),(R Z6961 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z386,(R Z4132 u78 78),Z386,Z386⟩,⟨Z1275,Z5036,Z1275,Z1275⟩,⟨(R (R Z2017 u47 47) u55 55),(R Z6040 u16 16),(R (R Z2017 u47 47) u55 55),(R (R Z2017 u47 47) u55 55)⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R Z7185 u16 16) u55 55),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u107 Z558 107),Z4451,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1434 u20 20),(R Z5167 u78 78),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2178,Z6406,Z2178,Z2178⟩,⟨Z3327,(R (R Z7354 u16 16) u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,Z7669,(R u65 Z127 65)⟩,⟨(R Z904 u20 20),(R Z4756 u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5590,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2358 109),Z6833,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z292,Z3868,Z292,Z292⟩,⟨Z1122,(R Z4916 u78 78),Z1122,Z1122⟩,⟨Z1887,Z5738,Z1887,Z1887⟩,⟨(R u113 Z2613 113),(R Z6994 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z402,(R Z4168 u78 78),Z402,Z402⟩,⟨Z1306,(R (R Z5071 u62 62) u78 78),Z1306,Z1306⟩,⟨Z2048,(R Z6108 u16 16),Z2048,Z2048⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z7246 u122 122),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z609,Z4496,Z609,Z609⟩,⟨Z1510,Z5235,Z1510,Z1510⟩,⟨(R u107 Z2227 107),Z6470,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3395,(R (R Z7385 u16 16) u55 55),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,(R Z7449 u92 92),(R u65 Z23 65)⟩,⟨(R Z693 u16 16),(R Z4548 u62 62),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R u30 Z1545 30) u62 62),Z5272,(R (R u30 Z1545 30) u62 62),(R (R u30 Z1545 30) u62 62)⟩,⟨(R u43 Z2251 43),(R (R Z6704 u55 55) u122 122),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u84 Z179 84),Z3719,Z7798,(R u84 Z179 84)⟩,⟨(R u84 Z1016 84),Z4828,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1778,(R Z5630 u62 62),Z1778,Z1778⟩,⟨(R u49 Z2499 49),Z6895,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z344,Z4032,Z344,Z344⟩,⟨(R u23 Z1156 23),Z4983,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1962,Z5791,Z1962,Z1962⟩,⟨(R u113 Z2719 113),(R Z7055 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z485,Z4224,Z485,Z485⟩,⟨(R (R (R Z1356 u92 92) u94 94) u122 122),(R Z5127 u78 78),(R (R (R Z1356 u92 92) u94 94) u122 122),(R (R (R Z1356 u92 92) u94 94) u122 122)⟩,⟨(R u56 Z2068 56),(R Z6246 u16 16),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R Z7307 u16 16),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3540,Z7573,(R u1 Z40 1)⟩,⟨Z773,Z4601,Z773,Z773⟩,⟨(R u63 (R u23 Z1587 23) 63),Z5438,(R u63 (R u23 Z1587 23) 63),(R u63 (R u23 Z1587 23) 63)⟩,⟨(R u45 Z2309 45),Z6758,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3774,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1042,Z4860,Z1042,Z1042⟩,⟨Z1837,Z5667,Z1837,Z1837⟩,⟨(R u113 Z2520 113),(R Z6927 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z369,Z4080,Z369,Z369⟩,⟨(R u56 (R u23 Z1211 23) 56),Z5012,(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z1986,Z5980,Z1986,Z1986⟩,⟨Z2780,(R (R Z7134 u55 55) u92 92),Z2780,Z2780⟩⟩,⟨⟨(R u43 Z519 43),(R Z4364 u62 62),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1401,(R Z5149 u78 78),Z1401,Z1401⟩,⟨(R Z2101 u120 120),Z6304,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R Z7335 u16 16),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩,⟨⟨⟨Z87,Z3601,Z7639,Z87⟩,⟨(R Z826 u78 78),(R Z4733 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1625,(R Z5471 u62 62),Z1625,Z1625⟩,⟨(R u109 Z2326 109),Z6810,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z267,Z3830,Z267,Z267⟩,⟨Z1101,(R Z4892 u62 62),Z1101,Z1101⟩,⟨Z1869,Z5710,Z1869,Z1869⟩,⟨(R u113 Z2554 113),Z6966,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z390,(R Z4142 u78 78),Z390,Z390⟩,⟨Z1283,(R Z5045 u62 62),Z1283,Z1283⟩,⟨(R (R Z2022 u47 47) u55 55),Z6050,(R (R Z2022 u47 47) u55 55),(R (R Z2022 u47 47) u55 55)⟩,⟨(R u56 Z2859 56),(R Z7192 u92 92),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z579,(R Z4464 u62 62),Z579,Z579⟩,⟨Z1466,(R (R Z5176 u62 62) u78 78),Z1466,Z1466⟩,⟨(R Z2204 u122 122),Z6422,(R Z2204 u122 122),(R Z2204 u122 122)⟩,⟨Z3341,(R (R (R Z7359 u16 16) u55 55) u92 92),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z141,Z3653,(R Z7675 u55 55),Z141⟩,⟨Z908,(R Z4760 u78 78),Z908,Z908⟩,⟨Z1731,Z5598,Z1731,Z1731⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6843 u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R Z297 u78 78),Z3882,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1128,Z4926,Z1128,Z1128⟩,⟨(R u45 Z1892 45),Z5754,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2628,Z7010,Z2628,Z2628⟩⟩,⟨⟨Z406,(R (R Z4184 u62 62) u78 78),Z406,Z406⟩,⟨Z1311,(R Z5092 u78 78),Z1311,Z1311⟩,⟨(R u56 Z2052 56),Z6122,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2999,(R (R Z7255 u92 92) u122 122),Z2999,Z2999⟩⟩,⟨⟨(R Z615 u92 92),(R Z4508 u62 62),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1516 u94 94),Z5242,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2232 107),Z6480,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3413,(R (R Z7392 u16 16) u55 55),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,Z7470,(R u65 Z27 65)⟩,⟨(R (R Z748 u16 16) u47 47),Z4560,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1575,(R Z5283 u62 62),Z1575,Z1575⟩,⟨(R u107 Z2272 107),Z6719,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u84 Z184 84),Z3756,Z7819,(R u84 Z184 84)⟩,⟨(R u84 Z1022 84),Z4838,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1782,(R Z5641 u62 62),Z1782,Z1782⟩,⟨(R u113 Z2508 113),Z6905,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4052 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1165 23),Z4991,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1967,(R Z5809 u62 62),Z1967,Z1967⟩,⟨Z2731,(R Z7064 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z499,Z4236,Z499,Z499⟩,⟨Z1361,(R Z5131 u78 78),Z1361,Z1361⟩,⟨Z2079,(R Z6266 u16 16),Z2079,Z2079⟩,⟨(R u109 Z3150 109),(R (R Z7317 u16 16) u55 55),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3555,(R (R Z7594 u55 55) u92 92),(R u1 Z44 1)⟩,⟨Z808,Z4628,Z808,Z808⟩,⟨(R u63 Z1591 63),Z5448,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u109 Z2313 109),(R Z6771 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3799,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1077,(R Z4866 u62 62),Z1077,Z1077⟩,⟨Z1849,(R Z5678 u62 62),Z1849,Z1849⟩,⟨(R u49 Z2524 49),Z6933,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z378 u16 16),Z4100,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u56 Z1221 56),Z5016,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1990,Z6005,Z1990,Z1990⟩,⟨(R Z2784 u120 120),(R Z7173 u16 16),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u107 Z542 107),Z4425,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1408 u92 92),(R (R Z5155 u62 62) u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6328,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3317,(R Z7339 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,(R Z7648 u92 92),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4741,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u30 Z1636 30),Z5483,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u45 Z2330 45),Z6814,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z272,Z3843,Z272,Z272⟩,⟨Z1105,(R Z4908 u78 78),Z1105,Z1105⟩,⟨Z1876,Z5719,Z1876,Z1876⟩,⟨Z2575,(R Z6972 u92 92),Z2575,Z2575⟩⟩,⟨⟨Z394,(R Z4148 u78 78),Z394,Z394⟩,⟨Z1290,(R Z5061 u78 78),Z1290,Z1290⟩,⟨Z2032,(R Z6064 u92 92),Z2032,Z2032⟩,⟨(R (R u56 (R Z2865 u55 55) 56) u64 64),Z7215,(R (R u56 (R Z2865 u55 55) 56) u64 64),(R (R u56 (R Z2865 u55 55) 56) u64 64)⟩⟩,⟨⟨Z589,Z4474,Z589,Z589⟩,⟨(R u30 Z1474 30),Z5209,(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u43 Z2213 43),(R Z6438 u55 55),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3357,(R Z7372 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z159,Z3672,(R Z7682 u55 55),Z159⟩,⟨(R u84 Z923 84),(R (R Z4766 u62 62) u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1749,(R Z5606 u62 62),Z1749,Z1749⟩,⟨(R (R Z2456 u47 47) u64 64),Z6856,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩⟩,⟨⟨(R u23 Z303 23),Z3886,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1137,Z4932,Z1137,Z1137⟩,⟨(R u109 Z1925 109),Z5761,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7016,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u65 Z437 65),Z4203,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1317,(R Z5096 u78 78),Z1317,Z1317⟩,⟨Z2056,(R Z6160 u55 55),Z2056,Z2056⟩,⟨(R u43 Z3019 43),(R Z7287 u55 55),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u45 Z622 45),Z4522,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u30 Z1522 30),Z5250,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u107 Z2236 107),(R (R Z6560 u55 55) u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3433,Z7417,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3452,Z7428,(R u1 Z9 1)⟩,⟨(R u109 Z657 109),Z4531,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 Z1531 30),Z5262,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u107 Z2241 107),Z6616,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R Z167 u20 20),Z3688,(R (R Z7745 u55 55) u92 92),(R Z167 u20 20)⟩,⟨Z934,(R Z4782 u62 62),Z934,Z934⟩,⟨Z1769,Z5612,Z1769,Z1769⟩,⟨(R u128 Z2475 128),(R Z6866 u55 55),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R u23 Z320 23),Z4000,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R Z1146 u94 94),Z4956,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1943,Z5769,Z1943,Z1943⟩,⟨Z2681,(R Z7025 u122 122),Z2681,Z2681⟩⟩,⟨⟨Z459,Z4211,Z459,Z459⟩,⟨Z1322,(R Z5117 u78 78),Z1322,Z1322⟩,⟨(R u56 Z2061 56),(R Z6222 u55 55),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u107 Z3045 107),(R Z7299 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,(R Z7509 u55 55),(R u65 Z32 65)⟩,⟨Z753,Z4570,Z753,Z753⟩,⟨(R u23 Z1580 23),Z5298,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u107 Z2277 107),(R Z6732 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z194,Z3762,(R Z7837 u55 55),Z194⟩,⟨(R u84 Z1034 84),(R Z4847 u62 62),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u107 Z1815 107),Z5657,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2513 113),(R Z6918 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z356,Z4071,Z356,Z356⟩,⟨(R (R u23 Z1173 23) u55 55),(R Z5000 u62 62),(R (R u23 Z1173 23) u55 55),(R (R u23 Z1173 23) u55 55)⟩,⟨Z1979,(R Z5841 u62 62),Z1979,Z1979⟩,⟨(R Z2759 u62 62),(R Z7105 u122 122),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z507 u78 78),Z4330,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1383,(R Z5139 u78 78),Z1383,Z1383⟩,⟨Z2088,(R Z6278 u16 16),Z2088,Z2088⟩,⟨(R (R Z3209 u94 94) u122 122),(R Z7325 u16 16),(R (R Z3209 u94 94) u122 122),(R (R Z3209 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3579,Z7612,(R u65 Z65 65)⟩,⟨Z813,(R Z4668 u62 62),Z813,Z813⟩,⟨Z1610,Z5459,Z1610,Z1610⟩,⟨(R u109 Z2319 109),(R Z6783 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z256,Z3816,Z256,Z256⟩,⟨(R Z1091 u87 87),Z4876,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1858,Z5688,Z1858,Z1858⟩,⟨(R u49 Z2529 49),(R Z6943 u55 55),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z383,(R Z4122 u78 78),Z383,Z383⟩,⟨(R (R Z1251 u87 87) u120 120),Z5030,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z1995,Z6032,Z1995,Z1995⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7181 u16 16),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u107 Z554 107),Z4444,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1416,(R (R Z5163 u62 62) u78 78),Z1416,Z1416⟩,⟨Z2175,Z6352,Z2175,Z2175⟩,⟨Z3324,(R Z7349 u16 16),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,(R Z7664 u55 55),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4751 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u128 Z1671 128),(R Z5501 u62 62),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u45 Z2338 45),Z6825,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z285,Z3854,Z285,Z285⟩,⟨(R u30 Z1113 30),(R Z4913 u78 78),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1884,(R Z5730 u62 62),Z1884,Z1884⟩,⟨(R u113 Z2604 113),Z6978,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z399,(R Z4160 u78 78),Z399,Z399⟩,⟨Z1302,(R Z5066 u78 78),Z1302,Z1302⟩,⟨Z2044,Z6086,Z2044,Z2044⟩,⟨(R u113 Z2934 113),Z7232,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z596,Z4488,Z596,Z596⟩,⟨Z1506,Z5216,Z1506,Z1506⟩,⟨(R u43 Z2224 43),Z6462,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3378,(R (R Z7380 u16 16) u55 55),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,(R Z7434 u92 92),(R u65 Z20 65)⟩,⟨(R u109 Z664 109),(R Z4545 u62 62),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R u30 Z1541 30) u62 62),Z5269,(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R u43 Z2246 43),(R Z6664 u55 55),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z176,Z3712,(R Z7754 u92 92),Z176⟩,⟨(R u84 Z971 84),(R Z4811 u62 62),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1774,(R Z5623 u62 62),Z1774,Z1774⟩,⟨Z2483,(R Z6872 u122 122),Z2483,Z2483⟩⟩,⟨⟨Z333,Z4010,Z333,Z333⟩,⟨(R u23 Z1151 23),Z4979,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1956,(R Z5781 u62 62),Z1956,Z1956⟩,⟨(R u113 Z2713 113),(R Z7037 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z478,Z4215,Z478,Z478⟩,⟨Z1341,(R Z5121 u78 78),Z1341,Z1341⟩,⟨(R u56 Z2065 56),(R Z6240 u16 16),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z3105,(R Z7303 u16 16),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3521,Z7570,(R u1 Z37 1)⟩,⟨Z761,(R Z4583 u62 62),Z761,Z761⟩,⟨Z1584,Z5432,Z1584,Z1584⟩,⟨(R u45 Z2301 45),(R Z6748 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3767,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u84 Z1039 84) u92 92),Z4854,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R u107 Z1828 107),Z5664,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2517 113),(R Z6924 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z363,Z4076,Z363,Z363⟩,⟨(R u56 (R u23 Z1205 23) 56),Z5006,(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z1983,(R Z5966 u16 16),Z1983,Z1983⟩,⟨Z2777,(R Z7115 u55 55),Z2777,Z2777⟩⟩,⟨⟨(R Z511 u78 78),Z4352,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1398,(R Z5143 u78 78),Z1398,Z1398⟩,⟨(R Z2098 u120 120),Z6298,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R (R u63 (R (R Z3236 u47 47) u55 55) 63) u64 64),(R (R Z7329 u16 16) u55 55),(R (R u63 (R (R Z3236 u47 47) u55 55) 63) u64 64),(R (R u63 (R (R Z3236 u47 47) u55 55) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3587,Z7623,(R u65 Z69 65)⟩,⟨Z823,(R Z4701 u62 62),Z823,Z823⟩,⟨(R (R Z1622 u87 87) u127 127),Z5466,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u109 Z2323 109),Z6800,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z262,Z3827,Z262,Z262⟩,⟨Z1096,Z4884,Z1096,Z1096⟩,⟨Z1863,(R Z5700 u62 62),Z1863,Z1863⟩,⟨(R u113 Z2549 113),Z6963,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z387,(R Z4138 u78 78),Z387,Z387⟩,⟨Z1276,Z5037,Z1276,Z1276⟩,⟨(R Z2018 u47 47),Z6042,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u56 Z2852 56),(R (R Z7186 u16 16) u122 122),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z559,Z4452,Z559,Z559⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z5170 u62 62) u78 78),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2199,(R Z6410 u92 92),Z2199,Z2199⟩,⟨Z3328,(R (R Z7356 u16 16) u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R Z7670 u55 55),(R u65 Z128 65)⟩,⟨(R Z905 u20 20),(R Z4757 u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5592,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2360 109),(R Z6840 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3875,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1124,(R (R Z4919 u62 62) u78 78),Z1124,Z1124⟩,⟨Z1888,(R Z5741 u62 62),Z1888,Z1888⟩,⟨(R u113 Z2614 113),(R Z6995 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z403,(R Z4170 u78 78),Z403,Z403⟩,⟨Z1307,(R Z5089 u78 78),Z1307,Z1307⟩,⟨Z2049,Z6116,Z2049,Z2049⟩,⟨(R (R Z2969 u60 60) u62 62),(R Z7249 u92 92),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4505 u62 62),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1513 u94 94),Z5236,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2228 107),Z6474,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3397,(R (R Z7386 u16 16) u122 122),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,(R (R Z7451 u92 92) u122 122),(R u65 Z24 65)⟩,⟨Z724,Z4554,Z724,Z724⟩,⟨Z1572,(R Z5275 u62 62),Z1572,Z1572⟩,⟨(R u107 Z2269 107),Z6713,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u84 Z181 84),Z3733,Z7803,(R u84 Z181 84)⟩,⟨(R u84 Z1018 84),Z4832,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1779,Z5632,Z1779,Z1779⟩,⟨(R u49 Z2505 49),(R Z6898 u55 55),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4042 u62 62),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1159 23),Z4985,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1963,(R Z5794 u62 62),Z1963,Z1963⟩,⟨(R u113 Z2720 113),(R Z7056 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z488,Z4228,Z488,Z488⟩,⟨(R (R Z1357 u92 92) u122 122),(R Z5128 u78 78),(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,⟨(R u56 Z2069 56),(R Z6248 u16 16),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u109 Z3137 109),(R Z7308 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3542,Z7574,(R u1 Z41 1)⟩,⟨Z774,Z4604,Z774,Z774⟩,⟨(R u63 Z1588 63),(R Z5441 u62 62),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u45 Z2310 45),(R Z6766 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3793,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1044 23),Z4861,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1840,(R Z5670 u62 62),Z1840,Z1840⟩,⟨(R u113 Z2521 113),(R Z6928 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z372,Z4084,Z372,Z372⟩,⟨Z1215,Z5013,Z1215,Z1215⟩,⟨Z1987,Z5982,Z1987,Z1987⟩,⟨(R Z2781 u120 120),(R Z7149 u55 55),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u43 Z521 43),Z4421,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1403,(R Z5150 u78 78),Z1403,Z1403⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6312 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u128 Z3306 128),(R Z7336 u16 16),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨Z88,Z3602,(R Z7640 u55 55),Z88⟩,⟨(R Z827 u78 78),Z4736,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u30 Z1626 30),Z5476,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 Z2327 109),Z6811,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z268,Z3831,Z268,Z268⟩,⟨Z1102,(R Z4896 u62 62),Z1102,Z1102⟩,⟨Z1870,Z5711,Z1870,Z1870⟩,⟨(R u113 Z2555 113),Z6967,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z391,(R Z4143 u78 78),Z391,Z391⟩,⟨Z1284,(R Z5049 u62 62),Z1284,Z1284⟩,⟨Z2026,Z6052,Z2026,Z2026⟩,⟨(R (R u56 (R Z2861 u55 55) 56) u64 64),Z7196,(R (R u56 (R Z2861 u55 55) 56) u64 64),(R (R u56 (R Z2861 u55 55) 56) u64 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4469,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u30 Z1467 30),(R Z5178 u78 78),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R Z2205 u122 122),Z6426,(R Z2205 u122 122),(R Z2205 u122 122)⟩,⟨Z3351,(R (R (R Z7360 u16 16) u92 92) u122 122),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z150,Z3654,(R Z7676 u122 122),Z150⟩,⟨(R u84 Z920 84),(R Z4761 u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1742,Z5600,Z1742,Z1742⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6844 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3883,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1131,Z4927,Z1131,Z1131⟩,⟨(R u45 Z1904 45),Z5755,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u56 Z2640 56),Z7011,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4196,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1312 30),(R Z5093 u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2053,Z6124,Z2053,Z2053⟩,⟨(R u63 (R u43 Z3011 43) 63),(R Z7269 u55 55),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R Z616 u92 92),Z4514,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1517 u94 94),(R Z5245 u62 62),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2233 107),(R Z6482 u55 55),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3417,(R (R Z7393 u16 16) u122 122),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3491,Z7475,(R u65 Z28 65)⟩,⟨(R (R Z749 u16 16) u47 47),Z4562,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u63 Z1576 63),Z5286,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u107 Z2273 107),(R Z6721 u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z185,Z3758,(R Z7820 u55 55),Z185⟩,⟨(R u84 Z1025 84),Z4839,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1784,(R Z5645 u62 62),Z1784,Z1784⟩,⟨(R u113 Z2509 113),Z6911,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z351 u87 87),Z4054,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1169 23),Z4992,(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z1970,Z5818,Z1970,Z1970⟩,⟨Z2734,(R (R Z7065 u16 16) u55 55),Z2734,Z2734⟩⟩,⟨⟨Z500,(R Z4246 u62 62),Z500,Z500⟩,⟨Z1362,(R Z5132 u78 78),Z1362,Z1362⟩,⟨Z2080,(R Z6269 u16 16),Z2080,Z2080⟩,⟨(R u109 Z3151 109),(R Z7320 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3557,Z7605,(R u1 Z45 1)⟩,⟨Z809,Z4632,Z809,Z809⟩,⟨(R u63 (R u23 Z1592 23) 63),Z5449,(R u63 (R u23 Z1592 23) 63),(R u63 (R u23 Z1592 23) 63)⟩,⟨(R u109 Z2314 109),(R Z6773 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3800,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1078,Z4868,Z1078,Z1078⟩,⟨Z1850,Z5681,Z1850,Z1850⟩,⟨(R u49 Z2525 49),Z6934,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z379 u16 16),Z4102,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u84 Z1238 84),(R Z5019 u62 62),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1991,Z6006,Z1991,Z1991⟩,⟨Z2785,(R Z7175 u16 16),Z2785,Z2785⟩⟩,⟨⟨(R u107 Z545 107),Z4426,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1409 u92 92),(R Z5157 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6334,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3318,(R (R Z7340 u16 16) u55 55),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3616,(R (R Z7649 u55 55) u92 92),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4743,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5486 u62 62),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2331 45),(R Z6819 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z273,Z3845,Z273,Z273⟩,⟨(R u30 Z1106 30),(R Z4909 u78 78),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1877,Z5720,Z1877,Z1877⟩,⟨(R u49 Z2579 49),Z6974,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z395,(R Z4150 u78 78),Z395,Z395⟩,⟨Z1292,(R Z5062 u78 78),Z1292,Z1292⟩,⟨Z2035,Z6072,Z2035,Z2035⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7217 u92 92),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),Z4475,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u30 Z1475 30),Z5210,(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u43 Z2214 43),(R Z6440 u55 55),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3359,(R Z7373 u16 16),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3675,(R Z7683 u122 122),(R Z162 u20 20)⟩,⟨(R u84 Z924 84),Z4772,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1754,Z5608,Z1754,Z1754⟩,⟨(R (R Z2457 u16 16) u47 47),Z6857,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨(R u23 Z306 23),Z3976,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1140,(R Z4935 u62 62),Z1140,Z1140⟩,⟨(R u109 Z1930 109),Z5762,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u84 Z2664 84),Z7018,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u65 Z440 65),Z4204,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1318 30),(R Z5097 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u56 Z2057 56),(R Z6170 u16 16),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7294 u16 16),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u45 Z625 45),Z4524,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u30 Z1524 30),Z5252,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u107 Z2237 107),(R (R Z6564 u92 92) u122 122),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3434,Z7419,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3454,Z7430,(R u1 Z12 1)⟩,⟨(R u109 Z659 109),Z4532,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 Z1533 30),Z5263,(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨Z2242,(R Z6620 u55 55),Z2242,Z2242⟩⟩,⟨⟨Z172,Z3707,(R (R Z7746 u92 92) u122 122),Z172⟩,⟨Z936,Z4801,Z936,Z936⟩,⟨Z1770,(R Z5615 u62 62),Z1770,Z1770⟩,⟨(R u128 Z2477 128),Z6869,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z328,Z4004,Z328,Z328⟩,⟨(R Z1147 u94 94),Z4960,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1950,(R Z5772 u62 62),Z1950,Z1950⟩,⟨(R u49 Z2688 49),Z7027,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z471,Z4212,Z471,Z471⟩,⟨(R u30 Z1324 30),(R Z5118 u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2062,(R Z6234 u16 16),Z2062,Z2062⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7300 u16 16),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,(R Z7519 u55 55),(R u65 Z34 65)⟩,⟨Z755,Z4572,Z755,Z755⟩,⟨(R u63 (R u23 Z1581 23) 63),(R Z5301 u62 62),(R u63 (R u23 Z1581 23) 63),(R u63 (R u23 Z1581 23) 63)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6736,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3763,(R Z7843 u55 55),(R u1 Z195 1)⟩,⟨(R (R u84 Z1036 84) u92 92),Z4849,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R u107 Z1818 107),Z5658,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2514 113),(R Z6919 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z357,Z4073,Z357,Z357⟩,⟨(R (R u23 Z1174 23) u55 55),Z5002,(R (R u23 Z1174 23) u55 55),(R (R u23 Z1174 23) u55 55)⟩,⟨Z1980,(R Z5845 u62 62),Z1980,Z1980⟩,⟨Z2768,Z7111,Z2768,Z2768⟩⟩,⟨⟨(R Z508 u78 78),Z4331,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1385,(R Z5140 u78 78),Z1385,Z1385⟩,⟨Z2090,(R Z6280 u16 16),Z2090,Z2090⟩,⟨(R (R u63 (R (R Z3232 u47 47) u55 55) 63) u64 64),(R Z7326 u16 16),(R (R u63 (R (R Z3232 u47 47) u55 55) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u55 55) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3581,Z7613,(R u65 Z66 65)⟩,⟨Z820,Z4676,Z820,Z820⟩,⟨(R Z1619 u87 87),(R Z5462 u62 62),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2320 109),Z6787,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z258,Z3817,Z258,Z258⟩,⟨Z1093,Z4878,Z1093,Z1093⟩,⟨Z1859,(R Z5691 u62 62),Z1859,Z1859⟩,⟨(R u49 Z2530 49),(R Z6956 u55 55),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z384,(R Z4124 u78 78),Z384,Z384⟩,⟨Z1254,Z5031,Z1254,Z1254⟩,⟨Z1996,Z6034,Z1996,Z1996⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),(R Z7182 u16 16),(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u107 Z556 107),Z4449,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1419,(R Z5165 u78 78),Z1419,Z1419⟩,⟨Z2176,Z6402,Z2176,Z2176⟩,⟨Z3325,(R (R Z7350 u16 16) u55 55),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3635,Z7667,(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4753 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1672 u92 92) u94 94),Z5587,(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u109 Z2356 109),(R Z6826 u55 55),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z286,Z3861,Z286,Z286⟩,⟨Z1114,(R Z4914 u78 78),Z1114,Z1114⟩,⟨Z1885,Z5732,Z1885,Z1885⟩,⟨(R u113 Z2605 113),(R Z6979 u55 55),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z400,(R Z4164 u78 78),Z400,Z400⟩,⟨Z1304,(R Z5067 u78 78),Z1304,Z1304⟩,⟨Z2046,Z6088,Z2046,Z2046⟩,⟨(R u113 Z2937 113),Z7234,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z602,Z4492,Z602,Z602⟩,⟨Z1507,Z5217,Z1507,Z1507⟩,⟨(R (R u43 Z2225 43) u47 47),Z6464,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z3392,(R Z7383 u16 16),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,(R Z7442 u122 122),(R u65 Z21 65)⟩,⟨(R Z665 u78 78),(R Z4546 u62 62),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R u30 Z1542 30) u62 62),Z5270,(R (R u30 Z1542 30) u62 62),(R (R u30 Z1542 30) u62 62)⟩,⟨(R u43 Z2247 43),(R Z6680 u55 55),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u84 Z177 84),Z3715,(R Z7755 u92 92),(R u84 Z177 84)⟩,⟨(R u84 Z972 84),Z4826,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1775,Z5626,Z1775,Z1775⟩,⟨(R u49 Z2490 49),(R Z6885 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z335,Z4012,Z335,Z335⟩,⟨(R u23 Z1153 23),Z4980,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1959,Z5789,Z1959,Z1959⟩,⟨(R u113 Z2714 113),Z7040,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z480,Z4216,Z480,Z480⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5122 u78 78),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u56 Z2066 56),(R Z6242 u16 16),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u63 (R u45 Z3117 45) 63),(R (R Z7304 u16 16) u55 55),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3536,Z7571,(R u1 Z38 1)⟩,⟨Z764,(R Z4584 u62 62),Z764,Z764⟩,⟨(R u63 Z1585 63),Z5433,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u45 Z2307 45),(R Z6754 u92 92),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3769,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u84 Z1040 84) u92 92),(R Z4857 u62 62),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R u107 Z1830 107),Z5665,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2518 113),(R Z6925 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z365,Z4077,Z365,Z365⟩,⟨(R u23 Z1209 23),Z5007,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1984,Z5976,Z1984,Z1984⟩,⟨Z2778,(R Z7116 u122 122),Z2778,Z2778⟩⟩,⟨⟨Z512,(R Z4361 u62 62),Z512,Z512⟩,⟨Z1399,(R (R Z5146 u62 62) u78 78),Z1399,Z1399⟩,⟨(R Z2099 u120 120),Z6300,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u63 (R (R Z3237 u47 47) u55 55) 63),(R (R Z7330 u16 16) u122 122),(R u63 (R (R Z3237 u47 47) u55 55) 63),(R u63 (R (R Z3237 u47 47) u55 55) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3598,(R Z7628 u122 122),(R u65 Z70 65)⟩,⟨(R Z824 u78 78),(R Z4703 u62 62),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R Z1623 u87 87) u127 127),Z5467,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u109 Z2324 109),Z6806,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z263,Z3828,Z263,Z263⟩,⟨(R u30 Z1097 30),(R Z4887 u62 62),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1864,Z5708,Z1864,Z1864⟩,⟨(R u113 Z2551 113),Z6964,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z388,(R Z4140 u78 78),Z388,Z388⟩,⟨Z1278,(R Z5040 u62 62),Z1278,Z1278⟩,⟨(R (R Z2020 u47 47) u55 55),Z6044,(R (R Z2020 u47 47) u55 55),(R (R Z2020 u47 47) u55 55)⟩,⟨(R u56 Z2853 56),Z7190,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z565,(R Z4461 u62 62),Z565,Z565⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5172 u78 78),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R Z2202 u122 122),Z6418,(R Z2202 u122 122),(R Z2202 u122 122)⟩,⟨Z3337,(R (R Z7357 u16 16) u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,Z7673,(R u65 Z130 65)⟩,⟨(R Z906 u20 20),(R Z4758 u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5593,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2361 109),(R Z6841 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3880,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1125,Z4924,Z1125,Z1125⟩,⟨Z1889,(R Z5745 u62 62),Z1889,Z1889⟩,⟨(R u113 Z2617 113),(R Z6997 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z404,(R Z4172 u78 78),Z404,Z404⟩,⟨(R u30 Z1308 30),(R Z5090 u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2050,Z6118,Z2050,Z2050⟩,⟨(R Z2971 u62 62),(R Z7251 u92 92),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z613,(R Z4506 u62 62),Z613,Z613⟩,⟨(R Z1514 u94 94),Z5237,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2229 107),Z6476,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3399,(R Z7388 u16 16),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,Z7464,(R u65 Z25 65)⟩,⟨(R (R Z746 u16 16) u47 47),Z4556,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1573,Z5277,Z1573,Z1573⟩,⟨(R u107 Z2270 107),(R Z6715 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z182,Z3735,Z7804,Z182⟩,⟨(R u84 Z1019 84),Z4833,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1780,(R Z5636 u62 62),Z1780,Z1780⟩,⟨(R u113 Z2506 113),(R Z6901 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z348,(R Z4044 u62 62),Z348,Z348⟩,⟨(R u23 Z1160 23),Z4986,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1964,Z5797,Z1964,Z1964⟩,⟨(R u113 Z2725 113),(R Z7060 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z489,Z4232,Z489,Z489⟩,⟨(R (R (R Z1359 u92 92) u94 94) u122 122),(R Z5129 u78 78),(R (R (R Z1359 u92 92) u94 94) u122 122),(R (R (R Z1359 u92 92) u94 94) u122 122)⟩,⟨Z2076,(R (R Z6256 u16 16) u92 92),Z2076,Z2076⟩,⟨(R u109 Z3139 109),(R Z7314 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3543,(R Z7576 u122 122),(R u1 Z42 1)⟩,⟨Z775,(R Z4616 u62 62),Z775,Z775⟩,⟨(R u23 Z1589 23),Z5443,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u45 Z2311 45),(R Z6767 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1067,Z4862,Z1067,Z1067⟩,⟨Z1841,Z5674,Z1841,Z1841⟩,⟨Z2522,(R (R Z6929 u16 16) u55 55),Z2522,Z2522⟩⟩,⟨⟨(R Z375 u16 16),Z4088,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u56 Z1216 56),Z5014,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1988,Z5984,Z1988,Z1988⟩,⟨(R Z2782 u120 120),Z7159,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u43 Z522 43),Z4422,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1404,(R Z5151 u78 78),Z1404,Z1404⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6320,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R Z7337 u16 16),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,(R Z7644 u92 92),(R u1 Z89 1)⟩,⟨(R Z829 u78 78),Z4739,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u30 Z1627 30),(R Z5479 u62 62),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2328 109),Z6812,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z269,Z3832,Z269,Z269⟩,⟨(R u30 Z1103 30),(R Z4904 u78 78),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1874,Z5712,Z1874,Z1874⟩,⟨(R u113 Z2558 113),(R Z6968 u55 55),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z392,(R Z4144 u78 78),Z392,Z392⟩,⟨Z1286,(R Z5058 u78 78),Z1286,Z1286⟩,⟨Z2028,Z6054,Z2028,Z2028⟩,⟨(R (R u56 (R Z2862 u55 55) 56) u64 64),Z7198,(R (R u56 (R Z2862 u55 55) 56) u64 64),(R (R u56 (R Z2862 u55 55) 56) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4472,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 Z1468 30),(R (R Z5181 u62 62) u78 78),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R Z2206 u122 122),Z6430,(R Z2206 u122 122),(R Z2206 u122 122)⟩,⟨Z3352,(R Z7370 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z152,Z3656,Z7678,Z152⟩,⟨(R u84 Z921 84),(R Z4762 u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1743,Z5602,Z1743,Z1743⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6845 u55 55) u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z299 u78 78),Z3884,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1133,Z4929,Z1133,Z1133⟩,⟨(R u109 Z1918 109),Z5756,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7012,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z429,Z4201,Z429,Z429⟩,⟨(R u30 Z1313 30),(R Z5094 u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2054,(R Z6132 u92 92),Z2054,Z2054⟩,⟨(R u63 (R u43 Z3016 43) 63),(R Z7275 u55 55),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨(R Z617 u92 92),Z4516,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u30 Z1520 30),Z5247,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u107 Z2234 107),(R Z6484 u55 55),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3418,Z7411,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3493,(R Z7477 u122 122),(R u65 Z29 65)⟩,⟨(R Z750 u47 47),Z4564,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u23 Z1577 23),Z5287,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6723,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩⟩,⟨⟨(R u84 Z186 84),Z3759,(R Z7821 u122 122),(R u84 Z186 84)⟩,⟨(R u84 Z1027 84),Z4841,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u43 Z1789 43),Z5653,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2510 113),Z6913,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z352 u87 87),Z4056,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R u23 Z1170 23) u55 55),Z4995,(R (R u23 Z1170 23) u55 55),(R (R u23 Z1170 23) u55 55)⟩,⟨Z1972,Z5823,Z1972,Z1972⟩,⟨(R u56 Z2737 56),(R Z7092 u55 55),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z501,(R Z4248 u62 62),Z501,Z501⟩,⟨Z1365,(R Z5133 u78 78),Z1365,Z1365⟩,⟨Z2082,(R Z6270 u16 16),Z2082,Z2082⟩,⟨(R Z3153 u127 127),(R Z7321 u16 16),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,Z7607,(R u65 Z62 65)⟩,⟨Z810,(R Z4644 u62 62),Z810,Z810⟩,⟨Z1599,(R Z5452 u62 62),Z1599,Z1599⟩,⟨(R u109 Z2315 109),(R Z6775 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z244,Z3810,Z244,Z244⟩,⟨Z1088,Z4870,Z1088,Z1088⟩,⟨Z1851,Z5682,Z1851,Z1851⟩,⟨(R u49 Z2526 49),Z6938,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z380,Z4104,Z380,Z380⟩,⟨(R u84 Z1239 84),Z5022,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1992,Z6008,Z1992,Z1992⟩,⟨(R Z2786 u120 120),(R Z7176 u16 16),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u107 Z547 107),Z4427,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1410 u92 92),(R Z5158 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6336,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3320,(R (R Z7341 u16 16) u122 122),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,Z7660,(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4745,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1659,(R Z5492 u62 62),Z1659,Z1659⟩,⟨(R u45 Z2333 45),Z6822,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z276,Z3847,Z276,Z276⟩,⟨(R u30 Z1109 30),(R Z4910 u78 78),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1878,(R Z5723 u62 62),Z1878,Z1878⟩,⟨(R u49 Z2591 49),Z6975,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z396,(R Z4152 u78 78),Z396,Z396⟩,⟨Z1293,(R Z5063 u78 78),Z1293,Z1293⟩,⟨Z2038,Z6078,Z2038,Z2038⟩,⟨Z2893,Z7227,Z2893,Z2893⟩⟩,⟨⟨(R Z591 u16 16),Z4476,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1503,Z5211,Z1503,Z1503⟩,⟨(R u43 Z2216 43),(R Z6442 u122 122),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3372,(R (R Z7374 u16 16) u55 55),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3680,(R (R Z7685 u55 55) u122 122),(R Z164 u20 20)⟩,⟨Z926,Z4774,Z926,Z926⟩,⟨Z1755,Z5609,Z1755,Z1755⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6858,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u23 Z308 23),(R Z3978 u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R Z1142 u94 94),Z4953,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u109 Z1931 109),Z5763,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7022,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4206,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 Z1319 30),(R (R Z5100 u62 62) u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2058,Z6174,Z2058,Z2058⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7295 u16 16),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u45 Z627 45),Z4528,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u30 Z1525 30),Z5253,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u107 Z2238 107),Z6606,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3437,(R Z7420 u55 55),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3456,(R Z7431 u55 55),(R u1 Z18 1)⟩,⟨(R u109 Z660 109),Z4534,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u30 Z1536 30),(R Z5266 u62 62),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u43 Z2243 43),(R Z6624 u122 122),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R u84 Z173 84),Z3708,(R Z7748 u92 92),(R u84 Z173 84)⟩,⟨(R Z960 u20 20),Z4803,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1771,Z5617,Z1771,Z1771⟩,⟨(R u128 Z2480 128),Z6870,(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z330,Z4005,Z330,Z330⟩,⟨(R u23 Z1149 23),Z4961,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1953,Z5774,Z1953,Z1953⟩,⟨(R u113 Z2708 113),(R Z7031 u55 55),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z472,Z4213,Z472,Z472⟩,⟨(R u30 Z1325 30),(R Z5119 u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u56 Z2063 56),(R Z6236 u16 16),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7301 u16 16),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩⟩,⟨⟨⟨Z35,Z3506,(R Z7543 u55 55),Z35⟩,⟨Z756,(R Z4581 u62 62),Z756,Z756⟩,⟨(R u63 Z1582 63),(R Z5305 u62 62),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u45 Z2299 45),(R Z6738 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3764,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u84 Z1037 84) u92 92),Z4851,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R u107 Z1819 107),(R Z5661 u62 62),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2515 113),(R Z6920 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z359,Z4074,Z359,Z359⟩,⟨Z1201,Z5003,Z1201,Z1201⟩,⟨Z1981,(R Z5855 u62 62),Z1981,Z1981⟩,⟨Z2769,Z7112,Z2769,Z2769⟩⟩,⟨⟨Z509,Z4332,Z509,Z509⟩,⟨Z1386,(R Z5141 u78 78),Z1386,Z1386⟩,⟨Z2093,(R (R Z6282 u16 16) u55 55),Z2093,Z2093⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),(R Z7327 u16 16),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3582,Z7618,(R u65 Z67 65)⟩,⟨Z821,(R Z4686 u62 62),Z821,Z821⟩,⟨(R (R Z1620 u87 87) u127 127),Z5464,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u109 Z2321 109),Z6789,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z260,Z3823,Z260,Z260⟩,⟨(R Z1094 u87 87),(R Z4881 u62 62),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1860,Z5693,Z1860,Z1860⟩,⟨(R u49 Z2531 49),Z6959,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z385,(R Z4130 u78 78),Z385,Z385⟩,⟨Z1255,(R Z5034 u62 62),Z1255,Z1255⟩,⟨Z2000,(R Z6038 u16 16),Z2000,Z2000⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),(R Z7184 u16 16),(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u107 Z557 107),Z4450,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1425,(R Z5166 u78 78),Z1425,Z1425⟩,⟨Z2177,Z6404,Z2177,Z2177⟩,⟨Z3326,(R (R Z7351 u16 16) u122 122),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,Z7668,(R u65 Z126 65)⟩,⟨Z883,(R Z4755 u78 78),Z883,Z883⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5588,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2357 109),(R Z6829 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z289,Z3866,Z289,Z289⟩,⟨(R u30 Z1115 30),(R Z4915 u78 78),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1886,(R Z5736 u62 62),Z1886,Z1886⟩,⟨(R u113 Z2612 113),(R Z6980 u122 122),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z401,(R Z4166 u78 78),Z401,Z401⟩,⟨Z1305,(R Z5068 u78 78),Z1305,Z1305⟩,⟨Z2047,(R Z6092 u55 55),Z2047,Z2047⟩,⟨(R Z2942 u122 122),(R Z7235 u55 55),(R Z2942 u122 122),(R Z2942 u122 122)⟩⟩,⟨⟨Z604,Z4494,Z604,Z604⟩,⟨Z1509,(R Z5220 u62 62),Z1509,Z1509⟩,⟨(R u107 Z2226 107),Z6466,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3393,(R Z7384 u16 16),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,(R Z7447 u92 92),(R u65 Z22 65)⟩,⟨(R u30 Z688 30),(R Z4547 u62 62),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R (R u30 Z1544 30) u62 62),Z5271,(R (R u30 Z1544 30) u62 62),(R (R u30 Z1544 30) u62 62)⟩,⟨(R u43 Z2249 43),(R Z6692 u55 55),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z178,Z3716,Z7797,Z178⟩,⟨(R Z988 u87 87),Z4827,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1777,Z5627,Z1777,Z1777⟩,⟨(R u49 Z2496 49),Z6889,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z341,Z4020,Z341,Z341⟩,⟨(R u23 Z1154 23),Z4981,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1960,Z5790,Z1960,Z1960⟩,⟨(R u113 Z2718 113),Z7041,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z484,Z4220,Z484,Z484⟩,⟨(R (R (R Z1355 u92 92) u94 94) u122 122),(R (R Z5125 u62 62) u78 78),(R (R (R Z1355 u92 92) u94 94) u122 122),(R (R (R Z1355 u92 92) u94 94) u122 122)⟩,⟨Z2067,(R Z6244 u16 16),Z2067,Z2067⟩,⟨(R u63 (R u45 Z3119 45) 63),(R (R Z7305 u16 16) u122 122),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3538,Z7572,(R u1 Z39 1)⟩,⟨Z772,Z4600,Z772,Z772⟩,⟨(R u23 Z1586 23),Z5435,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u45 Z2308 45),Z6757,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3773,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u84 Z1041 84) u92 92),Z4859,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1833,Z5666,Z1833,Z1833⟩,⟨(R u113 Z2519 113),(R Z6926 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z366,Z4079,Z366,Z366⟩,⟨(R u56 (R u23 Z1210 23) 56),(R Z5010 u62 62),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z1985,Z5978,Z1985,Z1985⟩,⟨Z2779,(R Z7125 u55 55),Z2779,Z2779⟩⟩,⟨⟨(R u43 Z516 43),(R Z4362 u62 62),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1400,(R Z5148 u78 78),Z1400,Z1400⟩,⟨(R Z2100 u120 120),Z6302,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R (R Z7333 u16 16) u92 92),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3599,(R Z7633 u92 92),(R u65 Z71 65)⟩,⟨(R Z825 u78 78),(R Z4704 u62 62),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R Z1624 u87 87) u127 127),Z5468,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u109 Z2325 109),(R Z6808 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z265,Z3829,Z265,Z265⟩,⟨(R u30 Z1100 30),Z4889,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1866,Z5709,Z1866,Z1866⟩,⟨(R u113 Z2552 113),Z6965,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z389,(R Z4141 u78 78),Z389,Z389⟩,⟨Z1281,Z5042,Z1281,Z1281⟩,⟨(R (R Z2021 u47 47) u55 55),Z6048,(R (R Z2021 u47 47) u55 55),(R (R Z2021 u47 47) u55 55)⟩,⟨(R u56 Z2856 56),Z7191,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z573,(R Z4463 u62 62),Z573,Z573⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z5173 u78 78),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2203,Z6420,Z2203,Z2203⟩,⟨Z3339,(R (R Z7358 u16 16) u92 92),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z139,Z3652,Z7674,Z139⟩,⟨(R Z907 u20 20),(R Z4759 u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5596 u62 62),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2363 109),(R Z6842 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z296,Z3881,Z296,Z296⟩,⟨Z1127,Z4925,Z1127,Z1127⟩,⟨Z1890,Z5753,Z1890,Z1890⟩,⟨Z2626,Z7009,Z2626,Z2626⟩⟩,⟨⟨Z405,(R (R Z4182 u62 62) u78 78),Z405,Z405⟩,⟨Z1309,(R Z5091 u78 78),Z1309,Z1309⟩,⟨Z2051,Z6120,Z2051,Z2051⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7254 u55 55) u92 92),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4507 u62 62),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1515 u94 94),Z5241,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2230 107),Z6478,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3403,(R (R Z7389 u16 16) u55 55),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,Z7468,(R u65 Z26 65)⟩,⟨(R (R Z747 u16 16) u47 47),Z4558,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u23 Z1574 23),Z5280,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6718,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩⟩,⟨⟨(R u84 Z183 84),Z3738,(R Z7805 u55 55),(R u84 Z183 84)⟩,⟨(R u84 Z1021 84),(R Z4836 u62 62),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1781,Z5638,Z1781,Z1781⟩,⟨(R u113 Z2507 113),Z6904,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4050 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1162 23),(R Z4989 u62 62),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1965,(R Z5805 u62 62),Z1965,Z1965⟩,⟨(R u113 Z2726 113),(R Z7062 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z495,Z4234,Z495,Z495⟩,⟨Z1360,(R Z5130 u78 78),Z1360,Z1360⟩,⟨Z2077,(R Z6264 u16 16),Z2077,Z2077⟩,⟨(R u109 Z3141 109),(R Z7316 u16 16),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3553,(R Z7585 u55 55),(R u1 Z43 1)⟩,⟨Z776,Z4626,Z776,Z776⟩,⟨(R u63 (R u23 Z1590 23) 63),Z5444,(R u63 (R u23 Z1590 23) 63),(R u63 (R u23 Z1590 23) 63)⟩,⟨(R (R u45 Z2312 45) u47 47),(R (R Z6769 u16 16) u92 92),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩⟩,⟨⟨(R u65 Z233 65),Z3797,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1076,Z4863,Z1076,Z1076⟩,⟨Z1847,Z5675,Z1847,Z1847⟩,⟨(R u49 Z2523 49),(R (R Z6930 u16 16) u122 122),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z377 u16 16),Z4096,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u56 Z1217 56),Z5015,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1989,Z6000,Z1989,Z1989⟩,⟨(R Z2783 u120 120),(R Z7160 u55 55),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u43 Z531 43),Z4423,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1407 u92 92),(R Z5152 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6326,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u128 (R (R Z3314 u120 120) u127 127) 128),(R Z7338 u16 16),(R u128 (R (R Z3314 u120 120) u127 127) 128),(R u128 (R (R Z3314 u120 120) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R Z7646 u92 92),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4740,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1630,Z5482,Z1630,Z1630⟩,⟨Z2329,Z6813,Z2329,Z2329⟩⟩,⟨⟨Z270,Z3842,Z270,Z270⟩,⟨(R u30 Z1104 30),(R Z4906 u78 78),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1875,(R Z5715 u62 62),Z1875,Z1875⟩,⟨(R Z2574 u122 122),(R Z6969 u122 122),(R Z2574 u122 122),(R Z2574 u122 122)⟩⟩,⟨⟨Z393,(R Z4146 u78 78),Z393,Z393⟩,⟨Z1287,(R Z5060 u78 78),Z1287,Z1287⟩,⟨Z2029,Z6056,Z2029,Z2029⟩,⟨(R (R u56 (R Z2864 u55 55) 56) u64 64),(R Z7200 u122 122),(R (R u56 (R Z2864 u55 55) 56) u64 64),(R (R u56 (R Z2864 u55 55) 56) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4473,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u30 Z1471 30),(R (R Z5185 u62 62) u78 78),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u43 Z2212 43),Z6434,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3353,(R Z7371 u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z156,Z3671,(R Z7679 u55 55),Z156⟩,⟨(R u84 Z922 84),(R Z4763 u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1746,Z5603,Z1746,Z1746⟩,⟨Z2435,(R (R Z6846 u92 92) u122 122),Z2435,Z2435⟩⟩,⟨⟨Z300,Z3885,Z300,Z300⟩,⟨Z1134,Z4931,Z1134,Z1134⟩,⟨(R u109 Z1924 109),(R Z5759 u62 62),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 Z2662 124),(R Z7013 u55 55),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4202,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1314 30),(R Z5095 u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u56 Z2055 56),Z6140,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z7280 u55 55),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨Z618,Z4520,Z618,Z618⟩,⟨(R u30 Z1521 30),Z5248,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u107 Z2235 107),(R Z6540 u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3432,Z7415,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3495,(R Z7498 u55 55),(R u65 Z30 65)⟩,⟨Z751,Z4566,Z751,Z751⟩,⟨Z1578,(R Z5290 u62 62),Z1578,Z1578⟩,⟨(R u107 Z2275 107),Z6725,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R u84 Z187 84),Z3760,Z7833,(R u84 Z187 84)⟩,⟨(R u84 Z1028 84),Z4843,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u43 Z1801 43),Z5654,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2511 113),(R Z6914 u55 55),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z353,Z4064,Z353,Z353⟩,⟨(R (R u23 Z1171 23) u55 55),Z4996,(R (R u23 Z1171 23) u55 55),(R (R u23 Z1171 23) u55 55)⟩,⟨Z1975,(R Z5826 u62 62),Z1975,Z1975⟩,⟨(R u56 Z2746 56),Z7100,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z505,Z4328,Z505,Z505⟩,⟨Z1368,(R (R Z5136 u62 62) u78 78),Z1368,Z1368⟩,⟨Z2084,(R Z6272 u16 16),Z2084,Z2084⟩,⟨(R u128 Z3186 128),(R (R Z7322 u16 16) u92 92),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,Z7608,(R u65 Z63 65)⟩,⟨Z811,Z4652,Z811,Z811⟩,⟨Z1601,Z5454,Z1601,Z1601⟩,⟨(R u109 Z2316 109),(R (R Z6776 u16 16) u55 55),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z247,Z3811,Z247,Z247⟩,⟨(R Z1089 u87 87),Z4871,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1853,(R Z5685 u62 62),Z1853,Z1853⟩,⟨(R u49 Z2527 49),Z6940,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z381,(R Z4114 u62 62),Z381,Z381⟩,⟨Z1241,Z5024,Z1241,Z1241⟩,⟨Z1993,(R Z6018 u55 55),Z1993,Z1993⟩,⟨(R (R Z2834 u120 120) u127 127),(R Z7177 u16 16),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨(R u107 Z548 107),Z4428,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1411 u92 92),(R Z5159 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2155,(R Z6340 u55 55),Z2155,Z2155⟩,⟨Z3322,(R Z7345 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,Z7661,(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4746,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u128 Z1660 128),Z5494,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u45 Z2334 45),Z6823,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z277,Z3848,Z277,Z277⟩,⟨(R u30 Z1110 30),(R Z4911 u78 78),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1879,Z5726,Z1879,Z1879⟩,⟨(R u113 Z2602 113),Z6976,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z397,(R Z4154 u78 78),Z397,Z397⟩,⟨Z1299,(R Z5064 u78 78),Z1299,Z1299⟩,⟨Z2041,Z6080,Z2041,Z2041⟩,⟨(R u49 Z2895 49),(R Z7228 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z592,Z4480,Z592,Z592⟩,⟨Z1504,Z5212,Z1504,Z1504⟩,⟨(R u43 Z2222 43),(R Z6454 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3373,(R Z7377 u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3684,(R Z7689 u92 92),(R Z165 u20 20)⟩,⟨Z927,Z4778,Z927,Z927⟩,⟨Z1756,Z5610,Z1756,Z1756⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6863,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z309,(R Z3980 u78 78),Z309,Z309⟩,⟨(R Z1143 u94 94),Z4954,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 Z1936 109),(R Z5766 u62 62),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u84 Z2670 84),Z7023,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u65 Z449 65),Z4208,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 Z1320 30),(R Z5115 u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u56 Z2059 56),Z6182,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7296 u16 16),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u45 Z628 45),Z4529,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u30 Z1527 30),(R Z5256 u62 62),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u107 Z2239 107),Z6608,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3439,Z7426,Z3439,Z3439⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41511 ok41511)
