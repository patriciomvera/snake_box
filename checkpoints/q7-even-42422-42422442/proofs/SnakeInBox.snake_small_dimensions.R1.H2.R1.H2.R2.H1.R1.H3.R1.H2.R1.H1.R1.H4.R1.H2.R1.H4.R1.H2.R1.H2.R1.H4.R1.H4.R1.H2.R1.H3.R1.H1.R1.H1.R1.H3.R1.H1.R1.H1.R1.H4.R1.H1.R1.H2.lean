import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s34939 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309933) (lf 1062947376379822130) (lf 90117)) (node (lf 57728185999397) (lf 11274616860) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035209) (lf 8265096213702441074752) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 8707709956493916209164) (lf 16040943819) (lf 16040943819))) (node (node (lf 7379454317793297612932) (lf 819741998096760862) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7449600043) (lf 8855211861385427648542) (lf 7449600043) (lf 7449600043)) (node (lf 15101206729) (lf 1062972117136277518) (lf 15101206729) (lf 15101206729)) (node (lf 132507191877809) (lf 801722101290909716) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 99516071190661) (lf 15033720928) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855638) (lf 7379562412976084877352) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 614427) (lf 116011631509572) (lf 614427) (lf 614427)) (node (lf 2089087) (lf 114359947362360) (lf 2089087) (lf 2089087))) (node (node (lf 88521357582479) (lf 6715389545532692463640) (lf 88521357582479) (lf 88521357582479)) (node (lf 139650863194270) (lf 9298239976024551850036) (lf 139650863194270) (lf 139650863194270)) (node (lf 1925315) (lf 9127264264) (lf 1925315) (lf 1925315)) (node (lf 3359031) (lf 11812519974) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597579) (lf 3391869) (lf 7674728343549600366652) (lf 1597579)) (node (lf 1044931881915957384) (lf 900819985864507420) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 13624713357) (lf 9372081006510169096264) (lf 13624713357) (lf 13624713357)) (node (lf 139104127639725) (lf 846773496498847758) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1155085) (lf 1135014319085289502) (lf 1155085) (lf 1155085)) (node (lf 1080969475564863656) (lf 7822239229252087496734) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 990910679573217428) (lf 116010423418930) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 68727329169461) (lf 1062930883705405460) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10268893331) (lf 1008911880586788928) (lf 10268893331) (lf 10268893331)) (node (lf 31339772715033) (lf 8264952087519248678956) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056347) (lf 950367286131720252) (lf 2056347) (lf 2056347)) (node (lf 3285391) (lf 114359947657296) (lf 3285391) (lf 3285391))) (node (node (lf 123158188531870) (lf 100065759117336) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115624304800) (lf 7600959378354602573878) (lf 106115624304800) (lf 106115624304800)) (node (lf 15638241445) (lf 792714907673067532) (lf 15638241445) (lf 15638241445)) (node (lf 3547567) (lf 846770192461004842) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 10200834072) (lf 8781587032269226901566) (lf 10000375941)) (node (lf 33538124849165) (lf 1008911876090232860) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695823) (lf 1004396184519131144) (lf 1695823) (lf 1695823)) (node (lf 8523751535) (lf 747685509006147604) (lf 8523751535) (lf 8523751535))) (node (node (lf 113810124955783) (lf 878307492533633076) (lf 113810124955783) (lf 113810124955783)) (node (lf 31339638579221) (lf 8855301933377975222302) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728711) (lf 122607359000612) (lf 1728711) (lf 1728711)) (node (lf 17114783927) (lf 846768000148668454) (lf 17114783927) (lf 17114783927))) (node (node (lf 10330573028832560988168) (lf 711652306021744664) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 68723570810909) (lf 9371873825534146887724) (lf 68723570810909) (lf 68723570810909)) (node (lf 778319) (lf 15839420524) (lf 778319) (lf 778319)) (node (lf 3375385) (lf 96768029556772) (lf 3375385) (lf 3375385))) (node (node (lf 88255274414894044026257412) (lf 8265006119719660945432) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14295801989) (lf 138551351017536) (lf 14295801989) (lf 14295801989)) (node (lf 9076870068535266164902) (lf 87970326413324) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375445) (lf 97868346490930) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1677795335) (lf 1335324) (lf 1677795335) (lf 1677795335)) (node (lf 130304007577765) (lf 1144037459110920220) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750412361) (lf 122604942196748) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144046262788341966) (lf 90169885884436) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1204243) (lf 1008906383028650038) (lf 1204243) (lf 1204243)) (node (lf 64324987297813) (lf 94569274638376) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973286937) (lf 122607359049770) (lf 5973286937) (lf 5973286937)) (node (lf 17114816747) (lf 97868347342898) (lf 17114816747) (lf 17114816747))) (node (node (lf 86871821664394) (lf 86871619387416) (lf 86871821664394) (lf 86871821664394)) (node (lf 35738356211743) (lf 138550545711156) (lf 35738356211743) (lf 35738356211743)) (node (lf 8302034753247350751392) (lf 96767761776648) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522847) (lf 7674692301558441803812) (lf 3522847) (lf 3522847))) (node (node (lf 100616656707719) (lf 9298239960631389061144) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259970569) (lf 139652204838996) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388457) (lf 8707628891700623392780) (lf 132506789388457) (lf 132506789388457)) (node (lf 3514795) (lf 104465416749118) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441009) (lf 103361878130744) (lf 77978150488493595035746308)) (node (lf 97318121824421) (lf 1134999473395925020) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262138234951729288) (lf 9298167925027583557696) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9224444023324234301610) (lf 107761535320076) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1006739467) (lf 10603749406) (lf 1006739467) (lf 1006739467)) (node (lf 7449403407) (lf 98966650126366) (lf 7449403407) (lf 7449403407)) (node (lf 1080987069898670280) (lf 116010289102868) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132506789224625) (lf 846758097833099284) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 810731505810817156) (lf 16107044931) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802505322675) (lf 8265042157312772997160) (lf 135802505322675) (lf 135802505322675)) (node (lf 1810643) (lf 129756533489772) (lf 1810643) (lf 1810643)) (node (lf 14093884494345342271550) (lf 855787294031331388) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 8191075032088930599054) (lf 8264916047727113371672) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738356260921) (lf 109963377180726) (lf 35738356260921) (lf 35738356260921)) (node (lf 8929278100447367282850) (lf 103363220307976) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178809) (lf 103365233573926) (lf 3178809) (lf 3178809)))) (node (node (node (lf 872488965) (lf 3506557) (lf 8560226102284798001212) (lf 872488965)) (node (lf 94569476931722) (lf 1144014369366392860) (lf 94569476931722) (lf 94569476931722)) (node (lf 14027366541) (lf 9298239990318203011150) (lf 14027366541) (lf 14027366541)) (node (lf 132507057823917) (lf 96766553653262) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9887652997285959254020) (lf 878307491728326696) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 92487031301390908245950482) (lf 105563719991326) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 974937) (lf 116011228725310) (lf 974937) (lf 974937)) (node (lf 13724936101521842143284) (lf 765702107344224292) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10671546515) (lf 1135014321366990912) (lf 10671546515) (lf 10671546515)) (node (lf 35737953443865) (lf 7600878308063751618604) (lf 35737953443865) (lf 35737953443865)) (node (lf 8389402717) (lf 14161510460) (lf 8389402717) (lf 8389402717)) (node (lf 3547567) (lf 1071986464424575084) (lf 3547567) (lf 3547567))) (node (node (lf 319523) (lf 9297978751853001097240) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 9298086854736732602422) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 81373255860236) (lf 7449944167) (lf 7449944167)) (node (lf 3260741) (lf 7010609518202224869418) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221666949) (lf 878307490654584856) (lf 12751634494) (lf 13221666949)) (node (lf 97318390292645) (lf 927851479636181020) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929432590) (lf 1004407179635572744) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523735143) (lf 87970862792724) (lf 8523735143) (lf 8523735143))) (node (node (lf 113260302033034) (lf 1008905279020490804) (lf 113260302033034) (lf 113260302033034)) (node (lf 29140480991253) (lf 8855337962174994251806) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023647) (lf 1004407181514620964) (lf 2023647) (lf 2023647)) (node (lf 2015448) (lf 1062940782262845478) (lf 2015448) (lf 2015448))) (node (node (lf 119307817394325) (lf 10200776728) (lf 119307817394325) (lf 119307817394325)) (node (lf 11658900734476825231388) (lf 100067638165556) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1827023) (lf 1826932) (lf 1827023) (lf 1827023)) (node (lf 3522841) (lf 1062946280089419812) (lf 3522841) (lf 3522841))) (node (node (lf 125906229469349) (lf 8265042148516679974936) (lf 125906229469349) (lf 125906229469349)) (node (lf 6912811079) (lf 123158724870216) (lf 6912811079) (lf 6912811079)) (node (lf 62129454227529) (lf 738667308461096972) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490133) (lf 11946819634) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4899282953) (lf 109964249595932) (lf 4899282953) (lf 4899282953)) (node (lf 103915460010125) (lf 6641584558137745408030) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223439) (lf 1071979316256817164) (lf 6510223439) (lf 6510223439)) (node (lf 62129856913489) (lf 6567806583544469602324) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013707411) (lf 1144021519950659638) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 100066832859176) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564368537) (lf 1044957720505810986) (lf 14564368537) (lf 14564368537)) (node (lf 68727329366077) (lf 129754184548460) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10478020865789331144716) (lf 7822131139562495524888) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 69823350956063) (lf 8265006135112823734324) (lf 69823350956063) (lf 69823350956063)) (node (lf 843877) (lf 936836692550746120) (lf 843877) (lf 843877)) (node (lf 3260709) (lf 8707718976887310499876) (lf 3260709) (lf 3260709))) (node (node (lf 1035927981128999074) (lf 810734797835190300) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 99135754491495030974873608) (lf 138554572243056) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16175145129) (lf 855780695619387404) (lf 16175145129) (lf 16175145129)) (node (lf 3260771) (lf 15570698344) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1335429) (lf 3178869) (lf 13153894456) (lf 1335429)) (node (lf 128104984289447) (lf 1144008871808172060) (lf 128104984289447) (lf 128104984289447)) (node (lf 7181295691) (lf 9372081002112122585152) (lf 7181295691) (lf 7181295691)) (node (lf 68727060930605) (lf 792714907807285262) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476770955) (lf 954870333990141982) (lf 11476770955) (lf 11476770955)) (node (lf 132503030833321) (lf 7822230222052832739358) (lf 132503030833321) (lf 132503030833321)) (node (lf 1990867) (lf 14161182740) (lf 1990867) (lf 1990867)) (node (lf 7852679219) (lf 9932570644) (lf 7852679219) (lf 7852679219))) (node (node (lf 954862087049461892) (lf 16912449603) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1107986125593821334) (lf 9298167911833444024360) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827019) (lf 1826992) (lf 1827019) (lf 1827019)) (node (lf 140204578824383) (lf 1062952876890751036) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8191210140077751713934) (lf 98966247473176) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926223028280) (lf 131953610063926) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852630117) (lf 107761266884616) (lf 7852630117) (lf 7852630117)) (node (lf 3277117) (lf 846773498377895978) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2483134469) (lf 3441023) (lf 127555966140476) (lf 2483134469)) (node (lf 128654337392778) (lf 14227767324) (lf 128654337392778) (lf 128654337392778)) (node (lf 15906414733) (lf 9371954912317672259668) (lf 15906414733) (lf 15906414733)) (node (lf 16980484325) (lf 7010609502809062080526) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171471) (lf 900814488306286627) (lf 1171471) (lf 1171471)) (node (lf 819754100241744018) (lf 123155906297886) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 581655) (lf 129756533358700) (lf 581655) (lf 581655)) (node (lf 8523800631) (lf 846766900637040676) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282159239) (lf 1135020366734786638) (lf 12282159239) (lf 12282159239)) (node (lf 35738221977645) (lf 113261241024556) (lf 35738221977645) (lf 35738221977645)) (node (lf 8389369885) (lf 14161526846) (lf 8389369885) (lf 8389369885)) (node (lf 3244301) (lf 792724804888477732) (lf 3244301) (lf 3244301))) (node (node (lf 1368227) (lf 113259898847256) (lf 1368227) (lf 1368227)) (node (lf 11953940559313576148996) (lf 9298167919530025418806) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040927463) (lf 96767761809420) (lf 16040927463) (lf 16040927463)) (node (lf 3424585) (lf 103365502009386) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11208302727) (lf 1134996726496591896) (lf 129757942218856) (lf 11208302727)) (node (lf 103915460059301) (lf 1008919572671741980) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405666967695) (lf 1071979315988381704) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735783) (lf 1071944682177413140) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5435940877) (lf 1135014320561684532) (lf 5435940877) (lf 5435940877)) (node (lf 33538930286613) (lf 9371873817837565493278) (lf 33538930286613) (lf 33538930286613)) (node (lf 2023575) (lf 14966620196) (lf 2023575) (lf 2023575)) (node (lf 2056315) (lf 801734202898137130) (lf 2056315) (lf 2056315))) (node (node (lf 972865490711134344) (lf 1008889885857382424) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 139100905971885) (lf 9297978767246163886132) (lf 139100905971885) (lf 139100905971885)) (node (lf 12986944728738600517712) (lf 792711608869699592) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473693) (lf 801730901410463780) (lf 3473693) (lf 3473693))) (node (node (lf 8412526040113757855906) (lf 8855364980474223640600) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13490512007) (lf 116562057658446) (lf 13490512007) (lf 13490512007)) (node (lf 13282128667113555558440) (lf 90169349013516) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3490135) (lf 1441848) (lf 3490135) (lf 3490135)))) (node (node (node (lf 110511187370119) (lf 131954482479132) (lf 110511187370119) (lf 110511187370119)) (node (lf 8707655931444491223180) (lf 8264898036627138740254) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7583965257) (lf 122606285078542) (lf 7583965257) (lf 7583965257)) (node (lf 1657386792662171728) (lf 801737500627714068) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 29139004497941) (lf 13087801408) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517749035156) (lf 105564391079976) (lf 99517749035156) (lf 99517749035156)) (node (lf 1777865) (lf 14966669354) (lf 1777865) (lf 1777865)) (node (lf 139105067180221) (lf 97867272749106) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10478164998020038557708) (lf 9371657641756916432920) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8523341855) (lf 8855337974269622157364) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 7010510420318724866056) (lf 1892581) (lf 1892581)) (node (lf 3211559) (lf 129753378816036) (lf 3211559) (lf 3211559))) (node (node (lf 1384489) (lf 927828389891653660) (lf 1384489) (lf 1384489)) (node (lf 128106595147973) (lf 8855337980866691924032) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 1071953477733564428) (lf 7449976939) (lf 7449976939)) (node (lf 3178857) (lf 15973351534) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 950328) (lf 1335431)) (node (lf 128104447385737) (lf 1135006070465789980) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772278987) (lf 9371900862525073948744) (lf 15772278987) (lf 15772278987)) (node (lf 139104396091627) (lf 10738581518) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624270987) (lf 1080971123556745246) (lf 13624270987) (lf 13624270987)) (node (lf 1080969475564863656) (lf 9371756724247253647390) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 102762089264516544363790356) (lf 122606687879206) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329415253) (lf 846758101591228436) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 2080579607) (lf 17046683715) (lf 2080579607) (lf 2080579607)) (node (lf 31339772813353) (lf 9372080988917983051816) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056403) (lf 129756532932664) (lf 2056403) (lf 2056403)) (node (lf 1148555359906676926) (lf 1062953976402378814) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 123708011454617) (lf 8264952076524132401176) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691323553) (lf 7822284278442500816950) (lf 106115691323553) (lf 106115691323553)) (node (lf 7852564517) (lf 9127755784) (lf 7852564517) (lf 7852564517)) (node (lf 3440961) (lf 96768432701482) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9463472261) (lf 107212584484888) (lf 7674728344649111994430) (lf 9463472261)) (node (lf 59926403964965) (lf 17046683676) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062963874826322060) (lf 1004379691844468744) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 9298240007368016167084) (lf 129751902421006) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5301854223) (lf 12080021539) (lf 5301854223) (lf 5301854223)) (node (lf 1089971177395601554) (lf 7379562407478526738462) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1827033) (lf 1826976) (lf 1827033) (lf 1827033)) (node (lf 2023607) (lf 765703206855852070) (lf 2023607) (lf 2023607))) (node (node (lf 31337759285257) (lf 1135030264486920288) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311917) (lf 138550008840236) (lf 68723839311917) (lf 68723839311917)) (node (lf 1810645) (lf 1062977069569114216) (lf 1810645) (lf 1810645)) (node (lf 3440913) (lf 7010528450110397169700) (lf 3440913) (lf 3440913))) (node (node (lf 29140078370853) (lf 138548666662936) (lf 29140078370853) (lf 29140078370853)) (node (lf 15369576645) (lf 113262583201856) (lf 15369576645) (lf 15369576645)) (node (lf 16040911047) (lf 882793497290637324) (lf 16040911047) (lf 16040911047)) (node (lf 3440975) (lf 114360618450986) (lf 3440975) (lf 3440975)))) (node (node (node (lf 11208417415) (lf 107214463729692) (lf 11208417415) (lf 11208417415)) (node (lf 130304812884139) (lf 1080980466318344220) (lf 130304812884139) (lf 130304812884139)) (node (lf 8191291231262545068174) (lf 1004393985764278284) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762366017742) (lf 6567779561946705330196) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1225023080049508360) (lf 13087719478) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 64325255864341) (lf 9371954882630858309662) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973385289) (lf 1004407181648838694) (lf 5973385289) (lf 5973385289)) (node (lf 17114833147) (lf 1044928582776586282) (lf 17114833147) (lf 17114833147))) (node (node (lf 1946378259) (lf 6198817661073102192664) (lf 1946378259) (lf 1946378259)) (node (lf 138551150149804) (lf 113261777895476) (lf 138551150149804) (lf 138551150149804)) (node (lf 1585320401457315920) (lf 81372987424776) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408159) (lf 90167738564644) (lf 3408159) (lf 3408159))) (node (node (lf 1368103) (lf 9371900836136794882072) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 139651802185806) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 765688906225369100) (lf 15638257865) (lf 15638257865)) (node (lf 3408225) (lf 1071960077219250236) (lf 3408225) (lf 3408225)))) (node (node (node (lf 110512261243017) (lf 810737553727979550) (lf 110512261243017) (lf 110512261243017)) (node (lf 4228210727) (lf 6715389548831227346974) (lf 4228210727) (lf 4228210727)) (node (lf 16174948559) (lf 122607358820366) (lf 16174948559) (lf 16174948559)) (node (lf 132507192107217) (lf 1062946279015677972) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 83418980840614172431630340) (lf 14227767331) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638441930791) (lf 123156577386536) (lf 34638441930791) (lf 34638441930791)) (node (lf 1007709) (lf 116011094638652) (lf 1007709) (lf 1007709)) (node (lf 139104999932092) (lf 97867273240626) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 10551960982613777399822) (lf 7379454317788934766616) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200551833759) (lf 8265096207105371308084) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925351) (lf 11812274184) (lf 1925351) (lf 1925351)) (node (lf 3162411) (lf 846773498109460518) (lf 3162411) (lf 3162411))) (node (node (lf 31338833174537) (lf 1134993975837704220) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455598217) (lf 8265069192104676802624) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846266603) (lf 855760899175546892) (lf 16846266603) (lf 16846266603)) (node (lf 3342697) (lf 11945836594) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 155653) (lf 3342701) (lf 11946328114) (lf 155653)) (node (lf 57727112224777) (lf 900812289282998300) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769540) (lf 9298113881832055013440) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943787) (lf 103363488743436) (lf 16040943787) (lf 16040943787))) (node (node (lf 900812294652502150) (lf 878301993499017246) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7449436175) (lf 9297933719155262193694) (lf 7449436175) (lf 7449436175)) (node (lf 16174948553) (lf 1071979316391034894) (lf 16174948553) (lf 16174948553)) (node (lf 132507057856721) (lf 7010564470111323176980) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 117108257235077) (lf 15033983072) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407757334) (lf 8265006128515753967656) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1007643) (lf 122608701276228) (lf 1007643) (lf 1007643)) (node (lf 14093884496544902529118) (lf 127554087092280) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 105014166282391) (lf 94568200896536) (lf 105014166282391) (lf 105014166282391)) (node (lf 1144019871287656606) (lf 9372026952319524274228) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1925283) (lf 7231970428395444469768) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 855775192826708006) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335443) (lf 3416479) (lf 8560172059089269456956) (lf 1335443)) (node (lf 1044931881915941000) (lf 927841584031383580) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 15906463885) (lf 9298113889528636407886) (lf 15906463885) (lf 15906463885)) (node (lf 15906726061) (lf 882802293517877262) (lf 15906726061) (lf 15906726061))) (node (node (lf 1946263563) (lf 1144003926154002462) (lf 1946263563) (lf 1946263563)) (node (lf 1466419) (lf 8264961087021922041886) (lf 1466419) (lf 1466419)) (node (lf 972894631594852500) (lf 14161281080) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 64328208916533) (lf 130851816718356) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 10671562903) (lf 1008913531800387648) (lf 10671562903) (lf 10671562903)) (node (lf 35737953542185) (lf 9371756731943835041836) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956932425629850) (lf 1062972120223285308) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326211) (lf 13959954512) (lf 3326211) (lf 3326211))) (node (node (lf 1008911880453079192) (lf 7084369463003828371480) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115624206496) (lf 9298059833138968330294) (lf 106115624206496) (lf 106115624206496)) (node (lf 15906676933) (lf 6567707499954620760076) (lf 15906676933) (lf 15906676933)) (node (lf 3178821) (lf 855777391849963562) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074117765) (lf 10939990040) (lf 127556100358206) (lf 11074117765)) (node (lf 59927477723173) (lf 1080969471201902620) (lf 59927477723173) (lf 59927477723173)) (node (lf 100949364644900102929465414) (lf 116010289004552) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584211023) (lf 765699907515662356) (lf 7584211023) (lf 7584211023))) (node (node (lf 86871016292486) (lf 954870335466537012) (lf 86871016292486) (lf 86871016292486)) (node (lf 64325255864371) (lf 9298023791147809767454) (lf 64325255864371) (lf 64325255864371)) (node (lf 2023635) (lf 122606552809508) (lf 2023635) (lf 2023635)) (node (lf 16577781943) (lf 855775199403425830) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573028832560971784) (lf 756688302966538264) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 68723570745373) (lf 8265096202707324796972) (lf 68723570745373) (lf 68723570745373)) (node (lf 1040479) (lf 15839518828) (lf 1040479) (lf 1040479)) (node (lf 3408153) (lf 846773497975242788) (lf 3408153) (lf 3408153))) (node (node (lf 99517413531813) (lf 9298023787849274884120) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670170696942895236) (lf 139650862661696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 10738565132) (lf 1908841) (lf 1908841)) (node (lf 3391829) (lf 846774598292176946) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1677795333) (lf 548892) (lf 1677795333) (lf 1677795333)) (node (lf 103915728511117) (lf 1135039055815114780) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843434569) (lf 950363984375562252) (lf 62127843434569) (lf 62127843434569)) (node (lf 1144045712696983758) (lf 747678905762365460) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 3422724115) (lf 1135007172595253302) (lf 3422724115) (lf 3422724115)) (node (lf 103915996995749) (lf 98967321215016) (lf 103915996995749) (lf 103915996995749)) (node (lf 15101272277) (lf 122606955462698) (lf 15101272277) (lf 15101272277)) (node (lf 1144052860663513322) (lf 11812470840) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 33537051025429) (lf 7084261376612771282968) (lf 33537051025429) (lf 33537051025429)) (node (lf 69823350956087) (lf 139650057355316) (lf 69823350956087) (lf 69823350956087)) (node (lf 1013431976714764448) (lf 801728703729385480) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178789) (lf 8707709969688055742500) (lf 3178789) (lf 3178789))) (node (node (lf 127005875314855) (lf 9372026936926361485336) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874249) (lf 131956428636256) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 93467883945996) (lf 15638241481) (lf 15638241481)) (node (lf 3539297) (lf 12752126014) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 12616958008) (lf 1106053)) (node (lf 92919941079177) (lf 1144006672784883740) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769480) (lf 9371954901322555981888) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941613) (lf 127552744914956) (lf 1941613) (lf 1941613))) (node (node (lf 2885787659) (lf 13087522846) (lf 2885787659) (lf 2885787659)) (node (lf 7449600015) (lf 7084360459103108497438) (lf 7449600015) (lf 7449600015)) (node (lf 696403) (lf 122607358869524) (lf 696403) (lf 696403)) (node (lf 1085498367919587536) (lf 855765297222058004) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 954846693886673028) (lf 16107724912) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 855784546461073558) (lf 9298059825442386935848) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810635) (lf 130856850423918) (lf 1810635) (lf 1810635)) (node (lf 115457101795695841518534718) (lf 882808891795603516) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8191210140627843104918) (lf 8855211858086892765208) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1441187619047702584) (lf 113261912113206) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 7231979435594699227144) (lf 7315726437) (lf 7315726437)) (node (lf 3211577) (lf 104464745218086) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1409359877) (lf 3359103) (lf 8707800054874742849596) (lf 1409359877)) (node (lf 128654404575394) (lf 12885426204) (lf 128654404575394) (lf 128654404575394)) (node (lf 14832771213) (lf 9372081009808703979598) (lf 14832771213) (lf 14832771213)) (node (lf 16980517101) (lf 11812323342) (lf 16980517101) (lf 16980517101))) (node (node (lf 11610988683) (lf 900827139132686376) (lf 11610988683) (lf 11610988683)) (node (lf 11289920812058490978322) (lf 109961766567966) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 729111) (lf 116011631378500) (lf 729111) (lf 729111)) (node (lf 2023543) (lf 96768030408740) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 1144021520621748288) (lf 12282159251) (lf 12282159251)) (node (lf 11511056563710617616424) (lf 9371765739143089799212) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 6510321693) (lf 14966816828) (lf 6510321693) (lf 6510321693)) (node (lf 3293449) (lf 15839002732) (lf 3293449) (lf 3293449))) (node (node (lf 352291) (lf 9371765728147973521432) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 8265096208204882935862) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 738678309214519308) (lf 7047274535) (lf 7047274535)) (node (lf 3293509) (lf 7231970447087142141994) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221798021) (lf 1008913529116033048) (lf 129755526299716) (lf 13221798021)) (node (lf 103915728511147) (lf 1080973869248479260) (lf 103915728511147) (lf 103915728511147)) (node (lf 100949364644899552838074382) (lf 1044957718224109576) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735119) (lf 846764700808478740) (lf 8523735119) (lf 8523735119))) (node (node (lf 113260302033030) (lf 1008913530995081268) (lf 113260302033030) (lf 113260302033030)) (node (lf 64324987412517) (lf 9298059819944828796958) (lf 64324987412517) (lf 64324987412517)) (node (lf 1826967) (lf 1044957720103157796) (lf 1826967) (lf 1826967)) (node (lf 16510681304) (lf 91270203473958) (lf 16510681304) (lf 16510681304))) (node (node (lf 720660063086346376) (lf 864774695634042904) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115557138605) (lf 7379517383576880857140) (lf 106115557138605) (lf 106115557138605)) (node (lf 2089183) (lf 720652915320127496) (lf 2089183) (lf 2089183)) (node (lf 3375389) (lf 96768030048292) (lf 3375389) (lf 3375389))) (node (node (lf 99517413499013) (lf 8855337958876459368472) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217785703672605851654) (lf 131954818023496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129453998121) (lf 6936714439023520940044) (lf 62129453998121) (lf 62129453998121)) (node (lf 3539285) (lf 104465416306744) (lf 3539285) (lf 3539285)))) (node (node (node (lf 40134926082057) (lf 116559171977244) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739076749) (lf 6715371534432717832222) (lf 130303739076749) (lf 130303739076749)) (node (lf 7583965263) (lf 14161117196) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695761) (lf 765693304271880212) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7748434236364146507923) (lf 12885426211) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 846776247694688404) (lf 8264961092519480180776) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15101272265) (lf 1062972119015325738) (lf 15101272265) (lf 15101272265)) (node (lf 14020088513050675216444) (lf 130853696176238) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10478164980977407000588) (lf 8264852997332330070040) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4228309023) (lf 8855301945472603127860) (lf 4228309023) (lf 4228309023)) (node (lf 942183) (lf 1044923083607834632) (lf 942183) (lf 942183)) (node (lf 3309861) (lf 8781505953182282924068) (lf 3309861) (lf 3309861))) (node (node (lf 1035920284480454790) (lf 819741997224149020) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 99135754527523827993837576) (lf 139654083887216) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 132506789159081) (lf 882802293383659532) (lf 132506789159081) (lf 132506789159081)) (node (lf 3309923) (lf 1071986465498316908) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1597573) (lf 3277173) (lf 129750157590584) (lf 1597573)) (node (lf 128104447402121) (lf 819754091852234780) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695947) (lf 9298086864632337252424) (lf 1695947) (lf 1695947)) (node (lf 110016824881924623630630956) (lf 96767761825806) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624254603) (lf 1008895937332641822) (lf 13624254603) (lf 13624254603)) (node (lf 132504104607917) (lf 8264952079822667284510) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728659) (lf 116009483894820) (lf 1728659) (lf 1728659)) (node (lf 16577880243) (lf 7010609506107596963860) (lf 16577880243) (lf 16577880243))) (node (node (lf 954862087250813060) (lf 16913031292) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1107989974220062870) (lf 9371954888128416448552) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056415) (lf 950362887414054962) (lf 2056415) (lf 2056415)) (node (lf 140204310388927) (lf 1071960076145508412) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 106113677910169) (lf 7379508360984463310872) (lf 106113677910169) (lf 106113677910169)) (node (lf 175926223011896) (lf 138550679928886) (lf 175926223011896) (lf 175926223011896)) (node (lf 7315693637) (lf 114358336749576) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 855780697632653354) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3473791) (lf 129754989428796) (lf 4630618117)) (node (lf 1417261) (lf 15033171996) (lf 1417261) (lf 1417261)) (node (lf 15906611341) (lf 9372026976508780085344) (lf 15906611341) (lf 15906611341)) (node (lf 139104127590573) (lf 103363622961166) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 122891) (lf 1144008874291871788) (lf 122891) (lf 122891)) (node (lf 1089971177462849698) (lf 131951999451166) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 974871) (lf 129757338665068) (lf 974871) (lf 974871)) (node (lf 2023667) (lf 1062939682751217700) (lf 2023667) (lf 2023667))) (node (node (lf 6715326495144419672198) (lf 1008922877850550356) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738221977629) (lf 116559775957036) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101305045) (lf 14966833214) (lf 15101305045) (lf 15101305045)) (node (lf 3293453) (lf 7010510435711887654948) (lf 3293453) (lf 3293453))) (node (node (lf 1400995) (lf 116558433779736) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 9371954895824997842998) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 801728703997820940) (lf 16577798375) (lf 16577798375)) (node (lf 3457353) (lf 8707718980185845383210) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13355786375) (lf 1135014318682636312) (lf 15972860014) (lf 13355786375)) (node (lf 95119232770189) (lf 1080977167783411740) (lf 95119232770189) (lf 95119232770189)) (node (lf 113813078204559) (lf 14161084424) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203907735759) (lf 87970863284244) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5435940873) (lf 1144013272338382900) (lf 5435940873) (lf 5435940873)) (node (lf 64325524332597) (lf 8265096195010743402526) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798002143725928598) (lf 1004396186532397094) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523849851) (lf 93469226237994) (lf 8523849851) (lf 8523849851))) (node (node (lf 972865490711117960) (lf 1080947480969052184) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 105565801316524) (lf 9371765743541136310324) (lf 105565801316524) (lf 105565801316524)) (node (lf 12986944728738600517712) (lf 720657313366704136) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490077) (lf 97867541135396) (lf 3490077) (lf 3490077))) (node (node (lf 8412490009117514285188) (lf 9298086838244058185752) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503843527) (lf 123159127523406) (lf 15503843527) (lf 15503843527)) (node (lf 13282160193960348811304) (lf 792724803277864972) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3359067) (lf 855787295105073212) (lf 3359067) (lf 3359067)))) (node (node (node (lf 110512261111943) (lf 138551552344092) (lf 110512261111943) (lf 110512261111943)) (node (lf 8707709976289488486540) (lf 8855193846986918133790) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7584096337) (lf 1004392886386851854) (lf 7584096337) (lf 7584096337)) (node (lf 1657386792662138960) (lf 96766955814932) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 46731190542357) (lf 13423370312) (lf 46731190542357) (lf 46731190542357)) (node (lf 103366241058964) (lf 109962437656616) (lf 103366241058964) (lf 103366241058964)) (node (lf 14564270233) (lf 116010423550002) (lf 14564270233) (lf 14564270233)) (node (lf 139104127525053) (lf 846774597218435122) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1302559) (lf 6641584554839210524696) (lf 1302559) (lf 1302559)) (node (lf 106115691372703) (lf 9298059832039456702516) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925349) (lf 91268592222216) (lf 1925349) (lf 1925349)) (node (lf 3260711) (lf 11006804004) (lf 3260711) (lf 3260711))) (node (node (lf 31338833174565) (lf 954849988058529820) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035271) (lf 9298059838636526469184) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315742763) (lf 96766419435532) (lf 7315742763) (lf 7315742763)) (node (lf 3211625) (lf 1441908) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 8707718990081450033212) (lf 1597575)) (node (lf 128104984289417) (lf 1144013269854748700) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893197963) (lf 9371954905720602493000) (lf 13893197963) (lf 13893197963)) (node (lf 16175177963) (lf 7010501416418004992014) (lf 16175177963) (lf 16175177963))) (node (node (lf 11476885643) (lf 1134993975837745182) (lf 11476885643) (lf 11476885643)) (node (lf 131953275011240) (lf 100066161770526) (lf 131953275011240) (lf 131953275011240)) (node (lf 102762974726248130400632852) (lf 122606956314666) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329415221) (lf 103364025614356) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1677910023) (lf 17047249022) (lf 1677910023) (lf 1677910023)) (node (lf 31339772813337) (lf 6715425585324827770924) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728667) (lf 129757338239032) (lf 1728667) (lf 1728667)) (node (lf 1148553160883421374) (lf 12751994942) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 105563922088088) (lf 8855247886883911794712) (lf 105563922088088) (lf 105563922088088)) (node (lf 106115557105825) (lf 8265006136212335362102) (lf 106115557105825) (lf 106115557105825)) (node (lf 6778560549) (lf 720654015100207116) (lf 6778560549) (lf 6778560549)) (node (lf 3473729) (lf 11812552746) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000343173) (lf 810737553325326360) (lf 8560172060188781084734) (lf 10000343173)) (node (lf 33538124898317) (lf 900825483422728220) (lf 33538124898317) (lf 33538124898317)) (node (lf 1062970472298791052) (lf 1004380791356112904) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 1957999) (lf 130851414065166) (lf 1957999) (lf 1957999))) (node (node (lf 647183) (lf 12080930868) (lf 647183) (lf 647183)) (node (lf 1482805) (lf 7600923336363444011038) (lf 1482805) (lf 1482805)) (node (lf 1777863) (lf 1004393987374891044) (lf 1777863) (lf 1777863)) (node (lf 17114783987) (lf 96768164626470) (lf 17114783987) (lf 17114783987))) (node (node (lf 10330428896601853558792) (lf 1144037461594194016) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723839311901) (lf 139649520484396) (lf 68723839311901) (lf 68723839311901)) (node (lf 16980353237) (lf 1062977070374420584) (lf 16980353237) (lf 16980353237)) (node (lf 3457297) (lf 8707628904894762926116) (lf 3457297) (lf 3457297))) (node (node (lf 88253503491431971867082756) (lf 139648178307096) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490495621) (lf 116561118134336) (lf 13490495621) (lf 13490495621)) (node (lf 16040911015) (lf 1044923083876270092) (lf 16040911015) (lf 16040911015)) (node (lf 3457359) (lf 127554758180906) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13356032135) (lf 100066497314844) (lf 13356032135) (lf 13356032135)) (node (lf 130303739125901) (lf 1144030862041055260) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092566125297806) (lf 1004396184787566604) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144046262788374758) (lf 738671706507608084) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 149538950201356) (lf 878307492667850806) (lf 149538950201356) (lf 149538950201356)) (node (lf 33538661720085) (lf 9298239963929923944478) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973385241) (lf 1044957720237375526) (lf 5973385241) (lf 5973385241)) (node (lf 16980599027) (lf 1062942981286101034) (lf 16980599027) (lf 16980599027))) (node (node (lf 1946378251) (lf 6346391613663047041048) (lf 1946378251) (lf 1946378251)) (node (lf 1135012671898681516) (lf 116560312827956) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 123709890896033) (lf 738678308946083848) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440927) (lf 11006312484) (lf 3440927) (lf 3440927))) (node (node (lf 3691323431) (lf 8855446045267516456984) (lf 3691323431) (lf 3691323431)) (node (lf 40136939708425) (lf 123159530176596) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257833) (lf 6936741460621285212172) (lf 15638257833) (lf 15638257833)) (node (lf 3440993) (lf 103365905121340) (lf 3440993) (lf 3440993)))) (node (node (node (lf 756688309476966532) (lf 878300893987373086) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 2886000655) (lf 94568603549726) (lf 2886000655) (lf 2886000655)) (node (lf 123709085573321) (lf 122605076414478) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192107185) (lf 1071953478270435348) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 99516071190675) (lf 14228414548) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638307680295) (lf 131952670539816) (lf 34638307680295) (lf 34638307680295)) (node (lf 761883) (lf 122608164405308) (lf 761883) (lf 761883)) (node (lf 1139548160517701820) (lf 11946688562) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10551960982613777367054) (lf 8264898033328603856920) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105565935550622) (lf 9298113875234985246772) (lf 105565935550622) (lf 105565935550622)) (node (lf 1990887) (lf 7010564463514253410312) (lf 1990887) (lf 1990887)) (node (lf 3359023) (lf 855780697364217894) (lf 3359023) (lf 3359023))) (node (node (lf 57728185999399) (lf 1144001175226662940) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906181) (lf 8855365002464456196160) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726091) (lf 1062926485121597452) (lf 15906726091) (lf 15906726091)) (node (lf 3178861) (lf 7010609522600271380530) (lf 3178861) (lf 3178861)))))) (node (node (node (node (node (lf 155655) (lf 3285391) (lf 855787287454646328) (lf 155655)) (node (lf 57728185999369) (lf 1008898681950502940) (lf 57728185999369) (lf 57728185999369)) (node (lf 7969930299079227113608) (lf 9371900858127027437632) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846250155) (lf 8707718963693170966540) (lf 16846250155) (lf 16846250155))) (node (node (lf 900812294652502148) (lf 10603487262) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 4228177935) (lf 9371720695450234617886) (lf 4228177935) (lf 4228177935)) (node (lf 16175079633) (lf 14966439950) (lf 16175079633) (lf 16175079633)) (node (lf 132507057856689) (lf 8707664924895688933396) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 117110136316053) (lf 16107044899) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015642841255) (lf 8855301938875533361192) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825608356753915930) (lf 116012436815952) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14093884496544902398014) (lf 10738368568) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 105014166282383) (lf 7600833261072361553944) (lf 105014166282383) (lf 105014166282383)) (node (lf 139650796011678) (lf 9372080995515052818484) (lf 139650796011678) (lf 139650796011678)) (node (lf 1990851) (lf 7674692286165279014920) (lf 1990851) (lf 1990851)) (node (lf 3506487) (lf 11140530214) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1597587) (lf 3441021) (lf 8707746011679214305340) (lf 1597587)) (node (lf 1400875) (lf 1008906378532012060) (lf 1400875) (lf 1400875)) (node (lf 14832771269) (lf 9371900865823608832078) (lf 14832771269) (lf 14832771269)) (node (lf 139104396091621) (lf 936845489046421518) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1946263557) (lf 1144021518340046878) (lf 1946263557) (lf 1946263557)) (node (lf 11289650596080848748562) (lf 9297978755151535980574) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 990909030104334484) (lf 14966587448) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13724936101522781798452) (lf 9933062164) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10268893319) (lf 1080971125838446656) (lf 10268893319) (lf 10268893319)) (node (lf 35737953542169) (lf 100067101294636) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810525) (lf 1071979319478042684) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 127554087190632) (lf 3350935) (lf 3350935))) (node (node (lf 123158188531864) (lf 7379517368183718068248) (lf 123158188531864) (lf 123158188531864)) (node (lf 106115489988768) (lf 7822347328837284118582) (lf 106115489988768) (lf 106115489988768)) (node (lf 15906676901) (lf 666609714423037964) (lf 15906676901) (lf 15906676901)) (node (lf 3195205) (lf 93466273447978) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221601413) (lf 10201096216) (lf 129755123646526) (lf 13221601413)) (node (lf 59926403915789) (lf 1135012667535654940) (lf 59926403915789) (lf 59926403915789)) (node (lf 100948774286038799349235726) (lf 122607358771208) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8523735147) (lf 96767761874964) (lf 8523735147) (lf 8523735147))) (node (node (lf 927828394254614662) (lf 1008905279020367907) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 33538661834789) (lf 9371810767442782191646) (lf 33538661834789) (lf 33538661834789)) (node (lf 1728663) (lf 950362886474530852) (lf 1728663) (lf 1728663)) (node (lf 16510681304) (lf 936839992696242214) (lf 16510681304) (lf 16510681304))) (node (node (lf 88520954929301) (lf 810731499300290584) (lf 88520954929301) (lf 88520954929301)) (node (lf 11658630518499183001628) (lf 8855446056262632734764) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 778271) (lf 15973736558) (lf 778271) (lf 778271)) (node (lf 3424537) (lf 855780697230000164) (lf 3424537) (lf 3424537))) (node (node (lf 125905692598437) (lf 9371810764144247308312) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 113263120072776) (lf 1630279) (lf 1630279)) (node (lf 62129454243881) (lf 6272631652368769122316) (lf 62129454243881) (lf 62129454243881)) (node (lf 3424597) (lf 855781797546934322) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2751668233) (lf 1597468) (lf 2751668233) (lf 2751668233)) (node (lf 130304812916909) (lf 1144046255204073500) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436465225) (lf 1004407179904008204) (lf 5436465225) (lf 5436465225)) (node (lf 1974385) (lf 7010510426915794632724) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 1135014320695902262) (lf 10134659219) (lf 10134659219)) (node (lf 103915996995733) (lf 8264952085320225423400) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564368585) (lf 1004406082405629994) (lf 14564368585) (lf 14564368585)) (node (lf 2072701) (lf 103365905481788) (lf 2072701) (lf 2072701))) (node (node (lf 33537050976269) (lf 7379409281792660979736) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362592287) (lf 7600923348458071916596) (lf 4362592287) (lf 4362592287)) (node (lf 1013431976714698912) (lf 87970057486344) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195173) (lf 846766897684250660) (lf 3195173) (lf 3195173))) (node (node (lf 127005875298439) (lf 9372080980121890029592) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754527527676485877828) (lf 138553498501216) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241449) (lf 96766418944012) (lf 15638241449) (lf 15638241449)) (node (lf 3162467) (lf 1062957276011003972) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1062953972912341048) (lf 1138821)) (node (lf 128104447402149) (lf 11543085084) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443753096) (lf 9298239982621621616704) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68727060930667) (lf 129751768203276) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9597722763) (lf 864780749256523806) (lf 9597722763) (lf 9597722763)) (node (lf 1360147564766478350) (lf 7379508364282998194206) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 1745107) (lf 950362885400789012) (lf 1745107) (lf 1745107)) (node (lf 1085498367919587504) (lf 1062930883168108564) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 954862087250813074) (lf 16912449571) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1107989974220161190) (lf 8855392010868080934952) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056413) (lf 14161412212) (lf 2056413) (lf 2056413)) (node (lf 140204578889967) (lf 936852087324147772) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 8191210140627843104910) (lf 9371720692151699734552) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1441187619047702584) (lf 116560447045686) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258181) (lf 8560145008904202862600) (lf 7047258181) (lf 7047258181)) (node (lf 3277113) (lf 129753513033766) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 114361826410556) (lf 2483101701)) (node (lf 1053936882281627786) (lf 13422362652) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15906513037) (lf 8855446078252865290324) (lf 15906513037) (lf 15906513037)) (node (lf 139104396091565) (lf 7010564466812788293646) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11610988677) (lf 11544059948) (lf 11610988677) (lf 11610988677)) (node (lf 100617462112403) (lf 113260301500446) (lf 100617462112403) (lf 100617462112403)) (node (lf 778263) (lf 116012436684880) (lf 778263) (lf 778263)) (node (lf 8523800691) (lf 801730904363253796) (lf 8523800691) (lf 8523800691))) (node (node (lf 10671546503) (lf 1080973872671359048) (lf 10671546503) (lf 10671546503)) (node (lf 11511025036863824265240) (lf 105564659515436) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8389369941) (lf 950373883335802942) (lf 8389369941) (lf 8389369941)) (node (lf 3326217) (lf 15973220462) (lf 3326217) (lf 3326217))) (node (node (lf 417827) (lf 105563317338136) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 9298113876334496874550) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 747685508469276684) (lf 6912794663) (lf 6912794663)) (node (lf 3342661) (lf 7674692304856976687146) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617319431) (lf 1080947480969109528) (lf 130855037943876) (lf 2617319431)) (node (lf 97318390292621) (lf 1135017065582231580) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405666967751) (lf 1062965519663857672) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203907735787) (lf 936836693356052500) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 927828394254614662) (lf 1080962874132037667) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 64324987412501) (lf 9371846796239801221150) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023623) (lf 1071979317867429924) (lf 2023623) (lf 2023623)) (node (lf 16510681304) (lf 11141382182) (lf 16510681304) (lf 16510681304))) (node (node (lf 972865490711134356) (lf 900803493189877784) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 139101174472885) (lf 7822239241346715402292) (lf 139101174472885) (lf 139101174472885)) (node (lf 1826975) (lf 792710509358055432) (lf 1826975) (lf 1826975)) (node (lf 3391773) (lf 11812503588) (lf 3391773) (lf 3391773))) (node (node (lf 125906229502117) (lf 9298059816646293913624) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893181639) (lf 138551887888456) (lf 13893181639) (lf 13893181639)) (node (lf 13282160193960349040680) (lf 7010501415318493364236) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3359063) (lf 127555160834104) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79791760605869319544422404) (lf 116561319460892) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 6936768500368374268044) (lf 92369580261406) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192777) (lf 14966423564) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792662171752) (lf 6936741465019331723284) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1220629) (lf 12886237248) (lf 1220629) (lf 1220629)) (node (lf 103366241173668) (lf 9297978760649094119464) (lf 103366241173668) (lf 103366241173668)) (node (lf 1843417) (lf 1071979318270083114) (lf 1843417) (lf 1843417)) (node (lf 14020088513050138345532) (lf 11812470900) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10478164998020038606868) (lf 8855148807692109463576) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523341879) (lf 9371810779537410097204) (lf 8523341879) (lf 8523341879)) (node (lf 942187) (lf 10738532360) (lf 942187) (lf 942187)) (node (lf 3326245) (lf 104464611000356) (lf 3326245) (lf 3326245))) (node (node (lf 8486322021408760414342) (lf 10603446300) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135754527527676485877768) (lf 139654889193596) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638012073) (lf 936845488912203788) (lf 15638012073) (lf 15638012073)) (node (lf 3342691) (lf 129754184188012) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1138823) (lf 3309941) (lf 15838576696) (lf 1138823)) (node (lf 97318121808009) (lf 12080021532) (lf 97318121808009) (lf 97318121808009)) (node (lf 1925323) (lf 9371873840927309676616) (lf 1925323) (lf 1925323)) (node (lf 13429734148749317144620) (lf 846764700405825550) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10403045515) (lf 1008913529518686238) (lf 10403045515) (lf 10403045515)) (node (lf 132504104607913) (lf 8855247890182446678046) (lf 132504104607913) (lf 132504104607913)) (node (lf 1744981) (lf 122606553661476) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 8560136008302017871892) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 17046683683) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 9298239969427482083368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 122608297689144) (lf 1826971) (lf 1826971)) (node (lf 1148555360443678942) (lf 103364831379516) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 123705863954585) (lf 7600869289869380583448) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691421873) (lf 139650191573046) (lf 106115691421873) (lf 106115691421873)) (node (lf 7315693605) (lf 129751499767816) (lf 7315693605) (lf 7315693605)) (node (lf 3375425) (lf 882802295396925482) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630683653) (lf 3506559) (lf 130854501072956) (lf 4630683653)) (node (lf 33538124898341) (lf 16107044892) (lf 33538124898341) (lf 33538124898341)) (node (lf 1062970472298791108) (lf 9372081019704308629600) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 15906676909) (lf 104463134605326) (lf 15906676909) (lf 15906676909))) (node (node (lf 122887) (lf 819754099167117364) (lf 122887) (lf 122887)) (node (lf 8929043885775664726162) (lf 138549069316126) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038938879508502) (lf 130856850292846) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2089207) (lf 90170691846180) (lf 2089207) (lf 2089207))) (node (node (lf 1253401) (lf 1080980471888609364) (lf 1253401) (lf 1253401)) (node (lf 68723839311925) (lf 123156845821996) (lf 68723839311925) (lf 68723839311925)) (node (lf 1843421) (lf 1062965523690389572) (lf 1843421) (lf 1843421)) (node (lf 3375377) (lf 792727003911766052) (lf 3375377) (lf 3375377))) (node (node (lf 1466531) (lf 123155503644696) (lf 1466531) (lf 1466531)) (node (lf 11953940565910645915652) (lf 9372080996614564446262) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257863) (lf 87970325921804) (lf 15638257863) (lf 15638257863)) (node (lf 3539273) (lf 104465013653546) (lf 3539273) (lf 3539273)))) (node (node (node (lf 11208351879) (lf 107212987154460) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125925) (lf 1135020364117164060) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405532684431) (lf 1004380791624548364) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773485263) (lf 10738630676) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5435924489) (lf 1144021519816441908) (lf 5435924489) (lf 5435924489)) (node (lf 31339638464533) (lf 9298113863140357341214) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 122607359016998) (lf 1777753) (lf 1777753)) (node (lf 8523833459) (lf 846770199171924010) (lf 8523833459) (lf 8523833459))) (node (node (lf 1269787) (lf 1134990677302804504) (lf 1269787) (lf 1269787)) (node (lf 138551351550132) (lf 105565196386356) (lf 138551351550132) (lf 138551351550132)) (node (lf 1585320401457348696) (lf 7674512142180183867400) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522845) (lf 846766893926121508) (lf 3522845) (lf 3522845))) (node (node (lf 8412526037914533249156) (lf 8265096191712208519192) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893165191) (lf 131955220676686) (lf 13893165191) (lf 13893165191)) (node (lf 13282160193960214593576) (lf 91268860657676) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3318163) (lf 882808892869345340) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92919001325701) (lf 139651063988252) (lf 92919001325701) (lf 92919001325701)) (node (lf 8707709974640019669132) (lf 9297915704756752678942) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448521) (lf 1004393985898496014) (lf 14027448521) (lf 14027448521)) (node (lf 1657386792527921232) (lf 846773496901500948) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 46732801155093) (lf 13825761358) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 113260972589096) (lf 1499191) (lf 1499191)) (node (lf 1777817) (lf 14161412152) (lf 1777817) (lf 1777817)) (node (lf 139105000063196) (lf 936846589766008882) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 10551960965571011592206) (lf 6715371531134182948888) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200686117047) (lf 8265069185507607035956) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990885) (lf 93467615510536) (lf 1990885) (lf 1990885)) (node (lf 3326247) (lf 93469628776486) (lf 3326247) (lf 3326247))) (node (node (lf 22542605918217) (lf 1008893184392282140) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147913) (lf 9371846814931498893376) (lf 128106595147913) (lf 128106595147913)) (node (lf 8255299691) (lf 11812306956) (lf 8255299691) (lf 8255299691)) (node (lf 3228009) (lf 1062947375842525234) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 8781505966376422457404) (lf 1204363)) (node (lf 792726454291169416) (lf 12214255644) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14027415749) (lf 9298239987019668127816) (lf 14027415749) (lf 14027415749)) (node (lf 132507057873069) (lf 7010510423617259749390) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13624500363) (lf 1134996726899245086) (lf 13624500363) (lf 13624500363)) (node (lf 131954281685164) (lf 7084369466302363254814) (lf 131954281685164) (lf 131954281685164)) (node (lf 990910679573217476) (lf 14161412256) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 68727329300565) (lf 104463537258516) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 3691192343) (lf 900827140743299136) (lf 3691192343) (lf 3691192343)) (node (lf 35737953558569) (lf 98967589650476) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056395) (lf 130856849883192) (lf 2056395) (lf 2056395)) (node (lf 9408965512754617893054) (lf 13154648132) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123156108132504) (lf 9297969744653746339864) (lf 123156108132504) (lf 123156108132504)) (node (lf 869299194305052832) (lf 9298023804341949300790) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15906709733) (lf 792711609138135052) (lf 15906709733) (lf 15906709733)) (node (lf 3506497) (lf 801734195918815274) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074084997) (lf 819744752580083736) (lf 107764890763326) (lf 11074084997)) (node (lf 59927477723179) (lf 927847081589604380) (lf 59927477723179) (lf 59927477723179)) (node (lf 1062970471896088716) (lf 116009215262728) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 69826572574823) (lf 9530408974) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5301854223) (lf 12080144436) (lf 5301854223) (lf 5301854223)) (node (lf 33538930286643) (lf 7822284265248361283614) (lf 33538930286643) (lf 33538930286643)) (node (lf 2023641) (lf 1004396186398179364) (lf 2023641) (lf 2023641)) (node (lf 16577880247) (lf 801732003874881574) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330573011789929414664) (lf 1135039060579942512) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 33538661785629) (lf 9298059827641410191404) (lf 33538661785629) (lf 33538661785629)) (node (lf 2072797) (lf 1071984269629177960) (lf 2072797) (lf 2072797)) (node (lf 3522833) (lf 93469494558756) (lf 3522833) (lf 3522833))) (node (node (lf 88255274378863047984037892) (lf 7379562404179991855128) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377215173) (lf 123158187999296) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577781927) (lf 1062937482385784844) (lf 16577781927) (lf 16577781927)) (node (lf 3490127) (lf 129753781469226) (lf 3490127) (lf 3490127)))) (node (node (node (lf 7305658333200028598407) (lf 107214597963804) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103915728511141) (lf 1080987063388209180) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781650092016033906830) (lf 116010289037324) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080995317913796814) (lf 6936714443421567451156) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 149538950201352) (lf 900819991971561526) (lf 149538950201352) (lf 149538950201352)) (node (lf 64325524299813) (lf 9372026940224896368670) (lf 64325524299813) (lf 64325524299813)) (node (lf 6510288969) (lf 1071979318001647654) (lf 6510288969) (lf 6510288969)) (node (lf 16980599019) (lf 93469226729514) (lf 16980599019) (lf 16980599019))) (node (node (lf 10671579283) (lf 6641539518842936737816) (lf 10671579283) (lf 10671579283)) (node (lf 1564735) (lf 123157382692916) (lf 1564735) (lf 1564735)) (node (lf 123709622460577) (lf 747685508200841224) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473695) (lf 7010609514903689986084) (lf 3473695) (lf 3473695))) (node (node (lf 6912548903) (lf 9298167903037351002136) (lf 6912548903) (lf 6912548903)) (node (lf 57729796874309) (lf 131955623329876) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608430249) (lf 7010528436916257636364) (lf 128108608430249) (lf 128108608430249)) (node (lf 3473761) (lf 12617908284) (lf 3473761) (lf 3473761)))) (node (node (node (lf 900803497552822404) (lf 819741997224189982) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7449436199) (lf 7379472335485979164702) (lf 7449436199) (lf 7449436199)) (node (lf 132505178595529) (lf 1004407180038225934) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192074449) (lf 96766956306452) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117108257235091) (lf 14227767363) (lf 117108257235091) (lf 117108257235091)) (node (lf 93694038668630720082395158) (lf 138549740404776) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 680011) (lf 116011228856382) (lf 680011) (lf 680011)) (node (lf 1139548160517701820) (lf 103364830920760) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 86441664369572064459407374) (lf 8855193843688383250456) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 139650863194294) (lf 9298167918430513791028) (lf 139650863194294) (lf 139650863194294)) (node (lf 1892547) (lf 97865662087176) (lf 1892547) (lf 1892547)) (node (lf 3457327) (lf 1044931881714122790) (lf 3457327) (lf 3457327))) (node (node (lf 57727112241161) (lf 810740295393411100) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 9298086860234290741312) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 9395699724) (lf 15906726059) (lf 15906726059)) (node (lf 3195245) (lf 103366038880306) (lf 3195245) (lf 3195245)))))) (node (node (node (node (node (lf 155659) (lf 3375473) (lf 1062952873400696888) (lf 155659)) (node (lf 10920940896786378440712) (lf 1080956277062172700) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8560226109437932765320) (lf 8855446067257749012544) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15772246187) (lf 104463000387596) (lf 15772246187) (lf 15772246187))) (node (node (lf 1138699) (lf 10940039198) (lf 1138699) (lf 1138699)) (node (lf 7449600039) (lf 6715425577628246376478) (lf 7449600039) (lf 7449600039)) (node (lf 132506252353737) (lf 116009215361044) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057660081) (lf 801722105317441556) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 117110136283269) (lf 16107462768) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642841239) (lf 9371810772940340330536) (lf 105015642841239) (lf 105015642841239)) (node (lf 1827037) (lf 127558315540584) (lf 1827037) (lf 1827037)) (node (lf 14093884496544365527102) (lf 1310776) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 105014032031887) (lf 7822194189957278826520) (lf 105014032031887) (lf 105014032031887)) (node (lf 1581121) (lf 105565330604086) (lf 1581121) (lf 1581121)) (node (lf 1597603) (lf 8560136001704948105224) (lf 1597603) (lf 1597603)) (node (lf 3522871) (lf 7010609516003201613862) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7158066364012550996100) (lf 3473789) (lf 107764756545596) (lf 7158066364012550996100)) (node (lf 10994736873683535806474) (lf 1135007169977434140) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15906513093) (lf 9371954909019137376334) (lf 15906513093) (lf 15906513093)) (node (lf 16175177957) (lf 1062946278613024782) (lf 16175177957) (lf 16175177957))) (node (node (lf 3020136461) (lf 13087604776) (lf 3020136461) (lf 3020136461)) (node (lf 11289920813158069854242) (lf 9371765731446508404766) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 729159) (lf 116011094507580) (lf 729159) (lf 729159)) (node (lf 13724904574675183108148) (lf 747687708834709540) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12282175639) (lf 1135012670153392192) (lf 12282175639) (lf 12282175639)) (node (lf 31339638497305) (lf 7379517379178834346028) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510321749) (lf 116011094147132) (lf 6510321749) (lf 6510321749)) (node (lf 3514795) (lf 15570567272) (lf 3514795) (lf 3514795))) (node (node (lf 303139) (lf 8264961083723387158552) (lf 303139) (lf 303139)) (node (lf 565315) (lf 8265069186607118663734) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 666609718449569804) (lf 15369543845) (lf 15369543845)) (node (lf 3227973) (lf 11408965674) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074183301) (lf 13087473688) (lf 130854635290686) (lf 11074183301)) (node (lf 59927477723149) (lf 1144019866924613660) (lf 59927477723149) (lf 59927477723149)) (node (lf 100949364644900102929465358) (lf 122604673761288) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438291535) (lf 801728704534691860) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 113259295359110) (lf 1008905283517022260) (lf 113259295359110) (lf 113259295359110)) (node (lf 64325524299827) (lf 8265042151815214858270) (lf 64325524299827) (lf 64325524299827)) (node (lf 1827015) (lf 1004406082002976804) (lf 1827015) (lf 1827015)) (node (lf 2015464) (lf 1044926383753330726) (lf 2015464) (lf 2015464))) (node (node (lf 88520954912905) (lf 819738698689249304) (lf 88520954912905) (lf 88520954912905)) (node (lf 11658900736126696718380) (lf 9371954890327439704108) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1843423) (lf 1728628) (lf 1843423) (lf 1843423)) (node (lf 3473689) (lf 1044931881579905060) (lf 3473689) (lf 3473689))) (node (node (lf 99517145063557) (lf 7600959361861928157208) (lf 99517145063557) (lf 99517145063557)) (node (lf 5302198343) (lf 116561655005256) (lf 5302198343) (lf 5302198343)) (node (lf 57731273269289) (lf 792723703766220812) (lf 57731273269289) (lf 57731273269289)) (node (lf 3473749) (lf 97868346982450) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4899151881) (lf 107215269134364) (lf 4899151881) (lf 4899151881)) (node (lf 130304007577741) (lf 1144052852273938460) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192783) (lf 1044957718492545036) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946281) (lf 792727002838024212) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10403094675) (lf 1144014371850010678) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 8855247895680004816936) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777877) (lf 1004407181917274154) (lf 1777877) (lf 1777877)) (node (lf 68727732084797) (lf 127555161292904) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 51131384569869) (lf 7600770210677578252312) (lf 51131384569869) (lf 51131384569869)) (node (lf 8523358271) (lf 7822284277342989189172) (lf 8523358271) (lf 8523358271)) (node (lf 1013431976446263456) (lf 846764700003172360) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227941) (lf 103365099356196) (lf 3227941) (lf 3227941))) (node (node (lf 819747502366670982) (lf 756691601501437980) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 99135164195684672269221896) (lf 139653010145376) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175145161) (lf 846773496364630028) (lf 16175145161) (lf 16175145161)) (node (lf 3195235) (lf 13154779204) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 12751192120) (lf 1204357)) (node (lf 97318121824393) (lf 927836086473162780) (lf 97318121824393) (lf 97318121824393)) (node (lf 1663051) (lf 9372026958916594040896) (lf 1663051) (lf 1663051)) (node (lf 68727060930661) (lf 9396191244) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10403029131) (lf 878307491057238046) (lf 10403029131) (lf 10403029131)) (node (lf 106114751766697) (lf 7600869293167915466782) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728707) (lf 1062965520469164052) (lf 1728707) (lf 1728707)) (node (lf 1085497268139327664) (lf 81371645542420) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 7822230218758660702340) (lf 16912769148) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107989974220161174) (lf 8855446054063609479208) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810587) (lf 1728688) (lf 1810587) (lf 1810587)) (node (lf 140204578889919) (lf 1044938478381236284) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 8191210140627843072142) (lf 6715425574329711493144) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 175926223028284) (lf 123157516910646) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047258149) (lf 104462731952136) (lf 7047258149) (lf 7047258149)) (node (lf 3178813) (lf 96768432209962) (lf 3178813) (lf 3178813)))) (node (node (node (lf 4630585349) (lf 3408255) (lf 1044938475428446268) (lf 4630585349)) (node (lf 1053936882281627786) (lf 13825064988) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14832672909) (lf 9298167936022699835476) (lf 14832672909) (lf 14832672909)) (node (lf 16175177901) (lf 855761998687174670) (lf 16175177901) (lf 16175177901))) (node (node (lf 94567463469188) (lf 13087637548) (lf 94567463469188) (lf 94567463469188)) (node (lf 133602945179827) (lf 116558836432926) (lf 133602945179827) (lf 133602945179827)) (node (lf 974919) (lf 127557510103144) (lf 974919) (lf 974919)) (node (lf 8523800679) (lf 90170691354660) (lf 8523800679) (lf 8523800679))) (node (node (lf 12282224791) (lf 1080973874818842696) (lf 12282224791) (lf 12282224791)) (node (lf 1548349) (lf 109962706092076) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 1044957721847988286) (lf 6241820701) (lf 6241820701)) (node (lf 3178765) (lf 1310836) (lf 3178765) (lf 3178765))) (node (node (lf 1351843) (lf 109961363914776) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 9371900852629469298742) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118569510) (lf 765699906978791436) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3342663) (lf 8707709972986590625834) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9597689991) (lf 1080947480969371672) (lf 129756331606096) (lf 9597689991)) (node (lf 130304007577771) (lf 1144024264971190300) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912858267791) (lf 1062972116733624328) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192090831) (lf 1044923084413141012) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1006739465) (lf 1080962874132160564) (lf 1006739465) (lf 1006739465)) (node (lf 33538930286629) (lf 9298086841542593069086) (lf 33538930286629) (lf 33538930286629)) (node (lf 1630359) (lf 14161313828) (lf 1630359) (lf 1630359)) (node (lf 1900760) (lf 96768433061930) (lf 1900760) (lf 1900760))) (node (node (lf 972861642219094152) (lf 927825091356753944) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 139101174472877) (lf 8264961099116549947444) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843297) (lf 76974940848136) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 801730897383931940) (lf 3440925) (lf 3440925))) (node (node (lf 6641602578041397330052) (lf 9371846792941266337816) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503794375) (lf 139651399532616) (lf 15503794375) (lf 15503794375)) (node (lf 108807456308923179341512744) (lf 8707601870102859120652) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424599) (lf 11812110392) (lf 3424599) (lf 3424599)))) (node (node (node (lf 92919001325703) (lf 123158389325852) (lf 92919001325703) (lf 92919001325703)) (node (lf 8707709976289488486564) (lf 7379454321087469649950) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510223433) (lf 116009215311886) (lf 6510223433) (lf 6510223433)) (node (lf 13577312605488510992464) (lf 765693308298412052) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 15944596496389) (lf 12885450816) (lf 15944596496389) (lf 15944596496389)) (node (lf 103366241173652) (lf 9371765736944066543656) (lf 103366241173652) (lf 103366241173652)) (node (lf 15101272217) (lf 14161362986) (lf 15101272217) (lf 15101272217)) (node (lf 114852565098911132447113276) (lf 1441952) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10478164998020038606860) (lf 9297870665461944008728) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 69823216672799) (lf 8265042163909842763828) (lf 69823216672799) (lf 69823216672799)) (node (lf 106994141370981130044981282) (lf 90169080578056) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 114360215797796) (lf 3162407) (lf 3162407))) (node (node (lf 1035927981061849222) (lf 900806791724777500) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527527676485861384) (lf 8265042170506912530496) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8855486620552901755048) (lf 1062946278478807052) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3457383) (lf 15839133804) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 15972810808) (lf 1204359)) (node (lf 128104984289445) (lf 864790088797028380) (lf 128104984289445) (lf 128104984289445)) (node (lf 1663115) (lf 9298113886230101524552) (lf 1663115) (lf 1663115)) (node (lf 13429788191944845590572) (lf 1062937482520002574) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11476787339) (lf 1080953531370700830) (lf 11476787339) (lf 11476787339)) (node (lf 105564995944616) (lf 9297969747952281223198) (lf 105564995944616) (lf 105564995944616)) (node (lf 64327135043605) (lf 116009618112550) (lf 64327135043605) (lf 64327135043605)) (node (lf 1126035163082014898) (lf 8707709960891962720276) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1677910035) (lf 17046986878) (lf 1677910035) (lf 1677910035)) (node (lf 35737953558581) (lf 9372026945722454507560) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728715) (lf 127558314950712) (lf 1728715) (lf 1728715)) (node (lf 1148555360443547838) (lf 12617777212) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 123708011454623) (lf 7822230218754297856024) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691421857) (lf 7600923349557583544374) (lf 106115691421857) (lf 106115691421857)) (node (lf 7852564549) (lf 130851011411976) (lf 7852564549) (lf 7852564549)) (node (lf 3408193) (lf 1062946280492073002) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630814725) (lf 3539327) (lf 12617416764) (lf 4630814725)) (node (lf 24741897609229) (lf 16912449564) (lf 24741897609229) (lf 24741897609229)) (node (lf 990906280788394124) (lf 9372081028500401651824) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16980484269) (lf 8781587005880947834894) (lf 16980484269) (lf 16980484269))) (node (node (lf 253967) (lf 878301994975412276) (lf 253967) (lf 253967)) (node (lf 1089970077883973778) (lf 139648580960286) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1777875) (lf 1728672) (lf 1777875) (lf 1777875)) (node (lf 2023655) (lf 11007164452) (lf 2023655) (lf 2023655))) (node (node (lf 31337759301641) (lf 1080987066810892384) (lf 31337759301641) (lf 31337759301641)) (node (lf 35738221912093) (lf 131952938975276) (lf 35738221912093) (lf 35738221912093)) (node (lf 16980386013) (lf 14161576004) (lf 16980386013) (lf 16980386013)) (node (lf 3408145) (lf 6936741473815424745508) (lf 3408145) (lf 3408145))) (node (node (lf 1351717) (lf 131951596797976) (lf 1351717) (lf 1351717)) (node (lf 14295834821) (lf 109964048269376) (lf 14295834821) (lf 14295834821)) (node (lf 15638257831) (lf 846764700271607820) (lf 15638257831) (lf 15638257831)) (node (lf 3359055) (lf 107763548586026) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355835527) (lf 107213658325020) (lf 13355835527) (lf 13355835527)) (node (lf 103915460059277) (lf 1144027563506122780) (lf 103915460059277) (lf 103915460059277)) (node (lf 8781650092566125297862) (lf 116009215295500) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773452495) (lf 792723704303091732) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 149534520999944) (lf 12215148598) (lf 149534520999944) (lf 149534520999944)) (node (lf 64325255864357) (lf 9298167906335885885470) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288981) (lf 122606687027238) (lf 6510288981) (lf 6510288981)) (node (lf 8523833451) (lf 882798996190953514) (lf 8523833451) (lf 8523833451))) (node (node (lf 2080612379) (lf 1143997876691763224) (lf 2080612379) (lf 2080612379)) (node (lf 138551351550124) (lf 109963242962996) (lf 138551351550124) (lf 138551351550124)) (node (lf 1585320401457348688) (lf 8559955857719852957704) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3359007) (lf 855774093315080228) (lf 3359007) (lf 3359007))) (node (node (lf 8412526040113556504708) (lf 9298113859841822457880) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 138552290541646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175145191) (lf 792727002301153292) (lf 16175145191) (lf 16175145191)) (node (lf 3375457) (lf 1062952877964492860) (lf 3375457) (lf 3375457)))) (node (node (node (lf 110512261111941) (lf 810734797835231262) (lf 110512261111941) (lf 110512261111941)) (node (lf 8707709976289488437388) (lf 9371702681051725103134) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101206735) (lf 1004396184921784334) (lf 15101206735) (lf 15101206735)) (node (lf 132507192107241) (lf 855780696156258324) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46732801187861) (lf 13826023502) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772796967) (lf 116559507521576) (lf 31339772796967) (lf 31339772796967)) (node (lf 761931) (lf 14966718520) (lf 761931) (lf 761931)) (node (lf 139105000063164) (lf 1044932980823097394) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 10551960982613777399830) (lf 92369177608216) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140200686117023) (lf 9298086853637220974644) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876163) (lf 855780695350951944) (lf 1876163) (lf 1876163)) (node (lf 3424553) (lf 96768163774502) (lf 3424553) (lf 3424553))) (node (node (lf 57727112241189) (lf 1080950779503951900) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035269) (lf 7822347334334842257472) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 97865930522636) (lf 16040960235) (lf 16040960235)) (node (lf 3309929) (lf 97864319959090) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335435) (lf 3375485) (lf 104466221613116) (lf 1335435)) (node (lf 1044931881915957412) (lf 864791188308672540) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14027415693) (lf 9372026963314640552008) (lf 14027415693) (lf 14027415693)) (node (lf 16980484331) (lf 91268994875406) (lf 16980484331) (lf 16980484331))) (node (node (lf 7453250302387237781643) (lf 1134993975838007326) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131954281685160) (lf 7379517371482252951582) (lf 131954281685160) (lf 131954281685160)) (node (lf 8117540287063797563540) (lf 14966718624) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329300533) (lf 114359142055956) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3691241495) (lf 954870336271843392) (lf 3691241495) (lf 3691241495)) (node (lf 35737953558553) (lf 7600869300864496861228) (lf 35737953558553) (lf 35737953558553)) (node (lf 1663131) (lf 1728568) (lf 1663131) (lf 1663131)) (node (lf 3162371) (lf 1044949473497514064) (lf 3162371) (lf 3162371))) (node (node (lf 1008911880453079192) (lf 9371756720948718764056) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115624304816) (lf 9371810780636921724982) (lf 106115624304816) (lf 106115624304816)) (node (lf 15638241477) (lf 720657313635139596) (lf 15638241477) (lf 15638241477)) (node (lf 3522881) (lf 801734199945347114) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221568645) (lf 878301993096364056) (lf 8560226103384309628990) (lf 13221568645)) (node (lf 59926403964941) (lf 954868679756480540) (lf 59926403964941) (lf 59926403964941)) (node (lf 1062970472298741900) (lf 1004392885984198664) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 69826572574799) (lf 738678309751390228) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113810124955787) (lf 13087703092) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339638579237) (lf 8265006123018195828766) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777815) (lf 116010289233956) (lf 1777815) (lf 1777815)) (node (lf 17114783975) (lf 91270202982438) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330573028832560988180) (lf 1144052856904466556) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 68723570810925) (lf 9371846803936382615596) (lf 68723570810925) (lf 68723570810925)) (node (lf 794719) (lf 1071986468652433516) (lf 794719) (lf 794719)) (node (lf 3277077) (lf 801737501701455908) (lf 3277077) (lf 3277077))) (node (node (lf 88255274414891845003001860) (lf 7822284261949826400280) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369674949) (lf 131954281152576) (lf 15369674949) (lf 15369674949)) (node (lf 15503777959) (lf 1071944681640542220) (lf 15503777959) (lf 15503777959)) (node (lf 3539279) (lf 11409457194) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1122313) (lf 286748) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 1135030259721961500) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 122607358803980) (lf 1712209) (lf 1712209)) (node (lf 1144046262788374734) (lf 738671710534139924) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 149538950184968) (lf 954870335600754742) (lf 149538950184968) (lf 149538950184968)) (node (lf 64325524299797) (lf 9372080983420424912926) (lf 64325524299797) (lf 64325524299797)) (node (lf 6510288921) (lf 14966636582) (lf 6510288921) (lf 6510288921)) (node (lf 17114816755) (lf 11409817642) (lf 17114816755) (lf 17114816755))) (node (node (lf 10671579275) (lf 6715326495137909162008) (lf 10671579275) (lf 10671579275)) (node (lf 4362592311) (lf 131953475846196) (lf 4362592311) (lf 4362592311)) (node (lf 1013431976714764496) (lf 765699906710355976) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3490079) (lf 7231970443788607258660) (lf 3490079) (lf 3490079))) (node (node (lf 88859811120682653817520134) (lf 9371954879332323426328) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120437257) (lf 138552693194836) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175145189) (lf 7231889365801174908940) (lf 16175145189) (lf 16175145189)) (node (lf 3490145) (lf 1062953977476120638) (lf 3490145) (lf 3490145)))) (node (node (node (lf 900812293645844612) (lf 819744752982736926) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4228210703) (lf 7600833264370896437278) (lf 4228210703) (lf 4228210703)) (node (lf 132506252353743) (lf 1044957718626762766) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192074417) (lf 11812372500) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117110136283283) (lf 14228676692) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855654) (lf 139649252048936) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1007691) (lf 122608298623038) (lf 1007691) (lf 1007691)) (node (lf 139104060407996) (lf 104464342564920) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 88521357615247) (lf 6641602569237720039448) (lf 88521357615247) (lf 88521357615247)) (node (lf 1144019871287656606) (lf 9371954894725486215220) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990891) (lf 855758700152291336) (lf 1990891) (lf 1990891)) (node (lf 3162419) (lf 1062946280223637542) (lf 3162419) (lf 3162419))) (node (node (lf 31338833158153) (lf 819747494782369820) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107668971721) (lf 9371873836529263165504) (lf 128107668971721) (lf 128107668971721)) (node (lf 16846282987) (lf 7010609501709550452748) (lf 16846282987) (lf 16846282987)) (node (lf 3244397) (lf 104465550524466) (lf 3244397) (lf 3244397)))))))
set_option maxRecDepth 524288 in
private def p34939 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46f677e8f1505ae3ac28ddc36d0e0946e629086f8a36f0b747a9478390321e0a8dac52b09be455409f91b38fb646c640c8744a35f1adc3598588a35b054c8ab5119a23205da8d5c6d30676453a8d4c7950f3a20b43f087570fbe05dc27d8554a29f0d8c8a7915aa22b445441551918a8614ac8c851a78a960ddc0c585210e2d45e68bc8756a34b114432e51a38dc21b7c2c4516d89221b7c34b4779891a1de23afc75f22da0e3a8d0c48d0a7212828cfc48d094112761db849ca33b1e541c7519b8f3a449c0bc51998b3a18e28cbc48d093946563f087dea32703a4158519189be45c42aa518f82da442e3a68742a0e3055c08c910b02ed0216838813e8107020c0058084a31b0c7c1c6512d8bbe44b28c5c31f07211b3e2d8859d0d9d46262a280b702f5461e2558554a30b3ff47b382bf2015460e2e186cca30303cc899c48b226545fe19a8f16a2fb19343288588a2f713d40a65143866a450a89cc543227145e641687d6a2ef15341b99175825e062a89cc5550fae20b43ab882b227144ae27a912aa2a7151c8a9513b89b6122c89d47878f421e1a8b9d06122e30e348b7c7df22db1f843ce516b89e245a62f386cca2cf1b4c830915722cb1f5c8b1c82d105545862f3868ea2bf14f431586faa2bb0cec887515b8a861ac41b18704a2b31f5c83051578a861ac41b78704a2ab137c2aa515389ce14cc2b151518e0a453e415882d0f2a0e32411c6410e0d20861b485450a52443c89e88210952208c3ec8554a26b151c89a514d879a102a8a5d0810dd545264118820a28f20943e2849aa28b1f6483047c98f921f8441486eaa2871bac8409060a26313d489847c590321f128a0c52f227f122c26b849b0baa418289ec5430da6443c3828821104620ba89dc49b027e1f0e3e188230e8544e60bb84b30e0944de3e188230eb144d62769120a267126c3e288190e9e05b2898c19302460532897c5b10e2942068408820a25b1ad42a585d70b121b843268714a257049c0a6512981720372893c7e10ebd449635c86c8a247420c0b6474d90461d32890c5370ac5447e26886c8a23b017c06e511b86c2418c88cc38d222f1d5c88ac82d0f29444e09386c1061d44462a586b50e2d443e36986eaa21b055c831910b82da44263ab882d0e95425e2a39096a20f1ad4882c4e70d91440e0af818a837b00dc0de51018a720edc24f50ff8122426a87ec5bf0b7a134a87dc6030cb543e636087168b07160c2bc805103d5096e04880ae845f17f4048825b045d43362db90cca1ef16ec32d50f58136148a879c4f109a510fe2dd8603087e07ba878c5fd045543be2db821121651e464028790a1db1b6437c50eb8b62196a874c5330941439e35c90e589e217b436550e3812e08b21dac3a707691eae3ea87aaa1c31dbc3b14423884610cc29150df81d243760208108a1b716ac2e850d98be6185a86bc24d045d0f461e88026a1ab022c05443b3874e125c1d950d3836a15e42bf81ef002e0ae2868c1b5002a00740f7857b0571205e27284d28d9f19dc2f746c78d8e12f436747f5902e1fd2867c5f70c71433602a81eea19714f437c50c986ea196a863c57f0cb51c7e38f8008a18b169431c50c3902e1ffa860c6f30de2416285fc3a70b2e125c1da50bd835e011c17481d68eff206c3bf474982821ca63948748a177147421d46ff8ade1fec40d87e48def1bdc28686fea173016c26950b78b6217ba409c80510251c8634887a90e42204c35350b5835e010c13481cea16701540f5509983ce07a400a85790461200e0d790988e4b1c94401476f90361dba858c1af0096169c0ea50af8ff618523f6c56f0e4a1fb222ac3ab00ae11542dc83d68bf717e42fd852283cb162401381e50b12009c36190ad82620c4a851c209035e42b40e985710ae6428a856c00b001a07ac2bc822ca15717f411650a981c60a92853c77f10361e22852c3a90096169c1e1477989ce128a206c81b0ef100160d681fb05ee103400282a8a14707ac21fc015045910e621f850b08711cce3ea8732a1431cc484fc8170f4d42760d7804b0b4e074a3b3c7ff0c0f205c3b3409d8c0e0274117472f8e5e1e8c05480f70769426e301822ca1330ac4159800f0aea075a84bc53309c6158284ac735019720b43ab40c98192005406547b3901a1eca849c547091a138c26950918a8e13b42b1508f8a8e11dc2098458a11b024412680ae87f70fec1f884d29a07180c32e4c659a0634042694c6398c631942695069a0d206440af8026881b16ac0ef4407881a12ec2035089816e4222300c6010bfe148a845c4f3029d422605d8966a10f13cc0a845d58fb2174e41187c28ad317542b485d2a10b14ac0b5855321071d34840c8230fb11ef635b86b30dba1622393c7270f7941fe275854708f641e4285855ea0fb04140a744ad896612b4382507b8a920f34209847508b141e61e6854708f6116283bc547090214d42af5075882610d2839c695056d198630182308cbf19842bc865ea0e31d5c4168740a0df13d40a8506d8e0a054e3af87e11069052e0a984bf029541ae04d822ea0d304a40ae8190a0cf187c3188588a0cb28cc19b8b34a0c715140ab90628c4318843198588a0c70d8482f50618a7e135c2938554a0bf047c0bb505d8a7e11cc26f8558a0b7137c2a85059811e024c291505781d20ad282ac1a70379) (ReplayFast.packedGroup 6 0x62a0c6c54d03191c5e2a587168e37152c38d522389d6488a952c6d9222147be1ba91eea2db1aec8b6422f836608ba877c1b121dd02760d9809ca1470924851507789d641da1ddc3bb086d4a8e2e186c6a5431b2436392290d66474a94fc6df253b44b4363529b8142037a0c8c54d03210f3e1e784d2a53305d42808444a52f047482dc4df0a7e05048d9905aa52b137c3a49060a527104c21d47498e921f8a948c03900f544be35f912ea51f1b6487c528b8a920f34269528786da477a93dc2d905c23d5293cc12f061d49de20780a10875494624b8d0ca28f1a848a352238a8e14d42408560890f151c27884870acd430e29f832124451e9e30a90c30f4d471635091c49013055c8d647b190121ec28a3c48b0a620d048a351d58a8e475290fc5a10bdd47de093814ea28f1bac07b9146a2ab14fc8aa43bd877a16223abc82d0eae478a8e2c531068249422aac53f0aa91f7e0ab91e2890b47dc24284ed1669121624286d922220d748fb87df165a2b8493d8983166a471429b9275071649e43cc521b8a8a04640bb51f78fbe121436c8b2d15c244441ae8983065214fc8fb8982a3bb118492f51c9835e47223efc4850e8b1ad49374485965a2b842429287165a121457087df1676260c59a83290a6e47741c9879910321d148e29276a3bb0cbc89286f9164a1b441b1915b166344541c847df8a7e2cec4c18329243512163ef848509de2cd2242c7df090a2cb459d8b35247629ec15083691fc644941bf47df89ea2cb42428ae1243e0c7419188ad166e2cec4578b25163a1ae409391dd0d962ccc2e190610fbe1f843ce880f2516178c2ec928d16620cbc1c7835d06d20c3c53d82e50a9a422c15083f5080211cc68284d2a51b1b7436d858896634a3431d863f166215241e684d30a12145c37e84570c16117c33a528d8cda483e305920ea5172cdc8ee8b3320c21f7c3f0880f0d721b2c2e18b2f08da470290fcb2d25162cec90f8b1d06660e4c3ce87e10fbe4184599853b0939487e8ee8b33243e4182945cb2d090a14ac29f8b3716762cbc90f8550890b2b84596848509ea4a1e27384f109da4a1c59a528990321ec2923d2470d8d4a1e943832913054a1e29f8983165e2ccc03580f322aa4a168d9813a890b493c2425283871649ce91a81408c4b18949394485890a4a062f386c6a4ff13840a0527d8e8a20643cc838ca4f70c7419491251301471607680f3238a2cca242cb2d15c249ec59a8547090949ee295853f16762cbc26e85550fbe1f843ce921d063a449459247a18db248aa3aac7a10ea949e640c874524ef019409d5275865e1be2939c6190b11121629b8484905720b42a1882b0e0944862a39120a3d30c748f452718c561bda937c4f50d91208e2a18822a27344e425584a920d949b635c86cca4d7076c75d526989d2477287cc54d06f243e224cc48b0931499e2a3819b0ac54996079913aa4c701a406f51178a8a445a930c74d0f2d201e4038672a4bf0f1c1f6525d8f6e1cd2404c8191011496e076925989ce4712899c52f2265495e18e8390a4ab06bc17652538d9a16d4269525181ee44ca927c6b50d91493607b816ca4870bb492182eea49714ac0ab91bf8a8a46fa84dc1b32135492608c813e8943123429d84a0a48f19dc37b524581da05b282fc54506de417a921c04703a5478e2a291e2a4831d3439b523f8f661d1a39ec7a10e7948f68d887388f6f20b43db50ab807202ba0a1c1b3215504ee0a184ab027548561b69214a47714dc8fdc547032a47ea91cc6c522da44b291bc50309f205b291ad1b10f31471624691c4a46712ac2548302893b123424e5101891a4402918c7e3245f1e7c1c9522d8ce6202e406880aa23f12fc88f522b8a7a18ac37a52298d6e489e2eb86c4a44b134c36285e707ad488e08e91b4a44314f437a521f8fbe1f843ce921d86ce0e4290bc6f7242e1b2290dc36723ed48663ca8390a3cf136c8f351dd891a14ec8ee51f7a3ee455290bc6250c3246ba90ac1db0605484e146921190661df6406877ca41f14f437e520d81e605b288cc5452231482e24691dca337151405b919b071d41b62a1906ca2a3150c8a85209820e03fc01352078826148a902c3330719477e29f85290da6477a186c13901b90c2e18584d10619480e3a987e1105141b68368176a3df1b048f7520189d205328f7c54b23dd445e0bb9117072147fe2a391faa3fb114406451fb89de158a8bad115071d141e287850722e91e0641687808f9b20b43e684b4a3f31aec35f8588a3ef45bc1c851f58a06455a250c4e9094147ce2a3848709d6157a3cfc7a10f3d47c641987bb901a1eea8f7c6d90e2d47b60338140a3d714ec37c51e986be0e328f2c1570a8a47928f3c0f3027d46b62a2836f2359479629585550fae20b43ab91e386d6417a8f0c34d0749477e38291650aa9477608284a0a3b7150c1b888228aa313742368550a3b316dc2f74cb58cbe32d28ebc6db0df1475629a8485890a157a8e9c5df239616228e8c0f1068205b23f4c78d0ade20143f451cf896204f28e6c067027946ee2a186b12375472e30c86dd0de947262d081d0a35b1b4c8d6905ea38f13742378552a38b14ec25051c3905a20ac8ad51558a5645528c3c7950f3a20b43f087570fbe461c0bb51c18c8219ca874c48d21d146fe8aa81190fc605dc3b0c7a10ec1)) (q (ReplayFast.packedGroup 6 0x4e7e05c8174a68f017c09c934725b12d0e1ba91a30e2d26260e9800b03d5261e4c4898709be2d0a4c4c4db09ae26229cec06523014e6e3d6876c9fcf3f9c24b8e7e8caf195c32a8588a733057c05f8188a0bf055c82f539782ae05da1ebc3d709a54e5607b8e9aa727013c0635351a6a205d29c8c0b702f14e3e0658178a71b4dec8418554a71746542aa5389811a02ba9c3c0ed029d4e16266840aa707049c0a85381879a115a9bfd06726fb4a3437a52dd8fb21d348a492dca6f7055c0b65379a32a155a9bbc4d102994dd627a93738bd21b32971d2e309354dc61e185a308754dbe02a81eea63f0f1c98f536da6561bf283ac47920e942be2b790aea6d71ad436653698fe217329b3c60b0ce94d968bc85528dff1bfc30b53638db24d8635a8714a6bf12ec267814ea6bb1ac496f535b8bca16229acc4f5029d4b361e392cca6af13440a853558f761f729a9c12302a14d462588444a69f18ec339534d8c7e4d2e224844709624d262808174a68f0ebc24c5345a2c61edc369863f0e0612bc224534380a2087a9a0c53521214c8608c815726414cfe1bc818aa67b18ec38147238a8604743588723106a1c0a99dc44323e21c0a3dcc119017204f48d887b8a67313440c553378bd21b1a99ad28907cd473e1f783ed092e473a999c52d01ea1a8424d5331825e1b04997c379061d4cb62588140a657147421e5329807e01f2993c0a108794c9636083790e394c8e0588190a64302dc0ba531f8172150298ec07d2637005c08453199062047425a53178f761d7298ac6d30e054c4e01f803908714c4621a804507854c3e29b855ea61b010405746978d7a0abc34b530b89fe1c0a984c5030e0947d6065916323ea417a983c6150f261fca982c0b706e205ec0a98704a60700ec03e5301803a042297ac039086d03ae09580eaa137025c84d47b98eb61ee42a0515786de4bd48ab52ff89ce49640769197027a0ebc97ec4b107cd4bee30586709c6f190c05d8e36a5f348a494686f8a5ef0f1c22247af8b9a1ebc3f950998262426297ac83525e7449c0bd52f189da157a977c37124954bb608c815702e94bae295855502ae4ba63eb80cb02e94b9e8848174a5cb1c0c259813ca5c7174c3ec8554a5c311248f88706901f12642e987d90aa51c9e393880ea5bf1b4c38252dda46e1baa96dc4df05554b6627885ed242a102296bc8250dd54b5602f813ca5a71aac8c140eb855a03aa968c41308ad4b3e29b8564a59b190c22452cb89da159a964c501088917562a985d509354b1e09480eaa58b0d740c852c3a436449c41a92c18c821c2295fc6c10e2d42b60f090aca57b14cc271855ea5734ae40a052bb8096169c0eb52b9a3621f6c15552b78fae0aaa95ac6530db21c52959c2e7041a0c4294cc74d0ff94a5e29592aca4f71b2c1d785c307c9485626686cca3a7190438151d18c820db438451c78a6a157a8dac6d323b546a61ae92a4a30f0f34201518186424a5a8aec7db2559450e098913f80a6134a878c3bf232d435e3218670a15303b425150998256009a842c5d723a51cbe1d3872e8a83150494c507d8a52450a838c53f236941a629f91a88a8b1514838482d8a5e460240ec53f230d1c8616187209037153483448198a7e4212406c6b124292016293913e8ffb14c48e847f985be49ea3f7c53f238d06f62cd81bc8fd714c48ae47e7836243c23f2c1b321311f860d990f08fab06cc86b47d38b260ed221fc1b3087d06b60d690a88ab313a483e41798a8a05e2155c53f0ab10aa60d682a8854f06b415342a5835a0aaa113c1ad054906ae0d5822687630e9c1d841c1834e0702222c5410889126e245849a8aaf14fc2ab47058a861c120bec54502f905d62a2817482f715140bd47078a861c1a381c5430e051c2e2a1870a8897150422544498a821122221c5410885111e2a08446837f069c0df41bb834e06ea391c7e10e451d4e3f087528f5f20743d747a5903a1e923b2c81d0ec91e4e40e87fc8b5f20342d7473b901a1cea25ac81909691dde40c87768a0b20b4282477b905a1dea1e5c79307951f463c987f88f5b1e4c3d6472b8faa1caa3c6c8050f191cfe402873e8adf206c2b7471f90361c7a2d7c7ef0b5d15be3f2856e8f9f1fac2b747af8fce15ba282c7d30a0912d63e784b48e471f4425a43cb8f5e0f2a004c72300114ac62d581df8352077a2a8c53f0aa14abe08f81778a8a05da956c4df0aa714fc2a9449d89ca14e424e52ab8246062a384c5430e1144be2a5912ea55313d493651038a9a440a8c9c1b5232542fe01a90bea19b06c486650e38366438a859c1b1216543fe0d990fea0e706d48394661836619820ebc1af03ad07560d781d487870ea41e1469789221a5a835c1b320d503ae24980ea83a306bc0e841d3835e074a0e7c1af039d07b60d881ec83df06c40f74229836608a22b2c5470ac9158e2a385628ac3151c2b0455f8a8e157a0f5c1b103d507a60d881e883cf06c40f344a5891a129224fc48d093d128e24684a288b3152422c45678a8e159a1ebc3ab07ad08c60d98230845706cc115422d836608b222dc54908b5115e2a4845688bb152422e471d8a961c7238ac54b0e291c662a58718856f06d415b42b9836a0ae215ac1b505690ac60da82b0856706d41595057836a415a953c12720dd063e2a6818e831315340c4418b8a9a) (ReplayFast.packedGroup 6 0x51fe39e87e2a8fb064c0c5547b88ee157aa3cce03046e3ec2a3bc199224151d66d782351b553cde1228f36a8e7010c0e74987930e1d627e4cfc91fa20b0c7f954718e9a05a2841d08302dd448e8918554a8df03cc73f546d9b863cac11f8edea8d70afc75b506ba0d6148aa34c60304553fde0ed8f849ea308540e74f4f803a0442743d197022139667a78e871ea20b6472c4e8785ae0b547434f4f9fee3a041708f4ea8cf16940e85465808204429b7c5bb26dd05c60538b3482d305a427d8170a8c7111ca30c4f70aa54fee38c871b0d7e468a2f5c5eb27f5517e06080bf004d517605881150311516e2be85810cb94f569ea8554a8b30d0c0b7523fa47e0fbaa2bc4ff08854ece8cb93b3233d51568cf919701d24ece0248108a2030dbc9d9905e883743f40f7412d899e04b422c841b004d13962729100a8a70104022849ea3f347e438d540980865022a28c08d018d504e2379412a89f137c2aa544d8fa21db2a25c1570eae4182a24c0970cc1511e25f84cf08114ed69da92aea88b1ac48ef544382ba04a40c554418d422012971c52725c54e6e9cd83b0a58f0574963543f85661a5437c543d803a08b2a1dc11927e950e629e94378c6e1bea004c0a5001150d608e93f4a86705742915071823a41c2a18c26f04ee0244118408581e6136c0ab8084a85f047408c89eaa6734ce42b1942d897a12fc8d353398a1e14341bb933928570ddc38b542981e63952932c52f023a4992a13c157243544ee07a913a8f0b449c3c24085823e021495747b9878e1ee23e4c7c9093550963038730a847508ca128f910482375aa12c235046e379aa11cf431b8e08ec79a5421846a08e47eb541f81ca04caa0ecfdb1be608ec7cc541ba82e50661b88a9aa82f0dac1b68ab6a82b0464042921aa827019c82d47b980ce1ee2a08c4f90aa9503e35883ff8e1245942a943f387fe0fcc26945b58b6a16cc269540d8a4e126a4e4c4d709b613644e451b7846a3e6a162c2c5281a46dc7fe540d858e0b2c7b342c59ee60b1481b540b8d624d9e9b38552a813169413581d6a80f15342a58384a80b047409f5403a36615526a4cd430dd23522a00c00d045944ee296913a858b0b1480153ff851e09da3c3c787106d4ff62758562a7f70f3423e840aa7f311cc2ab53f786c2047c834838c82b7056c59953f581e241c29edc0f127b54fce3159074a753047c9d449878e9a05ba0adc98702b64fac59b53f1869a49c29f7d1b123cd4fb68c7813ca7d713b48ea53e78d7245aa9b3c82b0fad4b0e2eb86c6a28b1d348a241138a7a18ac21a410d8226003c086529f81e641c24c3ca0d02b6260c4c38b36a3a713c42f38402930f2cd44c3929f0d7245ac079852f20c21f643ed85d3251246c424d86c70b86474a94fd29f166944ee08e86a122754a7e079852f20c21f643ed85d3251246c424d86c70b8617a42f38ae121862c9c2378065239d49d635a929f0e2d0ee61dc862708692cf62db81ee82b7056c599498186e24b0a0adcb2d141a056c4c08a8389da44924c0c19715062cf44c0895b27d2263489bd05f224e20d41b786b125812cf60cb8b3d14f614dc592811902ae03cc29786b106de41b42a28b418da249d259ec19714f6136c07984ed26ce2d02594c177226e126a541c983032e4fac26d848b09da2ca45418a790da614d483b855f14fa11dc53f863f078e1c8a594c4ed09b603cc0ab8119165246b482f875b20ee46c459e4b298a6a41dc2af8b2708be11dc03393e716514fae59d93e989da493a5a0c53520ee157c59f845f08ee019c5a093e7878e1ee20adc15b16654f96078831b20e1002605183b10f5a00229ddc043015d4eb62e191c0a747167437b5367a54a0e5c1e5c6d92195056e59683cb141a261c0ad936720c22cd29b3c9830fb646c494487d90ba61ae429780f309361b1c36485c309e2474e9dd8b2f23a6473a0adc19d166a260c29f815b16491fb62e1867482b741843ec852f01e61f74405874d02b605b419786c70dee170c23993668a7f0ddc95240618fda018400443cb9666260c9d18987141a14fc1e58b34a68f114424448b18da6451a1e5cb39165a455453d812f01e61f8c39e87db23621f5c8b186b908e622c459d86d323a60f2c09e51d380ca019c57090e7165d22c692793ad09e22cba29fc987141a2cd429780f322aa1f642e987db23622c9408e90c320e204f45708067268e2cba1e5c4b323a5056e0ad81590a0603cc29791550fb2174c24c83a70fb646c43eb91630a7e122c08e90c320e204f4570802f268e019c0308b3f1162002435887030f9a18f431f83ca8eaf1d5c3eb50c58bfa43129f1c37116754f860ab91e301961f5c8aa513b863644ea9efc34d073e4f769e886f6a7b70c6c09f53d9812208b29ebd06127ab47d43eb53d38f021d02948c05125214f4634286c6a31304648c453cf875a148a9e6c295073d4f2e03480dca7930ebc21b53c78fc64f1639e80dca7870dc48c453c1817611229dfc5270aa54ef63298456a7772cbc2378b34a773032c9dbc7d70fdd4ed68bc9060a767054c38453b18bca1b1a9d7c0b701b94a1e3589286a75b019c1bb87170a42064405880dca75716c48d151bb8da646ea59ec13d00ce2cf29d4c36b23114e9e8d18714a74b010c0eb47cf8f9e1eac1d8534981724d2422353a382e606729d0c0b91681))) (q (q (ReplayFast.packedGroup 6 0x185c61c8c611a3a33340e5825f03ca027c69e820518a201440f381eb00f615f401380fb01d5079606281f10b6e07ac00d8015001607a42a4854b0cbe06c42898511039a098430494cb19320792630d4e118f20aec06282570c2e15242a582930cbe318463b94c519a9318615d80c504ae31e430b828b0506339c627c399193530e615d80c504ae185c2a4854b0526197c0db8c3b1872313c6308201050633a2627c0c50a92152c149865f187207c42db81eb00a2313c0ff8c618506338a627c283188130e60f88c391a39185e2a4854b0526197c0f882330492093c12686171a3a333461cc20103fe34f41a28c508c2f334461c8d1b0c2e318261cc1f1040207fc61c805103d616dc63386171a7530e661c8c4f0c2f00c42f8859503821db43928616987707c463d8c73040207fc63f8345187531e6a7080c50a92152c63c82930cbe334a66acc71073231f2669ccd519a6320c66e827b19d9334e669828904fa31da669cc750506334a66ac24919aa337c1448c7b03e631ca66accdd1a3a07cc6664c79a9c2031463c8cf719aa07ec683828904f6342ca698ce0998313242658312994b01540f34c998a26152c2a686970709312ea73854b0a9a2aa41b88bc284af536412b8c4b1a6532162f886149897312c2a4854b0516321414994e8990b1534642836706e22aa2642c54b0a9a3214a738ac4990b15242a58365017a2ffa625c257189633fc13f8ce09897095ca6f94c719aa0a1467f4af595ea336212bc25729b930fe61f820503fe332a61fcc4b040230fa622c03b00fd095e12b80c5190a32646228cc10732325264cccf707323292622c0c503e607fc622839919320c141764c4583e252ec66a83451889322e02881ea990b322c1cc8ca5192a07c410081f303fe3212645c1f12976330467b85c303e607fc57a8cd4990b326457ac1e903ce16dc0288c4a8f2301440f3425784ae0984688434580a209b62db81ea84af352469540c5818a15242a68af529ad0316a778257018a028411982bb03860a3c13694bf190a3344a6087690f2233ec1a280cf18890d161c3834502ca327c645814729e152fe04b94bea993152ca6494f586e22bfaa79d4c518ee0a2c67654c5850209fc64141e58992132c18782ad055e0792a5fc5490a9a52fca62821ca9e3151c2a6819ca9bf342ca6f8cfea9df316c65c54ed86d20d8c54d54eba9ce34caa68c52b09ba4f52a65c1eb00361622659c6d32271095ea708256898f0dbc554425784ae0d2c6598c73098e092c65e854b0a9a0e0413f8cc8898f131c659c34b065e070c17194cb1966280265ac381061d32ce2a68a6d09961324659835d061e5342659c1570a562bc43b1c81d071d131e6608257818a0d2c15d82570ec6131c1258c5b19351d8e11994c10ec610342f9808b0355318e1078c5f80a216ec0f542578696095c6598c5b8a8e15340d042578696151c2a6826504ad131e2a3854d04af068464f40c5996a0d2c26384c90a96132c2a684b9018a318c0628cb518be092c62d827f29c23152062ccb5069615242a6826304ae3384a6e8cff04fe09e463c80c519a953a632f8d44a9cf152c2a6836729cb0d9455b4c638702318aa71c04d03bd3166a638c58a9c315242a680c8a99b16a42e740c580aa031265acd11196a09346364cb59a22533469985490a961534a6e82930732032465a8cf105063212a6ec54b0a9a0e02a66d4cd29ba5384127824d0a96538ca728aff06ca4ffc5e154e586e2538e2a5854d156e29b41b393ff15515386a6e94e118bd53462a5854d14da534457f54e18122198468594df850e3354a5f828b18f15376678827f29b1536e2a4854b0cf6197aa6cc5490a9a535e0648c84a837152c2a6941aa9ab188c2c440c5811a0312a63c5490a96180ca6354d38a92152c30185b10cc553461b78ae8a99f055c295816aa99b31b40e18af504be15242a680c918f1532e2a38af8a77f135c9df54c98a9a29b257ac5490a9a29b405c8af4a98f16ec33147758fa21dd2a62c04f0189530e2dd90b2a98300c40dd54bf8a92153404b8055019952eea5d8cf6a97b13d43664f6585a20b547b254bb9a0e080466042ff86e229ea17ec2ff09660bf2a5cc02d20a952de02d805508b152d62fe824f21c552ce2ca94b1234b1d9c30a46798bee16ec33c91a4a96300c482a54af8f5a1cb2a56c64b0e0d52ae16a82c11e7d52a672a8eb705aa3c1aa53c4e7294b14ec8cb54a3878a18ec22e403f87fa167c01f83c2a94313d408291a0a93f1674362549d89ba11842a9409581ce0254013549b89ba0aaaa4cc4670c7e526438184a9095e154c9aa8442a93320cc41a87bb232a110c2538552a92f379c7a182451fad52562f286caa92703cc861549190161f72a3cc011003e02ba7d7c5a30ded3d8e7ee8f4d048237d279dc1db1ba93cde01d80809c03380479e8de304823ec2700ce01047608d46e84e01a8f23d9a6f0c2f31bb703a415c4dcb9bc238046ed82391b95380611f8f369bc338047b182371f5d373e6e7823b04823cea6e7cde1046a373aa47c00d003a042aa46c00b002e042a80dc17f012a030a6ffcdff20363ecc11d8e04a03708f41238ddc9bff406c7d4823f1bfd522e0b08522a9133e4c7a282351fa5521e7a28fdf04863f4aa42c5a503a5520e36c9438800300040d55481851e0e7a2eac4d70ba9) (ReplayFast.packedGroup 6 0x33a299ad3350fb554b62948554aa570ccc51b538fa71e1e52393c6730e4e11224e8c365222d271e2358471138d272e4e5846513a154a61c3952786aa3c5aa92c36502f1209e4058826aa47055c8cd552182ae0d940bb551f86de2e1a2f5c0790bd5547636183ceaa370dec38b551986fe3c6aa8bc4eb08f6157a874c4e321d1545627583cd08f610121e8c3ab07a1544e3cc8390aa23425406d550f81ea1f22a86c6d31785542e1b48361176554263db844aaa0f2ef41b48be6a01301ac0a042dba0120b6c7ac4ce18b0a16041d68ce0a19b0874866822299b715f41d58581075a336aa82c1730709540e1b58bb2aa03013c06146bd86260c2c35e82b6a9ff0a3c1d254fda2c61c22a7dc0671ad953e60418d6ca9ef011ca6554f381da53c60e182f29bc3378417654ef81d20ada9a1c2c71ff101ce9a18073044553b60f381e900b243f2a75d16323a153a65f3836f171d4ffe0e193fea9cf0a4c1d254e1897a12fc18754df809e01ea95fc375257d5376185831302560adaa6dc21f28ae088aa6cc119273d535e3698beaa9a71b0438d45a38b461292a65c5a503ad53261b88be6a98f032c9d454c587aa1172a5fc6d90df5205e2a483cd102d52ee111934300724ffa9a1d343044552ce0338b88a90b0a4c1cf461d8c3a16229a1d34300f952061ba83a0a8fb02e45ec547b8da64d9aa3bc20f00a201faa2bc05103dd0bae0d782eaa88f0724179541b87c2037aa0cc50302f14f8e1b08b94a7b753b455b53a180160034061538d89d611ec8a6537ba7422a129bbcf4928423e5a6f9c3ab091e134a6d0cdf3092e36829adcfe5047e3e52808c4bd26ed3f560da81b1062133ae0938ceb02a139d67ea8fdb092e39d2450d0191d22125c808486d809e00e403f486b90d621b4013485b90ba216c013489d913a2284013533f8976158299cc24529654cce29593d4a52304749ed5157823e455a83ec6a120f9466e1b2919a898f0d8c26351d3869652028e8c6b123a1175629385d49ecb0b647b251bfa832461e3809416a28f14ac9bd4ced8a9633b2841c34d0ded3d46369915a9a93083c9484d458a6a51ea6a1c12328f934fe01e8f509a7b025c1144d3b825e4cfa0dec4db2665069e0d381bc8fcf093c3f34d2f849e1f823e9c0330fa5203e26b8527101d316e2718c5a9a4b13bca3b4d23832e4ce268ec53725e1346e31f94570e0d33c607b8cf09a2f1b4c1b491389a2b1d7c0bc4d0b8aa211b4683c7dd101619d235fc19922a51aee35f86bb234645f438c4817891a205a67fc461078e110a2acc0790ab133ee8e28503228d33de03380dc99e3149c26b938c99db123c1d584f50d6a134a675c4bd06211f2635087c899d3138c299919699cf0d2c1d24ce58d6a52f2671c4e9232d3386371852299bf1b4c4894cdd9cb23a3c15f8e5e99b7196c22e4cd9842a074a66bd447210d3356259817699a70a541d241b7836e372c1218dce965314bc5944c798d8231e2089c47907520eb40894cd18c5a33361a886f699830ea41d591d2997b149c84193be997313d48924cb3842e490a641c217189131f627a848f07561ae463cc12709a52ca607b8157165131c61998c7098ef04bc1894c7583860a3c1114c7181ee14bc8864c6984c21bda3eac0910fa931860e182ec98bf11f48c34c5b8a66127a62ac5db26b520b626d882c989f18443384c4b82ae32ca620c55722f205e261dc4f90a0646fa61cc1e51a21182662d81e5193d0bfe02f80de83cb15242a58c550c12312ca7081e5052a197ca7941e58c1231541ae81e5198253840d884c909960c3c15782ff2992313c61d827f19c632f40ff8cc30402310467485831871313e3048c5506ba027c0f28cc129c23184a7946098c12313ca6e83990a9215340648c70989f15242a680c918f918263048c55013e31a462f828319ce313ca6e4c698c123154a6d8c7898bf33b4692827b047608d411e8cdd18d2333469f820918cd182662a8c7f013e2cb43048d45050633c24c4c5b7041216844c446098a92152c32f82950cfe2b843048c7504f6338c0fd8ce88c1331dc62f860898eb337c630c5490a9616ec0f586630016318262ac09f0fc2315262cc21703a531566958d4329c232e417f809f048e090c62c8c7318aa428c87f8c75050e320a62cc28b050a334487f8c5899a333348518cdc997332e469942ff813e152c2a68cd105fe2a12668c09f0a964f8a665c229045600346304cb98a96153465c83990701332605b80bb159d330e6618ce50472348a661c235048633aa65dc05100f5326e2bc822c993341a41c84c7f870e152c2a6838129d531ee0d9822d0b02009a63ccd2b19e208f46a14c7798ee31e466581f319b531e60fd8201197531de66b8d1703ee330a633c043290931862b981d298a302441144c498b42311e02181d2987f16dc0f442a58d220a9261cc5b70b3a532a57ac5a10432185e01e81d284af084c12b4609987e330c62382031a2d1446190808484af16dc062c05103d9027e06281f10992152c265854d013e0d2c1c08c4b1a2a33fc12e82571992144418941e58a961534a0b941b1729027e04f94dd03c9144610081ff1a5e0d14624425783e2345466481f3040207fc57a41e5813e312c69941cb986e192c61440eb8b7607a204fcd1118f206c4a708257018a07c415d85490a2a14442a582930cbe)) (q (ReplayFast.packedGroup 6 0x5440a6804f00760252b27c03d2c9b16840ea564b8926123408856498a761bd2b23c58b0b560f8c33585ce8463025c118562d88d24f8aa4bd4972c59591625584b107d904de27084b1026e0fb2905c4e92415590e0cc815aac831b4c1b4815706761d7c1c7963f896620aab1ec7b722c61c2ab1dc52d06765822b1cc0ed21d158de1b983a0ac6b076c14655bd8d6e1accade8588ac67194c9b1563188ae116c1ea80c2ac5f014410580809cb7396c1668f58a92f58bc6f78241292d58be12182451bcd58b67a48dc7048e525a1ebd0fd07ad0c0e3588302ac571814115562981e21512b13c1230326421aac4c7b70196562297dd07b01624bea752cea520320b547b9562581ce0422b11d453015a056ab10c3672581587e1be961899ef11c467b538d8bda01e49c6561d88de33dab0dc35f07214c2e360871c8e17112422384af2615112e36082310c0a1c520bdc17b02f212c425985010a06112c8f8870aac33048c0ca818eac2f00a42c5961587c20ec2ad8c25529954de615882b3002e15ec0f74e8fa6f247425f7d5b117de11c46034e899d123a3c16e8e5aac270d8cb08d1751ea1583e1b0811f02ae1d7ab06c6b526e948c691893f8a27b12a489e560b8a561552b04c0f30a8956661b49598ac0f049c35c8fd4ac0b0c5c1c5560386f64a92af7c5e30bb2468aaccd163019657baac6cbc30c7e2efaac3c17b02f212acac6540d8f6e032cacc44a78eba561c3dd84a708914f8e2948556a69702e406587b725920d7438d863b269543c627390f0a7b74f8c9ed50d389ae5032868c30521a2434c1185225a452489297fc53b25fd473e27091ceac0311ac339472f80661cba68bc5291a2d04b6094812ca63f119498f4b438d822d0aaffc5290fdd19be31d866eabfb139c89255fb8bda1022af2c7d728330dc4a0c533d878a12bc99e845ca42b12ec90a52fb81b6028497d55c9823e5722a0cc0cb28325792afcc36106d22ebaafbc37123b6506605b9418abeb0d9405b828ca69302e423495ed0aae0d743eb871d01961edc31d9348abe747d4af055f184220a7aaf7c17902f6140c256549b88de526aaf6c4690aae4b243eb55eb8c5e120c21d5411816e455a2a0c0f50ba9111623480b909ba1fbc1e387d7088a1edc2a0482b90561e5266ac0cb22c61c1c384850319a941a61b487950f3a41a48b19195282212b2af4c6d3066a0c5c8a755e7867e571aaf2d16301960dc425693c2abc71adc36647c98a52135c3e455e18fae155a8bcd3a922f2155aaefc5d90d9957768d9813cabb71b4c37655d98bd2088aaebc49309220ad2aead5470d49346e38484af1a35574e8ca952ca5e74bcca5653f789be0c7c9fb52f3906a02f497955d18da61c1aac7d58f277d573e190880ca98b104ca6255c180ca57029cec473273957368ca9127289e13ec90d55cb89be04641b786b127aa30ec27d906cab931ac483655c78c221bb2ae2c4e723414ace35c82ed0d8e1b242d084bf09e20c4495991d8a6f34de441a55c389e2570a8c0c06b2301570e1e68475081557061908140ab7f006c01083ab01861162adec5df0d8d4b263db80cb017205ec0bc84b1259156ee26f952cab7345bc15553cf891e4f3aadbc23b1f3556d623982aaab67028417f54fda9fa1f5aad8c46f08e62fc2ad7c5b90cb956b621e843908261222ad5c1271969450e8a1807e85d706d4175466d8c1619b2ad4c41308b5569e84086ec8e7f1cfc3d455a58926124415c55a38c2240caad0c6d10df9567e20984790875567602f814ea40f1524903535188d202e43db80cb0a0613fc9a843c18782127aacbd3a917294ae6237806725714d3605c934ca09f40b4374904ea693565c9a4559b8f4a1fca9a4c4692691566605c934aa5f7104c23a9591087618ec97d559789621122acac0b719ed564e03483ecab23104c23a9380a8c34ea44d044458eba032c3dd87d728c21112ac7d4c70fad4d5638a87170c760d74ac3817909f614042a99355088d563627d8552ab171b041ba871aab1302e49a852ad82ea4d2427d87b70fae4ab2ac3c75d01961eec3eb9462a77b104c23c93bca93b11e4968533588c24cd4a4e47578eae154a8b6d16d22f94d5e25e9356ab0b18fc51e55838db2457aac0c0f3093555fe0508168aafb00440118108aaf70d44a7846bb8d761c5aabcc00f0aea0adaabbc2391da955d68a8955f071955ce1b2875ea12f117c84b5571848a3ba2ab5c46d2ad555be23682aaaadb0884959821caad71f5ca4d538ba7161e72ab4c3691471559e02381ceaacb1a5c83386fcaac735b475b81f51d994916922919eaac306d40d88314aabf1e5c3a69236aabb418451853e386d24f8aaadd4910ce55566058907aaaaf286c07a8a5aaaab0cdc1c95521823254823d9c7b30fb9554e1b88178aaa301040854bc5978a11b42308bd4978b2f142338bcaaa1f14b4a875261871e49840b7554f87063bfaaa6c119023e26a2aa5c02d037d44ce0ab9132aa330da4a8c5371a6e210da870d0e12561552627b816ea22f0d8408f9116aa8f15bc408554582ae4e461b29390aa2354440bc5543a9da55060ed8eccaa7f11bc06f519b82ae0cec8cd553d81923862393c6430e4d54ee91a8392aa73029c0b7475f8ebe05daa9bc33b14294cfe29a8477267e4b42a9ac0b91a2954ce8b7952caa6311dc2b0552f877e) (q (ReplayFast.packedGroup 6 0x11c7218edd0e4242fa409c7d31abe5cb47548233213a3b5c30583e11026011c0e78edd05d23b5476986e9040a1bdc58548138fa6357cb968ea90466427476b83e1005e164c3058e430f525c9c6d796170e423b747218d5f1da6052c09c82d913251c8676e84970e411ea684e8ed70b26010c0e78edd0576125c1d987a910261c8476a86e90d511c861718ed10e423b4ab0ac02f2c291f4e3e98eceae5f1c8485f47d3ae5a3aa41198af51db2162c01e860b1a7e336410a85a71dba3b5cb9797271b5e0b8c17487d2a14f0bdc853573380fa5cc600a80aeae5f59ac05751d984224762152c0e305495cb611c8ede8f5b1eb4396806cae4f5c9c6db8daf047a36f2b95cea91d6608f47585577ae56090cabb572b9db608d478847d39c863b4476984970e421f4a66cc03d19b15ca6b948ea904823b52b94c23b046e3ac23bac7750ba15c9eb938edb04763c42b93c247047e3b52b92cee9047e3b3aaa4c7350e6e56243a69548ae471e6494491b12c8a47b29fac32527e91d8e0ab833b0a561d8ab90d09d09455c7e273919e99ab0da466a470b8ec220dc3ae87bb017218fc385571dadde476e0a991daabef20bc3ac95f680c743bc363406180c60182b8dc0ed2afd4c9669d8521264902161b0831f01095c66a0c8735275d5c5e1e3846508914b8632592e0ad0b5a149df52398d6a48e2b8accf90dd23432b89c1570ebe0e3c25987950f2e458c3a69711a46e1c12b87c6db0d2d5c3629580a72dd95c2e0798498ae130da492554fda9fa4552836c11902ae0da4836570781da5712ac0c52f2b014b5e3e2850325ad5c1607883252e0a05a43a6879707255c1606a970387265c0691a813aadff0cec1c9471f81461c7c3d183b4adfb14d423b8436adf714bc079816aadf317b4b7156f78d6a4392b7ac5e52d015bce0cb9120a41348248cf4d1782ae345a9bec4ef0a6e157ca53926f0d8e1adc2cf842726f918863108cccade301d40a756ef816e554ab76d6530aad5676ace80dcadd702c40c8835d071d51660539458add3029c06f553f80ce54faa89d1b12a255b9e27886ccadcb0ccc678536d8a7a18dc9b656e389e2102ab70c4510cbd53d6a7a8a6c829b048c0a643f589a60fd40a856df836a06c418556158b1a5852b6ec539076e10d2b6dd68b0d155b6681a8fb12daf09f47c450a78586429aaebd5d720ae1a5429156d586e2476c0a99396a10f01e48434121824203ec8bd5285a50a1552835c09d0bfa41aab69c34d257a33a421386f6a2e345c48aa56d1819e04f23f6d0830d8e182c3f656cf82ae445ab66c019003e031ab65c12303111c9e05d87268133026406356c99b62033c6b0513f86ca0d7c54d50a1a14202a263cc54b18f10496092913eaa97552c75556c7847e3cd2aa5cecf046e36c22ccc5992a9556be26986012b5d45461b481570da60cec8a89119896644628a1d2a7024e45ec01d86b909de151c8489375090e14248a14715ac5651a438a45b38b6616d41fd84e7078543ce2f786b921e550867a194211f212ca626d811902ae03dcb14941505a62ca2b62c4e70a765a024c3c0a7130d5b0e8058f6703e63e22b60c15f03113a2600782b88ff30dcc15c42db9d121fe416d56bf842e4722b5ec54b06ea1b0426985190e2d193e3279380ad770cccb5cc31722354936297924cad6f13d435a81230a9a06548ff85090a1a143c269936108aa0622b5ac1950acd5ace199852b22195ac60c280c8a14f0cb485382a8ad5f097469f56ad8b2a0914a5856ab8d720c3ab54c4df23bd54c629a9530ab8f14c41a195c6aba7574c41456a7821a3a6ab52c4ed0a6e0d3484196792d015946b28818ead470d3ca4256a186ea407a698cd3129da3e2ab4fc6d310455a7627a9216a40b0c5c902569ba2aa5a66a7587d6ad2f4e2c1c7554786ce1a9e369852909be15548ef87d70fb21f8c35786ad22c645243cf87070dda1bac1c686450b220c94aa386a6ad2b0d94b49c15706761d7ab48c33b2c331b4c8a755a988ee56a20a6c19509de0534b0c568f8d620d8caba568d80b607aab45d12d0dbe4d820a6c14d03155a263f1879f2c355a1e1918392ad0b58f43eb50698f2a41a440e916309524c22b41c64119a95a0637c86c70d9216cc946514f863e453ab3fd0331ece08e47d855b9864a137cadc838cacfb0da466a919cacf7131425b814e8c4f189c2c4533589ba0f1c99a56798b3a1b1a055c0ab015a009a3e7c3a70f9d394e35a871a85bf0b7c7258f1505b23bf216fc2df1c920b4c72942df85a20b7c782567787be0ec22b3c4ef0acd59d61198228ace70b24b38c2cd1d69547609384f32a3907063b381c09dd73bac70982891d75385e1448e16acdf02bcb36c08f031159ae00a800d00fd373e00a800d00f5372e19d8b389b8b372c6e78247047a3712154c691055106fe2c781beacd33c5c78d83951ddd599e2908190accb0da42a25405863e50128f6c4e123d90f4627983d1004e01c4202566380ce53e2b30c04f28a1597e0cc91feacbb09a4624473f8472436207cc0f90e7e0ed2b2dc2c91df559666c483e1204d595e00b801d018d533e9b785bb0192516c32f865d21f215cc8d152e982ae4ba42ab52e782ae4b9ca6756558a56533c3a687d90aad31060ab8c40aca751fc06d456b8ede1dfca71856b0551469e0c981230d6a469ab28c4f5029b) (ReplayFast.packedGroup 6 0x56a1c1c42b271e2a0c59c8b2d03362c9408f83610706283c24281570ebe0cbc27785370d8e22bc45696f4941f13bc9f98d45141d4fce790874514210e0e27785370abe117c5968361166e11fc9f980b925921e541c7832f019238ac71a8687297e0e0a9f9ca0f266e12129e7c391246a47b29d5c06709c20c7c403d513028110ae9c78a83275610ac0cd84ef100e47545404807833613bc4038d4514fd201e2388b2d03361d143638a8527b6170c68d863f100d48661b18d1b24314eae83b8a7ca71f44d459c538186fe4f6c78d536986665c1277bc19b2da63bda7e6c1f31f994c9eac0970b263b165caea52f981e63bd293fc4ed24cb1ae49b9444d889a197a924d6e11e59473600681d6a2b30dd43608b0b0e2d43b61998392a1b7182c99343f587ea1b2a865c105094542fe66a9158a16b02dc9754f2188d63c8268dd1630f6e18fc2358d1aa14f0e1c0cd4f2586c2047cb494f2186d23c7e31f870b017205ea78ec4770ac93c3e8ba87069e1b488c5974f03821a3952780c32501ea492277bc19b070e056a77ac4e123993b9e1b2963a9abf0de4a69417d823202dc6af817c9db314d4b2f4ed38a5e48321ebd0b907ad3b4618f92649d97055c4164ec782ae451c88481769d8b1ae42694ebfacae062275ec21306893ae629e93f29d5311e421c4e4fa21604f2722c11d2b9d031629d848d294e496436391050752167c024957d09921adc35996250b124a340624e419bb60ae4179800f18b132ce65982ec9b771b6c8654daf9aca1e4475f4d6b8af61b0c6b1c2b7061d358601d931c9abf425467b4d5d8a76139c9504d5ba7ba0e923abc52b02ae1d5a6a5c01b004a04cc6f94ceb89ce1b3266bc067078e02ec23280dd24ba11225a5c11d063e49f48f64b0b8d6a13c4af786cc932f05d43eb89738956154a40ac6b51ca64eac38b48138d6a5a2ca5e481180d649fa3e9c36b0e591f4622a81908f53137c94847a589be1e8e08e95c08f0b529c29d8faf25f11dbe08e95cf0f0a4f0a396c531068258a2395c1e901d616f438d46a9831e0634268852128551a96010802502c24f3a2b5c47d270115a6a3386f68857065c53d43b5a71e0e2a1d9c4df00ca11a405d80dd0e6a1cec3db87dd28c50aa62979608854b055ca0a41ad8336454a07cc38b22de4efa071c53b21d903868d99404818b17ec37a406d8b3a19dc31c40358dc61a541784005ac620322001d72d1d6e001478e806d00065cb4777804b0466169c0eb82e3213a07c485e823f19b2082401a80e10852352c6da8dc11b3e36cc0628dac81c33c0477a8f211b2639340628ec4806b08cc84e8209042e169c66c804b03ae0b8c0f890bd006a393c7928ef71ad63c0c76380c5827236ba01ac233213a08242d38cd90096075c17182bb03e242f433580c5006a39047658ebd07c615a43f8877f05490316335858b03e216ac0628d651aa6358c0d69368818b16ac1f1804d2c8e1fc43fb876f0efe1cac0ef80c505ee39241528f04818b3bc40158e4680db0014001823d0c1608ccb938f0b1dca3bf42d3909d19b24e940f882170412359c7878ec10b5601342148f0d07c6591c3f887f70ede1cac0ef82f71de60b9c725802b827200ac0364005ae5a3adc062802f254600142c98003047e08cc07c8ee71b763c0c0218f2501c642f41748575216a07c41048ec729de3bdc16182f705520434084849501c20ed42b587a285533b1c7818ef705ee3c94161805f075e335c6758b4b07be3c7c057842b003a338c08840e39e4a3c0c017805f075e393c0a5813905b2125c0718ef705c60eca071c4970b26038a07cc0c5005e00142c98003047e08cc2d090bd055236c46da8d9f2d7e04e415d82e31b8203e46d942a98466168485e802f0b2631249d2821705760b8c7718e451dda3b8409c80f9892e038e07180f8818b4a8c0028003047e08cc06282a91ac2352c6418d6a855308cc57a8ee71e065abc79282e905c6393c1548ef6835b1dfc01a82f703590ece3bc89968553125c2c9972e818b5cb475b4035806a35741048d5a806b083c10a8ea6800b000c11e8f1680073b4c3968ed70b261aa41ec972d1d5208cc3d28edd00060ecc0e781d1008e00f42d08e431abe335c76c82d9040a04e44b940038c165cb475486a907b21cb476b85930f4a3b7411997271daa010c62482d30dd2074c0e78ed90ae200d472182e71da21a443528811102a1dbc3bf87ab000a3ae41d88003005e0aa46af82f5018900d601a87a88f4b5cb47548ecf0e5a085496c86a88eeb16ac3d243b387660ba401a8e428e5b5cb475482330b4e1cb46af8cd91d9d1cb67698edd2e5a3aa4119909d0e5a3ae41048ece8e5b1644b968ea9046642740f886a907b201343ba8e43005604e4036872d0fa23b3c10b90db1db11dd62c8972d1d5208cc84e81f10096169c0eb86a907b20b9c76882f71d9e085c76c85ab0eea4ac2354d72d1d5208cc3e98d5f1d9e204c0f8821704123b6475c8ed30b1616ac5858ed70b4e012c1e181d7092a0aec76e90a7217a0b9c76a8ed10dd20bdc35494e30ede2042853c04b0b4e57141e14daf81c6429a585d72d1d521f4c767881303e2085c76c858b04123ae42d58d5f07c21e962e887f30e431e94b0a43b385d2390c76e87210765204e767972d1d52182c119909d1dae164c4098ed90b425afc62481d32e4e))))) (q (q (q (ReplayFast.packedGroup 6 0x17dc036464f89b6560220cc4190c9d4d3601e962ea6930eb49a44cdb99b60332641c25f1905319e1358c66a1e314e4878411382260332912c0cd24494d2e29e9564a5ff138497f4009874e00224e5c46b269901ce0058072938f271c4e55349ab7e0332979c4dd2add4b8e1b4951ea3e31c0c8f89716a173501c0f780592171486635b85b72979445e2419160a0a714ac9b2504d82ae51627f5d117072213ec7f3c79d1f9b46549fc4f7f866e54e27bec11f1d8d3dde01c93889e8f267c0798a1a9e63166c9cd81a6878314e41e04e279fce3fca6d3ce271b4e3d040fd8f469c4f3cc47bb82011ef9369e0fb8fcc9b4b07440e785732801368e6d28da70586368a6f8c5952971374e6e98df105123672331cf7f1fd60a24713412d8b62180c0d983770cc2198c87d800d0042057c05f867d025a062278fc12f0d7927f64fe81db142538de78c8edb04f23b22620c52b188138be1b3969e9c5b0cdc1c74e1d89ea064c9a94cdf817a54923dcc4650f7124f605380da894f414c253904c91ef14d48fd48df81e64b8a453c64b06ce1c22253c4971d450336253888b019a337c27688f711e2219476c88472c5223fc26d80f30a6a157c22f87b920ee23ca066ccdf11ee033446f891b2432151c63e88470d7202e4235934b0e6a03740328067114e439c47948df99be151c0668c7d070e129c46f8e1d27d6593c49e4e1d99be033447b86d306d2582408a92f291bf3c8447b40cd819a2362385c46b1e3d033600d857d03de008425380cd06c20e1c47b8585004a02f415c837b1c5a387417b8e2e8cb311ac38544a7894e1964481483f86c60cecb084659a4324d040ca962909da477471b88f70b0215f433293490cb2246c31f8013032a0094085846b1d46237c41f883906c6346c3ca8735071e02ec0b280da91bf435c42e80f311bd4d26b1484ed23ba1ad4b1895d512262364432884711fe045418f87af2dfd48669f5890aa1af0c7c90c4e3799be23c4670c1972681337e25389028f5f4fbc3cc46e7ac7a5782352c58d0f5d129e47b84692b26242c71b88f328b61f6c8d886a5108e1b9c4458643094d1b9e26f84f107520eac8ee88d9023a1e9445385ed0812017c09e80ed0ef223fc07988648d4b23dcac9890b1c6e23cc234945b0fae1edc06584f107521b9ca53853d11fe1a9448d863f269a346cb42888b06ba02c409191dd031e23640c9836311e11a962a7968b0e02152c35a8ced0db24d2435246e790ca153cb45846928b61f648a487d722c613c4489974111fe135c67d88bf19be571c457809f18fa2364373850d114a246c35a8ced2692222a452c63f0d621c0a373c46928b61f5c66f891309ae33ec45f87dd10161f8c39e87d90dce229419d816511e2037c06d805f0172589c4454cdf99be4d44ba4891a914b244c8a4848f2b8e2294457815502ae027cba48ce08dcf244c26b8cfb117e45243a6848f0baa1b9cae388af013e435c8a388a5111605546768ce0a1af1ba486b46e78dce48daba0c3a92e81516e1d493bf11fe529c9f189129c6f153c47b846907b2122448588f70042006c063945b1c6d564e47b8cc111e6564c4324cc189063302ba4cced1115564e29587ef0fb64a2426e83c708d21b1c99b85c32b26229aba3c333228d554e05e9552a8e31f640799470ae7f1f643a6973eae8b0ea4ba1c4e72e8314e48cb573fa53e0e24906573d863e4a7ab9dc0f328095ce619d95daa4870db49215737a5321f62b9ac11902ae4e7ab97c33b281b0c7c1af9170a55b019406e44a7823202e423484a72559265e295815708d202e4253940d132d5cb63ec874d241b14ac90650db8a965cb2452c53107520eb43a6914902de436c37646a58d4a2292b96c53f0d495cae29d83a9232d599e1bb8d42abf704bc0d2818ea72f0de487c812f2ccd4b6603392d909e2247296cc3a90756017c03395fb1239396e05d80dc9157019c03288aa9cb318dc8414dc580be4b6266eccdd1cb20b0c1658e5a836f06dc6e25365a6ca4e5a448c3a900260094010801b1122529c44e568bad1621bc298852f12655a2e294968aae0b07e47c056f58d6a546ab49c3872c055a2e29585272c8d33b60918cec926b0ea449a94a7127958c635a96312ba9593e29b84ed24cd24ce1d48939294e24cab23c3a900260094010801b10d6529c4395631a54a060c89a5629875233a2b04c6b92ba937ce27386b91be54ffe1b194448d4b1b6435250cb86964ffa7acc4e92195337672c8cdd05820b247ac55ef8a5e0dc459455d58a8e13b46f955cf8432593aabbd5772e5557061bb83a0a3bb1ae42a6812f1be537ee076912a98970dc46254dd98a32144c269476789ba4772309c5f10b2a184c3b394b89b9337246ec82391bf5538eb298552a64751fcb0e40d982de03640aa93228c3b18a430e5463808e0ba40e7459985ae1662a0ac4ed0d894b761a0915501e24b72900c24919b1041608292008f0b1e149f9c3a9294d4f96a9684a925bd4eae6e98de503e6371a346c5e90d191e162738784a4ab0d74a22524389be511259ed2552485087610e8b3d04451d7e08e93e488570c7cb0d43838ebe0e0c2158b38a71f20c48d88ef49def1e64b0d4a0f823a4eaa215d135032a260c89a8197165a0c7c7e89135032e13b4215475f95062c92215d1d505390e0e59c938f0706349477b8387018a) (ReplayFast.packedGroup 6 0x2f0432b8d23030a3b5409f96050db22f048aa87db23621ea4ac58b928caf1b644dc413f8db204fc3a289b8899f061436c8bc0827f1b6409f93e917c90ee615284e12e3904fe0c28ed5126204fc36c8bd701760ee209fc7110db2148409f81150232064455a413f899e1c3438886df0db2148428e8913121e195c09f8191016e2ad2267c4df0e1a1c4436f86d90a421474489890f0cae04fc0c892eb156904fe26f80f1097e133c22c845f252e1f6c8d8813f064e525457e493181621b7c36c850d0772194c2288931252e1f8c489890f0e7a195c49e80db16720284749493188e62fa21dcc63b0dbe1b6428e850d019a3d7422f846f08d211cc6148c1312620ee48be4f5d819a1b6494b87d70fb6243c5e08bd70f6e46c4b8b87a9179a45645c94ed58db22d82749c635252538c699181c58a561fba0c2c6d9038a06145b04b7596161222387c52b076b3f9c1c741859eba3b540e295370db20e1c1aa8f91076a06141bd8f09038a54dc36c838706aa3b547ae83b5034206167c88fa90dc2148428c854b0246061480e81911c623e1c02a81ef09ea43f20c2cf911fb23c5c3878fa90a3a06147498e33097602ec22e8b749fb31c3c78b8e93071e1354a9943b59eba3b540e295370db20e1c1aa8f91070e0ed40ca837b203d3d760e28f5d1daa3e447ec81c51daa3e447ae9537169e284c4c78f139e2645527ecd537142a26445ae831f22e13e461af8b489ebb3b540e295370db20e1c1aa850d09da3d7428684ed21221ad45a4835f1d2714642a5901f1f52060c0c28e931fb13d761c392669e2745bc1c74ed59f2207147ae8f9106ba394c76a86c10dc2148428c850d0a9634ec09781911e2613b42af84d3089e3f6a7aec36515113b561c385210a32152c27a960718fa049c76a8c791eba06447298b0b08a93e460e295370db20e1c1aa901f1f220e1c1bc96849f230714a9b8f909fb716e422a91f30cb93f6681a8e331f870a247c44e93a1fa42e20e2c6d9070e0d540e28e931f861d1436f8fd905663f6c1bc8ffa9fb70cd480f4fd98db20e1c1aa81c50e8a0cd47ec8fda9ff74fa40cf4fdb9ffa402c1608e9a9fb31ad4882810c9f87071436c838706aa45fa7c8c6d92a513a4e1c38e93038a0cd436c95269d273a4c1c393e903493c4e1c381a49d273a4c36c838706aa1b7c1ae86c11e26049c27a8f798d96053cae782da9ebb4fa40d04f13824e53bc1874ed58dbe44aca7791129d83048c0ca818a9d270d7c1ae836515361b641c38355038a3a4c4d08325066a402a749c8d711b21b7c15986e10a421b442868123031606545c7907d171a13a435a919f02061b2c1628c552c99238e298850d0e9a4912409c0472c990ed628691fe838b0ed438881c4876b1b644098ec1070e0d54a95900b062e0ed436f86e11fa63a4c784870d0dbe1b8436c8ed50bd208442f285db29ba197447188e50cad3b5636694bd09da067a760c36515693a4e7e9901d1c623e1c1048f5d05aa0afc74994ef1ff5071636c838706aa54ac409900b076a1b840e282311ef2397c7898ed504fa3b0410493792e153de67ec8f9104fa3de49bc8fc305863f6a0e2c37b0db20d5436f86e12d3e3f64710828305123e447bc81b3089608ac18281e300423f0c2c482bf038a3d0ab4fc37b0db20d54370969f1e26385414182891daa3b041158249060a5c2e75882bf1de55a7e1bd96859972066a7d4c711203d0ed64098fa90db254ac55a81570db22bf41b28323016e0ed2a69cf7905123f62a11d4c329a5204e370881306f21484097819104621b04ab086d9070e0d5436f968506260c3c0f1907329de007400780250b120b6c0e2820928462ce2b42c6c10dbe0c4c187805503d641cca778571001e075416d5423846602bca1185a51bcd581636c8be490275a1436c952b2d3e0d74b858813062e2f940ca89b9023a58143cc91b123da5c7683b8bcc90273ea42a786d92a565a14b4f87112e160e1c0d2852b062e1b649188913121e204c5f4570b8db22e4ab58c32520155a7e36c952b070e0d545c9835f203d5a1636c952b2a513ea636c8a369c630a2413e8e3104623ea2988c47708264c44949567787ae0c4a9cac10d27290b4616982d1100907062ca81c10c2958c60c281a084b309643f05307a60e1732b17c5170a1210f2b13c517091a142485283f7087558260d98491091e17f42d28588abc308cca3455d58b7607ac00a8660ab7f1ba46a35599ab36173aac9c0f313715606332829eaadf163c0fb85ab0b9d559633d85f70cb954e610783449faf0104b254c43991204e46214de79fae54e46eb823d1bcd54e6123823f1f213f5e6f78f9704763f5aa92c1570da65c72a8fc5710ae6196aa67c01b0042030a8a6d5990fad3d96af290609d3313cc03c914c8e27133438984569cbf06141cc96b1033606842778d4488a7152426084530a450b6e16d8e5f1eca397416b8e989cbf0b6c7b282cf05a6397a9bcc30526f13cc6074810a9bd70f747984da19b4237aa7c7c2ab0a52569a6f2cde51e8208dc7c754b981625872834c36920d12ca62978b28a5d314ac974545b8362533a95cc4e125713cc601b8f3091bf135c46f54078a625ce23dcc4e10f711aa61bb86a8a7df136cb8547158d821c529b2c5932ced372e19b8dca8e7f165439f50c584aa43122ccc1ff0b314d4635a941480db)) (q (ReplayFast.packedGroup 6 0x11cc57c4f0594e629c432084731e5a3c8c23a865e9dfb11cc9e3905c8fd314a498a867109661ac435786ad0c1e183482d87e906553be6239965320b93bce360812f06264c94a61818e9de311cc33a415f809e0324063815f1a86373a412c2611bc10b7e369811f26090b764128395051e2b8c163c2dd05be0b1c7788ef305a63be2778c2c3057a3c52163cefd1de20b1c7824eb5ab9e1b1a757c57b218d0b768de8eb505ba0b4c7574eb59e0a0b3c75a52eb80be4eba3a9c8290ea605a216fc2df008e53bc2ba81d4a53b1d8441b91d0a0933db416b9048904b0a3c78d9297253a1ae497094f5104a1c5a970d443025e063c78f8d6b21654afe09f92bea5572e445758aef08e61904924d2491e454a76574836d15fd4a5e35a813f0e2d49e62398756a4cf18dc29e95aca15f02ec97045918b2242ba931c1930246594495551ff94da2ba4500815715f246b457f910728962bda8fcc13f2de947ce159869324dd47160539262a2ff14a4af34f7f8a563dfc716970d02aa02c4962517d86c6502a8b4c0dd071e02c41ae881a92e74d640a58123034105d639a873b01961f744b98174a2bb0d44a794f9789da35126f7cf491f2e08dc6f7513b871e1e543ce90b9a2c646549f24f73857e0b0c7b9507d872a4a927a5c10d1e620bb2702c39725493776b928db09b9b38146ee8f39047e37326eec24504723772702ce051ed208dc7d94f3fa0fa3cfc7e382bf1e953cfe16b82c31e7d41f67e78f4105963f02839c4f10d6a45a280ecc550d8d3fee23f92ca9fcf0654091917a9def0c7ca0291b11ded3f6e270928923624cb41f34c858cce32127ecc59300660ec27e6c2f905ee3f127d4c097018d3b6e2d2826119b2109c13090a5213a085c2054ed58b1e080c82a4ecb800636f476d82371d65358e29c92069a47139c2694b758a724a4a5acc5a1042e17ba4cbc53d086d238677783971fb9209636f86c129ba562c2dd81eb002e04c46b147d38dbe1b848be91f88dd7002c98d4657ac0e23822eac4730a62155c47187d8889f113c244454183c60c4a267d145241906160069300827f061409f88f10dbe23b4375929d177d04fe3758657027e14844cb84cf1216241c9f48be30a822accb3389b701e21ad4585910517962f74350846f0ba915062a08745136d150635a815709be47148828bdc899f4fac35a8541132e195c09f86df0a1a2404481912d297a26d42678b8f0fa62ac41bb8e5322fa44ec5ed87c989ce1f22267c6b512061b7c480912d297a26d41a09107099e2f6c55886a11d95150688385408ddf0eac06694cf0ca611722a0c657132e04fc41280f1068215043778aaf0232451c763874b06ba032c72997350ca62f42377c997027e195c2988377099e394c5c686530f522f448d8846922b9150607883410a621474368850d0d4206f43778540904b1b441a085310a3a14345ac86a101ee135c24d85d50ddf1f2c3e2845f0eaa20940b486ef0142182c21d4b598dbe23fc47d8b751365265e3758b5f117e22ec36f912d26a22d743758b5f0d6a22ec36f88bf225a52f44c886571a462d6c4cb8a8906ee394c31d865316b20ecc7d449978d6a22ec36f88bf225a52f44c889971daa3ea699b8ae2932f18ec329899716b13b56729958b06ba14445a44d238d6a22ec36f88bf225a33aa375c6eb030a2d5476a8a891a462d7432b91a7132245543ee880b06ee394c31d84731f234a8c3394ed5830a1bac5aa86571daa13b45418b4906d61434b2f89910abe055c90d875d0e76117c2408d4516ae2d6403391289dab441c76a4f5d86d62d2276ac6570dd605cc5ad8745132204340798e9f833a3952375d3e90cae1bac0ab813f068214c474f890119e223ec27388e30fb24fe274fc6570dd604fc1a08e9f120633c488388fe9d3f3a7c32b86eb027e0d0467881570e8a1ad42988b0b220a2f1c4d997370aa13a7e3a28657027e1bac0ab89b50ffa1d3c3e281bd1263441c5ed46eb8dd624c476a8e9f1202348c4434ed59206348c4454e9f92621bac9f48ab1234e26d409f865706821ad43688b0b220a2f245ed84e12a1d24c6375818527d22ef23e4c3b90d891bae09f865706821ad429881850dbe1b8436885190a9624c447688f115521f2409184f508e6155c3ec91490dd61a845dd90f124a616223e4c13f0cae0d0435a81850da214344d680f122aa1f243ed8bbb2362139ca2a87a927662e1c094932e92633b548d38657027e1b442868f5d0d4224c4abe971f11f524c609f86d10cae469c7ae86a106ee394c2a786650a42441c08689b301e211cc4988e9f08a23e1e88f81909ebb0d0429886eb1f9a20a276ac745027e195c1a086d112c203c43e49107155d195e32b8e938e8a25225bad12d19c9195e32b8b7527d228ca5bac13f0a5228545ba8a1d227628c4273886510c21ad436f86e116161b345168c55225a280451a846d23012dd64328861142a04fc8ac9107145a28c4350846f0a8116ce2d985ee926303345ba8e9e8e1b136ca874657830a28aa267d58b0ca60dd43608521025e49e40c8965720e504fe36c813f146d0ee62cf9196827f1d1409f42a588da1d5a09fc1850db22f041dc870d0cae04fc76a8e5309be03c436c835d06ea2ad4152831b17250ee636c84cf17ca1c3476a865701e204fc36c958b156a2e4c18d83b906ba394a386c1850db2) (q (ReplayFast.packedGroup 6 0x451479f480396760dbc53d42fb96c60dbc544420b9cde29dc17a8a73069e0d341c3832f02b60bec2a186b1140e398c08e820b06de2d6c544848b01e6136c0cb8b5d014e05a43a5874f0e9a1f348d887d9078a04f477a87a3277e017c5ab8ae308be5be2105ce63140e0d34737810d14ee0bd4539839704163a2c0798b5a8417398c1a68e6f021a29dc17a834f0de6200c1cb820b1cca04e473e8d7105ee35ea73ecaf50d8d399674182f71cc9082e731834d072e39bc086820b02723a72105c34d069e1bcc10583971b1d398e503834d1321281e53b82f514e639bc1a6834f07361bcc401810d140e26cc07b8e7c940f0c6c4ecc0f11d210bee1a68e6f021a0d3c53b82f514e61bcc4018e05072e2d8c4ec89bb06363a2c74082fb0d8e281c7314e6f869a0d3c37992bb294d39ae08e94129cd34aeca5244a58a7612924ecc0f701e22762105c03d0416073a577caef1cd63e941668f9c95df2bbc73782c11f3d2bbe16c82c31cd129de53b8aee9e0b064c4a44a758de60e6c1cb834f069a29d41cd83971e8a3c1473b4f45a17a15d4a774f05a01e0b647f04de5845608a42b991cc95df29cc6f2834f069a1bcc95d832f15de26846928193171e2a6ca538cf117192bbe379834f1e0a2bbc3634f059bca29cc078834f069a1bcc401839b1cfb39cc738ce71058639f26f2c34d169229de3798397069e0d343638a0710331ae488f83128de70d3c1a68819163a1bcc1cb839b1fc51bce6f2839b1e8a088c1cd8a770de6343c1a78d111e0a37ba7a2c39b14ee1bcc7028dd71f360a047f84f05a18242aa6f7d0491e99375e2fb867721d51bce53b86f10de60e6c1a78ff294ef0e6c7f7839b1e0a3f1453b4dc79bde371c12296c69b8f371c11c8dd69e0b3c147a24f4f86da2d227a2c39b1e9a3e6c11c82dc9e833d3c7a24f05869e31426d7c0f31321279e35c8312903320641a680c51e81206640c819313da279c1cb83711b5d20661cd834d1e0a206279fc0a702d13c1692c95fd23263cfa72bc34d018920661a78387065e1b9440c838302b62cd45998cf1032629ea40ccde51c0a0cbc72b881901ee2f844d98d2503262f6c557852b02ae029c0b7874b0e9a032c3ec905f038a2e348738bc690330e6c6f2834d188204340a38223032634942f688191e0a3d3240ccbdb155e2f1c0ab80a708de137440c4f05865e41ac5e48ab11e0a1364899506b900a3c1616b8f04a0b72adc5f58157014e11cc40c4e57869a04d47a04de59c0a0d3c1a6832f1bca28045708ae315fe395c4bb8f0506362ba4afe8f41821a310272bcd2503262be4536852b02ae029c0b7874b0196417c57495fd19e22bda6f2c34f069a0cbc72b8de5163a28547a08d2503262d74544852b02ae029c0b7874b0e9a032c3ec905f169257f48308b5a9e8337941a68991142a0e6c7828321169257f4086946f16b5395e702834d1bca2d8a16ac0a715c10b2672b82d51ce60b247e042d585aa0afc7384e579e8252ac72b5053803a003c0574de587363d346f28fd0a0933e6c11b8df49fe7343c688906a9f933fbc7e2c2451be93d3e7ef82391f253c760068f4e9e0b0e6c7e84ea58de61bc48354e61807604226f2c2d71fe536be824900e98833a94170c2e105ae0b6473042e19d220b847ad4b0d83720c9c7ad4a7394e60e6c1a7834d10060ac42b3801d001e1fb450e8a15161a0c6c4a44b0d941a02bc6f24aef8b4242f253aca751f9529de1cd8f4c94eb3f841618fc494e70d3450a839b1f91281e10691c893cf381451c4979a23e5aaa3fcc03d039d1fb665c91f28acf0acc158857f28790b76795839b1fdd08c694b834b074106ee35a96e6825301941908dae816b0a3c16e834b074202d41bb81bb025229b405b8e190a6a3c7406441bb85ba0d2c05a8293051e153c1d0837506ee0d748ff81bb08e608c453a89e70a56155c3ee880b0fd908c650080b7188106ee5c88a73140e2c540ab93b50db247ac586412d8232137c8294129851e2be205ac2dd06960e84149828f016a0dcc094812d14da2bfc57c80b70c8211cc9248e18825b0b741a583a1016a0dcc1478a6d051e2bfc0948293016e19047968e192dc24b2a094c293051e2bea05ac0b505260a3c0948aef259604b453b80b71c320324b70933e82530a4c1478afb1e0e02d416e834b07420a4c14786411e5a197c0dd92cb2dc211ec0948e19010602dc6b6895900ce29ba094c12915d106ee32f84770acd02d616e834b07420d74149828f016a2c5c5778b1308e63c8c0968a77016e3104505412d9e0e0b741a583a105260a3c0948f2d025a3b3465287e51c320a0c76f412d9e5a0a2413e8e191dbe0924118857f1bc104a675780eb2dc23b3470c82f704f63bec76f87f9003a198205ac2dd06960e8415d8293051e08cc0948b912556190470c8f2d016e02d40758a6b1d9a09ec76f8249049a04b475b8dc31e4e00c487081ba82530b741a583a106ba0a4c14786b12a0a3c140948a7314e229bc82d92c082533c1c57d86411e5a3abc0758ecd05ee3bec3fc8ddb002e003c094815d1caa01fc0c48d6d02965b8409c897908e23c8a82dd16529353c1614782931e0a190457d4f0585ba0d2c1d0828f05263c1ca828f050d620d7479687091d5e03ac41a8ecd232a0bdc77d87f91bb604a40ae81892dc23c8c82d8b0f20c21394586505b851e) (ReplayFast.packedGroup 6 0x5bba7bccb8d0fbe1d643a6815702e614ac7bc8bdf235a44ce3a28be09ef34fc43d08b5b070a46f4b518b328c4f186c3134c1984723fba60bc35f071e1e543ce9163232a526c2ab845f08d2305c9ae8c189d330d7c0ed831d1ef2495a612c53d2541308e18b92309833306474c8c24982f305c74c8c229ef31e543ce8781232a48cc2aa430d89ea1d341864bad975e345c5d64b7b86ca44ca3d4c33306762dea2e4c45d01990c360b680ed1ef10186518806113661ea48ac812f09be2eec2e48bdf2a5a1f8c39e879f0fb21d3419d88fd11f223fc47d852b0a9e551c5f0837924ea2f74b7f81a508e634ec0c7815501620c340b651598f5226cc26f8061177617245ef952d0fae032ca908aae8b9323fc5dd88fb0a7a172455791550fae1f8c8b1879f22b22d6cb87908517ba45c49478be0a2e314f41b386411c5a0e3c3838b33065e1b44a1b5085a10a1b1a8accbbb064a0ccc8b8835d254a0d9c5f045c997765c248d4406193661ea499791590b9201823f4c52121f117265ef8373025e23fc47d86b92d560c4c15787e917c2394c38b85210dc217240c851c588de47123f4c4df2a5a1f7440587e30e7a1f5c35c8373025e1fa405892dd17ba11cc8e08cf7268a3bf42e18bc717a2017cae152dda2d61a7c5e38b3308de019cb7447e989be54b43ec874d0fae458c3db82bb070e14ac0c881550a3e5164599869f17ba190498a87e908e612bc9e08bd08fd3137ca9687dd10161f6c94487d722c61b4c47e88f920f64cf45e3846f00ce0fb42e587e88d3f0d2ca42469b8c96119cb1e4061a2b21ea49978bdf136604345ad806125ce2f82030c34101e20dcc09784df0a5654b496e87d90d3e1a6c3a687fd02d205540ac81910162029c59984df2a5a1f8c39e87d722c623f447c932d17ba1904239931501ba1abc030532d852639fa8acc7a9136623fc47d852b265a2f841ba92751ca645645ee863b178e11b42a887dd1f23202c7c8533f8fb2582a997c9b30f524cbc99f935186e64aba99fd32f021a2d6c078837324923a441058327073e3a6c57b828f067a2cca997d1ef17c24cb69778aaea55f0d3488f92aea64b0dc42a2476386ca1d8a980c0cb2721312e2958c4a8f531ea498089b3264a2f7c5c68a312e5e2eea268c4d1097e4dca992c9b317be28c45c693e1155e45543ed91b10fb2452426f928717c20ddc992932d17ba1ad48e9871716661b44ae3532d86ee23fc47d9274a64b2e343d28af6a6475164051c5032b8d01868aa87dd101611cc77c8671014618340305049885209da5ccd4eb103d1ea699187a9146226cc5c691550fc61e7c29e8bbb063e5554599863706a22e64a5f8be097331f5c8b195a122b52d361b190488f531ea4518471f86c6137c1c6871f229d1ea699189b322aa1f6c8d88b4d0f522d6a5a6d1550fc61e7c5cc8b4d21db0c948765323a6022e3451889b322aa1f5c8b19323155e14fc5f093f123a22f72991d1550fae032c82f91a9a49646a45f0531bad3256d2982c4731d1d4c065c68a3113661d7c5ad52e7a5ce4be61bb92968253076c09452e7a52e0d745ef8a31155e26cc3968b5aa55f1ae489293df21061b1c1cf8313255713c4b3c91d8a49304bc1b986b90626018e0c780630745473623995e50aad46f6053833d02dd46de1b89682a1c34eb43664fdb8fc61cf48e2471f89f24e2a2e4d01d298503be19d83930f361cec3cc91b100ce43848f6813b01be3f6c2e48117023603bc38f518b814e380a8b2c6412cf945161999686a2672074199838ea1d7456c18f8b30a1c3019cb9196fea18f11c405b9595212a4bb2391cc51292d13f699d84fd0e45430632086431855114e0d18eee813314d4903405780ae130429184530131316e62d90bd88524af2835d00316a9416e4bf862d133941268aa87e30f3e462a80cc3352a55400ea9b8b60928b267419d89449f9f36247b3820320613d267019033047e3ec26d3cf491b4d3f067398fcf059a3f027fcc4df25093dce7b98ff91ea60b5c80150119e922b827b9cf731eb60b2c80c4ff3a1e24a327f0d4cb0ded3e9625d84bd0b813e7e7ee95b71be93d267a68f4904ae3f440f98f809f3b3d347a4cd7903fe3f427a2cfdd236e3d3279ac3ab075a115c0664e83a8423a0c7a4823d1e693a0ea10824326ed3a06a0081d29cdf1f84b1586fa9ccb004401181109cc756f49374e57845208ac00a801d0af215fc0f582b7061538160488c7a9af7532455846bd8d7a0c4c07490109ae3000c7744a7798a229d675595711b6129ce01c8f772cdd281e1148d3d130f026c0c448e184160e8a17dc34d05f62a2445f88bb065e261c4c89263072a23824c3c34d026a082c50a8e5716b6200e086942885f70d3450a820b065e055c053880316b6454c5ae852b02de1d2c06582fb2bfa2d22401c1570a5e05bc3a5874f019646c417d8b4910062d7429b8d2527fa26445ab811925f1200e297816f0e9a1f6465e81c508e62d5c9f38b5e85f7055c82f92af23522d8a105c34f069a0cbc7028a7705ea29cc737820b03260bec58e8b6316b62a2429786f3a0be055c4c342fb94ea082c0c98d251cde29dc17a8a73069e0d3437992bb1c0a0bec4018a0717c22f9c55b80f7014e135c82d811f25ce3ae4a3e4a07869e381453b834d05ea082c0c98a7305f6200c6928e6f065e0dbc5578ab101ee)))) (q (q (ReplayFast.packedGroup 6 0x694230832f266e560c19d8b9302522bf2230c18d0d6a45ac1c381a5266e205404188ab1ad902f624a810d070e05cc0cf9429128a04fc9b086530d6a45ac4e480bd01ee392c3d08354817b26644ca8993017a11849aa4945865e0cdc199833b128a416c37b550586662a22a7dc387033e25848b6c495100520ee32980cd22da06bc66e883aa9e712540868387033e53cc4af895d01ee0c5c72454f381e63924192831f150d5376a6e89a6a25b1bbc17885d68ddf0eb437745d78d8e175c2ef912d23461a5a91ad4c112c2193c2e98ab1156a1f64a96514ba29654b240ac6b522d61254363933705e2177c4e4881506ba48d48b994eb13420ca457454eb863e0c744bb5235a46a2e3aa6ec31d12f548d64da80f3246a2be2178c1b50022008c0d7810b05e1530626b84db12d548d6a02923523d152fe65c8b90a957076c7c054a5863a0e2a90ac4f50d6a152c09196b72d6a47ec28484d307e64852980d3010e9551f68d19360a8b303b40b282ff26b12b9618e831715c906363a2818ca8830cec5f2543d86662d7aa05c33b17d150061c383551e2e41ae1c3833320d54b7628d8188a27f076c919466da3fe2c42229c0f7288106369f4818c86f70ccc4c8418d831a0dec297845312da276c0ab84d725ba1552229c45309ae14bc2aa87d7019655144b0445388a60e1c0d2896b2a460cec33689dc88a714bc22984d70aaa1f5c3f187dd01961e7c405954512da257c239913f27ca4d8c19b83330c76256c4ae86710c16333289fc95f280225ba229d69312d6269c79289dc86f706341c381a50fd2502c4da418d831a0dec0798387034a125472a938b291a493c278930329f62aaa1bdc18d06f62f8c1c3845315620a7c87390c717910dee0c68387034a0dec89f8f1a903b03cc26d91552716207209bcef508e204da0c6c387034a1fa407984db031a1b64952835d287a45543ed87e323621e7ca028e2d28662c92a1ecb8f27fb0c7c783418d81e6136c297943d28b24ff48aa87d90fb61f8c3a691b10e7a4834a0281550e1e48c41ae8329031a2ba4058961d2dee2e22a2ccb91023a0c7c94f8be2a87b0cec9d6cbe5275a2e4aa1bcbc517c62f145e48bc508c62f4aa19c6372441502e26b852f0aaa1f8c3cf940b28664f944d05433866e0ccc4dc89911306508631b8ccca8172684a00c33b27c94ff65c7912f81e6136c77bd40523621e649f2484b89b603cc77b481d8fb646c4a028a9a8cdb14bc24a937902ae4a949b1863b06ba1b6435a91252e1e447c36384d51faa170c897884b2c1620743ee880b071e0cbc33686f69097212c8339220a7cb0d7c1c753d3934e5aec4cc53b9867626e29d6c11d2e794e66199833b152d4e46199833b16f94e2e08c815724965cfc8aa5379821a395407b8990a4fb0c7c93e9404928b0ccc4a25377a3f6143c7605373a7320304013535f80ce119406e5283823a0c7c1b19282941f0d8c50753458c8649de05d97169a2b055cb3e8d150c7602c4ad4524786762f7a223c65f1d45036e321846b017619c422380db0c1649da6eccbab2d2230c23e8c81f2bb503be23880ee8d070464b4a455d8fd20de409786c10902157487c8d5f0a421f446ec42eb89ea420c36382eb248e485c3418f34a67b17a40e194daa2f32b4c8bc8c2ea65f0d3ca73530b98fa498a8ddd16323754bee05090caa5cf142c28e86f8a4c31e8c9e98e44a40703c477a498182ae26025e3d1810a6a597c8c093eb23022f749a09181146226cc0cb8aaf218e41dc5e3518180c22f6a8bccbab101230c2899c63f104d444e53980a71b853de66288e028fa70dcc1cf46bb8fa61aea413d5c7104e313a7a1c1692482037a75ecfdd0732407a6fdd4691a7758ac9b04cc58a62571c901945898f359e431c4c25878e1c9a60bc47322f12f4627a86cb029e3af418947e98fd234ea599c52b27f12bde053926091f31ae429e811311f123f60ce829319cd23e6892970f097e206e7ea90848f1711bc8c0406180c228c23b2c7812465113e2a78173228e06846fd44158c8e1642196c13f26c1018647e88f90a56018420a8bbb182e2f7423985570fae1f8c3ee91630f3e202c37f8be11ef22abc20a8bbb182e2f742398c25171a0de429585570fba202c3f1873d0f3e1f643a6812311fe23ec09a854f09ea444c9528bdf1efe0cec599870f246244cc15d8af703e2070c196878b0eca206c05880db2b3a53041728cc51ec25bdc2278c7890370de436090ad0246064440d851b00ea04049af8c7895ef2f740918af7053e2f4406e959d03fe0b941738f4297a302c405d828b03222f44339850f25f6172c5e3513386f213d4360813f26163a3e31d91830ce51bfe1b38641258238bc71687070ce619c435686af0dae162c37f4c258a563a3c8994c17997210543a28bbb171a13d42958e9915ee17a46128bdf0676305a612c8ff11f6309220acf79155e10545ee88ff11f614ac93191a706e62f849828b8c882b3de455788ff11f6498c8d3837317c22e3420a8bdf250e13749408bc6882b44c470e803b0a9a23fc47d853d27e2398c088964b0dba1054a194f798a56055c7bc8bbb06ca1d8c40e8bdf071e38b429e832f166618dca5f8be10dfa1b4489c52dda6021f5a966c6d124553de62958f7917ba473489951a9817a4b328b8c52b0fbe032c3eb93f89ef332e47bc5159a772) (ReplayFast.packedGroup 6 0x5a40508637265650ca38fc8d90e3d209654c960f16a5188691d8387150649bc1bf93db0d561adc3598fe30c4241bc197910b104a1bda837c6e5071e407c3ca835122c64c24a87462195061c7c885891b122e188238fd3db071e1e54065871e908f11ac4234d1b9a361e525eac3510a5e2f5426b847322fa3186368943897ab0bd41a88c7f09ea24044818ae9a8720d4428c86dd0db637840e6928d235e494a46cc33316c5211e49e863f2c7a1cd23e5c53709da14bc3e589bb11b20cbc88586f71086211c319c6332d01236654189a1108b14dc372940106c60d441c786f90f2a1b448e147cb8f960cbc88588418c6e1bda3e5c0f3225e460c541853709da236446b8ae90d921b1c35b86b30bca4dfa3e3cbe713764e2c55b475595fe45145b1472986662d7238fcab720c62e5231ed0610fc61e7c3eb91631322211442086e50d620d8c8ad92570e121b5c36a89770c7a55ec07687ea8dff0ca47714311936a0c444d0456586a23182188d0610fc61e7c3ec874d0fae458c8f489bb06c654ac8ad8e2d1322260c4bb915d246d0c0e08e831f24fa4a7c1b18be686030da4b894137863e1c7a01ac03517d200d4a058311017a13b409b94d717d60d9ca918f0f1566192c0ca953117a904dea6b8beb120a24244db80f306060d9c787838f0d32192432287970e9a45240b49407014e164201ac311017a00d409b838717da190418086b9024e159455a838102ae5bbc189875d03b21df4afa456589da0654953805f17da0d9c29a95310aca2f5c22f80bb1a361cd406e4301921e2fb44898b9306fa1ac40a69101156904de27680bd13722fb4486891106020d9c5c986ff0d7203cc4188837251246c43cf839106522bf436590e70b8604dc5e646ff81e654cc199864106ce136c29796210e0e12cc35786ad0a061b5c99387c70f96202c3cf87290eaa1bfc760c13d01aa5bea3cdd23722b51a5e07b8dae806b54a401a4635ad82009a01ac33b062202f401a9523156d00d619d85470a5e0e1c01a8123032a18d4b038c7d22564a9c0a680ed00be0d741c787970f361d3439d816d02aa062429a80b10aca117c06e4635832a048c1be961f1d8202c428781550aca117c837917b00be03b406e924102d900d62769555025e4774a8986b906763f5401a46238b8604da01ac6b909da12544dd80f309b633ec5b190e7292a1b2c5e785c30bb6019c2388c251e862f6405080a70a6a104c23b9311167610dc9b886230c6a070c02480350d2d555619d89bb225e2e52a89c33b13762bfc079918287d74a241f553118a6a4c42a87d10b15ee0e0a348c0f70d2144f623b92d09da30ceca99482d89a643f4b464691866654ca2d6c36722790c0e297882c8603150c245811d09b61ac444d87410f9a0d8c18f8781060616b476883010d221d0c2e991630a5e54aca87915aa8030d8c8858383071e2bdc3ca850323854b5e1b1889b063e544a8c1c32900ca5c0a33ad1830ce91d4e05387532b8d20b641692d70c9d4c06033800886230c4465c80bd26022fa405e8be517da2e4c83087e30f3e1f5c8b1852f06c61ac4a95915b24ae1c247168b61121a244436b86d515fa18f459c83b503861fac19793ad81da0bca980d30117222f8c83087d722c63d445f55301a60241843eb91631c5e418498ec7e30f3e0cec9f28b94a60354a45f347eba0c21f642e984d7100a4c7424c4311817a0c449d68bec86234c041c381a5017a500435c83112a522f8c83087d90fb6452494491b10fd61b1c36485c309e226dc5e5806727fb11bc8e74311862226ec1c381a506763c5c35c80f31caa0b9488f8cb4862326ec0978387034a0cec78b86b901e6395417286c7062257c47774f4781ee3d1a980d355017a0cec9fe952926022e429fecb95070e06949fe89baa9835a4440494c127fd551e65c8b8eaa6f50a44db53ad97d24d5435c8be520c21f5c3f187dd22c61e7c405890d12221b242788bcd08da1bfa9aad3ad13714c06369930106c64d5289ec33b0a5e1a8489e88b082a70da425584a902ee054cb10553386ce50a4aaf838e9e03055c26d83331e01078e0f1821eaa5703dca7dc33329f5227eb6a86af0d5a1f04a87489b89b65cea2fac6b106c6150c297848b1136227c4b784db023a3b44b9d831f24fa1d043a183330f02458c3e685d306060c0438287090b5a1a442fa9326aa531b4c19d9428aa4f50a45c8550f8dae4c9aa7dc3172d1d53ce26b94d2a7ff25ac4b8896f27fe257aa6ac64106ce1b4c78754d386ce5a5a93ec0f309b649f2a14c64106ce3c3a9aac4d7288a45cc18f89e2a60330cc8a789daa527055c980924ca4bb14f4a1983530df146a61af83b4a2db51a41718dc699bf032c66f512d865e50e488546358c6a5352885c33706760e0a82dc35f24ad3c5608096f09e1704fc87c4f019e02442c9264ebfae2e49749af4e4b88c646a2710c477252531de0d287e8930f14bc8f387c327dd2516108883b8d820de463b48159c963c2c24b8f1488c3534c710418d86460c5c53540bd8e8a02f2094c6612892261a05ec18d27d6063409480bd070e069423087e929f511861c3813f26c2194c24a810d034a53cc8b6911f0d8e177c41d82b102ba3afa094c387034a06342308129102a22ae19b93b919a2260a40ac18d070e06942308129108e2052230c4950fd244b2094c18d070e)) (q (ReplayFast.packedGroup 6 0x2f401a816b28822f944da836703061e5c1c7418381e61d34abf86d30a5e174c8a493ef280e0ebc305843908f22f4c3258f0e82d72fb40b589bb0676136c5f3952d172a1f643f186b9025e1d343cf916b241a2f3c0aa96eb1c6105ae17a816b26aa5a447a88835232a41844da416b97da26ec19d830282b30c94a1a4035817a14bc01a816b030605640d48621228a2d7ca9594be8353056401a82ff02d505660c1803502d602f491d8beb035244bc1b38311136e0ccc297832507161e5c3cc874d0ba646c492681690c9e4fbc8f3813b120a0562188c18303522d7a0c1c03502d6347405e838703060c441bd864106ce1a441c08a89208e02dcb708e3486f70bfc1888cb90e3d0c4617f852f0c410bfe8539134830700d40b591351a3a13b42a380bd092a0e1c91d81a9021a0bfc1b386410d2e324474e8ea306fa060c2268ec485ff48ec29b84ed05fe2d8c5ca89bb0a5e3d1c46c8495021a0c94188838b0f2e1e643a685d3236205a4926864f27de479c09d891502b30564351811b26010c4609786b9070e0d7473986cd2be20c4a17fc8d91e8e1254086838705ea0d7c1be8e7720de0a720d4c16b006a48ec05e87ca82d70bfc0b594bf062206a405e816b17d6135c297912a86230bfc0d480bd006a05ac5f5906106f62e44188943d0ef50c46b03854d18fa1ae409184f520c20e1cb8786cb0ef60cbc19b8311166d0dee17f812309ea06a405e803502d62fac83087e30e7a1e7c3eb916306ce1b9429786b12a56416c8ad87090dae1b54324837b119a233c57387eb01da053c1c7805f00f2059406f846f16e10dee05e803502d62fac0d490610fae458c1b386b10e1219248ad86d50dae1f8c3cf905b2a561b94297890512122bec3f580ed2af638b459b42ff817a00d40b581a906f62e445f583670aca2d7c17f89b68acb41843f1879f0fb2174c1b3852f092a1ebc19b89b7166e4fbc1d7839106522bec87385652af60ab4aa892668f5f41843bdc7e30f3e1d561b3838e86f706a405e803502d62fac83087e30f3e1f6c8d887d722c6135c1b386e50a5e1ac444d952b20b6456c384884f109a266c4be86d70daa19243f580ed2af6262c19b969685ff0c9419980f32aea0e3425987ae83532f8c0b5c0bd0a5e06a40b582ff06f60d9c320875509ae5a5c85f950486f714bc1bd84d720c21f5c0658cb929ca5a5c1998b5320c62a621bdcb7f15b20ccc94942ff82d606a427a80350dca02f4297812306f60d9c320875509ae4184b4b87d70fc60ccc45c91630e7a22f4b1087070d5e1ab436b87eb01da05940a7847305fd1d56394953301ee2d721bdc52f11b22f9c26b90612d2e1f643f1835f0e9a174c3cf8b63172a1d5407b81690932028405383af21ce499c59d416b835200d437280bd0a5e0e1c15d816b20c21f5c8b1837b07021f041b386412c42474485f87070d561abc3568a9b1112221436b877b0fd51f0683087d70196551455b477b824e03b45e8437b82d641843eb916303520decb1086ab24dd0dee0b590610fc61e7c0d481230fb21d3401a8c7f09ea02f41c3891b122e11cc7bf8b3b06a20dec1a880bd122e246c63f8ae886f71ae4b8783110d9505ae01a81a9017a14bc1c3837b17ce0e043208ab102ae054c8b28cd5065e41943a587c10ef603b40b5849901420ebc9b6477b95624594832957b0ef62e3c35c812717a11dee32086b123a2440441b8a710f3e416a37fc6b122010dee0d48035017a14bc0918be706f62f54aa3437b86ce2cd48328af70a0650a2188d4390c6e146436e85b518aa162414f81cd286106a605e852f03520dec37f831109ae41843ec87e30e9a1e7c3bd83670c820e44b4b90bf05a225723bdc9711e8e5d1c4cf43118622277a37fc37b035200d437280bd0a5e03cc37f877b20c24e2c3eb87d922c6174c9f783a706ce1904a9996210e0e0ccc35786ad0dae21dc3f5477b817a1bfc26d80f30a5e1904a9983331192231454981191302335444f46ff8dfe41849c587e315321e7c87646ff96fe3c0456c437b817a0dec8bd89ba86f70aec0d480350dca02f429780f30f8e0dec830938b0fae458c444888506ce1904b1087070d5e1ab436b87ea86f702f40d486ff0f8d06a60d480bd0a5e1dec425837b29e626d2425c0bd03521dec01a86e50a5e03cc26d884b20c21f5c3ec91630ba64fbc1d383670c8254ccb10870706661abc35686d711724c9a425c0f30e5254ca3bdc8d913762f9c83087e30f3e0e4c1928b6286231a444cc41a9857600d437280bd0a5e0c44425917b01e6136c37f90610fae1f643ed877b22c61d342e991b127de0e9c1b386412c421c1c25986af0d5a140c36b813d264e5bec0d480cf05191bfe1c381a522f603cc01a84952a660cbc83286ff2af615948c180491e611bfe1c3829f0dfe2be28c1c49522fb55ec2b28f3100824db28bdc035136a41843eb87e322c61e7c1b386411c5a0e3c3838983065e3182425c387034a26ec2978b95025e2f9c9fc84730fb21f8c3a6879f0e7a3dfc59d835110961484a1c484b825e062c0c4835d01620e4467b8329179e439c57f463d8a7a4dfa188c2bb017a0c4442589ba86230bd401a80bd0a5e4b5c1888337136a18f44c1515da3a244549f2514595ba2e0c63894bea25f03dc079899aa2574f54559506f9e8e26ec44d831f023a1d0c4c3874d075e) (q (ReplayFast.packedGroup 6 0x30ba322c0f129f518866ec89d48beb0e340ed87950eca5a5a2f5c5e90c421b2a2e3c33316b516be13d8fb08b5b09ec7c4456b875e42a2282c31f06522baa256c01f17b512564dd8b95090f0c7c83844858a5645542aa84dd139d092e00f824b17ce119626f91550fb646c4b8394051729113e199833b170910562fd8638879301844ea426580c230ba125c061186103e6a998b90817b143c8dc408586ca5a5a01ac4f30bd5007e01a93eb003e092c04280f9006a02f4132815706d20f249da96e519722d221e4c26516ba31c4aa3426599720992191ca8908a62ad2132d50527b60994558917306460c745434265a66e29aca958a68803f00d49f580851972021407c8035017a0e1c1bf93db04ca11941e4841519a249bc36392c3090a1acc2ef801e882b4f6c5c98157276a2f921e4c24b1a2e0c464048b8e84cb03e405e93db070e0dfc01a8a9b266e29b418e900e8497021407c80bd049632e455b8b9518e22d8a125c0bd006a03e404284f5070e092c668926f0d8e4cdc9619125090a1acc2ef837f27b6007e29e81130c564dfc00f8011035e06cc0578dcc849700d49f580bd01f20214125826517ce0bfc83087d90e9a0e1c22742ff86762fb2132d3db17ce055c9da8b94849702f407c8ab683832b5cb488aa2810b00d407c80bd092a0e1c042964f033e092c0e088f926f107060e0826506d2092c1c3964f033e0dfc2568eff266e5372132c9bb049707041c3964f1e02092cb8482ff16b9092e1c3964f062107064b083872c9e067c99b8f07065229b2042c24b0d7202140b5c4ed0d9102160b581c1010a26d468b89b8849700d407c816b0382021405e93eb26aa345ca6089a6810b0da429780f32e120214b32963b17262a0ca2041c182d602f44dd8ee717d905ae07c8961006a03e40b586b904964fac26d80f30a5e07048b58aab14da01ac19492848497136c07980bd006a03e40b58ab70d72199429781f124fe48d48b58ab120c21f5c3ec87db0f6e1d342e99149251212644448885156a2aac1d7833b0d32576c0b681690c161404050843908f22ab40338cff0be216b20b5c03501f202f455b824b12be4cdc0b5424b81f22ad405e8ab7006a2074b4893eb171d07061c3819f092a25ac53880f306523924a46916b158e3cdc0358d6482d717d48d59691063a25620b1cd172e1226a207cc16b197202f401a816b02c6105407c84f5245248ec332838723e60df423281e9038241843f1879f06ce0f248078fff01ee0b0c8a041c1870e0d9c39481dd200a3f2c77f8f8306a6098c132825d04962be41198df9201a3d5c7d180a503ea17cc6bf81c1028e03dc7454465a66e00d220accb901f213d4914933703d22d8c34b838706fa2bfc5ca83230d450f261e48ae324ae2d221e4c363169107765728aeb06462d3a07cc4f5245248ec1c38cd124de1b1c8929337090a1acc2f38337014e0df40f4829701f20d9c7e98de92cba31443158f4081f30e1c14b837d17ce2e541af80f91ef637a47e69053057103e607c846f179d06a61228db682c705ac01a8163024606548fd850f0312121c27a8fe726a6013c99b8c4482c705ac05e816320d606a40ee8bed16c254ac65c8b9283bb135c229952d0fc61e7c3aa8b62835341ac5f28be7197210520b1c4650c8e06a429780bd006a15340b584f50246418436d86b90fc61e7c486891106ce1d549ba8afd02c61b5c36a81dd22d62f320eed0610fc61cf43ee82bb0a5e11bca2c87eb0d5e19241e485c703ba16ba0b1c2bb121a24440b190610fc61cf43eb91630a8614bc24594ad0e0e1c142828bd70c76191432486ad081e1fac2b5871e82c741843eb91630a5e140c0b187070e0a191432486ad0fd51c7e5e6846f28b11b6e3f1879f0fae458c1c3837d17260d9c9f28e990d62372c57e88a70aca0a445eb86b707a633f4269464788ca05ac5f28cb92882191a352d4412c25191eb098b8e8b5b1d9c32386a52669119605e846517da05ac01a80bd06762f9c26b952d0fc61e7c35c812309ea15341c7835d062616b4416851b0322489c85945ad8d724dd2232c0bd08ca16b45f646a383b63e0a2d6c4d7017a16b234bc35f172916b698e952c88cb02f45f34415ac2616b45a7441188ca4bdcb8b841108291a4624b93348c9f45d445346218d6e1596148933c889b2ecc0ed8b1282d700d49f5816a86f7136445843038bce317a0b5c035017a05ac181837b089a12b409786b90a7a044c91586db103512b683087d722c648ac368915b1341113618189b486f726ec181c52f01e60dec83087d90e9a174c9f783af06050e9e194921c860714f4315922b0dee1474197830286230dec18886b9266e45ac079852f15fe2f3c194838980d604ec8d887db0fdd0c4631586f7065e0c445ca437ba4561b6c089853d1202421217fc8f905fe1ca43158b8f062314f4079811d11360c7c4c3874324560ebc3a6851d060755fc21e42ff99a24cdc8328b8f11360d8c8d88af90f3252920b5c16b05fe26e44da845313210bfe24a810d070e0d54835818381e63a6a0b5c0bd006a05ac0c182ff277214bca7942ff817a00d40b5818320c21f6c8d892890fb2174c3eb916309ae0aec29780f311be4fbc1d381a926aa243435c916b179a1ebc23780671dea4a148e784b3071253f425685a90dae1b5499341a98a5e135c19d94d28307) (ReplayFast.packedGroup 6 0x5aec4ce484f90ee1e6c19d884e90ef267cb5d89aa909f04649fb93f516a51ec6a8587af27a61cb43d8484d92e22a640ac8aa6909712143cd89e5135253444e644859a2e12143eb80cb20c654844d5472786761c9a422caa5026e25ba421c96509ba4ffa2fac5f50d564412282c50529b917d634b81570bea210c5d989a70da641b2421c31f235a277a2fad15122362eca0e0c96b03822b621c6c15722360e345d38cdf0f290bf617e818d071a1e543ce8781232a155426e9073153e44fc53742fd950e29a418e85f48547139c5518a71112607748f481db0f2a1e0417e82a3247120768d1951a8f932a5456e8adb2bd22e423decacd2bd22a7a3dac38723f1040e08183c08f632d3c4048b7e8f5f2df4b5d8bb08f375c24925836117691deeb8391468daf57f436b472792de2a945a68ade8deb4bcc35246d792c2139c54d848701da468234bc9dd00ae2ec2341c31f13a1191619d86832c1e269a1f5c01715610f568a38ec70e9a12ac99f43c995a62eacb5d8b78866f2eb4550415d80c209945698f25175503be030826507922b4c5d5833b00af0c7c88d4017803e005c02b80ef150648ec062815d066e210a0aed6290a6e057468e4337866e50848854337ac52496407694a71a3a117c29b86e5093a5084214842702ba0e0c0d781b3014e37247a1831f00ce2372125c0a71e850576a5390f1084e1bd43de910481df2a0c91d93e917c203bc5c689b30c8a2d6a077c53701de0cbc37c89b3171a1b440a6c36321d503be5c689b3229e13e44224057802e007c02b819522a60e1c0a680ef17bd053690a819522863fec1be961f019a5b340a640efa48e1e6c90a8be080af005c125805727d6441c07786b9025e424c1e284ed02ba0cdc9dc940b19d249b41d785c307e22f34033847107d21ec48e0433782ba2fa4b1c953282bb441c5f640efa7d62fb407793b9135245744f040ef97da03bc1b3940b17260c7c59891d081df2e4c4dc963902b9015e00b824b003e4fac883805701de1b4c19d95370d7204bc84983c5067613b48748ce924da03b41d785c307e23b445e5875500ce13841f5879881df0e1c883833b2c522fac4dd80ef06aa5ac45b140ef922e1ae40979093078a13b4ae28ce924da127408383af0b862f3c03384e108e20f9439387b517b21e7c39e83d522d1015e19d80ef0da6015a077c9bb122a2e545f58919063e03bc24e8bce8497007c5ef801727d6007c00b93e9248e1e6c5f0415d8d620d8c18f957481cb0f4c8474057ac26549a00bc01f04961a5c0ae852b002e13d43d7926900ae0394197833311762d243c286b916be1b2c23993f90b8652448e040e5a4b203b4a5383a9091a048c27a854d066e1ae4b0386cb1aba0feca9980e517950cde9348057093a2e24072c77b0389015e92c80ed0a560d8ca7d88bb00ae0cbc19b8785163a20745af40579176529c1d4852b076a35745af401782ba15341c381a50f5e1234273853b24b2529cb9580490f924ecc0c2957d2c4a005c072818900ae4964076884b1692268419986d6909753ec24389908f93496407695fd0f92268446b91550dae1f6c197928923621e145c88473093a2e24a5992fe8f9314ac24387c9065e0cdc4558983136e20769fc87d722c631848ad47c9890e0d8c358852b076a55d44db933729d51ebe030815d8dca24cc3d78729103a05745ed8657a4b203b432b95331aba2f8a0aec7af0dca24cc380854d070e06945ed848d09ce14ec92c93b3030a55f400b815d01ca510c0c4837d00af031c35c84d307a6015c3e4928c903b1ebc5ed925901da53ec5ae47af8f5e2f6cafe8b8e8f5f2f6c3b2c765023a0c7c1b193cf0f5d1a5e125801f23021a5c295881d20d6212c4268123109e0d9c5c986b92d2e12a426e864f179a205c5eb484fa0d61882426d06b0c420d9c83589b916c24da4adc481da3022074afe8b930676188240ed4a1103a2d349dc484b90960d8c2958b6129f64814076879d09ca46543f78bcc90970d8ca2295e909ba12745ab481d826e26e409b8363288a1374352c49d135d1a5e00f824b23021a94aa386a52bfa1a5a352c6a517c91ece27392088d2f1a5c4d3476786c61d9c1c7462186ce44ea24ac06506520502232cf51169a275a17fc621185d092e2a6801f0496460488382ff0246125423294a7075e139c2468b950d72127426986cb179e0f142e184dd08de07143d983e488cb49a429588d9294e0ea42738387122e119491490f1251a497224ac81b23010bfe40d95fd220e125492c424b895a441c12595fd1729092e256910704960e1ca50835505fe2d8c1af831705ea0e1c1be900488cb2fac6118b62849712b4883881d049657f423289aa849712b4883824a892b03b424a424b85ea092c4dd481d895a206e8838be68e3b0d743ee871d10163a3a3f5c6812059188e4d08b910a564fe43f1879f0fb646c494484e717265bfcae2849d0d9603b43118b888f9714ac3e5940d235226da3e5d3b922aa1f1e8b7842a8f83194c9b047af893a2f22256c01f00c212b2207c48d0a02103c47185228f3753545ee47678f2a1e5c8b1874d0f351d9693489b48e3f1d3436a46db863e474488a961a8daf0d9c78946d58a1e055492246a3a94e14ec88293370d8e1adc35989370b3e4dfa34bcbe52d222e3a324c6b909ce123487396768c8f0d8c18f96912322)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c35c80230032015c0939093294214cc24684ed0a8e005c1c390e919d24fa436580fd07720fc42da85ef2b560adc34a83811d5e42b432495a92a62406c04c401f8032008c00b801f00ae056407c8133126a241c9be8be8826703e45c890630ec220dc299920b1ea204ccb5d8b8281f314cc90580f923364fa40ae8f21031a0ccc5a888b7116a4df20c6c4ed060203b492c8d45175105764748bb511ce4df207ccf2527d203e468e94a7084e1bdc197960e81f314cc90580f882b314cc9058159112e22649f4937d0f9105660ac887f110605749be8aa482bb14cc9058a87066604cca6a8aa682b304cc299920b02b222440ae937d036a06bc7b9887882bb14cc9058adf273245720acc1330a66482c2768531067614cc2a390e919d203b41d7876715320edc18b87bd07261e543cb87990f6e1d348a492890daa05a491b840f01421bb430581591c422b420acc471078e4bdc22180cf0cce0fa2099c53324161ed207cd0630ec220dcb5d91d11709015e00b801900460e1c0d640238032005c0118057226a32e485340578032008c00b801f155e14dc276805701f20cbc88585c711f623fc3198ccc81f357e40ab960f2a6a2ebc68a8ba480af1b6489695228047007c5ef801f002e466c5574019802e006401184ad09ce449492c80ed0a76015c295813301f249a4883818d02ba5acc4738158831b055c295836922722d041ea415da20e49640768b5311a6443419787848267496407680f924d24cdc8838133066606340ac88a32d1e21fa0acd4a707523572099d10724b203b454c8879150e29a41b187850d620c74197957481f30e1c0cf83872c064e0202bd25901da015c9349337220e0774558950b02660ccc0ac94a70752139c914893b01f104cea5383a909ce48a446380f98c563fccb24405795620e1c0cf94a70752199435196030a0a53a4aa740238032005c00f802300ae460488380f90266055c2958b7b24b203b40ab852b16c60da483491391c5a1b4458e83d5065e50e2099c1331565054e1fd85b28267496488380ed15120ccca998ab681f346040118b5d0666206c07c94a707520bd432b40f9a4b255f4a5383a90092061484c853b09ce515488386b9070e32d202bc0170032007c011805701f2441c92c80ed02664f6c0a9815d1691054e883925901da07040ab96b32666054c5af41c196c65aec5ca415d86660f52099d10724b203b455b8a8929f62a6a07cd10724b203b409988770e5203e4b5d8b5c82b3055c88c957482672a8c54994fb15b1015e01180610791008e011805700460564099926902ba0d9492589bb136e492c93491371341057654d925901da49a4243896082b31ad4882813380c2008e0118931026605643b28b8e82b32ac40ab92691766277c08f8682826724c46168ad3175644dc6184019803e00640118057abfa0182011d5fd17b5006600b801f0032015c09980230a560564199833b16a20d8483180cb0fae1fbc5b99073089e1bfcaf6863b2b222dda0acd5230265008e099802327221ebc0ac964111110566b06832d252e0774329835d071904ce01193990266018454d93990a5605640ae8a9715be0d8ca7d920501da1e7427291950fde2b2a0aec52b02b213d40ae95e929ca48143ce91950fde58b45668ad102c7179c1db8c5e82bb2a641b1944509ba12745464159ac1a4a5c1ae82fc82672b4c44a87b12c1a4a5c1ae82a280af007c00b80190046015c099852b2a460ccc19d8b81182e2d42099c0192722005c00f80232a46015e9cc80570a5604cc3e48159154e0d9c1da41598a564e641da923106c60c5c412413380ae14ac9cc84f50d6a04fc0998b91076a4fe4239871c8267015c9cc852b02660c5c9188ab2826746a454a4057870e06845498aa3062e3c1a011c0570046441c0b1402380ae4e640998159220e2a940118aa682b34e64883884d026e2574af4896e8267139c92781c080af1ea402b8a9112d22a840ac8ad281df0d847f54019802e007c0778019294204cc380806122f104ce03087451861006600c833b02661c040ae815706d255340bb80cb0ec21f5c41b8265288214acb84855509ba12744e642658e020bfc232833682bb1c9c0e0413380320cec099815d220e27943cd8c3482bb0cec132413395be441c56a401980321c04099805702ba1274425415d8e0217d2099c0190e020704422802380461c040e081332d22220443e93db0d4d04ce38081c1093a210a011c9690c8e2a8200cc15d00ae0fac295801900462ed4b83910c80471274242401989ce123463f83870d6a352c3629229103a00640118133244a194c9b08e530a1a0d748cf80ed0a8a443441e43eba20e30d44ef950b0a625c1c2a2405780c22eac02b89d482bb05741f59107154e25c4b83848687d7139c1c381c11126225435a86c5245220720aec9691542503456940ef802e007c0ae870101de52841329179107e0cda077c3870e020684a8c870101de1b5c0e0415d802e007c1f594a102b90fae1f586230676191429583652496278460b89a88c8b27745d8831f2d9d188e31181572a9a55ca311c7630c8a1a5a1f5c017003e03bc1f58ab50676188c56e94e50e1d188e35a87cb0c4522265d996b916fd21de5d996bb16fd1b1627385df0d89213e06685491be51ec65498aa315ae57a456c41638f62213c68b970902c6) (ReplayFast.packedGroup 6 0x654446435b8466005c1ad869715861b4c00b8ac30a6612342a3823327d643c43418ac08d2f14cc8fd4463802e1504a86841908c6209a341c611198a055420a90328cb308cc1a9437d86fa2f9a328c4f51cd21fb47b9462385ae3c1a27bc23306b10df61be8484861b055c05c893d0e6a1cdcac4874d09ee46f20d6c633041644d200fc01f061a06b432886231642055c1c191ad15062c6a311cb350c460e0a328c017165a04640ab8173168e2c8c1c180f10b6a1ff45e3874b0e9e14cc06591b125da3bd49bd9517167d06b632c801f061a06b43288b5d0d462d841a786830d2d1a8e29893250d0703b407990e9178d1966351801f061a06b43288683026a19645f246a3803e0c3431186508d07188c09a865901e21a0c9f58be88d2f04d40b98e9b030a1bac06186968d433bd45c4465196c6007c1868651035904aea2a812b27651a5e05b8e328ca3194409a8bed0cb30d3c31941ad803e0c3400b8659035a2da434b8c012a0e2ca234bc01f061a19640d6801716d2188c60480f1002e248c49086831aba301a0d6c0170d2e06b45b3837105511a5e0d68623026a05ccb2780172bde300a341c11906e25b5427c8544835b04d40b981ac8cb30c3409a801f02e6005c60586592c9e304232cc01716da19460ab87fd0e96032c990412b82565aaa311c3710e590c361868b350c4632e418689b48c470c3400f89b517ce188c80591f31ffa2d741608651171d188e00f830d0c462f9c1a7831117c9195e23a84048ca3055c32491f50e9648da311c44f061b007c0b9830d0dca0e0c311834f016e38cc7cb80c88c930dbcae446238c9232e4311464f802e2eda326c0171771192624284ed25c6475420c870b002e35145dc4645a7e64df2311d13502e6066a186c01f061a188c76c86448c8f20245a446459372202427691251341188e00f830d06fb3b644dd430d890e0df424286230a824fac1aa8531024e1ae40ab8017061a57dc5df4623890a05cc00b89c3035a26fc45884d920ee26f21bec48509da4fac00b837d173a30341b7870b1a8a2ff21bec157002e46b44d18b9109de0dec6a28b9686f7196431f939f139612cc3dd8833262902fea928b90803f0dec00f80bf0c462d741bd801f017e188c1be8b348c6703141fd46238dca0e0c1a786230306138cb798a88830704d40c146238dca0e0c1bec34f026a03c41be40bf817e121a2fac10d13b102fe1bd801f017e113a231d58d177102fe54180be86fb0314b5340bf890a005c5c3836d01e204d400b8b87023a0c6c358837d2362479c0628bba803f0dec05f801f08c62d722e3c0f3178d162607680f32b8a2f1a231c37b017e007c5f2837b017e007c5588b3517ce1b4c3868bc708c60dcc35c812f09ce0c3c09a84fd8a725152231c4631fa20c6c5c74463851e13f4231839b1e0d13f6147900b08c70c9c18d8aea888f4bf477a401f888e007c54b8a990da613b49f58a9520ee3e5c8e38a8d151e117c1dd8a83150d060e5e3810d0305007e223801f20ee4fac56d8adf01e204d456580671f2e171c567401f888e2adc9f590771f2e2ab4555801f1565111e09a819722a6200c5e340bf86f602fc227444388c60eea05fc4ff017e121a1ddc4e10d6213f205fc0170b1217d42428c030916136c3118b9d0d7204bc4938929026a043407884ed0a6a111c23b84132a62110c945907b092602fc06080272c460eea221c017026a110a223d3eb002e30345fe863f088d188e2a180f1002e047435892910e821d0c8b187cd0e9a0f1491b87030c7644f49f58bfd0c7e30322fac5f50909007e1e3801e8beb1b4c38685c9802e2eea2d9d1b12521110e5f9806706aa16ca00fc47101e218fc2e484b31dea1d043a187b70e9a007c22145c98da64cec3818501253220ba27ec63f078e13f22c4c35520ee005c5db813500ce162487445c78c7e197c7518d611b2d16d626d8cfa8b673a6c2c4cd611b110fc641891d086fb1d3c418971086f70dec1be89b507e22cd41a78ab11a5634a427a8193095a38741d2828f016a53b475a96c287e30dec227837d8dca0e0c1be8d25002e48ec554437d92c2103c1a783f086f70df459a837d1672005c5968ed9002e2cb44c6895b12fe065c8a98f0d06f62f1a282c6a10a09150600b8bc08a0b14c488744ff802e2aa21bec37d150626d42278ab103260dcc970828f074512b61b996df0a9a4c2a243c01716a9121600b8bc288cb42cc715437d86fa11944da8b5d156244c470e91931d6a3dca232c37d089f005c5de437d86fa3b641be8ce112c10df600b840f15520df49bb4419802e2efa207c01713590fee9ca8bc687e3065c78b43eb8d8615021f4c0fb055a4b1a1e4c00d07910f4636995c68793105c9b843c18c4e10d21dcc06700d225da1dad01920050e4e2c58c84871b0de47794381a8c65c82016c02d1da90cee29793ee866f00bc9b24333978e28fa081c4e902050c0623e841885ff19443268653019a162217ece4105650a8e6998d3084cb0f64b3141dd9e6a5b6a0e0c53120990636b648e1282bb4aec67440fd817603f20acc107078104cea298c5b20a6042207ec64b06ce1d543278f0f0f2a12bc27f950881f3192c93b40238c56120c01196dc8133110405d953c80af11a432586e68047105c27283b7090603f41e8401f8a021ff200cc3ab075a172200bc01927d6)) (q (ReplayFast.packedGroup 6 0x160c12786d703d920fe81388018862380a36bcf672062163c11781431c06021c01880a90e62181c43e90548b07160c7d896d91fba226c81a45839fba07b481a94b51c66160ca9c8fc28b0707b47b3824f1fba52d471990351b12160c0fa87e71f11160e57082890dad093e0f690351fba08cc133824f1c063ec444f87310c0e0a0cb6c8e3321de220a0f6d0351fba40cc2c18233100220fc7d8823f0472380c7b38c83042a33642b896d900a2352495481ec907f08cc41f8cd9214615cc7c490e3112520fe8198f67048a20fc70148018b0608cc81a90331fba362440088771f6208fc7018c832062162c44c88270f5d226684e82092dad21de7ee90a31131200681985831ece08e47d8824504663de23d7cd8910ee409a2c1d03520663f743d790310b0620046c488a31f125b64453c215049221fc57048a3807a08546948d2b214601447d882831c6642cca6f807f0f22049c27990fc9003160c81a839310021ccc3ff909f1fba585481388a31f120a24b6c8e33049234f2451cfdd0412428c84e8fb104be380c04580290151160e81a839310021ccc3ff86071fba3d9c0168d890b063ec41418e33113e380c42196d6913f00c486a4843841e013ca28959110d9160e1c987ff0c0e3d9c0168d890cce17c47ee85831f1207dcb5682891c0638cc1268f768b073d9c0168d891fba083c2c187d51c0621f499c47afa06a3f743d785a1042e210c6c492011f620d14b6b48439fba40d444f8217214609247c481f915c11ebe81a8fdd113e3f7481a87af1b1254e47c488930436013c04b95011f525644622807f01064c4c3449131053d20fe01c908c8f5f3d9c81a88431c061ebc41f8f888f5f3f7414482871c661ebc80f483f907e3f72421d0351fba210c44fcfb12db2226e877871c90873f74126884311333e2444bc2891111210e7ee824d0422210c57048959bd6409a449c2891c6522467bb8e32911b013c03f467d880219f2444cd3d1c6521deb2c96152b3621da441d0310b1e21f4a5848819f1221fe0fd900a904f0814805467d8cfa209a43ec201201521e62b881ea90ef199ca664825904a1852426c0cf1c65212e0fb956f289a5ab2423c5a504c23362422c249213500ce01990a10761210e0ff900a907f033c8778e32907b0f741d848278b62086490f48258be63ec20fcc1f92015207606a902c90370a0c81a480385023ec23fec94300ce280a3e6c29f07325b0c05a47cb84f638ca3e4ca4b00ce254a3dec2851c651ed617c92b08f63114468147af9cbe3c5a394c0650e511ea6ac28a468f3728ac51c836314390a8611982a08f2f3e243b3c28920691d463a88a2a8ecb28ac3b1c36714711d56b2c90308ea30d7c50e47438c821c3a3a0c6410c86309a39bc0b701762aea396c2831f611ca60338b088e4f397c719471d850638ca387ca650c86295a386d1bf14711c2e6318f888ddb55a451546e7817228f236bc2111f110ee61dc8aaa8d2f402c7b396c303fe318c6c44683800638da2facd9f1b72125c6e044478c0a1b8a186c0031e5106a603384e1251246c422341839e2206a4758413384660a7200fc69702660c340d68183003e04d411985f5014e380c36b868309c91b5e09a8b6f0d47019c6c4865980725cca2fac2330bea029c62d8e0282671a5c0d6830d003e005c5b481350466005c32c80a71d36380c0798b670a6a04ca34bc01f061a04d40d680f11d36196611985f5830a4c348c544f78da617d20d6c01f046606b427b82fb06a517d65cc95c6835b0c3409a80f10cb213dc1058f032bfa196418680f1026a1a8c0868697061a19643518bc709b6007c0d685f506362ecc4588bb08beb0c3409a85f50d470c3409a80c509ef13dc00f4683830a4c320d6c233035a0d6232cc659003d191611982fb06b1188e3fc81cf008e052a1adc6110da61a8c376430d861a2d743418cb906b50df679786231d6d0d6e1ad830d06fa007c3228b8e8d4f3af478b435b8d0632e41ad8683061a007c3538ab10466048c0c98e1d23e629cc73e80a71bee37f415f8dd08d8b13a45e346a7861a2d72351d1bb103d1a0e18689b488c7484c384435b889e0c361be801f06b6118c186868305f6349429b8157046641dc4c980a71c0604cc5e392710a5e266c0b784710e9640b406587b708ee272c4ca41ad9a4a06b2341cd250d062f1c08683fb01ee1a5e1058e548d07349429b823322a6082c8c5813389c604ca186c4631db20c344ce93eb0ac2266a186d3eb20ee3e5c4e386830ac20c344e94683a7d61914319ca831721118e2318d2509da44d4b79820b0c662572231ced908c62f1c9a093eb032e25744b7896d01ee1b4c3a944638a66454c978819708be11dc9f5896f12da259c369913286b70df400f835b08c6347422f913502e6005c9f5847703361a0c5b58b650172211a341c0170c8a0c3465c8b968c8b055c8fa86490e9613e48de45618da6571c8db881e8a0b03a4a3244638a824fac0ab80170da633145df435b86fa007c00b840f06b6118c89a8d1d032a117c5458abd014e14bc07b81690e9e1d443e2873b10164fac56080df090211dc55c8abb09b218fc24c83e12c01118e1ad801708c62a2c5618abd0da622c428284a909b2207c55c91630e0618ec9f58ac10c7e564455d4463a7d6065427685352a62158422f846286b7005c1ad8645226a) (q (ReplayFast.packedGroup 6 0x93414e46039f121e5c3018e32805702847c481f5043636240268029002e1c54719802b108614ac3fb96ed17de11a4ac88bfa8057023410d8d89042e00a400b903303e20a443448b2d27124c3469e804500551c567c486038fee1d9a2e7c09104a64eea2e6c7151bfd163e12f93ba866f16c43d842d59b6e033c70a402b8e62173c301873307be0cdca57802a83eb07d47ee41f9846602ba0fac58f03f207d47018f8900520b542c781f90052005c0fa8e031f1240cc7b382452d5a2b843b4878d0f9a407c80582f906560b5c81b458f8cca07e40fa8e031f1240cc2c78f6710fe220481885ab0b1617343f987930b1600a405388a71049163e3328029002e09142c78ae120620a4c34485e7160640b42378b0085ab0b541248fb1053e220c05a487f9c06362401480a701aa2b8481682490d025b620fccf8910fe5b0c0fc8d891cfa09247d88f17053e220e13c8ebc90ff5b0c7c481f91b12220443f9030910319fc2d092012db119f601e867d0802122403f888d298916e604e865f21f6426c2dc487d8246281a43bc4e709e24292436c50d21751b5e286932a83eb07d436b824d0535210e603801714b91b5e0fa8f891f620a6c12f87cd0dad07d64218f890cd240d48198091049a4eec0578f67008a00e42ca8d8903ea1ebc8188689205a034c4444843adb219fc819883f87ee40c241ec05921e52076a6284888feb100404147eb8d9a13c404147e798c6562c3c847cb8bfe196a399ce6d1cba08e474b47319f42401c11c8f548b7316e422c472d882652da301c60320491c561cc972681171c5481183e31b0500ce04580328e2b0f741ef8d868b9f173c815458f8b56163c2e6944d29611c460f381e9002a326a385c48d1a451986436847d2cc1180e7af82391f55173e7d682391ec116664ab8067149d10fe00a800d0101107662486c6845708cc11543fd8e2a10fa0fbc21f0b76536a0f6c03d1975069e89e84bb1a89061e8ff8a08811301fc04184f50249021e6938d21092e3232018c595234a37c2014cfdd03da00a40188261108e362433d86031f1234bc7d882790d4e0a72018c1ed1fba1a5c7b3802903da3f740438d8901123ec40c38e03006208dc44f87310c0e41540d3858f204e40c410d83fd0d9d061e6318f890f96099c7bb4089805234bc7ee40879fba017c0448f89010e3ec40afc27b0f2e38ca043c0291fba52d4117808681133d9c02f81ed00523f742dd956508260224a5b81eb042240c480587e71f6220fc11b8e03107a1eac3b58599206d022601481ed085a19e4043ce030e5a38ca014c1ed1fba0224818808700521faa054cfb104fe407a043c0871fba07b4819808920620fdc2c580291b12318c10a803d1f1216ac054902d087219ac2d3909d240208cc7d885f304f6185471987ff009e1fd403f83d90b9d02a66318f89042a1a040548e330b5e092414d40a98d0211448fe96e1053e0ddc0af40299fba07b4819808920620fdc701881d01523e247ee81ed010e00a4719827b1f620924a3440299fba07b43409033011240c41fb8e030052021c6948d2b23fa5b844228fb110861cc484f961504f2409c80f841d084a061c388852281533f740f69033011240c41fb8e03010e0824a61884c810f022481881ed1fba3d9c0438fcf03ee1c2a043cfdd03da40cc044903107ee380c01882452d5a1dac399889f01523ec404386608fd73624631888087ef0fdc7b3825f0cd23ec43f58d8918c63e2413d88908fd70fdc7b3825f0086180c7c486691f6209ec9c48e328c070824a618e3301a61fac14d43f78cd23ec42f98239049e36246318f8903ee318c7c485ab0cd23ec411c85f30b1609ec719804f28a21144816866b260d093e2c5802d0ed61db43d587252c2a1854813866b085240b2044c1ed1fba19fc2d8824f1f121fdc04483f716b207e443b43f781123f7434b81ec81133f740f6824f1f121fdc70185b10cfe40cc0448f670b42085c5ac86031f620fdc43bcd890cfa0ff421c43f780520fdc39888428c0709243018e809087022c11f80a887ef0f6484f8fd901aa409c1fb902c81133f740f6824f1f121fdc70185b10cfe40cc12280312d5a1dac399889f01523ec40448d031c6611445ba902d0872035401f8d888fef19a47d887cb0cd23ec43cbcf171cbe1b5e13c901e8cd3180c3ea424f83da16c47ee867f1a5234ac63190ef0422362407581eb00b6016487985730b42547c32e86c120f620b427a86970ff907b67ee903503da093c7c482891c6652d4b6c45a98b5236242168431205a409cb2c86690b1a5664b0a424f9fba07b412788471b1209841048c671c06035481686870535093e0f690351fba3d9c12786d72062210c7c487971c6652d47d882371c0610b4218883d205a409c3d5866907ba1fdcab7479790861e5a41ec58f085a10c48169027006e20f2421d0350dae40c42d48f670b1e093c0f68fdd10ee3ec411b8e03085a10c481690270cd200dc1ee83b10f561fdc14185cf1c66210c7e7487783da1f9c7ee472d819e362236bc1ed1fba1b5cb6c8fdd03da1b5c7c49035296a224a36bd03521de38cc2c1c7e70e59093e7b381ed0b0640c42c786d71f62093c7c481f710ee380c44f9425296121de2168431112a40b2127c1ed107e36241278fdd041e21f4570483f805a1dac39987ab113e585441f46d79ece) (ReplayFast.packedGroup 6 0x393c0b445a989b603cc09e459589b63b4c0798e4e88d711ac894458f802e28ba2c5c11f273d160e55e801713e515ee23b8413279113361b582a888972f0c971844a898f04640ab852f01e6463c8f3444b898e2a721fecb87176e0eec5dc430f802e27b2172c2e5061d0f4e00b8a3887270cbca6a43458da60eea142c11d2a7647b2133c5790af61b8a127c0170ec5093623592c883ff005c50a4181802e28d2054c3c70a861ac498c8f50811b005c50e402d802e2522014c0d51b39002e0458d890052005c005808d005a40b45f780d51002101a016c08d20623f740058d89011600a400b842d1c06029c59682611ece00b43b587ab2c2a109c813408d9b123f740548e33011600a400b800b03fe40b45f780d51e2e380c0d281a10302099c046930d211507fe6c480a91c6643bc7c4800b296a3ec413e903508a20f4a054c4cd0015022e6c4800b07263f74045867b0d0e0a543428293206a40b481880a915c207fca5a83451f623d9c11b844a83ff034c71940a99fba002c04586852062209c6c4408b9fba0e4c005808b1a5e3ec405494c321de0d1481a8fcf049e0a6a054c00b1fba34bc7d88e331036022c1c9800b0bee575412680a881173f741c98d8900160ff4a5a8fb1011640d40ff8f1681170a3c00585f70cf24dbc142808b205a47bc36080d50c721c5c701813f011a4c34a2344cd81a6033c816842d1c050ff671983931fba002c1fe858320690ff67198fdd07260a3c6c4800b0bee16ec142865d07fa3ec4266872d04fe5a840f744cd801610b4330444b8b52380a1fbc26105350f4e2d8956487270e4c7ee800b296a180c7d843939f123f74719800b1a5e16ba1a2c209216616fc2bc85a504c2074c00694c300aa0d1431c868725a2031a1a2c20904c218ac14d4297ae1e1892045c5f70b76196c1ba936e80ff022c03f42858bee43da028cc8b0b7a014413683930fd50a06b3c91af22d509362dd90c901d5091625d84cd293d07b6829816080ff40a46c283e12041016e2f485e700fd016622b871307a64e9a01cd47920cd00aeb948db6801700ac005803921463f7201ccfdd1ece016400580390cd2380c015820f1b1251244264039805608448189033206a199c2f881f10072002a02cc02b001657540058f67206640d42f881ed00b609148188667007301641268038848b00ac00590331a5634a48779539187e38cc6c482450d4e15cc3ea8660848b0a4c1428ae10473091470141eda06a00ac0058f670052005c819805b03da199c3209031160e09b461f8015089507b681990350be200a400b8031165a093402cd3391c0500c6119829680173f7400580310cca3ec48198d2b1a5200ac104805903da40d202cc2090cca34ac69486670c2a40c2005cfdd00621994819802b0016084410790311b12199c3359035205a0fdc70180cf1c661144a2d400b9f6240cc7b3823900560a0402c8ae1016a09d475e8803206a002c41f405b9ece016c0154281ab0200c202cc0590d2e40d202ccfb1206600c40158667113640c2018c02b00b20d1401590331f6217cc02c8f6704723f740f8820f0062362202ccfdd0b1e01647d890331a5634a4015858b050207b663194c31b12185471990310b2a07b412f8661819e380a0f6c1ed15c1165611f83f71c050a0601590331f6201642c7858b206a165414081ed9a5634a48058615206208146c4879103da322a30ac5a10d4e30fa2cad03520663ec4119823f1c06010c9c4871c8b1717cc149909d13121a242c590272062362470196170b2608fc3d3458f9fba3ec47b380590b1e40d434b80591f6240cc7b382390b1e40d40158c631b1217cc018458fa06608e4015805b05032b84127c0b503ff0a0475e405ba01607fc100805a80b300ac02c824f068b08247ee424f80b240cc7d885f30052005c0158f6704722cb413a826f0422083c818824f1b11016602c8fdc80b740c41a28d8880b3165401586150b76318ca6181eb03d238cc02d80592016362401480171a5634a43408b050b1e1982340cd890d02034c81646158c2a3ec2330c2052061185681a8f1705020a0c393901e8b2b40cc7d885f30052005c0158f6704722cb4137859518c636240188fcf0cfe2efa2cac029002e3ec48198f6704722cb413782750b2a17cc0158615206a40cc11c87ff0c0e0a0c71990ef053e40c43458661005a362216ac2d51acd1a9e2db826d00b620f20f6c03d00a207b4a8e807e8d13082466c85711915163e2d090f28b17163c623801510f10e4e954921903dd002e641821121de19fc075826d0262002c02d83930d820dd438b96bd027e538417995fd19723cc21c9d51f0cbe41ec85b4285842209b40fac00b2e6100ae0158fdc82bf08cc116402b80563e2481981f502be40c43018fb10726199c81a94491c660a14353439383e20a3c01c8e03052a0e4c7b3858b108a40d414386a68b1738cc144946920690e4e12296ad10962d143b683d908de1c948168f170726122475e903508a21ef201cc58b21fe423481a804500721eba301cf8904f21a9a0afc02b03ea0a3c7c4821b1b12057c7d886031c06033c4444603a1fe225c81a402b8d8e00ac7ee4337834a3c5a015cf890052005c81981f5042e086c7b38d890056380c1228b2d052209d40678e3301aa40b419b9035050e407cb188f16805700ac33286031f62)))) (q (q (ReplayFast.packedGroup 6 0x114421a469185360e8a345c3771ca61ad4a1586e10cba16c436344438152110c5de464f8a52452a2ebc6c10bae447c7ea4443935a193c051868b08860cbc51591550fb21d343bd8aa88d1702a40d2838c8cf319e441d468980d611b42e591ce8d031234273882c8cf3357ca6193968c9f02a43278bbc898f0c84263466fa77e5244627464f935a028c8838a2b0abf2e1c578949317750e2e1908ff681471b1c05186c10abe0dd438b86e10dbe5b7cafe8e53069601b462a8013071602a440c8211033a0e8a1c5c34b128a1fa49cb93890716056a221c32f177628ac2218aa88b7f139c936455f8d8e16fc2af462597822efc5db85290c22342a2dfc5bf135a17a42f685c309be2f045158bbf176e2aa4a96846d02324ba492587dd051648b22dfc0a30d820de40979331128a0b94b6f82af21f21b84afe8c550752389c48f45af80da16561cb83951ae1028e0518595220e2f1c054832f249e0bc436385db0bca16fc51989b5171e133455845958152028c5de42a592922584a2589a0814716bc8838bc709ae1ad48728595065e493c99b86c705e2170c2ed85e50b7e18940518949135e26dc4b082a51341028e293944f0fae032c0518b93146e1f7c55a40a38a4e513c3ee880b0fb245243a680a30c7e21945168a3528fa11b4308866e8c7f055c90640a393da2acc051920c8c4b2f1c26b8b392a5a1f5c0658b25141a1f7c53d45bf978e1ad4a15942d23460e6c01280130752042c71345af8b2a0d5a2ccc4e724f65d0a2cac34b14560d2c4d68b870d6a455408e87db2362441c5dd80f321ca3bd45db456b87de15ac09e458f815228ca2afc0a91779157603386911de90eee29883ba8a8b0d2c50644ffac3a28b2267c49d14590ff61a583fc8897000c795444382ae133a1fec0a916690eee59987d90e9a4524991438b8696562c8b69330849b08cc1ab424ba21207020cdc45f257a2f1a0c0c321201105ee8fa87d082f304d403287fc82d71b4c51b40b99b3235f41658d6e81534fa40bd8017015213bc6a28ed917720cbc83b80a91db214d48fd84ef23aa35142af845f02f6060400b854f0496066c59680b906a206b205cc0b902ae005c65c844b02f21d743dd8e4b02d5092e0548ed90a6a47ec27f817a8303005c6078ac117e22fec0ab80f9262e554a0bdd3e9049614d405484ef0abe117c6a291d51db241dc0c08a3b147a1b9c5238625078e11243df876106e205ea0c0c0a91db213bc8ea8d4504960cbc37681810b1e09348ce424b8a6a02a48fd89ec833702e40ab80a72a9224f20b5cbf506f62fca054c53520ee13b49f5855f1a8a158c05481970736082c0b593e909da153c197819b136e092c00f834b137226ec0ab868106f62612125c54f065e25bc00f86810696256a0cdc94112ae253c4a6895312aa18fc36980b923e21aac364416b81524fa42a7832f02d62a0c00f819b00ce138429a84ed0ac6082c1cd81970abe117c6a293eb065e0d2c125838b023216545e38ce90b121b1c1d78ef50b8648fa1c5c38b14fe1a04567438b956a1a045428a790da6110a125c06709c22e4408e8ab302ae16243dc93ed0a6230a20cdc53509da158c105839b032e157c6a293eb20ee153c1978a83033619e422f824b02320a141c58ba11826202460a438b82ae02e49cf909512790a1659f8b2710122ce2125ca7d0d022b2a0cdcac9183a307c5c8836f0a6216242a2416b81524fa483b84ed1a8a14d42b18197041605ac51793eb09da14d42b18197146a27b451c80b90c7e3afa0b5ca4d1492293c4f786d30172455c8928a20815302a44d684ed1a8a41dc5db816b01fa2ee20b5d3eb177d03f63218cd68153005c4a480a90a6a13b42af85630336157483b832f0cc2005c1428a1c815302a419789ad09da351400b894f01fa255a054c16b01520cbc2a781ac815328ac2768d4520ee0cbc12580a90f360ff2054c32f02d602a429a84ed0ac6066c2af845f1a8a41dc09783530776295c50d8a4f0b320c942d787990e720e2c9af835d0162064429094328b5f4a248d892ff2aae04ea1ddc0fd145d092e9f58a3482d705ac0548a8309da35149f59077065e0eec83b853509da157c22f8a830dca50841c185bd023a029c00b832f0c9e019c12585af177516f600b8b8687771e6c1dd8a2b07fb0ff45278b4b14510ff63458a0f071e346c51143bb9486292c53287c91722138494140a9815205ae2078948815302a42a0907709da351429a855f08be4fac0b54333abfa2eea0b5c017083244945e180170da60ff2054c32f27d614d427690771a8a1a2405495fd02d65714076855f08be0eec52385990f3616fa0b5ca4314ca58645c840a9a7d613b46a28689065e02a452c833329aa296a054c0a902d50eee19786d30d160eeca6a8a1e8777453c1dd8a3c8153136c83b93eb09da3514344832f0d7202a434b8a470b3216f234bd4d514551a2e51d8a4921ae2882054c4db0916290c5298a4b14ca02a45c84689865e291452a80fd14cd1a0605386111bea10b416e459582ae04642ca4679869606b2335c5cb1aad092e00b832f06a243a459680ed04950a1618f82848cc3005c51646258f52290a30ad32925e9180e00b8a3680a7014c84745f78e0e1c2436986b1172516fe00b8a29071e0c7cb8045bd802e1e6c514838f063e047493945bb8b8649b22d7c4db01e6) (ReplayFast.packedGroup 6 0x47499b86c715fe179c1909413179d0e069f395fd179e2f84a3887ee8317062c197862083171044031818b294226b426f84c72bfa10420c5c52906965284afe93370d8e179c16e818b12922874500878b14590b764c18b2515c21e2c597418ba942441435584e706960e0488f8529065e10e426f915523be1f641ae874d22921b54aed818b0322182c1cd82dd27120104ae24439935e19dca3f87ee8823018c20884391776135c2aeccb9098f4a1c5c3443982460d2c0c98e1d05d2168c32a8a73031e0e5427b441180c6131c05481a50a52199419789ad11de23ac5dd8a2b06ae237c079915504661a643eb87d90fb61edc3a685d3229246c43178ed302d20cecaed815501420ebc21c847909062ee45db855d28ba1042263c6d3065e2f1c26b84c71292418432787db251246c499b86c71402170c2f3806527fa28b2263cbc7069614a4054832f20c21f643f1874d22921cf499b86c72bb6179c3058083098e1a2c33b80f31e7d19de4bb91c5135d131e3a6834b065e49241b9839b02b625e41718f9d05ba25dc05084c68cab048c1a584ad0d8e168c17485e9031e0e5480845d7a01e0a8c0f98f6c8ac307a46d342e985d21b1c88f8af526b108a611985610d8e17a42f38af52cd642ac2eb868504523b2a2ebc2332a96050c53a45a39c3a44c4363804f0202016a16ecf4d1f8a0b722b0c4f526ae1b2227bc2331bde1f847e48f4c87a3207c85c882882f708cc1e840638152018c5f2806300da02a45f380630726018c0548be3069605ec03180a914662cd42b08ab082f702a40318be300c605ec1c9c0a9089e163a0bdc17b0696018c05484ad14662cd427b8b8e82f705ec03185a3015229041c988428b4702a4031844f02f7018c0548be306961534369806301520cbc4da8a33166a18443a98cc505ba03b40798155178e14e424685a30829018e031817b0a8205ec51b406382f601b45f680631972175c0bd94a1178e135c51b8ab50c7f4ccc5c945d780c605ec27fce1d0246064c1a58b39222628da031c17b17d205ec031832f146e2ad44dc852b0bad018e0bd806d17da05ec0318a3717265a6c4dc406382f61ae4097837305ca0c4c51b89b92bfa018c5e3839b28dd0f46503800282f70f4465c817a87a30f4427f85af883228d227fc3d1146a26dc8aa87d90e9a0d2c59b832f099b029c263c58902d10f460bd8cb902f6131c369832f07a21334a148a2a899b05ec26383d10887005cafe89ad1776455489288df0fb613c494491b1176e1b1c23685c300ce473a1e8c6d30a520cbc1c3834b09fe0f444a48a0d09be110a1e8c6d30a5213342d791550fb245241e885d714f516be4c185af2b8e2f1c41491950de9133635c812f06e645dc283818f22060c4c0aa8055099a2f1c2d790612e5a260a27fc34b065e57f40ad85af178d133635c8fd5109e1eca263c4c700da2faa263c06d07a601b427f835b86962f0a0bdc17b06b6005c50e8363065e58421adc06d07a605ee036863f06960d6c266817b15662e444048a3482f70d2c294832f098e287450689ed0c2205ea263c6d306960cbc26394a1178e135c32a85af1649195636985290d624ccc53d83d1103e20a48b19195114a1c0c2a88aad0c76564455544c78caa2c9426389a08cab19541e8881f1052032c8ca905f22aa258232ac80914f50d6e1a584cd06b62e4459b8a35248626dc0918193222638721adc34b0a520cbc32a8a1d06b6283232ac34b0caa0eec592465586961954a508bc709ae13dc45788ad24aa498a32ac4f72486260a31fc06d0c7d175e0ab944f0fb21d3476985d7228d18fe5e1863f170e52845dd84d7250d18fe5c392431359175e07695c500c1133651c84cd17d513fe51c84cd87762cea263d15521020f42221c6112ba6576a1c6c49d176d01b60368017071a163a103c5cb00d6081a1c6c6b524de01b400b838d146e005c197852913da252426f8084871b1d140368017070e02a419781a5146e252429484df0aaa1f8c39e844306f204bc1c6818f2dee02c427f444389be15543f1879f002e0e1c3a8918d14390a9660b8a1c83772acc1dd8ab480db1d1403640a39cf23f9424b8fec80db110c03681bb0dde175c221806d0376441c5e380a90d6a45ac4e480a30dc20a944a48961134226bc2378756854b1bbc8838bc701520cbc26391ff054a49d41ae8397072a18fc15484cd143918fe54d84cd86423b8a152c88711ae133443041bb869637ec88386b528560ddc2908e530ca6033493a81af2d9a51e435481910736056c25f8dc70cee4daa036c0a308860d2c036867906ea1a5c348406d8886441c5e3834b014602a4036868b0dc20a948838bc7065e06ec263cafd146e2e4c2638ab48377441c5e3834b01520cbc8ff86e70c7651a431f81bb0caa1b7c3088c7905b91b7e51a8b91098e2aca2d7c5270c22569c83041bb8d6a0d2c05486df286e1c5c2d781ba8dcf1ad4054832f1ca64d8469d83970da2147400186e708be1b7c22b84bb0d911b9e26b8f8e8dc302a41978af9136a2e3c51984c715611b7e06694371616241c23388f48c7f149c26b832f0aa61f643a686df0cde28dc31f8ab48dbf28d431f8ab28d17260c59a8a0d164a524c570406d88860d2c051806d0d151a5e054819c80db0ddc72986b52856148428e850d249e1b1c88f84f100da42dc0c884518b3e)) (q (ReplayFast.packedGroup 6 0x2fa206bc0112759002612b8171136e2fac26f82e322aa1f6c8d8928909be15340088373025e1ae41898b370012439c14781c303c22f2c179930300ce11bc0768223027a170cb224009920a1b4c8aa87e30e7a1f6c8d887d90ba61f5c8b184df15f61a040328bc7067603cc46f869d027a12cc08d81172d521c0c1458e310012035a171d2871721095e0b882e3167226e400891550fc61f7439e880b069611cc12b91d3051e070c17282e91c560a241418f811f364344176425784ae2bb45da91550fba202c23991c10fae458c8e8864100ca0ecc2e58efd175255645d1434b8a9a00441b9812f0d720c4c4dc91550fc61f7439e880b069611cc1a890e7051e070c8568c2105e60b949818e3100ce0a2c6bb435188e645543f1873d0fb646c49448b190d02019472d8bc71dfa30ac46f8689016241ec610434b8c8211cc8e086710b86182c36584f1179a019c2e580df25f62bf2171c17105c60d2c363854d00220dcc3e995fd224a20645e384b709e216dc87782110d4e237c23981eb2a3e59e440e904e85c705c41a88983137614ac98282e286a3005c00883732c6e57f435c8bc702b641848e987dd101626ec4bb84732382170c2e586cd09e226ba1a5d1550fb646c4295801106962e5408e939d16762bfc0e182f305da378407686931dea43945e7434ba2aa1f7440587db23621f5c8b184df0da6190494387030d5612cc23991c10b861b2c2c484f10d410ba6058911d21990b9633986710b86182c11195b304ed0b8e32086d3002211cc59987d70fba458c4058703238219c435585c30c160b8c1ec85cb12ea070c14794ba85c75b9c4d241cba42258d20cfc6410bed05c60b8819f05c614ac1dd81ca82e305c40088373025e1ae418987d304221b1a171c9b717d245543ec874d05530d0c266429d8a56029c23994e284af14ac12b91550fae458c8e8939d1631095e98289e482e305c4119829b0a5600440cf8fdd06862fa40e5d30517d9067e5c883bb172505c6119829b02df00443e940d9a182072a031d637002302a40088a3301520044031834d089d004603180d90f420364008801700c60d34197933702de1e6c51c8a01143a04dc18e894922e649a4518416f82e2036606c806324d20044197819f002e05bc1c7419f81b200443a2824e81b3018c1a68011002e03643a8832f071e1e748ca819f146a4bcc267419fa0c2005c51840d98152018c1a680d9033e095c36080632e1e0d341a8801101520cbc9529363224a447c3638eef06ba16c47ea84d505325a5c9d8968b0c79036606c825780c6004400b832f0ec60e3c0b7925901da57f400b8257129204dc50e4257802e255c51484df1ded05be3ce91952ab90046031834d002228aa06cd28f00c50046031834d06a22cb4197852b00222aa40ab80a702de1d2c3a680cb0fb203644d6926920c22eea06cc1c5176e055ca6c92ed2ab22ee2008c063069a095c5df801101b1095e03180d924d20d345dd84d7024614ac1a88b2d065e029c23985530fb21f8c3a6873d02d2037c076805f26b1004603181130c5614f4934835109ea1b1c950922b0bce177c008947907861b5a06cc063069a03644d68063069a4cdc5788171170e157c92d90c282e323e403140d980c60d3405481a506a20a74777406da3a22e1a031c17101522f94031817100da2fb2031c0d904ae05c45e0817106962ce4031832f197252845e38527146e2ad43798b9284af018c0b884ff1781018e03180d9802e05c451b406381b2018c0b889b909be2e4c930933715f9062e1908f8481b305c45e0817101b228dc55a92ef137103660b8834b1672062c5e38373025e0cbc24e8a3713722f3429591550fb21f8c3a6873d014e11bc03380d883170cbc51b89b9031645543ec874d1e7d062eac98a3682e305c40c5806d01522f9a0b8c17103160e4a126c123024218d2125c86f002e248a114cb9b002e28920b8c0a90316018c1148cb9171e28cc1a58b3502e22ac4125905e82e302a4519834b02e2240c48082e91972064c70e812324c61b1c12b8a73072a17a49d58af8845308a40c5858e8453062c11483fd072508a611983570452062c05483110452062c03680a9065e57f45e389b529920aa2114c18b00c602a41198357156202a411489b5171e09341cd82e3266e2be2171c3211fa10936197836d2cd108a6054812f06e6492435c95fd27ce5aac172839b178e0b8c99b80831f3a25ec07987291ab1062e036824d07a601b4126835b178601b41268b3b00da062c1268ab71472055c48b891b0702018c19794a117c208a41cd80a7197a11a422f846f17b22f3c180828122c10f464fd801715890e06126806d070226ea126c5a3031614a4031832f098e005c12689ed06d220841e895db002e0da4431885f0cca528451884d7217e1a648ef85f10d5e1642126c24d098f062c26385a3031608cc310835729422f1c8b38cb918962872310caa929422f1c26b8cb90a8b2a6c8c39444849b0e1c12644c7898e2aa46258a2a898f0d2c26385448b47062c03185290b4627b44a495e5289d168e054819d065e3c1c20891550fb21d3499b86c70bce020c6b68139228e0ee2263cc4b14f5104662589608317062c03683d3031601b420889bb00c60d6c5e18b3b032608a2208c06d03160e061e9806300da0cbc1ad8b3b1472029c2948381172a) (q (ReplayFast.packedGroup 6 0xbac4db80f9053a002408380c51371041e4dd89a10d62058c3eb9163020e4b7a193c52b02c61f643a6970702d9058e27393e3038a11a44d7816313610bae07c89bb053a26842959304853b04bc1b9800902a7139c27e96aa81f3054c5e380f709ae002408689bb116226e472a820b0dee0fec31b80f8852f45543ed85b3170d088e078852b002e1ae499b916b15e22edc1938388839b0024243417b82da48dc0aa92c50e0d05068aa87d722c605045a44153801226420a0d1d116c5041e1b689ba81f3260c19e899080db005c578400980da002407c810707fa005c5c38cd1177e45543eb916300224744a418bc2820f03e40368cd1001200442a68017025e1ae47ea8107177e26b45dd915511be1f643ed85d3251246c419d83af028245f4578414191e21a245db84f124da178c2ec82ea820f1ae42469259294e16fc1df81070b3e054a07cc06d0012005c1fe91550fb646c40bd80f9178207342738b87023a137c2f5928715e22f0c1909073028201ac5db41cd802e2e1c08e91550fb646c426f855f17760a442f481c301e64b5411140f98012005c19983fd02f6002400b88f1039a2f0c5e086b922aa1f6c8d887d90ba61f5c8b187b709be01b4295854f01e612641d7916b176e18bc0d280f91dea2ee4259907525be0d74283417b87fa002400b817b177e00240368297002e2e1c08e91550fb646c414e81c32dee0b1c5db80ed1de90a7600b8b870a560d6a14bc017170e45543eb916323a22f0a0bdc009002e110c5df406d82f601b40089583066d07361bc95fd05e249d20bdc3fd00da005c004801122aa1f5c3c0817b266e1bdc57888f111da2f0c7228b8725860a5a0bdc3fd00da005c0048b2d039a13440bd41cd8012005c1fe91550fae1e040e68af1170e39145e141cd8012005c59683fd025e05ee2a091550fb24524295854f002e2f0c5e095db034a05ea036c1cd002e0024596801107fa0a7419b83cb002e45543eb9163177e01b45e143378022153c0048017165a150419b429d87fa0024008812f0872439c1df928f002e0a745df43bf8d723f54a53884f0b7e0efc2ed82eba51a0baa14ed1550fba202c3ed91b10fb2174c3eb916309be005c5e18bb71776190423680f306760a7433986d107c24b9221cc0090871150600b8343178110e600b90e70d8e170c31243fd8012103a0e6c1cd002e0024295840f177e2e1c1add39d15e10a6636c835a839b073400b800900220a641ae8379081e2efc5e1864122aa1f5c3ee916310161c1c3688473053b483c338429980120a64097854d081e005c5788bbf0d720c4c340915517761f6c46f80f3251246c43448bb709e249b4416826d291a32220e6c0090a82002400b8b2d053200441a18fdc8013073499b8008839b00241fe8cd10b4600241fe8293053a14ac0e685b10d3e0dcc1bb8bb508720474a098c210c5e445a2d8c9e510a2214c1bb86ba839b00442b981cd0c5250c22d1c5a307fa334400445a3853a16c41b985f10b4516c6004869f07f9168e14e89b8898f0ddc1cf4439976a0c8458c43fd87fa0ddc1b9829d0012004421c84c70b462ce45708b2b1166430c3c285c68b470ff421c84c700120ddc36380a70bce16dc5e744c786ee26ea21cc43907fa0dcc14e800927e217c221cc983001214ac940843887fb0a7400483fd0b46131c5f68913121e49d22d1c009053a0ff42d185b127be17c626f8b9324c22bf22d8c009053a0ff42d185b126a22ce22dbc1c528fe54fa2d8c0a722aa1f8c39e953f098e4f9c5e645a380120a7426389b88b2300441d0415b802e2f1c0ad80f3014e0d0c0b445898c960eca16ec1c7058d0aa60e1852b2bb6182c163971b21950a7600493370012004414e8377073e394c33f86c6853b0a7415491550fb646c42c8800922aa1f6c94480110a56153c36385c30bce020c045834305ba1a7c1ae85888b232bfc3d28b948b13137c94396a9171252cc257846f07d90aa614e89bb13424a1c26b84dd0d4a26ca14ec54f00120dcc00880170d3e4f9cafe83a10106056c1a1808a80130aa4004837723a6164414e91550fb646c42c48b910f4a2bea154c29d001226dc1bb92a50551164614e89b68b1f0a6c1cf4589801211461bb883b28464e5a14ec00906ee0a748e98450853b00241bb8011002e1ad4883942b2b822f1c290815b09ae0a740588f8688a30ddc35a8e530d921c5c2ff86c7223e13c4286851d0a421b3c2d890b70322114432e42a9a2aa1f643a68be905522cda004c54f0011160e10787e683db023c0f640238226008a281c0111bc113fe008969c899f004459e44cd802219120d6c0110359131e00893dc87fb00441cf43bb8152539a1c9cbc70b050e3e35991048703004415b435b802247aa177c01105dd0d66008835886a700441a9435580220d521abc0111fad0d4600896ae869b004461c434b802218220f2c01103c90bce00894f085db004465942eb80224d2a011c10300450ba600882ec85cb1adc9294265826a0992171c01125650b1e00882f2851702a480f425788e230920b8c34d05d5046e1a68d5a822f0aec16340098012045c0b893511cb200446dd90832cf22e446f081af17d645543ec874d0fae458c358836d12162cdc38296c5014e140c08d4171822e26da08dd6fb178d045e00486c7210611cc59985c30c16341a004c2570012) (ReplayFast.packedGroup 6 0x3cc4163411b821a3a7a07dc0fb0235054e1ae924b1376312c4dc40fb82e232e4841926f19a24cdc07d86b30572054a08dc19d0235086e0048322839700441e5418980223c5a094c0090821040608082dc824b04940c4400980de049400b8bc30e8a0022092c06f002e072c5dd838d00de005c47687010252072c5dd80090a561fbc3eb87dd22c6202c10d8125177d072e0e5800909ea01bc295801709ae41843eb87d90fba458c2e9880b05d609345aa80f709320ebc1818bbf043713d4239821a849b4184004806f002e23b4380812911e213fc5df847304990bae0378017176e11bc83087dd10161f8c39e87d90e9a072c4768701025200242a7824d16aa03dc175880f165a0ebc75c9267177e0284a0d91c0849b1f7440587d722c613d447888ed09fe2efc10dd1d1238216ec5c341cb80de005c2958057177105ee32083fe82ab072c8e8412980de005c5e181550252002427a806f02461534295801711e22f045aa845300ae2eec5dc848d2bfa2e1c94384dd176e179c40b8c5f060205ec35983bc82ab05540c4c06f0909055600494a100de005c5e08bbb09ae002403780170ab9015e05d80568253002427a812900de153c00b800906aa2f045aa845306822eec78b800b0a72051c8cf4129802e002403794a117862f045df8bbb1666135c3ee880b08e64a1c8e08b870b864aa2092c53b294e472c1d48e62822f440c9c9818e820b154423685cb2ab503e601283a9294e044203aceb51b4d01be00491a700dd01c6295846f1fb61fba037c07100de03e4004807503264cbc08281931e0e38748f98e7d28d63bea082c19302464cbc50388bf11762c747318e1d1cfa133430c957680eb002407c806f00e2064c27a8e1d23e648a4a2b81c51dde0a4c14a8359022e2d22038c00901f201bc0088193024615348988e1d29ce334c08080891cfa376c174406f801203e4038806f020a064c1ae966902460a3c5038edf03263c1c1478e1d1cfa086c1078eb702aa0b3c11a91f3038a2c6a037c00900e2062403a806f00be048c0c980f90a9a13d489881292326592c20d8125172207167838efb05ee3b320c4ce1d001104a6004819300220e92082c009024601c40c99087020a01d40048193226203b40c4812882ab13d436586b30a05041600481931a8605540828189865e0e82094c0090326350c0aa810500be048c0c780b1288614ac0b683890e9a1f642ab81c5178a24bc4969372820b0024091852b02a2052c26a80ed224501c60048123032603e427a82971c3a017c0388105024a2e449358afa824b00240c98123166611cc3f181292789041614d8f071d9a3ad475b81f3016901c6091819309ea0a5c70e9131007615340828089039a2f1c26b90610fc61cf428180711722550458a9287162d01c60d78e1d00be44c401d84f50326048c2a6847301ba02c466d8189049a146c03881250d6e04a45ac86c6825302c475d8eeb04f604a47674389966611cc9e342e1802231a214bc54d194a4b74a764223a162011c74342059a9e37f41028e0a828306d40d782e8811312443598141011107368f086c921061acc423850282f71adc1e741538a061694267414189ea1acc1fa40f9895a0022031c373031e510c03183a3074235ac78f8359051e42ca004c15309be00240bd8140801300242a780f918ed00260e680f9001205041118152801300240e6c14102a6137c0bdc01701f20a5a004c6b901f2054c00b9155090a1f745df880b08e647042e18ceb0a9e03e40d2801702a605045df8009090a190423991550fb21d343eb9163025e03c4295810d177639247268e5105a25b840bd415381f2103a0a0c1cd01f3002497c82e102a603e426f800922aa1f643ed874d23620504078929105d62c941a780c5178e04341fd82d11d21050607c82e10012050499b91550fb646c457187a51691050600480f905c205045af435ba79a0a5447043378c5a1bda199c2fb16390b860a9812f06e61ae4924831304161f4c9ee86f70d8e4aac892416389e247620adc0651df9054e0a9815b00122d8407c91550fb646c426f9291172604bc1b980f100124f9c35c8163179a0c4c5e3810d00ce237c6ac934d05c1056e0a980f922aa1f6c8d884df0012056c5b192910b6a0ccc5ca415b81f245543ed91b10fb245243a684df0a56056c0789291068216d4aed8169178e182c05081630a725d0c24e959f075e2e24a5993351715056e07c91550fae458c004815b02c63d3c9ae8b4882b745543ec874d178e04340798e55265a056a199c163178d054e07c91550fb646c426f800906664a4419b8be902a62e4219bc0f922aa1f6c8d884df06664a440048337172a2fb40a9c373025e16d40a98bc6866f11cc19980f922aa1f7440583370c8247042e191550fb646c426f929117261ae41ad8ceb178d0d6e8aa87db2362137c9488b930d7204bc07887e30e7a1f643a687d722c614ac36584f1179a019cb0e8ff901620b440bd4337866603e42da8bc709ce455423987dd10161f5c8b1864123824b4c98a433380122d7c00480f906662f1c00480f92bfa0502199cb6302821ae45b080f308e645543ee880b0fb646c43eb91630c82470498a85c309661b2c77a84f116ad0bae19e8f3e853b12346b1426d84da1b1a07cc00925f203e20b1c12f06e6153427386b924ca041e340831281f3))))) (q (q (q (ReplayFast.packedGroup 6 0x14ac0948b930c7e57cc37f84dd08d218ec5e6959117ad04a69f381ba812b046c05280f102ae02540968153068204a419391f32e864cdc8588f7282a7191c5b1412dabfa029208dc0f10a56046c5f491cd17d904ae08c92028237046c07880a5025612741a084e702ae14ac0968beb179e2e5459985d5023e1f64222874d17b21b5414e412d82ae14ac4048b91166617541bd87d9025a2e2a095c12b024e029408d834109ce03c40ab852b18962fac2398b33016e1f640ba80dd0e9a017c9c39146825b1c7c14e412b81e20254052853902a604aa08dc0f1012a046a081d6711d5903c605290f10012025454480f1025a040c99b87ed03aa3dca096c0a509ce449409640f180122ad404a8a8906820294559847316661f7440580f102b22adc09f8ce526c2170c9a7415996661f6c94487d90e9a1f5c8b18473001214ac369849d2b8a2aac07684dd02da1404a4c8aad0a9205a409386b90e160f142cc40f180122584078849d2e860ebc12640ffa942029204ac54f0012029404a853901fe482c47e41318022520204ac0a50a72482c04a80091372026c55a4095814a14e490580a5220e025204dc4df023242d204ac009014a14acae2849d2e8603b41d7824d012a026c26f82a8813726ec40489a0812b0024052849d2b8a03b4ba183af049a050427381592e8a43c42a7819d002216fc35c8153073a4764185831305ce0abc08a81312132025422386e30af217e42f79577051e086a04ac417014a127403e81e5001203b41d7824d0282153c0ce80110a72123482c85230136025416a834304360a3c13a90b7084e116c5e2965525d2033c6c9421b93062cbc10d8b36849b25845598aab0437417423981a90fb503fe87895fd2b8a4cdc267838f01fe0ae208dc11b16c5072e88380a4825b00244b08a890ebe2a6a095c4e7025504a6b9b91548237312c5b040fb802249c2052c11b09ea2f1c0e580f70a9e002403880a501f6086c0948e65025a485a10dc0a500e2046c27a9229178e072c2a7800901f60cbc1058cb9266e47cc0f4800919e2071454d411b978e072c07b811a8397072c65c854f001201c4052821b066e2f1c26b852b0aaa09340ab87d70196153c0048071014a072c10d80fb266e15a416886b52c664d8c6fd8ce522d60c0c33f86cf1d050b4629582a8849b153c0048071014a03ec544421b81f60d3c19941cb8a9e002403880a501f62f1c6d7811b8a9e0024052807101f6046a096c01301f104a64028e9105a63a6a052cbc7014a0aec0968129197247cc07b8cf1100a0b449a1412d80e2029415d812924de1fb436386b70d6600247b988871116168431e4129978e029407b82bb05b902960388bc7014a04b4952835d02521d140e5412982ae135c08c81292435072e03881cb23de2f1c26b899b24f2263a096c0a500e22f1c004812d0436135c29585550fae32e4126421b80221b1c65c814124de086c9d183850d660e7c6ed82e10a0504b617680090a9e0b8c08d4129825204b2171c54f0012067403880110d8e420c17e83a125ce375c1c2912505c612ec27880e91e6255449d0804908ba12244cb42ed814a01c45e384d7001203b417684f5043614ac2aa87d70fc61cf41268301024e11cc975814e843732e41c2821a85db2f1c07980a509ae0bb217ec6c721060b1c8f0821707ed0bb60ab852b0aaa1f5c06596ef137502960388bc70012153c05282ed026a03cc0e5811a85db01c405280090e8a072c4ae40a5814a01c40048323070a153c1c4813524de0bf43598a891bb61b1c00881410a060e7c9d182e185c20bb21c4c19d0b22046a191c009014a01c45e380ed01e60bf61c289611512086e27a80110d8e420c36482c705de0e7c9d186b304c20bf2052c071178e0024052813501e6153c0ce91ef1caa046c1718f310d8e420c95783052742375c7668e1905123cb2052ccb912c101c610d8bc709ae14ac2aa80a500e21f5c22989b90e8a50645f6421b978e01c415d821a86072c6c2c58b1e860350645c142eb88e601a42e5810529460fb20ddcbed22b22f32038c1bb00e232e42958bc709ae1d14154c5550fae032ca0c95968377002455a80710e8a01c40048cb9156e2f1c26b80090a8905a636991bf104504a607987590eb61d348d88ec080e301c45e384d720c202944c88bc709ae01c483080a513722f1c83084d7014a1f5c065946100222f1c26b9061014a153c004819d025252044dd40a58fb646c43ec874d0fae032c0ab80f302324bb4b6896fa80e3002454480110a9e00240ce807129ce3c5c1818343156901c60388bc70022153c004819d03760aa41818473013e02940b486b529fe32dc79182eb1caa5234a0f86c707e60ee4a7c40a5978e135c2958555055201c43eb9163001246fc0cf40718022153c004819d014a539c9f38cd306062aac0388a6c814b153c004819d060206ec18180a504630dd411840a582d20aa40dd80a5060505a60048ab6814b2f1c40284d70a5615543ee880b001205a405242a980122aca0b4c4730c8219c43748ab4814b2f1c402852b09ae15543ec85d30932165c3ee880b22921d340048169014a2ad455988850d32576c15484732382183453685cb0b8a1f3a181c00914f506ee00481ba86032f1c00482eb81e6258216ec0090a9e046a126c0cb02ae09348f18b52849b4ccc8db8b9082e3) (ReplayFast.packedGroup 6 0x2a41cb8011252e0cbc02b839b02e6067465c870d1fc5016e78289ec80af025400f405180a22a0c0318051032e066402b806f05260e649f484ed00b501be0cc806e80b7016c05a8293172201941cc81970332151c05f8aa70c8204140608c531b1e041ca768d72820f07cc13c8d6f049235d2082c1970332360480b80831b9e540483f865e817f046405b92ed0eb61d748d8873b0b52066c9d740b58a8e0c8468f94ed1fed016e05a895f00b626a205ac1db06460a8a037c4ed0a8e3f4468794ed2e0a03046bc405b817e26aa028c05b00de0dcc09786b90626015c03181930a9a041c5e3810501e601940288d59291a09b2037c05700b6018c0ac806f17ca01bc0c9810500ca2e3c1908d810f2205a405a415980ae016c037806303260ddc3958b8f071626d20a9c6b709e2577a05ac9df089a062c5d9405b80c6067402b80b50e8a2f9427a8117052648a402d8ab0822f2ac45f1952517cd04160378193136902d604a805780ae2a0c05a40c1a0ee020a04fd3e32a5a11cc26f895280af027c03180c1016a06741b99485146628dc0ce83730a9a04bc0838bc70a5a015c51a8641020a25245178a2d2ab2056a04fc0b500c603040ce8373013e255c5338a6109be14a4a9687db251252144ab84df025e1534532821b02b602c40c886b90a36147c18982eb105a13c4527405b816e119402d40eb8a5228b4a0c93b6818332e405ac09f016a018c0cb819901d6289c4a380c100ca0a4c6bc9281010503ae07586b102a605a43b789f881d7255c4fd82e306420dac9d4875b23621e0c91987a2816b287404f80b50552045c14980ea822f0564294811714522e444a386410766056c0828a23016241ec5104117833e045a0acc95509be05620cfc1690a524c144a9411794ce14a417040b580c6064c04f84f5016a0a4c91481e900b652ac4f5405b816e3f447c08e2b2e0a07ec9d08d791fd2013c02d40b5816a045c4fa89eb13f227dc0c3c5292609045e1b88a2714c602dc09040b5866e299a04fd3e9013e018c3a284510339027e9f480630e8a06741bb80b5013e289c4aa8a5f05da298a05ac293098d027e8888e53252e18ec8838bc705e214b451990610fb646c404f87a510ba2e4458581051441027e41c8953161604144a64063813e02d4031809504620d02031c063140102d604f8063016a0e741b9837514020dec04a8b13162229c4a9294e7161d01d608c819f0eb5018e04f8117015258dc08b83bb00c6061c03a81c5137206b455a41c5838a088c0d68ab304460194320909104ca35b4796850b1556373ca8090790cbd088e4b09525136d07164dd8ab7035b046403280b725da1d6c3ae91b10e7616a41dc80dc822f018c0c3809f022e0dcc03783410741045e0318187035a025408b41ad80c602545f28063012a01d40c3809f1af6071455881ad00ca0464a13875b236216a4afe8bc6835b06b44b541c5812a2f9a0d6d52513b5067e8d885a880c7027c03a80631292019496584ed0d721b343fa8d6c80c7018c0cf809f00ea0194044d3e729f1018e0cf8187013e018c51980650111067e03a894880c704bc03141878462027e04f80a90666027c03a819f00ca061a0cfc0751342027c2a3909109da0e220c3c547259613b47838cb71ada53b40418ecd080207ec79340c194522e44369942f13d6476c9e1409f813e2be404a80c1013e01d44a18a0913fe490c50540c1813e02d40c383770745027e03a809f01822e3a08bc34129cd027e08b8075013d05561a0839c82430db43208154822f01d4060c09505bd027e7838321136901d603a80b506f60e3403ad341197201d2044c9ed147228d4239971880eb02241808074811301d40448095065e1d140d6408981822e3c03a80c1022e1d14090809f29ce13d40cf8ab1024644c470e82970076022415c81c4833f055c8d6844d1866540c05b93a90eba1cec3be828d0c761d04ac88c1b08e24f2a08bc7450539030604a8075946e1d140cf801109ea01d41499229074615841c28eb51c3901d600884f50632048c8988e1d052e03041ca8074818300ec09180111a86510c0c79103022e143c060885b04460b542eb419fa9ce1d1427a831902460a5c1d0835d1466539caa08a291722067c23986411f2220ca18cc337237e1b4c1b889f513ee27ac294847310461ac49b388310956135c3c1880d178e0c64a5089e886e30dc436980b7077a455c5c843bd816e19048da8833106a1df48ca91272c6a28942399586866f28a453089fb066e29921dcd097178d0e3617e8a00830f19b404a818687131424aa1437b81520e921a0c32f03590cde2948c16866702d41d2432781ea3fe2075c1db01d50c8e4b0836f13750c46558831117cd0c0e04a829c860302545f242a98552281217ec09515f10bb626f87a5236656d2171c1db14510b864ab84df28061e9216fc949146e287426f87a5236654b2075c0eb1f010b761b68be685ab0db451c42d1833a3bba154ca6114be28940b48950853b0a7400f40eb8fca03ac6528f9b1fe20a0c715429d97ca09361a08b5c8437255c52b870f076507566cc8d91092e35620ddc427209105d626d849a82d339141b6878726b905665138a6724c225520a9c94105be2552094d4cf19b5041e35c81068237137c08c8749289d03c626f81192bba513a04ac1cb012a2fb408d80f102ae)) (q (ReplayFast.packedGroup 6 0x21d4438930510b5067e00980250042006c0898cc110ea21a4439885b06da11bc26e819e82db05b44654179819a04a423c934882db002442c415584ea06dc05e40e181c24182062c3a91f5e5b1205ec155141a005c59680a509ce12340b683a9012a14ec06280110d92420c7d780bd028213242fd91ae818b283400b8b2d014a025458e8651018905b65068017165a05b4052815582aa2cd20b6ca0d02aa529c0dc415582f233a45068017165a41dc9f58f9702f24af422f9153032e1afc1c183af084e4fa487495fd01da1b1c2e1816d02aa256c53c8a7f15020d1453e416d8a621b940ab8285037a05b43a5874f01964a240e281a9130907161e383e509564e7a0dec0c9016e38f43748e3882f3283400b8179268106ee18d943a8373005c5968095166906b63748674833f14a4a3d4179ac862cb20acc46909be58f495b4155950a065c5968017142104c6b3f81311ee208f479e4131846a090c7de406d80da2802096c01700122ef208bc117048609046de41179b56091c75940eb899a045c09680031ae23acc78c829501d504b608b805118a229d414a8e56822f01441ca8a770b29041611d8e67092e3e52044c12d011247bc51c811724920224098837306b6082c1b981050fa504c60988373011201440aa92490416163a0aac13124920224098820b27ba1f4a098c12d011247bc51c811793da57f408b41219d6e06e450040eb837253d2044c08901d502fe1238fee811357f4372807100a2283404480bf0dca57f40388373025e1b04ab0845107d64ec44328b42817f57f4372805106b2048404480bf06e601c49f393cd010628e44a48a2d140205e423785891b2611e451741218dca57f40388bc7146a41843ee880b08e6313c3208a38817f0dcc028819306b20e82044d5fd0dca01c40288a0d0a9e055405f819d0262153c05f819d2bfa055400886e500e2252409093e719a605e404441218dca02fcafe8071024102fe3a295fd02b21b9403893e7017e28e20acd5fd178e41843ee880b0dca01c427a8a350c2216ec7784155abfa2f1c3728071257e32e483087d70fb2174c0ac941902a9066e19f8a1482f729d40bd8d70831708fc7cd4187a92e096c74141818e463a0a015d72928ea00aa0bdc091261905de270818082df049c35e830a82d302a41a08a3282c714e4671415ba36e55aa090c1210a5228da090c94913da137c2aa87d7024228e20acc9e9037a25020aac957037a286a0a9cb9108da2882090d1b7146901d603a9426820b1b1c40c91252746058a028c051069e210206bd1d70a0502d627c864881674a749d4405b88e605ea02bc0b10241014602880b500ae00448e9805b03860a3cafe80b2816b015c08280b5020a035c02b412bad324172083c527182d015e02b8b61020a0144147837b032e015c55a810700ae0414028828f06f606640a980a91372439c1cf835d284e1d6c8d8812b1799054e0828051051e0dec0cb8057156a0144147810501520e7c1ae837b0332041c02b81572a9a05dc3ad91b102a604acb8e415380b6015c4dc405b80b6041208bcf65178d041e02b8a36820b015c1808a3681d7025451b40b3858e0ba47a58309060e0c1401d956c80af02cc541805681af014414792bd038602a40dd8ce8816b01440e1828f19ce0664179948d043a41dc98140b380ae02a4028828f074a0e7c0cb93e9070901de2ed95e280e7351c69b84971921018e1d583a90805016e0548051051e06641d2405780b6015c028828f00c602d40b7830280c7018c02d809500ae01440ce823106060044669811680c7016c04a80570d720144256874526ea045a02bc06300a2015c0e1828f016601dc2f4856518ea01cc0a99303058d01de028805b012a015c03180b3016a070c008828f01d62f8c5f385ed0c82035c63a81f71cf601dc24e8f4a81d702545c782dd17ce26d45e4935d01ae04749c7406380b60254188805100ae0a3c67387450339015e02b805b012a093402880eb00c6007a075c095049a0ddc00f405780a20a3c168805b012a0934028828f01d6041404a824d00ae007a082c05100b60254082874507090416147806302a903ae00f8ce5074a402c04591f30426051c10c8ffd1f12337417b8b4e817f03ac4f640b3851e064c673405b80b64cdc028409f858e03a4174405b9466016c05f8105146a11cc256805105ea07c411983871472190404f87d70fb61f8c3ee9163251246c439e880b262a4704338886310be252425984a9095e1abc356860d0c1e15bc3c487f10ba233dc033953f25723bd405983e70e5e0caa082ca33146a11cc9f187d713da506451c40bf80b60dd4031805080b728cc05f805b00a2287416a810514ca1ac49ae96a9106a254c8ca80c12bfe292a082c529260a28e2060c0791c3902fe028805b016b0ddc031d1d3252d016e02d833700c627d44fb818713d5018e02d833714661b4c031847328222e42031d5e527c5016e028828f0e8a0b42028c05127d602d2028c05100c602d402d8197033229b44bb8afb218e41dc57940b580b6014417e406f8f863bd202dc0511401015e0088397252d01460318051065e00441cb805b252e015a02dc0510152018c02d813507360044032806f0d72449488284f1178e04340418f9d10ee0752037c13505be28ca02dc06300a20e5c008832f252e015c02d806300a2) (q (ReplayFast.packedGroup 6 0x60e65c805106b2004c008805b00a235743a29053070a5194898402b80a200ac628835d00a2060a015c02b0749060e0bc80bc804b0e540288025017905a60b48f671ba2091c7b8416982d208e48194169848605a20bcd66902db3adc11a8ede8057014405e816d1a5e00aa0b6c051022e02f20b4c2411c19045e08b8182823f05a47cc811f092e399a0b4c23f1b4105560288de4827b04f40aa8ff5059a404a0aac13d05b20b048004153841606da09ecea11d0a0b0c746413b80a202f417d8358825314fc0b4411fa6b6377a08ac62d0179044e76f8eb7046e370a07cceb71df60b2c79740f18d8206c40da8379025e0c5202dc05b002e218202dc05b11d903361378e830179016e02d80cd00a202f417d81af036a3dca066c1b700b722ec0d981af036a033402d82cf057a3d4a066c1af036a4612060c0510fc102be0288c5080b7014405e8f5b201608d47d3403b80261b1c0448051002236ec28190830b3a008410b8141203a17f42ed80bd00723e7a012c3990055008628184cf1d12074a00fc0130dee59e429b84ed2d01006e0c98013234e0084a508bc709ae149c00f814124c60d7451c86b100350086012812300a238740108a730182188c05e829b09ed00968d38a38804302240288a35004200943288a1d00a205ac05e91d1105e45248bf8a36804b44c470e803b01122f1c08884d70a4e510c1ae8641145a2874236940e804328d40448051017a0084509815309ea3874a508641039a2f1c3378a268043004c3588a15145a2184a5084dd24c62f1c1ae85270035007e0448a1c8037016c51a4019867a007a009c0af0026092c9f58024802702bc00c8113004a33040578019123a11bc07880670a9e0084009801b00fa03340d184791ad1006608a80f9004a330407884df2a5a1f5c8b187e30e7a1b4c1b387070c760064058961d11e5045605781151256005c43a4115804a03341d593bc81f303e401280cd07520eac75c93bd127d03e601280cd075203e400b8eb910e503e607c80af111e044e004886681f303c401280af01f2044c49440f989be0da4ae68c3b106a1c1c31d8f350032117c058914d055503c6057802101e100960578021004a03c64248017107101ee1ee8d8c80c71f8c1928335245d0096057802510ca03b41d4801701e61de448f4025815e008406683a9002600942be85770036018c03d80f110ce21c442b832900ca04ec8d887db01f258a4a8a810b10d217bc33540f984965a2c26f84730aa503c600d80130042018c03d80af002e2494454806501e1018e0578021019a1524009848f0756006c07c805f00fa13c42f6806308be11ec125968b09be154c3ed91b1027a045408e84d30d72217400b88da81f302bc07c8017124a4b64078c11f04965a2c00480f1111d047e0578021019a0ea400980252c525454085811f123903e60578021019a0ea4009802510e203e40d296292a2a042c4348067023f11c423b8d5481f3033407c84ed2a6103e6057886710e2008406683a90756092cb4584df27f21f6c8d8940510ba03e443484f10cad03e6009802500ce3bd46a98115109e042a057d745019a3e5c43280a5120500860aa802109ea0712010c16d02aa008405784f5019a152463e801326a644c40e680f8815f05b401080af065e49c429e90db025102be0aa818902da0ea401094a700a203342a48c7d002616140128577056a03e40eb819e80e3029400f402182da014405e8155015e03342a48c7d002616140128021003605e4439893911ca01c400481cb014e528444e893f1b6a0ad4468811f06de36cc19e82c11d8d06de028835882f305b402880bd10ca0d0c0aa83591e2d05b6066854918fa004c2c280250b0e00842bb801b02f205b415d81b9002e216c4398317066a06dcb45824b246257a4438887505fe0cb20dcc16d02f2055427a80cd0a9231f4494953110ce14c446d82bb019a092c004888f02ae46b4495813f0f8206e20b6c17902aa13d4066854918fa0ea41d5816d11b6219c46089290a623d6448f81c504960024447916712564ef40dc41c5aa6203320b6c17902aa13d4066801710e62164a988025002e006c009802107523d6443580cd0a9231f442d824b20c205b43eb94c710a905e60aa91350752529c066854918fa5a2c125817903d2005c44788db123e071406686b5256a06e20f4c155226a05e412586e5019a152463e8013004a008400d885b10aa591c9eb874510e905e60aa913502f105560aa8195032605e6125800910c905b60098021003603342a48c7d004a002442d8ced10ea0d8c1d494452bd2135c0b68f5910d5055605780130b0200940108577003607a40288c7b03e605e41ac8ce50dde46640aa8c59037907ce0f4819912060ea4a5380a510c907a60db81a082ab1604010822d02a907169eb892a836f02bc0db41bd9bce09cc05e41b7819a0ea41d696fc833f13d4066854918fa337492788b7118621ec46593d711a9030e7ee8f9b047a3fba057c0c3019a152463e80130b020eac010857d015e01440bc819f0cb644f41258009036d067e1d584f5019a152424781790246134c355805118fa4fac12581790012067a061c0cd0a9231f400980250756008400d8ced0dde030c0578051211e5a2c0dc801710de21c442d8c1710a906e64928923111e305c46d41b780260094010801b2d16) (ReplayFast.packedGroup 6 0x6a0bbc11d02ed0afe15f8050860b08ac02842fbac8a15aa153c1f10bad08e60f885608433086433e405980b208e2113c74301fd079ea4b81e680bb33bc67c823d1a11013e2098535009d009e02e80268283416414e40d38282016a068ccbf19f2090c68440298052364c0688d508053034c01441ab9b623b941208eaa800f10343bf8227054e001c2b681aa80fb2e6c0048a1e80a702a417d404f809e185403e404f809e014a181c46b0e6a032c3db931e85ff328c65082c1190d0bf634a86e281030f6404042fb828e0692175cf73027503460688d4c81a7034c17540298052389217bc17b037108b61168293000504ee09d801105e10bce239866e85e3121c50a42ed8692005c1a342eb9c4a033c6f642e58b4a0712084cfd302123f7a171c00b051e3f72092c54102490b862278a328383169417041bb8b264362092ca2b067228da07fca350b5e04f40928ab30b5e014407f833d16be04f405294a10b5e04f40448b9117d6572c4db40ff8b5e04f4052808917220b8c07f81bb27c2278a0ddc36f2b9620247be925b13c103fe0dd8b5f0b5e03fc09e41bb8b5e04f40928ab305ca16bc09e80a501122e4402881bb05d630dc0e0874d0fb21394a4d8c1e85d7055c29582eb00a106ee2d7813d01122e440ab82e50a5601440dd82eba3ea1d2c8de41bb8b5e04f40528089172206ec25089e285cb16bc09e8089172203b417183d506de2faa171c5af027a04945594193891a139c8788193223e0e3c17281f6846708cc9ec402184660082170c233219d0b7e1199472830f08cc0c340bdabd602f2009c0130179014602880bc85bb08cc32c42d1846642aa167c2330b7100e61198038859708cc30b42c98466311a0f6c23303d90b0e1198710857f08cc20e42bd84664c320aec23302b90ae617980bc856b08cc20a42b184663a02155d43301790aa61198fe083eb08cc0fa42a3846639ba14ec23327750a6e1199052852f08cc8cc4293846631420a1c23302850a461198da48403080405e428f84663362146c23325750a169b680bc850308ccb5f427784664e9213ac2332c5509ce11994ca84e308cca7b426f84661f82136c23315e909ae1198c4884d308cc66542658466426a131c233271109861198d3e84bf08cca33425d846634f212dc23321390276119809c84b309ac05e425584c202f20ebc23303ad094e12e80bc84a309a405e424d84a602f211fc25f017908b613180bc815b02b405e421b84aa02f2105c2510179070e0e180bc83a308cc0e841d38466074a102c233053507ce14880bc83cf09dc05e41cf84e202f20e2c2330c71068e1198352833f50e405e417b8c6e02f209eca3500a202f45f18019027a2d7c5f4890703e504f65f18ed917d604f40bd88090c6505ee0548051017a0d0c053896d20ee380c3518ac8827b065c02880bd06860712082c051017a128c082412984361b2a090d4871bd208bca44411f9b1235d411d8d4e81ef0484028909d023e16940e98047094a003463380ab017a2f1c0a180f68243014414d862b023f02ac37b4109847a3e4a082cbc70147028c73a4103902a17d411d8ed71c86125c76e40f7a83a03dc73a40a38146091c6d040f7820a3682055c011041603ac07b810301d602ac105801100a202f4090811f192a324c756810914ea3a94aa541098416014405e82fb021259cc71f412180a202f42b382b120a6552a08fc0eb0416014405e82fb1dc20b2c776410984160424378805103da0d5c64f8422821301440bd80bc820703ac1058051017a0bec00880f7257e022402880bd0682048207bc051017a519ca398da51bb903ae07580f700a204f405e40eb81ee082c02880bd05f600440759193295103ae65c81030afe03dc075820b00a202f417d80112952061411681a2820703dc1058051017a0bec00894ef295103de075801100a207440e7957901ed03ae008805128e6082c05e82fb01d60104a5440eb80a20a6c028801128e641f4055820b017a18ac075862b00a2414c0fa8e05072a082c05e81e70d0502ae105811f00a200440818395021251cc05e80ab05f5040e08f801100a2082c08180bd05f6414c0289473056204241644103811204a2055c0ab0205047e08f820b00220e540558051017a03dc09ecf7305f503de1058051017a0bec008909d02aa519c8e487f92ace188c2528aef027a2f1c11f8da301ee03d41028942823f014405e8011033e4274a3395671b4a12945e3811f0145067e105819f00a202f412c8a74833f082c0cf4109a0a6010498693890212023cb6540aba8864b841584013802602aa125c01328bd00e600980388493004c14040598026016211cc01327f508c6009947c8447004c1e0421d8026189a10dc013235d084e009901c8403004c30e41f7802618f20f9c0132d4907a60099274839b004c94641cb8026419a013c013004d07160548f1682f30d740bc41bf80a24f620cfc051033d01c602880bd068601c20cdc3430335060602881810179006615d8018820706fcb2d8102837f391c72482bf1c7d06e60db8354836b415c7b941b19a02494464440378b3600dc10083dd273606fa0d1c39b00a2044c05e419faa9602f20c9c4b909921b220c4c25f2139060e12f8209188d00ae009802b0022016c1ca8051017a32e40c181891cc61d1430c838510fa371a0c4c1b70055)))) (q (q (ReplayFast.packedGroup 6 0x20d48ca8017029a526c4a480231459060e4a58009138106060dc814705ee04ec0088f7329de1a549104147988204ea088c0430b42075a087cfc11ce20b641608fc682170f843ba407789ea01da05ec0a9003d024686e8c5a810f1ae4a0a4073846604c202ec043053a098cb36404ba02a091c6fe40478bfa380201fc527064d00ce3908770805310b47b14027940201944a4400b8052156c0c64007891a001c5e3800b190606ea005c001091a4294b17848d0002429428b850900161a1c21b800b0d0a130c26085170d0e19ec2d2848d000242940d784910a12060c2e08222800f001c013400b82660952003c0070986095409084b7042e1b2a003c48d0926001c0058027891a000485280728017011c1738110800f145c284848d0002429421e800706ae350411f802719de08f46944007804e33bc641848d00024294019967b000e34d468c8c8f1a7231341f08139135d001e11f800b047a001a019c23f05de0982013c23f008606bc85180910faa09742b9828f004d002e0548351045a59ec1cd81a4800f123400090a5010d00060038d0f0002096c02885170a12062405e4007800e000424684c1096e343c76d8217042a102c24184810066002cadf8d40806700441468252800f0004025848d0a2e124424984c50a12001c054801102760a34028825105ee10ec1fc82b70222422c0d282fe800f06ec0858007091a000428c8491098212dc01f819b23ee017476d803300a2067c08740338982123425b80011db6096c01985dd2c11017600096270b9e0004b138c830a32142437e84b7000e1244085848d007e066c8fb805d00a2043e67a8c43081e2552085d5a5000d00ce677805d086206aa003c001098600cc085851900a2067c0878d0d19ea33e46798d0905a6086c6778b6117820bb40e1878f15fa0c74003410f891a130426184b71db608fcb1386ca8067000426180330217439412d40338a32142430586fd021e042c177803282171234000804b0926042c088410f80a2146428486fd1781042e0e180510a12145c687823f017b02f414f407998ba33e41238d088067124c24882b703fe0ed40854001891a124c26084b70482120400080330302010c16f82770b4210241308079021e06c45e381a5028d060601980010a2e130428484b7087a09cc01e84090502343a019c0010482120424183d90a2e130428484b70022086421e85a50302102442382cb035601e467785fd060a00ca0c0c011048a085c1508181044233bc11d8c6a848b16940d58cef2c1217f42ee82b0843300440008241085a06ec13582170b9e01720ddc4c3096e1b320d5cc5d047633e2000c5170a12000421e82551a1d042e6468d27059a344a000c3d9049a33bc128823f04b2130426184c5096e342463285930be6042c3fd87ff081a427c00083b082175c540dd4033834a32ac2468493007a08640858caf190e16340d58033047e3272019ccab0a2e142421e8c5705ee086c6538cef02ca00ca0d5c5170a12051c21e81ab002209ca120c5170982142425b8435086e1014201826d04b106ae62b8ca7048e08ec6588cef193a169490094b5187a033c6374147828e010c2e7824504c633bc2d28c6f193a060c13d8c96828f068c0d58241028e329a0d5c1ab048b173c0018cb0848308bc677422180a2022c4238e0083db07b421141ef858e0b6c00a41ab9962324c1218ca6805f0f84b0a802f0f59039e073810a83370b9ca77418181ee4312013c4c50982124c0134147846a324a090c5a5008e074a08bc169052604c2084c23d1c19041604e827521ea59d2057c1ff142d029e002847f019100569f58014812b13d49144015802a0bc4028813b012a028e1858f44812b04ec04a80a3014e005418a831105e219ec1c2808b0b065b6204ac0a70c560bc40288b5d012a066a051c0a705e2014409d80a3279a097a051c13b014602bc80f40a3862a0c4405140af802a0bc4028813b29120a54178801502760144a4480a70cf60c440828241015d0416053801506220bc4028813b024219ec05782351f6902be79c8f6b050609f470d8ca51e65029e00a831506220bc4028813b014e02bc0518109052a0b7c80f8105047a08d47b441059e72090c7d940af802a0bc4028813b015e0c2c06640af85e2029c00a805102760a541cc82df2aed029e00a831506220bc4028813b037a1734051cf5d15110056178805104de005417880a300a20a54148813b02d1028e05782f0802b0bc40288181051a029c188813b052206ac12281d70ae215cc2f0815f002a02440f782210146051c08b40a380a2028c3628104848b0bc40288181035604ec02180be8357050c00695b083030bc409d805104de0602053c315033a029a05fcfdd017e37d2053c2f100a2029c117809102be15cc13b82f100a204ec12240a785e20144188813b022e050c006809704e606ac14a867b0586373c04580a71b5a366c1448dbe814f0c441788051014e09044fe8ea6822f014408b8291052a3b946d882471dd105b60b68f16862b2d740048a1486234fac178808916b9056632581588617030ca048f9e8337066c50c43099e8a09dc7cf43078a520c7c73542459e2e3cac1218eb683bb0ca44084115822a07cc34640598f82147432981dd08ae091402c412981a604a2062c0c5294d078e2ed81e283f707ec3da401b8012) (ReplayFast.packedGroup 6 0x529c50a801f0149006600d8011009603ac29e8019011250fc1624109802204c402540a5814a2d72055c0ab19dd03ae07592a5014e012c1cc8178814f029c02540eb809603ac05340f980223802075c0112b0604cc025409580562872025c01102f61bda019c1fd005d007602881f1042e082404a804b00a200741238e091c16353c6ea804d0066370c0fd83991c0d0256028826f0022047c7db8f75012a0362074ce0904763eda06ccfbb0476382a068c0111b11033e0088fdc819b00447c440ab8022333c11a8d28815300447b7902d046a3ee2053c0111e89024e00895a2812300440614077813a025c13280a680e7004437b40718022045a029c011026100f60088168807700ec7de82471bc500ee11d8108804b004405f401d9b2a412c82880951f1900460088153002202a403b81a48023007401d813b00220094028844b022609c47838f2f05b23952012c1b90076370c0128d6d034600f40678e18807b1b9401e82531ddd00f617b8f2b004a35b400e8edf0076370c0668eb7007a3cb439f87ff0c0e5ab40f894c32ac500f613e8ecd21de3c9c10186670c2500ee01d803d0346094201ec181034600ee0a9805100760094008803d051a0a74055814a807b014414d803b004a04ec008803d057a5194049808f09d214e49c181510996575c7b9403b802200ec028829b21ba01c40a3403d80a2007409d801108965024a54403b803a004405481a5007600f41289409089500f6a54813a807702a40d2813b0022061486f82bd04a203e2012c053004a04ec01d8dfd007a374416b8e0e807b00ec0288351007a01ca01dc0510276004401d835104ee0a342ba829d053602ac15b810e807700ec00e805101220e6c225403b886610c409d8c4100763dca048c01d01223e6a066c01d1bde0362012c02500a2014e066813b1882014c1be4025819a04ec01280d1188208dc0298eb6804b0284066801d1bde03ac107813b002200941cd8c411ee6464c074816f1cc103ae01880eb036d036617b81ce81a3007479e813b1f7e0b5c7d340cd80223ad2039c01104e601ca048cc191e9901ce00e8fef031637d200ec01d0416060202dc05b1fd100760d18073045659d42bf801d070101ce008815505d501c6028801102221b1a02dcfef0cce3fc2023c8072c7e0e42014c4bd2709007e9a08199003e14cc27193eb008e4c3c02d8427093e0614014805102ba02a40a18e00808f014400f815d00e602a4014804700b7007c028815d024600a600f819900a20a6c048401f803e0554039805101520c2408a81d0803f01449f48199015201cc5e3810d005207bc00f805b019a42343348045034e129c06c8071044d03360288199015201cc08681ef003e016c29a8131085a4bc202dc169008f011c0e2401f8152016c00f4029805214d497880510152079c29a8187001e003406680d1032e151c20f81410c0a522a0a0c0a903ce06fc066402980a202a401490770a6a01440548f4500a208bc1e48142825717f40e2407380e616843634073acf215cc02880a900e60144091c0a902d1045610b86c680ef01dc65c84f5002204ec93786c7223e1acc08a88130369045609d8011029e573c1598cdc80ef06e493786b3002201dc02d86c70bca07da085c61f1b76084a03dc07b1b2640e41f0903e80f701ec6c583e3207501ee1ef807a820f198c23082471ba503be02883430035031643c82c8816b488c85240af9c52388c24b8e10815706140b18f1c812b1634085408381760562034c007028100ee008850519c6437a011c01b145628e435882f50f36008c51884d700564184a2287d70fc628dc8b1879f0e0a1c2492b86d10c76280408a81a322bd008e00d8a2b005628e435882f50f36008c51b95e92d520054a5089488047006c515802b10c24b34011402b946a006c5158473005627b407780b5063e3a4c51c402b946a006c515835f005612a426f84d709ba25245188a2d024600ec3ca91632c42441c51c403b803628ac1c89257062e28042ac80ae8057006c51595b526361f8c51c879f08563a4a010c7a1146d006e01589ed031228cc00d8a370a52008451a8089054900ae0108a350256006c51b8021146a062451980510d6a0ddc38d91050c760bcc5e3401b8056008451a81891466022450e8861018a2f1c01d801b020e27b201dc02b10c203145e381891466022401d8a15143a252408680f506363a42015c1891466008451a8089143a2184055819302562f1c29f86b513da4394516846d2b1d00860108949031228cc0448a1d00a2218436385e70bbe17a4516802b140201ac00883211b020b2c034843f05a101a602881690c360924041402b940228540e88b0c804313d4010924f0055008699b93eb1466022450080690d8e1acc02885df00421fb450a81d11ee501a604a93eb14660634050916b297a28b42e184dd08de01a42a987db25120fbc92f83af1d5228ba04ac09509ea218410e86b30d9100ae0c48a3309ea02240cd9337012a13d40c48a330112287450082bf04720b5415383990055066e50e8c6d18d637d414a8a0129da3cea0c6c8610a52149c51b8193178d04ae0c48a330112287451c8473025627b405ad5f309f602d2095ca39031228cc3328089143a006c095894883134fac51a934120ee3e5c0cb8199145a28bc4f689490232019c1814023a2b6)) (q (ReplayFast.packedGroup 6 0x44a001c22b01f10006000800327a200ca000c015051a00940018425000200141a58029820a00ea012c003002a169c012828f005202a406880d5014500a6002800310da48ac0924015807a000e00a85130a3210c4214842f27d6014c2d3825b00ba173c0488c8304120a3c12d85a7051a011403186cb0c0200a485294a104c6000a031c5e90251000e00281a500060c3470b8ec880bb21dc029c431008a04c42188045211a014a00ac431002a01c4000c48d0002429200ac431084210bc9038523000a0d2c14680150a9a032402e83310e6e32041218c7280bb00141a5828d1a220114085908d021d016e0028a470012302a02ac0050c9a28ba028c6c1025e4a2a027c0051455013623b804f017d008600280a71479003e0028051000a0024515800500b60de4078804d0d6a4fa401086e5002e00bc00783b505c228d4237949b0fb21f8c3ee85d30e7a202c02a84f529424e5c0d68a310162434c06e80ed00be25ca02ac0052bf652e44a4400fa7d2003c1bc80f1025e1ad42a584f510763c2c1f4939700aa017438c851907ae43f4125810103d5017635a84f510764e5c09794a101e201349f4854b005e1154a6184d3292a3c5406283c328ee4d1c4a2801080b74fa4010802f0e8a001400b82e112920c1c50e402180420014028d3e905c1008600b8021002e180c9478094809b0de40f4404386ca4622020c0632b7500de06980bc805f198401740078982145c6568d2d000e3412017c005176d007e0028132803b00140d2401b800a01b200cc0050341003e00281a50111003600282e08017048c1378024800f397c22c400580160014028805300a20a4c003800b800a01440068019003e3b649f5809f001617f4095815f058e54bca47400d803200142168051003e3b6495e810c8017001407c8050800f014401e80058016006c00c801d000a03dc02885a503a6003c00682e5000e151c0cb84ed0a6a1b2426181610bf5007600282bf006d006e9f58018800f002c0038051000a096ca368121003201446748103178d002e028800504d1001e15f80058032001c00280430016014400f81c900f206640cb8263053a013483b93eb291e2f1c16e83c3003600bc0d380af211239fc450813903a9006e0288005000e173c04840078032007c0e4805b00820e640028547052a001c021805104c60a7404785350ac601a425f805d0035001600c8041000a0e6402d829500a2454c10b8215016a001c2a38535020a007c0e3803b03920ad476c835d2cd2039c00e405b803e0724020839904120a5410b800b035e4484967807b08ee03aa002c00b00320014028803384de048a005d3e9003100160288117013a00cc2a78547020a01e42ad8197001604f4167805b041a041c04b80048017045c347807704da002a026d0bd19d1010608a8040805f06bc0e0865f1d5e03940e5401b803214d49f480ff0a8e014415a801b04ce1f2c0d38cc9218238ea00ec20903e2014400e82250476047c07480d91baa37f46d4804d027200ba008c01100fd041e008810682070044081413f80221d5208fc011023d04ee0088284826300440c3412380223e7a08bc0110379038e00880e282270044b6c41118022079a087c0111985042e0088cc68213004481140ef80221bea06bc011206903160088cf88187004478440c1802240ba05fc0111b0902ae0088e948153004470140a3802240b2049c0111c65022e008901e8113004478b407980220e9201bc03b00a100ce00880788037014407780928033004400c80510036030c14980be8037006400d80370112035c008801b0032014401b803b008600cc15440898022014401d804304c6022c7198fb1042a07d406285ac8077004401d8f48806f004400d815503ca0144af08007035e09a4115810503920a542bc852505c603bc29e830114c6297c0448a27260a08c4533401b8022006408b8050803301441378011006e006c6948d2b01160aec02880a304420b4442384330032023c82c85fb027e0bf4162401b80a20cf400d4037813e02ac06080d7002201440458d2b1a5208841688847086210b4219808f1ece409c05485fb201600dc8188685052d02ae008809f003602ac7ee40d7803602ae0778300813f027c0d780f7014b0044085409f80a209bc01c40338022014429e82a3006501ee008853d039a1be2025c01107950106008839e806700e407b8295042a082410b8041073200cc7da80f703e20e1c15d8fa71f763dd46ba85ab05f2013402581de8067004402880f703920b8c0e3823b047a00cc028827f04f2387c1318dd48067363c8218f8b208a381c026842d0862101c03d903d006609ec5e48ef91795012e3b9878d06550106008803901ee0a5402881c905c608240e38ecd1dbe08ec13d8dc304c6386201cc011007205b402540398022012c7008011003214f406b804b014a042431580192e1e00e4020834d015607b201cc01106e61f4c097803907d60812020c0192e1e02940258109021e10c4318834d0a7a1464290809f01a60b1c0fb8041022255448cb84bf04c606741b98190822300443618145029243f47a283990625043e69296d3021b0a6caa882c681d7197c7d240a7802e00245fc40a58022029402581331e890296008804b0c5604c200cc011014e006402581310c5604ca00cc011021200640258e010862) (q (ReplayFast.packedGroup 6 0x9c032801b00ce000e00880f7009a4fa40108003009e1b6c9368028804f009c006802d27d20082016c701005a009c0068023002e4fac072803b08be00cc23b80551e420f1c0128195226a02a40b590ae8077009c006802d09de471a013c027005900163688004804f32e42a78027005100ae05a8a30804f00640114001808a0002011c003009d00660068023001a012c0168017003228c426f80e3002a1f1ca964019809600b408e831f001a00ac00c8045002e4a5401d805f004e03d40f980d903865762025c7450046003201dc4d701c1006600680190e8a008e00b8022803300b400c800d009604dc018802080330bd4006802527ee0d8401680190e8a00ea015c017005500ee01d80c2808f011c1c884a91055015e01b801124d9012e18f804b002a5a24add404b81ca1b6c025802080a3002c09d404580160352017c475005d00f61db802e8073179c017403789e200ba016c02d00d100a6046806c804b0c3c022402187a60092004c4e105f5001600582aa8007005c00180290089000e010800d0012312c00a8701000600dc09380050d72022407f815b236e00bc3eb881720c20182004c0370e8a002201bc0370042003201bc09b017d00a606e80219506000a002c00501d1003e00787e900a20072002c0050042037400c40218132001406e40118bda00ba004c017004900169f593e901fe000c83b802f04ae170c0434003800a4fac00680090006110400b80af003254f2002c03701c9000e01b80e5000600bc9f580290022023c00280a7007a0252008c039002e00440b9803b0042034404f803d989600d60448014804305cc01a801b03b60dac01e4011807200d400d854909e600440ed80210076505c00c8ec3195253b201ec035079a11f42f396e300321e447614021807200d400d81db002e016c358836d2b22008431d84628023005c03e801080531d1401c4003805200dc00b93eb000500a601e80390e8a0f6402b80170052027c05e84dd23c9015e00b800f00b500f601e80dd0e0200ec02b801106da006478d4057801a055c2959158807b00dc380803c807300dc07593eb01ba00dc01c804da7d200f69f580fe807300dc00b8039002a00f44db8077019a01e440487df00e2032c3eb90732bfe00ba01ec015006e005c01e8be301a2018c40487df00521d6c99b91b1014641cc0bb802e807b45543ed91b1006e005c04d801100ba1e9499b801a80730224072403780de00dc01c80c5002e4fa401d9417007a015c0ab8091005e11c405b804d0fbe02cc14595110f8a1d7403f80a102ce05943dd84d90a6a392c24c857b012d015e9f49417017a474441987bb0e76202c039802f0a6a120406d8095271a41ec02b801a80e70f649f480bd0c82199423893450ce2025430584772622547c820403d80724fa40378037018a005c0398393007a02f424584db023a150c35891d1105e20c42e991b1096a0cec03a802f07b616a203ac52f01cd01ce062803700724fa40378017012600bc0399417002e509c02687610f8a20dc8e8807f0a2201d406b833a8127055c062803700724fa4a0b817d27d2005c039d13700e101be01c803700de138c00b92bd1a8a109c06480af1c72024c0398e3d0dd20052037cce9007101363ad88310fbe474405e40378072013401b8014809b00e406280170a62029409a811d0176033c048802f00ce11c407e806f23a220c441991b10e763bd42d480df013a0594026406f80ce005c03f80a701e616a40378747075e14d423b84130e764a6c21b40e781e6136c08e882f1062174c8d884990f4616a406bc3af1b8a006a067c039017602940628017093a00bc23890e92e8603b41d7802503520fc205dd3e90071029601c88f7017d024683b80388043005c05880bb20f6008201cc0dd018a00e48b8800c8073005c0224033890200ba00fc17105d1002e00f80330a7a02440054033806608bc0678039014a319a005c01f0015024607786dd04660242019c033003f022400f40cf835e06cc01c4015946e005c00a405189e61b04093854b1abe4e5c87c817f0a1a146402895ae811713b423890e080df13840378498811318ac0394053892a48f49564031a0e6003a008c9eb002e014a000c0cf000200c4008808b003d00c606780310422022400f4001819e000400f408f811e005c52840cd81ce00f2060c483005d022e241813f005d0226066867f01ae0a2404980891cbe0a1c04540ab8156042424b80c08023101c008802e8203046426f8329193103e61e6802e81ef13ac01740f188ce1a6c3eb92da812b025400b89f0814f295c00b8096800b001405340eb800a1062074c0050c99039e002818280fb001403e40e5800a16ba06ec0050259036600282f081ab001409240d1800a08a2062c0050b7902fe002840e817b00141e840b5800a1722057c0050e6d02a60028764814700145814031800a00c204fc005173d02760028bf6812f00145ff4095800a2aea047c00517f101fe0028c0480f300144e04077800a268a038c005138901b60028b8680d300144d64063800a2afa02ec0051581014e0028a9c808b0014554403d800a258a01dc00506fd00a60028c0a804b00145e14015800a2f02001c005177d00060008003008a023c0fc40038006000428a851b0a1e00a2001c4310c3618ac33d822b0006096c1048005024a) (ReplayFast.packedGroup 5 0x138003004600640148005001a0044072846d25e61f6c94491b1001600540078013001200ac00385290fb2174c26f92a307de473c1d7817501da0ae41638045000209b4055400989ce16fc2e180088027001403380268017001c0018023003200a406986b90016139c93694950bb601ea005c017000e008c0058027026a004c19280d90386007c1638049015a014200bc003001a001400880e525e61f5c8b18023003200a400b802709660464012928f01524b04010401380060034002801101ca4bcc3ed91b123da009a008c011001e00d2008c0070006008c00c802901a617a400881f30386078c174821f055a0abc0f0820100260442008c0270006008c00680fb002a14a400b84df008a02140129697006202a2003c027000600340118005003600740728011000e008426f80fb002a54b43f1879f074d007603592f308da172c3ed9289236259140ee4011804e008c00d8329000a01ac001800d026a036401f802b09ce003c00a853b24b2529c3759455009242c404080b8801f03640118003001a01040134007804e008c194800500d6000c006800701b200fc883802a800f009c0118329000a01ac00180190052003426f80070aaa046c3ed80250eee04bc1bc803113ce03940ec8206800f000c00685290a4e005414c802a800b0044072800300460064014800d004e04d4016802f004a04bc003805508ce0014360801d006e003a00ec01101ca000c006800700aa119c321802725b61f5c3db83c52781003e2a684d3003a32b2003c023005e009400b80070152004400180230032003c014400781f200bc012802d00220394001800d000e00dc0018023003200a4097854d1d89001e2398006805f008c00180190052009c00683650202015c00d402d8046000c006802708be4b6c3eb80cb005a010c012402d88be00140018027004600640148135005a02c401740058006003401392db0fae458c00880e50046005c010824f0c821c1c002816a805f04bc1bc801d031d00b6016802f00a900b60018023003200a4097800d004e117c96d87d70f6e004407284df026a110407886430042112436083790962014c00e801b2206063c85680c680230304001800d004e004402a802d01060082016c03700724daa008c0d300b203e40118003001a009c010824f293a18ec0088835232a4184add802b002a00f475c4011aba200d2001c027004601349f48021002e00b468e816b029a00a400186b9002a38bc419880b0115000e01193e90042009c00b802d1a3a05ac008800300360ca401940038006009a019c0a9008d00b60268027006611dc07e80548023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34939 : (runProg 6 (evenMask 217) (s34939,get4 s34939 0) p34939).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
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
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h24 h29 h60 h64 h72 h78 h87 h92 h93 h102 h122 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34939 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3816,(R Z7728 u122 122),(R u1 Z4 1)⟩,⟨Z1004,(R (R (R Z5077 u29 29) u78 78) u93 93),Z1004,Z1004⟩,⟨Z1882,Z5774,Z1882,Z1882⟩,⟨(R u113 Z2719 113),Z7005,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z191,Z4207,Z191,Z191⟩,⟨(R u23 Z1163 23),Z5218,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u102 Z2086 102),Z6156,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2876,(R Z7238 u92 92),Z2876,Z2876⟩⟩,⟨⟨Z499,(R (R Z4534 u29 29) u93 93),Z499,Z499⟩,⟨Z1383,Z5373,Z1383,Z1383⟩,⟨(R u45 Z2310 45),(R Z6466 u24 24),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3211,(R (R Z7356 u16 16) u92 92),Z3211,Z3211⟩⟩,⟨⟨Z755,Z4954,Z755,Z755⟩,⟨(R (R Z1622 u87 87) u93 93),Z5648,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2516 113),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3572,(R (R (R Z7511 u24 24) u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,Z7776,(R u65 Z30 65)⟩,⟨(R Z1040 u92 92),(R Z5129 u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u102 Z1976 102),Z5816,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2769,(R Z7109 u24 24),Z2769,Z2769⟩⟩,⟨⟨Z247,Z4248,Z247,Z247⟩,⟨(R Z1253 u72 72),Z5252,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2204 u122 122),(R Z6250 u16 16),(R Z2204 u122 122),(R Z2204 u122 122)⟩,⟨Z2965,(R Z7288 u122 122),Z2965,Z2965⟩⟩,⟨⟨(R u107 Z542 107),Z4570,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1421,Z5438,Z1421,Z1421⟩,⟨(R u109 Z2327 109),Z6574,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3324,(R (R Z7386 u16 16) u122 122),Z3324,Z3324⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z4991 u29 29) u93 93),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5673,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2552 113),(R Z6905 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3620,(R Z7588 u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4077 u29 29) u93 93),Z7805,(R u65 Z66 65)⟩,⟨Z1112,(R Z5152 u78 78),Z1112,Z1112⟩,⟨Z1996,Z5980,Z1996,Z1996⟩,⟨(R u23 Z2796 23),(R Z7174 u16 16),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨Z344,Z4432,Z344,Z344⟩,⟨Z1310,Z5273,Z1310,Z1310⟩,⟨(R u107 Z2232 107),(R Z6304 u24 24),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3044 107),(R Z7311 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4904 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1538,Z5493,Z1538,Z1538⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6698 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3432,(R (R Z7424 u24 24) u92 92),Z3432,Z3432⟩⟩,⟨⟨Z908,Z5016,Z908,Z908⟩,⟨(R u102 Z1775 102),(R (R Z5715 u29 29) u93 93),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨Z2626,(R (R Z6930 u16 16) u122 122),Z2626,Z2626⟩,⟨Z3707,(R (R Z7633 u24 24) u92 92),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R (R Z4146 u29 29) u78 78) u93 93),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1134,(R Z5186 u78 78),Z1134,Z1134⟩,⟨Z2054,(R Z6064 u92 92),Z2054,Z2054⟩,⟨(R Z2838 u87 87),(R (R Z7201 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z406,Z4494,Z406,Z406⟩,⟨Z1327,(R (R Z5316 u29 29) u93 93),Z1327,Z1327⟩,⟨(R u43 Z2251 43),(R Z6404 u24 24),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3145 109),(R (R Z7332 u16 16) u24 24),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4926 u29 29) u93 93),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1578,(R (R Z5606 u29 29) u93 93),Z1578,Z1578⟩,⟨Z2483,(R (R Z6767 u16 16) u24 24),Z2483,Z2483⟩,⟨Z3467,Z7455,Z3467,Z3467⟩⟩,⟨⟨Z970,Z5052,Z970,Z970⟩,⟨Z1853,(R (R Z5742 u29 29) u93 93),Z1853,Z1853⟩,⟨Z2667,Z6967,Z2667,Z2667⟩,⟨Z3763,(R (R Z7665 u24 24) u122 122),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3828,(R (R Z7739 u92 92) u122 122),(R u1 Z18 1)⟩,⟨Z1016,(R Z5086 u78 78),Z1016,Z1016⟩,⟨Z1887,Z5781,Z1887,Z1887⟩,⟨Z2731,(R (R Z7021 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4211 u29 29) u93 93),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1167 23),(R (R Z5236 u29 29) u93 93),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R Z2100 u72 72),(R Z6186 u24 24),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2885,(R Z7248 u92 92),Z2885,Z2885⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4539 u29 29) u93 93),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1399,Z5385,Z1399,Z1399⟩,⟨(R u109 Z2314 109),(R Z6478 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3236 u64 64),(R Z7362 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z772,Z4961,Z772,Z772⟩,⟨Z1626,(R (R Z5654 u29 29) u93 93),Z1626,Z1626⟩,⟨(R u113 Z2521 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3581,(R (R Z7538 u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,Z7782,(R u1 Z36 1)⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z5137 u78 78),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u102 Z1982 102),Z5848,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2773,(R (R Z7116 u24 24) u122 122),Z2773,Z2773⟩⟩,⟨⟨(R Z272 u38 38),Z4276,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1278,(R (R Z5258 u29 29) u93 93),Z1278,Z1278⟩,⟨(R u43 Z2213 43),(R Z6262 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2972 u60 60),(R Z7294 u16 16),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u107 Z551 107),Z4584,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1430,Z5447,Z1430,Z1430⟩,⟨(R u45 Z2332 45),(R (R Z6598 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3339,(R Z7392 u16 16),Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5000,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5691,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2576 49),(R (R Z6916 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3637,Z7597,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4084,(R (R (R Z7817 u64 64) u122 122) u128 128),(R u65 Z70 65)⟩,⟨Z1122,(R Z5158 u78 78),Z1122,Z1122⟩,⟨Z2021,Z6000,Z2021,Z2021⟩,⟨(R u23 Z2805 23),(R (R Z7178 u16 16) u92 92),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4451,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1315,Z5281,Z1315,Z1315⟩,⟨(R u107 Z2236 107),Z6320,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128),(R Z7316 u16 16),(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z604,(R (R (R Z4910 u29 29) u78 78) u93 93),Z604,Z604⟩,⟨(R Z1544 u29 29),(R (R Z5587 u29 29) u93 93),(R Z1544 u29 29),(R Z1544 u29 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z6712 u64 64) u122 122) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3439,(R Z7430 u24 24),Z3439,Z3439⟩⟩,⟨⟨Z924,Z5024,Z924,Z924⟩,⟨(R u43 Z1792 43),(R (R Z5720 u29 29) u93 93),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2640,(R Z6936 u92 92),Z2640,Z2640⟩,⟨Z3713,(R (R (R Z7642 u24 24) u64 64) u128 128),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4156 u78 78),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1138,Z5195,Z1138,Z1138⟩,⟨(R u8 Z2058 8),Z6092,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2846,Z7216,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z440 65),Z4512,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1350,(R (R Z5352 u29 29) u93 93),Z1350,Z1350⟩,⟨(R u107 Z2272 107),Z6432,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3176,(R (R Z7339 u16 16) u24 24),Z3176,Z3176⟩⟩,⟨⟨(R Z692 u16 16),Z4931,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1582,Z5612,Z1582,Z1582⟩,⟨(R u49 Z2490 49),(R Z6773 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3493,Z7464,Z3493,Z3493⟩⟩,⟨⟨(R Z984 u87 87),(R Z5060 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1860,(R (R Z5748 u29 29) u93 93),Z1860,Z1860⟩,⟨(R u124 Z2672 124),(R Z6974 u24 24),(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3771,(R (R (R Z7681 u24 24) u64 64) u128 128),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3842,(R (R (R Z7753 u64 64) u92 92) u128 128),(R u65 Z22 65)⟩,⟨Z1022,(R Z5101 u78 78),Z1022,Z1022⟩,⟨(R u45 Z1904 45),Z5788,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2749,(R Z7041 u24 24),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z226 65),Z4232,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1240,Z5241,Z1240,Z1240⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6230 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u49 Z2902 49),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4547 u29 29) u93 93),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1410 u92 92),Z5410,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2319 109),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3252,(R Z7366 u16 16),Z3252,Z3252⟩⟩,⟨⟨Z776,(R (R Z4980 u29 29) u93 93),Z776,Z776⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z5659 u29 29) u93 93),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2527 49),(R (R Z6868 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3602,(R Z7569 u24 24),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,(R (R Z7790 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R (R Z5142 u29 29) u78 78) u93 93),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u102 Z1988 102),Z5856,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u102 Z2777 102),Z7137,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z300,Z4333,Z300,Z300⟩,⟨(R Z1301 u93 93),(R (R Z5263 u29 29) u93 93),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u43 Z2223 43),(R Z6278 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3018 43),(R Z7298 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z558 107),Z4666,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1530,(R (R Z5457 u29 29) u93 93),Z1530,Z1530⟩,⟨(R u45 Z2339 45),(R (R Z6626 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3375,(R Z7399 u24 24),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5005 u29 29) u93 93),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1754 u38 38),Z5700,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2602 113),(R (R Z6920 u16 16) u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3654,(R (R Z7604 u64 64) u128 128),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4114,(R (R Z7845 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1126,(R Z5173 u78 78),Z1126,Z1126⟩,⟨Z2032,Z6020,Z2032,Z2032⟩,⟨Z2818,(R Z7185 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R u8 Z357 8),Z4464,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1319,Z5297,Z1319,Z1319⟩,⟨(R u107 Z2240 107),(R (R Z6348 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3105,(R Z7321 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R Z616 u92 92),(R Z4916 u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1563,Z5596,Z1563,Z1563⟩,⟨(R Z2456 u64 64),(R Z6736 u24 24),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3455,(R Z7442 u122 122),Z3455,Z3455⟩⟩,⟨⟨Z931,Z5038,Z931,Z931⟩,⟨(R u107 Z1819 107),(R (R Z5732 u29 29) u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2652 u60 60),(R (R Z6945 u64 64) u128 128),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3722,(R (R (R (R Z7651 u24 24) u64 64) u92 92) u128 128),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z176,(R Z4176 u78 78),Z176,Z176⟩,⟨Z1144,Z5203,Z1144,Z1144⟩,⟨(R u8 Z2068 8),(R Z6108 u16 16),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7227 u24 24),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z471,(R (R Z4516 u29 29) u93 93),Z471,Z471⟩,⟨(R (R Z1357 u92 92) u122 122),(R (R Z5363 u29 29) u93 93),(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z6448 u64 64) u128 128),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3193,(R (R Z7343 u16 16) u92 92),Z3193,Z3193⟩⟩,⟨⟨(R Z697 u16 16),Z4936,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u23 Z1592 23),Z5621,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2506 113),Z6798,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3500,(R (R Z7485 u64 64) u128 128),Z3500,Z3500⟩⟩,⟨⟨Z989,(R Z5066 u78 78),Z989,Z989⟩,⟨Z1866,Z5757,Z1866,Z1866⟩,⟨(R u49 Z2682 49),(R Z6979 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3793,(R (R (R Z7686 u24 24) u64 64) u128 128),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R (R (R (R Z7768 u64 64) u92 92) u122 122) u128 128),(R u65 Z26 65)⟩,⟨Z1031,(R Z5125 u78 78),Z1031,Z1031⟩,⟨(R u109 Z1930 109),Z5806,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2762,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z233 65),Z4240,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1249 u87 87),Z5246,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2177,(R Z6240 u16 16),Z2177,Z2177⟩,⟨Z2952,(R Z7263 u122 122),Z2952,Z2952⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4551 u29 29) u93 93),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1415,Z5417,Z1415,Z1415⟩,⟨(R u109 Z2323 109),(R Z6554 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3261 u128 128),(R Z7373 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z822,Z4986,Z822,Z822⟩,⟨Z1659,Z5666,Z1659,Z1659⟩,⟨(R u49 Z2531 49),(R (R (R Z6883 u64 64) u122 122) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3616,(R (R Z7576 u24 24) u122 122),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4052 u78 78),Z7797,(R u65 Z62 65)⟩,⟨Z1102,(R (R (R Z5147 u29 29) u78 78) u93 93),Z1102,Z1102⟩,⟨(R u102 Z1992 102),Z5956,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨Z2782,(R (R Z7169 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z4425 u29 29) u93 93),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1306 u93 93),Z5268,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2227 107),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7307 u16 16),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z579,Z4704,Z579,Z579⟩,⟨Z1534,(R (R Z5462 u29 29) u93 93),Z1534,Z1534⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6674,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3394,Z7415,Z3394,Z3394⟩⟩,⟨⟨Z894,(R (R Z5010 u29 29) u93 93),Z894,Z894⟩,⟨(R u102 Z1769 102),(R (R Z5710 u29 29) u93 93),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2613 113),(R Z6925 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3683,(R (R Z7622 u64 64) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4140 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1130,(R Z5179 u78 78),Z1130,Z1130⟩,⟨Z2044,Z6048,Z2044,Z2044⟩,⟨Z2834,Z7191,Z2834,Z2834⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4472 u29 29) u93 93),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1323,Z5306,Z1323,Z1323⟩,⟨(R u43 Z2244 43),Z6372,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3134 109),(R Z7327 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u45 Z625 45),Z4921,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R Z1570 u78 78) u93 93),(R (R Z5601 u29 29) u93 93),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6763 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3462,(R (R Z7451 u92 92) u122 122),Z3462,Z3462⟩⟩,⟨⟨Z936,Z5046,Z936,Z936⟩,⟨Z1837,(R (R Z5737 u29 29) u93 93),Z1837,Z1837⟩,⟨(R u124 Z2662 124),(R Z6961 u92 92),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3759,(R Z7657 u24 24),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z187,Z4202,Z187,Z187⟩,⟨(R u23 Z1159 23),Z5210,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u102 Z2078 102),(R Z6124 u24 24),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2869,(R Z7234 u24 24),Z2869,Z2869⟩⟩,⟨⟨Z483,(R (R Z4529 u29 29) u93 93),Z483,Z483⟩,⟨Z1365,(R (R Z5368 u29 29) u93 93),Z1365,Z1365⟩,⟨(R u45 Z2300 45),(R Z6458 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3207 u122 122) u128 128),(R (R Z7351 u16 16) u122 122),(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4943,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1617,Z5638,Z1617,Z1617⟩,⟨(R u113 Z2511 113),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3517,(R Z7503 u24 24),Z3517,Z3517⟩⟩,⟨⟨Z997,(R Z5071 u78 78),Z997,Z997⟩,⟨Z1876,Z5769,Z1876,Z1876⟩,⟨(R u113 Z2712 113),(R Z6993 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3800,(R (R (R Z7696 u64 64) u92 92) u128 128),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3817,(R (R (R Z7732 u64 64) u122 122) u128 128),(R u1 Z5 1)⟩,⟨Z1005,(R Z5079 u78 78),Z1005,Z1005⟩,⟨Z1884,Z5777,Z1884,Z1884⟩,⟨(R u113 Z2720 113),(R (R Z7008 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z192 u72 72),Z4208,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u23 Z1164 23),Z5220,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u102 Z2087 102),Z6160,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2878,Z7240,Z2878,Z2878⟩⟩,⟨⟨Z500,(R (R Z4536 u29 29) u93 93),Z500,Z500⟩,⟨Z1385,Z5377,Z1385,Z1385⟩,⟨(R u45 Z2311 45),(R Z6468 u24 24),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3232 u64 64),(R (R Z7357 u16 16) u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z756,(R (R Z4955 u29 29) u93 93),Z756,Z756⟩,⟨(R Z1623 u87 87),Z5649,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2517 113),Z6849,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3575,(R Z7523 u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,Z7777,(R u65 Z31 65)⟩,⟨(R Z1041 u92 92),(R Z5131 u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u102 Z1979 102),Z5841,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u102 Z2770 102),(R Z7111 u24 24),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u8 Z249 8),Z4250,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1254,Z5253,Z1254,Z1254⟩,⟨(R Z2205 u122 122),(R (R Z6254 u16 16) u92 92),(R Z2205 u122 122),(R Z2205 u122 122)⟩,⟨Z2966,(R (R Z7291 u64 64) u128 128),Z2966,Z2966⟩⟩,⟨⟨(R u107 Z545 107),Z4572,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1424,Z5442,Z1424,Z1424⟩,⟨(R u109 Z2328 109),Z6588,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3327,(R (R (R Z7387 u16 16) u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R Z828 u72 72),Z4992,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5678,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2554 113),Z6906,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3632,(R Z7589 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4078 u29 29) u93 93),(R (R Z7811 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1113,(R Z5153 u78 78),Z1113,Z1113⟩,⟨Z2017,(R Z5982 u24 24),Z2017,Z2017⟩,⟨(R u23 Z2797 23),(R Z7175 u16 16),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4448,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1311,Z5275,Z1311,Z1311⟩,⟨(R u107 Z2233 107),(R Z6312 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3045 107),(R Z7312 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4905 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1539,Z5494,Z1539,Z1539⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6700 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3433,(R Z7425 u24 24),Z3433,Z3433⟩⟩,⟨⟨Z920,Z5019,Z920,Z920⟩,⟨Z1781,(R (R Z5716 u29 29) u93 93),Z1781,Z1781⟩,⟨Z2628,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2628,Z2628⟩,⟨Z3708,(R Z7634 u24 24),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),(R (R (R Z4147 u29 29) u78 78) u93 93),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1135,(R Z5188 u78 78),Z1135,Z1135⟩,⟨Z2055,Z6070,Z2055,Z2055⟩,⟨(R Z2839 u87 87),(R Z7205 u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u1 Z414 1),Z4506,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1338,(R (R Z5341 u29 29) u93 93),Z1338,Z1338⟩,⟨(R u107 Z2269 107),(R Z6412 u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3153 u93 93),(R (R (R Z7333 u16 16) u24 24) u92 92),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z677,Z4927,Z677,Z677⟩,⟨Z1579,(R (R Z5607 u29 29) u93 93),Z1579,Z1579⟩,⟨(R Z2484 u128 128),(R Z6768 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3488,Z7457,Z3488,Z3488⟩⟩,⟨⟨Z971,Z5053,Z971,Z971⟩,⟨Z1856,(R (R Z5743 u29 29) u93 93),Z1856,Z1856⟩,⟨(R u124 Z2668 124),(R (R Z6970 u64 64) u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3764,(R (R (R Z7666 u24 24) u64 64) u128 128),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R (R (R Z7740 u64 64) u92 92) u128 128),(R u65 Z19 65)⟩,⟨Z1018,(R Z5087 u78 78),Z1018,Z1018⟩,⟨Z1888,Z5782,Z1888,Z1888⟩,⟨Z2734,(R (R Z7030 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4212 u29 29) u93 93),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1168 23),Z5237,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6188 u24 24),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2887 u128 128),(R Z7249 u92 92),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4540 u29 29) u93 93),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1407 u92 92),Z5388,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2315 109),(R Z6484 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3237,(R Z7363 u16 16),Z3237,Z3237⟩⟩,⟨⟨Z773,Z4962,Z773,Z773⟩,⟨(R (R Z1646 u16 16) u24 24),(R (R Z5656 u29 29) u93 93),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u49 Z2523 49),Z6856,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3582,(R (R Z7545 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,Z7783,(R u1 Z37 1)⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R (R Z5138 u29 29) u78 78) u93 93),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u102 Z1984 102),Z5852,(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨(R u102 Z2774 102),(R (R (R Z7117 u24 24) u64 64) u128 128),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u102 Z283 102),Z4280,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1279 u29 29),(R (R Z5259 u29 29) u93 93),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u43 Z2214 43),(R Z6266 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2999,(R (R Z7295 u16 16) u24 24),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z554 107),Z4588,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1435 u60 60),Z5453,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u45 Z2333 45),(R (R Z6600 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3357,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5001,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5693,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2579 49),(R Z6917 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3639,Z7598,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4104,(R (R Z7829 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1123,(R Z5161 u78 78),Z1123,Z1123⟩,⟨Z2022,Z6012,Z2022,Z2022⟩,⟨(R u23 Z2807 23),(R Z7179 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4452,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1316,Z5283,Z1316,Z1316⟩,⟨(R u107 Z2237 107),Z6332,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 (R (R Z3102 u92 92) u122 122) 124),(R (R Z7318 u16 16) u122 122),(R u124 (R (R Z3102 u92 92) u122 122) 124),(R u124 (R (R Z3102 u92 92) u122 122) 124)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4911 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1556,Z5589,Z1556,Z1556⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6715 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3451,(R (R Z7432 u24 24) u122 122),Z3451,Z3451⟩⟩,⟨⟨Z926,Z5025,Z926,Z926⟩,⟨Z1807,(R (R Z5721 u29 29) u93 93),Z1807,Z1807⟩,⟨Z2647,Z6937,Z2647,Z2647⟩,⟨Z3715,(R (R Z7644 u24 24) u92 92),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z161,(R Z4166 u78 78),Z161,Z161⟩,⟨Z1140,Z5196,Z1140,Z1140⟩,⟨(R u8 Z2059 8),(R (R Z6098 u64 64) u128 128),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2852,(R Z7217 u92 92),Z2852,Z2852⟩⟩,⟨⟨Z455,(R (R Z4513 u29 29) u93 93),Z455,Z455⟩,⟨(R Z1354 u92 92),Z5358,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2273 107),Z6436,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3181 u64 64),(R (R Z7340 u16 16) u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4932,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u23 Z1589 23),Z5613,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u49 Z2496 49),(R Z6774 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3495,Z7465,Z3495,Z3495⟩⟩,⟨⟨(R Z985 u87 87),(R Z5061 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1861,(R (R Z5749 u29 29) u93 93),Z1861,Z1861⟩,⟨Z2673,(R Z6975 u24 24),Z2673,Z2673⟩,⟨Z3773,(R Z7682 u24 24),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3847,(R (R Z7764 u92 92) u122 122),(R u65 Z23 65)⟩,⟨Z1025,(R Z5115 u78 78),Z1025,Z1025⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5800,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2756,(R (R Z7056 u16 16) u24 24),Z2756,Z2756⟩⟩,⟨⟨(R u65 Z227 65),Z4234,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1242,Z5242,Z1242,Z1242⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6234 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2934 113),Z7257,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4548 u29 29) u93 93),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1411 u92 92),Z5411,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2320 109),Z6498,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3255,(R Z7367 u16 16),Z3255,Z3255⟩⟩,⟨⟨Z809,Z4982,Z809,Z809⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R Z5661 u29 29) u93 93),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2528 49),(R (R Z6873 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3613,(R Z7570 u24 24),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,(R (R Z7793 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1095,(R (R (R Z5143 u29 29) u78 78) u93 93),Z1095,Z1095⟩,⟨(R u102 Z1989 102),Z5865,(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨Z2778,(R (R Z7144 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u23 (R u8 Z303 8) 23),Z4366,(R u23 (R u8 Z303 8) 23),(R u23 (R u8 Z303 8) 23)⟩,⟨(R Z1302 u93 93),(R (R Z5264 u29 29) u93 93),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u43 Z2224 43),(R Z6280 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7303 u16 16),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z559,Z4676,Z559,Z559⟩,⟨Z1531,(R (R Z5458 u29 29) u93 93),Z1531,Z1531⟩,⟨(R u109 Z2356 109),(R (R Z6628 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3378,Z7403,Z3378,Z3378⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5006 u29 29) u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1755,Z5701,Z1755,Z1755⟩,⟨(R u113 Z2603 113),(R Z6921 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3656,Z7608,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4116,(R (R (R Z7852 u64 64) u122 122) u128 128),(R u65 Z118 65)⟩,⟨Z1127,(R Z5174 u78 78),Z1127,Z1127⟩,⟨Z2035,(R (R Z6026 u64 64) u128 128),Z2035,Z2035⟩,⟨Z2821,(R (R Z7186 u16 16) u122 122),Z2821,Z2821⟩⟩,⟨⟨(R u8 Z360 8),Z4466,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1320,Z5298,Z1320,Z1320⟩,⟨(R u107 Z2241 107),Z6352,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3108 45),(R (R Z7322 u16 16) u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4917 u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R Z1566 u78 78) u93 93),Z5597,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R Z2457 u16 16),(R Z6748 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3456,(R (R Z7443 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨Z932,Z5040,Z932,Z932⟩,⟨(R u107 Z1827 107),(R (R Z5733 u29 29) u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2653 u60 60),(R Z6947 u24 24),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3733,(R Z7652 u24 24),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z177,(R Z4184 u78 78),Z177,Z177⟩,⟨Z1145,Z5204,Z1145,Z1145⟩,⟨(R u8 Z2069 8),Z6112,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7228 u24 24) u92 92),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z472,(R (R Z4520 u29 29) u93 93),Z472,Z472⟩,⟨(R (R Z1359 u92 92) u122 122),(R (R Z5364 u29 29) u93 93),(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,⟨(R u107 Z2277 107),(R Z6450 u24 24),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3204,(R Z7344 u16 16),Z3204,Z3204⟩⟩,⟨⟨Z724,Z4939,Z724,Z724⟩,⟨Z1604,Z5623,Z1604,Z1604⟩,⟨(R u113 Z2507 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3503,(R (R (R Z7488 u64 64) u122 122) u128 128),Z3503,Z3503⟩⟩,⟨⟨Z991,(R Z5067 u78 78),Z991,Z991⟩,⟨Z1869,Z5759,Z1869,Z1869⟩,⟨(R u49 Z2688 49),(R (R Z6980 u24 24) u122 122),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3794,(R (R (R (R Z7687 u24 24) u64 64) u122 122) u128 128),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,Z7772,(R u65 Z27 65)⟩,⟨Z1034,(R Z5126 u78 78),Z1034,Z1034⟩,⟨(R u109 Z1931 109),Z5810,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u102 Z2763 102),Z7074,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u65 Z237 65),Z4245,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1250 u72 72) u87 87),(R (R Z5247 u29 29) u93 93),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2178,(R Z6244 u16 16),Z2178,Z2178⟩,⟨Z2953,(R (R Z7264 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4552 u29 29) u93 93),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1416,Z5431,Z1416,Z1416⟩,⟨(R u109 Z2324 109),(R Z6556 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3262 u128 128),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4987,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1665,Z5667,Z1665,Z1665⟩,⟨(R u49 Z2532 49),(R Z6885 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3617,(R (R (R Z7577 u24 24) u64 64) u128 128),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4070,Z7798,(R u65 Z63 65)⟩,⟨Z1103,(R Z5148 u78 78),Z1103,Z1103⟩,⟨(R u102 Z1993 102),Z5960,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨Z2787,(R (R Z7171 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),(R (R Z4426 u29 29) u93 93),(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨Z1307,Z5270,Z1307,Z1307⟩,⟨(R u107 Z2228 107),Z6296,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3037 107),(R (R Z7308 u16 16) u24 24),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z586 u16 16),Z4706,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1535,(R (R Z5463 u29 29) u93 93),Z1535,Z1535⟩,⟨(R u109 Z2361 109),Z6676,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3395,Z7419,Z3395,Z3395⟩⟩,⟨⟨Z904,(R (R Z5011 u29 29) u93 93),Z904,Z904⟩,⟨(R u102 Z1770 102),(R (R Z5711 u29 29) u93 93),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2614 113),(R Z6927 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3684,(R (R Z7626 u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4142 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1131,(R Z5182 u78 78),Z1131,Z1131⟩,⟨Z2046,Z6052,Z2046,Z2046⟩,⟨(R Z2835 u87 87),(R Z7192 u92 92),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z4476,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1324,Z5308,Z1324,Z1324⟩,⟨(R u43 Z2246 43),Z6384,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3137 109),(R Z7328 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u45 Z627 45),Z4922,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1571 u78 78),(R (R Z5602 u29 29) u93 93),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨Z2476,(R Z6764 u16 16),Z2476,Z2476⟩,⟨Z3463,(R (R (R Z7452 u64 64) u92 92) u128 128),Z3463,Z3463⟩⟩,⟨⟨(R u23 Z941 23),Z5047,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1841,(R (R Z5738 u29 29) u93 93),Z1841,Z1841⟩,⟨(R u124 Z2663 124),Z6962,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3760,(R (R Z7658 u24 24) u122 122),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4204,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u23 Z1160 23),(R (R Z5211 u29 29) u93 93),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2080,(R Z6132 u92 92),Z2080,Z2080⟩,⟨Z2870,(R Z7235 u24 24),Z2870,Z2870⟩⟩,⟨⟨Z488,(R (R Z4530 u29 29) u93 93),Z488,Z488⟩,⟨Z1371,(R (R Z5369 u29 29) u93 93),Z1371,Z1371⟩,⟨(R u45 Z2301 45),(R Z6460 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3208 u128 128),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z749 u16 16),Z4947,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1619 u87 87) u93 93),Z5641,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2512 113),Z6831,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3536,(R Z7504 u24 24),Z3536,Z3536⟩⟩,⟨⟨Z998,(R Z5072 u78 78),Z998,Z998⟩,⟨Z1877,Z5770,Z1877,Z1877⟩,⟨(R u113 Z2713 113),(R Z6997 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3810,Z7697,Z3810,Z3810⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R Z7733 u92 92),(R u1 Z9 1)⟩,⟨Z1009,(R Z5083 u78 78),Z1009,Z1009⟩,⟨Z1885,Z5778,Z1885,Z1885⟩,⟨(R u113 Z2725 113),Z7012,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z4209 u29 29) u93 93),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u23 Z1165 23),Z5221,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u102 Z2089 102),(R (R Z6168 u64 64) u128 128),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2879,Z7244,Z2879,Z2879⟩⟩,⟨⟨Z501,(R (R Z4537 u29 29) u93 93),Z501,Z501⟩,⟨Z1397,Z5378,Z1397,Z1397⟩,⟨(R u45 Z2312 45),(R Z6470 u24 24),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3234 u64 64),(R (R (R Z7360 u16 16) u92 92) u122 122),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z758,Z4959,Z758,Z758⟩,⟨(R (R Z1624 u87 87) u93 93),Z5652,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2518 113),Z6850,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3578,(R (R (R Z7530 u64 64) u92 92) u128 128),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,Z7778,(R u65 Z32 65)⟩,⟨Z1042,(R Z5133 u78 78),Z1042,Z1042⟩,⟨(R u102 Z1980 102),Z5842,(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨Z2771,(R Z7112 u24 24),Z2771,Z2771⟩⟩,⟨⟨(R u8 Z258 8),Z4252,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R Z1275 u29 29),Z5256,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R Z2206 u122 122),(R (R Z6256 u16 16) u92 92),(R Z2206 u122 122),(R Z2206 u122 122)⟩,⟨(R Z2968 u60 60),(R (R (R Z7292 u64 64) u122 122) u128 128),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u107 Z547 107),Z4576,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1425,(R (R Z5443 u29 29) u93 93),Z1425,Z1425⟩,⟨Z2329,Z6592,Z2329,Z2329⟩,⟨Z3328,(R (R Z7390 u16 16) u122 122),Z3328,Z3328⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4993,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R (R Z1677 u92 92) u128 128),Z5687,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2555 113),(R Z6907 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3633,(R (R Z7595 u92 92) u122 122),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4079 u29 29) u93 93),(R (R Z7814 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1114,(R Z5155 u78 78),Z1114,Z1114⟩,⟨Z2018,(R Z5984 u24 24),Z2018,Z2018⟩,⟨(R u23 Z2802 23),(R (R Z7176 u16 16) u24 24),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R Z348 u72 72),Z4449,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1312,Z5276,Z1312,Z1312⟩,⟨(R u107 Z2234 107),Z6314,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u124 (R Z3099 u122 122) 124) u128 128),(R Z7314 u16 16),(R (R u124 (R Z3099 u122 122) 124) u128 128),(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩⟩,⟨⟨Z592,(R Z4908 u78 78),Z592,Z592⟩,⟨(R Z1540 u29 29),Z5499,(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6708 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3434,(R Z7426 u24 24),Z3434,Z3434⟩⟩,⟨⟨Z922,Z5020,Z922,Z922⟩,⟨Z1784,(R (R Z5718 u29 29) u93 93),Z1784,Z1784⟩,⟨Z2635,Z6933,Z2635,Z2635⟩,⟨Z3710,(R Z7635 u24 24),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R (R Z4148 u29 29) u78 78) u93 93),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1136,(R Z5189 u78 78),Z1136,Z1136⟩,⟨(R u8 Z2056 8),Z6072,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2840,Z7207,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z434 65),Z4508,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1339,Z5347,Z1339,Z1339⟩,⟨(R u107 Z2270 107),Z6416,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3158,(R (R Z7334 u16 16) u24 24),Z3158,Z3158⟩⟩,⟨⟨Z688,Z4928,Z688,Z688⟩,⟨(R u23 Z1580 23),Z5610,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R Z2485 u128 128),(R (R Z6769 u16 16) u92 92),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3489,(R Z7459 u122 122),Z3489,Z3489⟩⟩,⟨⟨Z982,Z5056,Z982,Z982⟩,⟨Z1858,(R (R Z5745 u29 29) u93 93),Z1858,Z1858⟩,⟨(R u124 Z2669 124),(R (R Z6972 u24 24) u92 92),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3765,(R Z7669 u24 24),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R Z7744 u92 92),(R u65 Z20 65)⟩,⟨Z1019,(R (R (R Z5091 u29 29) u78 78) u93 93),Z1019,Z1019⟩,⟨Z1889,Z5784,Z1889,Z1889⟩,⟨Z2736,(R (R Z7033 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R u65 Z221 65),Z4214,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u23 Z1173 23) u24 24),Z5238,(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6198,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2888 u128 128),(R Z7253 u92 92),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4545 u29 29) u93 93),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1408 u92 92),Z5404,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2316 109),(R (R Z6486 u24 24) u122 122),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3248,(R Z7364 u16 16),Z3248,Z3248⟩⟩,⟨⟨Z774,Z4965,Z774,Z774⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5657 u29 29) u93 93),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),Z6858,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3585,(R (R Z7563 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R (R Z7786 u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R Z1091 u87 87),(R (R (R Z5139 u29 29) u78 78) u93 93),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u102 Z1985 102),Z5853,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2775,Z7120,Z2775,Z2775⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4326 u29 29) u93 93),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1283,(R (R Z5261 u29 29) u93 93),Z1283,Z1283⟩,⟨(R u43 Z2221 43),(R Z6270 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3011 43),(R Z7296 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u107 Z556 107),Z4606,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1437 u60 60),(R (R Z5454 u29 29) u93 93),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2335 45),Z6606,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3359,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5002 u29 29) u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5696,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2591 49),(R Z6918 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3641,Z7599,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4105,(R (R Z7831 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1124,(R Z5163 u78 78),Z1124,Z1124⟩,⟨Z2028,Z6014,Z2028,Z2028⟩,⟨Z2815,(R Z7182 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R Z352 u87 87),Z4453,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1317,Z5284,Z1317,Z1317⟩,⟨(R u107 Z2238 107),Z6340,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R (R Z7319 u16 16) u64 64) u128 128),(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4912 u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1558,Z5592,Z1558,Z1558⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6719 u24 24),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3452,(R (R (R Z7433 u24 24) u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨Z927,Z5027,Z927,Z927⟩,⟨(R u107 Z1815 107),(R (R Z5723 u29 29) u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2650 u60 60),Z6938,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3716,(R (R Z7647 u24 24) u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z165,(R Z4168 u78 78),Z165,Z165⟩,⟨Z1142,(R (R Z5197 u29 29) u93 93),Z1142,Z1142⟩,⟨Z2066,(R (R Z6100 u64 64) u128 128),Z2066,Z2066⟩,⟨(R (R Z2862 u24 24) u64 64),Z7218,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z459,(R (R Z4514 u29 29) u93 93),Z459,Z459⟩,⟨(R (R Z1355 u92 92) u122 122),Z5361,(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6440,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R Z3182 u64 64),(R (R (R Z7341 u16 16) u24 24) u122 122),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z694 u16 16),Z4933,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u23 Z1590 23),Z5616,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u49 Z2499 49),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3496,(R (R Z7467 u64 64) u128 128),Z3496,Z3496⟩⟩,⟨⟨Z986,(R (R (R Z5062 u29 29) u78 78) u93 93),Z986,Z986⟩,⟨Z1862,(R (R Z5752 u29 29) u93 93),Z1862,Z1862⟩,⟨(R u124 Z2674 124),(R Z6976 u24 24),(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3774,(R (R Z7683 u24 24) u122 122),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3848,(R (R (R Z7765 u64 64) u92 92) u128 128),(R u65 Z24 65)⟩,⟨Z1027,(R (R (R Z5116 u29 29) u78 78) u93 93),Z1027,Z1027⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5801,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R Z2757 u38 38),(R Z7059 u16 16),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u65 Z231 65),Z4236,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1245,Z5243,Z1245,Z1245⟩,⟨Z2155,(R Z6236 u16 16),Z2155,Z2155⟩,⟨(R u113 Z2937 113),Z7260,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z512,(R (R Z4549 u29 29) u93 93),Z512,Z512⟩,⟨Z1412,Z5413,Z1412,Z1412⟩,⟨(R u109 Z2321 109),(R Z6540 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3258 u128 128),(R (R Z7368 u16 16) u122 122),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z810,Z4984,Z810,Z810⟩,⟨Z1653,(R (R Z5662 u29 29) u93 93),Z1653,Z1653⟩,⟨(R u49 Z2529 49),(R (R Z6880 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3614,(R Z7571 u24 24),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R (R Z7795 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1100,(R (R (R Z5144 u29 29) u78 78) u93 93),Z1100,Z1100⟩,⟨(R u102 Z1990 102),Z5868,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u102 Z2779 102),(R (R Z7151 u64 64) u128 128),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u23 (R u8 Z306 8) 23),Z4422,(R u23 (R u8 Z306 8) 23),(R u23 (R u8 Z306 8) 23)⟩,⟨Z1304,(R (R Z5266 u29 29) u93 93),Z1304,Z1304⟩,⟨(R u43 Z2225 43),(R Z6284 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7305 u16 16) u122 122),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z565,Z4680,Z565,Z565⟩,⟨Z1532,(R (R Z5459 u29 29) u93 93),Z1532,Z1532⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6638,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3392,(R Z7411 u24 24),Z3392,Z3392⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5007 u29 29) u93 93),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1756 u38 38),Z5707,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2604 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3660,(R (R Z7611 u64 64) u128 128),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4124 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1128,(R Z5176 u78 78),Z1128,Z1128⟩,⟨Z2041,Z6032,Z2041,Z2041⟩,⟨Z2827,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u8 Z366 8),Z4468,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1321,Z5301,Z1321,Z1321⟩,⟨Z2242,(R Z6356 u24 24),Z2242,Z2242⟩,⟨(R u45 Z3117 45),(R Z7323 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z618,(R Z4919 u78 78),Z618,Z618⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z5598 u29 29) u93 93),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6758,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3458,(R Z7444 u92 92),Z3458,Z3458⟩⟩,⟨⟨Z933,Z5042,Z933,Z933⟩,⟨(R u107 Z1828 107),(R (R Z5734 u29 29) u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2654 u60 60),(R (R Z6958 u64 64) u128 128),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3756,(R Z7653 u24 24),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z181,(R Z4188 u78 78),Z181,Z181⟩,⟨Z1146,Z5206,Z1146,Z1146⟩,⟨(R u102 Z2076 102),Z6116,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7229 u24 24),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z475,(R (R Z4526 u29 29) u93 93),Z475,Z475⟩,⟨Z1360,(R (R Z5366 u29 29) u93 93),Z1360,Z1360⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z6454 u24 24) u92 92),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R (R Z3205 u122 122) u128 128),(R Z7347 u16 16),(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4940,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1605,Z5633,Z1605,Z1605⟩,⟨(R u113 Z2508 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3506,(R (R Z7500 u64 64) u128 128),Z3506,Z3506⟩⟩,⟨⟨Z992,(R Z5068 u78 78),Z992,Z992⟩,⟨Z1873,Z5760,Z1873,Z1873⟩,⟨(R u49 Z2692 49),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3795,(R Z7693 u92 92),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,Z7773,(R u65 Z28 65)⟩,⟨(R Z1036 u92 92),(R (R (R Z5127 u29 29) u78 78) u93 93),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u102 Z1970 102),Z5812,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2764,Z7087,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z239 65),Z4246,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1251 u72 72) u87 87),Z5248,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R Z2202 u122 122),(R (R Z6246 u16 16) u24 24),(R Z2202 u122 122),(R Z2202 u122 122)⟩,⟨Z2963,(R (R Z7271 u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨(R u43 Z522 43),Z4556,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1418,(R (R Z5432 u29 29) u93 93),Z1418,Z1418⟩,⟨(R u109 Z2325 109),(R Z6560 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3263,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4989,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R Z1672 u92 92),Z5670,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2549 113),(R Z6889 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3618,(R Z7578 u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4074,(R (R Z7802 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1104,(R Z5150 u78 78),Z1104,Z1104⟩,⟨(R u102 Z1994 102),(R Z5966 u16 16),(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨Z2792,(R (R (R Z7172 u64 64) u122 122) u128 128),Z2792,Z2792⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z4427 u29 29) u93 93),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1308,Z5271,Z1308,Z1308⟩,⟨(R u107 Z2229 107),Z6300,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3041 107),(R Z7309 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z587 u16 16),Z4716,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1536,Z5479,Z1536,Z1536⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6680,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3399,(R (R Z7422 u64 64) u128 128),Z3399,Z3399⟩⟩,⟨⟨Z906,Z5012,Z906,Z906⟩,⟨Z1771,(R (R Z5712 u29 29) u93 93),Z1771,Z1771⟩,⟨(R u113 Z2616 113),(R Z6928 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3686,(R (R Z7629 u64 64) u128 128),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z139,(R Z4144 u78 78),Z139,Z139⟩,⟨Z1132,(R Z5183 u78 78),Z1132,Z1132⟩,⟨Z2048,(R Z6054 u24 24),Z2048,Z2048⟩,⟨(R Z2836 u87 87),Z7193,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z4478,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1325,Z5309,Z1325,Z1325⟩,⟨(R u43 Z2247 43),Z6392,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3139 109),(R (R Z7330 u16 16) u122 122),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u109 Z657 109),Z4924,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1572,(R (R Z5603 u29 29) u93 93),Z1572,Z1572⟩,⟨Z2479,(R Z6765 u16 16),Z2479,Z2479⟩,⟨Z3464,Z7453,Z3464,Z3464⟩⟩,⟨⟨(R u23 Z943 23),Z5049,(R u23 Z943 23),(R u23 Z943 23)⟩,⟨Z1849,(R (R Z5739 u29 29) u93 93),Z1849,Z1849⟩,⟨Z2664,Z6963,Z2664,Z2664⟩,⟨Z3761,(R (R (R Z7659 u24 24) u64 64) u128 128),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4205,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u23 Z1161 23),Z5213,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2081,Z6140,Z2081,Z2081⟩,⟨Z2872,(R (R Z7236 u24 24) u122 122),Z2872,Z2872⟩⟩,⟨⟨Z489,(R (R Z4531 u29 29) u93 93),Z489,Z489⟩,⟨Z1381,(R (R Z5371 u29 29) u93 93),Z1381,Z1381⟩,⟨(R u45 Z2306 45),(R Z6462 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3209 u122 122),(R (R Z7353 u16 16) u92 92),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z750,Z4948,Z750,Z750⟩,⟨(R (R Z1620 u87 87) u93 93),Z5645,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2513 113),(R (R Z6838 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3540,(R Z7507 u24 24),Z3540,Z3540⟩⟩,⟨⟨Z999,(R Z5075 u78 78),Z999,Z999⟩,⟨Z1879,Z5772,Z1879,Z1879⟩,⟨(R u113 Z2714 113),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3811,(R (R Z7704 u64 64) u128 128),Z3811,Z3811⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3826,(R Z7737 u92 92),(R u1 Z12 1)⟩,⟨(R Z1014 u24 24),(R Z5084 u78 78),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1886,Z5779,Z1886,Z1886⟩,⟨(R u113 Z2726 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z194,(R (R Z4210 u29 29) u93 93),Z194,Z194⟩,⟨(R u23 Z1166 23),Z5235,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2092,(R Z6170 u16 16),Z2092,Z2092⟩,⟨Z2882,(R Z7246 u122 122),Z2882,Z2882⟩⟩,⟨⟨Z505,(R (R Z4538 u29 29) u93 93),Z505,Z505⟩,⟨Z1398,Z5381,Z1398,Z1398⟩,⟨(R u109 Z2313 109),(R Z6476 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3235 u64 64),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z764,Z4960,Z764,Z764⟩,⟨Z1625,(R (R Z5653 u29 29) u93 93),Z1625,Z1625⟩,⟨(R u113 Z2520 113),Z6851,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3579,Z7531,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3877,(R (R Z7781 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R Z1067 u29 29),(R Z5136 u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u102 Z1981 102),Z5846,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u102 Z2772 102),(R Z7114 u24 24),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u8 Z261 8),(R (R Z4272 u29 29) u93 93),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1276 u29 29),Z5257,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u43 Z2212 43),(R Z6258 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2970 u60 60),(R Z7293 u16 16),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u107 Z548 107),Z4582,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1427,Z5445,Z1427,Z1427⟩,⟨(R u45 Z2330 45),(R Z6594 u122 122),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3337,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4997,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5688,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2558 113),(R Z6915 u122 122),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3635,(R (R (R Z7596 u64 64) u92 92) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4080 u29 29) u93 93),(R (R Z7816 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1115,(R Z5156 u78 78),Z1115,Z1115⟩,⟨Z2020,(R Z5992 u92 92),Z2020,Z2020⟩,⟨Z2804,(R Z7177 u16 16),Z2804,Z2804⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4450,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1314,Z5280,Z1314,Z1314⟩,⟨(R u107 Z2235 107),Z6316,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128),(R Z7315 u16 16),(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z602,(R Z4909 u78 78),Z602,Z602⟩,⟨(R Z1541 u29 29),Z5502,(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z6710 u64 64) u122 122) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3436,(R Z7429 u24 24),Z3436,Z3436⟩⟩,⟨⟨Z923,Z5022,Z923,Z923⟩,⟨(R u43 Z1789 43),(R (R Z5719 u29 29) u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2638,(R Z6934 u24 24),Z2638,Z2638⟩,⟨Z3712,(R (R Z7641 u24 24) u122 122),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4152 u78 78),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1137,(R Z5192 u78 78),Z1137,Z1137⟩,⟨Z2057,Z6084,Z2057,Z2057⟩,⟨Z2841,(R Z7215 u24 24),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z437 65),Z4510,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,Z5348,Z1341,Z1341⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6420,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3165,(R (R Z7338 u16 16) u24 24),Z3165,Z3165⟩⟩,⟨⟨Z691,Z4930,Z691,Z691⟩,⟨(R u23 Z1581 23),Z5611,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R Z2486 u128 128),(R Z6770 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3491,(R (R Z7460 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R Z983 u87 87),(R Z5057 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1859,(R (R Z5746 u29 29) u93 93),Z1859,Z1859⟩,⟨(R u124 Z2671 124),(R Z6973 u24 24),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3767,(R (R (R Z7672 u24 24) u64 64) u128 128),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R (R (R Z7747 u64 64) u92 92) u128 128),(R u65 Z21 65)⟩,⟨Z1021,(R Z5095 u78 78),Z1021,Z1021⟩,⟨Z1890,Z5785,Z1890,Z1890⟩,⟨Z2745,(R (R (R Z7036 u64 64) u122 122) u128 128),Z2745,Z2745⟩⟩,⟨⟨(R u65 Z225 65),Z4216,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1238,Z5240,Z1238,Z1238⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6218,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2892 u128 128),(R (R Z7255 u92 92) u122 122),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z509,(R (R Z4546 u29 29) u93 93),Z509,Z509⟩,⟨(R Z1409 u92 92),Z5408,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2317 109),(R (R (R Z6490 u24 24) u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3250,(R Z7365 u16 16),Z3250,Z3250⟩⟩,⟨⟨Z775,Z4979,Z775,Z775⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R Z5658 u29 29) u93 93),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2526 49),(R (R Z6862 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3598,(R (R Z7568 u24 24) u92 92),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R Z7789 u122 122),(R u1 Z39 1)⟩,⟨(R Z1093 u93 93),(R (R (R Z5141 u29 29) u78 78) u93 93),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u102 Z1987 102),Z5855,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨(R u102 Z2776 102),(R Z7129 u92 92),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4328 u29 29) u93 93),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1284,(R (R Z5262 u29 29) u93 93),Z1284,Z1284⟩,⟨(R u43 Z2222 43),(R Z6274 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3016 43),(R (R Z7297 u16 16) u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u107 Z557 107),Z4608,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1519,(R (R Z5455 u29 29) u93 93),Z1519,Z1519⟩,⟨(R u45 Z2336 45),Z6612,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3372,(R (R (R (R Z7397 u16 16) u64 64) u122 122) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5003 u29 29) u93 93),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1731,Z5697,Z1731,Z1731⟩,⟨Z2600,(R Z6919 u16 16),Z2600,Z2600⟩,⟨Z3651,Z7601,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4107,(R (R Z7839 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1125,(R Z5164 u78 78),Z1125,Z1125⟩,⟨Z2029,Z6016,Z2029,Z2029⟩,⟨Z2816,(R Z7183 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R u8 Z354 8),Z4455,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1318,Z5296,Z1318,Z1318⟩,⟨(R u107 Z2239 107),(R (R Z6346 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128),(R (R Z7320 u16 16) u24 24),(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4914 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1560,Z5593,Z1560,Z1560⟩,⟨Z2435,(R (R Z6730 u64 64) u128 128),Z2435,Z2435⟩,⟨Z3454,(R Z7434 u92 92),Z3454,Z3454⟩⟩,⟨⟨Z930,Z5028,Z930,Z930⟩,⟨(R u107 Z1818 107),(R (R Z5724 u29 29) u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2651,Z6942,Z2651,Z2651⟩,⟨Z3719,(R (R (R Z7650 u24 24) u92 92) u122 122),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z175,(R Z4172 u78 78),Z175,Z175⟩,⟨Z1143,Z5199,Z1143,Z1143⟩,⟨(R u8 Z2067 8),(R Z6106 u16 16),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2863 u24 24),(R Z7225 u122 122),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z470,(R (R Z4515 u29 29) u93 93),Z470,Z470⟩,⟨(R (R Z1356 u92 92) u122 122),Z5362,(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,⟨(R u107 Z2275 107),(R (R Z6446 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3183,(R (R (R (R Z7342 u16 16) u24 24) u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R Z695 u16 16),Z4935,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1591,Z5620,Z1591,Z1591⟩,⟨(R u49 Z2505 49),(R (R Z6792 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3498,(R (R Z7478 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R Z988 u87 87),(R Z5064 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1863,Z5756,Z1863,Z1863⟩,⟨Z2677,(R Z6978 u24 24),Z2677,Z2677⟩,⟨Z3789,(R (R (R Z7684 u24 24) u64 64) u128 128),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R (R (R Z7767 u64 64) u92 92) u128 128),(R u65 Z25 65)⟩,⟨Z1028,(R Z5117 u78 78),Z1028,Z1028⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5805,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R Z2759 u38 38),(R Z7064 u16 16),(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z4238,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1248 u72 72) u87 87),Z5245,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2175,(R Z6238 u16 16),Z2175,Z2175⟩,⟨(R Z2942 u122 122),Z7261,(R Z2942 u122 122),(R Z2942 u122 122)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4550 u29 29) u93 93),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1414,Z5414,Z1414,Z1414⟩,⟨(R u109 Z2322 109),(R Z6552 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3260 u128 128),(R (R (R Z7369 u16 16) u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z813,Z4985,Z813,Z813⟩,⟨Z1654,Z5665,Z1654,Z1654⟩,⟨(R u49 Z2530 49),(R (R Z6882 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3615,(R Z7574 u24 24),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R (R (R Z7796 u64 64) u122 122) u128 128),(R u1 Z45 1)⟩,⟨Z1101,(R (R (R Z5146 u29 29) u78 78) u93 93),Z1101,Z1101⟩,⟨(R u102 Z1991 102),Z5871,(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R u102 Z2780 102),Z7160,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u23 (R u8 Z308 8) 23),Z4424,(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,⟨(R Z1305 u93 93),(R (R Z5267 u29 29) u93 93),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u107 Z2226 107),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z573,Z4694,Z573,Z573⟩,⟨Z1533,(R (R Z5460 u29 29) u93 93),Z1533,Z1533⟩,⟨(R u109 Z2358 109),(R (R Z6650 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3393,Z7414,Z3393,Z3393⟩⟩,⟨⟨Z883,(R (R Z5008 u29 29) u93 93),Z883,Z883⟩,⟨(R u102 Z1768 102),(R (R Z5708 u29 29) u93 93),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2605 113),(R Z6923 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3680,(R (R Z7617 u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4128 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1129,(R Z5177 u78 78),Z1129,Z1129⟩,⟨Z2043,(R Z6038 u16 16),Z2043,Z2043⟩,⟨Z2830,(R Z7190 u24 24),Z2830,Z2830⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R (R Z4470 u29 29) u93 93),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1322,Z5305,Z1322,Z1322⟩,⟨(R u43 Z2243 43),(R Z6364 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3119 45),(R Z7325 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4920 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1569 u78 78) u93 93),(R (R Z5599 u29 29) u93 93),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6759,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3460,(R Z7445 u92 92),Z3460,Z3460⟩⟩,⟨⟨Z934,Z5045,Z934,Z934⟩,⟨Z1833,(R (R Z5736 u29 29) u93 93),Z1833,Z1833⟩,⟨(R u124 Z2659 124),(R Z6959 u24 24),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3758,(R Z7656 u24 24),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z183,Z4201,Z183,Z183⟩,⟨Z1147,Z5207,Z1147,Z1147⟩,⟨(R u102 Z2077 102),Z6120,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2867,(R Z7230 u24 24),Z2867,Z2867⟩⟩,⟨⟨Z478,(R (R Z4528 u29 29) u93 93),Z478,Z478⟩,⟨Z1362,(R (R Z5367 u29 29) u93 93),Z1362,Z1362⟩,⟨(R u45 Z2299 45),(R (R Z6456 u24 24) u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3206 u122 122) u128 128),(R Z7348 u16 16),(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4941 u29 29) u93 93),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1608,Z5636,Z1608,Z1608⟩,⟨(R u113 Z2509 113),(R Z6821 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3510,(R (R Z7502 u24 24) u92 92),Z3510,Z3510⟩⟩,⟨⟨Z993,(R Z5069 u78 78),Z993,Z993⟩,⟨Z1875,Z5768,Z1875,Z1875⟩,⟨(R u113 Z2708 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3799,(R (R Z7695 u92 92) u122 122),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3873,(R (R Z7775 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R Z1037 u92 92),(R Z5128 u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u102 Z1973 102),Z5813,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u102 Z2768 102),(R (R Z7094 u64 64) u128 128),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z244,Z4247,Z244,Z244⟩,⟨(R (R Z1252 u72 72) u87 87),Z5249,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2203,(R (R Z6248 u16 16) u24 24),Z2203,Z2203⟩,⟨Z2964,(R (R Z7282 u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨(R u43 Z531 43),Z4568,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1419,Z5436,Z1419,Z1419⟩,⟨(R u109 Z2326 109),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3317,(R Z7383 u16 16),Z3317,Z3317⟩⟩,⟨⟨(R Z826 u78 78),Z4990,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R Z1673 u92 92) u128 128),Z5671,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2551 113),(R Z6901 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3619,(R Z7586 u122 122),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4076,Z7803,(R u65 Z65 65)⟩,⟨Z1105,(R Z5151 u78 78),Z1105,Z1105⟩,⟨(R u102 Z1995 102),Z5972,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨Z2795,(R Z7173 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z341,(R (R Z4428 u29 29) u93 93),Z341,Z341⟩,⟨Z1309,Z5272,Z1309,Z1309⟩,⟨(R u107 Z2230 107),(R Z6302 u24 24),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3042 107),(R (R Z7310 u16 16) u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z588 u16 16),Z4732,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1537,Z5480,Z1537,Z1537⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6692,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3417,(R Z7423 u24 24),Z3417,Z3417⟩⟩,⟨⟨Z907,Z5015,Z907,Z907⟩,⟨(R u102 Z1774 102),(R (R Z5713 u29 29) u93 93),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2617 113),(R Z6929 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3688,(R (R (R Z7632 u64 64) u122 122) u128 128),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4145 u29 29) u78 78) u93 93),Z141,Z141⟩,⟨Z1133,(R Z5185 u78 78),Z1133,Z1133⟩,⟨Z2049,(R Z6056 u24 24),Z2049,Z2049⟩,⟨(R Z2837 u87 87),(R Z7200 u122 122),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z4492,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1326,Z5312,Z1326,Z1326⟩,⟨(R u43 Z2249 43),(R (R Z6400 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3143 109),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u109 Z659 109),Z4925,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u23 Z1577 23),(R (R Z5604 u29 29) u93 93),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R Z2482 u128 128),(R Z6766 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3465,Z7454,Z3465,Z3465⟩⟩,⟨⟨Z960,Z5050,Z960,Z960⟩,⟨Z1850,(R (R Z5741 u29 29) u93 93),Z1850,Z1850⟩,⟨(R u124 Z2665 124),Z6964,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3762,(R Z7663 u24 24),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4206,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u23 Z1162 23),Z5215,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2083,Z6152,Z2083,Z2083⟩,⟨Z2873,(R (R (R Z7237 u24 24) u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨Z495,(R (R Z4532 u29 29) u93 93),Z495,Z495⟩,⟨Z1382,(R (R Z5372 u29 29) u93 93),Z1382,Z1382⟩,⟨(R u45 Z2309 45),(R Z6464 u24 24),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3210 u122 122) u128 128),(R (R Z7354 u16 16) u92 92),(R (R Z3210 u122 122) u128 128),(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨Z752,Z4953,Z752,Z752⟩,⟨(R Z1621 u93 93),Z5646,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2515 113),(R Z6840 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3553,(R Z7508 u24 24),Z3553,Z3553⟩⟩,⟨⟨Z1003,(R Z5076 u78 78),Z1003,Z1003⟩,⟨Z1880,Z5773,Z1880,Z1880⟩,⟨(R u113 Z2718 113),Z7001,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3813,(R (R Z7711 u64 64) u128 128),Z3813,Z3813⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34939 ok34939)
