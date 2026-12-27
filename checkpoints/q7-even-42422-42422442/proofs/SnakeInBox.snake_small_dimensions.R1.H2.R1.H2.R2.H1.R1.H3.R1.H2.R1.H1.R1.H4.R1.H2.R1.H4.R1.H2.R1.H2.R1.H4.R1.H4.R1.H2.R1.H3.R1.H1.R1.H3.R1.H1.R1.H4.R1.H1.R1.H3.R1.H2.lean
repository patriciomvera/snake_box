import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s27068 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008911880453079184) (lf 864777994168942620) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13893181639) (lf 10738532360) (lf 13893181639) (lf 13893181639)) (node (lf 7315742795) (lf 127555295051826) (lf 7315742795) (lf 7315742795))) (node (node (lf 900803498022609028) (lf 131952334995484) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 103915728511141) (lf 116558836432926) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396716473473078722576) (lf 129751768203276) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 132507192074449)) (node (node (lf 97316511015049) (lf 1135030264486920288) (lf 97316511015049) (lf 97316511015049)) (node (lf 1482805) (lf 9298086853637220974644) (lf 1482805) (lf 1482805)) (node (lf 6510288969) (lf 1062946279820984368) (lf 6510288969) (lf 6510288969)) (lf 135255501242552)) (node (node (lf 10330573028832560988180) (lf 131951059927056) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1126004372394033306) (lf 1044957718224109576) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 8302034753247350751392) (lf 846773498109362214) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3375389))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 1026919682631049378) (lf 1144013269854748700) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 114912455614601) (lf 6789194527430081380360) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104396091627) (lf 936856487249707076) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9887580933094851559428) (lf 105564660326464) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11879669927) (lf 900818893063913524) (lf 11879669927) (lf 11879669927)) (node (lf 1080987069898621072) (lf 7674584206371291693076) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 16846332147)) (node (node (lf 7674638247921714299016) (lf 83572547584016) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 134702322573477) (lf 123158187999296) (lf 134702322573477) (lf 134702322573477)) (node (lf 761883) (lf 1044949473497514064) (lf 761883) (lf 761883)) (lf 68727732084845)) (node (node (lf 119309428072601) (lf 1134990677302804504) (lf 119309428072601) (lf 119309428072601)) (node (lf 8523341855) (lf 1004403882979688484) (lf 8523341855) (lf 8523341855)) (node (lf 1925315) (lf 127554489745446) (lf 1925315) (lf 1925315)) (lf 3211569))) (node (node (node (lf 11074183301) (lf 734173610343907344) (lf 11074183301) (lf 11074183301)) (node (lf 7046897703) (lf 1008919572671741980) (lf 7046897703) (lf 7046897703)) (node (lf 1663051) (lf 8560226073697495678984) (lf 1663051) (lf 1663051)) (node (lf 69826438324303) (lf 130854635290686) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9961593089371192508422) (lf 1135006070465912884) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12819161231) (lf 13825835086) (lf 12819161231) (lf 12819161231)) (node (lf 9003002018649834406084) (lf 8707664924895688933396) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 139104664576213)) (node (node (lf 46731190542357) (lf 86871082516496) (lf 46731190542357) (lf 46731190542357)) (node (lf 7986470969) (lf 113263120072776) (lf 7986470969) (lf 7986470969)) (node (lf 1728667) (lf 8781397866791225835556) (lf 1728667) (lf 1728667)) (lf 14093884496544365527102)) (node (node (lf 1269899) (lf 927836091439497240) (lf 1269899) (lf 1269899)) (node (lf 175926223028272) (lf 1098994319904112696) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638241477) (lf 7674647272159237783600) (lf 15638241477) (lf 15638241477)) (lf 3227973))) (node (node (node (lf 1677795335) (lf 1135014318682636312) (lf 1677795335) (lf 1677795335)) (node (lf 1342130965958639626) (lf 1080958479173025822) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8781650092566125297862) (lf 10738565132) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911055) (lf 134156257230956) (lf 16040911055) (lf 16040911055))) (node (node (lf 26939175854093) (lf 13423370312) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879686289) (lf 1135039059036438640) (lf 11879686289) (lf 11879686289)) (node (lf 2023641) (lf 129752305074196) (lf 2023641) (lf 2023641)) (lf 2023667)) (node (node (lf 7822230218758660702340) (lf 7600869285471334072336) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115288703129) (lf 138554572243056) (lf 106115288703129) (lf 106115288703129)) (node (lf 778319) (lf 8707691955289546227748) (lf 778319) (lf 778319)) (lf 3178765)) (node (node (lf 8191210140627843104910) (lf 9298023787849274884120) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630403) (lf 76974940848136) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 8781695110963702595632) (lf 16040911047) (lf 16040911047)) (lf 3490133)))) (node (node (node (node (lf 1335429) (lf 3228009) (lf 1335429) (lf 1335429)) (node (lf 352291) (lf 1134993975837704220) (lf 352291) (lf 352291)) (node (lf 13893165191) (lf 8560027915313891016712) (lf 13893165191) (lf 13893165191)) (node (lf 16040960235) (lf 1098981675520393272) (lf 16040960235) (lf 16040960235))) (node (node (lf 9597722763) (lf 139648916504604) (lf 9597722763) (lf 9597722763)) (node (lf 130304812916909) (lf 139648580960286) (lf 130304812916909) (lf 130304812916909)) (node (lf 132506252353743) (lf 936836692953399310) (lf 132506252353743) (lf 132506252353743)) (lf 132507057856689)) (node (node (lf 114910844559503) (lf 1135039058432458864) (lf 114910844559503) (lf 114910844559503)) (node (lf 29140480991253) (lf 9371954894725486215220) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564368585) (lf 11946688562) (lf 14564368585) (lf 14564368585)) (lf 8523833459)) (node (node (lf 84122774184073) (lf 9298167898639304491024) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058221) (lf 14966489108) (lf 12685058221) (lf 12685058221)) (node (lf 876645) (lf 8560090982201348735014) (lf 876645) (lf 876645)) (lf 3359007))) (node (node (node (lf 1409392645) (lf 3391869) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 1008911876090232860) (lf 1368103) (lf 1368103)) (node (lf 128107668906181) (lf 8560090965708674318344) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057823917) (lf 1062963873886077008) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1206980094371930116) (lf 116559776604244) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 12819243175) (lf 1008905284121002036) (lf 12819243175) (lf 12819243175)) (node (lf 1728707) (lf 6567806583544469602324) (lf 1728707) (lf 1728707)) (lf 9224480056519836713138)) (node (node (lf 1204243) (lf 9371630615761105649680) (lf 1204243) (lf 1204243)) (node (lf 134702591025317) (lf 8265069192104676802624) (lf 134702591025317) (lf 134702591025317)) (node (lf 614427) (lf 1071984265401319528) (lf 614427) (lf 614427)) (lf 1711436586065690716)) (node (node (lf 7969822190145161576596) (lf 7084261376612771282968) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12953575583) (lf 14966620196) (lf 12953575583) (lf 12953575583)) (node (lf 1597603) (lf 96768432144426) (lf 1597603) (lf 1597603)) (lf 3391797))) (node (node (node (lf 1006706695) (lf 864780748316999696) (lf 1006706695) (lf 1006706695)) (node (lf 7046832165) (lf 1080987063388209180) (lf 7046832165) (lf 7046832165)) (node (lf 1695823) (lf 127552476479496) (lf 1695823) (lf 1695823)) (node (lf 13503584176538450182222) (lf 8707908152260916215888) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 9731956871) (lf 12885450816) (lf 9731956871) (lf 9731956871)) (node (lf 855780697633505422) (lf 16912842876) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 9003002017000365523092) (lf 7010591491709087449108) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980549813)) (node (node (lf 46732801187861) (lf 9297870661063897497616) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544167936022) (lf 139651399532616) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 9224371956932425629850) (lf 846773497975144484) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1148555360443547838)) (node (node (lf 1279072873654468620) (lf 1135001674298916888) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 106115691389089) (lf 1728700) (lf 106115691389089) (lf 106115691389089)) (node (lf 15906676901) (lf 7674674293757002055728) (lf 15906676901) (lf 15906676901)) (lf 3375433))) (node (node (node (lf 4899151881) (lf 11544059932) (lf 4899151881) (lf 4899151881)) (node (lf 11611234443) (lf 98966650126366) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092016033906830) (lf 7674638245168773726220) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129856946281)) (node (node (lf 44533509398543) (lf 14228414548) (lf 44533509398543) (lf 44533509398543)) (node (lf 16174686353) (lf 7600923348458071916596) (lf 16174686353) (lf 16174686353)) (node (lf 1728663) (lf 828752502127525924) (lf 1728663) (lf 1728663)) (lf 17114783975)) (node (node (lf 2080579607) (lf 9371756716550672252944) (lf 2080579607) (lf 2080579607)) (node (lf 105565532881048) (lf 9372026966613175435342) (lf 105565532881048) (lf 105565532881048)) (node (lf 1827023) (lf 1044938478649671716) (lf 1827023) (lf 1827023)) (lf 3326221)) (node (node (lf 106113677910169) (lf 131951596797976) (lf 106113677910169) (lf 106113677910169)) (node (lf 97926681115941660810297348) (lf 720657313366704136) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 130853695766576) (lf 1908841) (lf 1908841)) (lf 3473751)))) (node (node (node (node (lf 1335431) (lf 3342701) (lf 1335431) (lf 1335431)) (node (lf 1400995) (lf 113261241024540) (lf 1400995) (lf 1400995)) (node (lf 57729796874309) (lf 6494001586253917896712) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846282987) (lf 8560226100085774745656) (lf 16846282987) (lf 16846282987))) (node (node (lf 10403045515) (lf 864780749256523806) (lf 10403045515) (lf 10403045515)) (node (lf 130303739076749) (lf 9371900839435329765406) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085524113) (lf 936852086116188174) (lf 123709085524113) (lf 123709085524113)) (lf 1085498367919587504)) (node (node (lf 97317584773261) (lf 1144046259834699888) (lf 97317584773261) (lf 97317584773261)) (node (lf 64325255864357) (lf 109964048269376) (lf 64325255864357) (lf 64325255864357)) (node (lf 1843417) (lf 12349341752) (lf 1843417) (lf 1843417)) (lf 16980599019)) (node (node (lf 101715094462601) (lf 9372080975723843518480) (lf 101715094462601) (lf 101715094462601)) (node (lf 139101174472885) (lf 1310803) (lf 139101174472885) (lf 139101174472885)) (node (lf 1990885) (lf 8781478932684030279718) (lf 1990885) (lf 1990885)) (lf 3490079))) (node (node (node (lf 4630683653) (lf 3359103) (lf 4630683653) (lf 4630683653)) (node (lf 3288653861) (lf 13422362652) (lf 3288653861) (lf 3288653861)) (node (lf 119311039013001) (lf 8560117987306438590472) (lf 119311039013001) (lf 119311039013001)) (node (lf 1080994218402152620) (lf 1071984267280367720) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 79174300680324) (lf 139649520787582) (lf 79174300680324) (lf 79174300680324)) (node (lf 16040583345) (lf 954868685662224448) (lf 16040583345) (lf 16040583345)) (node (lf 64327135043605) (lf 6567833605142233874452) (lf 64327135043605) (lf 64327135043605)) (lf 68727329300533)) (node (node (lf 10403094675) (lf 9663905808) (lf 10403094675) (lf 10403094675)) (node (lf 134702322458773) (lf 8855392024062220468288) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810643) (lf 15973220462) (lf 1810643) (lf 1810643)) (lf 1139548161054703804)) (node (node (lf 1269787) (lf 8264852997332330070040) (lf 1269787) (lf 1269787)) (node (lf 2089151) (lf 950357389721616432) (lf 2089151) (lf 2089151)) (node (lf 7047258149) (lf 9002839863767970807850) (lf 7047258149) (lf 7047258149)) (lf 3350935))) (node (node (node (lf 11208302727) (lf 1144021517400522768) (lf 11208302727) (lf 11208302727)) (node (lf 3825606665) (lf 1144046255204073500) (lf 3825606665) (lf 3825606665)) (node (lf 100949364644900102929465358) (lf 6493893502061884063756) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735783) (lf 129756331606096) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671480971) (lf 954868685058244672) (lf 10671480971) (lf 10671480971)) (node (lf 1071961176731336846) (lf 1144027566593523790) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 974931) (lf 101165002326036) (lf 974931) (lf 974931)) (lf 139104664461525)) (node (node (lf 117110136283283) (lf 11543904272) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825639449) (lf 139651802185806) (lf 3825639449) (lf 3825639449)) (node (lf 8389369941) (lf 6789203550022498926628) (lf 8389369941) (lf 8389369941)) (lf 3227907)) (node (node (lf 10551960982613777399830) (lf 8264952076524132401176) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 7121298999747529801888) (lf 14966980688) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7449944167) (lf 1044938479454978096) (lf 7449944167) (lf 7449944167)) (lf 3359055))) (node (node (node (lf 84122371432581) (lf 109962102112284) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318390292645) (lf 9371756724247253647390) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523123217) (lf 9002812825677532119052) (lf 44535523123217) (lf 44535523123217)) (lf 62129856913457)) (node (node (lf 44533509398537) (lf 16913031292) (lf 44533509398537) (lf 44533509398537)) (node (lf 132504104607889) (lf 9298023803242437673012) (lf 132504104607889) (lf 132504104607889)) (node (lf 2023623) (lf 828753601639153702) (lf 2023623) (lf 2023623)) (lf 16443580633)) (node (node (lf 10671562903) (lf 8265006115321614434320) (lf 10671562903) (lf 10671562903)) (node (lf 12685041835) (lf 9372026976508780085344) (lf 12685041835) (lf 12685041835)) (node (lf 12986944728738600517712) (lf 114360215797796) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375377)) (node (node (lf 123708011454623) (lf 9371900836136794882072) (lf 123708011454623) (lf 123708011454623)) (node (lf 1026937276696404162) (lf 846758102933078024) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 132506789404873) (lf 7674674294856513683506) (lf 132506789404873) (lf 132506789404873)) (lf 3318163)))) (node (node (node (node (lf 1597579) (lf 3482023) (lf 1597579) (lf 1597579)) (node (lf 10773348927598900822020) (lf 138550008840220) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99135754527527676485877768) (lf 8781397851398063046664) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9224444023324234301610) (lf 9003074058645175894072) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155085) (lf 1008895937332641822) (lf 1155085) (lf 1155085)) (node (lf 8707655931444491223180) (lf 9298239963929923944478) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229322158224) (lf 10738630676) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1085497268139327664)) (node (node (lf 114909770817673) (lf 5829855753602429288464) (lf 114909770817673) (lf 114909770817673)) (node (lf 101716973740197) (lf 8855337980866691924032) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777817) (lf 1540256) (lf 1777817) (lf 1777817)) (lf 2089211)) (node (node (lf 101715094446217) (lf 864774695634042904) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564735) (lf 950356289404665892) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 8560226090190170095654) (lf 1990887) (lf 1990887)) (lf 3244331))) (node (node (node (lf 13221568645) (lf 3473791) (lf 13221568645) (lf 13221568645)) (node (lf 3825606695) (lf 15033171996) (lf 3825606695) (lf 3825606695)) (node (lf 8560226109437932765320) (lf 936852085713534984) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1957999) (lf 15973449838) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 954870335466537012) (lf 1171471) (lf 1171471)) (node (lf 16040419495) (lf 954873083708735560) (lf 16040419495) (lf 16040419495)) (node (lf 102762974726246480931749908) (lf 96766955749396) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 13724936101521842143284)) (node (node (lf 1220629) (lf 1143993478645252112) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 9371954901322555981888) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056415) (lf 846768000416923684) (lf 2056415) (lf 2056415)) (lf 1139544861982818492)) (node (node (lf 10671579283) (lf 810742501127651352) (lf 10671579283) (lf 10671579283)) (node (lf 35738356228145) (lf 950360688390766642) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852564549) (lf 114360618450986) (lf 7852564549) (lf 7852564549)) (lf 3506497))) (node (node (node (lf 13355835527) (lf 13087473688) (lf 13355835527) (lf 13355835527)) (node (lf 163830118498314) (lf 900814494077878302) (lf 163830118498314) (lf 163830118498314)) (node (lf 114912858267791) (lf 6789068428839538032652) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194319) (lf 129757942218856) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892837519) (lf 1080971125838446656) (lf 13892837519) (lf 13892837519)) (node (lf 7583703057) (lf 1144030865128407124) (lf 7583703057) (lf 7583703057)) (node (lf 974871) (lf 107762072190996) (lf 974871) (lf 974871)) (lf 2023543)) (node (node (lf 117110136283269) (lf 1080958478233501712) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543157) (lf 139652204838996) (lf 4362543157) (lf 4362543157)) (node (lf 16980386013) (lf 97867541135396) (lf 16980386013) (lf 16980386013)) (lf 3326211)) (node (node (lf 88521357582479) (lf 105563317338136) (lf 88521357582479) (lf 88521357582479)) (node (lf 869299194036617376) (lf 720652915320127496) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16040927463) (lf 8707800048277673082928) (lf 16040927463) (lf 16040927463)) (lf 3211601))) (node (node (node (lf 7379382255801213173892) (lf 116559171977244) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 95119232770189) (lf 8855301933377975222302) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192777) (lf 936852085981970444) (lf 62128917192777) (lf 62128917192777)) (lf 62129722499121)) (node (node (lf 88520417992845) (lf 1080980471888609364) (lf 88520417992845) (lf 88520417992845)) (node (lf 12148170899) (lf 131953475846196) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 828759099197292592) (lf 1777753) (lf 1777753)) (lf 135256306680024)) (node (node (lf 711652314142883974) (lf 109960827043856) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1126004373065187498) (lf 1004392885984198664) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1585320401457315920) (lf 134151425392676) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375385)) (node (node (lf 123708011454609) (lf 9298239960631389061144) (lf 123708011454609) (lf 123708011454609)) (node (lf 1026937276495052932) (lf 792721504474628104) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175145161) (lf 1098981675117740082) (lf 16175145161) (lf 16175145161)) (lf 3473761))))) (node (node (node (node (node (lf 1106053) (lf 3228003) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624741008) (lf 10603446300) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15503794375) (lf 6125057697579801018376) (lf 15503794375) (lf 15503794375)) (node (lf 7315742763) (lf 9003074055346641010738) (lf 7315742763) (lf 7315742763))) (node (node (lf 1006739467) (lf 131954482479132) (lf 1006739467) (lf 1006739467)) (node (lf 97318390243469) (lf 123155906297886) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573321) (lf 134149814779916) (lf 123709085573321) (lf 123709085573321)) (lf 132507192074417)) (node (node (lf 114908697059465) (lf 1144037461594194016) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339638579237) (lf 9371900851529957670964) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510288921) (lf 1071953479075741744) (lf 6510288921) (lf 6510288921)) (lf 134155989614776)) (node (node (lf 10330573028832560988168) (lf 138548129792016) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953559221) (lf 14161084424) (lf 12953559221) (lf 12953559221)) (node (lf 1013431976714764448) (lf 7674638259462424887334) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3391773))) (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 1026915284114751620) (lf 12885426204) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595147913) (lf 846773496096096264) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057873069) (lf 1044942878306795588) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1206973497100812292) (lf 107215270019136) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12819243179) (lf 12081004596) (lf 12819243179) (lf 12819243179)) (node (lf 696403) (lf 9002749779680795328532) (lf 696403) (lf 696403)) (lf 16443662515)) (node (node (lf 7674638256168252850316) (lf 8264825971336519286800) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702322573461) (lf 131954281152576) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007699) (lf 1098992669026058320) (lf 1007699) (lf 1007699)) (lf 14020088513050675347548)) (node (node (lf 119309428007049) (lf 1143997876691763224) (lf 119309428007049) (lf 119309428007049)) (node (lf 1581247) (lf 1044951123033391140) (lf 1581247) (lf 1581247)) (node (lf 1925283) (lf 129753513033766) (lf 1925283) (lf 1925283)) (lf 3244337))) (node (node (node (lf 13221666949) (lf 878288798419763216) (lf 13221666949) (lf 13221666949)) (node (lf 7046750217) (lf 1135020364117164060) (lf 7046750217) (lf 7046750217)) (node (lf 15772278987) (lf 8781587002582412951560) (lf 15772278987) (lf 15772278987)) (node (lf 69826438291535) (lf 127556503011396) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 87420906365067) (lf 1144021519816441908) (lf 87420906365067) (lf 87420906365067)) (node (lf 16040583335) (lf 14228488276) (lf 16040583335) (lf 16040583335)) (node (lf 8117540287063797563540) (lf 9002812830075578630164) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 139104664576181)) (node (node (lf 46732801155093) (lf 7600770206279531741200) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512784544570687510) (lf 116561655005256) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 2056395) (lf 91270471270436) (lf 2056395) (lf 2056395)) (lf 14093884494345342271550)) (node (node (lf 1279038238836817932) (lf 954857689203769368) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1441187619047669808) (lf 14161477688) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15638241445) (lf 9002812845468741419056) (lf 15638241445) (lf 15638241445)) (lf 3260741))) (node (node (node (lf 1677860873) (lf 1144003925751349272) (lf 1677860873) (lf 1677860873)) (node (lf 1417387) (lf 1135001674701570078) (lf 1417387) (lf 1417387)) (node (lf 8191291231262545068174) (lf 7674584201973245181964) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 17114718415)) (node (node (lf 44531361898509) (lf 1008916278633300040) (lf 44531361898509) (lf 44531361898509)) (node (lf 16174686381) (lf 1144046258291196016) (lf 16174686381) (lf 16174686381)) (node (lf 1777815) (lf 134150351650836) (lf 1777815) (lf 1777815)) (lf 2089207)) (node (node (lf 954862087049461892) (lf 8264952072126085890064) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953526453) (lf 139654083887216) (lf 12953526453) (lf 12953526453)) (node (lf 1040479) (lf 8781478931584518651940) (lf 1040479) (lf 1040479)) (lf 3195149)) (node (node (lf 8191210140627843072142) (lf 9371810764144247308312) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1663171) (lf 720654014831771656) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 127555160834096) (lf 16040911015) (lf 16040911015)) (lf 3539285)))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 1597573) (lf 1597573)) (node (lf 417827) (lf 1144001175226662940) (lf 417827) (lf 417827)) (node (lf 8486430125394151096454) (lf 8781388844198808289288) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846266603) (lf 12617973816) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403029131) (lf 139651063988252) (lf 10403029131) (lf 10403029131)) (node (lf 130304007577741) (lf 8265069173412979130398) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085573265) (lf 1071944681774759950) (lf 123709085573265) (lf 123709085573265)) (lf 132507057660081)) (node (node (lf 88520417976457) (lf 1135039055815114819) (lf 88520417976457) (lf 88520417976457)) (node (lf 64324987412517) (lf 9298239976024551850036) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777877) (lf 103366442352696) (lf 1777877) (lf 1777877)) (lf 8523833451)) (node (node (lf 101715094462613) (lf 9371954874934276915216) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980091061) (lf 122606553661476) (lf 16980091061) (lf 16980091061)) (node (lf 106994141370981130044981282) (lf 7674674288259443916838) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408159))) (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (node (lf 319495) (lf 1080969471201902620) (lf 319495) (lf 319495)) (node (lf 119310502109321) (lf 9002812823478508863496) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104396091565) (lf 1071971073140834384) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 95117487743115) (lf 116561320181844) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879637135) (lf 1080962878159061044) (lf 11879637135) (lf 11879637135)) (node (lf 1990867) (lf 6789167512429386874900) (lf 1990867) (lf 1990867)) (lf 2007157)) (node (node (lf 3422724115) (lf 711647907975233552) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025301) (lf 8855365002464456196160) (lf 134702591025301) (lf 134702591025301)) (node (lf 1007643) (lf 15570567272) (lf 1007643) (lf 1007643)) (lf 1711436585663037532)) (node (node (lf 7969822186296669536392) (lf 7379409281792660979736) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 17114341567) (lf 1004399485067329574) (lf 17114341567) (lf 17114341567)) (node (lf 8929278100447367282850) (lf 6789203553321033809962) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359031))) (node (node (node (lf 2617368583) (lf 13087408144) (lf 2617368583) (lf 2617368583)) (node (lf 3825508361) (lf 1135030259721961500) (lf 3825508361) (lf 3825508361)) (node (lf 61028331806735) (lf 129751499767816) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203907735787) (lf 8781695128555888640080) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671497359) (lf 13087801408) (lf 10671497359) (lf 10671497359)) (node (lf 1071961176731369638) (lf 17047060606) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 729159) (lf 7674674278363839266836) (lf 729159) (lf 729159)) (lf 16443547861)) (node (node (lf 83418980840616371454885892) (lf 9371657637358869921808) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1515577) (lf 116562057658446) (lf 1515577) (lf 1515577)) (node (lf 6510321749) (lf 7674638258362913259556) (lf 6510321749) (lf 6510321749)) (lf 1148555359906676926)) (node (node (lf 1279072873654419468) (lf 1144008873553674264) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 106115691323553) (lf 1827004) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443547845) (lf 8560118009296671146032) (lf 16443547845) (lf 16443547845)) (lf 3424585))) (node (node (node (lf 79791760533807327459983364) (lf 13087637532) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15772000427) (lf 8264952079822667284510) (lf 15772000427) (lf 15772000427)) (node (lf 1712209) (lf 8560081960708442816524) (lf 1712209) (lf 1712209)) (lf 62129856946257)) (node (node (lf 26939175837705) (lf 14228676692) (lf 26939175837705) (lf 26939175837705)) (node (lf 106114751766673) (lf 7822284277342989189172) (lf 106114751766673) (lf 106114751766673)) (node (lf 1827015) (lf 936838893184614436) (lf 1827015) (lf 1827015)) (lf 16577896681)) (node (node (lf 204823) (lf 7379562399781945344016) (lf 204823) (lf 204823)) (node (lf 12819341491) (lf 8855446078252865290324) (lf 12819341491) (lf 12819341491)) (node (lf 2089183) (lf 1098981674178215972) (lf 2089183) (lf 2089183)) (lf 3162383)) (node (node (lf 123705863954585) (lf 138548666662936) (lf 123705863954585) (lf 123705863954585)) (node (lf 11953940565910645915652) (lf 6124985639985762959368) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584161865) (lf 134152230699056) (lf 7584161865) (lf 7584161865)) (lf 3490135)))) (node (node (node (node (lf 1597575) (lf 3162479) (lf 1597575) (lf 1597575)) (node (lf 1466531) (lf 116559775957020) (lf 1466531) (lf 1466531)) (node (lf 44535120437257) (lf 6567788562548890320904) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 8781587028970692018232) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624270987) (lf 878307491057238046) (lf 13624270987) (lf 13624270987)) (node (lf 130304812884109) (lf 8855446048566051340318) (lf 130304812884109) (lf 130304812884109)) (node (lf 132505178546321) (lf 12617629710) (lf 132505178546321) (lf 132505178546321)) (lf 8892402629997261095088)) (node (node (lf 114909770817677) (lf 1144052854756982908) (lf 114909770817677) (lf 114909770817677)) (node (lf 64325255864341) (lf 7600959383852160712768) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101272217) (lf 104466222415934) (lf 15101272217) (lf 15101272217)) (lf 2072827)) (node (node (lf 88520954912905) (lf 711652306021744664) (lf 88520954912905) (lf 88520954912905)) (node (lf 139101174472877) (lf 1728672) (lf 139101174472877) (lf 139101174472877)) (node (lf 1876163) (lf 101166210285606) (lf 1876163) (lf 1876163)) (lf 3522847))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 3825524773) (lf 1080973869248479260) (lf 3825524773) (lf 3825524773)) (node (lf 128107132035209) (lf 9002839845076273135624) (lf 128107132035209) (lf 128107132035209)) (node (lf 1135039063399415980) (lf 15570796648) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 94567664820362) (lf 139651064365182) (lf 94567664820362) (lf 94567664820362)) (node (lf 16040468623) (lf 1008911881190768704) (lf 16040468623) (lf 16040468623)) (node (lf 102762974726248130400632900) (lf 6789194534027151147028) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 68727329169461)) (node (node (lf 12013707411) (lf 927820693310242832) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 9371900858127027437632) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810635) (lf 16375873652) (lf 1810635) (lf 1810635)) (lf 1139548161054572732)) (node (node (lf 2080612379) (lf 8855148807692109463576) (lf 2080612379) (lf 2080612379)) (node (lf 17114325151) (lf 1004403883784994864) (lf 17114325151) (lf 17114325151)) (node (lf 7852630117) (lf 101166478721066) (lf 7852630117) (lf 7852630117)) (lf 3375425))) (node (node (node (lf 13355786375) (lf 89620398440472) (lf 13355786375) (lf 13355786375)) (node (lf 7046897713) (lf 1144052852273938460) (lf 7046897713) (lf 7046897713)) (node (lf 100949364644900102929432590) (lf 7674485122781442850828) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194343) (lf 130855843250256) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706443) (lf 1008911880586788928) (lf 13892706443) (lf 13892706443)) (node (lf 1450033) (lf 1008922876307046484) (lf 1450033) (lf 1450033)) (node (lf 778263) (lf 1098981673104474132) (lf 778263) (lf 778263)) (lf 139104664461493)) (node (node (lf 99516071190661) (lf 927836090902626320) (lf 99516071190661) (lf 99516071190661)) (node (lf 532537) (lf 123159530176596) (lf 532537) (lf 532537)) (node (lf 6241820701) (lf 846774597486788644) (lf 6241820701) (lf 6241820701)) (lf 3252619)) (node (node (lf 10551960982613777399822) (lf 8855247886883911794712) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 869299194305118384) (lf 15571083368) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449927751) (lf 12617908272) (lf 7449927751) (lf 7449927751)) (lf 3440975))) (node (node (node (lf 110511187370117) (lf 1335324) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318390292621) (lf 105563719991326) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192783) (lf 97865930522636) (lf 62128917192783) (lf 62128917192783)) (lf 62129856716849)) (node (node (lf 10035389090457605750792) (lf 17046986878) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1080969475564863632) (lf 9371810779537410097204) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1630359) (lf 1044926383753330726) (lf 1630359) (lf 1630359)) (lf 16443580601)) (node (node (lf 10268893319) (lf 8855301925681393827856) (lf 10268893319) (lf 10268893319)) (node (lf 12685041819) (lf 9372081019704308629600) (lf 12685041819) (lf 12685041819)) (node (lf 12986944728738600517712) (lf 8781695104366632828964) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3457297)) (node (node (lf 106113677861009) (lf 8855446045267516456984) (lf 106113677861009) (lf 106113677861009)) (node (lf 954873085387358340) (lf 9002677715489687502856) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638257865) (lf 8707691962986127622194) (lf 15638257865) (lf 15638257865)) (lf 3375457)))) (node (node (node (node (lf 1335443) (lf 3359091) (lf 1335443) (lf 1335443)) (node (lf 99517413499013) (lf 139649520484380) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595147973) (lf 91268592222216) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 129754720993336) (lf 1941613) (lf 1941613))) (node (node (lf 15944059559947) (lf 1008913529518686238) (lf 15944059559947) (lf 15944059559947)) (node (lf 8707709976289488486540) (lf 9372026940224896368670) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1080978823360086160) (lf 6567779561946705330196) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 7852679219)) (node (node (lf 114910844559497) (lf 774702708455309328) (lf 114910844559497) (lf 114910844559497)) (node (lf 101716973740181) (lf 9371846814931498893376) (lf 101716973740181) (lf 101716973740181)) (node (lf 761939) (lf 936853186835775550) (lf 761939) (lf 761939)) (lf 2056435)) (node (node (lf 119307280490633) (lf 10200776728) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362592287) (lf 1004399484933111844) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 8781587019075087368230) (lf 1892547) (lf 1892547)) (lf 3309867))) (node (node (node (lf 10000375941) (lf 3506559) (lf 10000375941) (lf 10000375941)) (node (lf 3288653833) (lf 16107044892) (lf 3288653833) (lf 3288653833)) (node (lf 8560262138234951729288) (lf 1044938476770623496) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 69826572574827) (lf 16376103028) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 43432789811215) (lf 1008913530995081268) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819193999) (lf 1080973873275338824) (lf 12819193999) (lf 12819193999)) (node (lf 121510330671253) (lf 6789203541226405904404) (lf 121510330671253) (lf 121510330671253)) (lf 16980549875)) (node (node (lf 29139004465171) (lf 774706006990241808) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424645268) (lf 9298239982621621616704) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1826971) (lf 7674593222366639472676) (lf 1826971) (lf 1826971)) (lf 2089087)) (node (node (lf 10671579275) (lf 864785696656195608) (lf 10671579275) (lf 10671579275)) (node (lf 1441187619047669808) (lf 1098994319501459506) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6778560549) (lf 127554758180906) (lf 6778560549) (lf 6778560549)) (lf 3522881))) (node (node (node (lf 11208417415) (lf 1008895936929988632) (lf 11208417415) (lf 11208417415)) (node (lf 163834346430498) (lf 11544018974) (lf 163834346430498) (lf 163834346430498)) (node (lf 131405666967695) (lf 9002677717688710758412) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718443) (lf 130857453863016) (lf 17114718443) (lf 17114718443))) (node (node (lf 7600770206283894702214) (lf 1135012670153392192) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 62126769446929) (lf 1080987067414872160) (lf 62126769446929) (lf 62126769446929)) (node (lf 103367511432038938879508502) (lf 114359142055956) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8523800691)) (node (node (lf 810731505810817156) (lf 1144008873016803344) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953542169) (lf 131956428636256) (lf 35737953542169) (lf 35737953542169)) (node (lf 16980353237) (lf 846777896021721124) (lf 16980353237) (lf 16980353237)) (lf 3350935)) (node (node (lf 105014166282383) (lf 7822284261949826400280) (lf 105014166282383) (lf 105014166282383)) (node (lf 869298094524989600) (lf 6124949611188743929864) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16577798375) (lf 8781587024572645507120) (lf 16577798375) (lf 16577798375)) (lf 3375445))) (node (node (node (lf 900799099506311300) (lf 116561319460892) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739125925) (lf 9371810767442782191646) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750363153) (lf 12617613324) (lf 53331750363153) (lf 53331750363153)) (lf 62129454063665)) (node (node (lf 97316511015053) (lf 1144030866671910996) (lf 97316511015053) (lf 97316511015053)) (node (lf 16308936883) (lf 138550545711156) (lf 16308936883) (lf 16308936883)) (node (lf 6510288981) (lf 103365905481776) (lf 6510288981) (lf 6510288981)) (lf 135256306679992)) (node (node (lf 1253401) (lf 113259361976336) (lf 1253401) (lf 1253401)) (node (lf 1126004373065187482) (lf 1004399483054063624) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 123709890896033) (lf 6494019617145101828134) (lf 123709890896033) (lf 123709890896033)) (lf 3408153)) (node (node (lf 864779649745617040) (lf 9372026936926361485336) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1630279) (lf 828750301493657608) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461640) (lf 12617924658) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3490145))))) (node (node (node (node (node (lf 1138821) (lf 3309923) (lf 1138821) (lf 1138821)) (node (lf 1008911880453030032) (lf 1008893184392282140) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13490512007) (lf 6493992579054663139336) (lf 13490512007) (lf 13490512007)) (node (lf 7449960523) (lf 129754318340146) (lf 7449960523) (lf 7449960523))) (node (node (lf 2885787659) (lf 138549404860444) (lf 2885787659) (lf 2885787659)) (node (lf 130304007577765) (lf 131951999451166) (lf 130304007577765) (lf 130304007577765)) (node (lf 132505178595529) (lf 81373390077966) (lf 132505178595529) (lf 132505178595529)) (lf 132507191877809)) (node (node (lf 97317584773263) (lf 1144037463741677664) (lf 97317584773263) (lf 97317584773263)) (node (lf 31339638579221) (lf 8855446060660679245876) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973286937) (lf 11812470832) (lf 5973286937) (lf 5973286937)) (lf 2056315)) (node (node (lf 10330573028832560971784) (lf 139647641436176) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953559213) (lf 14966390792) (lf 12953559213) (lf 12953559213)) (node (lf 1013431976714698912) (lf 8560081975002093977638) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3440925))) (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 1026919682161262724) (lf 927847081589604380) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128107132035269) (lf 8560081958509419560968) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127639725) (lf 13154877508) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1206980094371930122) (lf 1409187) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 11879669903) (lf 927840490828185652) (lf 11879669903) (lf 11879669903)) (node (lf 942163) (lf 90169885884436) (lf 942163) (lf 942163)) (lf 16577880243)) (node (node (lf 7674638256168252850312) (lf 8855121781696298680336) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 103916265447573) (lf 138551351017536) (lf 103916265447573) (lf 103916265447573)) (node (lf 679963) (lf 13959954512) (lf 679963) (lf 679963)) (lf 1711436586065756268)) (node (node (lf 6789122479188201341064) (lf 774706007527112728) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953575583) (lf 1044957720103157796) (lf 12953575583) (lf 12953575583)) (node (lf 1990851) (lf 134151559610406) (lf 1990851) (lf 1990851)) (lf 3162419))) (node (node (node (lf 13221798021) (lf 94568939913232) (lf 13221798021) (lf 13221798021)) (node (lf 3825606693) (lf 1144027563506122780) (lf 3825606693) (lf 3825606693)) (node (lf 13893197963) (lf 114358336749576) (lf 13893197963) (lf 13893197963)) (node (lf 13503584177088541573222) (lf 129755526299716) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 9731956875) (lf 12885426211) (lf 9731956875) (lf 9731956875)) (node (lf 16040386703) (lf 15033794656) (lf 16040386703) (lf 16040386703)) (node (lf 9003002018649834406036) (lf 97866467393556) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16980549861)) (node (node (lf 29139004465157) (lf 8264852992934283558928) (lf 29139004465157) (lf 29139004465157)) (node (lf 11437512781245633052694) (lf 123158724870216) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 1663131) (lf 7674611236765148987428) (lf 1663131) (lf 1663131)) (lf 115457101795695841518534718)) (node (node (lf 10478164980977407000588) (lf 1008900884732313624) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926222979120) (lf 14966784056) (lf 175926222979120) (lf 175926222979120)) (node (lf 16443613413) (lf 97868346441776) (lf 16443613413) (lf 16443613413)) (lf 3293509))) (node (node (node (lf 40133852274697) (lf 1144021517937393688) (lf 40133852274697) (lf 40133852274697)) (node (lf 11611234443) (lf 1144008873956327454) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092566125297806) (lf 6494001588452941152268) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9372026984762366017742)) (node (node (lf 26939175854089) (lf 1135017070347386952) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953460881) (lf 1144052855360962684) (lf 12953460881) (lf 12953460881)) (node (lf 1728711) (lf 747687708834709540) (lf 1728711) (lf 1728711)) (lf 2023655)) (node (node (lf 954862087250813060) (lf 8855247882485865283600) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12416622745) (lf 139654889193596) (lf 12416622745) (lf 12416622745)) (node (lf 778271) (lf 9002839860469435924516) (lf 778271) (lf 778271)) (lf 3244301)) (node (node (lf 8191210140077751713934) (lf 116558433779736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 6493893499862860808200) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 8781713125362212110384) (lf 16577781927) (lf 16577781927)) (lf 3359063)))) (node (node (node (node (lf 1138823) (lf 3195245) (lf 1138823) (lf 1138823)) (node (lf 1351843) (lf 98967589650460) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 90169080578056) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 104465953177656) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476770955) (lf 94568940027934) (lf 11476770955) (lf 11476770955)) (node (lf 103915460010125) (lf 9298086841542593069086) (lf 103915460010125) (lf 103915460010125)) (node (lf 132505178595473) (lf 7674638246268285353998) (lf 132505178595473) (lf 132505178595473)) (lf 132506789224625)) (node (node (lf 97316510998665) (lf 1135039060579942512) (lf 97316510998665) (lf 97316510998665)) (node (lf 64324987412501) (lf 9372026952319524274228) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564368537) (lf 936849888300892216) (lf 14564368537) (lf 14564368537)) (lf 17114833147)) (node (node (lf 88520954929289) (lf 9298239956233342550032) (lf 88520954929289) (lf 88520954929289)) (node (lf 16980091053) (lf 122606687879206) (lf 16980091053) (lf 16980091053)) (node (lf 1892581) (lf 8560118003799113007142) (lf 1892581) (lf 1892581)) (lf 3440927))) (node (node (node (lf 4630618117) (lf 3441021) (lf 4630618117) (lf 4630618117)) (node (lf 15503515783) (lf 1135012667535654940) (lf 15503515783) (lf 15503515783)) (node (lf 128106595131529) (lf 97865662087176) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127590573) (lf 13960183888) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95117487743109) (lf 123156846370912) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040468647) (lf 1144013272942362676) (lf 16040468647) (lf 16040468647)) (node (lf 1728659) (lf 9002776801278559600660) (lf 1728659) (lf 1728659)) (lf 68727329415221)) (node (node (lf 3422773267) (lf 94567663894544) (lf 3422773267) (lf 3422773267)) (node (lf 103915996881045) (lf 9298086860234290741312) (lf 103915996881045) (lf 103915996881045)) (node (lf 104576584825608356753915930) (lf 1071986464424575084) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 139105067245805)) (node (node (lf 7969822190145161576584) (lf 86871619387416) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 140200686117023) (lf 1004403883113906214) (lf 140200686117023) (lf 140200686117023)) (node (lf 7315726437) (lf 9002812842170206535722) (lf 7315726437) (lf 7315726437)) (lf 3424567))) (node (node (node (lf 9597689991) (lf 1008895936393117712) (lf 9597689991) (lf 9597689991)) (node (lf 7046897701) (lf 1144037459110920220) (lf 7046897701) (lf 7046897701)) (node (lf 100949364644900102929465414) (lf 134149546344456) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192090831) (lf 127557308317776) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 113810124972175) (lf 927847087293972544) (lf 113810124972175) (lf 113810124972175)) (node (lf 1071953479747289230) (lf 954876382243618894) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 974937) (lf 8707691946493453205524) (lf 974937) (lf 974937)) (lf 16443547829)) (node (node (lf 99516071190675) (lf 810742500590780432) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543157) (lf 123159127523406) (lf 4362543157) (lf 4362543157)) (node (lf 8389402717) (lf 8560081973902582349860) (lf 8389402717) (lf 8389402717)) (lf 1148553160883421374)) (node (node (lf 1302559) (lf 7084360455804573614104) (lf 1302559) (lf 1302559)) (node (lf 106115557171361) (lf 14966833214) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443547813) (lf 9002839867066505691184) (lf 16443547813) (lf 16443547813)) (lf 3457353))) (node (node (node (lf 84122371432583) (lf 98966985670684) (lf 84122371432583) (lf 84122371432583)) (node (lf 1400971) (lf 8855247890182446678046) (lf 1400971) (lf 1400971)) (node (lf 53331750412361) (lf 96766418878476) (lf 53331750412361) (lf 53331750412361)) (lf 62129856946225)) (node (node (lf 44531361882121) (lf 15033983072) (lf 44531361882121) (lf 44531361882121)) (node (lf 132504104607917) (lf 8265006135112823734324) (lf 132504104607917) (lf 132504104607917)) (node (lf 2023647) (lf 1044925284241702948) (lf 2023647) (lf 2023647)) (lf 16577896633)) (node (node (lf 253975) (lf 105562780467216) (lf 253975) (lf 253975)) (node (lf 12819341483) (lf 9371954912317672259668) (lf 12819341483) (lf 12819341483)) (node (lf 1826975) (lf 12617809956) (lf 1826975) (lf 1826975)) (lf 3293455)) (node (node (lf 106113677910161) (lf 139648178307096) (lf 106113677910161) (lf 106113677910161)) (node (lf 125908377215173) (lf 6567707497755597504520) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282160193960349040712) (lf 846777896961245234) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3391835)))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 123156845821980) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 6789149491433807593480) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 114361557975096) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 13087522846) (lf 13624500363) (lf 13624500363)) (node (lf 6936768500368374268044) (lf 9298167906335885885470) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 132506252353681) (lf 828750302298963988) (lf 132506252353681) (lf 132506252353681)) (lf 1085498367919390896)) (node (node (lf 114910844559501) (lf 1144052856904466556) (lf 114910844559501) (lf 114910844559501)) (node (lf 64324987297813) (lf 7822320312737077985344) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777865) (lf 114361827065936) (lf 1777865) (lf 1777865)) (lf 17114816755)) (node (node (lf 101715631349909) (lf 94568200765464) (lf 101715631349909) (lf 101715631349909)) (node (lf 139100905971885) (lf 1826976) (lf 139100905971885) (lf 139100905971885)) (node (lf 1876131) (lf 1044938478783889446) (lf 1876131) (lf 1876131)) (lf 3227941))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (node (lf 2617548809) (lf 13825064988) (lf 2617548809) (lf 2617548809)) (node (lf 8560262142083443769540) (lf 101164197019656) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1135037413930598572) (lf 1071986466303623276) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 94567463469188) (lf 864790095440904244) (lf 94567463469188) (lf 94567463469188)) (node (lf 12819194023) (lf 1144019870012129344) (lf 12819194023) (lf 12819194023)) (node (lf 102762089264516544363790356) (lf 7674638249566820237332) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 13724936101522781798452)) (node (node (lf 12013723795) (lf 1008885487810871312) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 8855446067257749012544) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056413) (lf 6494001601647080685604) (lf 2056413) (lf 2056413)) (lf 1139548160517701820)) (node (node (lf 1946378259) (lf 9297870665461944008728) (lf 1946378259) (lf 1946378259)) (node (lf 17114325151) (lf 1044957720908464176) (lf 17114325151) (lf 17114325151)) (node (lf 7315693637) (lf 12617859114) (lf 7315693637) (lf 7315693637)) (lf 3408193))) (node (node (node (lf 10134610055) (lf 107213927677976) (lf 10134610055) (lf 10134610055)) (node (lf 7046832137) (lf 810742501530304542) (lf 7046832137) (lf 7046832137)) (node (lf 100949364644899552838074382) (lf 78074720927756) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203907735759) (lf 134154378182736) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671480967) (lf 1080969474624847936) (lf 10671480967) (lf 10671480967)) (node (lf 4362477585) (lf 1080980470345105492) (lf 4362477585) (lf 4362477585)) (node (lf 974919) (lf 12617678868) (lf 974919) (lf 974919)) (lf 139104664330421)) (node (node (lf 117108257235077) (lf 954857688666898448) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362543129) (lf 131955623329876) (lf 4362543129) (lf 4362543129)) (node (lf 8389369885) (lf 7674647265562168016932) (lf 8389369885) (lf 8389369885)) (lf 3285391)) (node (node (lf 10551960982613777367054) (lf 9297969744653746339864) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 869299194305118368) (lf 15973736558) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7449927719) (lf 107763951239216) (lf 7449927719) (lf 7449927719)) (lf 3457359))) (node (node (node (lf 110511187435657) (lf 1597468) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304007577771) (lf 7822284265248361283614) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750412305) (lf 9002839847275296391180) (lf 53331750412305) (lf 53331750412305)) (lf 62129722695761)) (node (node (lf 10035389090457605734408) (lf 17047249022) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1466419) (lf 116560312827956) (lf 1466419) (lf 1466419)) (node (lf 2023575) (lf 11141382182) (lf 2023575) (lf 2023575)) (lf 16443449529)) (node (node (lf 10671546515) (lf 9298023783451228373008) (lf 10671546515) (lf 10671546515)) (node (lf 16845873331) (lf 9372081028500401651824) (lf 16845873331) (lf 16845873331)) (node (lf 1585320401457348696) (lf 127554355527716) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522833)) (node (node (lf 123705863905425) (lf 9298167903037351002136) (lf 123705863905425) (lf 123705863905425)) (node (lf 1026930679425286276) (lf 81372987424776) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175145189) (lf 9002839868166017318962) (lf 16175145189) (lf 16175145189)) (lf 3408225)))) (node (node (node (node (lf 1597587) (lf 3178869) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 864790088797028380) (lf 125906229502117) (lf 125906229502117)) (node (lf 110514274869385) (lf 6494019600652427411464) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930661) (lf 134152767569976) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 15944059559941) (lf 98967590559796) (lf 15944059559941) (lf 15944059559941)) (node (lf 8707709974640019669132) (lf 9372080983420424912926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1080987069898670224) (lf 6789140490831622602772) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 111830139851395719213236274)) (node (node (lf 114910844690577) (lf 6641512492847125954576) (lf 114910844690577) (lf 114910844690577)) (node (lf 134702591025331) (lf 113262583201856) (lf 134702591025331) (lf 134702591025331)) (node (lf 761931) (lf 12751994942) (lf 761931) (lf 761931)) (lf 2056427)) (node (node (lf 101715631349897) (lf 1008889885857382424) (lf 101715631349897) (lf 101715631349897)) (node (lf 8523358271) (lf 950357388916310052) (lf 8523358271) (lf 8523358271)) (node (lf 1892515) (lf 114360350015526) (lf 1892515) (lf 1892515)) (lf 3326251))) (node (node (node (lf 11074117765) (lf 3539327) (lf 11074117765) (lf 11074117765)) (node (lf 7046832167) (lf 16912449564) (lf 7046832167) (lf 7046832167)) (node (lf 8560262142083443769480) (lf 12617580552) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 69826572574823) (lf 107764890763326) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 43432789794823) (lf 1080971125033140276) (lf 43432789794823) (lf 43432789794823)) (node (lf 16040583339) (lf 1135017068803883080) (lf 16040583339) (lf 16040583339)) (node (lf 134705007206549) (lf 846774596413046804) (lf 134705007206549) (lf 134705007206549)) (lf 16443662549)) (node (node (lf 46731190509587) (lf 6641539514444890226704) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228325427) (lf 9372026958916594040896) (lf 4228325427) (lf 4228325427)) (node (lf 1728715) (lf 8560036937906308562980) (lf 1728715) (lf 1728715)) (lf 14093884496544902529118)) (node (node (lf 1302683) (lf 900814493675225112) (lf 1302683) (lf 1302683)) (node (lf 1441187619047669808) (lf 14966734898) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906709733) (lf 129753781469226) (lf 15906709733) (lf 15906709733)) (lf 3547567))) (node (node (node (lf 13356032135) (lf 1008913529116033048) (lf 13356032135) (lf 13356032135)) (node (lf 1342130965958639626) (lf 954857689606422558) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 131405532717199) (lf 81373255860236) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943823) (lf 134155988795496) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187857) (lf 1144019869408149568) (lf 1187857) (lf 1187857)) (node (lf 1369155863667154960) (lf 1135030262943416416) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 1827033) (lf 127553281785876) (lf 1827033) (lf 1827033)) (lf 8523800679)) (node (node (lf 954846693886673028) (lf 7084360451406527102992) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825639449) (lf 138553498501216) (lf 3825639449) (lf 3825639449)) (node (lf 138553499295956) (lf 7674674287159932289060) (lf 138553499295956) (lf 138553499295956)) (lf 3547567)) (node (node (lf 8191075032088930599054) (lf 8265006119719660945432) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 565315) (lf 6493884492663606050824) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 114361021104176) (lf 15638257863) (lf 15638257863)) (lf 3391829))) (node (node (node (lf 900803497552822404) (lf 123156241842204) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103915460059277) (lf 8265042151815214858270) (lf 103915460059277) (lf 103915460059277)) (node (lf 62127843385361) (lf 104463000387596) (lf 62127843385361) (lf 62127843385361)) (lf 132507192107241)) (node (node (lf 114908697059469) (lf 1080987063388209187) (lf 114908697059469) (lf 114908697059469)) (node (lf 16308920467) (lf 139650057355316) (lf 16308920467) (lf 16308920467)) (node (lf 5973385289) (lf 936845490254381104) (lf 5973385289) (lf 5973385289)) (lf 135256306548920)) (node (node (lf 10330428896601853558792) (lf 116557896908816) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126004373065121946) (lf 1004403881100640264) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 123709622460577) (lf 8560054953404329705510) (lf 123709622460577) (lf 123709622460577)) (lf 3424537)) (node (node (lf 1008894837821472912) (lf 9372080980121890029592) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5302198343) (lf 103364831543304) (lf 5302198343) (lf 5302198343)) (node (lf 1925227) (lf 107764085456946) (lf 1925227) (lf 1925227)) (lf 3514795))))) (node (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (node (lf 303139) (lf 1080950779503951900) (lf 303139) (lf 303139)) (node (lf 15503843527) (lf 846766899026231304) (lf 15503843527) (lf 15503843527)) (node (lf 7449960491) (lf 134152364916786) (lf 7449960491) (lf 7449960491))) (node (node (lf 2885804043) (lf 138551552344092) (lf 2885804043) (lf 2885804043)) (node (lf 103915728511117) (lf 138549069316126) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858284177) (lf 792721504877281294) (lf 114912858284177) (lf 114912858284177)) (lf 132507057856721)) (node (node (lf 114909770817679) (lf 1135039055815114787) (lf 114909770817679) (lf 114909770817679)) (node (lf 64325255864371) (lf 9298167918430513791028) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101272277) (lf 936846589766008882) (lf 15101272277) (lf 15101272277)) (lf 8523849851)) (node (node (lf 88520954929301) (lf 9298086833846011674640) (lf 88520954929301) (lf 88520954929301)) (node (lf 16980123837) (lf 950356288330924052) (lf 16980123837) (lf 16980123837)) (node (lf 1013431976446263456) (lf 96768163708966) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3522845))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 954868679756480540) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455598217) (lf 96766150443016) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104396091621) (lf 1044949475376562256) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1206980094170578948) (lf 1597612) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16040468651) (lf 954862088592457780) (lf 16040468651) (lf 16040468651)) (node (lf 1745107) (lf 8560036929110215540756) (lf 1745107) (lf 1745107)) (lf 16846315699)) (node (node (lf 7674638256168252833928) (lf 9297843639466133225488) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101716973625493) (lf 139650862661696) (lf 101716973625493) (lf 101716973625493)) (node (lf 1007691) (lf 1062977066146562152) (lf 1007691) (lf 1007691)) (lf 1711436586065756252)) (node (node (lf 7969714099905612644488) (lf 6641539518842936737816) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 17114341567) (lf 1098994318561935396) (lf 17114341567) (lf 17114341567)) (node (lf 1990819) (lf 8560081977201117233194) (lf 1990819) (lf 1990819)) (lf 3227955))) (node (node (node (lf 7231862348606289805445) (lf 107213927612432) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288637449) (lf 1080980466318344220) (lf 3288637449) (lf 3288637449)) (node (lf 1053955576127045770) (lf 8781695088973470040072) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13503521126143666995278) (lf 134153572876356) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 87420906365063) (lf 12886237248) (lf 87420906365063) (lf 87420906365063)) (node (lf 16040583311) (lf 16107536496) (lf 16040583311) (lf 16040583311)) (node (lf 9002984002601856041108) (lf 846777894947979284) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16980549845)) (node (node (lf 46731190509573) (lf 8855148803294062952464) (lf 46731190509573) (lf 46731190509573)) (node (lf 11437512784544570589206) (lf 131954818023496) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 2056347) (lf 6789194542823244169252) (lf 2056347) (lf 2056347)) (lf 1148555360443678942)) (node (node (lf 1279072873654468628) (lf 1080958478770372632) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 106115691421857) (lf 116012436914256) (lf 106115691421857) (lf 106115691421857)) (node (lf 15906676933) (lf 846777896827027504) (lf 15906676933) (lf 15906676933)) (lf 3342661))) (node (node (node (lf 4899086345) (lf 89620801110044) (lf 4899086345) (lf 4899086345)) (node (lf 15772000427) (lf 7084360459103108497438) (lf 15772000427) (lf 15772000427)) (node (lf 8781650092566125265038) (lf 8560036924712169029644) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1974385)) (node (node (lf 44531361898505) (lf 13826023502) (lf 44531361898505) (lf 44531361898505)) (node (lf 16174817457) (lf 105565196386356) (lf 16174817457) (lf 16174817457)) (node (lf 2023635) (lf 792723705108496420) (lf 2023635) (lf 2023635)) (lf 17114783987)) (node (node (lf 1237015) (lf 9297969740255699828752) (lf 1237015) (lf 1237015)) (node (lf 12953526425) (lf 9298167932724164952142) (lf 12953526425) (lf 12953526425)) (node (lf 1843423) (lf 101166076067876) (lf 1843423) (lf 1843423)) (lf 3293453)) (node (node (lf 88521357598865) (lf 123155503644696) (lf 88521357598865) (lf 88521357598865)) (node (lf 11953940559313576148996) (lf 78074452492296) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15503777959) (lf 129754184122416) (lf 15503777959) (lf 15503777959)) (lf 3424599)))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 1204359) (lf 1204359)) (node (lf 1368227) (lf 1409052) (lf 1368227) (lf 1368227)) (node (lf 44535120453701) (lf 6272640657369000624136) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726059) (lf 107764488110136) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624254603) (lf 107213927727134) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884133) (lf 8265096195010743402526) (lf 130304812884133) (lf 130304812884133)) (node (lf 132506252353737) (lf 96766553096206) (lf 132506252353737) (lf 132506252353737)) (lf 1085498367919587536)) (node (node (lf 114908697043081) (lf 1144046257687216240) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638464533) (lf 9372080995515052818484) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101272265) (lf 1044936279357980728) (lf 15101272265) (lf 15101272265)) (lf 16980599027)) (node (node (lf 101715631349911) (lf 9372026932528314974224) (lf 101715631349911) (lf 101715631349911)) (node (lf 106115557138605) (lf 127558315409512) (lf 106115557138605) (lf 106115557138605)) (node (lf 1925349) (lf 8707691956389057855526) (lf 1925349) (lf 1925349)) (lf 3473695))) (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (node (lf 126455045701766) (lf 1144019866924613660) (lf 126455045701766) (lf 126455045701766)) (node (lf 128107668971721) (lf 846777894142672904) (lf 128107668971721) (lf 128107668971721)) (node (lf 1135039063399416036) (lf 1062977068025610344) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 774698310208405636) (lf 123158389948512) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819243151) (lf 12886310976) (lf 12819243151) (lf 12819243151)) (node (lf 1744981) (lf 93468420816916) (lf 1744981) (lf 1744981)) (lf 64329148440629)) (node (node (lf 10134659219) (lf 864770297587531792) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460773) (lf 8265096213702441074752) (lf 134702859460773) (lf 134702859460773)) (node (lf 1827037) (lf 15839002732) (lf 1827037) (lf 1827037)) (lf 1139548161054703836)) (node (node (lf 7969822190145161560200) (lf 7600770210677578252312) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1564831) (lf 14966636582) (lf 1564831) (lf 1564831)) (node (lf 7047258181) (lf 97867943788586) (lf 7047258181) (lf 7047258181)) (lf 3506487))) (node (node (node (lf 10134560903) (lf 1080971122617221136) (lf 10134560903) (lf 10134560903)) (node (lf 7046733833) (lf 1135039055815114780) (lf 7046733833) (lf 7046733833)) (node (lf 100948774286038799349235726) (lf 720654015100207116) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175194347) (lf 8781713142954398154832) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892722831) (lf 927847081589628992) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176731369614) (lf 1008919577772163150) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 729111) (lf 9002839851673342902292) (lf 729111) (lf 729111)) (lf 16443416757)) (node (node (lf 117108257235091) (lf 864785696119324688) (lf 117108257235091) (lf 117108257235091)) (node (lf 466997) (lf 131955220676686) (lf 466997) (lf 466997)) (node (lf 6510321693) (lf 96768029491236) (lf 6510321693) (lf 6510321693)) (lf 9408965512754617893054)) (node (node (lf 10551960965571011592206) (lf 98966247473176) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115288670369) (lf 14161674320) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369543845) (lf 101166881374256) (lf 15369543845) (lf 15369543845)) (lf 3539273))) (node (node (node (lf 110511187370119) (lf 105564055535644) (lf 110511187370119) (lf 110511187370119)) (node (lf 1925291) (lf 9297969747952281223198) (lf 1925291) (lf 1925291)) (node (lf 62127843434569) (lf 6789203536828359393292) (lf 62127843434569) (lf 62127843434569)) (lf 62129856913489)) (node (node (lf 44533509398541) (lf 16107724912) (lf 44533509398541) (lf 44533509398541)) (node (lf 132503030833297) (lf 8855301945472603127860) (lf 132503030833297) (lf 132503030833297)) (node (lf 1826967) (lf 11007164452) (lf 1826967) (lf 1826967)) (lf 16577798329)) (node (node (lf 10268893331) (lf 7600923328666862616592) (lf 10268893331) (lf 10268893331)) (node (lf 12819341467) (lf 9298240000213807661152) (lf 12819341467) (lf 12819341467)) (node (lf 1843297) (lf 8560226089090658467876) (lf 1843297) (lf 1843297)) (lf 3326223)) (node (node (lf 123705863954577) (lf 8265096191712208519192) (lf 123705863954577) (lf 123705863954577)) (node (lf 117111478853765) (lf 6789068426640514777096) (lf 117111478853765) (lf 117111478853765)) (node (lf 16175145191) (lf 7231952437086679138354) (lf 16175145191) (lf 16175145191)) (lf 3440987)))) (node (node (node (node (lf 1335435) (lf 3342703) (lf 1335435) (lf 1335435)) (node (lf 6778429477) (lf 131952938975260) (lf 6778429477) (lf 6778429477)) (node (lf 57729796874249) (lf 8560036922513145774088) (lf 57729796874249) (lf 57729796874249)) (node (lf 15772246187) (lf 127555697705016) (lf 15772246187) (lf 15772246187))) (node (node (lf 7453250302387237781643) (lf 1008893184392323102) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486564) (lf 9371954882630858309662) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1080987069898670280) (lf 855771900063236116) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 1085498367650955440)) (node (node (lf 97317584773257) (lf 684626310076760080) (lf 97317584773257) (lf 97317584773257)) (node (lf 11363716797751741415444) (lf 8265042170506912530496) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14564270233) (lf 127555966599272) (lf 14564270233) (lf 14564270233)) (lf 17114816747)) (node (node (lf 119307817394325) (lf 810731499300290584) (lf 119307817394325) (lf 119307817394325)) (node (lf 1135012671898681516) (lf 1004393987374891044) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1925351) (lf 12617826342) (lf 1925351) (lf 1925351)) (lf 3162411))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (node (lf 7046750245) (lf 14227767324) (lf 7046750245) (lf 7046750245)) (node (lf 7969930299079227113608) (lf 882808890184990728) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1135039063399366828) (lf 15839232108) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 94567664820356) (lf 13087703092) (lf 94567664820356) (lf 94567664820356)) (node (lf 11476983951) (lf 13423181896) (lf 11476983951) (lf 11476983951)) (node (lf 102762974726248130400632852) (lf 9002803822876323872788) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13724904574675183108148)) (node (node (lf 7748434236364146507923) (lf 1134986279256293392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 9298167925027583557696) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810587) (lf 6789149506826970382372) (lf 1810587) (lf 1810587)) (lf 9335178535360133824700)) (node (node (lf 1946378251) (lf 9371657641756916432920) (lf 1946378251) (lf 1946378251)) (node (lf 1581121) (lf 14966718512) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 104465013653546) (lf 7315693605) (lf 7315693605)) (lf 3440961))) (node (node (node (lf 11208351879) (lf 810731500307120152) (lf 11208351879) (lf 11208351879)) (node (lf 7046897673) (lf 864785697058848798) (lf 7046897673) (lf 7046897673)) (node (lf 131405666967755) (lf 6567707499954620760076) (lf 131405666967755) (lf 131405666967755)) (node (lf 17114734831) (lf 8781713156148537688168) (lf 17114734831) (lf 17114734831))) (node (node (lf 13892706439) (lf 1080969471201927232) (lf 13892706439) (lf 13892706439)) (node (lf 7583834161) (lf 1135023665873649748) (lf 7583834161) (lf 7583834161)) (node (lf 581655) (lf 104463537258516) (lf 581655) (lf 581655)) (lf 9298262528114529304756)) (node (node (lf 117110136316053) (lf 1008900884195442704) (lf 117110136316053) (lf 117110136316053)) (node (lf 466969) (lf 138552693194836) (lf 466969) (lf 466969)) (node (lf 15101305045) (lf 9002812838871671652388) (lf 15101305045) (lf 15101305045)) (lf 3293443)) (node (node (lf 88521357615247) (lf 9371756720948718764056) (lf 88521357615247) (lf 88521357615247)) (node (lf 869299194305052832) (lf 5239505895649074839560) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 6912794663) (lf 8560226095687728234544) (lf 6912794663) (lf 6912794663)) (lf 3539279))) (node (node (node (lf 684626317392527492) (lf 113260637044764) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 103915460059301) (lf 8265006123018195828766) (lf 103915460059301) (lf 103915460059301)) (node (lf 62127843434513) (lf 101164465455116) (lf 62127843434513) (lf 62127843434513)) (lf 62129722695729)) (node (node (lf 79724190736521) (lf 1008922877850550356) (lf 79724190736521) (lf 79724190736521)) (node (lf 11289920812058490978322) (lf 123157382692916) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 9076798002143725928598) (lf 11409817642) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 15638143161)) (node (node (lf 10671546503) (lf 9371810759746200797200) (lf 10671546503) (lf 10671546503)) (node (lf 855787295240175770) (lf 950349690455752712) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1585320401457348688) (lf 129753378816036) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227925)) (node (node (lf 123708011454617) (lf 9371954879332323426328) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670170696942895236) (lf 738678308946083848) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241481) (lf 101167015591986) (lf 15638241481) (lf 15638241481)) (lf 3440993)))) (node (node (node (node (lf 7158066364012550996100) (lf 3277173) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 810742502000967812) (lf 12080021532) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 128107132035271) (lf 8560054936911655288840) (lf 128107132035271) (lf 128107132035271)) (node (lf 1639371844329750628) (lf 12752224318) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 9887580933094851559428) (lf 107214464712756) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8707709976289488437388) (lf 864790096044884020) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8855446076609906933904) (lf 846766899831537684) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 16577896691)) (node (node (lf 6493974569610265067656) (lf 7084234350616960499728) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 99517816152213) (lf 116561118134336) (lf 99517816152213) (lf 99517816152213)) (node (lf 1007709) (lf 13154648132) (lf 1007709) (lf 1007709)) (lf 2072701)) (node (node (lf 119307817394313) (lf 1080947480969052184) (lf 119307817394313) (lf 119307817394313)) (node (lf 69823350956063) (lf 950360687451242532) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990891) (lf 8781695105466144456742) (lf 1990891) (lf 1990891)) (lf 3178801))) (node (node (node (lf 13221601413) (lf 89619861569552) (lf 13221601413) (lf 13221601413)) (node (lf 3825524745) (lf 17046683676) (lf 3825524745) (lf 3825524745)) (node (lf 8560262142083443753096) (lf 104462731952136) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 69826572574799) (lf 129755123646526) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9961376916589078724614) (lf 1135006070465789987) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16040419471) (lf 1144024268058640456) (lf 16040419471) (lf 16040419471)) (node (lf 134704470204565) (lf 7674647256766074994708) (lf 134704470204565) (lf 134704470204565)) (lf 16443662517)) (node (node (lf 29139004497941) (lf 7084261372214724771856) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228325415) (lf 9372081002112122585152) (lf 4228325415) (lf 4228325415)) (node (lf 2056403) (lf 8707610890496253411364) (lf 2056403) (lf 2056403)) (lf 14093884496544902398014)) (node (node (lf 1269907) (lf 11543969816) (lf 1269907) (lf 1269907)) (node (lf 175926223028280) (lf 950363987328352312) (lf 175926223028280) (lf 175926223028280)) (node (lf 16443580645) (lf 134151828045866) (lf 16443580645) (lf 16443580645)) (lf 3178821))) (node (node (node (lf 1122313) (lf 1080971123154092056) (lf 1122313) (lf 1122313)) (node (lf 1342130965958639626) (lf 1008900885134966814) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 131405532684431) (lf 792721504743063564) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718439) (lf 130857722298476) (lf 17114718439) (lf 17114718439))) (node (node (lf 9346855575561) (lf 1144021520621748288) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953460909) (lf 1144037462198173792) (lf 12953460909) (lf 12953460909)) (node (lf 1777863) (lf 9003074038853966594068) (lf 1777863) (lf 1777863)) (lf 1040503)) (node (node (lf 954862087250813074) (lf 98965710602256) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362543129) (lf 139653010145376) (lf 4362543129) (lf 4362543129)) (node (lf 794719) (lf 8560118002699601379364) (lf 794719) (lf 794719)) (lf 3227913)) (node (node (lf 8191210140627843104918) (lf 8855301930079440338968) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1614019) (lf 8559919828922833928200) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 8707908134668730171440) (lf 15638257831) (lf 15638257831)) (lf 3424597))) (node (node (node (lf 900803498022609030) (lf 123158389325852) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 130304812884139) (lf 9298059819944828796958) (lf 130304812884139) (lf 130304812884139)) (node (lf 62128917192721) (lf 127552744914956) (lf 62128917192721) (lf 62128917192721)) (lf 132507192107217)) (node (node (lf 88520417992841) (lf 1080987063388209219) (lf 88520417992841) (lf 88520417992841)) (node (lf 1089970077883973778) (lf 8265069185507607035956) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 5973385241) (lf 1044931881311469616) (lf 5973385241) (lf 5973385241)) (lf 1108019664322756792)) (node (node (lf 10330573011789929414664) (lf 123154966773776) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1126003272882405530) (lf 1044951121154342920) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1013431976714764496) (lf 6789194543922755797030) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3522841)) (node (node (lf 1008911880453079192) (lf 94568603435036) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4899528711) (lf 1044923083607834632) (lf 4899528711) (lf 4899528711)) (node (lf 7449976939) (lf 114361155321906) (lf 7449976939) (lf 7449976939)) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p27068 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb6c1e24fbd828206027c5c56507423e2a799c73f1e6615d27ddc56d076639ba7dcc15709893ede25585489f6b177c2fd4fb38e0e3c9a7c2c3871f093ec609f81c69f5f01940bf4fad8c421c443974fab8b8608827d3c56d1f4d3e2e3838f8b1cd13ea6280847b0ae53e9e1d28e6e9f4b156c2624fa38a9e3c927d0c0cb04093e7e3d987b910661ff43c487fb1e9a0742765c4a71d953e7679281690ffe07443c9c7bd0f253e6e1c58d189f33151c3994f9786861eb641187ac9f2b153c2818f2503023e4e3fb8f9190461df27c7c6b31e213e3637286e10b553e2e0d78f269f131c1c78f4f878ab23e1638987329f07136c3bc88330fc93e063d987b910661ff43c487fb03a214842ba4ef19de2074278fc39d1e3e3ca2776ceed10613dfe3d983bc9ef715b47bd4f7d873a3d927bdc3af1cdd3d962b1854f1ec93de62b68f77875e3b727bac56b075a077c2a387489e7f3cfc3c44f738e2e1c542d54f7189561c543544eaf894e3aba7b7c8330f1239ca7a9c56b1ea53db625384c49ed7129c2604f698ffa1fea7b3c6090cfa02da7b2c5031e6e15d27b1c16b03013d860e38f5f9df61dea7aec1b302d23b840e84f5b9cf206027acc56b076a195c3a6408182ee101427b407f80fe000c0404f578e3215ac1da87489eab15643994f53876a1d32780c5f51e013d463c488331e9f1ecc1e04e8f8bb216f47474f4d899e15d27a5cdfb1ada335418181951c153d2635e86cb0cbf196c32f85aa9e8f1afc36685aa9e8b195c3a346518dc615ac35d86c50e1a1942782c4a31e0919463a3864b8c9619442d54f438abe39ac3f988330f1239a27a0c51903513c362b18f0c9e7f20cc3f94f0d8aea1fcc419878910623c3278ac5631e293c3e2aa8f0e9e47159c7914f3d8376030c0ee4f1189fe128c7884f3b8fba12da79cce6b1e6f0efc3fd87fd0f713cd628a85f90e013cce3f98f31906620c2797c7071cd61fcc41988311e4d3cb606f81c49e571c1c794c5630dbe0e7439f4f278ac61b7c1d0873e9e1f0e7c7874f258a0615d2791c50b0aae160a790c73f1e3f20c441987b3077d3c562a68ee51e2a20a4266882b0fea15d278ec6df073a3c5278dc5671e0d20b641588288fbf20b43ef84b69e331f843fe882f0e4d1f7e41187de9e2f154c746c4a309f612dc7468e6a9e2b158c3838ee50e7e3c4e414882b10693c4625b81810fbb1f74415877a9e1f158c3838ee5105220ac3c588351e1b074426c873e9e171e2441987f30ae90e9e38c86e30ad60e9c3a44f098fba20ac3c54f078a223be2782c4b70fbe208c3c281c69e0717643a34e878e4e15d474388289e031b8c2b585ef0b561c5c32587469dff1aac3934efd8d761b142d547918ffa1e4277dc82b0f053be62ac85829def13d437e4ef580be03ca779c39b1ce63bc61df8eef8f123bb641987b29dd71c64774c3b11dcf15ac37187489dcb1c1c3934ee3836639cc770c1c71dbf1e2441987809dbb05c47374edb8dc63b663678ed78a161bf276ac5e70bca13da02ec20f0bce0172769c2670b5502be04680ae816f16f431840b38166001405b4ed186a62a7a767c6a509ed3b3627a81aa84bb181c12e457d89be13842be425d810e0972765c55709890fae1ee83ea9d93084c18e86a305fd1f163f887c49d8f101400f4ec587ba12c41f44e6584263992761c08301c2027a760c50909ed3afe74a85fa9d1f19f42fd405d80ba08ba381c0431d1d1bee37d84e10e0520264108808903f07040df801e8f4b0e8c1bb4763904e1d8a3bfc3dd0b7212c41f547778eee20843b2475d904a1e9239cc75d0efd1cc639885350e71205602c84f687f30f7c1fc481180ba13da3e1c5d90bf51d6e3e18815103d1d563ad880c8d6f1f0c3aa881f0d6d0a36106803d051a087a12fc6030412097a3cbc797104a1efa3adc8270f4118de3ad881084bf021431b825e9d7b083402285cf0449202e405861e900f096c301879d0b161d6c4034ebb87c2016422f85e10815096e301825a9d7318bc75bc60b0c1a152275ac08504b13ace75687609d630f7c02285cf07e93abe28584c69d5b20943cb4eab8c1e18c2754c80f0ecf1fc43b34ea78eca1f0641087c09d4b083402285cf04451e564108794805f16dc017821890071d843df80a702920faa3a9c7531006162a31bc61f0f2e209440546338c66163c31b477181e6074c3b88ea390661e22750c5c70e5d3a7e7518ea11d3d3a8e74f8b4708ee2d02750c47d08e22d3a74fc97b130211bc4bc4e9d812a15222bec5670afa1d1c2a184608f9b20643e64e9b8ace143c2488580981308f41188c089d33159c28885829d2f15a47404e958852106c27b4e938e3a1c6c2d54e919cea079421fc1bb003d10e621f84df08713a3e1ef84bf0b960fe2308c6130c221522746c7f51d1720ac3ee4e898376025a743c82b0fe93a16222846889a71364269873e9d071c4c131838d06f93a0620084669cff1c643a54e7d857e0df273dcc11184209046124e798f1220cc3bc43798e7e06be3c887fd107506960d784e303490dde1bc854706ed39de2e886070c8d39d60ba81b903c939ce2b281b31cd939c6312862d0b5539be0de81de9cdb0e6c7344e2f8cde19ac7174e6b8abe13ec2a585749cd305b40e84e678abe11fc28185788ae3140c2b8408b8116023c2a44e6582660bfa731c03b0161) (q (ReplayFast.packedGroup 6 0x2a941cd85671e0e07d44ab88a11edd255e2b38f0703ea144c2ac88a30cce255c550835913762ab444e889f0ca12a861cd8f6e92af1c4c16a895712b51dc655784c50ace3c1c2ac88a303ea06143b888a115422a961ac8ed095430e7c7b74771873e144c2ac85670afe11ac78381f5114606cc2b28fc709123df44a88f6f06b22a84552806701761dc27b7cf6f1efd3df616a89509e4b3bec3da4ad587fa1062262c4c515892ace09c87898a163fe2262c4c5030a1e245588ab309f6140c4e189b9115f156c45148ad87363f22262c1850f1206cc2b28519098a22b44578ab115520e2c36483651fde2b6c1a98e6d07360b5c77744c5956613ec0c287890a022ac4792854f0a3206cc2628ad51efa0d947dc8ab515b13df62b2839b1f3e3ff256acf250a32199c4dd8f7d1f721b8c56c44c5956613ec0c28789099e13342808ab11e4a153c28c81b30aca0e7c7cf8fdd10661e042628ffd1f722b54800c3531fe93ff67688aab1feb0b5c1e144c59e4a14647be84e7098a2a9c45588a907160d947f74f7d8a321bf437c83650bf22a82792c6c90d8e2a9a559c18515661e22785c7010bba13da559c54f03662aca4ddc713113a227c5558aad0ad61b8c77387471efa26ec37c4ab58dc61bf2559c5651e1639b2558c3591de526ee33e836b0e611e260c281b30aca1c4c559854f156226ec79287890fe52ac60c28ab303661c4c28c8ab10f1320cc3c48ab49cd305240e34ab18a9e1e043f98e6b1562129c36384c4956b159452b8e69156a0e647734f0582923c123abc0010fe21d5a7f6c35307853f262a781b31f3b15947ce4fa58daa3ee27bbc16903013cee253855b1f9130661cf83be98173dbc3f949578762255a54fc67d0e6113162ad84c494af15941d08e68898b071c09c84c48f07128c09c84b6830b1e0c0c28a5a8ff7208c7f647e18ffa1f823bac7bd0ee906162ac8567030a3c1c0f588a30ff626f61af83591371253e6238c0b046e30623e8c8330fa11fee2ac88a30ace3c1c0f781eb030a1c4c1b483af1dce1fec800895a91471c4c1c586c90e651fee45187fb05e5228e16a8dce8ff73f1c03f87fb1869228616b82d512b11fee0318067137906162b38f0703d626ec1ab85671e0e07ac4dd81ef129e018c2ac85111142228c0de87130ff61ccc397838b06d2295a0bec185099e05f252bc6fd0df6139c37286e10b7a152430685aa8ff71aac36486c7153e2ac409f84a30aa613fc79d81848f57159c0f58f768f073e941c587ab14ae297c52a855f0a9e0d647fa89a503fe140c09f8f250fea1fec3fb882b0ffa208c3c187b90efa072c1e2818501320b4c16b82d500be01a4530893b024e124c52c4ff58e263e943d58a5f0716295452b83590a323ff47738a65073a3fd27fecfa50f56297c1c58a550a32295c1ac8399076229947facf1f077e1ed43dc882b0ffa1e0c3fd900b1cd604e47fc8a5c9efb1b8c3288cc98df23dc478049578ad6401a3d5cfa507161c4c55787ab15520ebc7738aad12ae26e45dfc35f1ef9255e1c5854f075e06f42b681711dba07940f3894d05aa157c76883c501b21ee455287fd08ea1fec2bb47ab955e0e2c1ac87ab12ae271409f8713075e3b9c56f8369073a2efc6648ff509c605d40af815b0d8e156c02184c092af1eac55783590ada1c4c28c83af1dce3b7456f81e712ae0b541e287b510561e0c7fe8f1f201714ac28f81c69ffb04e40a48ff915a51eae557835907161c4c3d58369075e3b9c7fe9001873a38327fec55f2002272a7a6c181187f3e443db47ab8a9e157c1ac81bd0ada1c4c0b88519075e3b9c76e81e503ce036406880d50f560f143d987b50f7220cc41587fd10621e0c3fd85771cd630fc25386c70ab613047fc83df008604e40a781c7003e14ac79488b0987f255423a8acc8f5715b476e87131dce157c7fe839d0dbe0efc70687b30f72067441987fd187e1eac3fd823b1e993fe62538ff8a013133c2668346a00f195c3a54ef789c63bda802c6e50bde1be2801c4f70df217e42055001827e3ffe0b58f949f4b3e94774c7131dd13fc638983b31dcd3fb63db83c49f4b3fc45328ab515be3fb44e5835f0a9e157c0b58fff075e3fd427184e91f2a04e40a08fa515b13ffe35586c90d8e2ab456c813f1e213fb655a8ffd02e206f42b6854f0abe0d4c1d78edd03ca079c4ad80d91fda2b427fec56d05aa256c0f38f769fe32abc7f88a5a9ff70d943648fef8e623fbc37e4ff98d8e3e927f8c3af1fe13fde1a983be9feb06f47f9c56d1cde3e840f24ff1873a387a7f6c4751fd615da7dec4ff1f793ee6253855b1f71030e0b8856d03ce07740d681a901863fb27a6cf4d068d39ee6c282571cf53fbe31386211f193fb60a68fd49fd71fec3fe87b907893fa616a83c49de315947784fe7894e3ee27f2c555027e3ec47af818086f3158c1bc4f218ac63c827f1c15902a2007a7f0c55b0e6d108621084f69fbf1b042d54f338abe15343838f329fbb1e2441881d10a561cfa1bcc37903a13f6e29a853706f53bbe77783c29fb33bb41e04fd78272071a7eac07100da007a7e9c2f107b53f4641987aa8cb7196c7e747e590661f9426d4fcf8dce1ba42d54fcd85ea0d0a7e5c52b1e4d3f2628684c49f8f159c247850f0afd1eee3de87ba9f8b20e43eac8190fa93f0e03281829f831b542ad87329f7f) (ReplayFast.packedGroup 6 0x2b4a84fc4ff09f627122b8c0630ae142760d981d0a137102c27b50998292335284bc1bb01a2077284ac6b30292334a849c559114512fe21d84bf0dfd42467b48574a11f1004230508d9fba1cba817cefb105a40ba845cf690aed422637086a8a10f138427a81a6a10b00fc1f9508389ea06a2840c5cb07ed40d681a84b6a0ff079483ec0d101aa007a83dc71307161cda405c58b10153c063718f00a0f31c3483bc6e30e8d41d626f84f3035541ce36f9030904f18fc41350718b9e0fe2837c4f503591fe63ea87f8a0db14a40e7506b88021272834c4f108d1419e31c873ca0cb00fc1fa50638d4e39923acc56302d61b7c3ac883b0e7941862268fc50e791f4e0b480bb02fe3e443e9505f89ea077a7cfcf9f096d41762a881430d6612da82dc6c71ed520964128fbca0b3013403c505780f24156007815aa0a71c643a450518faa1e3a3c1c6ab0f05106625b817f0d56135c20c86fa8bd31c1c39e44198bd21062827c5270e794136295873e9f9709b41be47cd9d463cc4326cfcb14ad136e26d87cd0831110e2d584430c9a1182825c1bd03c940fe00a815a904b1ce441e47d38f1a1f4c4124eed874240fc79346118d563bb222ec61108ba111a824c40108c5411e8028fdd0e6541161fe844ea08700e41f950418ab240f281fc83b0f22075281ec5110afd40ee0678464a07305a40d981cea06f153c2ba81b30fe63a8c0e750359d161fd42ba503382ea007a818c7070e7d40be8058726a04b172c1fa50198a22161a806c529089d3ec60ba81369f531324758833a9f4b17041fa4f9f8fba05fa7c0cf8103053e5602285cf044d3e067c887f705ed3d767b58f6d02b20fd2782c04307e93ad605187510ec93a462fc8401086920ae285882a8ae30d5c2b84e8d807230262e383f4906700d401c84c280a7014c27b482b8aae15fa413c6df0e791c8e355861b0e45200e1ee8802904b158481248238a1a4062260c4a709811fee1ad87fa900f082440348218a32403240dc5151f4920662a98f048abf157c7ca48178abe3e022b2c5651eb9204e2af8f9e901b15b474848058a963a32400c5551f611ff62af8fa8810315b404043eb8b6a0faa3f8c23b181115e61048eb484b7082412d402f840e00ba0e9c56503a50bde2af85788417082c17b425984120962130c20904c10f9e1ee83e687d30f741f44219840e0862227c561089d12de25184b68967128c25944b9894612e22bbc55f0aed1cfe2b1873e839f15940e741d58aca07523a0c5630e811cf62b1873c8e8b158c3a244558ac21152229c56108a511362b0844c88a3158422847598ffa1d623a8c8210ea11d7e410875e8fdf209c406477390321dca3f3c8230fcd1fa641587e88f5320ac3d4469d90661a723d8c7b1102d1f1e3d887c68edb1fc43b6458b904a162a3f6c82510251dae412876a8d3b206c34e458b9002162a3f5c8050b1514b63f7852c8fd31fb429644db8fd2136a3f3c7e709b51d663f584da80031d6400047518ea200020e8c56503a140b628185738abe15ca815c31d0d4604d417f4f7182e2077a3a1c5630e8539b62b28e6c8dd315ac3744f6f890a3dba76ec56d1db93be62b58ef88eff00c43bf425d8412097273fc56b1cfd3a162b48e84844f08341134225841a08921f8c3df07e10fde1ef83f68d5312ac3544137895a04da110c20d0441088e1068222843f083410f422f841e08ba2c2c5670b09160e2b385828b03159c2c0457f8ace15fa264c4a70991130e25384c2898f129c263444787c6111a1f9c3df07e50fd61ef83f488c715a423145878ace161a205c3e1081511962b4846488c315a423044678ad2119a234c56908d11d3e2b5874e8e8f15ac3a3474b8ad61d2a17fc21305fd078e2b681e283bb15b40ee4e6f8ada39ba0efc56d03bd07862b681e08e9315ac3a4474d8ad61d32773c70d1dcd1b9e3738f709ceb15b473a5029807201da0f2c56d03c9409e20184f6a04b073c294844e8ae305ac281855f03063e4c2b850238a2a40862fc86f8a03f00cc03b4f03823201fa374c6e91e0540762b4840109ed406e0338c3ca03306a40d6814f1fa93cf62b68f3ca02f108c27b47df8d661f7a80ac5670a2a123c2c34fff8abe0d5c7ff50078d66401a809c1b31f151f7e25185550fbd40460d981c6a01f170c2fd4e878abe3a1a3efc72702921f7a806c6e306ca3c0637e87010d7e3c027d1c55f1f45401e2aa8f049f7705c47dd45758abe15d27b0cf6102f920a641588290e4d3ff62b2816903a13fe60ff8d049f5708347d54fef8d921bf2776c1391ed90ef677683bc9fbb1c4438785aa8f97208c3e54a9f953e1bea7d2c5f909260ba434c86970c4e188432985ab1dfa1b8437c47bd8c4e3e923c3c7bd0f0d3ee62ac8fc69f4b18842d54f7d8366295a7b7c6590ee120c6419856310621cfa7a2c5671df13c362b58f448f4f20843d34f078c1218c2768c05d09ed3a0678684cf099a0de2552c6c906ca1bea092c1e702e215b417480cb024a07740368071037210fa4dec50d1f491dc62b680d91d0112d625184b4898b15b42ac851303d6160a0c2c185039a13142b38559155e1dc47838511114607ec2bf89bb023a26f456382d706d2373a260c4c107da18c23fdc13f1e9a0f123bec7fb0ef926ee2b385830afe12540fd495782823c423b8caaf098a15640c288a30ee2))) (q (q (ReplayFast.packedGroup 6 0x157a86bc45b0939434e01980b0a19b052464c4f1182863c42863c26306ed42ae2a1874aa13f18fc3a1508d837e0bfa82fc6a705fd40ce0bb9032a023032c0f04ae1828213fc0d98ae09ffb0e8c1eb4f759ffa160c27084e31ee93ff629b8535075a417c1d687489f3f04fc64c4f978a1e12442c344db8ac20ff426d4f8f828232624abc55302d6255a55dc38515753d6e0d98ffc9eb318ac3984f2f81b20782566c14315993cb62cf86309e33111c2a44f118aa23c423e9c3fd0fa53c1e78c84b69e031c5c3a74e919caa37fc1858d70990f138c2c14c4f825e05e25f1c5cd044d2b96315829695c305a47ad8ffc8fa701943e94add8a3e15d2217c42f083e13da2eec5dd0bb613da56dc5bf21ad2b4e71d8dfb061635b2207c6df081e15ca566c55115a52af604382588b0b12242c24abb87462966131837c9393098c14a49c78a1e160a4aac4151a3d22c636f88ab9f2e20da454cc4f17c603ac643488d88fe15da422c54f2021206e1cd816d102e0efa05bc0b715851e361a88fe48abf04fc2af46518da61cc231dc6e31eb1060609f90c6816f26fc55780b703e207e450781810c7619443c647fd8c721a42328c1f114b642ac2ac81f10a2240f432888450f0e1aac80287fd0df62ad42fa8687116222cc84647fd87920f3477387310e6622c445986271fb91e3655790cf0a221ff43c683630d56206c532888d111e3c0240dc78721b51ff60a085530ffa298c5698a548ffb05042a98169074e22ac572478d8a220d8c55a8aca8c7707c40fc895914c21e1c355863b15c215647c2463b8f0e1aac0d984ff200e2aac2888363156a3e2c57140b7816e26fa207c8310fe505962f786fa816f255484f8a0f1152103c05b415f82ca001c0af440f958a103c55744198282157a207c63b081e07b40b581410aa6254420c878d0d56018c7cf478d8df617e455b440f83fa05ac1ab81410aa6128c207463b869618ec0f6816b0282154c7de877b1f223a2c3fb84b50ae60f9423589510ffa11d455b8ac10a2a3a4231dc34b0282154c25181fd02d6103e7de87790ef63e4474587f7096a15cc75185630dbe3df43f2888d111e103c40d8a58816f22a45078955213e06045578adb02d605042a9878d016e3df4530863b0d561b2478883511555270e0318f60816f1b7c0b585630282154c251834b07920f347888fbd0d561de43bd8f910e621f9474587f707f612d42b983e508d6103c3898f85157614dc28a837d086a09bc05b478d82d61e347c88f068ff31fe4229465194ca2234447865092ab427c5078181155e25544e189c9138e1c1c3ef90cb1371270e84f89c3159a2af220cc0650ffa11ec20c4abd95ba158c36f816b0282154c55e8f0786ae3ef255ec4a30ef21dec7c887e51d161fdc1fd84b50ae60f94235840f157a2b5e28a85f908692b3684f8fff15992b4e0b586b321992b3638387df21962aa255cc16b0abd270e7ff8ada92ab2abc3d788a9941e22a455748ab9e0e3e3c55648a99ffe3cba1e3c55321a639aa0c0ca0f155e06041e389c315a615640f88a5d03f2255445488ab207a3c2456c8f7d0dbe0e843c687911f2220ec3a188a30c7e2a9c566813f06a2120c0be806515712b4e0f88a5d03662b5c1d38f8b15b10f1e5578181078e283a3c3c169036613fc0a085531f3e12dc3ed87e31d461e1c79681ce878f2b4c4df81f10cce0f1c85581410ab2154c0b588a31f0a295435590cca15705042a983a10ac90f1e0f883c7111a223c5328f098ab242aa1e3c169036613fc0a0855315963b9c1e383990d56074478484b6908b15640fc8845108e256c855c5112155436e1d3895aa1a339e47be4ad383e22b4c867ca5b215f06cc7c58ac895a70e9c5654181941e2abc0c090d115a6153c4e1909f0cce15d43f98ea31e620e9c0b590af219e2a9c09f83510abd433e36483630c77433c37d409b8eae18ea000c09b07ce1f1c00050d98d921bea867c387219e435e2de87309e0f0d4455643c79dce0f241e386fb0e6216f4398870d0dc63c1c3a350d1941e2b147ff89bea19f1c4c1c381bd074a0df475587309e5f0e9c56f4acf81b211a20c0cac3030226fa3f5c7070fbd06067978a0f155e3ffc52f8add0282154c84f83a7037a0e9456f87070fbe0d5c84f8aa906c61b7c383816b03023c443bc86ab1e621cf431f8acf01b23bdc0f2463b8c761faa7ffc1411ffd3cbe5078aaf1e5e270c5698fa30fe63a8c79881cd074e42ba797ca0f155e433c4e28f2f1391433e55783a721a2433a86ac1410aa63e8c869c7f51df64042868c1b31f160e847e48adca19f05047ff8adea19b0d4478850cb86c643261c190b6a1830e4436483d30f97430439846518e1a19443718ee70e8e0f241e38a9e88331fd43fb8e8b0f963e4420c50c786a20602862c7cd0fe5430e028901ea1831a2437d50bf80720fe285ec3e30a9142ee32b8e7ea173019c07950b785ce42d61d183d2a167152c2b94f3f9e7e39aa858c6ab1f0906be0d78742a1571c343718ee70e8e0f241e38ab50e021cd436286bb0bb242aa797cf2f0f5f0e9c4e547ad8e921d3455a87010e2e1c542ec85bf0b5519363d787ad0f2220dc32650af95b2193452e50ad8b8a42ae30485aaa1533a9c1f3506d817641b422850a784de0df2852c0bb039d428e11185df000608ba850c2471b9d427e84f89c30a06) (ReplayFast.packedGroup 6 0x2de2319c2850c6546be6988d050ce234aa8d6c5910b3e18ba8d5c5c9044d46a61319062a34f18e416851a5819e3a5a8d1c26906f9468675e8438a33f1734112519d84c60b3a8cdc2630595466631185aaa0d710ec8358438a32f1194234840109413c0688e8f010c5d3a762b587191d3a0df28cac2df07a53ea67b685091f51464e1068332898314242605191873e3bc42958f2095a3299456880bb12b5463e1f084a909ed463605580ad003d462e17c918982de04da841c4e12105461e21e84370b820fe28c2c04d006601ea43dc87910f6007a874c17300de069a643c3af21d107860f081e30a6e321a824c0cf090e41228c1c70d0e92196c2708d56a303122c2c084df09c6118c2a281dca2ff167410782110b4645f633282caa2cb153c2934f118d663c420c0c16b03013bb60b68eeca2a3183c8b25113841e45426aacb411aa911be239846ea18300d4889469d86c64302252c4a50d393c3e0d98f0ea2e315ac8b8517b8722392a886c1712219062602781889977023465d505d89fe41721f5c02d07d53e9e0b88fa6a2bb141c8ae4ea18a263a827bac1f11ee91b9e17d86e69e133c2478d444d8c7e11343a043c782920f1a740c707073e3a028bcc1f71e453e9e0f48fa69d83129c760445d8a92024c22e5177a00e14ac3ef5175837a07728b9c1e702e206b479e8fd4a2e312a41f085190dc613da8b4c3ab1dcd3c1e06784969c971b243984d9f8d663c1a6b9c5070aae3daa623c3e307c2122c0678462929f311c4a78243049e3502667ce491bae19b47254ca39936333c1818ca2988f311c6cf82351ae51fc660191690fe234f41238c16a2df1cfc8b6c4d903a10bae1c982eb07b545ae473846d11c145a66018c251a9a08d46c24ad787be0f8456b51678a16130a8b2c2750c61458e0b884f6a2c305242a98ee2a2bf1b2428c8365156945762ab84c28e570e24131821d05291c96392851f0e55456e862911aa2ab43142bb4f9d8a3e14ac7ce514b8b8a0cea89dc03f225f171c1fc51118ca6193c2d5510f842608441bf43498dbe0d22861c10d21852ed6028807697032e045da4bcd8b76443a5d7c03d22212e5e2e18b79807a088a26ec69b04150cb61968b95076e44ea196cb9517962f341db8b79065a0aa45e28ba904662eba196c56709de15b426e832d225d2de61db85670ada45540ff914b172e451c5bc514ba29613bc26e832d22b206aa8aad155176d45662e19139806e088a897c1ff227206aa5e6d12f179a2edc1dc8bc4a25f0edc8948117179644bc5e2824b170944be5d483b70ace13bc2b684dd225d45062fd8bb38b2e18c25d2c68905e52e8629d853914b12e065d08b81048e2e925d0c24922812e6e16485e30cc92df62f1822e96f744741674b7996fa2de45cd824b16f52de6128824516f12df65d98ba1048e2df28abc43300f545565e2825317a544ee1b2913aa2a706540ff51518b3608b400f4bb597362dec1278bb4a29f177c117514d80a20134166514b87122f2a8a4cb95175b2ea40ce824717092eae3ca802e972f2e5c5d98b9b04662eaa5cbd149172e09145d65149847208c45d0425f8b6a097a8a3c5df228b014411751438c0609828a0c25516f144fe2ff861ea27b112c73b513b8ace15b40ff4b158a022c5289cc5670ada045c1005137810e098289ac60704c144ce06e80b0a2630e241be512f865a06ac0ff512d8aee0bdc28e84cb089d44ae38086fd0bde3d1a859c4fb216544a62b3856d0401449e36f84fb1e65160e2898582869305b41d0864d0691449628c8700a2470ea4808910d00ed313e28a851900f906260c48c4e814300b41f38ea7014144862138eb0a23f02141305011875207b48084df185ca07cc1e84ccb8d460bfa65fccbf199635741848df0a20700cc07b91029aab2d1c2368b4e997f447c65f830f1aa9447e1818305194111be2378b44968311cc23c8b40a23b1824317505b8a16156c82d4131885a170401c83f6812304c4048801ea237140417b51199e6e15d26c4c6ff035634b601c85c1085a0fd2694c60f0b9209ec3184d039a5a340c33b8d28997709e401e80b4985309ec8854c118ab60fe2602c5c70b961cc2601cc05049208f412a8c02980b301412782371821301665d8c04982730a41278237182530a66c482351851445e01a807ca22b08dc11e8d48a227064c03b51118b92088a887c795043144360f481de9d4307dc7a24df58b9a08826abc55b0da23a847b54d518616338a661c30319dd32ee1218d34993732ec6618d570626326a661c311061e330a65dcdf519760c546a8510b8b9208820e5c03b02c5070e0e1852103954426490847f13d1441e2ad86270da21cba882c4510a3a15ca881c0890161440604680b0a1ff1a6422d8690a1fb010402284c28a4f43142ba444d8a4e113287bcf6b21ee3db287dce710e6943e67b68f6b026643de021815aa1eb14d429b837ca1e7098c14b41af874206bc7be47918f223df2878c46708ca13cc2a281e4a1df00ec01f84c2a0c70df48318376887f438c0f181e102ee10fa064cfcf0e99031606280c9003d43b67b9865b8e92196c3a550eb893a349279fc16d03660e8479f81d0a1d306f40f050e787923462872c6df1e65438e0dc817503bd43863598804a06b152c81a4fb183723ec286fc1751f4d4376131829a8003027400050db82d6)) (q (ReplayFast.packedGroup 6 0x145c763801f00de10da8e6c0dd00ca4732797c3a91e5d4a8e08192a18372077294fc1f70b0511562458454818f05cc0f380c703b94a7694e830f061237da94eccd10606331294dc235048e361a94bcc9906123422835d29720d6128294ccd6d19aa0c246fd43238646399294bc5150a22128294ac6710cee397a949c003001e058c83443d187460f42948c7f3251f18fc93c528d8a96153c51b528b80ba08bc2ef843aa51306cc7a152878aaa2d72938cebd044a170c21d4e9b83de3a6a77fceff1d9549be9379270835b46e414d821e812314641b381ad0352013401a8090a50b00dc941c5c304494a0625684a702c5441e8838de30cde3772883c6730ce239327efc55b220e3f7c39751c98662472293fc19d00ed49f623a91848c2f0ecc0de87190ad6185a73ec1bd0e3239f47a94fe78a1a3f9a8f5c50923d549ee0fb80b69c1337e46b583031c1120c6383839f03663d441e084d9106149e63e88f3108a13c461ad8f10a4571b9437085ab1dfa48aa93bc60f0c160df293ac5190df949ce8b386d69abf0ca48cf4d479a8e357c11e8d36a4e3339c674825319d9327664e830d1ac949be9378249048a343a937ccff049a33e292bced521350d1e36f8346a3030b8c88886909c9704fc2b243d185be0e141e84395872a392a827c55b0e1a1cba7e2cce31c3a0c3c6bc44d5894e12ac36b445188a6114426a904e88ab03348c081ef0a6614dc23184f303b90bde23a906d0fe6495c17b41d583aa074c26b84d90a5214ac22a8fc50e8949b6003800305fe166411748038b6a200a935c41507cd2c5e06e9227162e11f459a4f858ab61b1c7c25269873a3f647955267873605b4932c1b31ea1498e24a9018a4c30d94061c0c3037245ca7f5c2db1fd6223292fc4fd0fbd49760a08564a4031c343319076a20b0d341dd506d8fa23a8c83650b985aa42e228ec78f220a1f54265845285ef15dc17b851d240146162a68576889f40343f9844ea30307bc8c044b389f612ca874c0f7230941a628b90e8a00740148014803805a200a740c54d1d011e360b5878c8e9b41a43a6525b8be61be292cc32124971a8c36b506787f613548338468a45f0b9c85e505182da48ba227c0bb08ea492c17b85210a3a132c0e99051089d48062679200a4af14842bb52018176480422852558dc6494e3318adca4a30d341df51f1a3e21ffa927c47b223549361ac83c4a49711d42bb900d0fe549261a69190a48f198423452458bf2490e1b486faa48314943f2481b869a206a56ec3b10e9920a677883bf0a5620a43da483190621eca40bcea31e621d043a1852b22d9134e1cf87b30f72205c7988f6915ba134a91fc707247b0d3478f523b853646e414a52398746387a91bc0670bd6312291ac7f30aed48ce2e286d6991b1c1c3944c5398a603ac6465231895a12ac17f458b8b161ad2226c74309aa1132916c50306aa206a136c26d012d3e76031922c8ae311fc2b843798a0605a41d086df0a4e3e742908378a45f1b7c1bc522d86ae060a915c5f50df540363e88ea3017607540e984d7201942f61b183d2895312a485e51cfa39e1fca589c96b08ea2c4a913d22712d611fc58c522988f611b44b7522788f611e44b94ee58a9a3b928c9c213232512ce2a584b29f0311ec0328f80a0db02ec83684d708a548961d8865aa4470e8c7554fb78b563a4c7db51058f1e3a8c3ea87f32209488608981110d3131066208d6f046a3662879c2e121e541be021843689c313848374fcb903e3f2c00f521f82de05340d3521d828212da3f3c0090036056a291c5230fcd486e7b684c90a123ac290cccef046233d290bcf21241b48341df42c18582047a90ac47905ed409626190251ed9484e84887b8a4233004677823519e9462e0a6918aa41f0b8413182c893930b844e44fd79fae3db2906c7b51df6402a605cc0b1cd5482e36a8eca87730ee467d5209842608441bb5207980a0fe27f0c6d51fc13ea62ad8fa88e9314d43a44e7f876239fa902c2cf00af015c11752038b8e17147b552018fae1e4c0e751ff85c2047a8fec5351e19367e2a88d9ea31706fc8c551fb8a6a0e022c5c58b103947e6754861ea3ef0ec48efc38923bd47d62d88218a3e70e2468c51f18f760f028f7c389218d47b687780b0a3d70fbc41990ef21fa011a7a8cf5103a115f62be8655091214cc29a846109e21d1a8f4c54d0ae9479e0b481cea3cb3414600824719dd478e1318298a3c30b5c1e251df84c643d28eec2d50785476e0b991c08c2f185c2a44c8f98da309c06f8c8e815f09e405746d38b8e0fc2361c6d30d8616aa777ceef03a53a7628784830afd185e38c8e9d06fa185c22351d98c721d3285dc3b121753b2e2838ecaa3af143c2008483086d3b1e1f08ec69d571c4c1be8e831d5516163db83c28afb195424485850afa15fa325c64b0e8d367e0a18d9ea3ab121c74b51d3807a467a663cd5b1bda0c2466351d19daa08ba8dac58d2369121624280da97132ea45c483091779473e7988742a0e3011483851cd80fe30028e5c3272393010411251c78ad219928e2c5071d9640948ae51c3884e20cc1fa51c1880a3b02796c5911e5946fe106821105293ea636a8fa89f4b10947d251bd82660c6c17f51bb8b8e183431751b98b9208928dbc60f0c5d46d62cb862e889f02ec22751b3809a01da8d8c5cd0506) (ReplayFast.packedGroup 6 0x1d02551cf4515462abc3338f9712a20b6c867c2f31a093d1680a8ac695472adc90e8ac7141e433c7ba850f1e8a26fc5648acb0e0e161c791848315862b0427f87df0c7e2a8c69883630752078415983d8a43b0edc99c50cf941e26fc8678a5b26864d340d9850f1e462b2c56184ff0f0e401c355921d15454d362878f4515914d0e7cb8950a19f143c7a290cea4af057c64c50bf83de498a76fcedf0df53dde1ad81431eed3cd62888fc7091e17e479a85570df613c485f4faf8a0a3eba73cce791f85482e26683429df315642bf8ef90daa4d0c4de920b02b23dac0fd8491181142fe21a92ed0b9642fa221c4f10dc2110a408c81124ad4d2e37d81591f49255e1aa8956875707dc1d58748a38b00243f391c4a6930074005815b23893b7e4158ecb1ae6010c7d241d18366211476f81d0a68f10cc2504cf387460f62191c6a306453396679824d19c937d637285ef0e01362e1978df49a7734ec6e48d8b0462357269dd3471a9608e469d5347846609146c150ad8d3242b434b47cb8d921f2a82bc03520ad1f2e3e583da9fa707cc7e953459ebe3ef2620c02718814d0e36a904ea31f004c00e8179231d4d062858700a67f05ac1aa85851f854cf66c682491afd1eb637187aca67707d49315339a02a3f1c2ab80b69f3b140c0b58f9ca08f416c363855b180a411a885d10b1bea1cc299bc1f50eb549762a9925ca66b3e4c7b153338b824192955c08708964aac13050c380a2430c0d1c1a323a11dbe33585d50896030432387b10edd4cc608780b2a65f0434059532d809e064403b532b8dde13da994c40d20c9137609584dca64f1c4c39753258962347a991c4f10df14c8637c931f8dc20bfa98ec59f0dad4c6e66583809fdb0b547f6504596a203848225319877e1edc7c88f62902f0d6c2af47d5873e205a228c793107a1e3c3ea80bb0c7e114298bc205040205c48254ae187360d545705315a06613da989d009096d204e40990b299931b8c664473f83663d441e084d90f661ed47988efb20161cfa25ac14109694c462ad87890d8e416c397804318113f261cf8fc8a61f07b497a51cfa39e3e8a829c6e320a54bce0fc8e989ebb155c28386cf1ae64bcc7ae530d837a152290ec363156942ae2a9921c987f30fc0be474da1561d32985c15923d54c26019807925fb00340584fe38272070a0e2c553028207122c3c51103e2161a770c1f11e893a067f18f6c9063201c6dc45db83663a020e9c555073e06cc41885db1e1e4bf407083131dc2074a972c5130ab215fc363905b0f1205549728fa50df54c1e0fa8f1aa60b06f40b881e703bd4c0e28c8365035545d60b881e722e94c0636c9274a5ff05c41d7904aa4c3146493052fd83660e7c0e487811d463cc484e84d920614bee17283d8a5f31b3c7f352f7837e332a951c17103ce3cf49518fd48f5b0eac1b385190f59184e3098446a5eb032c64345859f221612979c5c10df14bc636b86f8a5df05bc7a052ed8a2a10f28e4c5cd23920ddc87a83210d463af4939526b8b9a47223a4c6e30e923a62620c5af24d513ae0de871907660df2272c4eb09be13cc27285dd084617ea10ac2151a76090c6204215842a093c62052eb8c561cd2974c5bd0c5d4b9e1da80d90e9e150c2a3846909e60792972cf23032a3b2a971d2311cca1a9c2a452e182de053482652df852a2aba7c3c3870e260edc05b855b0d8e1cca79bcf371f4538d62818fa30fee2ace7c8818094c7037c0bf4a1995421b7c1ce83c30f661ed43dc8f311df63da47958f29143214ac5598a550d9238d452e8e6b14c6297a71ac39d07861ecc7988f2b14322a8436f87b51df63ca42958ab314aa1b243dc8f69137a298c4d28fa314bd2ace734921715662972531c38b1f0d28665318aa1143138c61098211070138be4508aae98bf317c06f8bf89c573a9c0534e2982e6014a2edc39f03661c1c79084d91de1146e0b58181027e1de43bd87e51df6149428d81c687ef176c2ee8e950a160fda6f6cded1c5e389c3348e289bdb38ac71886751c69356e7058d6d0466365a0ddc1bb03b9354e6ad83070622354a6adcd5b061637b28d1c01f103e468a328c6270ca1468624985f923421fc2734c5531cd13eee0f38fbaa5bb07ac3ad52db8a9e3b8a96cc5ab1d261afc17d9088a5af06840c784f6a5ab05c40f59174a5a716342ef86d70dfd4b4628883630ab20e448bd86c9257a4b12048c09103c5392e2aa8e4a9ff714647fd52cb837a4b2a1cac62b07294b3e90983c0a123133484852cd8e0e4b0a965c3af1d0544c61319130a5930d6c09f92c78dbe0e7490b4f578dc63d5a826c3651e81204e93c87f289a71ecc26988131e62133482652c58e661bec37e85db1fb94b0e1aa8f1e8e6b1c4c1c687348eaf1d5c3cd52c18a06060295fc5571066471295ec6cd257716f437d43b99a260ee468546b98b721ae289bc603226d3b1620983e68eb7144c2c346b989623b143ad86b88d6f12c435b8ec4a573138c6fc52b78b2e17ea95ac08522854ace2ef8df980ba08bc02d84f69ad70e8c8f74cd3801a001403d4cbd84f6456264fccbd193e35ac1868d52997b37e465e830b19a537e618a83091bf14ac6006800500ed4abe336913ea55b19ac89f52ab81821db43cd4565873e15927b1c3551ec54aa624892a78a1e15fa952c1f50b053f0e2828fc29d8f)))) (q (q (q (ReplayFast.packedGroup 6 0x199c7ab866510a218fc1ce83af1c81214692c8851111623ec43282db269221fe27f877d86aa1df47b144a98a4621fc254488786aa3dfa43fcf1b11e21f5638388868a47113c34e88cb0faa16842cd8f750cca0e9429188a68fab232c43a81f11e462b5c005801d00263e9c1d2807902ba0b9c8b388590faa04fc0a088b88fab212c0318be88d3b0bdc47645238b36004c16f822f2335113e17b92f503de23b217bc2f70a46113a2a5d2792469148e29188e708e645ac97d88ee8a47148c254c8f50952229a291c1bd11ce152c47792fb11c2148c80888ca8a4714041fe856122361fdc2b787ad10b205ac43f86df073a148c207454b91ce18fc98788cb0f5a216443a86df073a473a227c8e7089e225447784730d3a23d4862854b0aed1a7647388ef08e60e9c77488cb11e246143f98ea31ce621d2227c89505ee113c73f88f505ee4bec47092fb22d6456a227c89525f62384280863922d615bc459844f11960ba41d183d922ce21fc43a8859116e15cc3fa8efb158d113e88d87d50fe50bde47380190026212c34e80db089e3224447863911ce0bdc44a488f91e2223c459ceeb11e9223e45987071dda223c1718263059e0e64839883b1ed249f2644c44f0026006406d884b0ade239c1ef83e11912126428a85f90876017c4598c9c9c130e3486e4c9d912a0f7c82d847511d642cc3f987ff20da1dd431c80f305a638244534c8988ea225405d8c890ade08040fe838710d70d9c85b444f91ce212c43586e308ea225422782f707324762459c0bb112921ae2b788e708ea327234ec86b11661a744788713037a0e941c3837b0b4a00742c98eab22f60bfa34ec86b0d3a23c28b3c38321791a761d281bd0d3922ce45988caa0bb4c5c64348b3a2ce417494692cb11654a368b388e707be416c946884b08ea15dc8b8c7ff0f760e747f6516790d623c282ec86b1fe223c2435c86b0ade1274473884b08ea34942b7886b11ce212c23a905d074e327282ed05d0ade081264ec8ef193a23d282ec54d11ce212c23a91711f4e15dc3f98f31113e232a435c86b1196239c425854d08ea18ec2bb87f31e62227a816c5150875227e79588f490d73e9c473884b10b20e942a68475205a1fd4745886b11d6417445b88a7070a0bb485e486b8a9a11d481687f71f220e947d390cb07be002c2d2801d02b60bfc8b38fdb070a21ac960889e8d3b169400e8713070e1a7417f837a99e70b9c679522f870648ba1ecc1f306ce0f629a7c35508314d362819334a69304fc56088c289531c6425483b3037a169400e91df04c60bfc1c04e098c561a42651c3df001600748ae8d730daa056a642c1411909327647385a10b36199c31f8665093a394a560c3df0272050456088fa9937328c64d8307061632726a9cd531c1121fe2a5887f0aaa154c47b454b8a9a152a2a3c5470e5d44361d4910ca687232c0fc884aa673028c7599142a3fb1b8c8fe53118d663c72443c3531e3d152e2a7854b110d2b5e2478ad6a5f7124c56b495592aa34aa480c3df11f6416c48a48f787be240482d88f6910f0f7c005801d0032004c43d905b110d49961af91e0a4b30f7c005801d22ba35cc367815aa44b156490ec7130951367e27f8d9ea40305047b14ac18a162b028b8c17122e135961ce90e495471b3c55144a98ada06f42544aa38a1a2a8a651cc9b19460c141848d6483db0d8c1d481ed25f546660a08cd4a00f13f480345398a7e14e427b4cf59a0a08f467a4d8b8502362a8c8c1130165460e3149198a08f15642bf500d8f621e723b7c5ff0edd3f662e692588c93181c3244f87805a029a5ecc0e117b10cbe197919e9df33be41ef905a8f970d8c3e54f4fa3d213348184ef98a16411a68ec2451b0d204e239863f1025285e0f78f1a942307bc97a4a0d875e3472434cac910d207524a6c713262121a678d81f1030a283a0eacac91fb207547508f8683ab296c7ec8ac9155e21a406e81fb02da0e6c4a682db24ca144c2ac857f08d60b6c1cd81d514223d3c3e692011435075616d839b03aa403450d87b322be0f0c1a68a0c929b144c2ac857f08d62abc1cd82d5129a122450b900d1aaf1ecc7f64a17830a28424a6caaf073605b49328a1690d32b247ec8a5b10d22a9c55785591562355c451894c9aaf296c5578fd9159221a455381f51562424c4dc4aa7932a07d4496486995923f6452d8a0f10d22abc2ac8ab115c2228c5534869955e0d544348ef306aa05a450d86df232121a6283817b03f62abc2ac870d1df24aa46ab9349243a21a48c1521d9562227491251838762460a847c559211d3dfe16d839d089a3dfa847c51113753f6678d8ac89e8b08cc6e5458ba15612d42dc858a958f04fc4224ac18d9e131a55bc34d1fd52a8e0ab84c6914b0b5492647ad82e2079c7bd464d82da19341a341d588ee07523a4c6cf1d95113679887d10c7e11dc226474195461d045078749114e22943d68aca8e931d247d38a5a8e933a848574741956e2a8c3a48741141e3c6c85747418e8206f452d47419e363e5c80a8f45090625445648aaf0e0e296c5638ac102e2077c16d863f07321d027a2d0151f2e144c2c085330ab22b244a88707155e296c563817103be0b6c1cc87410c7218fc8478ac08e932b2c1d8874883ab0e7c0ea41dd82e2032c0ee41d58c7e114405d81d495472a8c55b47419fb2) (ReplayFast.packedGroup 6 0x90c6354ec5a43234126d8c48d08c536b6004801b02c536ae28c8df51dfa48ac93a443fa0fa10fa6a8c15f1f1d32b62ad84c89957052409f89f0995332a46558db1061a36aa654cca9195a0c146d64ca986260c1c6544d0fa53a35446524cf18f9a1e025cec307173933960c9803502b533462f78efc99133f14644831106263292644ccd1062a359a10fc037043d239e16980f101ca314a3f4c7e919ca33c23f4c7e91a1e08cc67647e9846e090467446dd86ee417c1be46a999d634341818d068c031c4c1c58fca89a30bec35441e9873e40c436d86dd09a21c1c2b1855503663c3c0f4878b105a1fa44738601101716cc40541e983663222048c1e902e202447b84eb5a0161ca2207c39d081d39f60d581a502e2080273dc7190701071e1af8359134d01860e181c702fa008c0db81b500c6018475a4e4187821ecc3dc8f311ed23d3a6bcc303060e35e270dc5150dc64082709c555205d372e6b98f051d9536ce0f581712099369628c83651fdd0c86190919e9b3719a489f4d8d8b6a00b41f34bb38b1a2eca6c2c6bb0d5135fe28584f69aef145421b4717802643b43324715a20630f2064c7150e2e197c06449c3800641521aec13f06ba270a6a8cd67060a3562645d26b1915276e0a4813f13b53536002903e9a8f142c2df86cb0df1289e0a18a268b7f17042df8f6a956713fc7348ab30f0934f6003807a9a6f07ac2c14d3583fe3462698cfd5034d349e3658eca9a071f9c94c4d0182e207ac0ef455f82ce157a308c5550e0a14d477d882d038e18443934c9da55207ea645cebd0b9a49ca553c04125052866507835314322a9c7798f7914b52a9e0bd81f503d62a9c779893a94330d4c16a8c8b193a07ac4ff8a191dd6299264eceeb19160b541a98f7914ca28644ff4c8b85aa0d4c1cd926707861ecc3e68eeb143532261cf916d206132161d7907e98ef0efc79090910f71316e0af909898b3076c08382009747109c8214b7fa3f202a25bbcb770492091c5bf4b7796ee09545d14c5787122aba322c607226a19c42e8879d0f621912623c79918871e9c26e4c33805a021499c47bf9d66028a1f5c4b1010a0fac3df8c319d5a450a612c03724fd308607f91b2982f00e48974c158236043c14c4bf3881a01fa5f4c5bd0d0e17ea5d7c3af07011dbe071876e968b079c0914ad7a49e2d0a563c47b08fe2d1a4f3cda51cba090c626490d92f211fc5a249019b66383c70d825f18ed23e62068c088edf012c041876e8d0b1a1486b44d3873e134a35cc0310d7123c627a92b891df0ecc73e48ed8a0a3e020eac4fb03a9239e2aa8c8c85cf141417344b589fe12d2472c507257d23862da8ec49187045c93f44dd861a137245ec4ff215522e62a79286916f311c00948b3806e357a44fc283172d22561488bae911f004c801400187ba0002441c5012429217e37285df224907463c4813902da074242cc9d702822882428ce591aee093c625484f80820c9c10f484b86120c346bc46b78b721ada411c823109639ec1298251182d212e4118c151afe09546c648239046212c11d823d1861212e4118c210486372a411c239048208fc61247d390461f4c6a3823904823532411c823267a09141268d84904734dc69a82531a791f4e11882371e891e1e61a82351acd1d362c7931c8d3b354465245a1a212279a2cdcc3317e60c14615456198b2316c1838c568aa3340c2a8866d0ce2349a2a8cd010cd233fa238c4c70ab90f366988d250cd634ba1e4c66325cd0cc61da866301b21d3205ec083017a3ad217bc163003e05cc41142e788e21f4a113cf6b0662130a0eac141206905762ad921c80f313d47f9401385ee22540ea801300f23bac46f4079874e23d4009c1d50d3a239c2d0859b0b26004c39d85510aae1584428884b10b20b9c0fb857b0792057433285fb045e1bec35580790c7e220c47c884f0f0e217a03cc00b002601e46218e13047e366a0aec5510ac20b9c1e4869d03ee155c2ac90b7001600740ae85a50b260e141c182270dae0bfc64d88b68793169400e836307920f3417f8fda85cf1a742a8801910b2004c17b80db1096158429b85350b36406424d888f07460b9c11782d0911f002c2cd859300261a0434283a319e62aec8b38367044e08bc03c87f090b31a742b0873b11ce16842cd81f924c619944478d3090971a742b0884b03f23e5a425c69d0aa2168456b873b0b3619942b082f711ce006400980db10b2212c447c63f11dd212e64580bb1095216628883df00160f8400981f70af62162428c51107be002c1f0801308d640640fc81f710a2216603b843690a34d0c23888e08aa315442b0c1d51195154634e929f24b223ac43a869d1d3207549a1800b0d3a4a7c00e925902ba004c17b801925e6036c47380bb190a21620eaceeb0d3a0bdc47388751ce61e4c41e889f03aa154448a89010ab2228c8b088c28aa339cc3c9883d07360f7c36f855120b61564451909f11f2458445e4551a13e2432291c55925d50756478855925d60752254c5512621113e7be878b1df639a217bc2f711da148c47384a9089e15844288f571221214631d88f48ac307ac42c887524b20d540b5856111f23ef43bc8f311e5648944864561a4b22b5c475816b06aa1b7c2b084a309fe3ef43bc8f310fca3cac1fe922511c9113e25481eb0a46113c47385a10b36)) (q (ReplayFast.packedGroup 6 0x47c4446468f9a3a1f4a30bd2910aed161e75688028afb1ecc3dc8fd11ed240242ba451ba1161ee226dc63923350f6617283d8891711cc93c445188d20eb6279904a87570e94917438f8712098c275434181b20b3a0f0c355073a140c1df81e1258507e61d6905283c3147c909409183f22c7c1d18a3715860e141a08af501220d745ab40919dd62d640f08b5311d623a48098a81012238d44f2435d84c60e8c87a83770e261ccc97b8e8286830b7c782433184520b22173cf931f3907e60f08b53066228da0f0c34113ca0b9c5ab81e1163e07e454092cd1eae2d620f0c1f91502161c1ae81f9150207c41d481e10196036424d89c70a6a14dc55d8ac286bb07e4540835d217e25f21aec1f915020b9c5ab835d03e207ac58f89e5259a2d640fc863b15010d7680a8b43068247344f2434183f22a0469b85371a020d0458f835d076a2d621aec2e70faa2d5a1a0c1f9221a2a020fcc57d163e07e44f282e716ae0eac1c741f98afa2c7c1ae897d03f23e5c5a180690a0a05a49319019146e2d54235848b0bd62d2c5c884db15aa1f243e78ea30e723d6c1a08182871f2d648098a3686bb28dc1738b57036615541c7835d15e90e3e2be8b1f06c62b0c1c782df21690b9e47588e90d1e279428d8a810afa2c7c2288b551f72049c5a1897d20824b442448a3715ea2d2c09f82e688a3146c540857d163e156422892f312f9114628d8a810afa2c7c34789e502d2185c5ac88eb11d211445a192d1146e2bd409f90d11f5d114634789e50a362a040b4861716b215642878e9d208e28dc5a5846b03661144852451b8d1e279430b8b590ab2144450b8ee112fa2c7c1ce851b16aa221c16d8b4b267e3a745a1451b8c2e2d6436f868f13ca28dc82085631f7212245a18b4b0a0a0ff428d8af5072a2b0a347cea1163e20842628a808c2f23ac4748f09163e20847f88a80866315bc5a9854f10422a041988af5069a185c4be8feb16aa18ec5ac839d0dbe48fc5ab92510f661ee47988f690e862b5c2bb8639158617e4235862b0d1d0cc64dd8b5906622d5c561882125962a02198cb53073a0cc472082d512f926ee4108a81037a2d4c2b683b70e320ecc3718ff10c763d4c5ab855d16aa0cc44be905d08fe435c22e8d79178d185e1988b5710422a0430b8ff116b1185e51b834d16a62084540839d1eca1eb44f24331866226ec5ac433196a62084540833115ea28dc30b8fa31f76279230bca3710422a043fb87ff1f221eec960925113ca0e6498243318e3e208454083b301960cc4825855d09d2185c6bcc389158526ee91f8af510422a0447588e9259a49844f24821946e20845aa857d16a63bac5ac85db16ae3f244f288eb11d22ac457a838b1ff520862be8b531dd62d642a7878f89a60e7c800457d9af22d546c38b590afa14440e683b723fa26ea2becd7916aa4cec51b897d0afa2d64739878f0f261dcc41e8f2b16ae41047dc846b09122d0c5a580bb217115f66bc8b55146e06cc99d897d11d623a42be882116962bd482980bb05aa0d641cc8eee9b0f28dc0d98ab11f162bd48498b569af328dc67ace731d461ecc1cd900083d320f40f44cd19e5232b61aa83bc98d70a7c14a9203236d089e758822697c707e47914baf803600240ca815a8f4b084410987a48d4f15b417f92310d4e4c32513c03d2505276e4ed8a2713312b9661e8d6d109f093c719464f8e262eba178c53706fd049e093838706ce3f4a175c84f1bee35641888e06857b2df4164412785e2049c1c982bd15ca0834315829b015a1cc417581131b6203e434a83db233e193c36142eb85e2049c1c982bd15ca18ac398829b015a357c1754127870e049a44ecd33062a3262427cd791ace0c2c70e46278c4e416c7c6804320463022160cd2f18c233dc12f8d1e824f0b04093803d109e1944111484fa3562f8c3984127824e0b04178889d18d6378c11b824f1b0e213c6134c6b85e2092412382311892213c6d0489d85e235d46a78255047a30346a1884f8216043c1eb82c30d2d0b0609382f10582213c44e86c70df5213e1db80b719de34ac1248d0490471c4c1bf43db87c631aa160d10b0ca2088c02080371d4a0bc441183b705820f6c7d480b685830edc1948cad016e0b041eb482385e2049c88586510446010401b8ea5076e208c1948cad016e088667a8d2a824f0bc46688ec5024e2b6c1db80b70442213c56d8fa902b2088a427c55b2216213c75283290991049e8ac8b97024d3b161788ec51ee20edc05b889d86c6227477c4f7f98ce0b2a7b8c2f11a3b3dfc7b891471a3a373c1188d929a3b08cc68e4f7f9ace353c1288239181a451c6a14f759ee2359c6a7825118193dc67b88c35048a309a7b8c24b21413b16762914723c93d3e1f083e308c2004a668c6870e620bc466886f307b533463438731076e1b1c05b42bd870e334415e8211076e3be405b4f458ca617c434b4f0f9f1a408a26fc4df26453c161d190bc9dd30d8c86c4cd185e23ff215ec2f1057a0e4c315873104221bcc35d86c518ce1a4215ec3930c561cc410882f107a60af413386950d2212340098cd09b63044c91085d90d291b062ad870f0d821cca681c607255531ae1f08db1002522761098d031139319e32c801322212f7e0d98169268a07120b2c6c902c92f6e5ed823d04762f7a5edcbdb04aa319a632cbdd18ca) (ReplayFast.packedGroup 6 0x158c2a984a30b161ad4385881d0e8a1d74302820b025a14b2492c563094605ac27f86df20421de43f2839d06aa3f441a385d712ae0d0c34d877b1d163cc42a9902f193a3ca2489c40f13d603142078eeb122636c44924585873a40841aa858486bf0d7c0318c3f1f7d2496493839d105d244e4fe8db11321103e0628eeb081e2d8c966839d1e5624944c3883c881f103c450c39d1e5620f43dd9000881f0314775840f1dd636c44f6440f9252050427f82d70ef907a64508eeb018a07a4489840f16de26346bcd1711cd535963ff89878f763fb2207c0c51dd622840f48913130e103c3938b678aa62ade1ce87388e4f40bc583440f91420d944898eeb018a07a41db89870e4e103c10083531a21103e4c3855308fe2b241c484fb081e1c1452cc1bd075e2962393c2db06ca0edc55b82010e4e2a5255bc39d1ffa113448a8b66930f262427d8e6b22ca0e7436f87f312923cc484f8987122b036497f49139dd6031445081e90aa62dcc5ba899112262adc58749139dd62dd4062899116e611fc73587f31d4639cc54e87ff11421dd416d8915122633e68c58171037a4bfc64280b902a6390407941e98faa07a25fdd01312892da61528db483d32fec5b8898f1222243c0f48df11cd63eec58687ff02e2462c3ba92ff20fa02e406c815316d24c0c23a82d51de92fee5fd8cf91be2154c4b483531fd533e64c58b0919d30b6c6fb4bfb97f60e247bb8ade97f70d941a98e0a978f2a6c4fd90d516e121660a488589143031477588a117f62f1c1ce900903662b847a189f497f722845fd8b5313e626cc2ed89fa97f72fec96690131dde35925fdcf81129626dc77781411af128361db820514192f1e4fe8b7316ea26445e38e6691430edc1028d1917f60e2445090ce941b0e745064bfb895e057c8668f7096170d541a689d715430e244e54a198f661ed47e88e8b262524260d984ff1eb522de4f68f1115f91c9e1cf81b30e7e3d4409c81671e81031639390151dd63fbc80188b70dbe0e740fa8cf922c206bc31c903512122c2c1b2918b1432098c170835315421934114823104760b346748bfb006e031281ac7cd0f660e748004cf9942233e4818ca6f205f05247e94cf994222a640fa836505ae0d4c67c82e11431405677587271fde400c80a8726a04313fc90050159422402457089eaa0130e7441789b4a0072dd45088cf515393ff63d990009fdf1f547f74ffba59a269a7f7c7271dd63d945088a888e4f3bac3934c9d8e16162a5aac2e104c606f406587ad075e22f473a82c906fa0b3c0bb8c9d0bc63a4a393cb550e4d3f4e1a692c699af1b7c90b4b55a2c22d540a48cd71f8b39ac3f987f51f7b3cc477d8e6da0163ca266bcb5519ae1eb491f8a9499af052418084af076e057c64c81ff075e0e7466b4b55876e2d546f88a9d0f5a22f41a6855f13f92d5654b8b730f5a2b344fb48ff836623f41cf8f431f162c1a47ecb5516111c9e3938fbd03d306cc1cd8e6d1e861e4c5b88b6f11fe23f40f44fbd99ea1c9a7c0c1b316aa0e6c92e89f68e4f1c9c7c08fbb95262a6c5c88a989f033e041ce8f931f530d4c79c4f938faa2a527c0ca971eef39ac3ff87bb1a0135964d889b71aca26d2393c7270f5a3dc61db88bd02ce3c7e5a189d713aa27445c8c39d224d2d0e1aa882f08321f861ce8b088e4f1eb43f083b7075e22f45a187271cd61fcc7988b9113fa0e7470f8ec587122b225c8cf2b13d91c9e5a18b9113ea1c9c3558f709687059c1aa895708321aac5c88f708fc30edc3f088bc905f050427f8b428fc3154c0b3882f0fc22e4420c8f39073a27ea5c8c721172213fc4fa4b918e422dcc4fa839d1d891c8638389f717221c844ab48bd837a0ebc7f947e18aa6059c3f0882f86960d5477b89fb13f21aac78e47e19e3e2dc420c89fa8e4f154c78e8727105e3da43f08e6b117a27da7b8c1671dee0d2c78f82d7078a1edc3dc8f911ed23ef473589f69eb30e347ac4f6586a63bca7b1d20523353d7e27d92ce9eb73ddc7af8e6890ff050443f4f258b8e10e2717c3b71c5e33ea3eec5531f7a12d63ee84b483c70ed40f190e3002610fa0f1c3b50792036427a81e289d70e242754cd3876606f41c044b98066334c05844b38aa612cc25c814914d53c260ce8d18944f0a5c513829a9e0b003c0b7909a9df30a5c8e9829a992b12bc0af83b703fe3be44d38149069a325277cc14106aa3252777c4fb09fe26c2762c1411685197e33180130cbd3ad64a2916112c5390602f93029c3b15d43f987ff1d461eec739925114d937de0a4834d0d660f1470987b49be305248704db1828213fc6bc4d879cd23c948824b5395c22d4a6bcc2db0ef9347628a86f89a030d4c8f04c9d85c246343954bc7828213fc99a4b91828213fc2a98f630ef63bec4168eb488bb157422e4b59878e274a5abcab113a12d561cd8f4296a72a4c5a5c16b269d2d0e1aa9318963f1c645358a5f076244c257acd370a6e3402291c71f0a4621a256bc3b320b92b5664e89c695870d547794a8184c62aba51bc367074637c250bd101052d1dce00192fc81eb1dcc07a49e586c645ec85e92bd22a126ee8cb849c86630bd4198834491d71bec37086d691d3150c2a28aba910f176438043cb9ba60f2c70f482181de15da3e9c54f11191f3e2d1801e8f93190c2ff880a87b30e8c1ec473985b6))) (q (q (ReplayFast.packedGroup 6 0x3bac0be84b1018642fc966902106aa0e747c889830f6e4772258cb65096205ac45b44b180fe2b2c1c48b49130a01a416a82e3184505f60a085110aa63cd424785f906961be427892ed086a017c1f284b502f90d1e16987fc83d3030c0f48eeb0b160d1c2688e6b0fe63cc43fa8efb09623f140a492cb137112c60de8713095e1b241c58651221e1cc43108e3b1cda12c471283df1e1e0fc2268d2cb13890d1e5a581e91dd6030c2c584d1095e057c0a083b715ee0d6c0b590210dbe0e743bc877b1f223f447988efb0f6e22f41d783472016071c64b82290e8a0b4c0ec91a68d6b1aac4ab44d189a2030a2c5c58b13d918162fc8515204610f434b86bb0bc242b22c5c4d1076e255c35588bd0a5b0da477b44d1876e082e1ca818483d307a4775820b205e134446088bf124a2752268c20b205e0e7436f92cd1e3e27442678f328417082c4fe8b73161e0ee61ad90da8417082c6f88f1f02d6275a105cb0913ee1c846cf41e99dd6030c1d783b7041622f40de83b9076e08148f981e884170ebc1db88bd0ada032c17483db027a1134355820b0aa63c74564444d89ea13a427190050df223c42fa82c905a208448888e9309a1103e1a58ef684170edc06583db027a082a1dcc3b7040a059c36f839d035e0b8c13191ef07120bd41be83b90e0a0d2c4558f28835f1f54564414784c60e2410d8296827b0ebc8f7838904262d52066c0cd22e9031636f81ae81870314061813d1dd6051c2629093081e40bc57c440f953645845864147818a030c09e8eeb081e15940a3902f13a62b84536440f818a424c06141c7873a44120a3c9fb1536242458640c3827a031477580c3028e14b40e3870b16e22a6c1e38b0c838f14b40e392cb205e2aaa0e3d2cb15c5051e09e8eeb028e071c3028bc6838f162c1db8b7113f62c3445e835b02ce10620a3c0c3027a0314775840f089a2f1a061c13d018a3bac0e380c3028e1ad4385c5530e1613ec1ce8e1c8e1740bc58246b5828e030c3d6902f12c9051e0618147073a3ea47b28a928c0b12bc0af83b70b1607fc7c789f316b226ca2c5c3b7117a059c8178b4313a5071e09e8eeb038e030a226cb53073a27cc94489b2838f0e744178fa913e5030e5b8898f038e39ac3f98ea301862c341e387ad1535030e28c890f12220d940618e731535071e5b88e6b0fee3e4481089fa827b04f40628eeb038e1134849858b098a0b6c817926714d1162e38982db212613142ac8f1b0e3e16140a48869071a1cd43998dd319aa0a1435d8e651e9516169338a70889b16140e3813d018a3bac2c5844d16ce0b6c933873e889b154c97f80d9156e0b6c1ce902f07822bfc22687b28b171c2c16d92cb15be39ac3ff8aad0f7649322c2c1c7018a04f4296c14706ca0edc06e8201071618120e3c13d01ba03141db81c71e3615940fd41c7827a0b6c77586b50eba161429684fb05b6154c967858b1fd60e7c0e3452d9dd626c42c5852d13a116163ae813d1dd60b6c2c2858a8ebb3bac062813d0d6a03741db820505b63dec96583af02ce1d7473587f71f2240844e5902f13711d76257815f0eba27dc81789d08ebb050427f87fb0fc2325a35aceeb027a1d7416d858b0aa6161493386b48ebb031409e840f81ba0edc10280dd0e260e2c64381bd25960ebc1be82a51c5d04f60628eeb027a103c84984c5260e1d74817895e8ebb25a48b0894a8baf262c481890522e62a5a207ceeb018a04f420785d71dd61c2c3ae81b3073e3d0c8b08af68ebb40bc534473fa05e29aa385c70b0366458447e470b94e22a5c1a68e6b1e721fd41cc8efb1cd206c47418a648baf3bac062813d081e0edc1c583650bae0804302c3531a15175e062813d1dd6103c1b285d7071618122ebceeb0bae154c38584fb0e7d1d5e38986e105f6361239fc39d05ae4b3a385ccf514bd181617082d706a6371a2ebcf7719ea2a5a207c7ad25964bfc05c80d9028e103c817895a881f258c4b4881312c1051e97f80d90026035438983af037a38c40b8838b06ca462c364860102a60cec01b9302827b031477583b7081e3c6c82090930bae07ec0898119020e12bc0af871f10d20e341318cd5192631ec61e8db5029205040a3813d157a0124041820910ae1d5a2ebc40f0acb1c7c9658868881f103c16b85d70aca0edc10283af073a16148178d13071624722ebc3b70bae07fc302887f0aa61ad41cf89c509a60f0235aceef13620e749674605871a0b8467d45d78aa64b2c43f89c5073a3d7a2b2c56512463cfc48c45658aa605042b281e11289103e207858b9f022a5c5a589b6881f0edc965820b917a07a656f89cb02ce4d3a096c35319ad03160f480c51dd604b4105840f131a2dd43d58a99073e3df47518d568a5b0e7c0a4873e881f03140f4812d0416260c3d582db24ce2a1a199c7830665082e77580c503d204b410587d5081e1eac54d8e731d461ecc54d839b1fd9103e4c787ab2026251a105c8a1025a07a40628eeb04160b6c20787ab24ce33a4538440f818a07a40968eeb04161eac1b282db24ce0d4c53283891c15082e3d58cf5129504b60f48eeb0946103c4898b7513f2242c4838563028213fc1ce86df204205ac570835512ae1de43bd8f910fba2a647e88f310fca3bec74587b70b720d0c1a388690452175c096900b220a1d141698639075e466a096c69b09fe) (ReplayFast.packedGroup 6 0x41f2207c54f0c760edc1028b6513da12cc1aa85031e6e0e6464380d921c612d21c7c63b1309078e31d8b5e819b000404a8091019a078c4c28b5f0a9e2d8c47988f505b6223423f8feb0ffe0d343ba8cf915f908ae2538529088218442a441e3876e081468c898516be2d8c2a78b0b1fd5033628584a70ada0edc3718ad71ea602e431c82c5019a078c0b884f707f6117c15f88b921ae08ac1c782db0e7211fc7f5833f0566360a1c7cb61169e49f423a87f884572d345ad847708a61f5c3dd8ac51f7e13ac1a68af683c703341d981bd0e3238c43718f53076e2b5c1028e6f02ce22e486b822b21ae0edc10286e30a160f240f182b300263d241c789e90b420b6c67e438f86aa23b40c28feb168e04e4199c3ef098d08ae3718f5316b60b6c1e482b3169a11dc67e40cd8dc63d4c31c83b715ae02e428584a70ada03340b884f707f6117c45c898112fe25ec23987f90aed03361db820512fe0ecc73781671242254440b838f12bd025650880cd00020ccc04a413d8f663ef43da4095812204f4115878920b6010c253855b02ba053c04a422b827a1e2482d80430d8e142c1db855b02ba1c4c0de80cb075e22f473a8e3102ee180487b413d827a0ebc3d683b7073a0da43ea89d5069a383209ec22b0d9e0edc45e840f076e3e24430813c830708ec0c144b78a6e06c47eb444d82720c5e1ce8355062d0cce06681e1066502060ae8080866700040668333089a024218bd20d062d113636f839d06aa4b3490b8139027e1e2458343338002033404883b70dbe0e741aa92cd242e23dc09c8789027b04f456443179e420efc26c84cd1e9907760f381dc82cb129c9018eb8819b28440b240c78f121b1c2ad84a70ada06f4389894d0e661cbc1c68eb70c4e130204ac17103ce3cf42b681bd0e26033406385490f9e111a040c713037a0e2c887856d0ab606f425387130a921e2482d80430d8e142c1c5875720f605446048eb724063e342d580810be6007c37f80950636208a0b2cf570002059418b83330f5a1134259cafd077227b2226c7ad120624141db80cb075e0ba445e84f506d23b5c35e86cb22220b3c1318ade86672db458187ad13e232ac0c2431786660c5a1edc23b1b2d0cce11586cf0ada0edc06583af05d222f41ed844c82cb3d5c19984b3076e2bf497a81e713da0d6c0b244b38f5a2b7c1db83ed81960ebc45e826305c20eee0bb82bd857a0b3a199c0011eae024419983b704561b3c45e8ef706960eec432813d13950eee1db8fa3030a1ffc56087bb027a0f1416b8ae286673d5c1db8905027a2b7a18bcad911f60edc09e422b82e2079c0ab904c842f0fb426341e98e221e24363850b094e43dc3f3812f1fba3e342ee86f8838f083c10882c8830b4d347d1417d82723b8a0b2c55f1179030e19983348003030c0be81e90e1600040b291610a4605947398793107a3cac57d41658a4629a42548a86800307a477580c302fa05943858001181600048b0818500020e7c0d98e730f163a8c77d87b30aa6072404c835307762aa4169862b1c110616000916111fd000639090310aa6139c535889b1132225c1ce8353096e052429586ab0dda1bcc0c284fd14fa071c75a82d50776361c3da8a19036a3bec3d48e8b0456070c18b84b3042e00020e3c07509260ba43024185876e071c31581848a570edc39344e7876e06147ac86ab1e2e052453444b78e4240c428c8553095e0edc535889b11320e740a48dab0c421c9c355873f224a13d427384ed09e2071c27e8a7d068e08040d4929324d647443f4434780ea124c97641c78dbe05242a984b710321f6c3f1852b1e621eec3a28347038d1cfe3108a6b0bf229f427e84b70fc61eec0e38a5f05a60e341338a268e4f3d640c2472197221cfa385c16503d205f4061870b0e424cec2eb9013073e39cc75187b31fda260a390c5d70faa2a1a385c1e9018605f40b2870b0bae404c79f8b5c8e170e742eb870b1f522a52385c3650ca213ec78a8f330d564c02328c5d71f2507a6775817d03d1175e38986c906ca3694552838b114617d454f87310a6e1884343910f1e9e3e322c5cf8d2255082e37286e1230505960b280c302fa3bac2eb820b0e16162c1db908f0ca20edc84781ff1f35162e1a583b7211e162c4d8470b8282030c0be85d7076e423c0ff84af1f36495a105c70b136e0edc8b0820b13ad1c2e5708a888d6b4b3454a4165818605f477583b70bae059484781ff1f3612bc0af83b703fe32547c786519e7e45844e8416595122b84431886522c2275c364816507161d5c3de87308baf3bac0be81e91eca1f5480441e99eca2a220bec1e902f90f8e63383e3159e004a2c5c39d1e7107a61db81afa59606120bec17d0f5607a477581af0b16175c5c88d79205e259a2ebc7d50e4d162e5af8b651be22bf20d7c1e902fa030c775858b122a004c1b28519035e4bfc06a83af231605c42b6838923de0b8c1318a5924120bec29f907d23a2054c10d814722963dfa2c5c9150aa6162c27d918b25fe2d9425ac01323d21fd441684b5075e0e241718a5924121c1483e87290c36051a2c5d18b06ca14640e685d715be0d4c16a838905c6371a268c3531fd112d68f487ff0f760d4c1e282d512b507a63d6817d818607a4291817c89631c1c92f417d82fa12c43ea89ea896305f477589ec82fb1ad406181e9217e)) (q (ReplayFast.packedGroup 6 0x1c646a38ad50e8e47140e94179800202542ab8081076e05e4113cad5129905e609e8095000249642ab8081076e2b548e281790afa1b8c38c8d470e8e074e7a48dca82f313ac4da92c914dd04f604a800101021b3c76581591ae6155c28883b71e4620ac56a81fb02323e9411386fb064a2b92000c179000204f404a4185a0b61b1c1ef812d8a1640142ad8fad025a1e2209ec6c70a5504b631387131fbd00060408179000204b40488185062e1e2409c81d3027a3f4c536413d8f1204e416b813c83a705f4544418582fa1e2409c818502fa13441cd8789027206cc771851f20a106165358fd3152d05f682d83df0f121b1c2ad850b094e15ac3718ee720f21c348278ab51a8e1be439986090dd20dac6c285ab0fce062c74a8e8e825b05f40e98091062e1e2409c89bd030a04b44de878902720e740c243178f1204e496d4185830a26da0e9c6e30e1a02443c48ed9064a3f020bec17d03a63d944de878902722a5c18b89b083a705f45b58a8f07362db43e68ffc82fb1c340be87891f820c9476d417da2be2dac54789ef1ce60d5475187b31dce0e647fa4179866e02040bc832d03a60d7c85d817d156225a42ed896683a70d7c28d90bb09a2157c0e98bfa86bf2a1c85d85a0865b05e404083371eca2a0c77586110a9e0cb439c8feb05b60e741a68584865b252c4a4923f127905f62a781b31ce61e2c77d81c91d461fcc410926682f302041db8337040200041af852902f205f419685db1f9227aa196c73b096d05f60bc873b09ce1c2c96689ac82f317d404886010a9e05e456189ec82f31b3c28584a7065a1b8c8c783b9200a1814008801b02f2223c32a90770a6a05f47b6460196be1b3c285832d0dc6386c8c783b9200a0d4c302884d10b6238c0b48e791ce517d61db82010bea2a24367850b094e0cb43718e1b231e0ee4802807f1bf2188430245f59dd62a42294c091071f0d9428c86cf02ae2a8c0d29083071d148e18d86fe866f3d9419b44d195622c221dcc50b0d9617d437c433781020cdc29183b9217614a42a7857d0ca21804537835324a213443dc82291ed215d417485010cbe29fa300c54f0c021c1c1a68c768ca30e742bec5a1153913661318f6289a315f41df43b9a1760ee426c84d08773139c1dc870b09d748fc7fd43b9936e0ee45384337812a1b3c0408523217613ac0ab8fe7117219447b283650d6a0cdc54e835314fe0e7428091188d6b01d42fc9075068d0cde1b287d506a6299435a83bf0f661ee41c48fd11ed20cdc2ba82f5099e482a35ac39923bd194685d8f650ca111361b286cf089919463288a9689d7025404085230d6a3d9485d86e709d51c2e0f089b48dcf42ec38583530dcd1c2e1a990bb0d9e142c1cc839d136e2ae409c8f6d23be2992373cf371f1226da35ac0810a4642ec27384b7896e06cc77983551f1627da32fc0752341188610692108c0b3dcc786452381020d7c2918f651dd61814308ca6d153648fc54c46058a9e168454e8a6f0dbe0e7492887b30f723cc47b4909f0e8615dc4418a8d0c7211ac8d28a7e8c031f5453845a1951248fc534456586ee42341be455fa0262c22294ca6b152a48fc54b452381023d94541451b95622c1a26cc51b09b23f240b48817161d146e2ed922d09fb2ac44eb44eb936a078454e44e793621ad454b44d995622752268cac316ad12d635e86cb07590d7e04a86cf096a0d7c2a78081076e07fc26c84d109ce22b44fe878f13f1139e2ed8d19245a2a82268c4d1136a2efc54e44d1876e07fc68c8389134a13449668a9a89b302041af8f650dc62b743318a850a9e13444d784730a363402268cfa30ffe1eec932435f812a1b3c040835f096a0edc0ff839b036634641c489c502d20d5477844b7958627d21afc0950d9e0d7c25ac365089b3bdc25a43c18dce0eb632f8adc86bf025404089b1152a155454986cf0a161ad454b8d010f6a3bec25b8301163d070e2008d76812b000404840818102159404a40c78f12131465190930fce031a0a8c39d19a10256000809501021eac04881c306be05444f592c915f5054692c8557037a1b3c765815902a213443678ecb02720eb44fc892705b604f21d6c6cf089a3b2a1afc7d50385078e1d780d9075a118a0e1c7ab1eae27b404883c103c63d5c1af8b65038604fc57e41c38aae40f4244846b1f8e2d240b583550aaa01942828fc31ec21df43bc877b0a521f4477d904503850d7e7ab8afd16c604fc1af43c18aae49640de86cf1d9605640a883c109a33f1c7ae8dcb09ea165464243c183c63d5c4f686cf1d9604e41af8b6283c73d5c4c240cd8a161b3c74040818002033404081710e2602440ae8789029e0554207413d873a04f41e04081876e02440ae878920b602043f38d4d0086078a066c0cd012a000404884d909ce1f541ce86df0a9e06f41d7891509a2260c275923d069a494438287b30f723f447b48ac90aea098c2678fcd070113ae1ce8b0108ea35942bb44e7812a283406644d98faa2d72268c1710d9e055c551918b1fce4c0c1ef85350072103e0de83af081d12d6367815715460d949818d2d0df512ce28586cf02ae2a8c1b28d88871f34b437f40cd800202441c780cc881f38c483f438f82ba3fc447980c683c740cc45e40cd812a03340f1838f0c76103c5b2863b122a2d4493e87ff0f761342220c14f02aa) (ReplayFast.packedGroup 6 0x2e47e88e4b073205a416f83510f1a0e14266826306620dda1c9c1b307262acc0484393827e155c283817b070a0d44265839906f70e1413183fe836b01840f481b50002404c1c98139027e0504578878915d50d2609f8392836b07a40bd806100022ce4579813f06922cfc2ac81b486930d440b4817b03660734000864d1fca2ccc282855715aa2c6a0f4c37b03d20d245548adf00c2404c1c98ac902923e14048426584ca0af21a4c37b03d201845af838505be0e8c131837705ea031411483488997382c8738e1e86f707a4030800106f62bb4597814909950dee1bd878902720004265cb39072706cc1dc87cd0f02402a1bdc001166e404c59c41e980c207a438f886906f63a841c98605139d0ee61d0905086f71c7c1bd88688117129c045437b8772000457385590e260e3439986c719e20dea1dcc00113c6144c00088df11ba2bcc2ac85671e364b943108b3283d301840f483b8889f06cc22741e983d242bc258c3a1070a48e21dcc06103d20ee44eb861115590ee603081e913da45e404881f70366184456490070e810dee0d98e69012107a600081b78c8e404c59240c78c720ee2030c4b100c2031c26581b714d62aa41c9856d117605ec0e9855b20b61b1c60281e90e6506de2588061018e132c1bd81b714bd0dee2588061018e04fc0bd8713070e0e940de837b0baa33543608e6489971c7c43484b787263e140e9c17b03a506de1c9817b0c09031e03084b100022abc0db8aed14ce00040bd80c702be2bac0a0838d19a906de0008aaf00c212c43138001155e156409f817b036b1c4c1c6873319aa1b1c0af4061896201840da81b714d62aa41d481bd202206f41c2817b12c6018c13186dd000e437c73a8c21187911567498584836f12c403081b502f604fc0db8ac9152a0e141d281bd2022098c4c486dd20c6018c00390df1cea30845f841b7896204fc03081b502f606dc52f8a970e0e367c048850b070a0e8c13190f507ff0ddc87c832319a906de562813f074a06f40db422b879e34620dbc385235233520dac1b5036e29a20e9c09102be46620dbc1b5150e06d454487071b3e02445f1894114b61c1c6cf809117c6155c09f851102f606dc74e838519aa35344e191ed01b631ec64980df187a00d403b41b78e0e367c0488be3027e05ec1c280630c0106d60bd81f11e46354404840618962136c0008a7300020184573409d80022b9a030c0610136191c3838d9f01210186030809b80022c92030c6470aae0004030809b013a06d474d896c836b00045888001036a11544b641b580022c7428287070c7e0ff43ac85250f1902760008a1112e5026e2b18001217e40f47e3848912d605ac36f896f0a0a0ff40c084b70f19018632387070aaa155c09f85110ace00042f081b5118a232436f8351037a026c588809d163a120c0db873d106a20dc77d8f9100c106de31c8770813b1b7c383809c81371b7c0b587070ac604fc282809a836b0004591409d904e18fc23b8835106e08ac7c890610996060204dc1810f1a1de43bd8525036a06dc79887e51c26074c39e85d307fe1ab4358809d013517862ab8667207a3f1c2448707027e000458888c511922c7428286df0bc20602326c4ff22ed191e0008b268c03335482b8c3c8bc315543bc877b1e6220b4709873d0e521ab43e444b18962178432686470c020d761c9835c8c9b00044ee89d1138a192e1c986048c8f12c42f08001155e189e9658a768bc31c7c000856710d215642888f1b0bc23a842628a67112622449728a750c430524389838d0e6a1ccc5e48cd50c5a18940ca81871f1a3c2c77e45e18a2217841c98ee1134e18167c285d4837f06fc76445e180024b2c4d444b18002178455784b1138a18067d38a5e896317845648001155e18048bc929f03ee14dc3a0910d14aa29942588a5c8c03000455789cb134a26e40f88f230e8212c404845e18c02136c541826307460e141bb923121ea2e843d288e905be06f47d38a590d4e4b8c42e89f513a21c7438d81750bc2024484a8fd90dae171414b45e18a1643e43658fb71f1a3b5427b85e12335136e0008b20845308a426d46018c021814308c2df07460e140fb83d68c0b1eac0008a728c03098c2fa82df11d20e8c1c290f506ee180474c92f3207a374c48c82d91366123c4d58f03203518060f890df0d4d17d600089d88bb74a1461e45d598b602422d6c2311ad906e60ba81b91fe516966e283091a9d16860de8c848b2747bc17d826305c63dfc3148146891718fc24545859da60df22bec3a10c99157e2ea8646806300c435b4125827a0492295c5ad1b350426084868489d319bc89e43e189d223c209ec3e1027914a638c8cd28a37009c47044fd8b324b4a1fbc58d07ed13ae9048fca88871b9422144e79e5a1cc2268c8a918be03945ec408b811647b225bd2410ef10f8e76a8f7e87730b8c8cd435f81c22f9a19bc31f24350cb61da80c8864b0e2452c43178d5a201a10ac2151889089e17191e283a7155477d882d1fc63bfa0bccfb102e2079c79e8d30827b164c2d283e2825b1c4c20740c98192196a04ac6c70259020637183b90d7a1b8c38c864a8003000404a8081027a3d940bc92e5150d05e6775855725f2168209ec001012a155c04083b702f204f411381d3062e2ac456189d4862f404c56184fc83a749642ab83b70dc6))))) (q (q (q (ReplayFast.packedGroup 6 0x44d471c465581de02a2026ce370b6a374c01680250ade12640268c931d861da431b92af0cb238e2026c037009a01ea328c1191a3119362ec900e818338b401180eb004a15bc2da80a90eca1d843b487c10ed618dc62092af1c6638e434084970892116c649804901060302325c2b7192517fe20885fe8c8f02a475492ac8c23046c25045ff8b5e02822bdc0ed0af60ba44bc457b81da199c0118417082638cc71286831d6238e46b685ff0b6e2dfa094c085010604a2240c56f094238b4076825b930211e44bc4025804a28e20fbc2311c66451c6cb41e98b8e4192088c417082638cc9998e24814b045c68c40698d1238ca012c02501ba07a424a8e2d00d24aa47cb80a50222042c07c8dd3187a324c0248647004a01a47cb80a5021630f40888dd31976160a052c02500d23e5c20681e9092a38b433380dd18f607dc07f8c930902020c3ec8763014907de63d802500d207a47dc849501ba30f4011825b03ee048410c82bf0d2a1a5c13785bd0c69096e2bd8c7a80d300940348c3d06f6283c01281e9092a20ac0348c3d2086389463d802d04b518167128413146101a601281e9092a01a20fbc02505d207a650781e9004a07dc63d837b821634620fbc1e906f6374c01280dd03ee38b43108a3b1c6e19ec3398e330c2238e20f4c37b1ba6009406e8c3d0c0a143c9548f970922411c7168a0f03d203e4649804904c6191e6da90f51a0638e416183da83d338b461e8dd3004a037463d80230c4238dc32281e904d60a52322c62f25d23c92310c6791475181661e860518f600941bd8dd30c42189e0898d188c4320ac71690851c4a104c519867b0ce619e47198e391c6e18462de8609208218ba302ca0f0af730f4011802504b7037412d437b804a0b845074209823a3462034c025266e28c4034899a804b28e45078025126107de131809904b60a5401691211c4900961bd80251ba60d2471681f7091e12241048c7b22064c2464992d5140602ec51a4209804a374c1a48e2d03ee123c1bd809901c23464649857b04c636d414d829504120214343867f006e44847198e3920b238942d78607226a17443228d3707ba1e643a987091dda280a0fbc0251ba60d24716837b03ee10cc719861118f600cc058800d04d234643028291049235b2302ce331ba6181414b461186f600946e983491c5a07dc2198e330132038468c8c93009a098c14a8605984a094c70541f7804a374c1bd860518f64c2468c81f714460b6c51d4605804a374c1bd809901c2324c0268263052a00dc03d437b804a374c61e837b016631ec075892c86f730f41bd8c7b126200946e980e519260224058803d0b07091c6b6437f9c5a0d24498437b987a00946e980eb0046096e13182199b6a021412c8eb3013d00960128a0e82532da4649402585c6009451c404b8556365a012ca0f004a09d414582851b6a31ec6b68209010a00ac1bd8c3d04b614d429b85590aae43d41bf91ad182e0aa41578e251b2e324c1ee85bb04b2012c3cc87510f2a04a410c830105fd096e1bd8c3d04b6143c012828b18f60a146b6802b04ea36d404289c70afe0b7c213843304b2389471987990b761e5410c824d0602382c232c19d06d10dee012828b18f60a146b6802b04ea36d404282590f361d9c2e982b188ca324a12dc025051631ec1428d6d005609d46da80850562096c1bd4465855618421bdcc3d1ada2b9419bc2350b7a3ed46cb42b186f60a146b682750a66156487a91b50552365c15882af08ca2fa411b8e3284b701fc2c1819d0326382c66a88e5061e1b4c12c8e25179a1e62012c263004a103412d8c3d066e0a0c6b6860521ea0aa4308c2351b2d18161318025081a096c61e8337050635b42878bc9179615fc57282350496107c6cb8e0b0bbe0f8499543379b6a38dc63d829d010a008c8a187990f361f043b38d8d0ba6389464990711d7a155c45782af06ee472419b425b881a36d471b825b22060a0c0198c931ada02c404392b122861e643ca802f138e1d6c87a8433055238cc2f0c2371b2d00be0ce81931c163354187802e84b736d471b8c7b053a02148a187990f8236347129071224220aa012c2631b6a38dc5e48bcb0bc231ec14184b91ada30f416f825b0f321e6c3ca8767004a2b9411a824b0a26365c70585df0c031bbc6fc45e19b6a38dc04c8085053a450c758879b1c4a1d9c7c345db857e324a2e9c08301be027a2c2c0ed1261009603f8c3d0b0a35b42db802504960864705830106d116161418c7b010a008c05345559d623892292c40d0931132e1528c92896f08e41288d970963451461e446f88de2d321a4c0ef01d203c41a443ff847a08c411d8e330bb635b21c9c2ad1b2d0dee74f849b1c590d26649871518f50cc61568d5a83d334a42e48db5223a021471c809f1d6644d20e9c1111a31072e11d8d42836b269c3f589b4827f2ebc17541338266072a030c06103d206d409f834903662aa47c58868827f000455781690366073456f8aad10d204fc326880101221e043c2855717c63a8c7c8895b20723ebc5688e9d157d06d603081b5096206d40f483311612074c25b8b0e83a70dec1c281d286f705ec1c2871f05be20ac2ab85110746098c1e9837b06ee04e487c91c91a4e457437991c315c90cc60da806103d205ec1c9864b16e601840f481b5036620043c08ea32072) (q (ReplayFast.packedGroup 6 0xa447128c7b021238b42c4840d0caa17fa084c03d015201348ac829118f634b4712802d004a15bc373843301ba042207dce25082228c2054c04d03ee374a050c19d0409013601e8c3d01520134142889518f6028471682bf0d4e0f6a050c03d015201342e482850d1618cc318860b01f6082405040fba0e23f047ca40a1815200f4345804d0b920a14012856f0c662ecc835871f201e3eac1118ea5081a0c0436480411c4a38ec35c8cd4809b02a461e803d1ada0dfc716804d18f604a419b8e3301f610341588e250b76028219bcc3d049e35b207dc689066d01361bf80a9007a0a2c05980fb009a2b946498e2d007a3d9c71c8e97089628d2026c04d06ff30f46b68685015200f434580250ade08242504219822a0a2c05940a9987a374c31382191c5a374c1bf8c3d0e2a02a463d82bf07ca0f6e7528e2486ff30f438a80a918f6086471682bf1ba603ac011803d0b92083413d811107ca36d43b08e25010a3ab41ef9071226a38e433e85d9223a1b0473842bf9d62181210ccc3d1ba602a463d80eb00461c543138c7b007a1a1c6948218822309ec04f80851b69042663d803d0d0e34a46da8085013e1d8475691351d1e38e2054c715011f225401e404d9c5a30f40888a30807b013404780a51c6e00f463d81091c5a023c0548037004a24c423d80e30bb6324c68c8e25184241c42268ebc8153023c02680a5007a31ec0848e2d141e0a74026893101c6132a047cc3d057e023c20681091c5a00f463d80ed1c6e1614011804d06fe38947528271015236d43b0808518610dfe2da80a10106324c198c1051a310afe71b803d18f60424716804d004a15ec518847914750426026803d18f638dc012856f057e046c2af8e33066235b401b91211c4a0dfc206810886ff01fc03d80511b2e09043744331804a15bc02682bf0abe38cc01e8c7b1c6e0cc4206842702123892198c56f0abe38cc08d824d0dd201fa15fc04d041200f463d8c3d057e324c06f8930857f30f402682bf009738cc121804a857f30f4026803d18f600945e48bcb0d1a0aac2408d97083e24c4031823f1a32266c70586ef25ad023e026803d18f638dc20683310ba63892026c03d18f638dc0128dd3011e38b431086950d3201346968e250b6a183c23686591469013601e8e371ba6023c71686210d2a013461e8121058a0f6a047c04d011e194461e40c18d021932047c46b009a037401e8c7b1c6e374c2c1808f081a1ac471284250c4d023e01e8c7b1c6e03042aa404d9ba60dfc0478c3d1ba600f463d8e37004a15bc507829f2242389415f804d0941023e01e8c7b1ba603ac498403d9c6e00f40478115021a38b461e851b0506227c71984171d4a10e4518408f807a38dc012856f01660a0c6b68721220600cc05884b9011e1b0c211870b1c65108e71680250846118c51a847512611c8605982830ade146c2db8e2c807b00f41bd87208c3f16cc30f4721807a00cc6e98e37004a15bc05980b1011a0a5c057837e807b374c61e803d0c4f0954719403d9c6e374c61e8715197636d401e87210c4e170c11d82512506365c70583290632472c71d8dfb19aa1c9c6498c47226d1c9e1628e371ba638b433c869514751c860588089192603944984715987a160e2c18dd28e17093495886e99e12382a373c687268d1b0e086803317922f2c2af8e33049a08dc7058d97265a430a2afc68d08661842057c03317922f2c08780af1b6a157c719823d04a6365c705805108634cb403d843123a1157e301810f0866191c250849921d2014433386810892324c6cb8e39226e40342af46478066043c8ab425b958e096a2dbcd6d187a2f245e58ae5046a092c3468d971c16127425085df0dee0f84200932a8a3735b461e8bcb08d6146c712803f15ca08d412593330852106c6cb8e0b230e177c1f086ef1d81146e6b685b7187a146c3e28235101e365c9568635855a38e2158cd6d18f630f42e382b101da1a1471642b198f604a46b68023013e1d84756824f1c660ac434491511b6a35b412e8235072638e2198cc3d1ada0cc41238dd286630cc4716842515c90cc66b685b7187a008c5e48bcb01da191c71c8ae5046a0cc42ec8d9707c21bbc74a45ed9b6a02143618c93020618d471c86710ba244d43cc88090bd91b0e0168ec30ec23ab455e45899ba631ec71680ef005a183c05485890b5e1d847198ead197a447c6da42bf881a16d46c686b10f8a183c1f380e1101e38b40428c93057e36d235bc5c9050a44e2084cd8d0f8a203c2da80250ade0f9c29580831c72042464945db9b1a1f1440785b507ce4ab404280831c72176c6da46358cfe435a307c02d01de42a405445e1846e012a2dcc2ad0bc10f9e0168e2b07cd0afe21982bf1c6614ac71c43e5881a30f407586b11c6e1724106802d07ca10e405487650ec21f0475683e70b1216e471d911f1b6a183c694827b0c6a17c445386c318511ac60168d8d1d4e02a2353c285025230f41f2840d1c5a10e405086891f5616e431986c91c751a164278bc9179608d41258d971c16177c1f086ef085d028607680a08ba735b461e802d1b1a1f1c11a87691b2e174c32fc2ab1925195601686550eca1d843e08ead0cbe38cc2d7841107cd197e33e8cbd1c7236d4042913483ef35b412481f68cb7194425045ff810a00b407786550bfe1d847198ead0c9a) (ReplayFast.packedGroup 6 0x9400088d917962f2410785df0b8617ec28a8f8d1bf100ae71b82a11ba638e4336802500021a5415b8c93155e09e463d80e105ba1e843f7802a805b00b401881d31ad900b601382a10061009e0128e37006236d40178667005a01346e986790cee19b47168e331c7200f432682c5187a10342128c9300923894043913701ca16d401387990f3609443e0875f0eda36341f4806b17be02fa026c02d005e36d471b8031009a18d2057c25707cd013633386030cd219ac7198e2d0bbe0aac44f900f192631ec2068425010e389413087971b1900b60178e37006235b40168dd30cee38cc123804c805b00c431a802d1b6a38dc0578d6c805b00940008aaf053a00c431a8e37005e00c4334866b1c6638b401681150b6d00be11580311c6e36d40828dd3043e0a6c0178e331ba62f2c5e4803104a609547058c3d022201440c881a2822300c41bd8110805f00c471b8db5005e04141158dd3043e177c5138363096e382a10fcea51c4a087c11ccb9716f238cc2c68255096108ae71b8db5005e041411582df1c163a9471282391c66095c1bf8c3c8473227c10fc25f18f504160188d6d020a074e6e982470492074a082cdb51ada00bc01886351c6e02be018822b1c16092c15482ab05ca30f41ea8c9300a2430412e8cd50f320c3c5d5402f9b6a00940008e37006200bc0828dd3155e0a6c10f82c5192644dc756879f05ba03940748c3d015e38b210fc105004a0004018821f1c162c8c5e58bc901f61a4210fcdd30062094c12881d3809a38ca082c031055a00bc71b8db50c0600c41558c93020a0a440e98c7b04be44dc712879d008a18dc6af861f1c75074e14181d2820b00c41558c931c7200bc6da8025000238dc148810518f62abc89b82e10f3a25cc31b80df01c614ac61e8e2d0abe38ca082c89f23621bea017c025000236d46b68aaf052e0a7401280011c6e2abc01882ab05c204146498e0b226e092c3cc8d19187a1e540178204820b00940008aaf1c6e0b841718b351a32028439040a981523524611824f1ba1020e08590d280a7103425040318106365c6e981050106365c6e98231047608e41ff8d6d187a382c18085c31166472c18c8e3b19aa37ec34d8053081a10b40188e24820b08f4719405397962f24118823b04720ffc6b68c3d1c160d9401b86f70dde01f4027c04f00a5040601b919e81671bac378901700fd02968c48fd4810702cc63d8d971c6e04040418c3d020a029471b8c7b010630f401b8271116638ec15f821f06c60d9c1f28cd484e338dc63d8083187a0b4c705837f048209c47198db50b864a1404284e51a320bb419f83ca85db2f2c5e482050326052c226914319aa1bac09887991c7638943e0877e820b38dc6cb80b318f604040418c3d1ab602941c94083846a090c11f80231ada38cc70585c30de6472c71d8cd51a32087c06e811d020a38b464980830ede38e415393391b69087e68c83cf040a0bcc1b282711d7a36d41f58e24820302cc63d8d971c6e0fd461e80a50202365c1ed8e330482382c15f82ed06c6087a1fac025000231ec71b8243047e38cc705868d0d0638b471c80ed0ede324c68c83cf020a25b21f3c22b1c150f964e1807687bb4b5c10243db85c64562080cd971ada356c11a8237187a38cc34686831c5a38e43b78c9302020e4e68c83cf01410dfe89c91590b9a1bea1a4cebd0daa41c219bc001133d074e0e982f2816702cc0868d97187a08d46b6889f05d3090c71942b1966a000452440b385620ba416f80b285d3365c17982831ada356c11a8c3d057f028468c42b185620ba414180b285630a441158d5a85230b8c13ac02504470004557420788fa24320fbc1f71c46105c61b41f78822104c61d41e58a320da20cfc4a71afd052e0cf818d09ed04ae35e8ed6825315b498a411ba0660792088c037176904261948c8a80ab036c02a881480ff01ec03f85191c51015602a80da81f7177c37b860081830144019810f086102a60548c0704aa35a2054c249048e30ea053c40d0935023e20683f480d335b411a8392809b451c61e403d88660302016c0510c8d00ae957852b0b6a16cc7198e251c760114212919f0d9e4202012c03d009a00b435b8a0f015238b4012840d1ada00f4026802d011e31ec015812904ea029c6da87610fda01a47128d2d1c6608dc6cb82ad1c7213a432f40698b760f9a012c03d009a00b40128e8d1c4a28c423c841100d228ea054cd6d141e0134012856f005a00f43458611084e38941ee855f1c6616c408d849d08921034235808f18f600ac10382751b6a16e471c85d10c0e1784649825d0f321e743ca87c10ea61ec48fa83e90c921abc85987090db620143f983090949023e145932e805b013401e80a90b9200dc11180a9011e00b4026803d01f610342c48e2520e212bc63d8dd3021238cc7168349006e172413d82532476382c18091cb063233546fd8029025604443bb814a81f700b471681091c6602a475880fa811f023c054402d809a02a401b803d0b92088c016840d009a02a48908e25007a07dc63d81091c6616bc6e980250ade09ec2f6402d941e0134012856f0cb600f402680a903ee31ec13d8db5010a4484712802d021238cc012856f0cce19fc71c91350f361e743b387b1022239dc06e8449093107de1489330821302a46e9804d007a32f48ac8d2d1b6a))) (q (q (ReplayFast.packedGroup 6 0x25cc97f89150172204c4b743e782ae0d943678aa31d620cea1f2d22916250f862398b1c87b711fc4b643358426083419a429f942e0a7a00ec01d07be416c0b143ab9986342205ec003001e02f2173c6691bb506067d380ae816f1b9481340af816e38d405785f4816f02dc05780010756257417389cc815f02bc7d187f71f22140c0c080af1f461fdc7c88f9d016e0eac4af435d870a465215fc2690db902be05b80af070e3e142ea80af016e0d744dc40af87c20afc05b856f015e2b2215fc3e107b602dc15f85d487c30f6c05b856f1be202444df80af8a160e940de838504c602bc87a83770dba20cc09a800f22450f6e05b89ce87573d5c1d5433d9a36341c19e8d0c879f032c1dcc3af059d0eae1dc8503261e02dc7d187f71f220f3c0c080cb1f461fcc79880b700021b7c1d783db07562bc21edc0010bd22abc31c82e123390f3e000818115e5070e24381c287734c3c2fa43aba5962aba1bdc63f08e6152a0f6c2ef092617e402691830d3102de2b780b703da08140ba8d1883db07b405b856f07d90ba65be82ce83f314dc7cc41ed800202dc55741d595b63aaa066c70d077102de1d581f906f6033405b81ed03aa256205bc2e90ade02da154c1611c15045600082a8810f021c08a420781ba081a1e5c17500c10136370804c82571b8409543c182ea3f821ddc4ef07c10ee60ba8fc0867705d419d433582ea0cd21cbc175072d04f62d4813c875b05d48c9428d82ea0a3217bc175179502f617b815a817702ec05e40c382ea030a1d4c4ad1e090e463728f0a87171b9427e438987221f2a1c1cbdb18c902de05b837b819a0b9e1738fa2816f07b406680b703aa256a05bc0cd016e07561d491ef05f2098c0ba920905be0d8c0ea803b06a20eec825435181b2004c83e403b82ea086c19d803b052902de0f680cd1f461fcc79883a9000205d40de8ac9108e1c1c36f88270e7a254c31c80d908a23cbc8788e75209614cc2a180b702ee13ac98584a085db1c7485340cd93d20ba40f683a902ea0d8c1ea83d305be246c4e58ac90fa61fcc7988175241200043838855016e209c36f89c10bd2036431c904b08a205dc299844501990ba60ba83a5037a1c4c4f2837c83ab1aac36781d5012105d61c58174855b26f45984191873e0dea0bacec5055a0d440008eeb032205d213aca0b000229ea0c8c1910a9a0e241c18aaf000227fc1cf84d31fed06460c8835104ea462c0de8389000224541d7801305d20e7487284fb14250ba61b281710d9e055c551930305da00e483f427587120d44000827505d10e4e23a8b1c855b0e0c156437f9e261c92199ca7700022812156c2ad06650dee3d984d31d463cc4290851f22dd0d7e0008a06866f0cdc4ef41919dd606441a8c38318ad0cfe8098a2a8673033c8ea433382c20e2450a433189f62c52187c6e3075a1afc1e042f38a9a3a1a176c213041a0ce2174c38913290b1623d8b10856b142419942178a12085a0b0ceeb056a058215fc385159105860b08385141d0ad62b78061070605860b0856f00c20584156c00118ad0aa61aa834d132d0a460b6924885071b3c76f427986be2f8213ad2cd159105860b0838d141d058613a80910aae28f413c8161144509e697c8a23147e4b344cd427584f228f42578275147d09e61c48a0e84eb024450f84a9144509c664c93251a65099e59d8001149d09962b7806084bb2e6c16742578a3e0ee20bfc4ff028205fa11cc1c704ca007a115c8c7000221ca10fc93f000224aa10cc351143908268098a7883ef2fe467f824f19cd074e334894e836f438c21f41a3836e288a0c8c00102eb0e2450d4161947e48fc50f40ef9e560e7465640ed819647fa034c3b11cf5012e4f189e1202626a2015c0e901de2f5a013c0ed18a1009661e8161004a012c0b08027004a02bc61e82ab1b2e08d46b6828506622e92012c161015e30f401280011926068c716802b1c66105c0348e39089619bc0ba4069855a090c6cb402b834638b461e8161192606440578025000201a471c844b005625c44b78e97244d00ae0d18e2d192601a471c844b004e0584057802500020b840158b1c80d330f40b080271ece0a1403441a382c2009c05781a305e60a142db41a3841205820c8c1f7004d05d658c8e97165505866e98c3d0c4e05840d18dd2815f074c61e8175015e38ca0bac1d302ea30f45e58bc9004e16f410c8d6d0496064210cc2df214507de07380df1c5a086463d41d39ba630f43138dd302ea068e61e8bcb179209440c8c0fb1c1505d66cb8c3d05d205846cb8c3d004e08d411f8d6d1c160a141b18faa82c3365c61e823b1ba502fe0fb80be8093012443e41159aaa2d6a088c1ff024504168c98f4681c31b8c68e40bf9c4e30e420a8e20810f2d04237406b806e0892026c50b0d7a1be2024c00111a500f60ba92a08063002400d8160805f1aec273402d8b8a4aea015c5bd23aa4502013c031004e0ae401880270c96009c01882b51c6e00c4013802d0542374c71c866d004a0004015803d04f231ec07082dd0f461e9c0178e251d7a01141e98d5f064e0c6471d8cd509ba37ea01ec2a11ba6009400082b71d4a324c712802f047231ea017c5b50cda0384957875505b900ae15c827504f231ec01280011c6e0a846e98e390cda00ac15b82671926038416e87a10fde00bc2958e32805f) (ReplayFast.packedGroup 6 0x34f2005c03301221c4c1c3809d06020524061836707461e941ae802f100a33542b286ab001609bc069400b80160072063c47f1509030e048803b01ae02760199169012213ec063809d06ce0e8c09e835d0a9e030a069d2750df62b6c7c6409d818e00cc01d80dd002615bc1d1813d013a00cc8b480d30121031e01983870122031c1b383a306ba00bc0798139027a39944028fdb216104f61d183870d923ba48bd81f903a903ce01980c706ce0e8c1ae801314aa0e1c364917b11460cec69490f481af052418080dd01ad02760fe809d02ea0d8c1ea4033812200cc1e38091006637c407940c38a4e2ab2019c3a7018600cc0098a6f012213ec2a78527161d00ce1d3813d018600cc57e413d8186004c09e83a714e104f606180130a9e024427d85750fe629541d1826305be3cc4082851906ce1b7c2f4863923360b3c1c580568187030c08283612191030e1d380c2824f0e8c1ae40c3820a049c09e83a30a9e024427d803b01ba15d43fa8e8b06c2030c0d987f31d46051c0b69037214a02e45a88401159623d447482631ad60b7c23482c905f6198432e85ab0e561dcc1174147824e04f41d1856f0a9e024427d803b01ba15d43f98ea3036605b481b90a501722d442508acb11d2098c16f846300ba0b2209ec54f012213ec2938127820a0d841d1817500260f4c16f8a5a820b024427d803b018e39ac08281270a9e0e9c29389d6824f15bc009803b01ba07f4093836307a1049e04884fb007639ac3f98ea3020a3df43d741058fee3e443fa8efb0fe63a8c0d9814102d240e453181c4818f15bc009803b01ba07f404880c7134e050452a8ab906960f42063c56f002600ec06e81fd06c633cc1b1856f002600ec06e81fd07a2153c01d8013018e15c453040c78026269201dc091020a0f1c0488105074e031c01d84fb0a9e149c4b44105812200ec00980c7127a05241d3894b1082210c27d87eb12920e1c06b851906ce0e8c40286ab0e6207e437e9277005a3e3206bc0130ade0272063c091018e00ec1ec8e6b0fea3bec1d3884501a713ec8b28858818f034c1c38a3701a60e1c01d8091018e00ec06983870ba9031e00989a702d610641a580c681a70e9c01d80910026034c544836701ae03ce0098a8681af07cc27d80130fd60f4452a40d389f6004c0698fff0369034e009885914e2438454e403ba196024407983a7130a3cfc0ba8013007625243648ee922f607e456d922280770e9c009894b1082210c4a3836309f6153c383810523161b7c1d185750fe61fd4798882d104e17a44a1863912760b7c13182cf01ae034c00f81470e4600ea082c0131ffe2462061c213041a030a079c36302ea031e17290b4815f052404ec15f03fa326204ad26b0202069202fc12703fa0e22019cf3f0121004e0098181000200cc31d8b268067077406e80af02e206042b6856f000200cc04a86e315ae3d4c0cf80b90c720fec22f8b23000211fc3e987f30fa2114c58e403383ba03740c0856f000202547f88ad700660dec04a86e30792025404883b3037a00040c0856f03ba037456b80b908fe1f4c55782631cf61fcc3e880af00661b8c7a986391fe205c428c856d00be114c1fd923109ed017e000805e80671b8c019409b8d9a0cea04ac1810026000446e809d020900ce0ba88ee8027026c009803302ba060400088c7012900ce39d81810002231c0194013815e026c0638713002603740de818100020ebc48a8e3116460f6c07940c780261cec0578181000200cc46a847f122a031a04dc09d0e760604000803311a239ac3f98f3109f61cec0c080010066236c38387df116a05d404d920881e702bc09e80c78a9e15dc3f9873b030202bc0008033041e233497f83af017248242459279072e031c46a4013815e24540578171002606bc389814f0e7603ca0d7c73b030202bc00080330f5a21220a7c0090036103a09ec01302e2416c3c48043029e1682079c033013b06040d7409b873241ca019c18100022c9c0ee8033020a02740c0809a813b02bc97f80b9122a199c0c0854f0002027458e88c5119211d42a585770c8619043fa882d191a3b94356880a813b060404e405f95d237c4596403383ba000405781810f5a041428c81710ada00cc46f918b00be4bfc1d785a1064a03542c9853f23a1017e0c08222806702bc1b281750a3206040b8856d0a9e000401984a702ae12cc3678aa325f20f9c05b9303042e1b64370833b07be3a9429985350a6e460c2138f8d0886115413583990c3218e43a1883b1ed20e4c2bb403382ea060405781710a9e00048c592ff027a24542d080b902a64c0c02f8073006e00cc19883e50aea1ffc3ba80f305a62a0496f41dd800202bc0c087ad12d904160c08001020a077459380af122a4bfc05c80dd0302153c2b78001093a0fa446b8aef16762cac23a854b1c5a15dc32183970fea098c4168db9191a3b942d9831687d302bc97f80b9122a06042a780010fa611fc3f987f5251e3cc44168ae9165a233c36f85e9155e3234772863d04c61874356883086f72cc45778df1167507760c08001015e153c0de92ff122a077405c896f12ee0dec4b94105830215bc00080af0a3205c42b6817506ca1eb41f4918b037a4bfc1d7891506a20bb40098153260601cc01b8b17093e0cec5e7839102090fa600080af03021eb4226897d12ee)) (q (ReplayFast.packedGroup 6 0x48cc37884bd02ca07065e28ba906062ef20dacd71062239520d8cd11038233ba0d2c2e5072e0a3c5ca8d1119de059418183731a110576871836b1f61051e0ae8787047e051a0c8c2e71bea460a0bdc17b032237cc1868e18832305ec18983051c0505ee66f8cc1060e333209fc13f169e05ec23a8b5a82f7260409fc13f08e611dc4bf413f92f611fc5a6412d82c23d52034c03520dd0126172822a80230044018c2e5118d006e315800a8023006c02480110a9a0c740348001069a219c0b6881b247e0afc28088890d56386c438401b842608442948011063a000491f888880230ce418e812d009205ec000820d0036002400b8213002204fc018887b02863314652830b100904b6000819110ce0b9c000801b0012214c0b8812c832304fc024831d000221e427d881a827f0c7410682130d8e1e2409f832480d30b940fb81b50092153400088810322214c281835b0aea3fac3f987ff107e3a8c3dd83c5077e0b4c1cc81c7034a02e4065806910ce06c48f3419180020844109819110ce14a43d692ff122a222405c887701ae185a0c8c001069a06441cd816d11123bc40d880698422084c03441b5836a0ce60008884864b0834109831b99de34241858d32836b06d4775800111020004024888910ce06461cf8191200106d61088213037a193a024ceeb0091058e345829c80930b9419c8345036a0c6c024816305ca07dc169832505ca07dc0b0820d04264a6456986c71b590c960008867110a1c1c1a683bd1e4d058e17281f702c2083400d80090426058c0f5815b2531058e7918161041a006c004821302c60c9464f434585ca0d120dac2e5036a0d1646e8001111106d6172839d067102d6425869c809306d4172804902c20cc405a8f1b2082044c05b9190816b02d45d78f231b5902d60b0833105ca07dc2d3820d0012005c2ca8213193e1b5c05a8f2286370b9402441b585ca0c6c18e82e5009206d4172833980c221ba05ac82b016a044c05b41b5841a084414b861b0426354c3558001069a2224663800b1b5a1f9c25e81b5110a0dfc79541b585ce169c2ce8595254a06d2198d1bf00150a5e14b800a864b169c2ca8f1b0dad0c7617281f68637058402441a58422083c8bf80cf059102f6008806d034a0b9c00680bc862f0b9c398802d0ab2144496242e185c2002a17dd2cb00150bce1ca800a85cf0b94465800110e90b96019800a85bf1464766912484c7098c005429b8536002a14ec29d00150afe1cd882884f3064460c4265a52e33ba125c6390671002e005824b1589002e507801314b6283c0008aaf074e06cc0058f8515923e2c565424b941e0004557824b04f20afc1d38264857f20ac1b187490d9e4d2a13cca0f049615bc6b986cf00c2283c00083a7155d092e50780010496058468c426584ca283a137c34d04b73ce4048424ba4f62aba114c7b30f721f447b4912c838b0b4c0e281ca8447107421584f6842f07f4103cb21000228e20fec47307c207e60008a3483ef22d4000886c83e719a43358e4c83e32ea45e9824f170907768838de91cb619ec72941d583aa375c6ef866b1bc107560ea86750cde37920eac2e71bb1072e66786730cf2395a0e2c6710cf6393a0e0c3111a6506060c0825b12fd06fe3728886836b02dc0cf41af9262004c4bf419f9fba43ea0c0cac7040e2d6a072cc8f04f203940758c5482bb364c60d824b1a85053e6b88e15046636720a4c8eb0e01049e09384f308122032093ce8508d2151408d40338066049a0a3c2331819025628c80950df61bf494284e0827b18947388f8d24b5034e68a867b1a2d030e0098060816f005c00480b1237d02be6528cb90492337204ec1f701e62fdc12a8cec80670e8c019809d0e26034a04ec3a300660e140fc8e8280bf0c9c90d4055816e027494d81ca8067015401983a3070a098c87a92f280ab0e141d1826306ee43d416f80330ace3a641b18511207a07c402f813900aa122422d80af0279015691880db0186015209ec4d9233616342cc85df0dca4bc209cd231059e0b242f18b7d1bf2030e007931e815f017c2ab80c31d7a02bc7b540b7813a30341188c1a813b309c94d8d4e80bf070400a82be80771a948de403380660e940de838506c6098c16f90110dba005400380b1247500ce1d3838504c600cc01d836300c100ee50283a306ee0bd45268a4b069600ea019c3850746098c1bb90f505be1e9405b803300be0d9c28590f901a63be42e286bd0dda0f5c815853903fa027402e8f7e816f0e9c1b380b714a628241bc89a0816f0d9c1c283a304c60ddc17a82df074e0d2c05b87070272264c281816b0dbe47a43f98fd11e620d14114873c82730e141d18138816f0e141d1826306ee0d8c91890f505be2e843d2888b1346288456680910a1643e406980af1df2171435e832320563a4c14a9273016e07a209cc26306ee041617a803b82da0e844588fb2803300640068005002a00ea079c1f70492091c5ff40d788e611fc499405f85be017a069c38504c62aec0df8376818747b463540af9d7a49ac8cf84c3000e332c7ed409d84c643d477c8c8b139203e45bd405f82ea0e8c1318d6b23be0c7418d83191eda132414b82950a1207a201dd209234500be383850305e5002e0058033070e21ac2b780130066002c017803b01ba02440578104805f175c02f401d801e) (ReplayFast.packedGroup 6 0x5d48d691b5005a48cc06393051ef2245424e80a10c8a18241fa40c7837a0ebc0ba81610a5a3fca043c16105ca081c0928081019e021c09180c71281048e23a81f8818f033c0b081ae810f021c13f8289018e03641dc40c7824a02040678123018e2502091c0870036048a092c2e502c2021c067812500362c844b682c508ea2c747b78122824b2c841ed8b22819f033c09241ed82c20f3c19941a380c228a2067c08705ca068c067811083470a2413f8087071a0f3c091c2e502ea00441e283a70246055404081a282470c7456e41119cfe0822067c38d0cce0b94043846b05260a240fe91b5019e04848a282d0810f0e3409281110cb2021c2358293051205d41cb82e5055a00b423f81ed019e048c232812083db058417281af043e02044b6412582c200ca088c087022209e40b082e5055a194c103817500220e9c172830b08d609fc1cb829108da11d4092896d14462c945888df103da0242092c175002205840008081146224c45018125075e06f40dc931b24890a4617281f9163909e600d82ac82230b940fe8161040d03260b080e10102032423f8473128503860708b2908ee25c2070c47f08e625ba064c29108ee09e2043c6570cc6058406485c50b7a038404340c98cc6195c0ba8011065a0324163846b05260a240b082e5010e04fc090807502210a460b08a8b01022ca213cc161128a02044b8426f84ca0e5a0b6c8a5072d02061cb834d02da020413c8217800228fa0b6c291010300040b08a3907360e5c1a6816d077e1ee47b487b31fa23bc4290857704de05d40088397103613e41cd816d069a13341a182f50102000451d83b702c2495410b426f873609bc1cb4291852200040b08a4c85231b7c148839685a30b341b682d0810302041bb439785ca05d41cb8ae68747142c25f439782ea0dfe0008a1e864f07fc675421991ce314c06f8c6883ab045410c899881db079c1bf80ec83970e2c37c41c583aa071433b81ca86330c9c18c8fb0867f31cc62e830d19050cde65c8dc5061a37aa156c2e504130e5c1568a2b00c20e5c515833716760e940098208866f0e5c1568aef14560e9419b801314f206cc52b83a10f163bec0e88e6916610ab61cb8a2b074a0e8c53c83ff067e06cc1bc83a11e860ab44ef43ff872e28ac1d18a79074a0ffc3c8883a87ff0e941cb8b3b0e0e0e8c7938a7887470e5c5158013067d002e1d1800a8323064400543fba18e002a05bc0b700150a7e14f800a8033006400541ed83da002a113c227001503b6076800a847308e400543f589b2002a1f6d20f00150fae8f1800a8417082c00543e994b2002a1f2ca2700150f8677c800a87bf30540054385870a002a1b1c36300150f5e8cd800a87ab43cc00543d3a3be002a1e8d1f700150d6e1ad800a87931894005428f851e002a142c2850015086e10d800a85130a2400542818502002a149c29300150e361c6800a84fb09f40054287850e002a145c28b001509fe13f800a84f709ec005427784ee002a139c273001509ae135800a878b188c00542ef85de002a171c2e300150a6614c800a877b18b400543a78c52002a10ec21d00150a5614a800a815702ac00540ad815a002a134c26900150cfe172833785620cdc133909305ca0e5c1d3433785ca0ac41d2833f077a000450392cd0f560cda1dec2e516450ece0f58db325c24b540a98350867f0b941d28397067d0e8e387872d074504f62b186df02d63e0c7d7412d8aae141c0b087890d8e416c36083b3025a1cc40218711181204f4260419f833e002a1d9c161180a1b446b9435598d6002a0c1ca4700022cc20b4c2e5072e2c8a0a8c1690e0e13fc1aa87cd0afa05443bc8182874f018451543a5967a000452842b185ca0ac21d1c62d027906ee0dd801e872f000451d42e787161bfa11fcb7d047d067e173819e827b0b9c09e412785ce049a0bcc2e702f107b617381ec836f0b9c0db423985ce08e208dc2e702350e56173858a865b0b9c196408185ce02021c9c2e70881082e173820a87170b9c7c6438985ce41fa1c3c2e70b41032617380c8870b0b9c8c1437f85ce4a8a1bdc2e720650dde1738cc886df0b9c96c436385ce46021b0c2e71d8d0d761738fb686b70b9c8c6434585ce207a19cc2e71fb90c961738f46863b0b9c7e7430b85ce3a4a169c2e70b55007e173801e847f453c34840a585ce066405241bf859203dc02a415594e600045014033958a28e401984da829310342fd402d8292142c173823f0b8a05240ba80110d7a00b430481bf0b5500b601682e5072e0a3c0aa82e5072e46d414484d8857f39d4665412985ce13dc09481d91d1108fe01682e5072e0a3c644415586d6343a0a4c02d05ca0e5c14781751912343c026c5c5249500b60ba804d02be1464026815502ea00b40a4404d809a05541728397051e0a240ba93410dc2399412981c6809b05541728397051e0a240ba804d1cca08fc0e342539c2e09246b3423f848a094c6ba422b840206946884155a35a05520e3cd4f1b9e0c0c6e241a584020eaa0aac2e702ea39942de82e5072e0a3c13f8011236a3a4c0e383810a6e14ec0de82eb24661bac37881a502aa207c8ed85fa834b0b940b081ff0349084e3718f00838f05d473282e5072e0a3c1b781c683ef07dc5cf8bc106162ee20fbc1f7173a2e9a0fbc30306222eea0e3c17505d6)))) (q (q (q (ReplayFast.packedGroup 6 0x19fc002828f05120584034809d03fe041c0ba801104fe0a3c1498289072e0b3408f8195032e061c42f838509560bac0e0869f102101a6016849302ea19fc002827f051200d48a6810302324a041668189222e066c5ca91d0801b0014043828f0512058417280690126031c00680ed03fe064c622824704a23572076c06901260b94144828f010e0014063800d0d520e5a006c2e5000a021c147816122a603b40cc800d064d03b6043828f188a091c67540c7872e05846a58dc1060637248a98cfc8127021c1478289072e024c0768d4a81270a3c0438397197e00b41728667000a09fc14981610126318c6a28ca1010a15e4014879b1d5a1d9c3cf8ceb018e03ce04f800105b9024e04383970126021c66d40ed9b820c2465a40c781ba03ac101819d188901a6043828f01d900b6043828f072e031c016806901e61bcc74840f3805a021c14782891bba39341248d7081db3a441cb4069871a01a2016c38d072e00b407980c7000a1bcc0764125832a0c6a079c38d02ea0b94079836900d103ce092828904fe03cc166838d018e00148da91ad051e0a4c1448175072e058407685c5246618bc306822f00ba45144dd805b08d2047c0168497032a1bb45c491c081e70e340798289024a46d413f805705960b940b080c7051e0e5c62c826481e70e341cb817505ca03cc1b4802c81e70e341478397005a06546778397071a00b40cc8195051e0a240794125871a44742e280c7000a03b6147839702c20b9417580b522a60c6c1cb40b5816a35640768e0682473c1c25041118bb2177c16540c7800a09fc144839702ea0584172838d06e60dac1ba91ad005a031c0ff819524620bfc0078110818f0e341478289018d04468da851907ea08bc304911d0592171c2e284c708ba15ac8e340c7a35a05d47328397005a044437980c682230e5c068c89d19dd031e1b585c5223a084c8d782ac801b1bcc1248d20800b05d400882e5010e001406380d101b2032c0b0820b001a145424c8d24801b05d41cb8f7906d20032068c0d90196058487540c7800a321a006c7010d0e0d3c70a4005871a0b94006800502ea0e5c01692ff06d100160068005071a021c147839702c20b9406580d9093a01a410281951ae2336c049c3091bfd01a60168396801b01a40ed806903ae076406c80cb001a00142b6808704fe0a3c144817500220e5c0b082e5040a0e0429a853f0e36048c0948499032e32fa034c00d071a031c009808704fe0a2417283af02ca412a006c3af074e001413f828905ca15b40ba801102c206f41c0853f0e360c2c6338f7f0bce0f3c2f283dc800b03441c6856d010e09fc144817502c20b941d78005235a399417f80150372079c48a819d093a08242ae81f90c8a04943048110800b0a2413f838d01a20dd40de83af02ea48c42b6801102c2075400285490aba01a40d7817125fe068406a81cc800b0ebc0ea83c5088e003400280150125075632c834081a305d4918838d018e004c2b6808704fe0a24008839702c20b941d781bd06ea00b41e28165117a412c48a80d501a2111c2a4855d0a1a01a40e6c1ed025105961cb802d02ea05c40ec81d5059e19fc70a415b9ae2395418a8cda81db0c5466240c7871a0a4c14481750022059406380ed01962d12063c16502e2031c0ad86d30ada0a3c14981750022058417283af0aba06f482e8f79122a03440fb8209070e07340234209837a15b42568fb11d6e0dd478c41f782c2157413f828f051205d40088397032a065c01683c5074e111c1ae8599246639940fb8128839b031c0b0816505ca0a241478087075e245424c905d01aa3de41cb817501420074672807b197e49b469d416582b6031c0e6827f02ea0ebc0de816524661714925871b0701073613f828902c20b9445e8177075e0af20adc4a7018e15b413f828902ea00441cb83af037a073497f8171122a0e4c28680d503da04a4016815b03f346d428680070752302437684c683db166438d840b1d9e0e020e6c1bd075e031c2b681cd010e09fc1448175002205841728ff30372138c0ad83a7035e43dc66583810d42319c16781ed01b207641b48499067906be0b083af037a0b947f98177037209fc14481750a6a0e0466582bd02cb0b940b083af037a3fcc043828f02ea0e5c06580d903b212646918ceb06220da4686415ba35a059417f91fa818f15b4043827f051205d40b082e5075e06f4063850900d20ac48d681650a6a0e0409281b905fd04960b08397005a0ebc9828f7925fe245424e80a101aa191430482cb229e441c72940698a12129c0de83af0ada09fc1448175002201a497f81710726048c29a838102520bf40924129874e0f8c1c2412580220e1c66582b480d30e9c1e28509094e0b940de83af0ada09fc149828902ea00440b08ff3037213cc27a8177035e049429a8381199601a415a8129036d01a6284815b00d212ec01a86870875049628481bd075e15b4008835d0be2194c167835106d220cc1d191ea818f0b940de83af0ada0a240ba801102c2157406383c5074e048c7f981b902be05dc0d7835d0b3248cc09241af9ede0ebc22380050127024c11c4125851e05d41cb82e505fe0da464d41239ede0e9c1e281bd075e15b413f828902ea004497f81710a2e0344223835d0b323dfc76a80cf8a7e48c41c040c782c20b941d78289072e) (ReplayFast.packedGroup 6 0x3ce6f38c6d1baa30cc6d4408184421342020c023071a09dc14081751d7a0a3428c8397098e02040e8833f066e0b64020408184ee05d475e828d000a0e5c0e8833f010203cc95a8c330f3233646218dfc81e707541cb4081810a00141cb8e611c8e338c2c392b4808300141cb826703061acc730825f1c8d008e13b828102ea3af414680050a3200441cb8667200a01042e18aa725060c2c01181d1067e0cdc0109089010a0b4c2fe82610f363ab43b3879f01e603741cb816103a20cfc19b80eb015e02846168c4d061a2fd2020c00509be05d437d80110a320ddc802866704ee3af414683970082074419f8081033a02be68f825f1a5d020614083970a3240140ba801106ee1bec06384df00820cdc75e84c7000a0d2c34c828d02c240b48438081039a126487f80e4810305d40088179010208b4511408182c20204126825b04210106140800502ea0a340208195033249c40578253039a047c51180cb0102280a129c69902c2037412b40af800a0a0434c828d02c2000412980af04af126487f84d084a70a04146811f0443015c110424d81020e7413a4241945e0e84500422d82c2081c0098001072e02440aa844f164d087e29b854683b707340ed80e48433047c4dd4213971a2e3c11b8b8a835b06b46c882371ac506265be83ec81ab1eb451782e302e206f42b68a2d0a320584514854d02ea06241d792ff122a098c06a80cf0172289423a854b0c7247441eb42118002281416a81e71269050e4ed80010102264c0a18090840714640b8816483f34554290825682f7266400989dc81e307fc07840e18b823afa05ec059085e116420540a38076421a014c011017a0d6a011c281051a001413b8175250a0e5c070817b195202148a1879b1d5a1d9c01480a317de008c65940a3872e09dc654828d01c202141408175250a080c051830704a22fb2051c59b0047008c0514029872e09dc654828d01c20214002817b050205d494288030052080c189830504a230aa014c397051a03840148277195202141408175250a07e42cd8dcd014703ac05141f982ea0e5c1868ebd1bdd03860fc856081af035c00080e084130dec1c4420384060c4c1828dc2840732dc1838cb083f307e4638830518e907e6189830d18dd07de6248da1046a35d20f6c2e503c904be00784ad025e47420f2c6f30dda1bd40f681e50332062c0ca921103e22e4c76841ed8b9a472a0f2c32b06d1002e398800b0e6506b633481ac83c30b5c16c896c83bf0834108829682370a8c152811a83b30004521923f148905f628c817c83af35d46a1824318190756702830d19c107466d78caf061a36fa057c0af12ed07360578977000224e20e3ce99022615fa0dac6150c120a5a057c2e5038e06d4009892f036a071c00980af03c2245a0e3c1c7015e06d449f81e11231071e05781b501020de448f40af836a0e5c05781c700260734172821f12ea0f1c1d081d112f907360da81c705ca004c809821e838f02bc172892e815f00041cb80af036a02041db821f000205d400883970e760e741a6891525fe24cc05c83bf1e7208a4239897d030a0ab20dac1610e760f2c49a41af85aa0b6459841818dee458c1b440d7835e035c23b8a40827f11ac09f8e97030106be06b8934835b06b46b082371b1d06b6120824d1a7e19a46a0416382c60a520d2c2e506fe2b9a0d0c19705cd066e0d68294832f0cd40084191875a00420a8c001126102be91f8936813b000449890bf092a4cec4159041013a0244000899b02a2280a04ec001147900ae29a82f0804f009c62280af00562f92013c09d004d05f61b283948057239c01540cd819a05f20c4c971002624ba0c3c4570c2505969358101035504d608b810b053104a6665832325dd00be0b08999145228bc0178a2c8207058400080810666264c13a802f141103c61d58d1081db03b433986791cbd03b6728866d1ca503a637184b481c70e5c0b08a4b247e2932063c6fb03ca1be203ec40d00f902d66878396815f03a40718bdc813b039c10c402798a603c40134093816a0e5a016c02d170d021e6ba8cdd062a3972034d02b06e60dac0ef404d9a9e32e418a8dea805b0c245d8400d88e21522002c087051e05d40088397005a0e9c006804d18ce19fc351815b005a013433f8069000a021c1728d2502c2454a026c00d009a1664144836b07e90136034800d005a0e9c00d800504fe0a240ba801105ca0e141b581111efe0b3c11685e70bca48c41b48e6505fe49b428c8015026a3b54297856901b60d1c812804d0df101a6006802d010e0a3c1cb817500d21a1c04981b51c29024e1d3801b0022492c351850b032101a6006802d02ea0e9c00d801104161c0437d850b249500d62d28cb8801b024c01a802d001a1a1c1478289072e01a404e80af061235d412a8c0c813b30b412a8e00812700d40068005051e0e5c0b082e51a1e09940ce8119040500d6016800d051e0a241cb8035012602740cc81c6813b0014144816105ca3fe2049c687051e0a24034cde31a9e093c6134035805a003433f800504fe0a240b082e500d20804049914d013a0b3401a8077045e066442f409d82ea00b4172800d0cfe09fc1448161000a01a41008093229a1a1c1478397013a06640d28252813b00d46a6848520b1024e343828f05120272034c02d001a124c24682e50d0e)) (q (ReplayFast.packedGroup 6 0xb60b08029040200340ba80231996001c8cf8213001a05d4011802902c2080409486ed199605bc91885190646069c00e800506e2088c0204029801a008c28c81750ada05c4014802d0646332c918837106d60afc7ab800f002a001c0ae91d1000a00d4379819d00760b8c02bc0b1053100ee02a82ad000a0acc42881d303ed00d61c6800d02ea008c7d3836b000a05c428c856d2462332c00791d10646001c7ab82bf005a00a40b08e7d072202cc01d874d00ae00d405c4057802a434c113403b82e200b4006856d02ea008c9188ccb000e058428c83231f4e0dac73e80b3000a003c8e88015057e0dc401486a300221b2c869829906c600d67ab8005072e0ab4159834f035a385a016c023001a05d40f38069025100a61908203000e3b22011c175001a00a40028277020249ac6c58ebd051a00b401186f306ce14641c680350076015c0b88f5703b6069a02bc161040201046978d2b0cee341201dc381037a030c02040358a6a1a840844029804600a40ce8195006a00b400686f306ce0584100800507d64bfc155839703ae304c01d8309046e3372014c02904dd00d6006802303da09bc011836702c200b41008195050e0e5c7ab8057055a078401a405780460d9c0b0802d040244a40ce818f04fa0a1c002800d0de61bb428c869100ae13dc02e87f080af06f40ba80cf05861fc2026c42100fd00b600680230de61bb428c838d005201340ba8011072e001417083eb015a02ac02c805716ee00b45cc405980da0d1405240578fe22e0402e8df909ee05bc889404d9dd6003437986ed0a3205d41468ebd1b16040419782770042016c02c804d00ae30741218da680b70cbc00181750b9a001426a81011b163af41468161045e017411f8b7d2516166415681c5021214bc29992d70246086202cc00501ba00343798383010a09643cd8767013e03cc000808504b23ab43cf82dd02f2060a02bc23d0476307a026cc0f1afa09546bd403b98260c24653824f17d500a600681ed00473bac011804d001a14640ba8011000a0b84131803b020204d403883eb00520d140b78137072e0704097868e8077003401187ad07b20e3413182e1000a037428c817500760a3475e85cd02ca025493584d502ce13bc27984f505be4acc02b82ad01e60b5c02c87c3086e11ac08383ed073205d40b08a2300c222e42bb87f31d464274539405985c20014076810705a1015e0ba8ebd051a098c00283970cce0d3c480403b8076008a026c00d02ea000c036919f00770b847ba402385ca00340b08519004639f4935839704563dd497f82ab028d008e1728175001a04041cb8161016a064c7bc822a801b0b9401d8023001a0e5c09282ea8077008c00680928047003428c817506e2008c37d80c726421b9401d800f045e013402c8005072e015c09a80d080b300ec00e8057872e015c043404d82ea008c06386e50a324c84007822f0df600ec1b5800d009a0e5c0b0808701023b74050805783ae279c18a824f17e901360ba8023018e1b9428c9321001e08bc37d803b09be00341cb8075014610f4043811d1805008e1b5905302ea48c400285190022016c15680231cca16442cc859f0dc217ec37e81950316407438b83cd172a10ba011c36b20a6016c156816102ea48c40068519072e322437780230be60134040856d02e210bc80e80d702b501360068175246201d41708397191214640268055045e37e45d6906880470e5c006836b00b60dc4644905302ea48c4002851900b20b8408880570532451401140578dde0b8408880550bf6015c6fc858f0ad2097202cc00d06d60e5c64486ef02ea48c428c80810ada05c482581810bba016406c840a80b70b8c2fc8371001a001414c933306e217e428c836b02ea48c402d8eaf1ed6399429786e1025603ec0c584f705963aec1644081872e058410080d080b705d41b8800d000a0a6409985f90a3240141b58081045e451402d8057035604e41cb9149009902060028299010212e402a4081800a06fc14c402381ee0b22006c02306d6414c0ba923104ee0a0475e828d000a146400680dd01024a1494180e5000e49b417f85990b3e1b8437e80d50cce17e4020856d02e2060405e8ebb0d29035615680c302e202e2061c161040207846824081801a0374011836b20a60a040ba8ebd0a32058437d80c7264213d4372803b001e001c263822f044a163c04080b90402341413881ae8173412c1eb80d90cc902060ba8ebd0046031c27a800d01ba0e341b5905304ee0a041468005072e199c34c846b0082030c82580d5017243fc07181d9045205b2020c16104020b02006c38d00460dac829817524620dd41b9827705023af414680050a3205840e693050082070c04086fb018e4c84348869909da00ec00a8187001902060ba8ebd154e131c04041c398fa38fc71e8c331b6d0206126822d04810106011836b20a607340ba8ebd050209dc1568041250a170c941800724da0bfc2cc859f0bf6070c8be40418046001414681751d7a0a0413b80f30a321bec063932103060744372800f045e01040ce81d5186634ba020c00502f22f6a011c277050205d475e828d000a008c0208aa70df6031c0ca81990dca1b8c1568081039a047c02b80f3030607440bc81d5990219dc63f41d19b7a19dc6dd41839c8a19dc72141799866368c62582431cb1) (ReplayFast.packedGroup 6 0xbc06181e9008201c401a810b018100be01085f91e8a1454044820f005d022619281ca80e302842f785bd0042003c1b7404d8186043c050803b092607a434380410226024a01dc00f0142030c038803b0226043c24892e9009a01048428092807705a400780c301424ba4044810b00750226050800f25d201c406180a1105644ec01a4071818602ac0388083000d01c6061800f01424ba4038810f1a0a300412a8d2a80e300ec0b4400f80e202240b480db001e028430681230b46165c2c780c301ce03cc2fd904906b604fc8a68c451bba091c6b840e781ce02240b480db01e7048c0ee40e78112036c00780710246168c2cb858f018617ec288835b015a4534202882b230d036e03880c3021e044c8f2400f801e030c2cb80710246036c07e80f281b701c4050860d024640ec0078597024603cc06180a1078a01c40b480f9203204fc6924089878a0282038c0a10c1601c406187730b2e048c044910301e5022e23b8a348113479406187730b2e022411787f08113030c050860b01ce05b4289808b22760222045c5670aae022a044c0c30b2e1dcc09180db011203ce11782cc81b7039c050812301860f143b9914f059a036c8eb813281cf02841e2860d024604bc06180a1078a440c00340af81e600044c94095988a025405740df80861e2204ac0e701be02520bdc43b008104fe0c58032823f04fc0008a4081e705ec079409392aa024a02fc32900bd02e615d80c28097047c2688142805f012c01780b8807b00f40dd4151880201020a1c1510285068e2878040833f4a9c02040bf8a161b3c3718f012406171c2de80bf0a463aba088c35f0221066e4cd8001026d065e70882331b310436050810d014505ee172817a82ab0b940aa419585ca0cca0c5c2e503f9062617283da830f0b9413a418385ca06e20c0c2e5117905e617281fe82eb0b941b4416d85ca07ea0b3c2e5164d05961728b1c82c70b94573416185ca29ca0aec2e51191056e17288c4828f0b94590414385ca25b209fc2e5165104e61728b24826f0b944ec411185ca29e207dc2e514cd03ce17289a881e3083c10687f081d7098c0614035806a10e402040c19a5634942088d1e817b06cc2a7851d039e133c26b87f90ae500a632b8028813f1b2403cc197022101060208078810b0bcc010407985ca2c42034c2e504090136283855710563c8c0e3811d01c500be025809f049202f2014c2e5076a01e43a74021805200841718057014a0914017804d00d201d407d807e80c30b94511402980420b8c02b802904920292010c2e300420184348808501e21bec34c80d5005e01a402b8029047a01fc060825500b1021615c808180ae00a411e807e80c30084171826301e5016e0338058804346e401b802104f6225417180570102016c02c808501d604dc33e80610f7e44d209bc05904aa00a2095c2e5025504d61728a230026081a05ac339016904ce2c792b6825f04fc4dd802c800b00140b1400d800a0032095c0051a6904a600281de824b0014903400b800a002a091c005036900ae002802a822b00141f440b7800a02da088c005062d04260028330820f00140cf4103800a0fea080c005053d0066002801881ef001417640a9800a02a2079c00507c903c600283e081db001457240e3800a0d5206bc00503350356002829a81a700146f640cf800a0f52064c0052411031e0028ada8187001414a40bf800a3f6a05ec0051a7102e60028d94816b001439940b3800a1cda058c0050e6102be0028c90814b00146b640a3800a0a72050c005052d027e0028d80812b001463c4093800a2ff2043c005185d02060028c7a80ff00146cb4075800a382a038c005037a0ebc1be406d800a3452034c005179501860028e3880b700146da4059800a30f202bc0051ba5013600285ad1ba5012e00291151ba208c46b44041800228c201dc00501a6341201ac005017d00be0028bc8805b00147164029800a38ca012c0051a31001e0128005800a0b9401483b5000d00161728eeb0009008e0118e5b1cb219b46f14029a0a6001a011d2951bce19a433b8de8800f0014003816100523e840ba8023000e04541b48d10805300140038161117a0ebc131817720ba0fb417082e88047001401180131445008e0ba816103450016003839702ea05840ff800502be050c64c40058046058400381ff072e00a40028cef005a326418a8103005d00160028d2f02ea3af414682770502347c6308cf71a0a02bc16c8c328047008c0038175005a2a9c9359242805b05840038397005a0c8c0f280f0805b058400381ff072e05d41b481b08053142c003839702ea1b1c2ad905b21f23af418d402382c2001c0ff83971f3e001c3c48001009500562b78eeb00c100362ca85a30c5e077a003c00d02ea008c6658007233e0dac829816f001e0dc491883230a32005400280290de600b40d382e1000a0f7c01a82ad0532071407b8188806b0bbc34c402d800a04d40f891d105c21fc2014cccb02de0c8c28c8129026a06aa00ac00d02ea008c0148161002a1bcc094801d85ca080200ac2e5001a05d4011836b20a6332c0b7800724620c8c014851902c2080409481a70dda007480e8015055a2e54064804d1a490056002800d02ea008c665800f002a0b8c11f40158cce001400681750046332c003919f002a0dc4016828700ad))) (q (q (ReplayFast.packedGroup 6 0x3aa00dc0050036171c04780df01d1006e002801b0162172c047401b822e00e402d400d800a011400d810f05c6017a002c045001a05a4087806100be0e9c343808f007e00e400280a50fe10186006812280bf0fac050803f0119008e3f882b90aa100360188667008a0034011808f01d200fc2ab8507022e038a011c0450b8e170408b83eb0142008c08582b90fe1003603f82db24d2003202cc1dd02d1011e5e88bb70ce62f52022cebd20e211340228047025604bc021404fa59a01fa023d0710aae017c1414043875e045c0c080cb030605dc11c403b8022041a000c001133900c60008060802f00045264015803a01b2009c08502d1000600080150025003677580a880130d9404f4001801a0024000400d9dd602a40099013001900060008160801b424c03f4009801204b400940098026000402780310122002407c807e80133bac0548707002600ec0d1804f0122155c023800d03363bac0548001006200240de83af022a098c00b854305f2010c1a8820905b2018c0458165012e209c04c80f51071013e775800d033605ac000803b0012004c05482fb00fe1c1c08a8543008605941ab8825104d010e03881e2807700ec00680011dd602442518043033602a40b5806500b205fc1fe877902ca3cc406c81150e0a150c83340438002050409b403b80761aac004800d0026141c2ab8f6d1ae6056400985070aae023c2df811b246d00ee08a8543075e03240de80f7001211f400686670236019c62280a701b2010c1928c4c802f0ebc081400d802607ac0048667098a4b5496e8af501b20abc00680a7007500260098169009e0b8c1d98017001244cc084404f82d2013c035805b018901ae171801301e2016c05d404f802605a428880730236036c03580c50aae013c26f80e7182e04a2027c013023601ac06d8531018a14442b386ed009e01dc00480ba80e705a4009807309e2144408d828300d6031437d80e700721c0c04d40738a221c0408d80c48027020c7758012809709a4055803501aa0f140be403d895a14f42a0826d003d00ee0b89097007600f490f81a702a644cc1a8804a807b05c484b803b00e601bc89981b7007a007c05c8319024d020e00081468027004c27d85530002020c2938166802700cc0098090825f01a4012412d8202032c64340bb80420b8c288806b018a1a6434b86090ca60c9437c84df01760e2a094c2e30d3102ee2e380e6809f02ec0278040811b02348994127829a05bc0d4407d809e01f2092c1c50d2605a2090c0c10241036e035819e808f43bc0ac883321fa036c023407b80a201ea04dd07101360fe2091c2e302d1048605b80e681bb0544233407b81ba01ea053c0dd014d047606e852480a7037402940f381ba03ca03bc0dd00ed046e06e8bf2803b037400e406981ba01a208cc0dd02d9045e17081428227044c0a14111823a050a087c4950285043608c81428217043c0a140cb8196050a080c1ef028502ae0558142815b02b40a140ff8216050a07ec1e7028500be07f81428033021401740138026006207dc2e3018503e60c2812c80f7103403d40f3881a127a074c40d07e1010621e804081cf10d402040db87de010206bc425008103462138040819f10a402040cd88360102062c5f9008103062f98040817f17dc02040bd885a0102037c06f008101ce03980408177101402040b788060102057c515008102a610b816680b3141409e4043880e491a016c129089a0d948388361005a016402084131baa09447074019808601fc00c8eeb016d0066775801902220b8c000856f008601fc0c3850b04c602a405785031c6a439407d83990d9e040c1e98f6d063e00ba054c019022215bc0548157071e0d941f386b5003902a601081108087006406680850559006600080a9003202ec2ad905b0f121b1c02193271812059c00081f9018a0624125818a817701fc0548019016f0004809816680331c641d886e30e96494c31c8019016e06cc2b7854f000204fc0ad815d02ca15dc05e87f51df621140e48145027602ea05bc00102c500661d880c901d203342858667061e02fc1d8871904c60f4400c821d01463db40678e62815315bc041c001026a0552035c48f008101261538126804f009c0908142801700e400587030b961e241fc400b801634b405883c9077a305c79d850d033202a2005cd2d007201ac0058049016e0fe41f98ba30b9610ac0af8083256209a4086408381820344041811707d5034617080d68183004408090d30146030403480d10349030610f85590b02046c0b640b78092002c0358d2d016e0434060810b04e6035e0ba926e818301ac00580b705c20faa05bc0492052270c3c440498072012409240b3832e35ba024c00b0e260f02005c039077a305c7468c110166012436a8509001502ce7468c171a5a05d428483bd079202a636381a080d701ac13d8895050a0f2475890710a1200e42e78c111a5a0d2405480d680d73ac401c85cf182241c469686c70a1202cc388806b0153017c0d040a5856e0392049cd71046a3672045c477011600040b24089a17605a203fca3d000204e2038c483008101360fa8142801f09ac007403b8a2e010201ac21d074e0282017c021018600bc00780a1074e1dcc05b817d203e02a48a78054805f00bc107805700fe08c4052402f8076013400780a1074e) (ReplayFast.packedGroup 5 0x8ec043400181fa06f400087190051000617d8017001603f402780008017002c0808146801705840058147009a04da005c021004e01fc7758263028e011481e816700560d5c0824003824603fc086802f04c603540018015003a451404040038006048c084803300820b348a680372372451402e803d189e0bdc005814b00f9003e333800e808f012c0b44045821e05a200cc01902d100d601a8168804300840b44029805205a2020c0fb02d100fe04e8168807305f40b44033841605a2003c667000d009e179816880470f140b4401d8cfa05a200ac65302d1003e2ee8148801702bc0904003801e045c00280230006007400a40038046003c1718169022e0014019800f0006009c0058005008a01b401c88c3029d00e60228005001e045c001800b0046009c171803900da05a4034819d00de17ac05940398ada170405e81310292046c253817107ed009e002801d00160114013403388fa11dc23f80dd023d008e002800f003a01140058093188a0b8c0b4882b1ae236747298131046e07cc60b8e48803b001400782e302d200cc08b400b801e0aac00282e302d2045c019800f00060b8c0b48117000a002c145801d00f602f4069401d801e002c14582e302d2001406985c10bbe0524002800f05c605a4005828b01a6033c0028003001e0b8c00380490afd002e0078005003a011400782a101460b8c0058051007100761558095022d000e00782e3000a0114001803f003a0a840518023208200e68da822e806711f406e808a804700140078117003a00fc01c82ab05c605a40118094803b00e400782e302d2045c0028045003a009c011c47f006500760029041008a00140078117003a00e401f8023004f024c622402385c605a423e808b019a037423082a52376028a00ec00f05c605a408b8005008a00e410a847d08fe022c0a88041034600ca007c005004e008c002801d008a003c1fc808f094e03040628053041e0e2c0b483bb008e0382029cd2d008a0152011c005008a00e401180548093155c1fc40278d2e0162011c03f0072030c15b8026803b171c2e0812480373c6c17d8118800b001406b80d1008a03b2006c365034900160228025000a044c08880ea800b00340028025003a006c01f8053023a0b8c06c80e48037001400d8052801b00940028069008a00e40c9819d11f2003402d85cb2652028c1528039008a001401280690326067402d85cb11f24ca4051800d03220074011804901e5016e644833b034901261518048804700e400dc8f905c60036022805e800b0114002800d02d2006c005805b00be0fac05080ad1f4a044c011405b808a006c2e3808f007e)) (q (ReplayFast.packedGroup 3 0x3c6c2ac85130ace06740c6807917860e4436286bb020d005626f80b70d921b1435d803a801f003c0cd8eeb00fe005407780a8801f006c003c353004a01a4003819d00e900060078000802f48dc0004007800e000200ac2db0001004e16b80008017031c35d80c1020d0006018800105aa048c02b4003a47e02a2000c02500420c0400180010ade048c13180350016083410d8015008e462c006801f02e64c0c9359275007200cc00981130059005602181788017098c09180188003002c0008eeb007e02a2009c26b00460352000c00b06a600040bc8089002e004c03f800b032a1f3491f800d0f660e7c2be83c30006) (ReplayFast.packedGroup 2 0x200c400980568003045c0188353000e00040078003001a0aa2001c07f1dd6000a000c007001e002482081a5000a0d6400480111e36156428985670032002c0338017186a2e0c063818f0001002e00a800b017e030405a4015802a05ea00cc0090022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27068 : (runProg 6 (evenMask 217) (s27068,get4 s27068 0) p27068).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  intro h16 h20 h22 h27 h30 h38 h64 h78 h87 h91 h93 h102 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27068 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z827 u78 78),(R Z5063 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u107 Z1815 107),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2687 49),(R (R Z7726 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z193 u84 84),(R Z4174 u78 78),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1132,(R (R Z5286 u38 38) u102 102),Z1132,Z1132⟩,⟨(R Z2075 u38 38),(R (R Z7033 u64 64) u128 128),(R Z2075 u38 38),(R Z2075 u38 38)⟩,Z2872⟩,⟨⟨Z385,Z4704,Z385,Z385⟩,⟨Z1307,Z5636,Z1307,Z1307⟩,⟨(R u43 Z2247 43),(R Z7339 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R u124 Z3103 124) u128 128)⟩,⟨⟨(R Z588 u16 16),(R (R Z4879 u38 38) u102 102),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1518 93),Z6012,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨Z2483,(R Z7503 u30 30),Z2483,Z2483⟩,Z3451⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨(R Z931 u84 84),(R Z5126 u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1870,Z6819,Z1870,Z1870⟩,⟨Z2762,(R Z7776 u30 30),Z2762,Z2762⟩⟩,⟨⟨(R Z269 u38 38),(R Z4330 u22 22),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u87 Z1175 87),(R Z5434 u22 22),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z2101 u102 102),Z7196,(R Z2101 u102 102),(R Z2101 u102 102)⟩,(R u113 Z2924 113)⟩,⟨⟨Z402,(R (R Z4743 u38 38) u102 102),Z402,Z402⟩,⟨Z1342,(R (R Z5763 u38 38) u102 102),Z1342,Z1342⟩,⟨(R u45 Z2301 45),(R Z7383 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3163⟩,⟨⟨Z610,(R Z4919 u78 78),Z610,Z610⟩,⟨(R u27 Z1591 27),Z6312,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2516 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3982,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z998 20),(R Z5173 u78 78),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1890,Z6869,Z1890,Z1890⟩,⟨Z2801,(R (R Z7816 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R Z323 u23 23),Z4463,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1191 87),(R (R (R Z5481 u22 22) u38 38) u102 102),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2202,Z7244,Z2202,Z2202⟩,Z2978⟩,⟨⟨Z472,(R (R Z4776 u38 38) u102 102),Z472,Z472⟩,⟨(R u27 Z1367 27),(R (R Z5789 u38 38) u102 102),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u109 Z2324 109),Z7408,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4959 u22 22),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6562,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2551 113),Z7637,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4116,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z5218 u22 22),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2043,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2043,Z2043⟩,⟨(R u87 Z2832 87),(R (R Z7851 u64 64) u128 128),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z356,(R (R Z4592 u38 38) u102 102),Z356,Z356⟩,⟨(R u87 Z1230 87),(R Z5504 u22 22),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u107 Z2229 107),(R (R Z7289 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z509,Z4831,Z509,Z509⟩,⟨Z1451,(R (R Z5833 u38 38) u102 102),Z1451,Z1451⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7449,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3372⟩,⟨⟨Z774,Z5019,Z774,Z774⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6730 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2613 113),Z7679,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3795,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5071 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1828 107),Z6788,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2708 113),(R Z7739 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4186 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1136,(R (R Z5291 u38 38) u102 102),Z1136,Z1136⟩,⟨Z2083,(R Z7062 u16 16),Z2083,Z2083⟩,Z2879⟩,⟨⟨Z389,Z4714,Z389,Z389⟩,⟨Z1315,Z5646,Z1315,Z1315⟩,⟨(R u107 Z2270 107),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u45 Z3117 45)⟩,⟨⟨Z593,Z4896,Z593,Z593⟩,⟨(R u93 Z1550 93),(R (R Z6232 u64 64) u128 128),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u49 Z2491 49),Z7517,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z936,(R Z5152 u78 78),Z936,Z936⟩,⟨Z1877,Z6834,Z1877,Z1877⟩,⟨Z2773,(R Z7783 u30 30),Z2773,Z2773⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4346 u22 22),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u87 Z1179 87),(R Z5438 u22 22),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7216,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2942⟩,⟨⟨Z406,Z4750,Z406,Z406⟩,⟨Z1348,Z5769,Z1348,Z1348⟩,⟨(R u45 Z2310 45),(R Z7389 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z614,Z4927,Z614,Z614⟩,⟨(R u87 Z1606 87),(R (R Z6348 u64 64) u128 128),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2520 113),(R (R Z7577 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4010,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z1002 20),(R Z5183 u78 78),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1996,(R (R Z6877 u64 64) u128 128),Z1996,Z1996⟩,⟨(R Z2813 u23 23),Z7833,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z4559 u38 38) u102 102),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1195 87),(R (R (R Z5486 u22 22) u38 38) u102 102),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2206,Z7249,Z2206,Z2206⟩,(R u124 Z2985 124)⟩,⟨⟨Z478,Z4782,Z478,Z478⟩,⟨(R u27 Z1386 27),(R (R Z5795 u38 38) u102 102),(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u109 Z2328 109),(R Z7425 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4964 u22 22),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1657,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1657,Z1657⟩,⟨(R u113 Z2555 113),Z7646,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4130 u22 22) u78 78),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u93 Z1076 93),(R (R Z5239 u38 38) u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2048,Z6976,Z2048,Z2048⟩,Z2841⟩,⟨⟨Z363,(R (R Z4626 u38 38) u102 102),Z363,Z363⟩,⟨(R u87 Z1237 87),Z5610,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u107 Z2234 107),(R Z7297 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u43 Z519 43),Z4837,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1460 u84 84) u91 91),Z5849,(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7456 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3380⟩,⟨⟨Z809,(R (R Z5032 u38 38) u102 102),Z809,Z809⟩,⟨Z1755,(R Z6748 u16 16),Z1755,Z1755⟩,⟨Z2628,(R (R Z7686 u64 64) u128 128),Z2628,Z2628⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3817,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5095 u22 22) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1849,Z6794,Z1849,Z1849⟩,⟨(R u113 Z2718 113),Z7754,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4214,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1140,Z5302,Z1140,Z1140⟩,⟨Z2093,(R Z7139 u30 30),Z2093,Z2093⟩,(R Z2888 u128 128)⟩,⟨⟨Z393,Z4720,Z393,Z393⟩,⟨Z1322,(R (R Z5753 u38 38) u102 102),Z1322,Z1322⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R u109 Z3139 109)⟩,⟨⟨Z599,Z4903,Z599,Z599⟩,⟨Z1558,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1558,Z1558⟩,⟨(R u113 Z2508 113),Z7528,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z990 20),(R (R (R Z5157 u38 38) u78 78) u102 102),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1881,Z6843,Z1881,Z1881⟩,⟨(R Z2783 u102 102),(R Z7788 u30 30),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4366 u22 22),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u87 Z1183 87),(R Z5467 u22 22),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2175,Z7227,Z2175,Z2175⟩,Z2964⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4760 u38 38) u78 78) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1353,Z5775,Z1353,Z1353⟩,⟨(R u109 Z2314 109),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3206 u128 128)⟩,⟨⟨Z618,Z4932,Z618,Z618⟩,⟨(R u93 (R u87 Z1613 87) 93),Z6450,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u49 Z2526 49),Z7595,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4048,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1006 20),(R Z5189 u78 78),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z2020,Z6889,Z2020,Z2020⟩,⟨Z2818,(R (R Z7839 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u87 Z340 87),Z4566,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1199 87),(R Z5493 u22 22),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u43 Z2217 43),(R (R Z7256 u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2989⟩,⟨⟨Z495,(R (R (R Z4805 u22 22) u38 38) u102 102),Z495,Z495⟩,⟨(R u27 Z1416 27),(R (R Z5822 u38 38) u102 102),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u45 Z2335 45),Z7434,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3321⟩,⟨⟨(R Z747 u16 16),Z4986,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1672,(R (R Z6672 u64 64) u128 128),Z1672,Z1672⟩,⟨(R u49 Z2576 49),(R Z7655 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3680⟩⟩,⟨⟨⟨Z178,(R Z4154 u78 78),Z178,Z178⟩,⟨Z1122,Z5246,Z1122,Z1122⟩,⟨Z2056,Z6990,Z2056,Z2056⟩,Z2847⟩,⟨⟨Z372,(R (R Z4644 u38 38) u102 102),Z372,Z372⟩,⟨Z1247,Z5615,Z1247,Z1247⟩,⟨(R u107 Z2238 107),(R Z7310 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u124 Z3092 124)⟩,⟨⟨(R u107 Z545 107),Z4863,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1497 93),Z5865,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2456 u64 64),(R (R Z7478 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3392⟩,⟨⟨Z813,Z5046,Z813,Z813⟩,⟨(R Z1778 u102 102),(R Z6755 u30 30),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2660,Z7691,Z2660,Z2660⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3830,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z908 u22 22),(R (R Z5100 u22 22) u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1862,Z6803,Z1862,Z1862⟩,⟨Z2731,Z7764,Z2731,Z2731⟩⟩,⟨⟨Z247,Z4234,Z247,Z247⟩,⟨Z1144,Z5308,Z1144,Z1144⟩,⟨(R Z2097 u102 102),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z2097 u102 102),(R Z2097 u102 102)⟩,(R Z2892 u128 128)⟩,⟨⟨Z397,Z4734,Z397,Z397⟩,⟨Z1335,Z5757,Z1335,Z1335⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z605,(R Z4911 u78 78),Z605,Z605⟩,⟨Z1572,Z6302,Z1572,Z1572⟩,⟨(R u113 Z2512 113),Z7552,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z994 20),(R (R (R Z5167 u38 38) u78 78) u102 102),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1886,(R Z6850 u30 30),Z1886,Z1886⟩,⟨Z2787,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z300,Z4448,Z300,Z300⟩,⟨(R u87 Z1187 87),(R Z5475 u22 22),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2180,(R (R Z7237 u64 64) u128 128),Z2180,Z2180⟩,(R Z2972 u60 60)⟩,⟨⟨Z459,(R Z4767 u78 78),Z459,Z459⟩,⟨Z1357,Z5782,Z1357,Z1357⟩,⟨(R u109 Z2320 109),(R Z7402 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u109 Z657 109),(R Z4953 u22 22),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1630,Z6494,Z1630,Z1630⟩,⟨(R u49 Z2530 49),(R (R Z7622 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4092 u38 38) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R Z5213 u22 22),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z2029,Z6907,Z2029,Z2029⟩,⟨(R u87 Z2823 87),(R (R Z7845 u64 64) u128 128),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u87 Z346 87),Z4576,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u20 Z1220 20),(R Z5498 u22 22),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u43 Z2224 43),(R (R Z7277 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2999⟩,⟨⟨Z505,(R Z4809 u22 22),Z505,Z505⟩,⟨(R u20 Z1424 20),(R (R Z5827 u38 38) u102 102),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2358 109),(R (R Z7443 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3327⟩,⟨⟨Z755,(R (R Z5013 u38 38) u102 102),Z755,Z755⟩,⟨(R Z1676 u128 128),(R Z6715 u16 16),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2602 113),Z7674,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3690⟩⟩,⟨⟨⟨Z189,(R Z4166 u78 78),Z189,Z189⟩,⟨Z1127,Z5273,Z1127,Z1127⟩,⟨Z2066,(R Z7003 u30 30),Z2066,Z2066⟩,Z2856⟩,⟨⟨Z381,Z4680,Z381,Z381⟩,⟨(R u93 Z1286 93),(R (R Z5628 u38 38) u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2242,(R Z7333 u16 16),Z2242,Z2242⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R Z559 u91 91),(R (R Z4868 u38 38) u102 102),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1514 93),Z5972,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7488 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3432⟩,⟨⟨Z823,Z5052,Z823,Z823⟩,⟨(R Z1782 u102 102),(R Z6767 u16 16),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u124 Z2671 124),(R Z7703 u30 30),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3769,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z828,(R (R (R Z5065 u38 38) u78 78) u102 102),Z828,Z828⟩,⟨(R u107 Z1818 107),Z6779,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2688 49),Z7728,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4176 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1133,(R (R Z5287 u38 38) u102 102),Z1133,Z1133⟩,⟨Z2080,(R (R Z7036 u64 64) u128 128),Z2080,Z2080⟩,Z2873⟩,⟨⟨Z386,Z4706,Z386,Z386⟩,⟨Z1309,Z5642,Z1309,Z1309⟩,⟨(R u43 Z2249 43),(R Z7340 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R (R u124 Z3104 124) u128 128)⟩,⟨⟨(R Z590 u16 16),(R (R Z4881 u38 38) u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1546 93),(R (R Z6026 u64 64) u128 128),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R Z2484 u128 128),Z7506,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z932 u84 84),(R (R (R Z5149 u38 38) u78 78) u102 102),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1873,(R Z6820 u30 30),Z1873,Z1873⟩,⟨Z2764,(R Z7777 u30 30),Z2764,Z2764⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4332 u22 22),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u87 Z1176 87),(R (R (R Z5435 u22 22) u38 38) u102 102),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7200,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u113 Z2928 113)⟩,⟨⟨Z403,Z4746,Z403,Z403⟩,⟨Z1343,(R (R Z5764 u38 38) u102 102),Z1343,Z1343⟩,⟨(R u45 Z2307 45),(R Z7386 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3179 u64 64)⟩,⟨⟨Z611,(R Z4920 u78 78),Z611,Z611⟩,⟨(R u93 (R u87 Z1600 87) 93),Z6330,(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u113 Z2517 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3984,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z999 20),(R Z5176 u78 78),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u109 Z1930 109),Z6871,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2804,(R (R Z7826 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨Z328,Z4468,Z328,Z328⟩,⟨(R u87 Z1192 87),(R (R (R Z5482 u22 22) u38 38) u102 102),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2203,Z7246,Z2203,Z2203⟩,Z2979⟩,⟨⟨Z475,Z4777,Z475,Z475⟩,⟨(R u27 Z1383 27),(R (R Z5790 u38 38) u102 102),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u109 Z2325 109),(R (R Z7410 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4960 u22 22),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z6566 u64 64) u128 128),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),Z7641,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4118,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R Z5220 u22 22),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z2044,Z6940,Z2044,Z2044⟩,(R u87 Z2833 87)⟩,⟨⟨Z357,Z4602,Z357,Z357⟩,⟨(R u87 Z1231 87),(R Z5505 u22 22),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u107 Z2230 107),(R (R Z7292 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R Z510 u78 78),Z4833,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u124 Z1452 124),(R (R Z5834 u38 38) u102 102),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7450,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3373⟩,⟨⟨Z775,Z5020,Z775,Z775⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6732 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2614 113),(R (R Z7681 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5072 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1833,Z6790,Z1833,Z1833⟩,⟨(R u113 Z2712 113),(R (R (R Z7740 u30 30) u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4188 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1137,Z5293,Z1137,Z1137⟩,⟨Z2084,(R Z7065 u16 16),Z2084,Z2084⟩,Z2882⟩,⟨⟨Z390,Z4715,Z390,Z390⟩,⟨Z1316,Z5648,Z1316,Z1316⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z7353 u16 16) u30 30),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u45 Z3119 45)⟩,⟨⟨Z594,Z4897,Z594,Z594⟩,⟨(R u93 Z1552 93),(R Z6236 u16 16),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u49 Z2505 49),Z7525,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u27 (R u20 Z944 20) 27),(R Z5153 u78 78),(R u27 (R u20 Z944 20) 27),(R u27 (R u20 Z944 20) 27)⟩,⟨Z1878,Z6837,Z1878,Z1878⟩,⟨Z2775,(R Z7784 u30 30),Z2775,Z2775⟩⟩,⟨⟨Z276,(R Z4348 u22 22),Z276,Z276⟩,⟨(R u87 Z1180 87),(R Z5439 u22 22),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7217,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2946⟩,⟨⟨(R u1 Z414 1),(R Z4751 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1349,Z5770,Z1349,Z1349⟩,⟨(R u45 Z2311 45),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z615,Z4928,Z615,Z615⟩,⟨(R u87 Z1607 87),Z6356,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2521 113),Z7578,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4020 u38 38) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z1003 20),(R Z5185 u78 78),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z2006,(R (R Z6880 u64 64) u128 128),Z2006,Z2006⟩,⟨Z2815,Z7834,Z2815,Z2815⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4560 u38 38) u102 102),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1196 87),(R (R (R Z5487 u22 22) u38 38) u102 102),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u43 Z2212 43),Z7251,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u124 Z2986 124)⟩,⟨⟨Z484,Z4783,Z484,Z484⟩,⟨Z1413,(R (R Z5817 u38 38) u102 102),Z1413,Z1413⟩,⟨(R u45 Z2330 45),Z7428,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3261 u128 128)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4965 u22 22),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1659,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1659,Z1659⟩,⟨(R u113 Z2556 113),Z7647,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3654⟩⟩,⟨⟨⟨Z163,(R (R Z4132 u22 22) u78 78),Z163,Z163⟩,⟨(R u93 Z1077 93),Z5242,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2049,Z6977,Z2049,Z2049⟩,Z2843⟩,⟨⟨Z365,(R (R Z4628 u38 38) u102 102),Z365,Z365⟩,⟨Z1241,Z5611,Z1241,Z1241⟩,⟨(R u107 Z2235 107),(R Z7301 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u124 Z3080 124)⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4859,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u93 Z1493 93),Z5853,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7459 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3382⟩,⟨⟨Z810,(R (R Z5034 u38 38) u102 102),Z810,Z810⟩,⟨(R Z1756 u38 38),Z6750,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u20 Z2647 20),(R (R Z7687 u64 64) u128 128),(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3818,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5096 u22 22) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1850,Z6795,Z1850,Z1850⟩,⟨(R u113 Z2719 113),Z7756,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4216,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1141,Z5303,Z1141,Z1141⟩,⟨Z2094,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2094,Z2094⟩,Z2889⟩,⟨⟨Z394,Z4730,Z394,Z394⟩,⟨Z1323,Z5754,Z1323,Z1323⟩,⟨(R u107 Z2275 107),(R (R Z7362 u16 16) u30 30),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z602,(R Z4904 u78 78),Z602,Z602⟩,⟨Z1560,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1560,Z1560⟩,⟨(R u113 Z2509 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z991 20),(R Z5161 u78 78),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1882,Z6846,Z1882,Z1882⟩,⟨(R Z2784 u102 102),(R (R (R Z7790 u30 30) u64 64) u128 128),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4368 u22 22),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u87 Z1184 87),(R Z5468 u22 22),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2176,Z7228,Z2176,Z2176⟩,Z2965⟩,⟨⟨(R u65 Z440 65),(R Z4761 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1354,Z5778,Z1354,Z1354⟩,⟨(R u109 Z2315 109),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u45 Z622 45),Z4933,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u93 Z1614 93),Z6456,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2527 49),(R (R Z7596 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4050 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1007 20),(R Z5192 u78 78),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z2021,Z6895,Z2021,Z2021⟩,⟨(R u87 Z2820 87),(R (R Z7841 u64 64) u128 128),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u87 Z342 87),Z4570,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1201,(R Z5494 u22 22),Z1201,Z1201⟩,⟨(R u43 Z2221 43),(R Z7263 u30 30),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2990⟩,⟨⟨Z499,(R Z4806 u22 22),Z499,Z499⟩,⟨(R u27 (R u20 Z1418 20) 27),(R (R Z5823 u38 38) u102 102),(R u27 (R u20 Z1418 20) 27),(R u27 (R u20 Z1418 20) 27)⟩,⟨(R u45 Z2336 45),(R Z7435 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3322⟩,⟨⟨(R Z748 u16 16),Z4987,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1673 u128 128),(R (R Z6688 u64 64) u128 128),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u49 Z2587 49),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3683⟩⟩,⟨⟨⟨Z182,(R (R (R Z4158 u38 38) u78 78) u102 102),Z182,Z182⟩,⟨Z1124,(R (R Z5269 u38 38) u102 102),Z1124,Z1124⟩,⟨Z2057,(R (R Z6991 u64 64) u128 128),Z2057,Z2057⟩,Z2850⟩,⟨⟨(R Z378 u16 16),(R (R Z4646 u38 38) u102 102),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1253 u84 84),Z5616,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u107 Z2239 107),(R Z7315 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u107 Z547 107),Z4864,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1498 93),Z5868,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2457 u16 16),Z7480,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3395⟩,⟨⟨Z820,Z5047,Z820,Z820⟩,⟨(R Z1779 u102 102),Z6762,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u124 Z2662 124),Z7693,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3833,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,(R (R Z5101 u22 22) u78 78),Z926,Z926⟩,⟨Z1866,(R (R Z6805 u64 64) u128 128),Z1866,Z1866⟩,⟨Z2734,(R (R Z7765 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z249,Z4236,Z249,Z249⟩,⟨Z1145,Z5309,Z1145,Z1145⟩,⟨(R Z2098 u102 102),Z7191,(R Z2098 u102 102),(R Z2098 u102 102)⟩,(R u49 Z2902 49)⟩,⟨⟨Z398,(R Z4736 u22 22),Z398,Z398⟩,⟨Z1336,Z5760,Z1336,Z1336⟩,⟨(R u45 Z2298 45),(R Z7371 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z606,(R (R (R Z4913 u38 38) u78 78) u102 102),Z606,Z606⟩,⟨(R u27 Z1578 27),Z6304,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2513 113),Z7554,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z995 20),(R (R (R Z5168 u38 38) u78 78) u102 102),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1887,(R Z6851 u30 30),Z1887,Z1887⟩,⟨Z2789,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨Z309,Z4452,Z309,Z309⟩,⟨(R u87 Z1188 87),(R Z5477 u22 22),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2199,Z7238,Z2199,Z2199⟩,(R u124 Z2973 124)⟩,⟨⟨Z465,(R Z4769 u22 22),Z465,Z465⟩,⟨Z1359,Z5784,Z1359,Z1359⟩,⟨(R u109 Z2321 109),Z7405,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3211⟩,⟨⟨(R u109 Z659 109),(R Z4956 u22 22),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1646 u16 16) u30 30),Z6526,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2532 49),(R (R Z7626 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4102,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z5214 u22 22) u38 38) u102 102),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z2032,Z6915,Z2032,Z2032⟩,⟨(R u87 Z2828 87),(R (R Z7847 u64 64) u128 128),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z348,Z4582,Z348,Z348⟩,⟨Z1221,(R Z5499 u22 22),Z1221,Z1221⟩,⟨(R u43 Z2225 43),(R (R Z7282 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u43 Z3011 43)⟩,⟨⟨(R Z506 u78 78),(R Z4812 u22 22),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1425,(R (R Z5828 u38 38) u102 102),Z1425,Z1425⟩,⟨(R u109 Z2361 109),(R Z7444 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3328⟩,⟨⟨Z758,Z5015,Z758,Z758⟩,⟨(R Z1677 u128 128),Z6717,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2603 113),Z7675,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3707⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4168 u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1128,Z5276,Z1128,Z1128⟩,⟨Z2067,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2067,Z2067⟩,Z2859⟩,⟨⟨Z382,Z4692,Z382,Z382⟩,⟨(R u93 Z1287 93),(R (R Z5630 u38 38) u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u43 Z2243 43),(R (R Z7334 u16 16) u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨Z565,(R (R Z4876 u38 38) u102 102),Z565,Z565⟩,⟨(R u93 Z1515 93),Z5984,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨Z2476,Z7489,Z2476,Z2476⟩,Z3433⟩,⟨⟨(R Z824 u78 78),Z5053,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1784,(R Z6769 u16 16),Z1784,Z1784⟩,⟨(R Z2677 u84 84),(R (R (R Z7704 u30 30) u64 64) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z829 u78 78),(R Z5068 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u107 Z1819 107),Z6781,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2693 49),(R (R Z7729 u64 64) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4182 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1134,(R (R Z5288 u38 38) u102 102),Z1134,Z1134⟩,⟨Z2081,(R (R Z7052 u64 64) u128 128),Z2081,Z2081⟩,Z2876⟩,⟨⟨Z387,Z4708,Z387,Z387⟩,⟨Z1310,Z5643,Z1310,Z1310⟩,⟨(R u43 Z2251 43),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3105⟩,⟨⟨(R Z591 u16 16),(R (R Z4882 u38 38) u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1547 93),(R (R Z6028 u64 64) u128 128),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R Z2485 u128 128),Z7507,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z933 u84 84),(R Z5150 u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1875,Z6824,Z1875,Z1875⟩,⟨Z2769,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R (R Z4338 u22 22) u38 38) u102 102),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u87 Z1177 87),(R Z5436 u22 22),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z7201 u64 64) u128 128),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u113 Z2934 113)⟩,⟨⟨Z404,Z4747,Z404,Z404⟩,⟨Z1345,(R (R Z5766 u38 38) u102 102),Z1345,Z1345⟩,⟨(R u45 Z2308 45),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z612,(R Z4922 u22 22),Z612,Z612⟩,⟨(R u93 Z1601 93),Z6332,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2518 113),(R (R Z7566 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3990 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1000 20),(R Z5177 u78 78),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u109 Z1931 109),(R (R Z6873 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2809 u23 23),(R (R Z7829 u64 64) u128 128),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z4557 u38 38) u102 102),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1193 87),(R (R (R Z5483 u22 22) u38 38) u102 102),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2204,(R (R Z7247 u64 64) u128 128),Z2204,Z2204⟩,(R u124 Z2983 124)⟩,⟨⟨Z476,Z4779,Z476,Z476⟩,⟨(R u27 Z1384 27),(R (R Z5791 u38 38) u102 102),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u109 Z2326 109),Z7417,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3237⟩,⟨⟨(R Z693 u16 16),(R Z4961 u22 22),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z6568 u64 64) u128 128),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2553 113),(R (R Z7642 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3639⟩⟩,⟨⟨⟨Z159,Z4120,Z159,Z159⟩,⟨(R u87 Z1071 87),(R Z5221 u22 22),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2046,Z6947,Z2046,Z2046⟩,Z2834⟩,⟨⟨Z359,Z4616,Z359,Z359⟩,⟨(R u87 Z1235 87),(R Z5508 u22 22),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u107 Z2232 107),(R Z7293 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R Z511 u78 78),Z4834,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u124 Z1455 124),(R (R Z5837 u38 38) u102 102),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7451,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3375⟩,⟨⟨Z776,(R (R Z5030 u38 38) u102 102),Z776,Z776⟩,⟨Z1731,Z6736,Z1731,Z1731⟩,⟨(R u113 Z2616 113),Z7682,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3811,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5089 u22 22) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1837,(R (R Z6792 u64 64) u128 128),Z1837,Z1837⟩,⟨(R u113 Z2713 113),(R (R Z7747 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4194 u22 22),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1138,Z5296,Z1138,Z1138⟩,⟨Z2085,Z7112,Z2085,Z2085⟩,Z2885⟩,⟨⟨Z391,Z4716,Z391,Z391⟩,⟨Z1317,Z5649,Z1317,Z1317⟩,⟨(R u107 Z2272 107),(R Z7356 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u109 Z3134 109)⟩,⟨⟨Z596,Z4899,Z596,Z596⟩,⟨(R u93 Z1554 93),(R Z6240 u16 16),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u113 Z2506 113),Z7526,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3876,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z981 87),(R Z5155 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1879,(R (R Z6838 u64 64) u128 128),Z1879,Z1879⟩,⟨Z2778,(R (R (R Z7786 u30 30) u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z285,(R Z4350 u22 22),Z285,Z285⟩,⟨(R u87 Z1181 87),(R Z5442 u22 22),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7225,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2953⟩,⟨⟨(R u1 Z423 1),(R (R Z4753 u22 22) u78 78),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1350,Z5772,Z1350,Z1350⟩,⟨(R u45 Z2312 45),(R Z7392 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3189⟩,⟨⟨Z616,(R (R Z4929 u38 38) u102 102),Z616,Z616⟩,⟨Z1608,Z6364,Z1608,Z1608⟩,⟨(R u49 Z2523 49),Z7586,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4030,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1004 20),(R Z5186 u78 78),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z2017,(R (R Z6883 u64 64) u128 128),Z2017,Z2017⟩,⟨Z2816,(R (R Z7836 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨Z335,Z4562,Z335,Z335⟩,⟨(R u87 Z1197 87),(R Z5488 u22 22),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u43 Z2213 43),Z7253,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u124 Z2987 124)⟩,⟨⟨Z488,(R Z4800 u22 22),Z488,Z488⟩,⟨(R u27 Z1414 27),(R (R Z5818 u38 38) u102 102),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u45 Z2332 45),Z7429,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3262 u128 128)⟩,⟨⟨Z724,Z4981,Z724,Z724⟩,⟨Z1663,(R (R Z6628 u64 64) u128 128),Z1663,Z1663⟩,⟨(R u113 Z2557 113),Z7650,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3656⟩⟩,⟨⟨⟨Z172,(R Z4138 u78 78),Z172,Z172⟩,⟨(R u93 (R u87 Z1082 87) 93),Z5243,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z2054,(R (R Z6981 u64 64) u128 128),Z2054,Z2054⟩,Z2844⟩,⟨⟨Z366,(R (R Z4632 u38 38) u102 102),Z366,Z366⟩,⟨Z1242,Z5612,Z1242,Z1242⟩,⟨(R u107 Z2236 107),(R Z7302 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u124 Z3082 124)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z4860 u38 38) u102 102),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u93 Z1494 93),Z5856,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3388⟩,⟨⟨Z811,(R (R Z5035 u38 38) u102 102),Z811,Z811⟩,⟨Z1771,Z6753,Z1771,Z1771⟩,⟨(R Z2649 u60 60),(R Z7688 u30 30),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z883,(R (R Z5097 u22 22) u78 78),Z883,Z883⟩,⟨Z1853,Z6796,Z1853,Z1853⟩,⟨(R u113 Z2720 113),(R (R Z7758 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4224 u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1142,Z5305,Z1142,Z1142⟩,⟨Z2095,(R Z7178 u16 16),Z2095,Z2095⟩,(R Z2890 u128 128)⟩,⟨⟨Z395,Z4732,Z395,Z395⟩,⟨Z1327,Z5755,Z1327,Z1327⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z7364 u16 16) u30 30),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u109 Z3143 109)⟩,⟨⟨Z603,(R (R Z4906 u22 22) u78 78),Z603,Z603⟩,⟨Z1563,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1563,Z1563⟩,⟨(R u113 Z2510 113),(R Z7534 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z992 20),(R (R (R Z5165 u38 38) u78 78) u102 102),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1884,(R (R Z6847 u64 64) u128 128),Z1884,Z1884⟩,⟨(R Z2785 u102 102),(R Z7791 u30 30),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4430,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u87 Z1185 87),(R Z5472 u22 22),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2177,Z7232,Z2177,Z2177⟩,(R Z2968 u60 60)⟩,⟨⟨(R u65 Z446 65),(R Z4763 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,Z5779,Z1355,Z1355⟩,⟨(R u109 Z2316 109),Z7399,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u45 Z625 45),Z4935,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u87 Z1618 87),Z6476,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2528 49),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4064 u22 22),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1008 20),(R Z5209 u22 22),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z2022,(R (R Z6900 u64 64) u128 128),Z2022,Z2022⟩,⟨Z2821,(R (R Z7842 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R u87 Z343 87),Z4574,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u20 Z1218 20),(R Z5495 u22 22),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u43 Z2222 43),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2991⟩,⟨⟨Z500,(R Z4807 u22 22),Z500,Z500⟩,⟨(R u27 Z1419 27),(R (R Z5824 u38 38) u102 102),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u45 Z2339 45),Z7438,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3324⟩,⟨⟨(R Z749 u16 16),Z4989,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1674 u128 128),(R (R Z6708 u64 64) u128 128),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u49 Z2588 49),(R (R Z7672 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3684⟩⟩,⟨⟨⟨Z185,(R (R (R Z4160 u38 38) u78 78) u102 102),Z185,Z185⟩,⟨Z1125,Z5271,Z1125,Z1125⟩,⟨Z2058,Z6999,Z2058,Z2058⟩,Z2852⟩,⟨⟨(R Z379 u16 16),(R (R Z4648 u38 38) u102 102),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1254,(R (R Z5626 u38 38) u102 102),Z1254,Z1254⟩,⟨(R u107 Z2240 107),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u107 Z551 107),Z4866,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1499 93),Z5871,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7482 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3399⟩,⟨⟨Z821,Z5049,Z821,Z821⟩,⟨(R Z1780 u102 102),(R (R Z6763 u64 64) u128 128),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u124 Z2665 124),Z7695,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3842,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z927,(R Z5117 u78 78),Z927,Z927⟩,⟨Z1867,Z6806,Z1867,Z1867⟩,⟨Z2745,(R (R Z7768 u64 64) u128 128),Z2745,Z2745⟩⟩,⟨⟨Z258,(R Z4318 u22 22),Z258,Z258⟩,⟨Z1146,Z5312,Z1146,Z1146⟩,⟨(R Z2099 u102 102),Z7192,(R Z2099 u102 102),(R Z2099 u102 102)⟩,Z2916⟩,⟨⟨Z399,Z4738,Z399,Z399⟩,⟨Z1337,(R (R Z5761 u38 38) u102 102),Z1337,Z1337⟩,⟨(R u45 Z2299 45),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z608,(R Z4916 u78 78),Z608,Z608⟩,⟨(R u27 Z1579 27),Z6306,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2514 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z996 20),(R (R (R Z5170 u38 38) u78 78) u102 102),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1888,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1888,Z1888⟩,⟨Z2792,(R (R Z7802 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨Z318,Z4456,Z318,Z318⟩,⟨(R u87 Z1189 87),(R Z5479 u22 22),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2200,(R Z7239 u30 30),Z2200,Z2200⟩,(R u124 Z2975 124)⟩,⟨⟨Z466,Z4771,Z466,Z466⟩,⟨(R u27 Z1361 27),Z5785,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u109 Z2322 109),Z7406,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4957 u22 22),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z6532 u64 64) u128 128),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2549 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4104,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5216 u22 22),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2038,(R (R Z6916 u64 64) u128 128),Z2038,Z2038⟩,⟨(R u87 Z2829 87),(R (R Z7848 u64 64) u128 128),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z353,Z4586,Z353,Z353⟩,⟨(R (R Z1225 u22 22) u23 23),(R Z5501 u22 22),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨(R u107 Z2227 107),(R (R Z7286 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u43 Z3016 43)⟩,⟨⟨(R Z507 u78 78),Z4828,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u20 Z1427 20),(R (R Z5830 u38 38) u102 102),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R (R Z2381 u78 78) u102 102),Z7447,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,Z3339⟩,⟨⟨Z772,Z5016,Z772,Z772⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6719,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2604 113),(R (R Z7677 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3708⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4170 u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1129,Z5280,Z1129,Z1129⟩,⟨Z2068,(R (R Z7015 u64 64) u128 128),Z2068,Z2068⟩,Z2867⟩,⟨⟨Z383,Z4693,Z383,Z383⟩,⟨(R u93 Z1299 93),(R (R Z5631 u38 38) u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u43 Z2244 43),(R Z7337 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨(R Z586 u16 16),(R (R Z4877 u38 38) u102 102),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1516 93),Z5992,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨Z2479,Z7496,Z2479,Z2479⟩,Z3434⟩,⟨⟨(R Z825 u78 78),Z5056,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u43 Z1789 43),(R (R Z6770 u16 16) u30 30),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2681,(R (R Z7717 u64 64) u128 128),Z2681,Z2681⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5069 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1827 107),(R Z6784 u30 30),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2694 49),(R (R Z7732 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4184 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1135,(R (R Z5290 u38 38) u102 102),Z1135,Z1135⟩,⟨Z2082,(R Z7056 u16 16),Z2082,Z2082⟩,Z2878⟩,⟨⟨Z388,Z4713,Z388,Z388⟩,⟨Z1311,Z5645,Z1311,Z1311⟩,⟨(R u107 Z2269 107),(R Z7347 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u45 Z3108 45)⟩,⟨⟨Z592,Z4887,Z592,Z592⟩,⟨(R u93 Z1549 93),Z6186,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R Z2486 u128 128),(R (R Z7511 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z934,(R Z5151 u78 78),Z934,Z934⟩,⟨Z1876,(R (R Z6828 u64 64) u128 128),Z1876,Z1876⟩,⟨Z2771,(R Z7782 u30 30),Z2771,Z2771⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R Z4340 u22 22) u38 38) u102 102),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u87 Z1178 87),(R Z5437 u22 22),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7210,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2937 113)⟩,⟨⟨Z405,Z4749,Z405,Z405⟩,⟨Z1347,(R (R Z5767 u38 38) u102 102),Z1347,Z1347⟩,⟨(R u45 Z2309 45),(R Z7388 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z613,Z4924,Z613,Z613⟩,⟨(R u93 Z1602 93),Z6342,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2519 113),Z7573,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3557⟩⟩,⟨⟨⟨Z87,(R Z3992 u22 22),Z87,Z87⟩,⟨(R u20 Z1001 20),(R Z5179 u78 78),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1939 u102 102),Z6875,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R Z2810 u23 23),(R (R Z7832 u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z331,(R (R Z4558 u38 38) u102 102),Z331,Z331⟩,⟨(R u87 Z1194 87),(R (R (R Z5484 u22 22) u38 38) u102 102),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2205,(R Z7248 u30 30),Z2205,Z2205⟩,(R u124 Z2984 124)⟩,⟨⟨Z477,Z4780,Z477,Z477⟩,⟨(R u27 Z1385 27),(R (R Z5792 u38 38) u102 102),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u109 Z2327 109),Z7424,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4962 u22 22),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1654,(R Z6578 u30 30),Z1654,Z1654⟩,⟨(R u113 Z2554 113),(R Z7643 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4122 u78 78),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u87 Z1072 87),Z5237,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2047,Z6954,Z2047,Z2047⟩,Z2840⟩,⟨⟨Z360,(R (R Z4624 u38 38) u102 102),Z360,Z360⟩,⟨(R u87 Z1236 87),(R (R Z5609 u38 38) u102 102),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u107 Z2233 107),(R Z7295 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z512,Z4836,Z512,Z512⟩,⟨(R u124 Z1458 124),Z5845,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7452 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3378⟩,⟨⟨Z808,(R (R Z5031 u38 38) u102 102),Z808,Z808⟩,⟨(R Z1754 u38 38),(R (R Z6747 u64 64) u128 128),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2617 113),(R (R Z7684 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R (R Z5094 u22 22) u38 38) u78 78) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1838,Z6793,Z1838,Z1838⟩,⟨(R u113 Z2714 113),(R (R Z7753 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4196 u22 22),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1139,Z5298,Z1139,Z1139⟩,⟨Z2092,(R (R Z7117 u64 64) u128 128),Z2092,Z2092⟩,(R Z2887 u128 128)⟩,⟨⟨Z392,Z4718,Z392,Z392⟩,⟨Z1321,Z5652,Z1321,Z1321⟩,⟨(R u107 Z2273 107),(R Z7357 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u109 Z3137 109)⟩,⟨⟨Z597,Z4900,Z597,Z597⟩,⟨Z1556,(R Z6276 u16 16),Z1556,Z1556⟩,⟨(R u113 Z2507 113),Z7527,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z986 u84 84) u91 91),(R Z5156 u78 78),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1880,(R Z6839 u30 30),Z1880,Z1880⟩,⟨(R Z2781 u102 102),(R Z7787 u30 30),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4352 u22 22),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1182 87),(R (R (R Z5465 u22 22) u38 38) u102 102),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2155,(R (R Z7226 u64 64) u128 128),Z2155,Z2155⟩,Z2956⟩,⟨⟨(R u65 Z434 65),(R Z4758 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1351,Z5774,Z1351,Z1351⟩,⟨(R u109 Z2313 109),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3205 u128 128)⟩,⟨⟨Z617,Z4930,Z617,Z617⟩,⟨(R u93 (R u87 Z1612 87) 93),(R (R Z6400 u64 64) u128 128),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u49 Z2525 49),(R (R Z7587 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4036,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1005 20),(R Z5188 u78 78),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z2018,(R Z6885 u16 16),Z2018,Z2018⟩,⟨(R u87 Z2817 87),Z7837,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u87 Z336 87),Z4563,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1198 87),(R Z5489 u22 22),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u43 Z2214 43),Z7255,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u124 Z2988 124)⟩,⟨⟨Z489,(R Z4803 u22 22),Z489,Z489⟩,⟨(R u27 (R u20 Z1415 20) 27),(R (R Z5819 u38 38) u102 102),(R u27 (R u20 Z1415 20) 27),(R u27 (R u20 Z1415 20) 27)⟩,⟨(R u45 Z2333 45),(R (R Z7433 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3263⟩,⟨⟨(R Z746 u16 16),(R (R Z4983 u38 38) u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1668,(R (R Z6670 u64 64) u128 128),Z1668,Z1668⟩,⟨(R u113 Z2558 113),(R (R Z7651 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3660⟩⟩,⟨⟨⟨Z176,(R Z4150 u78 78),Z176,Z176⟩,⟨(R u93 (R u87 Z1083 87) 93),Z5245,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2055,Z6982,Z2055,Z2055⟩,Z2846⟩,⟨⟨Z369,(R (R Z4636 u38 38) u102 102),Z369,Z369⟩,⟨Z1243,Z5613,Z1243,Z1243⟩,⟨(R u107 Z2237 107),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u107 Z542 107),Z4861,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1495 93),Z5864,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,Z7474,Z2435,Z2435⟩,Z3390⟩,⟨⟨Z812,Z5042,Z812,Z812⟩,⟨Z1772,Z6754,Z1772,Z1772⟩,⟨(R u124 Z2659 124),Z7690,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3825,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z898 20),(R (R Z5098 u22 22) u78 78),(R u20 Z898 20),(R u20 Z898 20)⟩,⟨Z1856,Z6801,Z1856,Z1856⟩,⟨(R u113 Z2726 113),(R (R Z7762 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z244,Z4233,Z244,Z244⟩,⟨Z1143,Z5306,Z1143,Z1143⟩,⟨(R Z2096 u102 102),(R Z7180 u16 16),(R Z2096 u102 102),(R Z2096 u102 102)⟩,(R Z2891 u128 128)⟩,⟨⟨Z396,(R Z4733 u78 78),Z396,Z396⟩,⟨(R Z1333 u30 30),Z5756,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u107 Z2277 107),(R (R Z7365 u16 16) u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u109 Z3145 109)⟩,⟨⟨Z604,(R Z4908 u78 78),Z604,Z604⟩,⟨(R Z1571 u78 78),Z6296,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u113 Z2511 113),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z993 20),(R (R (R Z5166 u38 38) u78 78) u102 102),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1885,(R Z6849 u30 30),Z1885,Z1885⟩,⟨(R Z2786 u102 102),(R (R (R Z7793 u30 30) u64 64) u128 128),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R Z4440 u38 38) u102 102),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u87 Z1186 87),(R (R (R Z5473 u22 22) u38 38) u102 102),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2178,Z7236,Z2178,Z2178⟩,(R Z2970 u60 60)⟩,⟨⟨Z455,(R Z4766 u78 78),Z455,Z455⟩,⟨Z1356,Z5781,Z1356,Z1356⟩,⟨(R u109 Z2317 109),Z7401,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3209⟩,⟨⟨(R u45 Z627 45),Z4936,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1625,(R (R Z6492 u64 64) u128 128),Z1625,Z1625⟩,⟨(R u49 Z2529 49),(R (R Z7611 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4071,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1009 20),(R Z5212 u22 22),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z2025,Z6906,Z2025,Z2025⟩,⟨(R u87 Z2822 87),Z7843,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u87 Z345 87),Z4575,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u20 Z1219 20),(R Z5497 u22 22),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u43 Z2223 43),(R (R Z7271 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2997⟩,⟨⟨Z501,(R Z4808 u22 22),Z501,Z501⟩,⟨(R u27 (R u20 Z1421 20) 27),(R (R Z5826 u38 38) u102 102),(R u27 (R u20 Z1421 20) 27),(R u27 (R u20 Z1421 20) 27)⟩,⟨(R u109 Z2356 109),Z7442,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3325⟩,⟨⟨Z752,Z4990,Z752,Z752⟩,⟨(R Z1675 u128 128),Z6713,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2591 49),Z7673,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3688⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4162 u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1126,Z5272,Z1126,Z1126⟩,⟨Z2059,(R (R Z7000 u64 64) u128 128),Z2059,Z2059⟩,Z2853⟩,⟨⟨Z380,Z4676,Z380,Z380⟩,⟨(R Z1279 u29 29),(R (R Z5627 u38 38) u102 102),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u107 Z2241 107),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u124 Z3098 124)⟩,⟨⟨(R u107 Z556 107),Z4867,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1513 93),Z5970,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7485 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3415⟩,⟨⟨Z822,Z5050,Z822,Z822⟩,⟨Z1781,(R Z6764 u16 16),Z1781,Z1781⟩,⟨(R u124 Z2668 124),(R (R Z7696 u64 64) u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3847,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z930 u84 84),(R (R (R Z5119 u38 38) u78 78) u102 102),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1869,Z6813,Z1869,Z1869⟩,⟨(R (R Z2757 u22 22) u38 38),(R (R (R Z7775 u30 30) u64 64) u128 128),(R (R Z2757 u22 22) u38 38),(R (R Z2757 u22 22) u38 38)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4320 u22 22),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1147,(R Z5433 u22 22),Z1147,Z1147⟩,⟨Z2100,(R Z7193 u30 30),Z2100,Z2100⟩,(R u113 Z2921 113)⟩,⟨⟨Z400,Z4741,Z400,Z400⟩,⟨Z1341,(R (R Z5762 u38 38) u102 102),Z1341,Z1341⟩,⟨(R u45 Z2300 45),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3158⟩,⟨⟨Z609,(R Z4917 u78 78),Z609,Z609⟩,⟨Z1582,Z6310,Z1582,Z1582⟩,⟨(R u113 Z2515 113),Z7558,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3978 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z997 20),(R (R (R Z5171 u38 38) u78 78) u102 102),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1889,(R (R Z6862 u64 64) u128 128),Z1889,Z1889⟩,⟨Z2795,(R (R Z7814 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R Z321 u23 23),Z4461,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1190 87),(R Z5480 u22 22),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2201,Z7242,Z2201,Z2201⟩,(R u124 Z2976 124)⟩,⟨⟨Z471,Z4774,Z471,Z471⟩,⟨(R u27 Z1365 27),Z5788,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u109 Z2323 109),Z7407,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4958 u22 22) u38 38) u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6538,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2550 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3632⟩⟩,⟨⟨⟨Z141,Z4108,Z141,Z141⟩,⟨(R (R Z1067 u22 22) u29 29),(R Z5217 u22 22),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z2041,(R Z6920 u16 16),Z2041,Z2041⟩,⟨(R u87 Z2831 87),(R (R Z7850 u64 64) u128 128),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z354,Z4588,Z354,Z354⟩,⟨(R u87 Z1229 87),(R Z5502 u22 22),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u107 Z2228 107),Z7288,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨(R Z508 u78 78),(R (R Z4830 u38 38) u102 102),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u20 Z1430 20),(R (R Z5831 u38 38) u102 102),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7448,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3353⟩,⟨⟨Z773,Z5017,Z773,Z773⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6726,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2605 113),Z7678,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3710⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4172 u78 78),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1130,Z5283,Z1130,Z1130⟩,⟨Z2069,(R (R Z7030 u64 64) u128 128),Z2069,Z2069⟩,Z2869⟩,⟨⟨Z384,Z4695,Z384,Z384⟩,⟨(R Z1304 u91 91),Z5633,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2246 43),(R Z7338 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u124 Z3102 124)⟩,⟨⟨(R Z587 u16 16),(R (R Z4878 u38 38) u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1517 93),Z6010,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R Z2482 u128 128),Z7502,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3439⟩,⟨⟨(R Z826 u78 78),(R (R Z5058 u22 22) u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u43 Z1793 43),(R Z6774 u16 16),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2682 49),(R (R Z7722 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27068 ok27068)
