import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s24459 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195253) (lf 57349) (lf 57349)) (node (lf 15369314469) (lf 927828389891653660) (lf 15369314469) (lf 15369314469)) (node (lf 8412670172895966150788) (lf 1044957720103157796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1941613)) (node (node (lf 92919001391241) (lf 774706000279396382) (lf 92919001391241) (lf 92919001391241)) (node (lf 33538393350157) (lf 9371846796239801221150) (lf 33538393350157) (lf 33538393350157)) (node (lf 123158994157712) (lf 1098966279136378888) (lf 123158994157712) (lf 123158994157712)) (lf 8523800679)) (node (node (lf 79724190736521) (lf 16643981379) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443220153) (lf 7822320312737077985344) (lf 16443220153) (lf 16443220153)) (node (lf 679963) (lf 882793497827508244) (lf 679963) (lf 679963)) (lf 3187075)) (node (node (lf 88520954912905) (lf 9298167898639304491024) (lf 88520954912905) (lf 88520954912905)) (node (lf 1423205656265465900) (lf 9372081019704308629600) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1925283) (lf 15570567272) (lf 1925283) (lf 1925283)) (lf 3244349))) (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (node (lf 31339370061861) (lf 918839882200645660) (lf 31339370061861) (lf 31339370061861)) (node (lf 128106595131529) (lf 14966669354) (lf 128106595131529) (lf 128106595131529)) (lf 9298226494919463764140)) (node (node (lf 11476787339) (lf 1144006672784883747) (lf 11476787339) (lf 11476787339)) (node (lf 103915460010125) (lf 9372080983420424912926) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002017000365523092) (lf 738678309214519308) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13872496543862660726840)) (node (node (lf 11879587985) (lf 8264825971336519286800) (lf 11879587985) (lf 11879587985)) (node (lf 104465954029718) (lf 8265096213702441074752) (lf 104465954029718) (lf 104465954029718)) (node (lf 2056347) (lf 828753601639153702) (lf 2056347) (lf 2056347)) (lf 3408145)) (node (node (lf 1269899) (lf 1134990677302804504) (lf 1269899) (lf 1269899)) (node (lf 1581247) (lf 1044957718224109576) (lf 1581247) (lf 1581247)) (node (lf 15638241477) (lf 130852890460196) (lf 15638241477) (lf 15638241477)) (lf 3375433))) (node (node (node (lf 11074117765) (lf 1008913528579162128) (lf 11074117765) (lf 11074117765)) (node (lf 128104984289447) (lf 13825064988) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928551710733) (lf 1062972119954849848) (lf 59928551710733) (lf 59928551710733)) (lf 1126035163149394130)) (node (node (lf 918828891648401546) (lf 927847087293972544) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449600043) (lf 9371900844932887904296) (lf 7449600043) (lf 7449600043)) (node (lf 1728663) (lf 8707601870102859120652) (lf 1728663) (lf 1728663)) (lf 2072827)) (node (node (lf 10182728842672787832836) (lf 6346391609265000529936) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 2039993) (lf 116561655005256) (lf 2039993) (lf 2039993)) (node (lf 14832804045) (lf 855780696961564720) (lf 14832804045) (lf 14832804045)) (lf 3391773)) (node (node (lf 8191210140627843104918) (lf 7822194189957278826520) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1441187618913452080) (lf 122606285078542) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16577781927) (lf 103365904662576) (lf 16577781927) (lf 16577781927)) (lf 3391829))) (node (node (node (lf 1122313) (lf 13087473688) (lf 1122313) (lf 1122313)) (node (lf 15771984011) (lf 92369580261406) (lf 15771984011) (lf 15771984011)) (node (lf 113813078204559) (lf 15839518828) (lf 113813078204559) (lf 113813078204559)) (lf 16443662549)) (node (node (lf 113810124955783) (lf 13691805772) (lf 113810124955783) (lf 113810124955783)) (node (lf 11215908654132547092496) (lf 9298077842039919706156) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 5973286937) (lf 81373390077966) (lf 5973286937) (lf 5973286937)) (lf 1139548161054572732)) (node (node (lf 10268893331) (lf 7600923328666862616592) (lf 10268893331) (lf 10268893331)) (node (lf 12684976283) (lf 136353267253326) (lf 12684976283) (lf 12684976283)) (node (lf 193520556818524) (lf 12349341752) (lf 193520556818524) (lf 193520556818524)) (lf 3326245)) (node (node (lf 1008911880453079184) (lf 9298086838244058185752) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 46734412161093) (lf 122606687879206) (lf 46734412161093) (lf 46734412161093)) (lf 1117020816129425608) (lf 3162467)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1144001175226662940) (lf 1368103) (lf 1368103)) (node (lf 15503843527) (lf 1004396186532397094) (lf 15503843527) (lf 15503843527)) (lf 110016824868412175078228012)) (node (node (lf 6198790635083801870468) (lf 954870333990141982) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59927477723173) (lf 9150512888952648220702) (lf 59927477723173) (lf 59927477723173)) (node (lf 1990867) (lf 6936768480020026228744) (lf 1990867) (lf 1990867)) (lf 2040055)) (node (node (lf 88520417992841) (lf 17046986878) (lf 88520417992841) (lf 88520417992841)) (node (lf 12684927125) (lf 9371846814931498893376) (lf 12684927125) (lf 12684927125)) (node (lf 104576584825608356753915930) (lf 96766955749396) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3293443)) (node (node (lf 7969822190145161576596) (lf 139647641436176) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16980123837) (lf 9372081032898448162936) (lf 16980123837) (lf 16980123837)) (node (lf 7315726437) (lf 16375873652) (lf 7315726437) (lf 7315726437)) (lf 3408193))) (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999397) (lf 1116998268757737500) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302231115) (lf 1004406082808283184) (lf 5302231115) (lf 5302231115)) (lf 8523735143)) (node (node (lf 1155085) (lf 1008900885470511148) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 105564391079976) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 974931) (lf 87970325872652) (lf 974931) (lf 974931)) (lf 1121531563521802424)) (node (node (lf 3422724115) (lf 9371630615761105649680) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974287171734) (lf 9371900858127027437632) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6510321741) (lf 792727003643379754) (lf 6510321741) (lf 6510321741)) (lf 3178773)) (node (node (lf 10478164980977407000588) (lf 7822131139562495524888) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114341567) (lf 1004380791624548364) (lf 17114341567) (lf 17114341567)) (node (lf 15906676901) (lf 96768432144426) (lf 15906676901) (lf 15906676901)) (lf 3342667))) (node (node (node (lf 13221798021) (lf 13087408144) (lf 13221798021) (lf 13221798021)) (node (lf 128104984289445) (lf 1117009263874179100) (lf 128104984289445) (lf 128104984289445)) (node (lf 12249124504285601153036) (lf 1044957721713770556) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 68727597867109)) (node (node (lf 2080514063) (lf 12885426211) (lf 2080514063) (lf 2080514063)) (node (lf 11142112670088564097038) (lf 136350717116456) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 1630359) (lf 8707628891700623392780) (lf 1630359) (lf 1630359)) (lf 2056435)) (node (node (lf 10268876947) (lf 9371657637358869921808) (lf 10268876947) (lf 10268876947)) (node (lf 16711622825) (lf 139651399532616) (lf 16711622825) (lf 16711622825)) (node (lf 794719) (lf 1098975076840013872) (lf 794719) (lf 794719)) (lf 3522845)) (node (node (lf 106113677910169) (lf 7379562404179991855128) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557171377) (lf 1004399483456716814) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500755017) (lf 12616958002) (lf 66527500755017) (lf 66527500755017)) (lf 3539285))) (node (node (node (lf 40134926082057) (lf 92361661374492) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538393350187) (lf 8264916051025648255006) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893214353) (lf 6936606350433440595976) (lf 13893214353) (lf 13893214353)) (lf 16712114405)) (node (node (lf 927828394321764490) (lf 14228414548) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 106114751733905) (lf 116559775957036) (lf 106114751733905) (lf 106114751733905)) (node (lf 16711885013) (lf 792721504877281294) (lf 16711885013) (lf 16711885013)) (lf 2089087)) (node (node (lf 10671546515) (lf 9371810759746200797200) (lf 10671546515) (lf 10671546515)) (node (lf 104466222497946) (lf 123159530176596) (lf 104466222497946) (lf 104466222497946)) (node (lf 843877) (lf 1071960076145508412) (lf 843877) (lf 843877)) (lf 3211569)) (node (node (lf 417827) (lf 9371900836136794882072) (lf 417827) (lf 417827)) (node (lf 97926681079912863791333380) (lf 122608164274236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1117020815994978472) (lf 3342691)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 15503515783) (lf 1134999473395925020) (lf 15503515783) (lf 15503515783)) (node (lf 57729259970569) (lf 1071979318001647654) (lf 57729259970569) (lf 57729259970569)) (lf 139104127590605)) (node (node (lf 7379454317793767399556) (lf 13087522846) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318390292621) (lf 9371900839435329765406) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726248130400632900) (lf 101164197019656) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2023655)) (node (node (lf 97316510998665) (lf 1144052852273938467) (lf 97316510998665) (lf 97316510998665)) (node (lf 103366442385556) (lf 112163071557696) (lf 103366442385556) (lf 103366442385556)) (node (lf 1810587) (lf 828752502127525924) (lf 1810587) (lf 1810587)) (lf 3547567)) (node (node (lf 1269787) (lf 756688302966538264) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 122606285029384) (lf 12953559213) (lf 12953559213)) (node (lf 7852630117) (lf 6789194542823244169252) (lf 7852630117) (lf 7852630117)) (lf 3522881))) (node (node (node (lf 2483200005) (lf 3473791) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128457) (lf 954873077803057180) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758980235) (lf 14161412144) (lf 13758980235) (lf 13758980235)) (lf 131407344877774)) (node (node (lf 42334217707533) (lf 1144021519279570988) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449485351) (lf 109962437656616) (lf 7449485351) (lf 7449485351)) (node (lf 581655) (lf 1044923083876270092) (lf 581655) (lf 581655)) (lf 2056315)) (node (node (lf 945840594210685075) (lf 900799095143366672) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 66524816023593) (lf 138551351017536) (lf 66524816023593) (lf 66524816023593)) (node (lf 8389369941) (lf 882798996190953514) (lf 8389369941) (lf 8389369941)) (lf 3326229)) (node (node (lf 1302559) (lf 9297870665461944008728) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 1004396184787566604) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 130853293113386) (lf 1892455) (lf 1892455)) (lf 3457357))) (node (node (node (lf 9597689991) (lf 774708756306296856) (lf 9597689991) (lf 9597689991)) (node (lf 128105521225897) (lf 1135030259721961500) (lf 128105521225897) (lf 128105521225897)) (node (lf 8707854107422429315212) (lf 1071979319612260414) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13724936103172250681444)) (node (node (lf 2080497671) (lf 1116999922857476160) (lf 2080497671) (lf 2080497671)) (node (lf 4362477613) (lf 7379562415175108132908) (lf 4362477613) (lf 4362477613)) (node (lf 6510288981) (lf 101164465455116) (lf 6510288981) (lf 6510288981)) (lf 14020088513050675347548)) (node (node (lf 117108257235077) (lf 9371702673355143708688) (lf 117108257235077) (lf 117108257235077)) (node (lf 16711688377) (lf 9298113888429124780108) (lf 16711688377) (lf 16711688377)) (node (lf 1843423) (lf 129753110380594) (lf 1843423) (lf 1843423)) (lf 3473695)) (node (node (lf 123708011454623) (lf 105563317338136) (lf 123708011454623) (lf 123708011454623)) (node (lf 869299194305118368) (lf 1004407180038225934) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13282128667113555558440) (lf 103366441533496) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3391835))) (node (node (node (lf 79791760605869320014209030) (lf 116559171977244) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 24741897609229) (lf 7379562407478526738462) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101173961) (lf 747685508200841224) (lf 15101173961) (lf 15101173961)) (lf 16980549845)) (node (node (lf 9346855575561) (lf 1135023667417153620) (lf 9346855575561) (lf 9346855575561)) (node (lf 105564995911824) (lf 9298167914032467279916) (lf 105564995911824) (lf 105564995911824)) (node (lf 15101272217) (lf 8781505941087655018510) (lf 15101272217) (lf 15101272217)) (lf 14093884494345342271550)) (node (node (lf 1253401) (lf 9298077826646756917264) (lf 1253401) (lf 1253401)) (node (lf 137451571331226) (lf 138552693194836) (lf 137451571331226) (lf 137451571331226)) (node (lf 1892581) (lf 1044942876427747396) (lf 1892581) (lf 1892581)) (lf 3227955)) (node (node (lf 1351717) (lf 138548666662936) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 130856850292846) (lf 125908377215173) (lf 125908377215173)) (lf 16846266603) (lf 3342697)))) (node (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 31338833174565) (lf 954857684640038940) (lf 31338833174565) (lf 31338833174565)) (node (lf 12101532535098123534344) (lf 1004406082405629994) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 1135037413930598604)) (node (node (lf 10403029131) (lf 11274616867) (lf 10403029131) (lf 10403029131)) (node (lf 130303739125901) (lf 136350046027806) (lf 130303739125901) (lf 130303739125901)) (node (lf 9003002018649834406084) (lf 720654015100207116) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13872496543863466164312)) (node (node (lf 11879456909) (lf 5829855753602429288464) (lf 11879456909) (lf 11879456909)) (node (lf 134153036398740) (lf 7822347334334842257472) (lf 134153036398740) (lf 134153036398740)) (node (lf 2056403) (lf 11007164452) (lf 2056403) (lf 2056403)) (lf 3326217)) (node (node (lf 10671579283) (lf 954846689523630104) (lf 10671579283) (lf 10671579283)) (node (lf 4362592287) (lf 1004399483054063624) (lf 4362592287) (lf 4362592287)) (node (lf 7852564517) (lf 101166076067876) (lf 7852564517) (lf 7852564517)) (lf 3227973))) (node (node (node (lf 10000343173) (lf 107212047613968) (lf 10000343173) (lf 10000343173)) (node (lf 92919941079177) (lf 954875276826345500) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634004080183119200394) (lf 130856849883186) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1990771)) (node (node (lf 112711552868493) (lf 900827140743299136) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228210727) (lf 9298086847040151207976) (lf 4228210727) (lf 4228210727)) (node (lf 2023641) (lf 10738565132) (lf 2023641) (lf 2023641)) (lf 8523833451)) (node (node (lf 15944596496389) (lf 9663905808) (lf 15944596496389) (lf 15944596496389)) (node (lf 1405189058262794264) (lf 9372081002112122585152) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 8389369885) (lf 11409817642) (lf 8389369885) (lf 8389369885)) (lf 3473689)) (node (node (lf 10551960982613777367054) (lf 9150341748868272947224) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738222010417) (lf 1044957718492545036) (lf 35738222010417) (lf 35738222010417)) (node (lf 16577798375) (lf 8560118009296671146032) (lf 16577798375) (lf 16577798375)) (lf 3440975))) (node (node (node (lf 13355835527) (lf 1008913529116033048) (lf 13355835527) (lf 13355835527)) (node (lf 8560118009301034107016) (lf 17046683676) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12322920488879339913230) (lf 1062977070374420584) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 139104933028083)) (node (node (lf 87420906365063) (lf 1144021520621748288) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362477585) (lf 8265042159511796252716) (lf 4362477585) (lf 4362477585)) (node (lf 6510288969) (lf 127552744914956) (lf 6510288969) (lf 6510288969)) (lf 14020088509751603462204)) (node (node (lf 1237015) (lf 9297933711458680799248) (lf 1237015) (lf 1237015)) (node (lf 136902151184537) (lf 9298276018015710412876) (lf 136902151184537) (lf 136902151184537)) (node (lf 1843297) (lf 882806692772347960) (lf 1843297) (lf 1843297)) (lf 3195173)) (node (node (lf 123708011454609) (lf 7822338305145354944536) (lf 123708011454609) (lf 123708011454609)) (node (lf 1614019) (lf 1004399483859370004) (lf 1614019) (lf 1614019)) (node (lf 136904835915977) (lf 127555966140476) (lf 136904835915977) (lf 136904835915977)) (lf 3440993))) (node (node (node (lf 92919001325703) (lf 1597468) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926403964941) (lf 9150449838557864919070) (lf 59926403964941) (lf 59926403964941)) (node (lf 123159128408264) (lf 828750301493657608) (lf 123159128408264) (lf 123159128408264)) (lf 8121147507)) (node (node (lf 1224988445433233416) (lf 1144037461594194016) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1378164161560985618) (lf 139649520484396) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 761931) (lf 738678309751390228) (lf 761931) (lf 761931)) (lf 1148555359906676926)) (node (node (lf 10330573028832560988180) (lf 116557896908816) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 68723839311917) (lf 9372081013107238862932) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990887) (lf 13154648132) (lf 1990887) (lf 1990887)) (lf 3178809)) (node (node (lf 10773348921001831055364) (lf 756691601501437980) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8412670172896167502018) (lf 1004396186398179364) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040943819) (lf 3342701))))) (node (node (node (node (node (lf 155653) (lf 3277173) (lf 155653) (lf 155653)) (node (lf 11611185285) (lf 954849988058529820) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 1062972118612672548) (lf 1630279) (lf 1630279)) (lf 68726792233005)) (node (node (lf 110511187435657) (lf 774706001822973982) (lf 110511187435657) (lf 110511187435657)) (node (lf 59927477755949) (lf 112160789856286) (lf 59927477755949) (lf 59927477755949)) (node (lf 696403) (lf 10738532360) (lf 696403) (lf 696403)) (lf 16712130803)) (node (node (lf 88520417992845) (lf 16644595832) (lf 88520417992845) (lf 88520417992845)) (node (lf 12416491669) (lf 8265042170506912530496) (lf 12416491669) (lf 12416491669)) (node (lf 1007691) (lf 1044923084413141012) (lf 1007691) (lf 1007691)) (lf 3227907)) (node (node (lf 101715631349897) (lf 9371954874934276915216) (lf 101715631349897) (lf 101715631349897)) (node (lf 1423205656064000028) (lf 138555109113976) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 1990851) (lf 1099008062188847212) (lf 1990851) (lf 1990851)) (lf 3277117))) (node (node (node (lf 872488965) (lf 3473789) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 954868679756480540) (lf 26940786647049) (lf 26940786647049)) (node (lf 15638012041) (lf 116010288300080) (lf 15638012041) (lf 15638012041)) (lf 1135037413527748780)) (node (node (lf 13624270987) (lf 1144006672785104936) (lf 13624270987) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 94569274638376) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 729159) (lf 747685508469276684) (lf 729159) (lf 729159)) (lf 13872496542763149099064)) (node (node (lf 6493974569610265067656) (lf 83572547584016) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 135252682408102) (lf 116561118134336) (lf 135252682408102) (lf 135252682408102)) (node (lf 9224371956932425629850) (lf 846768000148668454) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3457297)) (node (node (lf 33537051025429) (lf 1143997876691763224) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953575583) (lf 1062972116733624328) (lf 12953575583) (lf 12953575583)) (node (lf 15638241445) (lf 96768163708966) (lf 15638241445) (lf 15638241445)) (lf 3408201))) (node (node (node (lf 13221601413) (lf 9663963152) (lf 13221601413) (lf 13221601413)) (node (lf 128104447402121) (lf 1135020364117164060) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551661581) (lf 1071979319209607224) (lf 59928551661581) (lf 59928551661581)) (lf 2007157)) (node (node (lf 918828891447050372) (lf 954868685058244672) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7449436175) (lf 123156577386536) (lf 7449436175) (lf 7449436175)) (node (lf 2023647) (lf 90169349013516) (lf 2023647) (lf 2023647)) (lf 17114816755)) (node (node (lf 10182981046451145187346) (lf 7084261372214724771856) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12953526425) (lf 9371900862525073948744) (lf 12953526425) (lf 12953526425)) (node (lf 16980353237) (lf 882802294725836848) (lf 16980353237) (lf 16980353237)) (lf 3440925)) (node (node (lf 8191210140627843104910) (lf 8264916047727113371672) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115691421873) (lf 1004392886386851854) (lf 106115691421873) (lf 106115691421873)) (node (lf 15503777959) (lf 104465416306736) (lf 15503777959) (lf 15503777959)) (lf 3424597))) (node (node (node (lf 22541666230281) (lf 1135014318682636312) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053936882281627786) (lf 9150341752166807830558) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405532717199) (lf 15973736558) (lf 131405532717199) (lf 131405532717199)) (lf 139104933028069)) (node (node (lf 711647915559436422) (lf 13826023502) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 106114751766697) (lf 113261241024556) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120901657) (lf 738678309348737038) (lf 8120901657) (lf 8120901657)) (lf 1139548160517701820)) (node (node (lf 10671562903) (lf 105562780467216) (lf 10671562903) (lf 10671562903)) (node (lf 16845873323) (lf 138552290541646) (lf 16845873323) (lf 16845873323)) (node (lf 193520556818520) (lf 882808891795603516) (lf 193520556818520) (lf 193520556818520)) (lf 3162407)) (node (node (lf 1008911880453030032) (lf 116558433779736) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 55531042054213) (lf 122606956314666) (lf 55531042054213) (lf 55531042054213)) (lf 1117020816129425576) (lf 3228003)))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (node (lf 10847144904496058220550) (lf 864783491727163420) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893165191) (lf 1004399485067329574) (lf 13893165191) (lf 13893165191)) (lf 139104127639757)) (node (node (lf 7379382255801213173892) (lf 10603487262) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403915789) (lf 116558836432926) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728659) (lf 8560081958509419560968) (lf 1728659) (lf 1728659)) (lf 2023667)) (node (node (lf 9731956873) (lf 17047249022) (lf 9731956873) (lf 9731956873)) (node (lf 16443220133) (lf 7600977398250670227520) (lf 16443220133) (lf 16443220133)) (node (lf 1827037) (lf 747687708834709540) (lf 1827037) (lf 1827037)) (lf 3318163)) (node (node (lf 7969822186296669536392) (lf 9298275985030361579536) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1548461) (lf 122608163643452) (lf 1548461) (lf 1548461)) (node (lf 7852597349) (lf 6494019616045590200356) (lf 7852597349) (lf 7852597349)) (lf 3440961))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 57727112224777) (lf 1135012667535654940) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291179273090748661770) (lf 1044957720908464176) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8523735119)) (node (node (lf 15944059559941) (lf 1008913530458210348) (lf 15944059559941) (lf 15944059559941)) (node (lf 3288686631) (lf 9150449844055423057960) (lf 3288686631) (lf 3288686631)) (node (lf 679959) (lf 828750301762093068) (lf 679959) (lf 679959)) (lf 9187586568371679461560)) (node (node (lf 3422740499) (lf 711647907975233552) (lf 3422740499) (lf 3422740499)) (node (lf 135252682260630) (lf 123158187999296) (lf 135252682260630) (lf 135252682260630)) (node (lf 8389402717) (lf 93469226188842) (lf 8389402717) (lf 8389402717)) (lf 3227925)) (node (node (lf 10478164998020038606868) (lf 8264852997332330070040) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564831) (lf 122606285062156) (lf 1564831) (lf 1564831)) (node (lf 16443547845) (lf 101166478721066) (lf 16443547845) (lf 16443547845)) (lf 3375437))) (node (node (node (lf 7231862348606289805445) (lf 1134986279256612880) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128105521160357) (lf 1135023662652096540) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344827939107644646129676) (lf 1062972120223285308) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 68727597867093)) (node (node (lf 43432789811215) (lf 12886237248) (lf 43432789811215) (lf 43432789811215)) (node (lf 11142328850567661961230) (lf 138549740404776) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 2023575) (lf 6936768482219049484300) (lf 2023575) (lf 2023575)) (lf 2056427)) (node (node (lf 117108257235091) (lf 8264898028930557345808) (lf 117108257235091) (lf 117108257235091)) (node (lf 16711622809) (lf 9372081006510169096264) (lf 16711622809) (lf 16711622809)) (node (lf 778319) (lf 11812470832) (lf 778319) (lf 778319)) (lf 3359007)) (node (node (lf 123705863954585) (lf 7527136356769936703512) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115288670369) (lf 122605076365326) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500738633) (lf 12751192114) (lf 66527500738633) (lf 66527500738633)) (lf 3424599))) (node (node (node (lf 79790579942186610048679940) (lf 94568939094044) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941055131661) (lf 94568603549726) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101190345) (lf 720654014831771656) (lf 15101190345) (lf 15101190345)) (lf 16712114389)) (node (node (lf 927828394321764486) (lf 14227767363) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 864788446778294416) (lf 9371900847131911159852) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14564368537) (lf 1071944681774759950) (lf 14564368537) (lf 14564368537)) (lf 14093884496544902529118)) (node (node (lf 1237139) (lf 9298059812248247402512) (lf 1237139) (lf 1237139)) (node (lf 137451705696426) (lf 9298167936022699835476) (lf 137451705696426) (lf 137451705696426)) (node (lf 942181) (lf 1098981673909780540) (lf 942181) (lf 942181)) (lf 3244337)) (node (node (lf 1351843) (lf 123155503644696) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 122608298491966) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7449976939) (lf 3178857)))) (node (node (node (node (lf 1138823) (lf 3506553) (lf 1138823) (lf 1138823)) (node (lf 1035920284480454790) (lf 1144006672784883740) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12101532535098123534404) (lf 14966636582) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 139104127590573)) (node (node (lf 1006739467) (lf 1116979577059827742) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577771) (lf 123155906297886) (lf 130304007577771) (lf 130304007577771)) (node (lf 102762089264516544363790356) (lf 8560136001704948105224) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2039929)) (node (node (lf 9731940489) (lf 1144052852273938499) (lf 9731940489) (lf 9731940489)) (node (lf 134153036562596) (lf 9150503900445091135552) (lf 134153036562596) (lf 134153036562596)) (node (lf 1827019) (lf 846766900637040676) (lf 1827019) (lf 1827019)) (lf 3178761)) (node (node (lf 2080612379) (lf 774702701744455704) (lf 2080612379) (lf 2080612379)) (node (lf 16980123837) (lf 1004392885984198664) (lf 16980123837) (lf 16980123837)) (node (lf 7315693637) (lf 6936768495413189017636) (lf 7315693637) (lf 7315693637)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 3506559) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999369) (lf 13422362652) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772278987) (lf 14966718512) (lf 15772278987) (lf 15772278987)) (lf 139654017663182)) (node (node (lf 42334217805837) (lf 900825483422728227) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228259855) (lf 9298059825442386935848) (lf 4228259855) (lf 4228259855)) (node (lf 974871) (lf 1062937482385784844) (lf 974871) (lf 974871)) (lf 8523849851)) (node (node (lf 1220629) (lf 918813493921284112) (lf 1220629) (lf 1220629)) (node (lf 66524816023577) (lf 139650862661696) (lf 66524816023577) (lf 66524816023577)) (node (lf 6241820701) (lf 1044928582776586282) (lf 6241820701) (lf 6241820701)) (lf 3375385)) (node (node (lf 10551960965571011592206) (lf 9371657641756916432920) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356260921) (lf 1004399483322499084) (lf 35738356260921) (lf 35738356260921)) (node (lf 7047274535) (lf 828759092217921584) (lf 7047274535) (lf 7047274535)) (lf 3490125))) (node (node (node (lf 11208302727) (lf 878307490654584856) (lf 11208302727) (lf 11208302727)) (node (lf 128104984289417) (lf 1144037459110920220) (lf 128104984289417) (lf 128104984289417)) (node (lf 12322920488879339946054) (lf 14966833214) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 13724918087124272316500)) (node (node (lf 43432789794823) (lf 1135012670153392192) (lf 43432789794823) (lf 43432789794823)) (node (lf 3288702993) (lf 7822284272944942678060) (lf 3288702993) (lf 3288702993)) (node (lf 5973385289) (lf 8707709956493916209164) (lf 5973385289) (lf 5973385289)) (lf 14020088513050675347516)) (node (node (lf 14295441557) (lf 8264916043329066860560) (lf 14295441557) (lf 14295441557)) (node (lf 12416524441) (lf 136353133035596) (lf 12416524441) (lf 12416524441)) (node (lf 1827023) (lf 1310770) (lf 1827023) (lf 1827023)) (lf 3490079)) (node (node (lf 106113677861009) (lf 9371810764144247308312) (lf 106113677861009) (lf 106113677861009)) (node (lf 869298094524989600) (lf 1044957718626762766) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 108807751456828358694338600) (lf 104465953177656) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3318163))) (node (node (node (lf 79791760605869320014209028) (lf 116561319460892) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 59926403964965) (lf 7527136360068471586846) (lf 59926403964965) (lf 59926403964965)) (node (lf 13758963857) (lf 765699906710355976) (lf 13758963857) (lf 13758963857)) (lf 16443547861)) (node (node (lf 26939175854093) (lf 1144030866671910996) (lf 26939175854093) (lf 26939175854093)) (node (lf 864788446778294416) (lf 9371954890327439704108) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 16711885001) (lf 104463134605326) (lf 16711885001) (lf 16711885001)) (lf 115457101795695841518534718)) (node (node (lf 31337759285257) (lf 9371864802941729341456) (lf 31337759285257) (lf 31337759285257)) (node (lf 137451705548954) (lf 139652204838996) (lf 137451705548954) (lf 137451705548954)) (node (lf 1925349) (lf 1062957274937262148) (lf 1925349) (lf 1925349)) (lf 3277107)) (node (node (lf 10773096719422698307588) (lf 139648178307096) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 117111478853765) (lf 1310803) (lf 117111478853765) (lf 117111478853765)) (lf 15906726091) (lf 3178861)))) (node (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 31339370061863) (lf 11543085084) (lf 31339370061863) (lf 31339370061863)) (node (lf 12101532535098123517960) (lf 1004407181917274154) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 1135037413930598572)) (node (node (lf 11476770955) (lf 11274838056) (lf 11476770955) (lf 11476770955)) (node (lf 97318390243469) (lf 138549069316126) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117540287063797563540) (lf 6493893502061884063756) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 13872496543863466164280)) (node (node (lf 97317584773257) (lf 6198790635077291409424) (lf 97317584773257) (lf 97317584773257)) (node (lf 1098981675520786580) (lf 113262583201856) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1728667) (lf 765703206855852070) (lf 1728667) (lf 1728667)) (lf 3244301)) (node (node (lf 10671579275) (lf 1008889885857382424) (lf 10671579275) (lf 10671579275)) (node (lf 8523358271) (lf 122604673712136) (lf 8523358271) (lf 8523358271)) (node (lf 6778560549) (lf 8707709969688055742500) (lf 6778560549) (lf 6778560549)) (lf 3260741))) (node (node (node (lf 11074084997) (lf 864780748316999696) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402149) (lf 13690830876) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679437) (lf 1826866) (lf 1679437) (lf 1679437)) (lf 8255348851)) (node (node (lf 774698310208405636) (lf 918839882200645667) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 2886000655) (lf 116559507521576) (lf 2886000655) (lf 2886000655)) (node (lf 1777815) (lf 6272631652368769122316) (lf 1777815) (lf 1777815)) (lf 17114833147)) (node (node (lf 46731190542357) (lf 1116971880478375952) (lf 46731190542357) (lf 46731190542357)) (node (lf 1581241) (lf 112163608428616) (lf 1581241) (lf 1581241)) (node (lf 15101305045) (lf 96767761072176) (lf 15101305045) (lf 15101305045)) (lf 3490073)) (node (node (lf 88521357615247) (lf 9297915701458217795608) (lf 88521357615247) (lf 88521357615247)) (node (lf 1441187619047702584) (lf 1062972117002059788) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257863) (lf 101166881374256) (lf 15638257863) (lf 15638257863)) (lf 3457359))) (node (node (node (lf 11208417415) (lf 10200834072) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 1144052852273938460) (lf 1400875) (lf 1400875)) (node (lf 100949364644899552838074382) (lf 1071984269629177960) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16712114419)) (node (node (lf 113809185431687) (lf 1008916280780783688) (lf 113809185431687) (lf 113809185431687)) (node (lf 35737416605737) (lf 109962706092076) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120967257) (lf 129751768203276) (lf 8120967257) (lf 8120967257)) (lf 139104664527037)) (node (node (lf 2080579607) (lf 9371720687753653223440) (lf 2080579607) (lf 2080579607)) (node (lf 136901614182553) (lf 116562057658446) (lf 136901614182553) (lf 136901614182553)) (node (lf 1585320401457348696) (lf 1044936279357980728) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227941)) (node (node (lf 864779649745617040) (lf 112160387203096) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1630403) (lf 1062972117538930708) (lf 1630403) (lf 1630403)) (node (lf 136904835915945) (lf 129754989428796) (lf 136904835915945) (lf 136904835915945)) (lf 3490145))) (node (node (node (lf 84122371432581) (lf 136352529055772) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538393350181) (lf 9298023791147809767454) (lf 33538393350181) (lf 33538393350181)) (node (lf 113263389507728) (lf 1044923083607834632) (lf 113263389507728) (lf 113263389507728)) (lf 8523817079)) (node (node (lf 1225005488064806924) (lf 1144037459110920259) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 1378164161560985618) (lf 9372062976718496792620) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1007709) (lf 765699907515662356) (lf 1007709) (lf 1007709)) (lf 1148553160883421374)) (node (node (lf 10330573028832560988168) (lf 9298113855443775946768) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 68723839311901) (lf 136354475212896) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892547) (lf 1062977066146562152) (lf 1892547) (lf 1892547)) (lf 3211577)) (node (node (lf 10773348923200854310916) (lf 774706000279355420) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7822338331541218279556) (lf 1004399484933111844) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040943787) (lf 3285391))))) (node (node (node (node (node (lf 155655) (lf 3309941) (lf 155655) (lf 155655)) (node (lf 15369347237) (lf 10603446300) (lf 15369347237) (lf 15369347237)) (node (lf 5302198343) (lf 1071979317867429924) (lf 5302198343) (lf 5302198343)) (lf 13429788191944845590572)) (node (node (lf 110512261177481) (lf 954849988058570782) (lf 110512261177481) (lf 110512261177481)) (node (lf 59926672416781) (lf 9150503881753393463326) (lf 59926672416781) (lf 59926672416781)) (node (lf 1745107) (lf 90169080578056) (lf 1745107) (lf 1745107)) (lf 17114800375)) (node (node (lf 97316511015053) (lf 16912769148) (lf 97316511015053) (lf 97316511015053)) (node (lf 16443187365) (lf 109964048269376) (lf 16443187365) (lf 16443187365)) (node (lf 614427) (lf 1062937482922655764) (lf 614427) (lf 614427)) (lf 3252619)) (node (node (lf 6789122479188201341064) (lf 136349106503696) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1581245) (lf 139654620758136) (lf 1581245) (lf 1581245)) (node (lf 8929278100447367282850) (lf 15839002732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3350935))) (node (node (node (lf 1409359877) (lf 3506557) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128485) (lf 1008911876090232860) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262138234951729288) (lf 122607358066736) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1957999)) (node (node (lf 13624500363) (lf 864785697394393132) (lf 13624500363) (lf 13624500363)) (node (lf 8707709976289488486564) (lf 7600923341861002149928) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 974937) (lf 765699906978791436) (lf 974937) (lf 974937)) (lf 1121531563521933528)) (node (node (lf 1204243) (lf 9150269686876188377104) (lf 1204243) (lf 1204243)) (node (lf 135252682408086) (lf 9150539929242110165056) (lf 135252682408086) (lf 135252682408086)) (node (lf 1810525) (lf 1098969579281874982) (lf 1810525) (lf 1810525)) (lf 3490065)) (node (node (lf 33537050976269) (lf 6198817661073102192664) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114341567) (lf 1071979315988381704) (lf 17114341567) (lf 17114341567)) (node (lf 16443613413) (lf 6936768498711723900970) (lf 16443613413) (lf 16443613413)) (lf 3424585))) (node (node (node (lf 11074183301) (lf 10939924496) (lf 11074183301) (lf 11074183301)) (node (lf 101716705222821) (lf 1008922871206674460) (lf 101716705222821) (lf 101716705222821)) (node (lf 12249124504285601153092) (lf 14966784056) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 66528306159701)) (node (node (lf 918828891648401540) (lf 954870336271843392) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449403407) (lf 9298167911833444024360) (lf 7449403407) (lf 7449403407)) (node (lf 1826967) (lf 6494019602851450667020) (lf 1826967) (lf 1826967)) (lf 17114816747)) (node (node (lf 10182981044251920580612) (lf 86871082516496) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16711688377) (lf 123158724870216) (lf 16711688377) (lf 16711688377)) (node (lf 16980353229) (lf 1044931881311469616) (lf 16980353229) (lf 16980353229)) (lf 3473693)) (node (node (lf 8191210140077751713934) (lf 94568200896536) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691389105) (lf 1004393985898496014) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076870068535266164902) (lf 129754184122416) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473749))) (node (node (node (lf 40133852274697) (lf 1144021517937393688) (lf 40133852274697) (lf 40133852274697)) (node (lf 1417261) (lf 9297915704756752678942) (lf 1417261) (lf 1417261)) (node (lf 8781650092016033906830) (lf 16376389748) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 139104933028053)) (node (node (lf 7600770206283894702214) (lf 1008922877850550356) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318390276241) (lf 9150512896649229615148) (lf 97318390276241) (lf 97318390276241)) (node (lf 15101272277) (lf 747685508603494414) (lf 15101272277) (lf 15101272277)) (lf 9335178535360133824700)) (node (node (lf 10268893319) (lf 9150449830861283524624) (lf 10268893319) (lf 10268893319)) (node (lf 12819194011) (lf 139651802185806) (lf 12819194011) (lf 12819194011)) (node (lf 15101304993) (lf 1044938478381236284) (lf 15101304993) (lf 15101304993)) (lf 3326247)) (node (node (lf 303139) (lf 9150539907251877609496) (lf 303139) (lf 303139)) (node (lf 46734143692805) (lf 122607358967856) (lf 46734143692805) (lf 46734143692805)) (lf 1049465172316979368) (lf 3260771)))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 1138821) (lf 1138821)) (node (lf 11342766215) (lf 11274616860) (lf 11342766215) (lf 11342766215)) (node (lf 1646665) (lf 1004403883113906214) (lf 1646665) (lf 1646665)) (lf 139104127639725)) (node (node (lf 7379454313395251101828) (lf 10940039198) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59927477723149) (lf 9150539910550412492830) (lf 59927477723149) (lf 59927477723149)) (node (lf 1744981) (lf 96766150443016) (lf 1744981) (lf 1744981)) (lf 17114783975)) (node (node (lf 97317584773263) (lf 1135043456478969976) (lf 97317584773263) (lf 97317584773263)) (node (lf 16443220117) (lf 7822338327135587500096) (lf 16443220117) (lf 16443220117)) (node (lf 1810643) (lf 765702107344224292) (lf 1810643) (lf 1810643)) (lf 3326211)) (node (node (lf 7969822190145161576584) (lf 9372080975723843518480) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 2072765) (lf 1004379691844468744) (lf 2072765) (lf 2072765)) (node (lf 7047258181) (lf 6936741473815424745508) (lf 7047258181) (lf 7047258181)) (lf 3473729))) (node (node (node (lf 2483134469) (lf 3408255) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061833) (lf 1144019866924613660) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893214411) (lf 1062972119417978928) (lf 13893214411) (lf 13893214411)) (lf 1144045712696983758)) (node (node (lf 24740957921293) (lf 13087637548) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288686607) (lf 9298023796645367906344) (lf 3288686607) (lf 3288686607)) (node (lf 778263) (lf 846764700271607820) (lf 778263) (lf 778263)) (lf 1121531562716496056)) (node (node (lf 3422773267) (lf 774698303697944592) (lf 3422773267) (lf 3422773267)) (node (lf 1515577) (lf 9371954901322555981888) (lf 1515577) (lf 1515577)) (node (lf 6510321693) (lf 828755800662409258) (lf 6510321693) (lf 6510321693)) (lf 3277077)) (node (node (lf 10478164998020038606860) (lf 86871619387416) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2089151) (lf 1004392886252634124) (lf 2089151) (lf 2089151)) (node (lf 16443547813) (lf 8707709972986590625834) (lf 16443547813) (lf 16443547813)) (lf 3391821))) (node (node (node (lf 1006706695) (lf 1135014318145765392) (lf 1006706695) (lf 1006706695)) (node (lf 128104447385737) (lf 1144030862041055260) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906480325) (lf 1071979319478042684) (lf 15906480325) (lf 15906480325)) (lf 66528306045013)) (node (node (lf 5301739535) (lf 12885450816) (lf 5301739535) (lf 5301739535)) (node (lf 11142328850567661928462) (lf 139649252048936) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 9076798002143725928598) (lf 8707655913298387664908) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2072701)) (node (node (lf 14295408787) (lf 92368640737296) (lf 14295408787) (lf 14295408787)) (node (lf 12953526441) (lf 113263388508236) (lf 12953526441) (lf 12953526441)) (node (lf 1040479) (lf 101165807632434) (lf 1040479) (lf 1040479)) (lf 3408159)) (node (node (lf 106113677910161) (lf 7822284261949826400280) (lf 106113677910161) (lf 106113677910161)) (node (lf 7121298999747529801888) (lf 1004403881503293454) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 66527500509225) (lf 7231970454783723536440) (lf 66527500509225) (lf 66527500509225)) (lf 3539287))) (node (node (node (lf 79791760605864921497911300) (lf 107213926793244) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926672416811) (lf 9150359766565317345310) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893181585) (lf 720657313366704136) (lf 13893181585) (lf 13893181585)) (lf 139104664461525)) (node (node (lf 927828394254614662) (lf 14228676692) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105564995944616) (lf 123156845821996) (lf 105564995944616) (lf 105564995944616)) (node (lf 15101272265) (lf 8781442890692871716878) (lf 15101272265) (lf 15101272265)) (lf 14093884496544902398014)) (node (node (lf 1302679) (lf 112159850332176) (lf 1302679) (lf 1302679)) (node (lf 137451705696410) (lf 9371954912317672259668) (lf 137451705696410) (lf 137451705696410)) (node (lf 942183) (lf 12617777212) (lf 942183) (lf 942183)) (lf 3260721)) (node (node (lf 1368227) (lf 9371954879332323426328) (lf 1368227) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 127558315409512) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7315742795) (lf 3211625)))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 900814488306286620) (lf 1384489) (lf 1384489)) (node (lf 12101460469257547055112) (lf 1004399485335765034) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 130307497500845)) (node (node (lf 5033271307) (lf 1116979577060089886) (lf 5033271307) (lf 5033271307)) (node (lf 95119232770189) (lf 9298167906335885885470) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400632852) (lf 8707709954294892953608) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 66528440393785)) (node (node (lf 97317584773261) (lf 1144052856904466556) (lf 97317584773261) (lf 97317584773261)) (node (lf 134153036562580) (lf 9298077853035035983936) (lf 134153036562580) (lf 134153036562580)) (node (lf 2056415) (lf 1062939682751217700) (lf 2056415) (lf 2056415)) (lf 3211529)) (node (node (lf 2080595987) (lf 864774695634042904) (lf 2080595987) (lf 2080595987)) (node (lf 16980091053) (lf 1004393985495842824) (lf 16980091053) (lf 16980091053)) (node (lf 7315693605) (lf 8707655926492527198244) (lf 7315693605) (lf 7315693605)) (lf 3178821))) (node (node (node (lf 4630814725) (lf 3539327) (lf 4630814725) (lf 4630814725)) (node (lf 97318121824421) (lf 1135017065582231580) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893197963) (lf 122607894986802) (lf 13893197963) (lf 13893197963)) (lf 139654017630414)) (node (node (lf 80999653353768227677749252) (lf 900825489529700416) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600049) (lf 112161460944936) (lf 7449600049) (lf 7449600049)) (node (lf 103367511432038938879508502) (lf 1071944681640542220) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8389615723)) (node (node (lf 15944596496403) (lf 927820693310242832) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524279021593) (lf 9298276011418640646208) (lf 66524279021593) (lf 66524279021593)) (node (lf 8389369933) (lf 1062942981286101034) (lf 8389369933) (lf 8389369933)) (lf 3408153)) (node (node (lf 10551960982613777399830) (lf 7379454317788934766616) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356260913) (lf 1004403881369075724) (lf 35738356260913) (lf 35738356260913)) (node (lf 7449927719) (lf 11811569712) (lf 7449927719) (lf 7449927719)) (lf 3359055))) (node (node (node (lf 10134610055) (lf 918841536568459288) (lf 10134610055) (lf 10134610055)) (node (lf 6789194545579406164104) (lf 16643981340) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12322848423038629232654) (lf 1062972120760156228) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 13724936101522781798484)) (node (node (lf 5301854223) (lf 1135014321366990912) (lf 5301854223) (lf 5301854223)) (node (lf 4362477609) (lf 8265006130714777223212) (lf 4362477609) (lf 4362477609)) (node (lf 8120901717) (lf 103363488743436) (lf 8120901717) (lf 8120901717)) (lf 14020088513050675216444)) (node (node (lf 14295408773) (lf 94567664025616) (lf 14295408773) (lf 14295408773)) (node (lf 16711622825) (lf 138552156323916) (lf 16711622825) (lf 16711622825)) (node (lf 2089183) (lf 846777895753318456) (lf 2089183) (lf 2089183)) (lf 3522847)) (node (node (lf 123705863905425) (lf 8265042148516679974936) (lf 123705863905425) (lf 123705863905425)) (node (lf 565315) (lf 1071979316391034894) (lf 565315) (lf 565315)) (node (lf 13282196222757367775272) (lf 129754720993336) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3375457))) (node (node (node (lf 84122371432583) (lf 123158389325852) (lf 84122371432583) (lf 84122371432583)) (node (lf 33538124898317) (lf 7822284265248361283614) (lf 33538124898317) (lf 33538124898317)) (node (lf 15101173905) (lf 792721504474628104) (lf 15101173905) (lf 15101173905)) (lf 9298276040563618513108)) (node (node (lf 26939175854089) (lf 15033983072) (lf 26939175854089) (lf 26939175854089)) (node (lf 168228701880338) (lf 136350985551916) (lf 168228701880338) (lf 168228701880338)) (node (lf 14564270233) (lf 130851414065166) (lf 14564270233) (lf 14564270233)) (lf 1148555360443678942)) (node (node (lf 10330428896601853558792) (lf 113259361976336) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548349) (lf 9298276022413756923988) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 1071964474192019524) (lf 1876163) (lf 1876163)) (lf 3309875)) (node (node (lf 10773348923201055662114) (lf 9298275989428408090648) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 125908377247941) (lf 1826976) (lf 125908377247941) (lf 125908377247941)) (lf 15906726059) (lf 3195245)))) (node (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 31338833174537) (lf 1144008871808172060) (lf 31338833174537) (lf 31338833174537)) (node (lf 15638012101) (lf 1044957720505810986) (lf 15638012101) (lf 15638012101)) (lf 1067481769849749676)) (node (node (lf 13624254603) (lf 1134999473395925027) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577765) (lf 139648580960286) (lf 130304007577765) (lf 130304007577765)) (node (lf 9003002018649834406036) (lf 78074720927756) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 13872496543863466033208)) (node (node (lf 10805715081) (lf 6346364587667236257808) (lf 10805715081) (lf 10805715081)) (node (lf 12819308711) (lf 9150512907644345892928) (lf 12819308711) (lf 12819308711)) (node (lf 2056395) (lf 792724804620124198) (lf 2056395) (lf 2056395)) (lf 3293453)) (node (node (lf 1302683) (lf 10200776728) (lf 1302683) (lf 1302683)) (node (lf 69823350956063) (lf 1004403881100640264) (lf 69823350956063) (lf 69823350956063)) (node (lf 15906709733) (lf 103365099356196) (lf 15906709733) (lf 15906709733)) (lf 3293509))) (node (node (node (lf 13221568645) (lf 878307490117713936) (lf 13221568645) (lf 13221568645)) (node (lf 101716705222823) (lf 1117004865827602460) (lf 101716705222823) (lf 101716705222823)) (node (lf 59928551710789) (lf 1004406083345154104) (lf 59928551710789) (lf 59928551710789)) (lf 7852679219)) (node (node (lf 918813498284261508) (lf 918839888039215168) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449436199) (lf 9150539916047970631720) (lf 7449436199) (lf 7449436199)) (node (lf 1728711) (lf 6493992581253686394892) (lf 1728711) (lf 1728711)) (lf 16980599027)) (node (node (lf 46730922074117) (lf 1134986279256293392) (lf 46730922074117) (lf 46730922074117)) (node (lf 1515689) (lf 113263120072776) (lf 1515689) (lf 1515689)) (node (lf 15101305037) (lf 828759099197292592) (lf 15101305037) (lf 15101305037)) (lf 3522841)) (node (node (lf 105014166282383) (lf 9371702677753190219800) (lf 105014166282383) (lf 105014166282383)) (node (lf 1441187619047702576) (lf 1071979316256817164) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638257831) (lf 8560136023695180660784) (lf 15638257831) (lf 15638257831)) (lf 3539279))) (node (node (node (lf 13356032135) (lf 10939990040) (lf 13356032135) (lf 13356032135)) (node (lf 11611234443) (lf 7084306415907579953182) (lf 11611234443) (lf 11611234443)) (node (lf 13893197967) (lf 15571083368) (lf 13893197967) (lf 13893197967)) (lf 139104664576213)) (node (node (lf 113810124972175) (lf 13423370312) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737416605713) (lf 8265060173910305767468) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510288921) (lf 130851279847436) (lf 6510288921) (lf 6510288921)) (lf 1139548161054703836)) (node (node (lf 2080563219) (lf 7379562399781945344016) (lf 2080563219) (lf 2080563219)) (node (lf 12819341483) (lf 9298113889528636407886) (lf 12819341483) (lf 12819341483)) (node (lf 1585320401457348696) (lf 1062950677867495480) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3260709)) (node (node (lf 1008894837821472912) (lf 9150503878454858579992) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1663171) (lf 14966489108) (lf 1663171) (lf 1663171)) (node (lf 136904835899561) (lf 129755526299716) (lf 136904835899561) (lf 136904835899561)) (lf 3514795))) (node (node (node (lf 92919001325701) (lf 139646432731164) (lf 92919001325701) (lf 92919001325701)) (node (lf 26941055082509) (lf 109961766567966) (lf 26941055082509) (lf 26941055082509)) (node (lf 123159128408208) (lf 1062937482117349384) (lf 123159128408208) (lf 123159128408208)) (lf 8121147495)) (node (node (lf 1225005488064806920) (lf 1144037463741677664) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 12685090981) (lf 9372080991117006307372) (lf 12685090981) (lf 12685090981)) (node (lf 761883) (lf 792721505279934484) (lf 761883) (lf 761883)) (lf 9408965512754617893054)) (node (node (lf 10330573028832560971784) (lf 9371900831738748370960) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 68723570745373) (lf 138553498501216) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990891) (lf 1071984265401319528) (lf 1990891) (lf 1990891)) (lf 3178813)) (node (node (lf 11611218085) (lf 864777994168942620) (lf 11611218085) (lf 11611218085)) (node (lf 8412634141899923931268) (lf 1004403882979688484) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15772246187) (lf 3482023))))) (node (node (node (node (node (lf 548883) (lf 3342709) (lf 548883) (lf 548883)) (node (lf 8412490009117514285188) (lf 1134993975837704220) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893181639) (lf 14966620196) (lf 13893181639) (lf 13893181639)) (lf 13429720636300764741676)) (node (node (lf 110512261243017) (lf 954849988058832926) (lf 110512261243017) (lf 110512261243017)) (node (lf 33538124849165) (lf 113260301500446) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728707) (lf 6789194527430081380360) (lf 1728707) (lf 1728707)) (lf 16712130791)) (node (node (lf 9731956877) (lf 16913031292) (lf 9731956877) (lf 9731956877)) (node (lf 16443187349) (lf 9150485886046581620800) (lf 16443187349) (lf 16443187349)) (node (lf 1007643) (lf 10738630676) (lf 1007643) (lf 1007643)) (lf 3285391)) (node (node (lf 7969714099905612644488) (lf 138548129792016) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953559213) (lf 139654889193596) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 15973220462) (lf 1876069) (lf 1876069)) (lf 3375425))) (node (node (node (lf 2483101701) (lf 3539325) (lf 2483101701) (lf 2483101701)) (node (lf 31338833158153) (lf 12885426204) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663051) (lf 1004403883784994864) (lf 1663051) (lf 1663051)) (lf 8523735147)) (node (node (lf 7453250302387237781643) (lf 878307491996762156) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709974640019669132) (lf 8265006128515753967656) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 729111) (lf 792721504743063564) (lf 729111) (lf 729111)) (lf 1121531563521933496)) (node (node (lf 1543675923) (lf 9297843639466133225488) (lf 1543675923) (lf 1543675923)) (node (lf 135252279607446) (lf 9298113881832055013440) (lf 135252279607446) (lf 135252279607446)) (node (lf 6510321749) (lf 11141382182) (lf 6510321749) (lf 6510321749)) (lf 3522833)) (node (node (lf 10478020865789331144716) (lf 6346391613663047041048) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953575583) (lf 14966390792) (lf 12953575583) (lf 12953575583)) (node (lf 15906676933) (lf 8707655929791062081578) (lf 15906676933) (lf 15906676933)) (lf 3457353))) (node (node (node (lf 13221666949) (lf 9664225296) (lf 13221666949) (lf 13221666949)) (node (lf 97318121808009) (lf 14227767324) (lf 97318121808009) (lf 97318121808009)) (node (lf 12249052438445024641036) (lf 1004410481660166204) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 68727329415253)) (node (node (lf 1171471) (lf 1008913531800387648) (lf 1171471) (lf 1171471)) (node (lf 7449600015) (lf 9371954888128416448552) (lf 7449600015) (lf 7449600015)) (node (lf 2023623) (lf 6936741460621285212172) (lf 2023623) (lf 2023623)) (lf 2089211)) (node (node (lf 10182981046450943836164) (lf 9150296708473952649232) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12416524441) (lf 138551887888456) (lf 12416524441) (lf 12416524441)) (node (lf 1826911) (lf 1062946279820984368) (lf 1826911) (lf 1826911)) (lf 3490077)) (node (node (lf 88521357598865) (lf 9371720692151699734552) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115691323553) (lf 1004396184921784334) (lf 106115691323553) (lf 106115691323553)) (node (lf 1908841) (lf 130853695766576) (lf 1908841) (lf 1908841)) (lf 3490133))) (node (node (node (lf 40134926016521) (lf 107212987154460) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941055131685) (lf 9371702681051725103134) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101190349) (lf 720652915320127496) (lf 15101190349) (lf 15101190349)) (lf 16980582645)) (node (node (lf 927820697673220230) (lf 14227767331) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 106114751766673) (lf 8265096202707324796972) (lf 106114751766673) (lf 106114751766673)) (node (lf 14564368585) (lf 765699907113009166) (lf 14564368585) (lf 14564368585)) (lf 1139544861982818492)) (node (node (lf 1253527) (lf 9298023783451228373008) (lf 1253527) (lf 1253527)) (node (lf 16845889707) (lf 9298276019115222040654) (lf 16845889707) (lf 16845889707)) (node (lf 1013431976714764448) (lf 1062952876890751036) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3457327)) (node (node (lf 319523) (lf 9298113859841822457880) (lf 319523) (lf 319523)) (node (lf 55531042021381) (lf 122607895838776) (lf 55531042021381) (lf 55531042021381)) (lf 1117020816129196200) (lf 3309923)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 15503532199) (lf 1116985074618007580) (lf 15503532199) (lf 15503532199)) (node (lf 57729259986953) (lf 1004406082137194534) (lf 57729259986953) (lf 57729259986953)) (lf 130307900154029)) (node (node (lf 7379454317793767399558) (lf 10603749406) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318390292645) (lf 9298113863140357341214) (lf 97318390292645) (lf 97318390292645)) (node (lf 64327135043605) (lf 6936804508817045258248) (lf 64327135043605) (lf 64327135043605)) (lf 2089207)) (node (node (lf 10805715087) (lf 1135043458626453624) (lf 10805715087) (lf 10805715087)) (node (lf 16443023509) (lf 8265060184905422045248) (lf 16443023509) (lf 16443023509)) (node (lf 2056413) (lf 792723705108496420) (lf 2056413) (lf 2056413)) (lf 3350935)) (node (node (lf 7969822190145161560200) (lf 711652306021744664) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16980091053) (lf 1004380791356112904) (lf 16980091053) (lf 16980091053)) (node (lf 7047258149) (lf 8707628904894762926116) (lf 7047258149) (lf 7047258149)) (lf 3506497))) (node (node (node (lf 4630618117) (lf 3441023) (lf 4630618117) (lf 4630618117)) (node (lf 57728186064937) (lf 918844280247222300) (lf 57728186064937) (lf 57728186064937)) (node (lf 15772262603) (lf 1071979318672736304) (lf 15772262603) (lf 15772262603)) (lf 139654017663206)) (node (node (lf 42333143965709) (lf 1144008874291871788) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288653839) (lf 9371810772940340330536) (lf 3288653839) (lf 3288653839)) (node (lf 974919) (lf 855771899526365196) (lf 974919) (lf 974919)) (lf 1121530463204868280)) (node (node (lf 10403094675) (lf 864770297587531792) (lf 10403094675) (lf 10403094675)) (node (lf 35737953443865) (lf 136352327729216) (lf 35737953443865) (lf 35737953443865)) (node (lf 6241820749) (lf 846770199171924010) (lf 6241820749) (lf 6241820749)) (lf 3293461)) (node (node (lf 10478164998020038557708) (lf 9150296712871999160344) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 17114325151) (lf 1004393985764278284) (lf 17114325151) (lf 17114325151)) (node (lf 15369543845) (lf 129753781469226) (lf 15369543845) (lf 15369543845)) (lf 3440973))) (node (node (node (lf 2617319431) (lf 1144021517400522768) (lf 2617319431) (lf 2617319431)) (node (lf 101716705222793) (lf 15033171996) (lf 101716705222793) (lf 101716705222793)) (node (lf 13758931085) (lf 14966816828) (lf 13758931085) (lf 13758931085)) (lf 68727329300565)) (node (node (lf 2080497675) (lf 13087801408) (lf 2080497675) (lf 2080497675)) (node (lf 1450033) (lf 9372080988917983051816) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 96766418878476) (lf 1777753) (lf 1777753)) (lf 68727329366077)) (node (node (lf 10268876933) (lf 9297915697060171284496) (lf 10268876933) (lf 10268876933)) (node (lf 12953526425) (lf 116561923440716) (lf 12953526425) (lf 12953526425)) (node (lf 778271) (lf 127554087092274) (lf 778271) (lf 778271)) (lf 3440927)) (node (node (lf 123705863954577) (lf 8265006119719660945432) (lf 123705863954577) (lf 123705863954577)) (node (lf 869299194305118384) (lf 1004406080526581774) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13282196222757368004680) (lf 8560136028093227171896) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3359067))) (node (node (node (lf 79791760605869319544422404) (lf 107215269134364) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 33538124898341) (lf 9371720695450234617886) (lf 33538124898341) (lf 33538124898341)) (node (lf 15101190289) (lf 738678308946083848) (lf 15101190289) (lf 15101190289)) (lf 16980549861)) (node (node (lf 1187857) (lf 1117009263874179139) (lf 1187857) (lf 1187857)) (node (lf 105564995944592) (lf 9150593961442522431532) (lf 105564995944592) (lf 105564995944592)) (node (lf 16711950553) (lf 101164599672846) (lf 16711950553) (lf 16711950553)) (lf 14093884496544365527102)) (node (node (lf 1237127) (lf 9150503874056812068880) (lf 1237127) (lf 1237127)) (node (lf 1126004373065121946) (lf 136353669906516) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 106994141370981130044981282) (lf 12751994942) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162419)) (node (node (lf 1400995) (lf 136349643374616) (lf 1400995) (lf 1400995)) (node (lf 117111747322053) (lf 129757338665068) (lf 117111747322053) (lf 117111747322053)) (lf 16040960235) (lf 3309929)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 26940786663461) (lf 927836086473162780) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527523827993837576) (lf 1004403883382341674) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 139104127393965)) (node (node (lf 9597722763) (lf 1008913530189774888) (lf 9597722763) (lf 9597722763)) (node (lf 130303739125925) (lf 9371954882630858309662) (lf 130303739125925) (lf 130303739125925)) (node (lf 134704470204565) (lf 103363220307976) (lf 134704470204565) (lf 134704470204565)) (lf 66528306077753)) (node (node (lf 10805715085) (lf 684626310076760080) (lf 10805715085) (lf 10805715085)) (node (lf 134152767963284) (lf 9371864829330008408128) (lf 134152767963284) (lf 134152767963284)) (node (lf 1826971) (lf 1098968479770247204) (lf 1826971) (lf 1826971)) (lf 3293449)) (node (node (lf 2080595979) (lf 918817891967795224) (lf 2080595979) (lf 2080595979)) (node (lf 1564735) (lf 1004396184519131144) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 96768029491236) (lf 7852564549) (lf 7852564549)) (lf 3195205))) (node (node (node (lf 9463472261) (lf 878285499884830736) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335525) (lf 1144024264971190300) (lf 101716168335525) (lf 101716168335525)) (node (lf 15772246155) (lf 127558314950706) (lf 15772246155) (lf 15772246155)) (lf 1144045712696983758)) (node (node (lf 81000834017446539126980612) (lf 900825483422752832) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449485327) (lf 113260972589096) (lf 7449485327) (lf 7449485327)) (node (lf 1827033) (lf 1098966279404814348) (lf 1827033) (lf 1827033)) (lf 8523833459)) (node (node (lf 46731190509587) (lf 1008885487810871312) (lf 46731190509587) (lf 46731190509587)) (node (lf 1405158271937216536) (lf 9372062987713613070400) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 6241755165) (lf 1098971778305130538) (lf 6241755165) (lf 6241755165)) (lf 3424537)) (node (node (lf 10551960982613777399822) (lf 92369177608216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356228145) (lf 1004406080392364044) (lf 35738356228145) (lf 35738356228145)) (node (lf 16040927463) (lf 6936804530807277813808) (lf 16040927463) (lf 16040927463)) (lf 3408207))) (node (node (node (lf 11208351879) (lf 954870333587488792) (lf 11208351879) (lf 11208351879)) (node (lf 8560118005452542083208) (lf 16912449564) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12322920488879339945998) (lf 14161576004) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 13724936103172250566740)) (node (node (lf 87420906365067) (lf 1144019869408149568) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288670225) (lf 105564659515436) (lf 3288670225) (lf 3288670225)) (node (lf 5973385241) (lf 104463000387596) (lf 5973385241) (lf 5973385241)) (lf 14020088513050138345532)) (node (node (lf 954846693886673028) (lf 9150359758868735950864) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16711622809) (lf 139651667968076) (lf 16711622809) (lf 16711622809)) (node (lf 1826975) (lf 855785095008075832) (lf 1826975) (lf 1826975)) (lf 3178789)) (node (node (lf 123708011454617) (lf 109961363914776) (lf 123708011454617) (lf 123708011454617)) (node (lf 581699) (lf 14966439950) (lf 581699) (lf 581699)) (node (lf 13282196222757233557544) (lf 104466221613116) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3408225))) (node (node (node (lf 92918464454791) (lf 1335324) (lf 92918464454791) (lf 92918464454791)) (node (lf 59927477723179) (lf 105563719991326) (lf 59927477723179) (lf 59927477723179)) (node (lf 15101141137) (lf 87970057437192) (lf 15101141137) (lf 15101141137)) (lf 2023543)) (node (node (lf 10035244958226898321416) (lf 1135030264486920288) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 168232929878050) (lf 138550008840236) (lf 168232929878050) (lf 168232929878050)) (node (lf 16711884953) (lf 134149948997646) (lf 16711884953) (lf 16711884953)) (lf 1148555360443547838)) (node (node (lf 10330573011789929414664) (lf 9371873810140984098832) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738221912093) (lf 9372062998708729348180) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925351) (lf 1098986071956291652) (lf 1925351) (lf 1925351)) (lf 3326259)) (node (node (lf 88255274378863047984037892) (lf 9372080980121890029592) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747289221) (lf 1004393987374891044) (lf 117111747289221) (lf 117111747289221)) (lf 16846282987) (lf 3244397)))) (node (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 900825483422728220) (lf 57728185999399) (lf 57728185999399)) (node (lf 13490495625) (lf 1071979318270083114) (lf 13490495625) (lf 13490495625)) (lf 1135037413930401964)) (node (node (lf 10403045515) (lf 1134999473396146216) (lf 10403045515) (lf 10403045515)) (node (lf 130304812916909) (lf 9298275992726942973982) (lf 130304812916909) (lf 130304812916909)) (node (lf 9002984002601856041108) (lf 720657313635139596) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 113643491687329514818043960)) (node (node (lf 11879456905) (lf 7526956208386795044880) (lf 11879456905) (lf 11879456905)) (node (lf 16577454247) (lf 9298086860234290741312) (lf 16577454247) (lf 16577454247)) (node (lf 1663131) (lf 91270202933286) (lf 1663131) (lf 1663131)) (lf 3375377)) (node (node (lf 1269907) (lf 1116976278524887064) (lf 1269907) (lf 1269907)) (node (lf 8523341855) (lf 1004406080123928584) (lf 8523341855) (lf 8523341855)) (node (lf 16443580645) (lf 129753378816036) (lf 16443580645) (lf 16443580645)) (lf 3342661))) (node (node (node (lf 10000375941) (lf 1008895936393117712) (lf 10000375941) (lf 10000375941)) (node (lf 97318121824393) (lf 1135019264605519900) (lf 97318121824393) (lf 97318121824393)) (node (lf 42336231399437) (lf 1044957721445335096) (lf 42336231399437) (lf 42336231399437)) (lf 8255332403)) (node (node (lf 7527046280383705464964) (lf 918839882200670272) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228210703) (lf 9298113868637915480104) (lf 4228210703) (lf 4228210703)) (node (lf 2023635) (lf 6936714439023520940044) (lf 2023635) (lf 2023635)) (lf 16980599019)) (node (node (lf 46731190509573) (lf 1143993478645252112) (lf 46731190509573) (lf 46731190509573)) (node (lf 1515673) (lf 8265096218100487585864) (lf 1515673) (lf 1515673)) (node (lf 16980386013) (lf 846773497706807344) (lf 16980386013) (lf 16980386013)) (lf 3375389)) (node (node (lf 8191075032088930599054) (lf 7084324427007554584600) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1441187619047669808) (lf 14966423564) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16040911015) (lf 8707709976285125509168) (lf 16040911015) (lf 16040911015)) (lf 3375445))) (node (node (node (lf 7305658333200028598407) (lf 10201096216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772000427) (lf 7600815249972386922526) (lf 15772000427) (lf 15772000427)) (node (lf 13893165199) (lf 1099008066416705644) (lf 13893165199) (lf 13893165199)) (lf 16980549875)) (node (node (lf 113810124955787) (lf 1008918479804039244) (lf 113810124955787) (lf 113810124955787)) (node (lf 35737416572945) (lf 112161729380396) (lf 35737416572945) (lf 35737416572945)) (node (lf 8120901705) (lf 134149814779916) (lf 8120901705) (lf 8120901705)) (lf 1139548161054703804)) (node (node (lf 2080563207) (lf 7527136352371890192400) (lf 2080563207) (lf 2080563207)) (node (lf 16845889725) (lf 123159127523406) (lf 16845889725) (lf 16845889725)) (node (lf 1585320401457348696) (lf 1098979474886524984) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3309861)) (node (node (lf 1008911880453079192) (lf 113259898847256) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1613893) (lf 122606553661476) (lf 1613893) (lf 1613893)) (node (lf 136904835670185) (lf 134156257230956) (lf 136904835670185) (lf 136904835670185)) (lf 3539297))) (node (node (node (lf 110511187370117) (lf 139651063988252) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926672416805) (lf 9150485867354883948574) (lf 59926672416805) (lf 59926672416805)) (node (lf 123159128375440) (lf 1071944681372106760) (lf 123159128375440) (lf 123159128375440)) (lf 8523800691)) (node (node (lf 1225005488064790536) (lf 16643981347) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 12685090965) (lf 7527172407557188288576) (lf 12685090965) (lf 12685090965)) (node (lf 1007699) (lf 846764700808478740) (lf 1007699) (lf 1007699)) (lf 3162371)) (node (node (lf 88520954929301) (lf 123154966773776) (lf 88520954929301) (lf 88520954929301)) (node (lf 1423172670715166748) (lf 139653010145376) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 1925315) (lf 1099005863165591656) (lf 1925315) (lf 1925315)) (lf 3195197)) (node (node (lf 11342749829) (lf 918821190502694940) (lf 11342749829) (lf 11342749829)) (node (lf 8412670170696942895236) (lf 1004406082002976804) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9224444023324234301610) (lf 3178869))))))
set_option maxRecDepth 524288 in
private def p24459 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20926fdcdfb03693cd63478f029e67059c798c4eb03113c0e2aa8f029e5f0e841c2833b07a13cb6287851106d93cae2418f298c961252793c3a106860f42792c3ad1c9d3c8e29c84e30c963afa790c1b51ccf399c1df4f1f8aa23c7627885669e3739941de4f1981e60ef2768c0c71da13c5e1d683249e2b020c7054f138baa2032788c07b00ea007a787c67b1d193c3624183e109213c2e406869c9e133a9c4054eb19d620efa3c8c7930f213c1e41887bb8ffa1eea782c13b0c963a22781c6bb0ded3c06032817a9dff19c42a186e09dfb14fc77a4efb827605e277cc4db0a5a157a754c6ed1d52157a77bc15309392fc63198bf09deb0e2476e4e8380ca05da72dc1ab1cb63a0a6f7c5571bdd157626c855c9bdf0e8c6f74ef38a861272762c52d01391f6e3c3878f10561f743a587db1d8a06d2778c5a3029e081a722c4851c893bbe04e815b0fbe06d43aac7930ea93bb627b8e6e9dd714843704ee98a5a137404e81791dcf1f64772c8110e6d3b8e34386830b0939a673481b49dc30e343704edf8a7e3b7636086e09db71e1c3c7882b0fba1d2c3ed81b509fa157a732ce6510513aee16c8d4a9d5f3aec3a547538ea63abc1de4ed9890a3b62201c40309993b662a0849c9daf121424e43ef87de126276ac52b1da715243ea85609aaf1e3c73981b69a83355c1dc8d409da302a40914ecf890a1262766c7dd0fb5397e0d587358e821cd26ffc19302b6397c0da40919bfe05e2047c08f00160242765c53f0dc13b2616c83bc9d8f153c06481b89d8b129c2af4ec38b8e0cb43564ec18cb619a42c24ebf827639ee2418e7a9d7b13dc0c44eb98a9a3ae275dc82b0fa93a0e2a68e829d73157c3ea882b1d071d2c4148e829d6f13dc73b4e958a9a3a52742c5391d09035e0cd80d7037d3a2626b84831d113ad66f58eb387763ac63ed8eaf8fba1e3a745c13306211f0674587c09d5b0d44755c3a107a13aa63ea8ea7905620a2752c16706493a8e07881a89d430dec7304e9f87561a240b68e9d86820c9274cc3ab0aae3a6274dc7d51bd53a660b68dee9d0b0e747424e978dda20a4415878707753a562958e611d1a2074252881f0fae157a73ec5511cf9380e70186d49d27207c40e47a38f82207c3d147c390221f0a748c5331d1f120c26884950bae37aa746c54d0d663984376881d1d17207c4164e89892a05e4743c7c1103e1cd2742c54d0d66398440e881f0e9a20b4741c1b509661bb2740c555074a1bda73fc7c1103e1d3273ec4ef1cd939ee24a8e798f8620443a181aa9c07380c40e4e7782ce062273ac6430da9198e32c86630b0939ce3ee87529ce30e5c0da4e6f8d121aa23a0c81f0e8139b629f85669cd7132c3544e698776399e3a58e6590561e1a731c1670d1e0c92730c6b30da9397e0d58e5d8e96396e415873e9cb3058c6f741f78cd613a43544035806a07da72bc54107de126a72ac33309c605ea729c5c30b821332728c5fb0c5d393e363868f0ded1cee40987dd0e75393639e87569c9716742f147f9820a02ea36dc7f90eb1031636d85a50c410306060800d0189392627984cc9c8f16f41208e2c8f071fec3c14e458a761272721c4f30bbe1aaa720c0a104c538fe1ea844307d91e763e9879c9c7b0f5424783ea9c7707942cc81f48c0b17ac3024e3989ce1332403c59f0bc917e602385f88e1f1944357c70f100d1a9e35384b90d5d38de0d0819f003d1bfe37f80089c6b20243fb4e33900220643f64e3187aa165c24783ec8e571cac404871a9c5f139c24e476f8e521cf640b876e8e231c4439e48038caa051c373c70b10091b7e36f850f0dcd10061ec84008f2b1e6c380c7fb10050be6094863d03d21e54380876f05f138b602b82128ff320643b447f38e1e1fe23b1c8170ec51fa63f986068be715bc38787e88be318642f885f30a450ca62c2801f0422161400f869102de0ca2711c23503d638b410385710ae6388a716c00b001a084c2bb82629c5717d41314e2982520bd23b9c6db0c351c1e38387729c4f1dbc40b87789c4b0f6402485af07f91cbe0a2870b8e161cba707c1e9043e383c00282f89c47084c00982628e3b1f4c38e4e2190121e6270fc1eb009216bc103475b90121d6a3f1c595006207ea382c7050fc615ba311c5fb04c5187e30f85730c45387638f80eb90561d2a074c0e9002603aa70dcacb1592192c55d45e18bc209242ce82a68bdf16fc2f786369c3319ec35087a7877e203c408878a8bd31ff43d345e78bd215c42f342d385a62b5a70bc551090a13942664e158aa213bc2b34e138bf618c2708c6cb0d9216126fbcdf7038a066c00f4e0f8b66082a2fcc3d9092e16ac20045f78bf217dc2914e0d89ea062a705c4f50319175e3eb85d5903e1f022b4c5d70ad21752704c5330926381e0d487c310221d0a702c7411c07207c3eb4435886a1192700c35302a6062a256c4b3095a1bb231ac6c70df118ce31a85770c6537fe3a5882b0e6537f61a584f7031937ee3768df98ea61f74419436b8d2216120c7c5fd0a4506160c784bb03090da61b5852106d137de0b48199038937d62cf85e09be7182c30885849be302bc07d46138c1a184c2c24def833a07026f6c353031537ae2a484d10a4e157a6f4c5290ac1379e29484469bcb14a42adc549013b13742ad4099813202742914de383ca07da6f0c03f0179) (q (ReplayFast.packedGroup 6 0x1f363f0856e8f971f9c2b745098f9e14223d4c7d10a1112d63e684b48e1b1f2c25a442b8f5210aa004c70d00111c0e38180089d6f16cc105c1e7041515762a4855c836b153c0da43ef89ce15041f746f18a9a1bc2569c54315a5326e27b8c9a9cdb0d2c75b4e418aaa39b2718c0331c6138b60f78e408c8307b471646358aaa18d221ac55308690fe61ec83f887ff0f641ff448989121902098c48b0261081e0f582068acf15442b3421383da084a250c4850941126e242849a893f121424f443987ba10e21fdc3d907f50ff61ec83fc84c707bc13144658aa6119237ec5550df91bd62aa86f48df3155437c4dfd82ce37f20dfc557037d07062ab81c08387155c0e146f78aaa1bda37dc5550df53cd61d58f4487530ea479a4e4783da391a711c28f1c453e960b08186838b155c0e24fa38366141422a4f099e121a727d0c59f0cea15e42f14ad3890a19b456940d78aae035a7cfc3ab1c6b05b419247999c6a1e627cec8250f671f743d94f9b8f8e20927ccc3970d123a927cbc7a308253b162a48ec48d3f3c4c34f4f2989c614e47944ef789c60cd403485cd1ded157e2a4855e86470c8c36a4e5f9cbe05d207cc0af01f13e561cf8dfa8e77138c19a80690b9a05ec39d86a09f13072c0c44f7f83963a6272cc55103963962799c33f02a63cca7bdc54f02b606d27a0ce65077d3c9609981889e43137c2e686a09df71afc35e85848f4b20443d247939dce05d23a4c7930e913bde56c817a9de70c0418681889de31a8440588299056153441486ec9d731544736477190121dc273dc6890cce0d043544db99d72129c2528dfa99371a241a586ac99170d5c353449389d63bda0c1c483092505f605781ac813b027429f817d0305126624c83ef07e21872577cf730781060e04e8f7f15ae060c57785511e4a2be2577caa315ea3cec4e24183813a14fc0be818295bb153c790474b8a9e0efc3c3878b105620443a5880f036a2b6625986a0937f1d043c44183813a13c47bf8ad70a7e15440c9856703aa060c4df8ad9013a14fc0c186c109aa0e34370867115d126fe253854f15460e740da874b10561e1c7bd8af506620efa0c1c09d09e214fc2a8856703aa26fc0c18ad99e4a2bea0c1c09d09e2154429f856703aa26fc1798aa315ae3dec7bf81b1030611c423580c115b22b7c57180e9015e032c64d418395460cc47bd85e715b625542e680671b72060c6454ad99e4a256a4dfcf7f15ae0274551839d1ef60bcc4df847101823dec6678955015e2b7a4dfcaa315ea0cc470c85cd15b521463da871e893b14dc7a0409d9efe064c3608aa315de02744df885113860cbc0ad8ef10e9620ac399873f1cf6133c27084d715b22b9c24286650a860fbc56e853709393bc60c9854f036a0e7479e8af29cf73bec0bc8ae702662b562748ef290a326fc577885109a213744e0854302f921465518f7f15de02744df854f1e7a21444e3838d0cce0d04197815b062a04cc77448518d1214b40c9854f0d820e742af8f910faa2144415838d0cce0d043a58313062a06d40228159040e0c9c2b885a904261b9400a854302ad2b462998e7a937f2bbc453c4f70cce1a241a586a8914b07ac18947378d0a1aa204ecaef1efe153c55188a715aa22942968ef1137e056c26e809d1f221f641cb88110e6e2b441968689071a199c7be819f03420c94189831502de3d1c7b4c04502ad3bc64528aef071a3bc27b0c3131f120c52577cf3d15463dfc56b8f6915de0cc45798f3b13860cfc16a82ed1b753cee1ce867b0662153c0ad84e31ec23cea7b4cf6915e93e4e3ba870980121f4c3844e63875a398a7c8c52d03263bbe2a78eee9def19c477b462386d206840f786229f1f056c0bc4e718a9e39c27b4cf7f15ae3da45514e718cee12cc73883249ed30cc41cc8f689f1b018c0bd449d8a861b8424e8375026606aa7c5c483026612527c4c045040d3e1e0b38e0a9f0b059c2664f838106059c19f8e0a9f0317a439c4f7f9eba29aa3e3c7dd0f8d1c9e3c987268f6b20ac3da4f7d8d820e341b64f7b85be2552715c1ef1c553de629f817d8d82199c770417582fa129c0ba4f5d871a3d727bbc53f1e3b15440e58f1c9eeb141c27d81aa9ee705e47b8cee50f153bce2428ef287df12141f74e57890a395a7b7c4050831393e2ab83ab1c9d3db63ef8f6b8f220f027b4c2d51d6139ae25d8e6a9d6315247584ad387e21262568c17902f604cc09d806915a62b44717c4850a8619c47174f6785aa0e6c1df4ef189ee0d2c3448667062a0c4c77886aa9de719947794dc38736370a7b2c787077d3d8e26b8efa9def12142a18ef69ebf0cc47af4f6190561e1c4058733077e1a84118817a9d633ac477c4f5f85aa0efa3b3c7fd0ecd3d760ce86c107560db27adc25b06e13d6609d81aa9eaf056c1cc8e698a9e39a2731c33f1cc53d562428ef69ea719ec359839b1d2d207634e8323864620726abc54f05b203246ab83bc9ea33a4c3c44dfb8a9a37ea7a7c4e30a72120c09d864b092a3d36789869c9d2f153474b4f4b8c861b827a4c3a90aaa393a794c48302763ca27a3c155029a007a7a2c55702da06740e24f438992131c1924f41815e06a279fc42d0a453cf62aa8f249d53152429586b31d513cee3a58829036a141c3764f39874215447274323903e2032190c32109960c8a79bc7470fba) (ReplayFast.packedGroup 6 0x6640b4505f8a8a185c37147a18852115a20ac7a108291a7e26a869f092941760c98f7a82ef10140bb505b8c061b5a6d2d05b20be41746d282871989417e133827d04f6331a82ec26f04e2332a82dd05b1b2632f413a8d8aa0b7416c65d82811b19416e1358269197d02460ad80911ef51006023840082ef01940bb505989f6157a82bc52f092916ee2dd85b909994116822855ea0ab31843678c64a0a70f840c150519f363982784c6b31e121bb2827c00d04c5413614c8e2aa0970b8c154504984be1612276c4ed0acd3e1e29687e71c0a4042796c087068e3e1a2ebcae90bae271277ec3a1070a3cb22ebcad70bae3bf450d4fb39dca3d8a77ec1d103b225545358e3f0c863ecc77e8af69f6738fc3218fb31d462bd22ebc5d71389411641487d493830cd40318174902304ec40845d795ae286c4e085d715da37ac3eb85d5067604ec29990448baf286c56b85d7138940f6325869c8baf270409d853315da175c6f5903d0fad175e57a8aed15ee37ac2eb8f289d4713bc737c3451cdd38fe0ad819309ae04ec2998e3f092a1efc3e480eb0e923a8c0d94fb382b6064c7038f291d0a03c47d950478f7e060a822c4950c862b5c1d083891ed1142621f8508a087028400f504187420f3a7ebc3a7070a3f5a71ac689074e0d1471a503d8baa125432183a1070a40f23bfc77f070140fe2de816f042540f6344834520621aac1908315062601142d1823b040d3e3619a8f8ca0770f7429150398b5a19d281bc0d5036540d603380fc9d8f17d43104737873e3b1a37bc6b30d8b19ec7e846c38dee1bec39b86ad0d8a1b0c2db859f0b0940ce2fe80a504c540c625d84b907420c927b4cf7d062a0c4c0978f68a05f19ec34e502d9c460da23e5c7cb0f3a0fa2815c6c706d93fee0658ffb08ad177e2ef86ac95cf088c6dd49c1a056270426e8ae6a057135c26889c2a053169c1fe5027803e066c06f81bea04b064c0da502389223c4e7898698a0431c344174ffd9ffa06ca76ec6431db9407e06481b68e0b1c143c0501d871a0c5280dc153093540662d583f89027204c80bcecd0abd40560b2808ca027025c05d4fa78e823a4c7d35011832606aa807c6830911132e2658188a01b10147004faf8a4e13441f08faea00b02048024d5d8d2e35723f4c7cd0fd1402e2f68508a01302040c2442b81020632004c42b0011401e2ee8584a00b0d4c0c250038b5e1002706c08706a63832800c4cb03193ffe0b1818c9ffb12c422a4ffb8a0a06ca415c4e510553fe63a081a89fef14f470a4ff58d2e36027a6cf4d09293fce321849482ef056c06581770a973b942a54419880a032c20c854a9c7f38fc24a44198f4a10627f8c33d1ac1171610786910b893fbe34486ac9fdb11243d887449fd71efc3e48ea70e921bac28381a89fd3177c2ee83fc8dbb1b0436e4fe78d8e1bda7f2c7bb0ea13f8e36085229f17190c7c54fe189661a727efc505088d3a1e74381749fbb1a2c2444fdb8a061baa7ecc5070dd93f5e0ce8fd59e6a0db41b486cb1c593f4e359867b0dd53f46064839f037237e43764fcf8072022a3d1c5790ce9106e20d87a309213f360b581308a971d3c3dc854a9f9712c420a4fc98cf61bb22fbc62b0de1118e2fb846308713f1e1f08fb89f8b19ec7544fc3885e148a40cc16f10313f0673981b89f673ecc3df4e078a7204ec7038f289f7f0e7c7c84fbd82b6064c0d941c5833a07127ddc6b30da13ee6293864b1f6f37ac2eb84909f6b14b42af81930faa3ece07581b29f63116478386ee9f5f060c2ea87d70abd3e5e29783e11f2e060a7d6c67b1f571acc3764fa9833a06fa7d3cf750da9208641086d49f4716ac1fe4f959e2612427a2c40508b13c2e26b864b0a62125474485d509663c2a36dc6db05c13be628284549dd3149c3258edb8abe175c24a416982d204c275fc6711d9d3a861cb81c48d2b1c243e544b58d2a12d2747c5a107f92b6677287ad09c62b647b14e8589c604ec7948e3f9d0e05da714c67b0d663e5237fc6ff0e51382635d86f49c0310a42294dff84760c9a6fbcecf1dae05541fe4de9821e3cd238dc04707f91c0e05b87030e3520ae29d8566903f00e401e849a903305ac00f4445888a114c3da87aa8bc317842f3454b8a963e8a24cc4850931205e2a48de890231524774480f8a923b6a404c54f1bfd20062998ebe8fb715243ed47fd8aae37da3fdc4831c111fd62938e8e8b370dec74240358b3600d23f8c5391d411f9e2a48ef88c0b162430247e58b2638fa169c2d905a51f8e0f48e288fc307943f147dd89d638020dbc54f036d158e2a4856285ef07a417b42fb83d20bea17ac1e905e90fa61ea83e887d70f541f543ed87aa0fb20fac1e503e907ee0f281fa88ab152c22a449589061252248c483092115862a485608ddb153437641b38a9e06ca0dcc54f03711bbe2a686ee8dd7153437546f38a9a1bca22dc54b08b511662a5845888a7152c22944578a96115a0fcc1e503f107ce0f281f28e4b1f7439247478fba1d1a381c8090e051f4e40c88008f2f20643cb477f90321dfa3acc8190eb11f4640c87f48f631ff43d847238ffa1c8a386c8110e191eb6408880e8f53207c3d44785903e1eb2284c82b0a1110ae3c2842a8f9f1e143f8479f8f0a1e7a38bc7d30e2d1cb63fd872c8f9b205c3e646ff902e1bfa2b7c7e50add))) (q (ReplayFast.packedGroup 6 0x313c619821b20aa0c146224005816a03c41a684790762099436d80050f061db41708c32800b02d41d8826506fe02d41a6810707620994002830f18ca0e041a681070716145c28a86cf0c7e3182002c005034a2f7231fc29706e111e62a9855701de282c856434d81e22a9405a85530aae0b9c1e380e9129a282c5e04107816a0ec400282650aa6155c08380e901de0d3423c82e085632fdc1588c0488f31dac3ad9093021e2f7a1a6c10f17c9041e00280b50aa615540838265069a0adc619434d97862f2484987590ed211e2078c0b507160014054826503fa0b8c1a682a3214e2a9c0788bd688f30ec417080ef216103c607882b718c503c60498c0721261d7c38b871d0eba1e0c01685530aa230a431f8b9901e2013403680b7081a10ec23c463f87620dfc0d28be517b2060431f4aa7a11e028471d8254954b0e2c52fc5150a2e0db252ec0f1009a01aa505c5530aae03340648a5e8f9f0b0415f8bd48db70e2c627463f8aa2155c08e81dc85570d4c0ef40b5816a0aac2aa8aaf0aa62a94853862b18c50aae05a800505562fd42c782e501de09946198c070db6424a31bc4d9160110ae1a9842a8bf318f432840b59876155c5fa8551215602d22a3c63d0a131d5c39e82f6816b0e2c84d8bf5055600141328547098613141888313064e04cc847858f01de18dc5ff8b8b179e00b484980930eae1d7c39e871d05ee0bd405b80b50c7e04b421d8537035617e439f8509188d18de2c781210bf731141dc8c328b1f15442ab81e0855715442ab82ab067e163a155c38b21360aac2d845ef8aa213142ab84b703be078403a818a8b63130c262832685571454155838b04ba097c0fe8205040607ac26185510aae0c5424482b30af6084400f81490b1f077c5fa42b38426005c2c242ab85560e2c00282650a2e145426184c5060a0c3c1b8828f064e423c84b82b30b1e30a415b8bce8b1f15442ab858f184a2f945ec8bc902520bd40f0802b034a024c3ba80ef0e3a02d22c7c3b9056e2f32159cc4d185e0ee462142ab83fa0e2c2a985170a2a130c2aa84c50aae29745578aa505560c141b880d50c560c9c847909717a90aae0fe8551154e282c296855714ba064c2aa8aaf0716145c28a850b06e20db414b83970dca2ab4152c6b31b710a661088326852b04240c541f582e2077a002c38b0009041e3198c62800b099462f8107000a427401381f30eae1d8c14a81f50aa6155414c85fb212e18dc2d88c130417013c1054299820e318a0fac2cf054a0a8c2a985570532025c07680e900ae040c5f082ab17c500160838c5f059e0a542a98557000a0a941518299012e07d40768b9700ae0aac5ca42998aa6155414c85ef05662f1c1558bc485670ab43e74299983e0ab45ea41f58aa6155c62a4005820e317c0028299177a2e342a985550aae17bc5d782af175202842c74005820e317c167909d052a0994154809b03ea1d5c3ac87630e7a1da45ed8005174a38ec5ea82af056630446288bcb0aa6155c17080c9019a2a1a5e5c3b9063a310a002c09b0aa6155c84b8005172a0abc5c780e902062e42002c5fb0aa6155431b85b1212e38ec60982af1796082c00282f49c77154c2ab858e97b7154c2ab8c4d173e425c60782af179e163e02880ec820f317c08390ae83eb079401a81f303ea38ec018858f0b2a2f6a083c5530aae0adc5eb810701d142c62a9855721592f6e5ed8c58a15f317c167829505460ac415b8baf211e2ea262fcc3321360a445df4c55820203a2003c2fb000e17ca0cac63f025606546fd4bdb97462f6c62f8c55092e1082856c0e917ad42ae19f81dea1530cfc0c650a78aa61554319509d852a301a307c60f0b09425e2a985550bf6425a2dbc5530aaa17ec2db8636852b427414a8bbea14b064c29681a8a1470c24850509da13a2efa850c18b03bd427e1a08ed98cd63b6284ec2a12137145c28a8370a1330ab461050978b7e18da3e7c2af18111d963e78764a12b16fc3205093805a07ca847c5530aae028402b80ec844b423c61f8c27044a2ff2848c4f70d59423e8478c2b04522fea847c221045e3002643c2250456321a846c313092e0c426f1c267004e378a716c5f5052638b2845c62b0ddd421627485430cca3b3a210c4210b4200f41ff4ed989ee054c76c9085093d422626c8562a10f0e2c8154dbf906220cc3dd8ecd08a6128c2af4d939996364c1458dbe8bbb177435550858d12059c355818b007a168421083fc9b5b17d42d482970c3936362d385ab0dbd331e6d68d8d198e09cc65f4d8d84f236326d6ccd31b3609c46d65083a10609d41438d8ea10733241378cc0a1030ec417381d30bad0056005801502ad06ee0dd809f01c5030e00c8011018541fe100907d8cde0c4a83dc34d05c60f3a83cc7270fbd41de05780fea0eb075c75c4d8d851636326cfcd9719860a146cf50739b0a09e469c41af80f2007a04cc099008602ea0d3c1a709fa06ba838c45709f2157a837c0e101be007a836c045094141862e390608dff0114024849a87af15ec2bf8630832f00947bd81b90a02064c0cb8195009a1c340a383d70dfd41ae1be81aca0d3068413150678a56157a832c1ef06d13fe63a680af0a6e3fe2831c4e302f1395e2738e56808700fc021849a9d031b1c74041c3833a070a830c4bb0992109276dc15b102106662938eda82d3) (q (ReplayFast.packedGroup 6 0xb45eb40b5869a0a3c0168bd70aa6155c05a810901d102d61d88551098a155c25b81df03160c2418680b5174e301c5df8c3b18ca008c2a381f2869b0a3c0168307069a145c28a837f86e2423c2d8434d979a2f3c1dc8bc8860f0ec42c7802d021a2f5a170c10d01d10b1631e82fa853b0b1414e82e117f609ac1ae8bf885c309f4138835d18290b165d98bad04f6099c5db835d17610ac614e8bb3176e09ec5d6429d853a2fec1408bfe853b09f41438c28805b00b4147cbf5076209362a88557215500b65fa824d000e00b4619835d213109365fa8225876204842c740a7814e30ca035c5510aae01ac0f042118b46084210dc551098a155c25b90a0842309340fdc03b040d07d6108828b050e312a016cbbf005a046e6298c33076e3112035c08103bd00b61d8858f01de046c0fd821b188a00b41d88005174e089c02681f500d61c543ac909303f20a2c13885870b3231846108c650bea1dca0fac5510aae07d20fdc1fb18a5086e60383b10aa213142ab84b72145085e2bb861c84232ffc1468c0283f731141d98c4e816b02d40fd8bfb044e2e620fdc22d04422e4a05acc2717fa088c5ce40a7988a08bc62e40078bf6313a002c38b000a001c053833b059e11e2053c007000a0b5410b81fb014e081410181eb000e0b3c05a8005042a09941a6909b04ba097c84b83810f021dc410d8211056618e43b582f70cbe0a7461c421b842a084c2bd85bd003e049417a8c35045e30da10bc03903f716c419f822517e9029e0038005214e029c0fd8217056107ee00280071826029e167821b00730c7452f4007800e3114053909b098a130c0038327212e07bc12f825d016a001410a82650072080c102828f052e30946178c2d03f6084c159876b061e17bc5f241fb8af616f4108801f1856049430282f50ee21fda01ccc07098a130c003909b064e07bc12f825d000a085413281f10452089c10d831106260a4c14880390e3a2e8c5cd8b8d0b7a167c2ca802d056607ec31c85088073014c01c82130af616f400f8c59177230dc0928595005a0bd415ece4d03f5001e0538c330aa615543198006853b154c2aa8b390c562c7a0f3cb870c562d8a003cc63000e001410a82f118a60b1c3af400784ca426c18e828f05260a446098c0718c20dfc61d8bbf03ce16d401685eb0b2a0c1c0fd8c650eae1d8431e873d000d029e2a98555014e0a7461983cb17e10a760538c330aa6155c17383c5079603a45e082c717d5029e61982bd03da18fc05a8005042a154c28b85130aaa0b9c319860905c20b146218c0504060a6c14e80a718b608cc5d28053042602242bd801f02923f3214ec005042a16f410980170aa6155431981ed0a2a144c102829d0bc617fc760876b05650b1631f82bd000a02d430485530aaa18cc2db8bc70f9e0b122dbc005016a0af430482c70586306c1e38be285c3001405a86090aa6155431981f10b6e0b843ad876904520b0c60e475b800a154c2aa863305c208542de821300a61d6c11387698586305a3adc2c3172d0b8610a82e1188518262a985550c660b9c10a8265051e0a4c148860918863014170c229044e316c1708ba48c13301c2a985510eb631043048bb48eb708542a985510452089c3ad8053042616f45dc860918b11d6e2a98551171a2e8c304c02d0bd616540fd87610fe6182421d847c8b6f08545e68bc30452089c5e982e1171d0af631f80050aa615542db863305790b165e083c717a10af63ad82bd17aa304415d8c1e857b1da416282bd178d1da65e282c318111d6e147875b18260b145e6821917851d6e6088c43043230122dbc63f000a2f246138c0b043e30ac16282bb185e16dc60a463f800a154c2ab80c701d20b9c613875b181608743b4434d98520d3431f8c3c8ed7145426184888eb708542a985570eb62f2407486410b7a0cec6158c2704661da65cc810917c91d6e10a875b0ed22f4c2de82130676014c5e6822d171d1da6117833b17991d6e10a85530aae03a432085bd06761d6c0848bed045e2f9a3adc7690eb62e823b4c231045a30fa3afcbd7021a2fd23aec5eb0c0d02d605a8a5e8eb708bc1188b9c844b15442ab81de816b001484d8225063a02d43ad8c131866085c603475ba136089405a8265052603c4603830706ff30ec6308bdd0fc239343f1422586fe311484d80b504491c7638e8233044e300238ecba104522e4a112d09b000a1c7426284c3064e08546038229044e089238ec0050b1e02d410d811b174e089c603422597220b845f6421b844a086c3ad8c270432089c3ae421b844a085410d8bfa86ff001410a837f06761c7416782250eb6086e5fe821b045a2fdc1708b928eb7085410b8221044630341708b9c8e3b0cec1bf86cd0eb61d7c38e8bfb078e2f7a3afcc27078e2f9a38ec005042a0864113875d05ce0f1c5f084c306220c4c2d28b9100a600e4109871d01111d7610a822518160b845cc475b800a3114603875b05ce30ca3adc0f10d9a08542618219044e304c1888ba700a600e410980890ae21c762bc85bd2122054c33a46db80a6084a31fc21b181d11e610a8c33188a08b4117821b174e31741708c1286ff426c05ac005052e0a3c05a8c1301e20c146198c45042a08b41178ba700a6084c2de8c5c869b08546148c3d045a08bc5cf8c4905c3014c083c5bd042503c682a8c4e816b) (ReplayFast.packedGroup 6 0xe747d64bdd8f5a3f825c7c2d9171d151e325854688972f742254bf189ca39125f7c4af1c012fb60ad840a97d70e6416883be8e1b103c3864b9d86f22e725f4c33d06292f9e09982a497cb0e7c06d4be38162336a5f0c67b163d2f2e19984e30cf60e745e54bdf8b8e095a5eec3df0c8614825edc2d115d92f6616a8ac29717192c36a405f80be007a553c39f1f59065e1ce867b101620540758ea70f221bc47e483bf056e2e4a0bcc33302b6138c2a7867b073a1acc37680db105e20cc40587331ce61a7472a81790c96065a205c2d91715036e0758ea7154d01de3da845a80bf2064106807701b6102c02f4bd78af6084a285c57b07b615fc1ee850a97ab13547a64bd380a2038a5e8cea70de12f3e0249002979b36341fc4bcb8d3a202c0758ea71fb23dea5e4c2990c252f1e0fe831a978b1a4434586129787056c7e84bc189ca39147d182a4977f084c02d832487fb107c40f83fc977b07ac0f782a297773a9c7e44bb984b209542de8df497470e945d18566976f07f48254bb5883a3a3a5d9c4d51e552ec62fa8618975f180c57c4ba9897212ec192457d897612e419387e1175115ce02880888a8f1acc2a3429b8ae615f433a40b58b5a0a6c05a4bab85222eaa2a3c5471f592cfe26a84df167d2eb612e8ba89757026c05f4b978cf60e7c5cb45ef818e048a203c553080e17ba3c1c5cd0a5e0f843c14ba9841a007a31ac3a50c692e9e32586031f752e9630180b108912e8e25c8fe6887b3a4c2ea853509aa192c248843d0f9d2e861f08fb6973f0b1c07d4b9d8c0609a25cdc33b07420f3c190902d062110f621e86d0973307ac188449989ce12625cbc06b0dd92e56773855a9727141c0db4b919ac60ee46a14b8f87363d047d64b8d9ea20ef2005c00b001a038a5c5c0c90732399c0dc4aad81d63a9c55640f59caa03d40dc4b1f873a39a42838e9695a71a442048e16955f19ec1ce83bf15ba1e1c2838828955b0e74553cfc90a0e3dea552c0fb0e3e282e0758ea7036e141c7e44873867a07f412a487187b6121c26648019466173450647f389d6052c7d2478389aa1e0a10bce4b0b3a085a098c1610261132e25c84ca8fcb059402f47e183da0c9a2cac1670b2a06323e7c4830a5e1ea2039c87110e6007a038c64d0c8a0bec383856e800301c400080728d47059c854469b8d36129435147a18de23c1c3d047839f2a1a8a215c16708551e0626a864b09221a8c1ef90608ee719ec1ce8e8c8ee3180c535476d8a5e414a159c1ed056505f629b817c8ed7138c7c6476989b23f1a3b0c4d31f2d1d7e1cc8d568eb70e4483d42298452321a111c2231bc51c761d690868db313447dc46d3875a40aa361c52d2021166e0c9859a853b16ac14e41e5867640c201ac1e500691a1601787e48bef058c2fb42a589ca0a9231fc4f120e918e62738ad28c5f1b041c68efe8c1314e478246058d660e746dc437f8ea606da100c20103fe0dfa2fdc1d7105517de0e48dee8bdf121471c4453880a114a231c5230146118a2f5c68f1e2d16de33d881d1cc116d60b380870fb9111621484448b6306742ab86c10a8a148a1dacd4107660ed469e459589720c9a2c7c555120d15de04085e48aab238430188ac8a8f20b474986d08a43139429d8ece8a2f14f42b3451387b213ac80d450b8c5e1192284c247040d131629086e2898718ac48544b78dda125e25981b483e307c4663828921050d961b2852288f3155424383db0d1e3e121e5c24903e50f1627b848707b61a247c243b78666418a1bfc321041a083c71b8e1106d90ac61c582ab83fa0c4a152c53b09350a7624b83fe852b176c803428f89ae2002137c4ef0d0a1b0a134c6d309f61b6210dc4db1dd107d60c98db88207064c15240f18ac23abc0db40a78eaa20d42fb406b89f6141c777402d805a00140038ad700d60ac40538c2917f609bc1448c15020630b2053c02d000a001c56b806b0562029c5ff826905062fe40818c02814f00b4002800715ae01ac158827b04ce0a740818c1880d715442ab80a701e20aac05380f103ea01ac10d424d8afe098a0fad09b098614541878489014e08040f58005000e2b5c12681f50bea0a3c00c8585041e16c2147c0051c55093607881170b1d03c6002800715ae00b45f28be901e209a41418be302062fba053c005051e029c14a82070ae600140038ad7005a098c04d824c852b0014053800715ae00b4020824d849a03c2053c005000e2b5c01680a7040e0104022803b043603c65f28be905022eaa053c5150a1616a42d685a30dc203c40538aac851f00140038ad7005a30cc6108269189d00b6016909a844b2b943158afa80732cdc3158b1c805b297c2a8855717ea0f1c01690ab0b6100b65fa83c7000a001c56b81ef1c4600e4189858f022a00b42fa826300320bb42d2820f0b0a197c30d41f5977e313c1468c60805b07d45db8bad05122eea003cbf5005a0a3c1128006823707bc1b8410381364132016c02d076215442ab8103052a2fd2081c02d076215442ab811b06ba2fd46198c2103c2040c1568bd682370a3c08d434d80a60222183c3bf1cca1bc214ecc4b185209fc5ff4295822a07820f9c5a3016b0104103402d805a2f5c0f98bf5016a0a3c1d8811b0a2e145414e837f0aa213142ab84b70612077c14a81e083e70c1c5fa40b597ea154c2ab80b505c2)))) (q (q (ReplayFast.packedGroup 6 0xf843fd43e796a203240578aa487c728d45258a3f0e12032426f852f1416411a111c39d077a1e1c0648a0a832b0ee416882d907ce25641c58d62806b01c43af8f2d1e661cac199833d042a04e41ce867b026a35bc6a981e9032a1dd439e87070e2e1d5c1118d4b113a227c1f180c914161efc3ea884b0fce0ddc5b58b3f15e214cc0fe82b11a32190c01a8490909729446f58a4a87c719ec4c0884b12d625ec26d8deb0a4e1f543eb8ea70baa3f2437886b90d6e18a42b7864d07c6124244fc39d1ade19ec1de8d6d0f0e0d747538a0b1a720b0c378489d842a03bc0408c830b2a000412082351b0234642e58027804e07e2111c3b91ada0e2c1ae8d3904460b4416c895884474014040830d0612320c6c48d190b32088a3afc72b066604d44f8472b9fe201c2384ca4b146a0f8451f43e792f625ac1f08970833f190c1584131a0b23f22068c19f026101c609a83b10e561d7c1988333137601c427886a31a96047c1784071826a1d7c198833313763ccc55f84d5113e227409c839d0cf62b146f585270faa1f5c0758ea7141617547e486f10a0e1ae435b8d53036a065406780d10c5205743ba87770e1201c42f983e709211d7e3958139026a2abc0ad873513e11cae09c839d0cf604d43af872b06620ccc1dc89bb09e23ccc61f8abf142204cc299819303561cfc7538a0b11f70adc378472b8e6a1d7c09c81350e56056c2718bcb1e762ab432187331f1e04cc5088f6317e22afa3afc75f06620ee46b682d107162a8a3afc139026a358419f82d5158a309c4dd419585ea065417b472f85b2261a395c2d51375133e27c81ac82f301f40a78184827304e41998331065a05e409a84cf03263cf456789f71e5a13c47998399169630fc2158b7909be04cc4c6853301921d7c0db83770e9a2bf42ea8ff30561133e4d08e6314b504e639a8139032605e409a83991e7a27dc2718091027620ac5bc43f38f9a1ffa156c537016606b20bcc13502f23cf45c0417989b604d40bc833f1cc635841988acf1e5a2d2c7998b791bd61f5c2ea87d501d6149c48889131aa6296c0c98399036a06dc0ae815f05ea1dd40678709027e0f940c14179826a04e479e864913ed04e609a8f3d14b504d61f9813517e604e45fa88350f2220cc739882d1d261d04359839d0a9e064c1bd859b0a7206b46128c43036a3dec0db87a9077a192c36b802b01260a140ae8441016f051439580b682732fd44198ecd186a20b42ea817902e23ccc1568c3f1a0e133c5228d530a62192c09c8490855b04cc6198a4482f32fd44198ecd186a354c0f48179133505065ee83ba826b050409a83f31e660cfc1568b6d1ac213543258331158e294c0c9837b15a204cc8028c3d13050ab6731813482871f8c094872e8283136c83387df0f221f5407581351e660cfc0b38e631aa605040c9837b1f0e35b409984cb064a0e5c1ae81b7077a0ab469c414189b6419c3eb85d50a5605c40a08bb3149905063f181290eea1c2c0a1814100661b62303c5ed0c0d1dbe16c80fc8e6b0cfc6b0464987323e4215ec6d303220e647bd413980661dba09ac3f310d2354c79e89f306f635b429c819303d20ccc0ad84e31ac21cd418082bd05fa04e409a87e31b1234643ba873d0c921d5c0fc82db07821e1c3c4878b0f1e03ac3a08ee51d9a06cc0d6817b186a013404988fb0e1121a679e8a58857b0c0417e8d891aa6346432487e300620af2292c53118250fce4348bf5105a17541f984f110563c7c292897d1827311c5d9497d92fa0cb4609837b148d25f65fa88331ce620b43a0839d1852291a434c97d10d229623b7c12905ea1dbc0a0497d87e625f40c9864b06f613c426a8ad1188f04cc61f4c41871635b261fc33f1ced25f61f9882b12fa398c5264b4386a635824bec82b07e613c40c98e630d460cfc0b381890266309439f874301d61eb47388b43187a25f25a1c42b01062b045a183311e4121a673183f28e5f1cbc3ba43f387e62fd44198e73105e3b941ce8c3f0666056c5e581791e76418c7bd8c130c8604cc0c9837517d221a261fc3f3187e3102622c37905ba0ef2621c19306f614e40d68f19036d310641589e2987f2fd441787ad105a175433d84d50a62192c5d9869d0b361dcc099832d06620dd41bc8311132607f44c84c3d83260dec3af4c3b867a17aa61ccf7107811bfe05681ac87e73cf441589f302b62964199860916e5012e02b80e280870fcc40f80430dfe012a3a9c75303691c7638e826306e530de16c89228e6b3e3c39a8c24984f136c1ce867b02b62ab403587d5184e37ea61ac4db20cd30960c9837b184930ce2988bb2985f2cec2e68ab4985b0ccc0484c2b856e06da614c19306f606d40d581591e490fd61fa8520984f13f42af4c258a7206aa610c53d1e3d20567b58814983f129c7f04bdd97ba39a260ec399036d2f9e1ef8be697bb1e2c2538bdc9837064c3af4c1983260e640da4c1786663d5a60ac0af1fda05f2609c67b073a1acc74b4c1186620b7c1df4c0f87c23022606c7270f911e9e1ce87a698172c143c18aa89813135429784908f4f19ec55784a70f4d301e064839f141530160fe831098071a3c1d686fa9803169c1fc4bff82ce37b25fec53506f2416a209c4df0a5e0f84248869708252fee26a902297f310143b047a78f4e1a722fec5fd08712fde16c80fa97eb) (q (ReplayFast.packedGroup 6 0xd4c249819307320c64360838d024623941688ad1033e22aa1dcc57d1ac10c660c983bd0f121d040d5853316d1065e1f3808509be0e0c1da83b9032e0ccc1cc832d0632064c207873506fe035423789de881f0e340fe82b10622190c338813315a2278a0cbc3e707723cf41da8383010a0e6426f840f13e60e3433d833d1aaa065c1bb869d033e2712207c19309be103c048813302760c745b943b987ce0e0c1da85cb06660e346b6831986ee0ee418c89c48b973cf41da8383010a0f9c2e5839913d6064c26f815b081e0244734813302760dd45b6867117d1172e0c987e70faa1f643ef80eb1d4e1eb43c883991f223ac41dd8911036a0ddc2598c1f0c860cf415888fb138d14061c68d6c876b0e0c1da8501149e13c421545958d8202041c6812304821652280c383076a140419690090266021426f83e70926291c6f58faf0a4e1f543eb8a3b1d4e17542a284950c86398c52c839d1f921ac4770450187062d0c1da429d808e0a721dac5cb133a0ed40428a59081f056c26f854f0cf60e7455684ff10161ccc2808507081e1a8239ac2d113890ed61c183e7076a0b94383c38d0c471a3c31143b587ce0e0c1da85cb866626721dac38d075a0cf41da457d9a960ee46b6412383f20d4c0bc8081085615f40d083710142026c09145c98b5e0ffa207ce551f92103c810456f81223e3c27e8b9487070f9c04283830e761d2c39a8e63065a103434985e702ce36042e585c90d2e226c44c8acd09260e3455d856f158611d42788c2f0e0e06341f0811f172115be299839d032636e474886b90d6e04dc2b747079c4a41f41fc456f8ade1c1c17d8d528eb30ee469d47358e6a0e0a3a5c085081a1a4c2f388011b011cee042840d0d26179c2e68d808e57405c3c7470d8cf61c3435084fb10251c3633d8ef087070e0c4db808509be1734198870d03260e6416a874a8e1b26741c1c0851e7a0e0c386819309fe2b32386ca0d07070ccc0ad8085081a1a4c1f385e709be1734034873b02f619e43998ee501d61e2c23986cd071a35946a782f70e7a1df45f5838289ff0ccc0ad84df0a9e19ec556839d1bf6202c3998f7b09fe1a8472a870d0e9d1c567ee8df30dc915ae16a8dba83f30524068408583f23e0c042413189b604c2021c4f502a2010a0fcc08503f2020419f8d6106622ac2098c7870f1e3a9c766813083f302140b880ef067e06146418d611aa60cc400087130e2a1cf43ac82f705ea15ac31e800303f236241878d188da71e243a08f74810b021423b89d707ce1b0419984e3010a11dc1c68f3d07321b4c0c98091026604ec18e8b408da714fc51b8f4b17950c763388bf0857b390425c8f02810b02144f58085057a0e6419984e307ce293c0c98091026604ec7178b68825b04cc5f4412b827e1a52042c6d3057a0f9c077872b0faa1f7c07587911e7a0e64488831d0662354c4db808519060004389873d05ea04b409581b4863b0e641df8d611ade0c741578d26922303ac50581b70326268a1dac3b51aa91cae26d87e71bd6157c4cc85290ce20fbc4cb46d3984e3cf43248a58857b2d1439582bd13ad0c661728d4a857b0f9c0ad8333184e0e3418c8deb10221f5407582bd146d0c661f38c27066619241c68a31146e19c42a186dd0632185c30586d3075a41a41b443198a8619c45178de50fb23b947c781330942389418c476986ee0ab2395c4db09c62752239c15b18310c661c68318882f18bc1f3c0351662105c23a80351656105c1f3876909aa14c401a8deb0fae17547958133200a11cc3954769806a0f9c7998b228e570f8c582460982a6395a1f3c3e70ed1156e1cf81b6882f00d4588855b0e5613c429a803502ce10ac488840d09be182432583e11552302c24885cd065a1f140c685e900c2105a304c609006a2c8a488c55b006a1ef623b8b04882f137c5fd84af082d1cae2ad860907ce00d44e6864b006a0f9c3958c0907c21e0623b89c88e571efc7538f3d154e274a304c82b0ab7182401a872b16422c3c01a83e7139e156c7c18b028ab71354325855b0a7200d41f389cf07c212443df8ea71cc62a9c596472b806a2c441f386090ed200d42a7872b03263e0c26d90670fae14ac79e8b230c962e8421e86b316111cae29584db14461cac04184f50abe086c3eb87d9026617543d68187030a0cb43c04769806a274237dc5a70b4a3b3a304c03507ce3ccc4e843e7806a0f9c59845ef8f7a1d540d943e78ed2064c0ad803507ce2c8c79186091c0e3a14794837d066a02a403087bf15ae2aa407582e50bde06ca1f3c82b07cd188e1d686d30c461bea44fc1fd05ca0aa21f3c3e70ab600d444f489d8a72227244fc19302b63cf47148b2c913b0df430182ad10973cdc36b455b806a28921f3c55b07ce3b143ea8ea7006a212a2adc1710ab50f9e01a83e71455212e79e8b9716710f9e27183e720cd156e2ad8f91006a3cf41cf8b328ab700d429589950ab60f9e3ea8ea7006a2e5c1f347c18c86127a3b4c035144d1d7e4e48edb16011cae5118769143d0f9e79e8a2c87c71a4c2f38d810b9a2aa2111cfad0f8230ca0cac6611fb904e626a903c80e30ef44df81ac806b01c409c839d026a0cf4395875f1e6605e4796803509e230fc215813318420fec0ca898704460f8c0c9837707ce135429980c914161cfc3df849d092a067c57047fb815e) (ReplayFast.packedGroup 6 0x1db21f2c7b501d6064c1f240d982ca071c06c81be92f7062480a81848dcf0e7439b82d91ec90a8615081f28cab04a4247863d028a1b9c32a45cb828a172c1f649718032004405f496b8a5a42943a087d70ac103c60c980f08597064c1cf82ca92b3205c489d07901f5244673a8bf085f71d8c39e820b0ada0bea140cf4717e109ee13d828091f713ac7aa485183ae175a330c3a110260da419083110626083c1068f470ce61984130c2610b09204e1d08200901f1acc1ce819306f61d4c1de84b3101d1dfe73181da88b31ed475384588de714c41bd856285132fbc375428789ee1aa213dc289050e09ec13e8cd2850f0a2466682871b250a26144828b04fe332a140c2810de632f41468d928de70a0c3bf42819b2a33041408d9a87031ed4075838088af10a4066845710a237c227cc1cb02c63ea2137c3ad04dd116e1d8809a88b3116422b84af1fb50c1e315839b05b20c1a207c40f0faa204c27c41b9837206dc25884b30a0a141c22d8f070de522fe0118589088622ee20883e8916f04ec04846a18d420c523f0c18d079a014c11f82128bdf14b42af4579864215e43458bbe8ac704ec40444ad873a12b2228c1670d12158a210c42108a1158e1a587e0895b3a9c07584ac881f1ed4075840e89470b7c81a436b8ea20dac3dd84a308b113e62b0856309f217ba2cac4d10b2922ce26d8b3e8edb134c3b6420183d6080204cc485013118162958604915b092c6ff441b89a6106a44fc5d90d49226e33283ee91331f5439bc39f0e6d16fe2df8e508e6f03ac44c87368097028402545ef894e17ba44cc0c91725204e27e85608bdf032c2f7845687f7032c4098561072e1f5437e80eb0f6a18941fd424184820bc2414c1330fe900f6210803d07fe16ac35544ad836e06e428384ac9027158438287d4901f20a43c347cf81d63a9c37786f10a0e125a3dec39d0f0e1e3c4078ea71d9a416425647379d4e03ac1cf84ad0e6d1dfe1428cbe8efb1a1c356475f87ba0f64228474b8d661b5a39dc39f0d66422c39a8833094e3b348334735a11620cc06a8fc08e5b0e7c84547058f6a03ac06581b9036e12c477c46f581922fda372c3991ebd1b4e243903a8d770b441de46a1a0720c4234acbd10fa9193630b86e48c8b056c1db45cb8e5a1e6a2cac527092112d6030818a887f154c79f43f787ee126a20bc7970fd9103e06583fb9ff612c422c43e780c22ffa165c1b705961d9c3a843e588520e060658ffc86d71d4407587bb0faa41c20cfc68b06d5026e15e809b01020e04042840e8137026c23a80851656067c15e833f030a04cc1f3809b09260e0426f8545010a14b42af87d70e821754361837516463b7424a43e39e2612521c0c3811f060af21c0c085160905e61a98178813702145888381082e0af4042809b09e210ac2378b2315522c6c61f85cd080a04cc3b04381810a1ef404d43378812133204dc09b010a0cdc58782bd07ce124c59083e1081a103c1a9817907f635e219bc09b057a021419b8081081d0cde04d84b5057a0f9c249808507ca026c26f840d057a0f9c24980850a52157c3eb874107020f8c10a8353200a358409986c3214a02cc15e8171010a0f9c36683370efe1dea1c0c3810b290f9658b867b161a149c45d88bf09be059c19f8185087e04cc1c081931bd61f543eb80eb1d4e175424a8183064a193432283e5072e06d45058db90de2057c0ae80cf0d7218a434a4595867e061221fc4b920010e060998a211f5e288a04dc2bd1f0612d421f82bd07ce124c04286cd15fe2c0c5808b09117222d46f5867b0faa1b040fc838d1d4e0e0403d80751e2238dc7be8371072e097404d8a0b0de22b5c15b80b3023e329a1c0cdeb0fae17543a087d51d4e136c19f81670cf614dc45b88b30d46061425c8133064a1b0c8528495072e02cc322864d208a1bc41c086b90c521c1225ace63057910fe04282bd1f06287a15ec08513a20af423a808516560f9c1c686c1033e3e441cb82bd0a8a3df41b481a10dc6185c3058262858f04ec24a40b98c2e02e41ca889e857b02144e88085162202140cf82c708ee0af425a8b0509c62c8c21f8b32896b0b1c27283e70a7e11dc33885210dba169c6fb42bd89c6056c1f38477032602142a786bb1c820af44158bf309720e5c23786f51ef618943a6874f0ea21d542ea8ee50f76165457f8b0d161614cc09d8f63080a12d424a459589c62c148068b1902761db2163c085058e27421dac395178d0b1e0cf808509c63cf420b82c7076a2c3c5968b21087f14dc1f0813b03062f943df43b589c6056c0cf808507ce14b47628f910fae0e5c2ea83b5102204ec21f84948afb0e347b442c7810a2cac0cf8f3d082e056c0c9808507ce3b147c887d501d606cc2be846d0c660b1c6c3457d9d8a1f5c2ea8f91072e138c57f8b010ebe04ec82b843f865a0e343218f68881f10341f143b5873e2ca21c1c43f0f9d0c6676b84a109ce38920cfc085144d065e74b81238da60eea042c3b5010a0ddc0cb8383200a04cc1a983e7092610ac278812305ca2ba457688ad1ac21fd42ca8ff48247065c1c1842b09e20ed4042839906ea401409983e701021b0409188f503261f9c3ea87d701d61d040db8ed12149021604283b50706065c802813307ce137c7c390050266124c21584f1033e0b3c1cc8318833f10ac27890050266))) (q (ReplayFast.packedGroup 6 0x9d414f8c5b1ac616a41828045061e081c6b58215046a09242cb8d2313ba3182182ca3d179e200c13a829f1ac6018467f8997060a317c0c2891e853f200c10b8a3d18a60994184892505fa0c2c3538249053e0e4c30f4925861609e46828bcf1ae631546c1480390060c244928d2d100628f45e78d3100c233ec0c281730616276469b49259006314c132824507920baa401ca3d179e34c410b8d2f124a34dc2cb896f06060d4467d8d2b034a123c4018379144525be51e8bcf1a62249469b859718b616a410b869318a609944b78045040e085411a82491a3634cc4eec5b30822321a4b7cc5f1a5e018467d818512dd2496697806113c9085e51e806118a60994839892513ba34bc10b8d3713cb0c3c1828cfb030a317c4b7c1a502e6313210bc92504ca314c51e907313ba34bc5e78d31042e34b41818cfb034a123c6328a38842f09946299073124a085c699869712dd27765e78d31042e34cc030830905fa0c2c67d81851a5a34dc24781730d2e2792492c26518a641cc10b8a3d179e018413a8c2513ba358c6bb8d7106120bf468081851ab205cc34b892493bb09d41328c5320e6085c2d48a3d13ba01146318309040e35ac6b28215046a165c2088d230b66321e10587658eca174a4eec9971a0d085e1248216924b27740588924932f09d40308c551ad60bf40c28d5f123f05cc48f80b10166245a48fc91f015a265a4ecc48f12f202c44ec4c65816225e251eca3d184b0c2c69c82751ad928f66298265184a319462d8c8712df25bc05680b11479321e2748c87093e387c0248fe9048a1a9a643c5a9008a081c18182490d4d31961328c650a860c66184831898cb187c8394c6384ca01141848c5b0b52081c181824918be318434b8d3704ea35aa630cd3304ea359262fcd2d04ea3552612cc5304ca30948394c5d9b0635746bd4c5b98b634d413a8d6698b70a3413c8d2e984b309412282491b12360434b8d60984b16a41038c250a86187a62cc6971a6525be4b780b31275314e6298cb91a9609ac69c4c55891e25e405680b11471314e13280c098a3099462780c1099d200e2478033025218f44014c4f989e0a1413c8d28989f34d41358d46989b245c0588996899f329c659826d19490e060658193015a0b7407d871f0e420e043a084ce9897075404d4189873230b20bcc1c701ae03640bc801e810f058c0bc8353010e06340c4847b00f205248134c4982763c2a623c1931721310e1c581fd067a0db418986b11ce930ce0e78e98985f072c4154c2982660c722efc39d0f9d13ce27986890692177a5fbcbf70ed93096024906c9843078c0f081630389201e34484f71936201c3544b39873a2ce260fc62b1f612e962148ba4945f28bc6f54c1989aa304e325867b1e111d4e0c98753077a12cc3c387891d4e1d047ba86ec98171af47ee47b58a720df482d44538aba18ac3ea87b51d4e3f6c22949138a5a02b416e8912981304ec0c142bd83be0af25ffc39d1f211a5634a8ec497ef1efc3da900c97e7076470a474582b6064c1ce8dfa8897076441542698e8a1d243d888270dae09a4281844a94a72ab42838bfc90430dec52942c78a660b1a1dbc333183e0eda3e1c7c30a0e20825f7cf7102e92fae1bd83c097cb14cc09d81a897bb150c2914bd1894a157a0e0c19d02c6071c0e04bc789ee0d5c0c549d582c6071c7d446178a8a185c4ea4bc183260e741bd81ad0e7e03ac753902509663eaa03ec07d03152efe064855a976719ac47d4ba18fce0cc47b645e58b3e16ec2f24913922615825cbc3c101fa0cb425a46f59722387437a43e587ca1cfa5cac0ad20d52e4e30986de97230e6480f4aaf82b60ccc55747258e4a1e3a5a8c5a10d490b2e06482ca969707b419048bb8b1a22ea5a1c67b0de12cfe298864b1e1d2ce635983791e363f22043c353010e382a0b0c161029228c24bec32f027601a44be47938f26157a596c813062518761d0832106d20c4c71183cc8b4f0e4c33885430a421b7c37085a7089a1afc30e447f9d663b1223ec47d07de11fa590c38d1dbd2c3e16c8984961b028c073459984f2362a013c599004d2c263158ae287cf02bc24e80f702660f9a581c39d03261acc1bd8e97096639a2580c0af1939178e27881d5085506fe2f285e30d12392208ac115020a06fa0cdc19b037d106e1f0841a95ff151430b86dc95fb16142f18e1115e3196c80742e1837a0b8220bc3391c4e0b121f5c0250b16104424783eb082e174a144c7b51d4e0a22570c60315d12afe12e801e86b31a241d083591d492ac60ee83d0955b0df41564aa589b63f12395c72b0779294e1cd83f38d6614ac26e8a250abe3aa43ea87d70d0219fc7538e930dde1b5c36a86270b220fcc3294a5183260dec3a946fd9f861612231c4630df91be661d86f8946f1a2474e4a3580ba084a518c3571d7928be22c87d48f7b1e1c3de87db1d4e12947ec45b98dc21a9c35485b91df5289633d83331d2d287e30586e293ab1b041c786e2903f14ec40f8bc08f9719a42ce86a68df31be4347909506550f561ea87ca8f2b123c71e87950ca5274e08c80c085e7327c32a8ca8853f0a7c179400d8026003404640898026003404449cf998e420c146827719752736094814490130e7440449c983aa3c7a4dfc4e11e01266e19d85c186420c942e086409333075c78f497d9d0e) (q (ReplayFast.packedGroup 6 0x32d484a8c988007000413c868504ca000c0108029009a082c0368ca118de044480982bb19c501b6026820b04f209b412382bb028d013613c826d1a1e31d411c810105763472001c025000209b4342806d0ada16cc0018d0f1a3a08dc11c830b1a7a02d463a400380da16cc2b680250d0a082c0268245046a348418580031a490136342800104da09e4012806d017e16cc105804d0ada08542c982651942342c11e858700de092c1f4406f8f3e1c64037817319f20c340018d16817f02fc68c85b304ca08d4651814519c902fe2d9856d1a1e040468e8147046e0c2c69e80b580063522036c215004a000413c826d0d0a01b405a80bf1a1e040468e8147046e0c2c69e8d490d2e0fac1848cfc817f01b405a8215004a164c000827904ca0a0c11a821f194633942e98041012e04143f680bf0f2e200a141c6851a3101b610a80250b26000413c826d0d0a099415d82830fda1fbc3cb871707d210ec14e820b009a01b407782a1046a030465042a18182328a14ec00104da352a141c2150b26174c1418d0f1a3a08dc1858d3d0d2e3522141cd19043f091411a8d210d2e0c2c692420b841631c411a8c6e841708fc1238d0a820309946878ca719d200ec08040b5842a000413c826d0d0a0aec05a81471a96091c68c414784ca31bc63a8c6718d60516020870a816b02d428487ea816b164c2e84025804a0002024c0330b2601243ca879d0ada1fbc2e7404f843e2af2012c2771ad9000e34b8593005208cc00183e90c061944719856880071e743f7856880031a1430082651a1a051420680011a62000c6968147060a34bc1418d29048a02d41818cfa800700046988593028a10343428d0d004a18043428d0d028a10340008d310b26013c1058d3704ca0c1469781f30d9e34cc34b8d2b0c7a19443ff88050e7a1e7414e83e900060b1214ec60104ca0c1469782831a52092e21d89d2816b00cc05a420b84ca16b4012820700820c12027c0011a62051420686851a1a08540a38d2f050634a4123823518e6346c014804f0d5e1a1468681471a5e0a0c69482491a6608d468d85b3000234c41238c73042a172469b4147800234c42c98145081a1a140128d0c809300cc71e402584960c240198cfa8003051420686851a1a09942d78e1f042a0124696800118e608441c982391a6634a468d85890b660a0c2e88d2f0fd60c2c3b1873d1a6e34ac31e8e0e8003012469686851a1a099470f8215028a10340008d37061e0c2c67d8d2f1a5600940b98283025234a411a8d1b009e17e2024c6851a1a099470f824505fa34a41418d2e80031a14686804904ca387c10a8145081a18040a38d1b046a08ec6278d291a66133c14186971a5e15a418487ef19f61c5c01281730001051e3428d0d04ca387c10a8145081a013c0a38cfb004a194a0a3c5910d0a34341328e1f042a051420683091a5e0a0c69482491a661a5c2d987651d6d05163428d0d028e31cc0a282a1042a092411a82451a66346c69685890b660abc69885af00920ffc246829d1a6e1a5c20b83091a5e1b3c32b820b0ec61ffa20bc29d1a6e1a5c67d81731a560bee0948416853b01242d783ff091a0a7467d8d2b004a05cc09489cd05f61ca2157c1450d0a343415082491a6608d468d85b3028e31cc0278589048a34b410a802908220abc69785c91a6e1abe1878cfb0ca734ac0b981290bf301bc17d87128b9310442c486970d9e174c3f687d30bf234aa157cc73082200a4125c309061633ec69b824b1c790a863428d0d0c02099470f8d31054234cc2d181f3040e0c1465280450616110c67d8d37049638c2150c14718e61a1468682651c3e34c4300841105420c3c69b8309060634bc69686cf04661b7c55942a1828e31cc3428d0d04ca387c6988411005205143008cfb016a0c1465288bf04970c2c1578d36816b387c6988593016a34dc1578e3c828b051c63986851a1a18041328c4f1a52133c1418d2f028a0a8470f8d331a620c2417e8411046233ec696818502e626d20a2c6851a1a34a41418d2f061208543428d0d0c02313c26780411a520a0c697830b1a6e16440a38c7319f600941258d310b92123417e8d2b1a5a04a431e8173028a1ca439882fb0d5e346c329823b18b1092e3428d0d1a520a0c697830b1a6e092c157c2f91a55092e01286851a1a34a41418d2f061634dc2c88e3d1c6210443018d33049634b40b986551a55051e3428d0d0c02099401d8147189e34a426782831a5e247c11c8d1b055e339c080c1012025247e132830b1a6e313c2678e1f1a620c246958cfb05f238c421d811318a1051e3428d0d04ca00ec3008393048e16b42d78d371a62093c1828ca50612051a127c111123d022e12782ea8027022c00980ba923f003405d480388760fa23fcc43b01811c2e04b87f8800301bc000804d01de404c673468584e634e22c3cd1104e634b2284c76304150c1662d8cad194a09dc65942179a1a345413b8d12805f0c1410b8c5304ca142462d870b0422091c1c9830b1c3e0c2417e8587005e09e469b8d31028f33ec695848f05f21a12017cd731b0634146a88c5d005e051a385cc7d04f231ca284c21718a609942d483931905051e247863d02520be432983ed100a02cc3858146872700ec2844217842e0c1669c82711a310a7e4b680b31271085e6298265147a2f3c10b86931006) (ReplayFast.packedGroup 6 0x22440e385b287ff22442d783fe8deb3b3c187849a88b318ac22c45af8032005c74c81cd0b5d066609d819887ff0ffc44846d3821e078a1ffc019002e0ffc36986eb9bd23a62369c5590d9f078c74c46af8a860fb234bc62b07361bc2342c8d911e6245443f814510c9070e61081c28cbf18ac7e943ad875a1b1c2bf80190e39195619d86a08c6319ec40e87f088af0e6c59f441b8afe15ec3188634878719541e1889087cb3cf446c43c387ca3bf41e1441781aa33aa1f2c3e507870f0c46743e592060f9420b88ed10f20f9448180170caa00645f980e511c6106c5f98999106e04ec008801d082e055c06a8ce0883700441f289031332007420b8157002e195400c8bf301ca238c065841b017a2c04065845710a9106e47183e510c2135c09d817708350f0e1e18f3d12150f0e48183e509de0f0c73d890687870f9448188e30d660e741e181590e69121e2a883dd090e14fc7f14657832606da1c0c37707010f961f288f48ca7194c5f546559d3e240a329cfb30f150f964818e9f07c9188e22c8ed287cb0f9447188910372242a1b5c3cf02420f42144c529085236fc14486eb0faa2f420dcc0d50c560e7c1b581b8896b04cc25a461d82ce0d2c27b8e6d0bf304740c5455b81aa156a2ebc5c910c9174e0b38a368ba31f5c3a088110766169a2e7c37b0e95172e0e38e988b93056c0c990368b67006400b85af81ce3cd22d3c52d1eb1161e32588e48adb035467a456986760f3a2b1c54307b23afa2a5c8570c96218a28ac8ed0c96241a284c4c319d5133e424847711e9132e1ec86710a410f5e1eb8eb8898b032c67b448f8e4a0efa1ebc4b907ae382222bc13b19c1113e152830f0a4107c60f889ce843b08b410e8da2883711c446e441987b223dc84288e4882f0f6420b43c38d120f0a1f6c6c107d9105e3358520806b077c01a43ff9d323cd40e380e687db155c0ce86d287d70cfc15843e587ae300a1e5c53b0a250f261c88bb6846b13ac11a43c38aa213bc4384393870a0e4c1d08a5f07890e4e1c28393002200740ab8b9a87270f64274866b1dfa3b3a081c39f02050c160c98ff920490c0e28c851509990bf64c48a9d01962d9217dc51109890be6121818c8117056c04542f3822e0302162c1bd17a50b0639f817c857f054c79842bba0ce12947d542b9914a3d82157c2211b450a862a2843e853b20c43dd900c8083010479e8af884f30ccc01f42778cbe302a020caf7008209dc13c89c50c7e178c04e8a1a84f309e44e242839bf22efa13cca1b1efe255431f809d15ae29ac16c839b09e2064c60380c9177e1c7c39f875507ce20d45a18b0908ce2b7a13bcaf7008227144538af4849f1b041b8404195ee3d74020824f04ee0ec40b881db08ee29ac50d8adb032613fa13bcaf71ef22bd2127ce7d15ea0ec47ae824f013629aa127c3331eba093c75d89411e763fc4551424f87620bba020caf702e22b5c2d3833b0bae0102125c1330c8909160e8882a847b1a2c192404d809a205a11bc0af102e38140d3423582a6127a10fc5df1d35085e19083250d221f82105c3850c4507ce0c980af0de9063e1bd8af682e72cfc4bc41658c8623ea0a3cf1b0ddd05161998c48825319ec183411386760e1430e411183260f9424e410589c23a0a01fc399007d0406065840502b6152c4df40bf8a7a266205ac6431c7d022e2708065083101be199803e80db04ec032876d181a41da029c193051d013e0c986c31cba06d2026ce0502f901260c7837280830e247554029805222ea01fc19309ae22da019c52f083500960e88e98804314cc2b1400d83260242001c2d90c56115a000c6851a32000c6bc8025001a00041368d4b04ca16bc70f821506160c2413c8393049200846338cab196232dc64f8ca90d2e05cc17d402182320082006c003000209b413b86850c02099400682171ac634fc1228e1e8043113c06040038d0a0094001800d85fa3462001c6851a320034001802500420c241858d7f1ab600a468181731a9e123c2c980328043003401480250b26000413c826d061200fc6558c9f02e60c2c65b8ca9091e0bcc0948020807f099418480290b2607cc18582491a7a33f46a48d3b02e6123c019c1290caa008630185ca801b000c012800104f209b41328283001a31d463383cb18f5003613282111a8a32c418581111afe0c2468180491a9d000e012800104f209b4342826500061034208800d00420bf46878ca118de0f2408c808a801b0c246878ca118de046401f80bb2026003467182bb041500860018411081a000413c826d0d0a008467c8c6d193e33f4123803b0222023c04684cb00a6059419340218d0a34640018411081a0094000827904da099418580211a9232040198cb68043000c208840d000209e41368265004231e469e8cab0067091c01d824e8043123c0198003082210342c9800104f200840208c671952091c08f82f9011e0fb40b8860305e5010634b848f008204640248c77048e0234047897b00a6059475e84eb009e347a024c48f0066164c13282f90ff20fb2010c48f0066000c2088593000209e41368601194e31d469d811305f2314421d83ec80070094000826d0d0a000c687830b06120bf46a48cfd009234f2001c003004a000413c8265004204641c282ea80931a5c0244021804232bc1e182ec80430ae416082bf1946))))) (q (q (q (ReplayFast.packedGroup 6 0x1fa2135c39d1f5619fc34084a90d66153429c81930b36203c1358bc10e9a3a4c3d484c50bda164414284410fd109ae0c9826a8a130e841a181d30a1115ee29683ad01a6244c0c8857a89b31f643d687d70baa13642ca84110d31161e35a900b0dad15ee0638ea0864704346ca8da704e2333209cc5310d660ccc33d864b064604e22b9c0af0e8e1ecc7ef817c8adf0ef43c3878f1d4e3b3415d456d85b215961cd854b9e363eb2289c26320660684291407d86a601f2285c3a30a130e141e844978a723e9a244c5210e362fc2230c1cb02c628c20bdcc3902f5039e05080e688bb1964244443f8a8210fa1f8c6731dad0d1629083f507e211ea195ce5306550c7e1a2831f1cdd0d9e2d0859f1d9d0d96296855c86bf077c6b6431f8b3e1ab2170cf11030d0b1623b81da84db0a8c6d28af684d70e7412bc4971f55092619f818a837b0d7419241bb87162b5a0bfc2390db504260848572821b043413e828504d6363a086c10d1982099c664410d84da09fc65d40e3840a0c4a04bc4d5012d02f600b801901c501561708055037a04341e381db03c213c4233846b05de0bc405e817f068e1a2c18f81bb0d820d7c0fe82570302128435041bb82fe06f41e38055021a076c17081e105e20c7c1a384bf05de159422e85530a4606ec03c824882ff06f41e3810d03b60b840f082f109e2119c22f855302ce0d1c18184cd0a360f1c08682f105de06f4005838b06e207f47168bab02fd094e2698f0c82ff0f1c08682ef037a0a9c025817e84a322646f5424983fa095a0bfc3c7021a0bc41778055054e0b1412b40bd86b63fba051c37b03260dfa04fc553097a118429140978662304a02ac10d078e0bbc1c583c7021a0bc4124825104a60bbc17081bd03b60784278809f0316130402a81bb01c6025c05080a3054e16741b3409f878e04340de82f104920bbc17080bd012e028404f80a3054e16741b3851906e102f61e3810d037a076c0bf82f104a2391c05e84bf064d02f60de810d01c601641e381db03c213c41708553099a16ec2b2868905de002c2a9845d08ce11ac1b280bd0bc10d9e0f084670aa60d9c287837086cf148c36085f086cb0d9c1b243f987f240645a844ff8c96303a273c39d0f79133e26d870c8047008c52e419989a20662265c5351749131629c85ce858b0284162417789c205da261c4d718111286272881e858f135c163449f8a1600d2243c46f0069029605285fc88f3119c01a44558a8a1c52194cb4b065110a62718c2c87c713541f143fb8a6a2e9a100c33d04010fde26e856e87cb0e145cd43cb8d0e16f484843c38a6e0f0c2828503109605f21e1c537015e112460a87b10a0e208c36b43b783262e521d6c3770dfd0b6e3648fdc846b15041fb40ed94ea192c53c40d385ba0ddc1de40ab8126034c38140858a6602ac09f81a8806b238c1e183ad010a21e40c980ed006a1f9c3ea80eb046a062446a423591c60f0c1d6887901da00d43f387d501d63cf411a873b11b108d60c9818981aa3072072c2db174100d61e183ad010a21e4076819301ca00d411a88d510c60ccc0c4803f11e1062643184e307b20a940998188846b03b4072823510a6238c1e183ad10f203b42e48755106a2a9c1f2423587860eb4042887901da039411a8f3d0d0a2c0c2cd83330a9508d61e183ad10f20dec29c808501da039401a819307b20a9429081330c8606ac2cd87430f5a3b941db8f3d10c900d60d88035118d03961e183ad010a21e407683d901ca231c47b8e6311fa166c321823507f5039647183c3075a021443c80ed03621a4c2c180190aea005c1e586751896039421488d5118a20f432584c48853241c1e584f10a2a11e42cd890a88370d3c1c2857f0b0600642bd857507420c8477e851306d219d415984178562098a207c6b311390ffe1cf873487f7161c47b4381870a1952076c41b0afe15ec31683ad0362238c00c801701da130c2b641b985a22ce2078c55b1bf21a5a042c6c1075a0f0c47180f103720e041d488f5119e21e4042852d10921a3c1fd43d78be61ddc17b438181e215fc2bd862d075a06c44718019002e03b42618416837303c40dc8381119e079475c43818afe15ec31683ad03620f0c4718019002e116c0728849019614220dcc3d701e33cf407888f510f2121c0c881b90786242c29f86cd075a238c1ff88dd09fe21844e48849070211ec30b804087ff21e447a83ad0362238c0088019002e11c423b84cf11c202f407280cb160106e61ff88ce81e306e41ff8f3d11c60eb446c80f110fd06e61d681b911c50ffe1d688e3081e06e41e183ad081e136c1d488e310fe17bc3ea80eb07fe074c2eb43ff881e0eb41d483ff11c5103e1c486c1075a23d429f863f03b21b84265886110f221243218e3f11d90ffe0dc884f0986103a078c52d01aa0e6407843ad91223d7438983ff10ea1c2c42c8891078623dc1d688e50c9604ec79487c90baa1c4440683b70b5e231a1d6c71307fe23dc43a83c30e1621642718891033a238c74c83ab1e6a031c2d981cd118e0ccc1bd84550852190c31883ad11f9115642c833310ea04cc1d688fd0cf60e6c0cb442986f614e41ec849f0942139c2a088db11be101421484550f6e1ee43a08e930f5a3b945298ef71156310c44b45b38b662242389c8910032005c74c8f35039e039a385c8911d32) (q (ReplayFast.packedGroup 6 0x10a62d98326881f0bc46e043f3873200821e4c15b03263e442e88ec4874b0d0476082db0bba1612113c32f00c60f0439280f6825b009409683c91efe13c45b78b231516064c1cc8e6316e619ec625897905b21cdc5df80c90f0e1c7c39f8755182220d455d86f107ce089c1d243c996de0094591812d16d207a43f387d51d4e0f245458e6316e60e6c7d68f5d16e10f265b78b2316d21f9c3ef87910fb21eb43eb87410faa03ac26d88ed11d2064c1cc8b91204a1da47af897902b212cc5748abb067e07f404082e510e6096410785c70d32190c1e483f3072a09dc5c943c996de1f9c3ef87911ebe30ec55d43a9819a3d12113c467169d04b60968f5d044d04b61d489e316de04b454542c5858a13b2096c19302b60ccc79e8b730cf62f2c79d839d163e190c55d842906ea04b21d4c02516450e2638b8774844f2dbc5b88025044e2c8c1bd86b313c60e6c51242918362076c09a42279e7a2dca0e9c38b1809009601281d3044e17dc5014227844e0a4445380248523074c01282270c7e29142d08b4f0a520ea45268a4909b6157c3ea851f0979089e01285af03a600941ac8a491e7a2934525839f03a600940eb8aa51489074e20785a1004a089c0e985f71515074e5a7834f0712059c1d085af14be3df40f2832103a6146c4bc8e53015e25ac099818b02fe0c42113c385004a0d3c2d08b4f081e147c4bc88170fbe1c9c05785f707420da419083cf07920f941678e2305221d6c09980ff198633444b5822714c1147e28480248993075c77e8f1e87930f245b8440f881e16bc012440f804a075c5b44025804a291a1b7c39f20b907360c9840e804b073401289e306de25e42d08b4f1516064c0648fbd0e9a1d04318849c87a32b845b8436f839a0dbc0ec846f0c66361c1d2cb730c562d6a1b7c1cd03b20e943638ba31d0218d4288868d08de384c1c2836e87932d3c30f80c115c2336a0e6ca47039a278a1d7c0af12b107360e68f5d16d207341d484c916e507361e485a103990e8e55282b51fa5073674c81cd02da3cd41d183851d3e3f5c19d899b20ca3e7c15881fd0d1619d41888575075d0f261e883c916d1147628e851f06d90f4679e8b6907a22a3c7df8b7887a316845a78b691d8a1f5c32683a1070a0cec1e785f107a119367498741155a141c3da45a18c9a16840128a8a8c9b19342d789e30b421934238847508ce2d044bc8065074206c41c2836906760f3407483211c460c4400a8fcf019231aa326c5a103b225e40e881d713c62a2c238846716822d6c0bb863182660f92316cea7154d17f60c985c9977e37e455345af870a3c9a2d0c43b03d22da22c0c34b1dd915de05682dd00e115962c0801e842f020c2bb41e9948e07a410b85a10bfa18b479e8b230b923a640e3897905b216bc5b88b7306f61592316cf5d151517f674f8a8a8b5f2ddc2d78b748b9317241cd8a908b932a445478aa5151916be1cd837b0add168610b81e90b422d3a072c37701c916b62d185ad0d5516862d08e6307e5168659186170b420ddc57445a586ee1aea2d0c1930a5a0e643ed83bd05a22ba21f9c3f316e511562328034842f07a42fb8a8b06b20d0c1d08e6303ca0e1410b81d312f22dcc2d78b6e87e7040c5b841e983d2291a191c6c10a8a0e341a086670dba2bfc22a83130c220c8a0f4c5fd13c615642d085c91d8a1f5475385a502da067474c8f350756078c06e862d0c623b143ef87910fae3a4c29681e916f22ddc1bd833317d60b4416a8aeb18862b020f4cec50faa3a9c1cd8dcb03d20fcc33d8aa50d2e2d721f9cb7511de0fca318cb27164a2c6432f8b288c5b1b1c37c45c99eba16842fe89e30b4b15640ef8ec50faa03ac2d284731515169626e8a75164a056c7da809b019225e22d0ce9f0b410fce1bd83f28b43278c2fe85a1169e18c42d28ec50faa03ac239862c8b4b3b143ea80eb09ba29d40ad8fb50b9203242d28b188c6318c45ff8a8f110e221441046319f7e29d22d0cb4f1eba151413b838d0682199c25f86dd0b4215f41898611072e0c8c7c888891be517f61d0846313c63b143ea80eb099217f4316cf3d152117f67de833b07420e1406483d1079e04844bc45f1a10207722d2c46912f113267df8a8a897b1cdc4bc446382da3cd47eb875b13350f264f389a902063cf44f441038a5a040a1d7cfd707420da412e8de1074209fc52f81e5064206740b68f3506da394c3208e11165a16941e441c5875e1b1c0ce84c9098e12f423181c48bc3056c36245d7872e07022e7cdf904d5132e2658f9d17f90a8e15482a30df62ec21b1ce250de9061e359818686c310140c3c39f01aa307a052c36306c20294291409f89e2072c0b1818680b3016425e8523013e2c32115cc971b3a08ac6ec45bb81ba2752157c4dd0f25086610c82ae844308846cc8d97045a3212110c5bb1922088464645bb844e2b9a2ccd04f040d094e29782528983150c35e865d0dc112fe007801b02ae2e6225cc2c71cfe4172191c69105720c540ff820f02ae05ac1934273890a2f72086c10d04e50a2e0b3818b09720c92139c32304e60a2c2cc4273997a09cc662427f898212fc192427d859e367c13f827d19b515c62b887a28b6716f436d85b287230e4419d8eaa842f059c10b45b382ce37f470585e68b5f22643f345a18d8216762a2864c8b23033460f44a98b22) (ReplayFast.packedGroup 6 0x13443958deb0fae17543ea830905f30b541688a63031e29b203dcf5d05da0bdc26880090a660ec403d82f903c235b41cd872b071613b217cc07b00120ec417b82ed1bd61f5c2ea84d10a663a641d58f3503c60cfc7cf83210d2219040c784ed0ba101ee00482f705da37ac3eb87410faa134429982f9060606b41cd872b00f60c26307821e80f70e6c7498ea70a9a120c4498895153e1acc36a86d70b0e3eac16887a90c8e01ea181c00903262a6217cc2f705da37ac3eb87410012172c1d58f3501ba0be428386b30b4e27d217ccdeb0faa3a9c26880090a660e6c3958dd721160b441c58ae485ef00245bd42ed9e7a00245c242db833a0e2c621840e859b3cd43698e98842f053c1018310831f0e2c10b418387363b220b5cf1b0d2d04be16c82d112b5019e0339076824b0e2c060407b888201ea03ac377031d003e3158cec8013003c7bc8008801f0b6c24680090cce0d0400783b100ea3d740ef86891bd61f5c2ea874109a21b3429986c1071a0c541898133008a1fd40c181570b2e0074092812f02d60c8c1b883271b5a388c16682ed0eb23532176c2f50c7a1c3c3bb42cd834e1b0c6b38443150501d600488a700e90ade15b85de80eb3cf400480750a6627ac09d82cd1526202401f8377065a0cbc3338aed041e2b0a03acf5d114e01d216dc8a7001103fe0d280fe852b0a5433385450dba18446f9860b1dc6176c35542cd9eba0022155c193073a0902147c14f051d0a56360868308b90a3e1ca82030635083e1ca82aa83370e743a940ab8682199c2be407b8d0212a2013c19b003d002601380091e7a01ec0558987170e14cc74f8a9b03260e743978bbf01921d343a887410ece0eb457b838b041e0d5c27785510d12059c1938209012a0b2428c851b1eb5083e29989871d3e2a6c0c98b87177e1d343a083ad15ee1d443b3872301921cbc1ce84ef041d09b631980e90c5633c2107c1f906ae2414483868902ce0f9c03e832705622d54104820f041a19a432d82cd05920e942d08e11003e189412d84370bfd09ae28382418a5215dc020421783fa0ac40f6cf8b062102ae79e8009004e01ec055837b18363cf4004802700f602ac0f68e9f02ce28dc1cb83570d120c9c359837b02e213bc2a883b1111e222c16c8147077a18a431387870f123a9c74986ed0fe219fc321864f0d561f342f982410b7a1de43bb82f71b66308c19c84cd042a28d20f6c0ab1d3e30f454e40ab93121acc2a68843108e0dec277853309060d5c74f89450326166c5e0826b0c8620b434481670e823a4c3d486ab098a109c220860112da14f42104095899a394c51a407b804e002479e807b170e27c44c384d7027614cc74f834115360e740068e3f10120cbc321852905622b2a03dc09500f63a7c4d68c37101d01ee1bd853302762024055853309ae0dec09d84950c86202474f834107360b641de807b0f1229843a082b1034e02b453540ab9d3e251204ac9f306f63a7c18440918a660a3c3e182c680f70cbc0318bef17d5009e00483b1004e13dc344834b1936059c7cf832703c20be2013c0090762078c74c8027097a2df2013c3b103c63a641bd8d6d004e248c60d89ac80eb2a744f983c916fd00f60f681eb04a9002624683b1042e13bc2438689001202440b3834b08a211d40ea85e3031a3c5403d8075007a2d545658b4705aa0f846a182ed071638dc0b381f9064e007c36d825d0b860c0c1b840918012085c6198f3d090e13bc04a80ab062e14a413689f1073a064c09d84d701220cbc565426d862e0e7417289f106920dd40c9868920ba1d343a085d517ca0b1c0548643177a0b6c355829504be07f41364317873a00844f840ab842e30cc0048a9a812b27dc550834107e600fc2398529065e1d3456785d5062e0ac2004c21718661a242778f3d0a6612341bd800902ce0d2c23a81d5031a39b478a803d0266174c1cb80950156064c0d5873f01d63a9c12b40ab86f629f454183e10c2a358c1c58a6a812b0dec2998a9d16ae2d240c98e790ed900261bd821701de14cc24185f10a9a1acc3188193073a203c5e086f310be216c135882d10661d0474987a91ce606ac26280950bda06dc0da813f026e0a1422080ab02be0022318c6b306f630cc29989ad0276135c1a0839b0c2a29ac24a86430562298419782d50ca612cc74b4495a0a2125230ac39b0d660dec16881470c5611bc54345f186f6085c6198f3d13e60c261f98a9c842f3cf4184837b0d122df42f884f71936059c2c0834b0b3e190c3fa832702660f2c10b818a8be30c241bd8b7d1d3e12f654d83c913e10c2629983090be20e7401084bd09a2087c6f5872b0faa183e15b84ac897b2df44f584bd0b3517c61848b7f079237ac3eb87410d8604cc30e89f28bbb0f2c36d43099d3e0c241ab86891936059c2c0859f0c860c9c1e58217178e04cc3fa8a9286133a7c1d881df1ada26b4013c3411ac2354c344848d02760cbc6838015061a0c246c486a71cd6346431e832705ee16f439e82130eae090c0138c828ba30e6c39545b385aa2b222d7ce5d0759134e26987fa8b431854307452986ee0dec020451f855202a474581a889db0b64168895680fb053c03e43178c860b1a115c22b1545006e7019066801f003c00d81eb02ae0c5a210c533091a06ac0d68133015210845e342f985f216ca25ec6430b01))) (q (ReplayFast.packedGroup 6 0xc0b7803f01460dec79e8b888147028c0b68003028614ec2a8803f170a1a3c0e28e16814705bc01f8b83007e2d4c05182c5007e2612051c16f028600fc1408193073208d457a80a913de11bc15b8b6101aa028a054c399032614e40a1853b09ca00fc0ad847314a21d3416785b30e8207f40d680a905470e2c1514281807e2a62001c16f007e000c1bd8b828007000c0b7803f17062d4c01f839b1532064c581859b101e08d419686430b660ac457a400382de050c01f816d05520dd41bd8529121a243c5ac8c330756067479a898b06da0da400186cb0d9209745b38ad301c21614339828085c314e417042a9828600fc1cd882b039e2c3c1de878f130a2d4c29b814305522f9c2b942e18e823a4c1828910855300fc5a980af0552069a162c03f18362a6215bcb0f0bc616ca154c74105f10a5631583a884df154c3488336846b14dc05982d100e108ae315862281af058c0e380d705c105be004803f0c5e04b20a1c16f007e0ec40a18009025a3ccc0f0816709d6054c799833f0bf1050e0b7803f001204b42e58b0f02c6155c018c3ab09d605c42428153067e0c840c58e5302fe1b6c11f8d091b2e36d40188142841f0f6c1ee845483e719c41da416f801200fc096862f1e7a05bc0f9803f13dd07ce01f8009170a23fc4808821170505be01f8b7a815705bc1068326809338440248584807f02ac01f81f30a762eca0f9c0ab007e3a7c3358bf102aa148429d84ef076220ac16281db08ea045c08e8121176a0d8c81486a706aa0bfc154827b0a5208aa01fc0ab1ef200245b8800901563a7c0f98a8b0a7215441e2834b08a2059c34484ef04de23ac4738b730b3600fc321897901b207542f1842883e72a2c79e839916e2064c47588e713c62dcc2e78f7a815707cc74f80090cce02ac274854315aa421406c856306ce055410783410cce0e3415b82b8841f2b540aa84e90cce03642b190851fd20d04333838d114a0a52055c8a7041e3cf454580ab17fe278a055c9e91f220e5c055420f8cce1b341d884191e7a2da4274854315aa421484f80d906ce05540ef820f152608d41ba8377013a0ade1a086670dba2bfc189860d205207ac2ec8afc846b2b54099909f068208d45ec819a846b27b4563832f071a3552107cad502aa13a433380d9210a0d047f48a93041e08d41bb88a9052908d6333834109d203648428ad502aa3fa41078133046a2f6c0cd4235868223e414a41f39d3e08d400482b7063601ec1bd897903d207cc547431b8762078403d8d6d03d20e2c18d42b7801201ec5b44287856e12b211ac07b050d013e36187410fae17bc1cc84a7009d05460a88234850f002474f83410d122da429683390c3a0a1c09986430ac21f5c5b8834986f6125a19cc1e90762077c6b0831b071635b41bd83b3151e3e444f3431b8876187c1e88d8485f31e240c141259ba20494668404d902e08dc02682f90fae04cc28383df1d261f0436a42f9815e205c02687d70a0a1e146f342ed87621b3a155ce110df909563358df706ce0362091c1231d2e0eec25984a51ee5036634483410d5502160b181c701ae155c0ce86c10b7603642918565087101ee344834103ed00fe1ce8bc1101e03cc2e78656801314cc17c807b007e0bb412a82ab03260214278800905b20cfc0b3833901921cdc38f873f0c2e0c6c5a94339801209545c1431b815e127416fc4b501ed095617682f9073a064c0428171007e1534299848306f61acc5e08b030b36203c2bb80af01e6193c16f865706721d343bd8e930f521f44303874a80ab059c19f838b03f207f403e829906e20da471b8079041a1a8c12a832700aa131c3f243058266069a17cc00900f602147bf8a98810b0be418d82ed073a064c01f8533027638fc0ad905d0de60c143a6874f0e8217547728085098604142cb83e90f361c04328863b0cfe1d12181c32f00c62fbc7b342f980120be47ae8a9885f30be41bd800917050be601f80ef07620be41c68f5d03b635b217cc03f05da01ec0048533060626bc54f839b0276135c35982d9077a0be43c48a890e82119c0d380af15090c0e00483ab170600244f78009007e03bc58783b10122190c181838b06d2370412f825d05e20c2619e841686070bb4004803f01de2c3c1d882ef1b8500fe0048309130a01ec1bd8009007e07542788eb9170500fe1818009069227bc564832f007d0d2618182ed073a01ec2948009067a0ac432184b913dd0c26004830906922614176839d032601ec278853303aa30fc099819b03561cfc0758c2b0bbd0d26184807b00120d247bf8946869301ec0ea847509e20bb400485cb07362a142158a6305aa0ef419f8167187e1e2478a81330baa1db453f432386a602047ff430986120bb41ce8021063700244f74317867a0ac217cc39b0c56422c0a3882d05aa1754531833d05f10c260048985060701ec0048c3315310bde2888eea80f70bdc1768deb0fae17543ea84d100f60dec1ba80090a660c0c1848b8304ee0c5c0b3833f03f2063c07181ed0b6607ac101831b12062a6414c84ad0e6e0b0c4c28d39024236a218dc21f15310c5e176800905ee2a645ff89ee86133d745c1430386ee002457a41ed83da0c4a159c36906422ea413f825f1ca60aca14cc25f04ba161400f86910531038e33780e280f70bb417b800900f60e6c75a832d0a66) (q (ReplayFast.packedGroup 6 0x14a409181450c2e02a4004803f025a0e740378533000613540c980c90e6e1b9c16c871f0e7e1efc1968331031e26dc55a84f1055109062998537169d064660d80a88247048c001819106660cc419681450d8202a40c986cd001200fc79e812d13e624244858acd0a660e3413b84f120fe01545c885af0081064609180a903263cf413483991cce2e42091cf3d131102a6124829d000619ec091847708ea29f4541846f01522a1a091c249053a000c4a28191024629f433d8307057d048e0918249053a25140c88003001200fc09684d5028a1b3416c839b056e0efc530833f04d50646124829d024625140a2838d001200fc0968533111a224436084f100060cb41988a6104ee41fc1cd80550481048e004803f025a092414e89ad0502190c0c883170245064614e8191135a29f453080030666092414e867b1ece1e1c7538697057f11ac54341238a520e6c0914191801200fc096829d000626b41998145053a14fc14086430dba0e34206800903222a0c60083e112fa298419e83170a5237320c8c14504920a7429f82810c861b7409d838d0a662bfc305852902460e5c7be8369032206841848e5f00d2298215bc5cd05aa3862120c1450d9a0104001824101a6141c158cbbb0f0d0a767ae8144850314cc14e800284d30b644c44249828a3cf47ae8a9c828b000c13483b1028a09246258009073a00fc096806f012627c2124c14504d2024c4c3814504d20e740018193049214cc049824105020cc41968145000609a404984d50a661cdc3df818f15950aa6057849d055203da156c7bf031d0a060a282690126261c0a286e704d109f626a864b092909a613e82691efe2a6a135c533000613543c387891d4e17547e4818f04d509f6134827d18662a6a13ec2690e5e002401f812d028a0a0429489870a66000c33d827d02760ccc5ea83030c860c5c565427d86ea000c13e89b085030e6c09189f084fb067479a82098756031c1cd836906da096c3588fc9106220d43b3879105920efc104827b865a0c82091c00302760ccc091426980060514004803f06f6115c096406f80de000a0a2c0030502051413d82691cc626340ea845a84f709a40a282491e7a000c13c89f684d30a040a282691e7a30cc550414584f609241408f3d06f6000c26a81930c962b44099814500060ec4625819306f60e640a0833112a20cfc0e9895b025e08d41bf897301aa119c4bb41458732051400181930c960dec0a08331137a0cb41d8829109aa2b4409981d3138e08d423a8b5684f73cf412481450006192c140827d09e23dfc0b3894908ea075413d833f16ae0cc43c18f15150109f61408249125230cc13e428185b23cf4156828103260924299800309aa306c1cc8b910a521d3407585d50f0e0efc608832d031e2b3a156cc3d05010aa609982a380c2049214ec13b06660a72140cf3d05020dec5508f7f0a520dec1248533000627dc09d83331e6a031c14e8643062e2b3c4e080630e721c8c3b7429d9d1212cc5ea428185020a747bf8aa0853b0a0412480030c962a742788163039636247798d6c850b205434e428184922e1c0a289f284fb26cc0a28aa084f710ac53342699e7a2632124c009007e04b2004c62f0011089e1cd8cd6832b0cf40ca414b867a052a071c39501c506de2c4875c83571a2418f416f9d62000a0a2c1450005054629984c2824f009451140f389d6054205bc7e7000500fe349803e81270dec359853900060e747d6882d1d261b5c0b7854f032619ec6fd84ab0f52110440788331ce606dc0798741035600ac14280930e8a049c59f80b6810f0c8c04341c5867a19820cac385165905be29c8bc082970e1440941478742266a094c539076d0436493813512310026004882a81f723ec18082be8093067429d84e50aa212140b683ab028e012403bc6c9032901260248691065500262728003001207540e580fb00ee2e1c4c38a9b073a054c086812582ce0922086c2a507be018420f84a1168e119c26f8b63080a1c1420a407781f600240e581d506f6043403b8c1b131104361bd8003153a15b44a240fb80120ec40e581d50efd002600183b1001203bc0ed8f3d021a04944f88b55170e0ccc05780ef1e6a031c39780fb0736123a092c10d00060dec0a5800306f615b479a80c700060ccc1bd80ef16ae02bc09282d9067a089c566410d8006119c08689f116c62e1c1998128821b000c1bd810d029715b44f9410d80060ccc1bd83b10a7211c407783ab1e6a031c16c8beb0f121e34749872305b603f407d8065015a2b6a004cf3d0012261c1bd8f3d0012000c4918989014b0ccc7a940098a7613942a88485039e11d423b846f0242045c1b1814b0c3e0024020810d014a09ea004c53b09ca0d8c0a5861f02de064c03b837b16ae2be45d7800882df2a0c535877102d709f46e2414b8a76139415141479696028c83241438326305c00140d18ce60fd2054c62b053a1a5a051c2ff06022fc203bc37b0a72064c1ce859b0d66190c5f881331cb501660a580d0801314e405982690559000e01f8009025a05bc01f8b830286000c051847502da14ec2a880770d1e385c0ce8f350d8e016203bc37b007e050c051800308ea119c79a80c7130a2e145b0862b07360b640c1816b028e1e1c257850300ed028e0b7803f17060dec01f8281183626140a184750007) (ReplayFast.packedGroup 6 0x2dc00187df0f221b940498aca8057008c05b87d501d60e6432b80cf032606d40af815d00061f7c3c886e50fae1d042968acf1142228c1bd804f035a37240158f9305e9015602a839b0006015401180b7154a02a403883530fbe1e443eb85d50a5a136c018812314d62a6c249818f151501c601180b70fbe1e44001803100aa0e6c7af8a6080ab00c40548e63153900f67af8a648047002401e81c1007a0504054811b02f206140cb838d0926020410a839d0326002401f812d17b6325c6e4853303360dfc03887e30712008a01ec1410152046c0bc8185032e124c0408353000619ec004803f03fa0b9418b80b903a6096401e8643048204cc2e3805507c623920c2c03100120ec40f0814101520d4c08d817900063ccc79688b303220e340d3818503830ddc57641858012061469f82d11836254a0c2c353059e066c0998185048e0c420d3cf2d071a1b04004905f0901064600480930006043460d8b6b0e6e01d429982ac8283000c0048191076205041bb81a7013a02a41ba81790006046c0048bd9067e038c13b81670d8207e41ce86e9077e1e9c3c3864314160c4c14782f7018e07ac1b8849f0531069e08d8179032f024c0048b7c82830024001814103230cc456141418152046c0bc819100060e740c9867b032e05040998643067e40720c8c003073a024c0048ac506620cfc1dd8dd31ba21e1c1ae85df14160b0c6d5405581020e341a3907f0d8209dc0fe831700aa0b9427a8bb882f300240188a92825f189c35b83d6823702a4731800916fd04361d881e1026a2602050cf3d152d00c6054803101420e6c0c88003025e0cc405b87df0f221f547538aa51f921ac4001867b02461a5c7ae819d02f22bdc1c5811b0b96213408641919eba02dc3ef879103060b6400180e500e904be0978003016e1f643d684db205e190c33d87df0f221f54753839b02461a5c7af82d907463d7457b83eb02f3253c2dd8ab8825f0e6c0b740a1806202a405085cb05a20e6c1bb800300120ef43c38ea71f92141c27d857712fd028601880a9001202840974149806a037424f412f867e058c2ab8f350b960eac1908ba904fe254c420883f1ca6043432040a19eba0282078c14902d1028607880a0821b0cfc0b181f907160eac5d4832106d201f45d640f180060b64072c19d1e6a0e2c10440a1800601d42b68af6806302a40508031016e1f7c3c880e503820e5c2d240e5816e1f7c39387d70e820ddc132816301ca0d4c79a83ab1cc6031c0978ba9131202b416f81a681cb058c79e80b70fbe1e443eb8741000603942bd89508063393c01840998182150404c4031814202a400488fd11f2058c0ce80f103f205e41a9800905a20ddc13281630006260c056803116da3cd41d58f5d06422ea45c0807d0c96404c66a8ccf19be08fc18681248063058c2ab848d006103c62e5800300122b1c19882d104ca0ec4175833f1b75028607880a91e7a028408641458a8204b2086c3ab0b963cd405b87d7000614b426d816312b63d7419f810d0b81028679a80c70756172c0ce80b70fbe1c9c3c887d71d26000c29684db02c6155c7ae81f9067e2ea413f83211696394c02b864100fa043409788b115ee01d400f80a106e61ac45cb8b8b02a62baa086c33f0baa0c5c0e9818f0c8604cc0a9834916f103c6054800907563cd40b18e4f03f20cfc57988f911fa2ea4192832107161a44320805706d201f455f40d385b20b544a540a98012000c1d880a901a603c40ef810d08b626ac4d380b70fbe1e44091c39b0b49043607880d300060ec400481df01363cf44d940f18dd6034e07880d3016e1f7c3c881230152043448c891d073a1692086c0b70fbe1e440a280b70faa03ac08640d38246000c00480a9138624844d58377015a0b740c9839d00e2034c27d82b0828b0e6c06940f181e23cf449440f181e202dc3eb87410faa03ac2968123021a0eb40c989ac821b02a462389a681e3002479e89ec815300241d8814503be000c054809b135902a607881450152043405b87df0f221f5c2ea87d50a5a000c26d80a9007e0e6c7af8191077e0cb411a8317031e19c40964235934a1cdc48d419185b20a1c48c410d816e1f5400483b103be000c086839b0e6e2a944d84145833a02a4078812307563cd406e80b70faa3a9c001867b07361a5c5528f7d13c1048e00482ec81533cf405480f1016e1f540758003076200240d881df0136064c5c8892881e300244f540a981523d744d640a981520dec4fb8e4f136102a679e838b015226cc6f48d6c815300241d881e318810026004803f00060ec405481450246312c09681930d9a06441ce806f04a6010429480f1046a276a078c3b1189619ec078846713bd094e004803f00060ec405481450246312c0968191073a01bc33d819301e2277c590846913b609dc430885d071e19ec299864308d6275c134825307c2184c3df8bfb08121f3c2e385cd136e18942e242698c86276c33d85330326275c12983e10f922fec3a485cd136e07f419e82e50a3d0646004803f00060ec40548123189604b479e827913e5048e0548123001206444bc839d00de000c0c981450d9a09a413580410a5208d44b6426b8d820ec44248845124613c419f827701c601544a682f1066215aa134c0a90246000c33d819301e20644233897484930a0c7e441918322)))) (q (q (ReplayFast.packedGroup 6 0x8a4001853d01a2119c05f89c908e20984135823112c225a42028187071a259a135c0d108ce02fc11480031636098411481930006034405f847116662c14134c2951fca156a130c229000614f40688f1d017e29da114cf3d01a202fc51380d10a7a02fc4e4819904c20dd4114426181a214f478e8a0484b30e740cc8a5714360b742a541b993fa06e450440d188ea0342129cb310006295a080ca7b0006281a045c1011d86022a068c38501a1091e27086a50d52171c1968f6f1f0205d2068c53d01a213bc2b38e9f03b504e603d8b2281a30e141c68f3d08ce04e4599813916622cbc01a824703c220ac06881da848f0dd409e8a270276274209cc467027209060018a58827304e441581db006a034606880488273000c52b81a706ea065c0018139148d05ee298817a847f0e7459f423b8412268211ac1cb09e2074c41287c70a4903ee0b181cb0a7603ea119c943000624aa118c95d000624c2015c693005508be0ad83fe83ff000c1d881ff133d07060018a590d6628ec1ba8c33140a0e741c581c1143508b60c18a048453060c52c40a78c56277a04fc1cb013d008601086b3027a074c09d881b0c5a27f2010ca2b004229ea040c09b014e29c453a8a730d6602020e0cbfd05a22e320dcc003131e04e450140818102074a0bdc535169d04f626a864b0a621252052c1db00060dd40dc8209014a282450e815b027a2934168833309c60dd41e08aef0f1604cc3d68bf10c860c2c180869b1b22171c1148259038104f6001887d05a20ccc785813d0a62192c27183c102f60a143c4878b0cfa19e42ea8e930f5a12440e98b9d0d36163420886b507a90826199800314b6082450341b9800626844d1898f0372264a104c15b17c1081e5158a7b162a1cdc0c982c0813f13c404f82ff1ffd07fe00189a10522263a0f9c64b00190786096812683a714c45c541838e6e1e1c0c141cd800624fc49e81cd122d05ee271833302b605ea0e6c13912f1024632580908383000c0e78a0f1426284459c89f8837f14c432584d50b6d06b62fa82970b5216620d3cb2f000629520cdc12d148d05e62fa86c10a25041e0bc8dbd1b6e08cc644405d8b4608ec10380450249016e2de810700ba016a0ccc9390006258a0cbc003133906465548003141906265958003149d016e02d81be807700ec1a6418590320c9a0bcc179192608b46e74179846208bc647416f85ae24e20aec1411271039e3cc83e880af015c0734143816228ea0a0c2d9144d04be49c8a3300ca267206ac0c901aa24d2091ca290c96049a08dc5350e95043650d8a3b0c06295a082c60316ad034e18583188173113429040b7800614dc29c8b148153000c5938b4f039a29d2053cb35013629ea027c06509c21e94772804e8143058c7c4403784ca0bba009c065192e00dc009409d8796201a049c39f014e156a040cf9b09fd0036006812880eb2cc43018b1080e32c141f08b1080df000c05680b312bd017e3018cda80430e7c010400d9e6e003202ac62b1635013e7e58104807f0e1c820403d8c5603343d04023800617ec56b400d8a723982004c82b0049000e011803d0c9200f400183b10012008c0b881b103be003401f83770136056c199840b12a500fe0118143007b003401e8707009e02dc3ef87910006008c006833300ea0f04168800d00e229aa01ec04f016e1f643d687d51d4e000c004802302e20ec403881df001a138c1998055007e0ddc5378883110200f404e867b205e133c34a8fc9067a35342c58629025d00fe02780b70fbe1e44001802300e20034199803e80ab013c05b87df0f22000c0118071001a0ccc03a803f88fe00fc1e0404f809e0024006807114d20ddc01181710762077c280404f801200340388a6906ee008c0018333152a3d4c050403f85a200f61cd8a6e801b003405b87d501d6008c239803f007a000c006804f072a0bdc05b87d90a5a015401183330c5e0c5c7be812d072e04ec56c816f055e08c4530400d80be0e6402f800307620024011817100aa077c04d815b032600f42718333007e00340378add026604b4069833d03e5017e02a8009152501567ae803d9e7a017c00483b100aa02dc3ef87910faa03ac0018023066605c403881df1ac20cf40408c27073600f2040c02308e62a82038c0090762008c0b882cc80bf008c0b8837b0012017a02ac0090762000c011833302e2017c1bd82cd00a9017e1d8838b059a0d7a02ac1df152a026c5f6810c809f008c01f80318c8619c40cc812c8057190c32588fb0259008e02a8193004602dc3ef87910fae17543ea80eb000614b401880a9001200fc1cc81890b4a06d432b8159018e00ac0278493025a09dc1a984db03f217ac1c6818f093e41fc0f681eb03fe01c457c8ae30bbe017c31281a1086a093c204826080e30ec40f082ef0771013e015805501520d4c0118193016e1f540758399036a05643ef8791000616943eb85d50a5a136c01f85eb009e2bdc3028af8809f0d4c0c781d302a604b2015c055004602dc3ea80eb0732195c0638193036a05643ef87910006169437287d70baa14b426d80a9007e2a8c0158493025a0e5413b833f03f217ac360849f01c6085c0f681eb05320dc417d8e37178a2f22015c023009e02a419f8023016e1f7c3c88399000616943728aa303261f5407581b502b217ac1c5802a809f) (q (ReplayFast.packedGroup 6 0x13ac24281631e6a0eac1378136832f1acc0c1800302e618ac144860912bd061e0018183029205cc09684eb090a156474f81630a5a02044b289670462136c33d86b308a6258482283970386038406f805904de007c03e8137867e1904190412d9d3e04b409b818302e6000c2dd8962826f060c0b980031bd61f547538253026e172c4b4413780aa1acc7e986ef0bae2592026c52d00990336066822a825704dc095406785ae019a01cc965166e2c7401c80cd145d060e2fb817282fb121421f41738ab2028c1664149829220f20b5c3ab033a00047ea416986fa30d43ec87ad0fae3a4c26d852d0a92192c10d86d10d32068c21e81b682cb038404f4147800208020a2c00105710176108805c827b000410b4127800212fa091c00117d10486000908c807708e401d411d80020da208dc00114bd042e00083148203000418940fb80022e62016c001005903b60f7829881bb0e2c159408587da021206cc00106e1035e00081ec81a700040e240c580020c4205fc4e904a902de1a2847c815305b40a38f3481470e9c231407586a2142a000c38d000100be27a802e80370e7400d402b827604f2013c16302c2009a000c00100420e140c4401b8f0e139c0758ea709fa13ec25b4001870a094c03a8f3d00020e1405181a7154a05c41cd802a80030e2c1c280a500ea137483387d70e821f5475380210002069c5528fd3003602a45138bf5140902a60018ad714ee01fc094896280373a6479a81e301ba0e6c02a400186ea14ac05284dd20ce1f5c749874b0d66006c32180210d120d047358e9f037a077c0008a6b0206286a052c19713a1028e19f83750b02190c7cc8e9480eb3cf452c8003070a2cca015c375034e2ccc4e88a2709b61acc1c58ad700ea006c588864b028a00aa050c4d10c6d027e0f790430ff9006e295801a812319ac27480d8810313ac0a9816901ad01fe0d882bc80eb30d432687d680a70f842978074805f0cfc0b3814f00fe062a010cf3d070a00847bc802f01020084277868906821ab4354830d00a6059c092832704861772029c02f00062744010802f01421a2427783410d52190c05f80b706ea024400184d700a604ec24a8a7a8123008403d802f000602fc05481ba805f00847bc802f144d01be4e4850d08ee13bc2a88c9b0b02059c2f185e4805f0084277802f017e0e2c086861f00f61a2423b83f903821c246ee402f871a066403780bf005e0e2c52d80c10c3e017c50e402f812200bc0378a57013e289c1ba822c813f008427780bf0aa20dd44ce8e5909f2058c78e839708be143426686771f5620b4749811b07160432048ca59144e0dd40378a5701220e2c0514091804200bc05f899d08f6027c048846081471acc0c18a01099627ea02fc0b100bd00be52c802f00de24bc05f838b0182061c56b402f80de02840b881db017e0dd41c580c1197200bc058818313f500be05f80c1197224b4119802f073a0d746b740a19d3e0082048c30d0846322a037c0bf147500861c281a7071a0e1403780210103000c599406f870a01bc1ba8021017e024404080a103aa20ac09640a1800602fc096882b0a76034c23781cf022e0484050838b15ae187c301816a81431acc00189cb161608bc53940818d6602dc001848d027a2e2c09d88250f8e02840ea823508ee0202050c003139613fc3c040918042000c598406f870a01bc0cc4075880a1112010c385034e0e14050807500de02fc1ba8021105614ec0488a271392028a048c933125624fc49781db0a6a05943b94021814201d40378375004202446258a04812324ac49f892f047e25e2010c0a10d9a01d41ba81b90122026c0518995145a008409340a387161b3408e81210149028603a806f01420e3449e8c4b0201028603a8375071a08ec515409180de0dd41c680a080eb01bc05f80c51056139429d80fb01a6028c0e781d1126624bc48b83331b320e341c5809105e624b4668860304e2375403a8daa818b0e14048806f06ea031472c84f9013e0e5c0858173127d03161ba806f01221b3461980a1839a24ba048c06f071a30cc49e40758df63b1a037c385034e0244599838d00ea01bc29d84f1017e054c15283f107fa13c4092406f812201d41c580c5017e03bc1c58ad700de03041ba8cb9039602a409180a1032605f43a4882707f6081a050cad7017e29ec07680a082472c540f98a72818b02fc07780c115ae288451580b1024602863018cdf19b60a6c0624091848201d4048849300ea024441581cb000603bc1ba838b04b22812048c00314b20e340018375012215b4525409186ea02fc03a80910a5e02820c3c10d0411028600184f104a6192c13e81bf0ee604cc19680a11409024600184f1147e2d3c0bd864b04fa06fc3b98133065a02844ff4075830e01d405f8375071a0e2c59a8b131452078456b4075830e274403a8187017e0dd41c58ad701222c5c0f08a2c812302fc077838b0182061c56b80750d9a0244301820883c3180c1e140918d6602fc0778ad706ea2884048806f03c20b84390882d1fa63eb41698b9e80eb061c07780bf071a0e2c5158b1515ae0304057861f00ea336a104c61f17c5061e0d38375030e000c2b68a58830f000c07780bf06ea0e341c589a114b628fc060804104120eac0588226817f3cf405f409d813a0c9a068ca77160a2c6c0c98268817f) (ReplayFast.packedGroup 6 0x3b943b580d3154502a603b81930b92010203bc02f15ae010450e86b30cf617ec5e18992805f03bc001802f143a010409a81b107621dfa017c04117ea20bc77288331ce602a41ce88350f22304455188310f7606c434980b502b2000c07780410d9a139429d8551090a21ac0ff886d03f2054c2da87dd00ee00bc1f884a1142a0a540d082ab15a6285a05ac6f7008102a61ce815b01ea2aba050c02515ae000c50c40999196000c43b408183de4122033c38f01da093a026c0851e920e84002855900020cec7eb811d0642013403381dd02260f3432186711c46009441480c480cf0e8419d827f1dfa046c190811d03ca124c0b380251ca613442938deb0fae1754033808101ad01361d0833b000200147eb8559156200147eb804d0742047419d832100963d0c00085bf0a3a11940638059004a296c49e8a430a4e0332044cf3d14390136044802509a214ac6f587d70baa0cec026408f9752023a044c0051fae0214044408f9c3e1bd2044c0890ab2077479740898d9a001406340638342097412740158baa1d045f2838302a1001600282e70029016e29681f4800b020c002404382ce08f408e81f901c604f4076403f81920e7c6794005800a0b8c00a400b8bb61df2002c33b000a1a2402184ef0d5a0e840314005800a0e44021803f1e7207440eb80bd01be25340058a60808700fc0028089158500fe0028a0c802b0cec01f4005870e0012005c33b074215e40508099004a02d40804005800a0e8419d808f000a0e440eb8f390742074419d8579017a02841908381013200540218100800b001471a800507220d640ee4005815203545bd833b0722016c1e385791e7a02f406a81dd02ce002c00281e507ca03740508099064a3d0c0998181004a040433b85330c863e842d583e3084a17345a240d58016022602c83a10676028202dc3a10ad1002e1c880f703a2075c2a88f3d067602f40b7800b0d1213bc03d86ad0356049c06a83c7186236ec02d821d043232346cb80890406061206ac33b072203dc005808f89de1a243568063946e40fc190400b83ae24e44ce8a5500c607440eb8335011e32440058108811f018c0e881d7066a33bc648808f08d6035450240f7872203dc05481dc81ef0e440e4886901ee28145278a570e6e3b5207bc92b127a24dc1d0839f154a174c49d40f394b21cdc50240f180420f4a073c60d0c263b8c44f40df9322246c4dc89bd134a17f44dd40bd817a127a063c34f1db2054c07d84eb1dfa106c09280c507e2034c0fd40a18642028400b8bd68143047412f825d00ee0264062810102aa053433983288133047412e811b00024194101820510320372042c33b074200041b5408380020e847be833b1dfa047408d83cf0a360bec1498178809b00041d0804c810306b40bf86dd061e0492026c321009a0472033c33b01ae0e8408e818f02960064126405980020094268852d07420cec190811d1bd61f5c2ea804d81ae388c1e740438ae2084a01cc0011ad900be27587dd00fa06ba014c1830052000c46b8038805300bc0b9802909ea06740b181830aae14b40018043009a1b04357863904e6109c03380cd00b222f458584070866067a033c5430a5a205c05787d70f0a111c22483df0c02126c371813306ea08da026c6e9018d010e01781730052060c001804d00ce10ec4b18543008612140e380830fe60212033c0030dd2052427a816300b2257c45e808080b306742ab86c104e61ba40018e5707de05f421784310c2e0c3c319805515ae098c6d08db104e2099c66e8dc7022a0262026c6e90306000c465812c805f3d743748183000600bc4618deb0fae175426886e902e614b401781eb067e035a014c02901421ba402c80670052037c001818302e613ac01788d3117a01341ba83ab20c9037e24286e9085a16c4063c02f03de0eac08e402980b23d740c180030dd205cc01788d308a200a2033c0591eba14b43748183000600bc06688c080b31ba40b981830006016403340a1892605ca033c173030614b40018067118222d441d855d13aa1f54063845880cf1ba401c40598b7620ec01ccf5d005f000c0178183166500be0c18003166200bc0968e9f030615640778039154a0e5c0e180c7186a1f5475387df0e4e05cc275815307460a8c07e403982e6060c2968003019a2c7401c8137160d00e60c180030a5a033458e88d102e6058c1b287df0e4e3cd402c80c701c2037c00f80f31626019c07c8aab00c21f72017ce9f025a060c00180391662103407781830a5a15642a486b3005e19ec61a8aa50faa1f5c1cb8ea71d26070c7e980c701e21b6410d864b03a604fc0d186d102d210f42c980e6805f060c0b981630a5a000c46880cd163a07e479a83ab023a00bc0b240399d3e04b40c18003166200a629685590306000c050855f0fbe1c9c3ec87ad0fae3a4c3ea8ea701de152435980ff007219ec5528fd3072e070c06380f10db2086c0e9864b02d206940d186990fee10f47108029074603da078c1e907460eba01cc183000605cc0b18b2500723cd40b583ab067e047407880e1027a027a07fc6b30a5a000c050855f0fbe1c9c3eb8e930faa3a9c46888c51172192c33d821b03a60e8c26c80fe825b060c0b98003025a061c46c808112d1061e096818302e6000c0a481870102259c0cb896102e604de0b181531c1a))) (q (ReplayFast.packedGroup 6 0x7540e781a7014a00fc0018a59140a0e7479d8bcb01b6283432187330c8a04cc091403f9666073c53b81a70cf6289c0c9809308de2c6a01dc1a70cf6056c0c9839f01b637ec39f84fb17ca06a4614819a804b014400281a701360094001802b98662812012c1a70136005e74c8a7680273ddc502400d84822cca004c37d002d00160288009014613240298a590106281452b86b31272267400285e114a9001619d8a571272001401184ef00f63a8c34486ad004a190c2e3800d08e228ec30f80c100bd0036277899d127204bc519808b006629042338a3a80130144004800500460034056805301062e1c0158013153500ae00281d11bde32e425d85170181004e0d8833b07420c84044804b007d00360298083130d002602884c900a600344918013128a07440048075130900260e8800500a62624011837d00560022009c05313121acc49180210362056c19d83a10642022428e8f43009616fc23283ff12e90036002802306fa1b3402980210102021400981930252003439f864301d63a9c7518257072e0cec321800501420c8477e8089028a04042d1808f1c4600ec0838e1a80270084002802306fa1b3400b80ad135a2a0c2388cd5002629f2044c3a1023902160e8800500460df40444081800a27cc0408fd7153902060298021000a008c1be86cd002e2d5c0d881290e7e03ac7de846705f901460c480a3010a25fc5278051011a2df40c4800500462a4c79e812916fe020439f4085810a0622028c189068614241d085f70002398c08e83210a3a3d0c02585bf08ca0142046c0830311003e31980e9001d01464bf8a9301922dfc1cf826d16bd00f60ae83be804f000c1cd80ef02c621dc1ab8a3102c206340a78051011a009c23880a71476290401e84af0b21014602884f88167000c6f588172112291c51d889b146502c60fe833d018902061cf80eb20ba27aa008c0110101019e00880668087004402140a98022039a053c01120dd027e008809e804f0044013404980220122043c011010d0286008819480ef00440a34069802238da02cc0110cc5007e008801e80a70084284807705d2014c237847700b2028405480a7167a2adc03480b10bce2d842e6811f192502c60ec8021000a008c7fb8119023e2d340598c68814f02a4284807708de0164050847705d207640108005004602c45a48acd00d2029c73e8ff7023e2e1c30f8105192902c6315805881530164237805303b20014011837d015239f40f340a9800a008c029837d08960094284807708de0164050813b08ee14cc17480a7167a2d945b18b61156e173429f83350cf63bd4321869e814f014c22580250a1201dc2378059014204ec23b82e90c562d245668b850b9a11d45fc8b568143029c4f9405988ee01dc237863300a6112c01281d90a120014011805906fa02a417485e7000a008c1be844b03b200840508475179a046408f8d7d1aea31fc65a841101662cea050c5e7159602846be40a99cfa3fdc5a389f116c62d5409d8bf680b311bc319802103b235a2029c46f08ea02a423b8a5900ee0ba4225802503b200840028023016239f42f38059023233646ec828d00a502c623a847714b2112c0128005021a014e5198a3b148218ac02940a980ee0ba45064077867601da050cb830b9a2d1a044c0211ad901de0ec80f080e714c42a34059842a200452a404189ee1aaa01cc29f015a050a01ac0211d9500be57f8022803b004436f87cb0a7e13bc2dc4019940a267452c839d07ee0d04099810a802f10ec05886030c3e03046694011802e004402081e50ac500460208011009a0014011857f0aea1884061801911ee21d446f86030166336a00cc01707b20084227802e802301340028023002e004400c801d0176045c22588f710ea0df401c401d802e15fc2ba854100ed005e044801d006a11bc039801711aa001400e857f0aea186c23c858f00b101ce03980a080b325c402c40a1814211e400e40a1919e15d400b857f0c32160c0508675000a15546ef401d80820074026887480e7005c05085151205016600280230afe006466d80011bb609d41318dae802f005c00188cf002e02a400ec05911e9005e0548f5d1e7a004400e8019002e21fc039886710ea01341288839014221ec437809b043e1894087820e81533cf42438f5d017902861c980408113000c43c40778c361d7a017c57f0032098c017404190f2000c467402f854e07c4011c0231436000c0268ad680472bb4011807b0042286c001802f15ae3ab4011ca1b00062b5c0268aed1436000c56b83a1023a0004105833b06423d0c2df851d04b641947eb804103b200bc025848d041e119401180d3044a255c57d8a6d15460b5c16540419436000c7978ad6805f214456b40238142008c017882b039e074456b8003125900be050882b0142008c017894113f607640018ad6805f0284011802f15ae112c0eb891d0046112c020892d0326056c1058e2912b500be0508023000624b40ea899300060284020808917ea2f2c41786431dca092c5f84023805e02a44fd802300ed02a661780779e7a00bc0548a6f048a01da054c02f14d600bc0548041048a2b5c05ac333171d02a64d380a9048a2b5a054c003132501de56b8003143900be0178ad71e7200bc56b853b133201dc0c9802f15ae02a445888af138e056c06481b30e9e) (q (ReplayFast.packedGroup 6 0x57c31480cf0255003e062828b007601dc01a400b8206289a000c0010d821b7c17b86e106da0dc42a283971b5a4174080833f13a100260018051002e002c0048a7701de14ec272816d00920eac79a8673016e0fc408e80e10a42011c0a6809e80130144001800b002e001c5978a27001a064c00485c91661002629d84e5144e0c7433881330dba02e437d8b11091204442358b1a800f000c513800d01323a7c53b800700120144015800a801300b40098fbf13a1001e0018a271d3e29dc0c9800d000e20cc7668e7300122efc00b40099bd604e2003c00d00062cc43598e9f14ee289c00381030311001e0018e9f14ee00342ac800b0cd62fc42908091008e2ed4233872d1635000e006800903320e6c00b8003001e28140088a55000e295c1a0800300f6291c268852b1bd61f5c2ea80d70faa1a2400d839b0e760a1c52083bf0ade11b41bc8025141a0cbc4ce81670139001e001800d0012066400b839b002229543448341001e281400380990cce1b04080810b008a04cc009899d00320cbc035815b141a0ffc0558e43006629040348a3301b2009c1398a4702ae3ebc24582a11475004e34486670682042c080804504ee13dc0b381f9008216b419388ad0072025428d80428023000c1cd800f140a006c2ac8aa500fe295c2498a471bd6087c3ea87d70fb218ac0758ea7050e17543d28a411f920efc2368507146606d42588469082628ea007ce9f1eba29545528a56801300341cd800f00120034001801114aa2a941998a57133a124c5238deb0faa3d74079401180061a2400887d51d3e03ca008c00f065a00240018deb03ee291a007c009001a03bc001839b00222954007803c802303bc00181310079003e00187870f1e3a9c76680b30576295a004c00900a214ec001800f14aa139484f801d0cd6024405f841d1d9d003e001800d00a200240078a570a7613940088f1d140a2fd41ce88350f22054c6228c11093628341a9802502410046001800f14ae02d44ce400f8926000c04c802b14aa26740018f5d002a012a004c0510012000c0088a57148e003404c8015009e004c1ce800f007e2952007c4d5001a19ec7bf81670006004c278802101de026419f81f901e60324373880b0662283403e800f005e00940118643003e1a64106807917bd003e001800d006e119c0078a40809f0054001899d1ef23d7452a804b955e2812011c0630045010e03380228077010c011403984ca017201ac26503f500ce18b8022804f0994819402583fa008a008c011003b0054001800d01de007450280f3019211c438f812f01f9007674f816b01ca069a008c00d0d66000c29e8f1d08e2119c5028a3306c22902005c051001200140128017001600440068a270a7a3c74238846701a100460068253014a289c09d80ef0042119c2388b1b160a05dc53b8e9f1e6a0eac0d3836900ae19ec13d8f4e8017001401280510012005c006800b014a289c00880210d823d7453b8e3f0076190c056859d0045004623880351609002e002800900a2289c0068f79034e007433d81930126119c58d4009800a014400b800d0012094c0058a2716223de4008801d0326069c013839f0491009e0128b1100223de40d3867b144e140c00e8193162202bc299873701261eac58d846b162201c4223401d9eee29da008cf79144e02bc052803b1eba29da005c011014a0264010800b034e0d5c00e400b804a135400880a5001a002c0d88003147614bc077833f002a03cc37387bf0662035c50681fd004603041778039199d005600181408023003400581b1000603bc0b881db1cfa069c0ae8aae8017000c7ae8a04801300140128051002e00340bd80090016000c5028011014a072c72c839709e202640438191002a025c0d34015839613c43598026802302d474f81a6801701440028017001a289c53b8b11015e002c0d3867b1efe029409d8f2904463fac02a846b056a01b4582400b9d3e29da004c005004a014400b8009000606c40bd800d004a03bc0108033034e13bc3448015014a076c6b6856706f2143c288834100462bc43548d610cd20cbc06c8a0d00160042019c003073a1b345fa84d500e63064416810d065a0cc42ea818f141900560b384f11476009407785510d1216041a58c9b0c86171c2cf8015031604cc200803314660f843b08c57080500ce0b384f10696062c2c084f303220c3c1788220802b171c0308033084628ca004c6cd00a2001400b800d0042289c5888193001200544e884f102ce0cfc39b85c90e7e2cbc24e868902660c9c0c580b10bb90076333801c807f13bc29f8003004211c42338a331482032c382871f094628341ad800b003a016435f8a1e806b04ec2778533081a00d458d8467162201c405784d3009e14143d78446806b019409d84d70d12091c32182c70f8a1f242f487111ede3b0c0ba400981de0024011402b8a7613940108ad50cca4214260802b006a1b7c02386bf089a40a40548498805700846c6866d0a41009652380031645005e0128051000a066401f8017000629640cc80a50056056c7bc82530d66000c1ff846f1481005e01f8005014a014459980171ef22cc200bc017164614ec23a8477017d005e00b81cf14ee005423a8b10802f11d45888017002b289c359854d032600543a6836e807f01bc0284025800a06640028051004a) (ReplayFast.packedGroup 2 0x1e7a000402680048003000c51388cd119200340038b2f0cf6002401484db14ee17bc0c987d50fae1f6407585d50f5a002c598862f00022c8c32180310cde16543fa869d0d3227442c68133065a003c1cb805b036a1f3c50586b90d6e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24459 : (runProg 6 (evenMask 217) (s24459,get4 s24459 0) p24459).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1751 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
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
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [29] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h27 h56 h64 h78 h87 h90 h91 h93 h104 h120 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u89 := (R u93 (R u91 (R u90 Z1281 90) 91) 93)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s24459 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3843,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 Z924 90),(R Z5066 u78 78),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1782,Z6332,Z1782,Z1782⟩,Z2734⟩,⟨⟨Z184,Z4193,Z184,Z184⟩,⟨Z1109,Z5284,Z1109,Z1109⟩,⟨(R (R u104 Z2101 104) u120 120),(R Z6777 u16 16),(R (R u104 Z2101 104) u120 120),(R (R u104 Z2101 104) u120 120)⟩,(R u43 Z3016 43)⟩,⟨⟨Z380,(R (R Z4711 u56 56) u120 120),Z380,Z380⟩,⟨(R u90 Z1346 90),Z5755,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u45 Z2308 45),(R Z7181 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3318⟩,⟨⟨Z602,Z4896,Z602,Z602⟩,⟨(R (R Z1541 u26 26) u29 29),Z5868,(R (R Z1541 u26 26) u29 29),(R (R Z1541 u26 26) u29 29)⟩,⟨(R u113 Z2517 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3601⟩⟩,⟨⟨⟨Z35,Z3876,Z35,Z35⟩,⟨Z1000,(R Z5149 u78 78),Z1000,Z1000⟩,⟨Z1879,(R (R Z6448 u64 64) u128 128),Z1879,Z1879⟩,Z2785⟩,⟨⟨(R u65 Z232 65),Z4309,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1138,Z5312,Z1138,Z1138⟩,⟨Z2206,(R Z6917 u16 16),Z2206,Z2206⟩,(R Z3077 u64 64)⟩,⟨⟨(R u104 Z399 104),Z4746,(R u104 Z399 104),(R u104 Z399 104)⟩,⟨(R u91 (R Z1407 u89 89) 91),Z5774,(R u91 (R Z1407 u89 89) 91),(R u91 (R Z1407 u89 89) 91)⟩,⟨(R u109 Z2327 109),(R Z7310 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3393⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4919 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 (R u91 Z1599 91) 93),Z6012,(R u93 (R u91 Z1599 91) 93),(R u93 (R u91 Z1599 91) 93)⟩,⟨(R u113 Z2551 113),(R (R Z7487 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4032,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1022,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1022,Z1022⟩,⟨Z1953,Z6556,Z1953,Z1953⟩,(R Z2942 u89 89)⟩,⟨⟨(R Z297 u78 78),Z4562,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1163 23),Z5407,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u107 Z2234 107),Z6942,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z480 u26 26),Z4769,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u91 (R u90 Z1443 90) 91),(R (R Z5803 u56 56) u120 120),(R u91 (R u90 Z1443 90) 91),(R u91 (R u90 Z1443 90) 91)⟩,⟨(R u109 Z2360 109),(R Z7335 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3452⟩,⟨⟨Z773,Z4960,Z773,Z773⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z6108 u16 16),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2616 113),(R (R Z7659 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3708⟩⟩,⟨⟨⟨Z141,(R (R Z4108 u56 56) u120 120),Z141,Z141⟩,⟨(R u93 Z1088 93),(R (R Z5204 u56 56) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2035,(R (R Z6700 u64 64) u128 128),Z2035,Z2035⟩,(R u90 Z2982 90)⟩,⟨⟨Z344,(R (R Z4636 u56 56) u120 120),Z344,Z344⟩,⟨(R Z1227 u56 56),Z5486,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u43 Z2251 43),(R (R Z7052 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u107 Z542 107),Z4861,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1500 93),(R (R Z5847 u56 56) u120 120),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z7361 u16 16) u64 64) u128 128),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3496⟩,⟨⟨(R Z827 u78 78),Z5040,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1742,(R Z6240 u16 16),Z1742,Z1742⟩,(R Z2675 u120 120),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z936,(R Z5072 u78 78),Z936,Z936⟩,⟨(R u107 Z1827 107),Z6352,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2759⟩,⟨⟨Z188,Z4232,Z188,Z188⟩,⟨Z1113,Z5295,Z1113,Z1113⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6820,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u107 (R u91 Z3035 91) 107)⟩,⟨⟨Z384,(R (R Z4718 u56 56) u120 120),Z384,Z384⟩,⟨(R u90 Z1350 90),Z5760,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u45 Z2312 45),(R (R Z7237 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3325⟩,⟨⟨Z614,(R (R Z4900 u56 56) u120 120),Z614,Z614⟩,⟨(R u93 Z1549 93),Z5872,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u49 Z2523 49),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1004,(R Z5154 u78 78),Z1004,Z1004⟩,⟨(R u45 Z1892 45),Z6460,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u23 Z2805 23)⟩,⟨⟨Z247,Z4350,Z247,Z247⟩,⟨Z1147,(R (R Z5378 u56 56) u120 120),Z1147,Z1147⟩,⟨(R u43 Z2217 43),(R (R Z6921 u16 16) u89 89),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u1 Z414 1),Z4750,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u91 Z1411 91),Z5778,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u45 Z2331 45),(R Z7320 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3412⟩,⟨⟨(R Z693 u16 16),Z4931,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u91 Z1605 91),Z6032,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u113 Z2555 113),(R (R Z7577 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4036 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1028,(R Z5180 u78 78),Z1028,Z1028⟩,⟨(R Z1967 u40 40),Z6584,(R Z1967 u40 40),(R Z1967 u40 40)⟩,Z2957⟩,⟨⟨(R u23 Z308 23),(R (R Z4573 u56 56) u120 120),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1169 23),(R (R Z5412 u56 56) u120 120),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨(R u107 Z2239 107),Z6967,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u90 Z488 90),Z4783,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u91 Z1448 91),(R (R Z5813 u56 56) u120 120),(R u91 Z1448 91),(R u91 Z1448 91)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7341 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3458⟩,⟨⟨Z809,Z5012,Z809,Z809⟩,⟨Z1662,Z6124,Z1662,Z1662⟩,⟨Z2636,(R (R (R Z7704 u64 64) u89 89) u128 128),Z2636,Z2636⟩,Z3715⟩⟩,⟨⟨⟨Z161,(R Z4125 u78 78),Z161,Z161⟩,⟨Z1097,Z5217,Z1097,Z1097⟩,⟨(R u104 Z2079 104),Z6722,(R u104 Z2079 104),(R u104 Z2079 104)⟩,(R u90 Z2987 90)⟩,⟨⟨(R Z350 u87 87),(R (R Z4678 u56 56) u120 120),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1244,(R (R Z5495 u56 56) u120 120),Z1244,Z1244⟩,⟨(R u107 Z2271 107),(R Z7056 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3211⟩,⟨⟨(R u107 Z551 107),Z4867,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 (R Z1513 u89 89) 93),(R (R Z5853 u56 56) u120 120),(R u93 (R Z1513 u89 89) 93),(R u93 (R Z1513 u89 89) 93)⟩,⟨(R u49 Z2490 49),(R Z7367 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3546⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5046,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1754,(R Z6260 u16 16),Z1754,Z1754⟩,(R Z2680 u120 120),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z982 91),(R Z5086 u78 78),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1853,Z6392,Z1853,Z1853⟩,Z2777⟩,⟨⟨Z193,(R (R Z4240 u56 56) u120 120),Z193,Z193⟩,⟨Z1124,Z5302,Z1124,Z1124⟩,⟨Z2176,(R (R Z6847 u64 64) u128 128),Z2176,Z2176⟩,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨Z391,Z4729,Z391,Z391⟩,⟨(R u90 (R Z1354 u89 89) 90),(R (R Z5764 u56 56) u120 120),(R u90 (R Z1354 u89 89) 90),(R u90 (R Z1354 u89 89) 90)⟩,⟨(R u109 Z2317 109),(R Z7297 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3339⟩,⟨⟨Z618,(R Z4905 u78 78),Z618,Z618⟩,⟨(R u90 Z1556 90),(R Z5968 u16 16),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u49 Z2527 49),Z7424,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1008,(R Z5159 u78 78),Z1008,Z1008⟩,⟨(R u109 Z1925 109),(R (R Z6490 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨Z263,Z4368,Z263,Z263⟩,⟨(R u23 Z1155 23),(R (R Z5386 u56 56) u120 120),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u43 Z2223 43),(R Z6927 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3105⟩,⟨⟨(R Z455 u89 89),(R Z4759 u78 78),(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1431,(R (R Z5784 u56 56) u120 120),Z1431,Z1431⟩,⟨(R u45 Z2335 45),(R Z7325 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3420⟩,⟨⟨Z724,Z4935,Z724,Z724⟩,⟨Z1625,Z6052,Z1625,Z1625⟩,⟨Z2575,(R (R Z7631 u64 64) u128 128),Z2575,Z2575⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4062,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1033,(R Z5185 u78 78),Z1033,Z1033⟩,⟨Z1994,Z6620,Z1994,Z1994⟩,(R Z2968 u26 26)⟩,⟨⟨(R u23 Z317 23),Z4580,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u23 Z1203 23),Z5464,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u43 Z2243 43),(R (R Z7000 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3179 u64 64)⟩,⟨⟨Z500,Z4798,Z500,Z500⟩,⟨(R u90 Z1452 90),Z5826,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7349 u16 16) u89 89),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3464⟩,⟨⟨Z813,(R (R Z5017 u56 56) u120 120),Z813,Z813⟩,⟨(R Z1674 u128 128),Z6140,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R Z2651 u56 56),(R (R Z7740 u64 64) u128 128),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3735⟩⟩,⟨⟨⟨Z166,(R Z4166 u78 78),Z166,Z166⟩,⟨Z1101,Z5268,Z1101,Z1101⟩,⟨(R u104 Z2086 104),(R Z6765 u16 16),(R u104 Z2086 104),(R u104 Z2086 104)⟩,(R u90 Z2991 90)⟩,⟨⟨Z354,Z4688,Z354,Z354⟩,⟨(R (R Z1252 u87 87) u120 120),Z5501,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u107 Z2275 107),Z7149,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R Z3236 u64 64)⟩,⟨⟨Z565,Z4881,Z565,Z565⟩,⟨(R u93 (R Z1517 u89 89) 93),(R (R Z5858 u56 56) u120 120),(R u93 (R Z1517 u89 89) 93),(R u93 (R Z1517 u89 89) 93)⟩,⟨(R u113 Z2506 113),(R Z7378 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3557⟩,⟨⟨Z883,(R (R Z5052 u56 56) u120 120),Z883,Z883⟩,⟨Z1771,(R Z6284 u16 16),Z1771,Z1771⟩,(R u113 Z2712 113),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z991,(R Z5096 u78 78),Z991,Z991⟩,⟨(R Z1862 u40 40),Z6416,(R Z1862 u40 40),(R Z1862 u40 40)⟩,(R Z2781 u120 120)⟩,⟨⟨(R u65 Z225 65),(R (R Z4297 u56 56) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1131,(R (R Z5307 u56 56) u120 120),Z1131,Z1131⟩,⟨Z2202,(R Z6885 u16 16),Z2202,Z2202⟩,(R Z3073 u64 64)⟩,⟨⟨(R u104 Z395 104),Z4734,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u90 (R Z1358 u89 89) 90),Z5768,(R u90 (R Z1358 u89 89) 90),(R u90 (R Z1358 u89 89) 90)⟩,⟨(R u109 Z2323 109),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3359⟩,⟨⟨(R u109 Z657 109),(R Z4915 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u23 Z1580 23),Z5984,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u49 Z2531 49),(R (R Z7452 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3980 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1018,(R Z5166 u78 78),Z1018,Z1018⟩,⟨Z1939,(R Z6524 u89 89),Z1939,Z1939⟩,Z2893⟩,⟨⟨Z289,Z4556,Z289,Z289⟩,⟨(R u23 Z1159 23),Z5401,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u107 Z2229 107),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u45 Z3119 45)⟩,⟨⟨Z470,(R (R (R Z4764 u56 56) u78 78) u120 120),Z470,Z470⟩,⟨(R (R Z1437 u26 26) u27 27),Z5788,(R (R Z1437 u26 26) u27 27),(R (R Z1437 u26 26) u27 27)⟩,⟨(R u45 Z2339 45),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3436⟩,⟨⟨(R Z749 u16 16),Z4949,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1636,Z6084,Z1636,Z1636⟩,⟨(R u113 Z2603 113),Z7647,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4104,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1041,(R (R (R Z5189 u56 56) u78 78) u120 120),Z1041,Z1041⟩,⟨(R Z2021 u40 40),Z6676,(R Z2021 u40 40),(R Z2021 u40 40)⟩,Z2973⟩,⟨⟨Z331,Z4588,Z331,Z331⟩,⟨(R u23 Z1209 23),Z5476,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u43 Z2247 43),(R (R Z7030 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3184 u64 64)⟩,⟨⟨Z512,Z4811,Z512,Z512⟩,⟨Z1458,Z5835,Z1458,Z1458⟩,⟨Z2435,(R Z7355 u16 16),Z2435,Z2435⟩,Z3489⟩,⟨⟨Z823,Z5030,Z823,Z823⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6188,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2662,(R (R Z7790 u64 64) u128 128),Z2662,Z2662⟩,Z3760⟩⟩,⟨⟨⟨Z175,(R (R (R Z4176 u56 56) u78 78) u120 120),Z175,Z175⟩,⟨Z1105,Z5274,Z1105,Z1105⟩,⟨(R (R u104 Z2096 104) u120 120),(R Z6769 u16 16),(R (R u104 Z2096 104) u120 120),(R (R u104 Z2096 104) u120 120)⟩,(R u43 Z3002 43)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4706,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R (R Z1278 u26 26) u27 27),(R (R Z5505 u56 56) u120 120),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u45 Z2299 45),(R Z7173 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z588 u16 16),(R (R Z4890 u56 56) u120 120),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1534,Z5862,Z1534,Z1534⟩,⟨(R u113 Z2512 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3581⟩,⟨⟨(R Z907 u26 26),(R Z5057 u78 78),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1778,Z6300,Z1778,Z1778⟩,(R u113 Z2719 113),Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3847,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z926 90),(R Z5067 u78 78),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1784,Z6336,Z1784,Z1784⟩,Z2754⟩,⟨⟨Z185,Z4195,Z185,Z185⟩,⟨Z1110,(R (R Z5288 u56 56) u120 120),Z1110,Z1110⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u107 Z3028 107)⟩,⟨⟨Z381,(R (R Z4712 u56 56) u120 120),Z381,Z381⟩,⟨(R u90 Z1347 90),Z5756,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u45 Z2309 45),(R Z7183 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3321⟩,⟨⟨Z608,Z4897,Z608,Z608⟩,⟨(R (R Z1544 u26 26) u29 29),(R (R Z5869 u56 56) u120 120),(R (R Z1544 u26 26) u29 29),(R (R Z1544 u26 26) u29 29)⟩,⟨(R u113 Z2518 113),(R Z7393 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1001,(R Z5151 u78 78),Z1001,Z1001⟩,⟨(R u104 Z1882 104),(R Z6450 u89 89),(R u104 Z1882 104),(R u104 Z1882 104)⟩,(R Z2786 u120 120)⟩,⟨⟨(R u65 Z233 65),Z4311,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1142,(R (R Z5323 u56 56) u120 120),Z1142,Z1142⟩,⟨(R u43 Z2212 43),(R Z6918 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3078 u64 64)⟩,⟨⟨Z400,(R (R Z4747 u56 56) u120 120),Z400,Z400⟩,⟨(R u91 (R Z1408 u89 89) 91),(R (R Z5775 u56 56) u120 120),(R u91 (R Z1408 u89 89) 91),(R u91 (R Z1408 u89 89) 91)⟩,⟨(R u109 Z2328 109),(R Z7311 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3395⟩,⟨⟨Z677,(R Z4920 u78 78),Z677,Z677⟩,⟨(R u93 Z1601 93),Z6016,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2552 113),(R (R Z7511 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4033 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1025,(R Z5176 u78 78),Z1025,Z1025⟩,⟨Z1962,Z6560,Z1962,Z1962⟩,Z2946⟩,⟨⟨(R Z298 u78 78),Z4566,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1164 23),(R (R Z5408 u56 56) u120 120),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u107 Z2236 107),(R (R Z6945 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z482 u26 26),Z4774,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u91 Z1445 91),Z5806,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 Z2361 109),(R Z7336 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3454⟩,⟨⟨Z774,Z4961,Z774,Z774⟩,⟨Z1653,Z6112,Z1653,Z1653⟩,⟨(R u113 Z2617 113),(R (R Z7666 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3710⟩⟩,⟨⟨⟨Z158,Z4116,Z158,Z158⟩,⟨(R Z1091 u87 87),Z5205,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2038,(R (R Z6708 u64 64) u128 128),Z2038,Z2038⟩,Z2983⟩,⟨⟨(R Z347 u87 87),(R (R Z4660 u56 56) u120 120),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1238,(R (R Z5490 u56 56) u120 120),Z1238,Z1238⟩,⟨(R u43 Z2252 43),(R Z7053 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u107 Z545 107),(R (R Z4864 u56 56) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1501 93),(R (R Z5848 u56 56) u120 120),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z7363 u16 16),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3498⟩,⟨⟨(R Z829 u78 78),(R (R Z5043 u56 56) u120 120),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1745,(R Z6244 u16 16),Z1745,Z1745⟩,(R Z2676 u120 120),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z960 u27 27),(R Z5078 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u107 Z1828 107),Z6356,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2768⟩,⟨⟨Z189,(R (R Z4237 u56 56) u120 120),Z189,Z189⟩,⟨Z1114,(R (R Z5299 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6824,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨(R u104 Z386 104),(R (R Z4720 u56 56) u120 120),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u90 Z1351 90),Z5761,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u109 Z2313 109),(R Z7293 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3326⟩,⟨⟨Z615,Z4901,Z615,Z615⟩,⟨(R u93 (R u90 Z1550 90) 93),Z5918,(R u93 (R u90 Z1550 90) 93),(R u93 (R u90 Z1550 90) 93)⟩,⟨(R u49 Z2524 49),Z7411,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1005,(R Z5155 u78 78),Z1005,Z1005⟩,⟨Z1913,Z6476,Z1913,Z1913⟩,(R u23 Z2807 23)⟩,⟨⟨Z258,Z4352,Z258,Z258⟩,⟨(R u23 Z1149 23),Z5379,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u43 Z2218 43),(R Z6922 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3102⟩,⟨⟨(R u1 Z420 1),(R Z4751 u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u91 (R Z1412 u89 89) 91),(R (R Z5779 u56 56) u120 120),(R u91 (R Z1412 u89 89) 91),(R u91 (R Z1412 u89 89) 91)⟩,⟨(R u45 Z2332 45),(R (R Z7321 u16 16) u89 89),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3415⟩,⟨⟨(R Z694 u16 16),Z4932,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 (R u91 Z1610 91) 93),(R Z6040 u16 16),(R u93 (R u91 Z1610 91) 93),(R u93 (R u91 Z1610 91) 93)⟩,⟨(R u113 Z2556 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3671⟩⟩,⟨⟨⟨Z87,Z4043,Z87,Z87⟩,⟨Z1030,(R Z5181 u78 78),Z1030,Z1030⟩,⟨Z1968,Z6588,Z1968,Z1968⟩,Z2958⟩,⟨⟨Z309,(R (R Z4574 u56 56) u120 120),Z309,Z309⟩,⟨(R u23 Z1172 23),(R (R Z5413 u56 56) u120 120),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u107 Z2240 107),Z6973,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z489,Z4794,Z489,Z489⟩,⟨(R u91 Z1449 91),Z5816,(R u91 Z1449 91),(R u91 Z1449 91)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3460⟩,⟨⟨Z810,Z5013,Z810,Z810⟩,⟨Z1668,(R Z6128 u89 89),Z1668,Z1668⟩,⟨Z2642,(R (R (R Z7711 u64 64) u89 89) u128 128),Z2642,Z2642⟩,Z3719⟩⟩,⟨⟨⟨Z162,(R Z4130 u78 78),Z162,Z162⟩,⟨Z1098,(R (R Z5218 u56 56) u120 120),Z1098,Z1098⟩,⟨(R u104 Z2080 104),(R Z6732 u16 16),(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R u90 Z2988 90)⟩,⟨⟨(R Z351 u87 87),(R (R Z4679 u56 56) u120 120),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1248 u87 87),Z5498,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u107 Z2272 107),(R Z7065 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4874,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u93 (R Z1514 u89 89) 93),Z5855,(R u93 (R Z1514 u89 89) 93),(R u93 (R Z1514 u89 89) 93)⟩,⟨(R u49 Z2492 49),(R Z7368 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3547⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5047 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1755,(R Z6264 u16 16),Z1755,Z1755⟩,(R u49 Z2682 49),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3863,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z985 u87 87),(R Z5087 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1858 u40 40),(R (R Z6400 u64 64) u128 128),(R Z1858 u40 40),(R Z1858 u40 40)⟩,Z2778⟩,⟨⟨(R u1 Z195 1),Z4241,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1125,(R (R Z5303 u56 56) u120 120),Z1125,Z1125⟩,⟨Z2177,Z6851,Z2177,Z2177⟩,Z3052⟩,⟨⟨(R u104 Z392 104),Z4731,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u90 (R Z1355 u89 89) 90),Z5765,(R u90 (R Z1355 u89 89) 90),(R u90 (R Z1355 u89 89) 90)⟩,⟨(R u109 Z2319 109),(R Z7298 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3351⟩,⟨⟨(R u45 Z622 45),(R Z4906 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u90 Z1558 90),Z5972,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u49 Z2528 49),Z7425,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1009,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1009,Z1009⟩,⟨(R u109 Z1930 109),(R (R Z6492 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R (R Z2837 u87 87) u120 120)⟩,⟨⟨Z267,Z4553,Z267,Z267⟩,⟨(R u23 Z1156 23),Z5388,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u43 Z2224 43),(R Z6928 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u45 Z3108 45)⟩,⟨⟨Z459,(R Z4760 u78 78),Z459,Z459⟩,⟨Z1432,(R (R Z5785 u56 56) u120 120),Z1432,Z1432⟩,⟨(R u45 Z2336 45),(R Z7327 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3432⟩,⟨⟨(R Z746 u16 16),Z4936,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1626,Z6056,Z1626,Z1626⟩,⟨(R u49 Z2579 49),(R Z7633 u89 89),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4084,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1034,(R Z5186 u78 78),Z1034,Z1034⟩,⟨(R Z2017 u40 40),(R (R Z6628 u64 64) u128 128),(R Z2017 u40 40),(R Z2017 u40 40)⟩,(R Z2970 u26 26)⟩,⟨⟨Z318,Z4582,Z318,Z318⟩,⟨(R u23 Z1204 23),Z5467,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u43 Z2244 43),Z7005,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u90 Z501 90),Z4808,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1453 90),(R (R Z5832 u56 56) u120 120),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R (R Z7352 u16 16) u64 64) u89 89) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3465⟩,⟨⟨Z820,Z5020,Z820,Z820⟩,⟨(R Z1677 u128 128),Z6152,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨Z2652,(R (R Z7747 u64 64) u128 128),Z2652,Z2652⟩,Z3756⟩⟩,⟨⟨⟨Z167,(R Z4168 u78 78),Z167,Z167⟩,⟨Z1102,Z5269,Z1102,Z1102⟩,⟨(R u104 Z2088 104),(R Z6766 u16 16),(R u104 Z2088 104),(R u104 Z2088 104)⟩,(R u90 Z2992 90)⟩,⟨⟨Z356,Z4692,Z356,Z356⟩,⟨(R Z1253 u120 120),Z5502,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u107 Z2276 107),(R (R Z7151 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3237⟩,⟨⟨Z579,Z4882,Z579,Z579⟩,⟨(R u93 (R Z1518 u89 89) 93),(R (R Z5859 u56 56) u120 120),(R u93 (R Z1518 u89 89) 93),(R u93 (R Z1518 u89 89) 93)⟩,⟨(R u113 Z2507 113),(R Z7379 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3559⟩,⟨⟨(R Z904 u26 26),(R (R Z5053 u56 56) u120 120),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1772,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1772,Z1772⟩,(R u113 Z2713 113),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z994,(R (R (R Z5098 u56 56) u78 78) u120 120),Z994,Z994⟩,⟨(R Z1863 u40 40),Z6420,(R Z1863 u40 40),(R Z1863 u40 40)⟩,(R Z2782 u120 120)⟩,⟨⟨(R u65 Z226 65),(R (R Z4299 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1133,(R (R Z5308 u56 56) u120 120),Z1133,Z1133⟩,⟨Z2203,Z6889,Z2203,Z2203⟩,(R Z3074 u64 64)⟩,⟨⟨Z396,Z4735,Z396,Z396⟩,⟨(R u90 Z1359 90),(R (R Z5770 u56 56) u120 120),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u109 Z2324 109),(R Z7307 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3375⟩,⟨⟨(R u109 Z659 109),(R Z4916 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u23 Z1581 23),(R Z5988 u89 89),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u49 Z2532 49),Z7457,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4010,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1019,(R (R (R Z5168 u56 56) u78 78) u120 120),Z1019,Z1019⟩,⟨Z1943,(R (R (R Z6532 u64 64) u89 89) u128 128),Z1943,Z1943⟩,(R u49 Z2898 49)⟩,⟨⟨(R Z294 u78 78),Z4557,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1160 23),(R (R Z5404 u56 56) u120 120),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u107 Z2230 107),Z6933,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u109 Z3134 109)⟩,⟨⟨Z472,(R Z4765 u78 78),Z472,Z472⟩,⟨(R u91 (R u90 Z1440 90) 91),(R (R Z5792 u56 56) u120 120),(R u91 (R u90 Z1440 90) 91),(R u91 (R u90 Z1440 90) 91)⟩,⟨(R u109 Z2356 109),(R (R Z7332 u16 16) u89 89),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3437⟩,⟨⟨Z752,Z4950,Z752,Z752⟩,⟨(R (R Z1648 u16 16) u64 64),Z6088,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2604 113),(R (R Z7651 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4105 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1042,(R Z5192 u78 78),Z1042,Z1042⟩,⟨Z2022,Z6680,Z2022,Z2022⟩,(R u90 Z2976 90)⟩,⟨⟨Z333,Z4604,Z333,Z333⟩,⟨Z1212,(R (R Z5477 u56 56) u120 120),Z1212,Z1212⟩,⟨(R u43 Z2248 43),(R (R Z7033 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3202⟩,⟨⟨(R u43 Z519 43),Z4812,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1459,(R (R Z5839 u56 56) u120 120),Z1459,Z1459⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7357 u16 16),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3491⟩,⟨⟨(R Z824 u78 78),(R (R Z5032 u56 56) u120 120),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6220,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2663,(R (R Z7793 u64 64) u128 128),Z2663,Z2663⟩,Z3762⟩⟩,⟨⟨⟨Z178,(R Z4180 u78 78),Z178,Z178⟩,⟨Z1106,Z5275,Z1106,Z1106⟩,⟨(R (R u104 Z2098 104) u120 120),(R Z6774 u16 16),(R (R u104 Z2098 104) u120 120),(R (R u104 Z2098 104) u120 120)⟩,(R u43 Z3005 43)⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4707,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R (R Z1279 u26 26) u29 29),Z5507,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u45 Z2300 45),(R Z7175 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3262 u128 128)⟩,⟨⟨(R Z590 u16 16),Z4892,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1535,(R (R Z5863 u56 56) u120 120),Z1535,Z1535⟩,⟨(R u113 Z2513 113),(R Z7388 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3582⟩,⟨⟨(R Z908 u26 26),(R Z5058 u78 78),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1779,Z6304,Z1779,Z1779⟩,(R u113 Z2720 113),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3848,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 Z927 90),(R (R (R Z5069 u56 56) u78 78) u120 120),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u43 Z1789 43),Z6340,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R Z2756 u56 56)⟩,⟨⟨Z186,Z4229,Z186,Z186⟩,⟨Z1111,Z5289,Z1111,Z1111⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6792 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u107 Z3031 107)⟩,⟨⟨Z382,(R (R Z4714 u56 56) u120 120),Z382,Z382⟩,⟨(R u90 Z1348 90),(R (R Z5757 u56 56) u120 120),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u45 Z2310 45),(R Z7184 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3322⟩,⟨⟨Z612,(R (R Z4898 u56 56) u120 120),Z612,Z612⟩,⟨(R u93 (R u90 Z1546 90) 93),(R (R Z5870 u56 56) u120 120),(R u93 (R u90 Z1546 90) 93),(R u93 (R u90 Z1546 90) 93)⟩,⟨(R u113 Z2521 113),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1002,(R Z5152 u78 78),Z1002,Z1002⟩,⟨Z1887,(R Z6452 u89 89),Z1887,Z1887⟩,Z2787⟩,⟨⟨(R u65 Z239 65),Z4330,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1143,Z5375,Z1143,Z1143⟩,⟨(R u43 Z2213 43),(R Z6919 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3099 u128 128)⟩,⟨⟨Z406,Z4748,Z406,Z406⟩,⟨(R u91 (R Z1409 u89 89) 91),Z5776,(R u91 (R Z1409 u89 89) 91),(R u91 (R Z1409 u89 89) 91)⟩,⟨Z2329,(R Z7318 u16 16),Z2329,Z2329⟩,Z3397⟩,⟨⟨Z688,Z4921,Z688,Z688⟩,⟨(R u93 Z1602 93),Z6020,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2553 113),Z7569,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4034 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1026,(R Z5178 u78 78),Z1026,Z1026⟩,⟨(R Z1964 u40 40),(R (R Z6568 u64 64) u128 128),(R Z1964 u40 40),(R Z1964 u40 40)⟩,Z2949⟩,⟨⟨(R Z299 u78 78),Z4568,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1167 23),Z5410,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u107 Z2237 107),Z6959,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z483 u26 26),(R (R Z4780 u56 56) u120 120),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u91 Z1446 91),(R (R Z5807 u56 56) u120 120),(R u91 Z1446 91),(R u91 Z1446 91)⟩,⟨(R u109 Z2363 109),(R Z7338 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3455⟩,⟨⟨Z776,(R (R Z4962 u56 56) u120 120),Z776,Z776⟩,⟨Z1656,Z6116,Z1656,Z1656⟩,⟨Z2626,(R (R Z7684 u64 64) u128 128),Z2626,Z2626⟩,Z3712⟩⟩,⟨⟨⟨Z159,Z4120,Z159,Z159⟩,⟨Z1095,Z5206,Z1095,Z1095⟩,⟨Z2048,(R (R Z6712 u64 64) u128 128),Z2048,Z2048⟩,Z2984⟩,⟨⟨Z348,Z4676,Z348,Z348⟩,⟨Z1239,Z5491,Z1239,Z1239⟩,⟨(R u107 Z2269 107),(R Z7054 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3209⟩,⟨⟨(R u107 Z547 107),Z4865,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1506 93),(R (R Z5849 u56 56) u120 120),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u104 Z2476 104),(R Z7365 u16 16),(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3506⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5044,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1746,(R Z6248 u16 16),Z1746,Z1746⟩,(R Z2677 u120 120),Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z970 91),(R (R (R Z5084 u56 56) u78 78) u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1837,Z6364,Z1837,Z1837⟩,Z2769⟩,⟨⟨Z190,(R (R Z4238 u56 56) u120 120),Z190,Z190⟩,⟨Z1115,Z5300,Z1115,Z1115⟩,⟨Z2155,(R (R Z6828 u64 64) u128 128),Z2155,Z2155⟩,(R u107 Z3042 107)⟩,⟨⟨Z387,Z4722,Z387,Z387⟩,⟨(R u90 Z1352 90),Z5762,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u109 Z2314 109),(R Z7294 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3327⟩,⟨⟨Z616,Z4903,Z616,Z616⟩,⟨(R u93 (R u90 Z1552 90) 93),Z5956,(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨(R u49 Z2525 49),Z7414,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1006,(R Z5156 u78 78),Z1006,Z1006⟩,⟨(R u109 Z1918 109),Z6480,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2834 u120 120)⟩,⟨⟨Z261,(R (R Z4356 u56 56) u120 120),Z261,Z261⟩,⟨(R u23 Z1151 23),Z5380,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u43 Z2221 43),(R Z6923 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u1 Z423 1),(R Z4753 u78 78),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1413,Z5782,Z1413,Z1413⟩,⟨(R u45 Z2333 45),(R Z7322 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3417⟩,⟨⟨(R Z695 u16 16),(R (R Z4933 u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 (R u91 Z1611 91) 93),Z6044,(R u93 (R u91 Z1611 91) 93),(R u93 (R u91 Z1611 91) 93)⟩,⟨(R u113 Z2557 113),Z7601,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4044,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1031,(R Z5182 u78 78),Z1031,Z1031⟩,⟨(R u104 Z1981 104),Z6592,(R u104 Z1981 104),(R u104 Z1981 104)⟩,Z2960⟩,⟨⟨(R u23 Z310 23),(R (R Z4575 u56 56) u120 120),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1173 23),(R (R Z5414 u56 56) u120 120),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u107 Z2241 107),Z6978,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3158⟩,⟨⟨(R u90 Z495 90),(R (R Z4795 u56 56) u120 120),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1450 90),(R (R Z5819 u56 56) u120 120),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7343 u16 16) u89 89),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3462⟩,⟨⟨Z811,Z5015,Z811,Z811⟩,⟨Z1672,Z6132,Z1672,Z1672⟩,⟨Z2648,Z7734,Z2648,Z2648⟩,Z3724⟩⟩,⟨⟨⟨Z164,(R Z4132 u78 78),Z164,Z164⟩,⟨Z1099,Z5219,Z1099,Z1099⟩,⟨(R u104 Z2082 104),(R Z6748 u16 16),(R u104 Z2082 104),(R u104 Z2082 104)⟩,Z2989⟩,⟨⟨(R Z352 u87 87),(R (R Z4680 u56 56) u120 120),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R Z5499 u56 56) u120 120),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u107 Z2273 107),Z7115,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R (R Z4879 u56 56) u120 120),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u93 (R Z1515 u89 89) 93),Z5856,(R u93 (R Z1515 u89 89) 93),(R u93 (R Z1515 u89 89) 93)⟩,⟨(R u49 Z2496 49),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3548⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5050,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1756,(R Z6276 u16 16),Z1756,Z1756⟩,(R u49 Z2687 49),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,(R Z5093 u78 78),Z989,Z989⟩,⟨(R Z1859 u40 40),Z6404,(R Z1859 u40 40),(R Z1859 u40 40)⟩,Z2779⟩,⟨⟨(R u1 Z201 1),Z4243,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1127,Z5305,Z1127,Z1127⟩,⟨Z2178,Z6852,Z2178,Z2178⟩,Z3056⟩,⟨⟨Z393,Z4732,Z393,Z393⟩,⟨(R u90 (R Z1356 u89 89) 90),Z5766,(R u90 (R Z1356 u89 89) 90),(R u90 (R Z1356 u89 89) 90)⟩,⟨(R u109 Z2320 109),(R Z7303 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3352⟩,⟨⟨(R u45 Z631 45),(R Z4911 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u90 Z1563 90),Z5976,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u49 Z2529 49),Z7430,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1016,(R Z5163 u78 78),Z1016,Z1016⟩,⟨(R u109 Z1931 109),(R Z6496 u89 89),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R (R Z2838 u87 87) u120 120)⟩,⟨⟨Z268,Z4554,Z268,Z268⟩,⟨(R u23 Z1157 23),(R (R Z5393 u56 56) u120 120),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u43 Z2225 43),(R Z6929 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u45 Z3113 45)⟩,⟨⟨Z460,(R Z4761 u78 78),Z460,Z460⟩,⟨Z1433,Z5786,Z1433,Z1433⟩,⟨(R u45 Z2337 45),(R Z7328 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3433⟩,⟨⟨(R Z747 u16 16),Z4943,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1627,Z6064,Z1627,Z1627⟩,⟨(R u49 Z2588 49),(R (R (R Z7642 u64 64) u89 89) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4092,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1036,(R (R (R Z5187 u56 56) u78 78) u120 120),Z1036,Z1036⟩,⟨(R Z2018 u40 40),Z6640,(R Z2018 u40 40),(R Z2018 u40 40)⟩,(R Z2971 u26 26)⟩,⟨⟨(R u23 Z320 23),Z4584,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1206 23),Z5468,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u43 Z2245 43),(R (R Z7008 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u90 Z505 90),(R (R Z4809 u56 56) u120 120),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1454 90),(R (R Z5833 u56 56) u120 120),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7353 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3467⟩,⟨⟨Z821,Z5024,Z821,Z821⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6160,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2653 u56 56),(R (R Z7765 u64 64) u128 128),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3758⟩⟩,⟨⟨⟨Z172,(R Z4172 u78 78),Z172,Z172⟩,⟨Z1103,Z5271,Z1103,Z1103⟩,⟨(R u104 Z2090 104),(R Z6767 u16 16),(R u104 Z2090 104),(R u104 Z2090 104)⟩,Z2993⟩,⟨⟨Z359,(R (R Z4696 u56 56) u120 120),Z359,Z359⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R Z5503 u56 56) u120 120),(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨(R u107 Z2277 107),(R (R Z7171 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z586 u16 16),(R (R Z4885 u56 56) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1519,Z5860,Z1519,Z1519⟩,⟨(R u113 Z2509 113),(R Z7380 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3560⟩,⟨⟨(R Z905 u26 26),Z5054,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1774,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1774,Z1774⟩,(R u113 Z2714 113),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z997,(R Z5101 u78 78),Z997,Z997⟩,⟨(R u104 Z1875 104),Z6432,(R u104 Z1875 104),(R u104 Z1875 104)⟩,(R Z2783 u120 120)⟩,⟨⟨(R u65 Z227 65),Z4305,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1134,(R (R Z5309 u56 56) u120 120),Z1134,Z1134⟩,⟨Z2204,(R (R Z6900 u64 64) u128 128),Z2204,Z2204⟩,(R Z3075 u64 64)⟩,⟨⟨(R u104 Z397 104),Z4736,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u91 Z1391 91),Z5771,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u109 Z2325 109),(R Z7308 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3378⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4917 u56 56) u78 78) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1582,Z5992,Z1582,Z1582⟩,⟨(R u113 Z2549 113),(R (R Z7460 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4012,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1020,(R Z5169 u78 78),Z1020,Z1020⟩,⟨Z1949,Z6536,Z1949,Z1949⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z295 u78 78),Z4558,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1161 23),Z5405,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u107 Z2232 107),Z6934,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u109 Z3137 109)⟩,⟨⟨Z474,(R Z4766 u78 78),Z474,Z474⟩,⟨(R u91 (R u90 Z1441 90) 91),(R (R Z5798 u56 56) u120 120),(R u91 (R u90 Z1441 90) 91),(R u91 (R u90 Z1441 90) 91)⟩,⟨(R u109 Z2357 109),(R Z7333 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3439⟩,⟨⟨Z758,Z4951,Z758,Z758⟩,⟨(R (R Z1649 u16 16) u64 64),Z6092,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2605 113),Z7655,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4106 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1076 93),Z5198,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z2026 104),(R (R Z6688 u64 64) u128 128),(R u104 Z2026 104),(R u104 Z2026 104)⟩,Z2978⟩,⟨⟨Z335,(R (R Z4608 u56 56) u120 120),Z335,Z335⟩,⟨Z1215,Z5483,Z1215,Z1215⟩,⟨(R u43 Z2249 43),(R (R Z7035 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u43 Z525 43),Z4859,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u93 Z1494 93),Z5841,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7358 u16 16),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3493⟩,⟨⟨(R Z825 u78 78),Z5033,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6232 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2669,(R (R Z7829 u64 64) u128 128),Z2669,Z2669⟩,Z3763⟩⟩,⟨⟨⟨Z181,(R Z4185 u78 78),Z181,Z181⟩,⟨Z1107,(R (R Z5281 u56 56) u120 120),Z1107,Z1107⟩,⟨(R (R u104 Z2099 104) u120 120),(R Z6775 u16 16),(R (R u104 Z2099 104) u120 120),(R (R u104 Z2099 104) u120 120)⟩,(R u43 Z3007 43)⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4708,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u90 Z1344 90),Z5508,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u45 Z2301 45),(R Z7176 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3263⟩,⟨⟨(R Z591 u16 16),Z4893,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1539,(R (R Z5864 u56 56) u120 120),Z1539,Z1539⟩,⟨(R u113 Z2515 113),(R Z7389 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3598⟩,⟨⟨(R u90 Z920 90),(R Z5063 u78 78),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1780,Z6312,Z1780,Z1780⟩,(R u113 Z2726 113),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3849,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z932,(R Z5071 u78 78),Z932,Z932⟩,⟨(R u107 Z1815 107),(R (R Z6348 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R Z2757 u56 56)⟩,⟨⟨Z187,Z4231,Z187,Z187⟩,⟨Z1112,(R (R Z5294 u56 56) u120 120),Z1112,Z1112⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6819,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u104 Z383 104),(R (R Z4716 u56 56) u120 120),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u90 Z1349 90),Z5758,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u45 Z2311 45),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3324⟩,⟨⟨Z613,(R (R Z4899 u56 56) u120 120),Z613,Z613⟩,⟨(R u93 Z1547 93),(R (R Z5871 u56 56) u120 120),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨Z2522,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2522,Z2522⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1003,(R (R (R Z5153 u56 56) u78 78) u120 120),Z1003,Z1003⟩,⟨Z1890,Z6456,Z1890,Z1890⟩,(R u23 Z2802 23)⟩,⟨⟨Z244,Z4332,Z244,Z244⟩,⟨Z1146,Z5377,Z1146,Z1146⟩,⟨(R u43 Z2214 43),(R Z6920 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u1 Z408 1),Z4749,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 (R Z1410 u89 89) 91),Z5777,(R u91 (R Z1410 u89 89) 91),(R u91 (R Z1410 u89 89) 91)⟩,⟨(R u45 Z2330 45),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3399⟩,⟨⟨(R Z692 u16 16),Z4922,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u91 Z1604 91),(R (R Z6028 u64 64) u128 128),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u113 Z2554 113),Z7574,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4035 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1027,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1027,Z1027⟩,⟨(R Z1965 u40 40),Z6576,(R Z1965 u40 40),(R Z1965 u40 40)⟩,Z2952⟩,⟨⟨Z300,Z4572,Z300,Z300⟩,⟨(R u23 Z1168 23),Z5411,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u107 Z2238 107),Z6962,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z484 u26 26),Z4781,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u91 Z1447 91),(R (R Z5812 u56 56) u120 120),(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨Z2382,(R Z7339 u16 16),Z2382,Z2382⟩,Z3456⟩,⟨⟨Z808,Z4965,Z808,Z808⟩,⟨Z1659,Z6120,Z1659,Z1659⟩,⟨Z2628,(R (R Z7686 u64 64) u128 128),Z2628,Z2628⟩,Z3713⟩⟩,⟨⟨⟨Z160,(R Z4124 u78 78),Z160,Z160⟩,⟨Z1096,Z5207,Z1096,Z1096⟩,⟨(R u104 Z2077 104),(R Z6715 u16 16),(R u104 Z2077 104),(R u104 Z2077 104)⟩,(R u90 Z2985 90)⟩,⟨⟨(R Z349 u87 87),(R (R Z4677 u56 56) u120 120),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1241,Z5494,Z1241,Z1241⟩,⟨(R u107 Z2270 107),(R Z7055 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4866,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u93 Z1507 93),Z5850,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R Z2484 u128 128),(R Z7366 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3540⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5045,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1751,(R Z6256 u16 16),Z1751,Z1751⟩,(R Z2679 u120 120),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z971 91),(R Z5085 u78 78),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1847,Z6368,Z1847,Z1847⟩,Z2770⟩,⟨⟨Z192,(R (R Z4239 u56 56) u120 120),Z192,Z192⟩,⟨Z1122,Z5301,Z1122,Z1122⟩,⟨Z2175,Z6839,Z2175,Z2175⟩,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨(R u104 Z388 104),Z4724,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R u90 Z1353 90),Z5763,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 Z2316 109),(R Z7295 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3328⟩,⟨⟨Z617,(R Z4904 u78 78),Z617,Z617⟩,⟨(R u93 Z1554 93),Z5960,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u49 Z2526 49),Z7419,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1007,(R Z5157 u78 78),Z1007,Z1007⟩,⟨(R u109 Z1924 109),Z6484,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R (R Z2835 u87 87) u120 120)⟩,⟨⟨Z262,Z4366,Z262,Z262⟩,⟨(R u23 Z1154 23),Z5381,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u43 Z2222 43),(R Z6924 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u65 Z437 65),(R Z4758 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1430,(R (R Z5783 u56 56) u120 120),Z1430,Z1430⟩,⟨(R u45 Z2334 45),(R Z7323 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3418⟩,⟨⟨(R Z697 u16 16),Z4934,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u93 Z1614 93),Z6048,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2558 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4048,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1032,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1032,Z1032⟩,⟨(R u104 Z1982 104),(R (R Z6600 u64 64) u128 128),(R u104 Z1982 104),(R u104 Z1982 104)⟩,Z2963⟩,⟨⟨(R u23 Z314 23),(R (R Z4576 u56 56) u120 120),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1201,Z5417,Z1201,Z1201⟩,⟨Z2242,(R (R Z6981 u64 64) u128 128),Z2242,Z2242⟩,Z3176⟩,⟨⟨(R u90 Z499 90),Z4797,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1451 90),(R (R Z5824 u56 56) u120 120),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7348 u16 16) u89 89),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3463⟩,⟨⟨Z812,Z5016,Z812,Z812⟩,⟨(R Z1673 u128 128),Z6136,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R Z2649 u56 56),Z7736,(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3733⟩⟩,⟨⟨⟨Z165,(R Z4152 u78 78),Z165,Z165⟩,⟨Z1100,Z5221,Z1100,Z1100⟩,⟨(R u104 Z2084 104),(R Z6764 u16 16),(R u104 Z2084 104),(R u104 Z2084 104)⟩,(R u90 Z2990 90)⟩,⟨⟨Z353,Z4683,Z353,Z353⟩,⟨(R (R Z1251 u87 87) u120 120),Z5500,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u107 Z2274 107),(R (R Z7136 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4880,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u93 Z1516 93),(R (R Z5857 u56 56) u120 120),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3553⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5051 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1768,(R Z6280 u16 16),Z1768,Z1768⟩,(R u113 Z2708 113),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z990,(R Z5095 u78 78),Z990,Z990⟩,⟨Z1861,Z6412,Z1861,Z1861⟩,Z2780⟩,⟨⟨(R u65 Z221 65),Z4296,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1128,Z5306,Z1128,Z1128⟩,⟨Z2201,(R (R Z6855 u64 64) u128 128),Z2201,Z2201⟩,Z3067⟩,⟨⟨(R u104 Z394 104),(R Z4733 u78 78),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u90 (R Z1357 u89 89) 90),Z5767,(R u90 (R Z1357 u89 89) 90),(R u90 (R Z1357 u89 89) 90)⟩,⟨(R u109 Z2321 109),(R Z7305 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3357⟩,⟨⟨(R u45 Z633 45),(R Z4913 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1572,Z5980,Z1572,Z1572⟩,⟨(R u49 Z2530 49),(R (R Z7433 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3976,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1017,(R Z5164 u78 78),Z1017,Z1017⟩,⟨(R u109 Z1936 109),(R Z6516 u89 89),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R Z2839 u87 87)⟩,⟨⟨Z270,Z4555,Z270,Z270⟩,⟨(R u23 Z1158 23),(R (R Z5399 u56 56) u120 120),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u107 Z2227 107),(R Z6930 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u45 Z3117 45)⟩,⟨⟨Z466,(R Z4763 u78 78),Z466,Z466⟩,⟨(R (R Z1434 u26 26) u27 27),Z5787,(R (R Z1434 u26 26) u27 27),(R (R Z1434 u26 26) u27 27)⟩,⟨(R u45 Z2338 45),(R Z7330 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3434⟩,⟨⟨(R Z748 u16 16),(R (R Z4948 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1630,Z6068,Z1630,Z1630⟩,⟨(R u113 Z2602 113),Z7643,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4100,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1039,(R (R (R Z5188 u56 56) u78 78) u120 120),Z1039,Z1039⟩,⟨(R Z2020 u40 40),(R (R Z6650 u64 64) u128 128),(R Z2020 u40 40),(R Z2020 u40 40)⟩,(R Z2972 u26 26)⟩,⟨⟨Z328,Z4586,Z328,Z328⟩,⟨(R u23 Z1207 23),(R (R Z5469 u56 56) u120 120),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u43 Z2246 43),(R (R Z7015 u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z507 u78 78),Z4810,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u90 Z1455 90),(R (R Z5834 u56 56) u120 120),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7354 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3488⟩,⟨⟨Z822,(R (R Z5025 u56 56) u120 120),Z822,Z822⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z6168 u64 64) u128 128),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2654 u56 56),(R (R Z7775 u64 64) u128 128),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3759⟩⟩,⟨⟨⟨Z173,(R (R (R Z4174 u56 56) u78 78) u120 120),Z173,Z173⟩,⟨Z1104,(R (R Z5273 u56 56) u120 120),Z1104,Z1104⟩,⟨(R u104 Z2093 104),(R (R Z6768 u16 16) u89 89),(R u104 Z2093 104),(R u104 Z2093 104)⟩,Z2999⟩,⟨⟨(R Z374 u16 16),Z4704,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R Z5504 u56 56) u120 120),(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨(R u107 Z2278 107),(R (R Z7172 u64 64) u128 128),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z587 u16 16),Z4888,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1533,Z5861,Z1533,Z1533⟩,⟨(R u113 Z2511 113),(R Z7381 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3561⟩,⟨⟨Z906,Z5056,Z906,Z906⟩,⟨Z1775,Z6296,Z1775,Z1775⟩,(R u113 Z2718 113),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z998,(R Z5148 u78 78),Z998,Z998⟩,⟨(R u104 Z1876 104),Z6440,(R u104 Z1876 104),(R u104 Z1876 104)⟩,(R Z2784 u120 120)⟩,⟨⟨(R u65 Z231 65),Z4307,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1136,Z5310,Z1136,Z1136⟩,⟨Z2205,(R Z6901 u16 16),Z2205,Z2205⟩,Z3076⟩,⟨⟨(R u104 Z398 104),Z4743,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u91 Z1404 91),Z5772,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u109 Z2326 109),(R (R Z7309 u16 16) u89 89),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3392⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4918 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u23 Z1592 23),Z5996,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2550 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4030,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1021,(R Z5170 u78 78),Z1021,Z1021⟩,⟨Z1950,Z6552,Z1950,Z1950⟩,(R u49 Z2911 49)⟩,⟨⟨Z296,Z4559,Z296,Z296⟩,⟨(R u23 Z1162 23),Z5406,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u107 Z2233 107),Z6937,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u109 Z3139 109)⟩,⟨⟨Z477,(R Z4767 u78 78),Z477,Z477⟩,⟨(R u91 (R u90 Z1442 90) 91),Z5802,(R u91 (R u90 Z1442 90) 91),(R u91 (R u90 Z1442 90) 91)⟩,⟨(R u109 Z2358 109),(R Z7334 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3451⟩,⟨⟨Z772,Z4956,Z772,Z772⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z6100 u64 64) u128 128),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2614 113),Z7656,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3707⟩⟩,⟨⟨⟨Z139,(R (R Z4107 u56 56) u120 120),Z139,Z139⟩,⟨(R u93 Z1077 93),Z5201,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z2029 104),Z6696,(R u104 Z2029 104),(R u104 Z2029 104)⟩,(R u90 Z2979 90)⟩,⟨⟨Z341,Z4632,Z341,Z341⟩,⟨Z1218,(R (R Z5484 u56 56) u120 120),Z1218,Z1218⟩,⟨(R u43 Z2250 43),(R (R Z7036 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u43 Z530 43),Z4860,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u93 Z1496 93),(R (R Z5843 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7360 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3495⟩,⟨⟨(R Z826 u78 78),(R (R Z5038 u56 56) u120 120),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1731,(R Z6236 u16 16),Z1731,Z1731⟩,⟨Z2674,(R (R Z7851 u64 64) u128 128),Z2674,Z2674⟩,Z3764⟩⟩,⟨⟨⟨Z182,(R Z4188 u78 78),Z182,Z182⟩,⟨Z1108,Z5282,Z1108,Z1108⟩,⟨(R (R u104 Z2100 104) u120 120),(R Z6776 u16 16),(R (R u104 Z2100 104) u120 120),(R (R u104 Z2100 104) u120 120)⟩,(R u43 Z3011 43)⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z4709 u56 56) u120 120),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u90 Z1345 90),Z5753,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u45 Z2307 45),(R Z7179 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3317⟩,⟨⟨Z592,(R (R Z4894 u56 56) u120 120),Z592,Z592⟩,⟨(R (R Z1540 u26 26) u29 29),(R (R Z5865 u56 56) u120 120),(R (R Z1540 u26 26) u29 29),(R (R Z1540 u26 26) u29 29)⟩,⟨(R u113 Z2516 113),(R Z7390 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3599⟩,⟨⟨(R u90 Z923 90),(R Z5065 u78 78),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1781,Z6316,Z1781,Z1781⟩,Z2731,Z3842⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24459 ok24459)
