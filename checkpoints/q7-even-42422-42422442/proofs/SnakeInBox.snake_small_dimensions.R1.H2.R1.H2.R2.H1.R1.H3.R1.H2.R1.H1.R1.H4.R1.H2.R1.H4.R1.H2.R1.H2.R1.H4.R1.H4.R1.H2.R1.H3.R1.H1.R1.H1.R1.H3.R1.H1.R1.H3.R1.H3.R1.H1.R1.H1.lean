import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s23342 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 109962102112284) (lf 90117) (lf 90117)) (node (lf 33538124898317) (lf 954849988058808350) (lf 33538124898317) (lf 33538124898317)) (node (lf 9003002018649834406084) (lf 950367285460631602) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 68727329415221)) (node (node (lf 80396297311661228071944203) (lf 92361661317136) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 62125695639569) (lf 9372062976718496792620) (lf 62125695639569) (lf 62125695639569)) (node (lf 1810525) (lf 8707628891700623392780) (lf 1810525) (lf 1810525)) (lf 14020088513050138345532)) (node (node (lf 116558232961156) (lf 1008918473160097808) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362592287) (lf 13825065024) (lf 4362592287) (lf 4362592287)) (node (lf 16443547845) (lf 855774099891798052) (lf 16443547845) (lf 16443547845)) (lf 3227941)) (node (node (lf 1351717) (lf 116553870213148) (lf 1351717) (lf 1351717)) (node (lf 15772278987) (lf 9150503904843137646664) (lf 15772278987) (lf 15772278987)) (node (lf 132507057873069) (lf 103365502009386) (lf 132507057873069) (lf 132507057873069)) (lf 3473761))) (node (node (node (lf 7158066364012550996100) (lf 13087604776) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059301) (lf 9371900839435329765406) (lf 103915460059301) (lf 103915460059301)) (node (lf 1777863) (lf 6936642379230459625480) (lf 1777863) (lf 1777863)) (lf 139104664461525)) (node (node (lf 42333143932933) (lf 86865713807376) (lf 42333143932933) (lf 42333143932933)) (node (lf 33538661834789) (lf 116553870213172) (lf 33538661834789) (lf 33538661834789)) (node (lf 16980353229) (lf 10738581518) (lf 16980353229) (lf 16980353229)) (lf 14093884496544365527102)) (node (node (lf 819742003734659206) (lf 918821190502694940) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1441187619047702576) (lf 131955086458956) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 66528037642343) (lf 846773497706807344) (lf 66528037642343) (lf 66528037642343)) (lf 3506487)) (node (node (lf 1035920284480454790) (lf 1135019264605519900) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15906480269) (lf 9298113889528636407886) (lf 15906480269) (lf 15906480269)) (node (lf 9298240007367613317292) (lf 127555160834096) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3375473))) (node (node (node (lf 11074117765) (lf 13691805772) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 139649252048936) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 991321) (lf 6936768480020026228744) (lf 991321) (lf 991321)) (lf 17114800375)) (node (node (lf 5301854223) (lf 1144008871808172048) (lf 5301854223) (lf 5301854223)) (node (lf 11437512784544503480342) (lf 1080980466318344244) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101272225) (lf 855771900063236116) (lf 15101272225) (lf 15101272225)) (lf 3514795)) (node (node (lf 10478164998020038606868) (lf 918828887084204060) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 117111478853765) (lf 139653010145376) (lf 117111478853765) (lf 117111478853765)) (node (lf 136905372803273) (lf 16375873652) (lf 136905372803273) (lf 136905372803273)) (lf 3375433)) (node (node (lf 92919941079177) (lf 756691602306826270) (lf 92919941079177) (lf 92919941079177)) (node (lf 113813078204559) (lf 950340894765252622) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773452495) (lf 130855037943876) (lf 140203773452495) (lf 140203773452495)) (lf 3187075))) (node (node (node (lf 1122313) (lf 16912449571) (lf 1122313) (lf 1122313)) (node (lf 7449403407) (lf 116559775957036) (lf 7449403407) (lf 7449403407)) (node (lf 614427) (lf 738678309214519308) (lf 614427) (lf 614427)) (lf 16712114393)) (node (node (lf 3422773267) (lf 13825064976) (lf 3422773267) (lf 3422773267)) (node (lf 1548349) (lf 918834384642506806) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 9002812830075578630164) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424537)) (node (node (lf 8191210140627843072142) (lf 1008906378532012060) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729259970569) (lf 1144026463994478656) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 9002857874867945439268) (lf 16040943787) (lf 16040943787)) (lf 3375445)) (node (node (lf 3020251147) (lf 1144001175226843166) (lf 3020251147) (lf 3020251147)) (node (lf 131956429406408) (lf 1728672) (lf 131956429406408) (lf 131956429406408)) (lf 132507192107241) (lf 13086457872)))) (node (node (node (node (lf 1204357) (lf 116559171977244) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 1134993975837982750) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002017000365523092) (lf 14161510460) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 66528306045013)) (node (node (lf 13624254603) (lf 229392) (lf 13624254603) (lf 13624254603)) (node (lf 131953275011240) (lf 524340) (lf 131953275011240) (lf 131953275011240)) (node (lf 6510321693) (lf 96766418878476) (lf 6510321693) (lf 6510321693)) (lf 139104664527037)) (node (node (lf 14228299908) (lf 1135030259721961488) (lf 14228299908) (lf 14228299908)) (node (lf 8523341879) (lf 16643981376) (lf 8523341879) (lf 8523341879)) (node (lf 7047274535) (lf 765703206855852070) (lf 7047274535) (lf 7047274535)) (lf 3162411)) (node (node (lf 95119098552453) (lf 138546787123228) (lf 95119098552453) (lf 95119098552453)) (node (lf 42336231399437) (lf 9371873840927309676616) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091621) (lf 129753781469226) (lf 139104396091621) (lf 139104396091621)) (lf 3162467))) (node (node (node (lf 2483101701) (lf 426019) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125901) (lf 9372026940224896368670) (lf 130303739125901) (lf 130303739125901)) (node (lf 2023623) (lf 81372987424776) (lf 2023623) (lf 2023623)) (lf 1135041812513980628)) (node (node (lf 81000834017453136398098442) (lf 1080950779503951888) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 64324987412517) (lf 138546787123252) (lf 64324987412517) (lf 64324987412517)) (node (lf 778271) (lf 6936768483318561112078) (lf 778271) (lf 778271)) (lf 140204578824383)) (node (node (lf 153937533648904) (lf 1080950779503951900) (lf 153937533648904) (lf 153937533648904)) (node (lf 581699) (lf 116562057658446) (lf 581699) (lf 581699)) (node (lf 66528037642281) (lf 11812470832) (lf 66528037642281) (lf 66528037642281)) (lf 3440961)) (node (node (lf 26940786663461) (lf 1135020364117164060) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707854107422429315212) (lf 9150593983432754987092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211023) (lf 9002857882564526833714) (lf 7584211023) (lf 7584211023)) (lf 3482023))) (node (node (node (lf 13221798021) (lf 14227767363) (lf 13221798021) (lf 13221798021)) (node (lf 3288686607) (lf 1134999473396121640) (lf 3288686607) (lf 3288686607)) (node (lf 15101272265) (lf 103363220307976) (lf 15101272265) (lf 15101272265)) (lf 16577880247)) (node (node (lf 113260302033034) (lf 112155286732816) (lf 113260302033034) (lf 113260302033034)) (node (lf 12819292327) (lf 1117024657037197364) (lf 12819292327) (lf 12819292327)) (node (lf 1892581) (lf 9002749779680795328532) (lf 1892581) (lf 1892581)) (lf 3391755)) (node (node (lf 10551960965571011592206) (lf 1135001672419213340) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670170696942895236) (lf 138555109113976) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8855486620552901755048) (lf 6494019616045590200356) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3490121)) (node (node (lf 11342766217) (lf 94568603549726) (lf 11342766217) (lf 11342766217)) (node (lf 15101190349) (lf 950356288330924052) (lf 15101190349) (lf 15101190349)) (lf 1144046262788374734) (lf 3416479))) (node (node (node (lf 2751602697) (lf 17047249022) (lf 2751602697) (lf 2751602697)) (node (lf 3288702993) (lf 138550008840236) (lf 3288702993) (lf 3288702993)) (node (lf 1810643) (lf 882793497290637324) (lf 1810643) (lf 1810643)) (lf 8523849851)) (node (node (lf 12013707411) (lf 16643981328) (lf 12013707411) (lf 12013707411)) (node (lf 35738221912093) (lf 1144014369366474806) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852630117) (lf 9002857866071852417044) (lf 7852630117) (lf 7852630117)) (lf 3375389)) (node (node (lf 15033704606) (lf 13422362652) (lf 15033704606) (lf 15033704606)) (node (lf 12101532535098123534344) (lf 1008922871206674496) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 62129722712141) (lf 129753378816036) (lf 62129722712141) (lf 62129722712141)) (lf 3490133)) (node (node (lf 128654404575394) (lf 8264961087021922041886) (lf 128654404575394) (lf 128654404575394)) (node (lf 679955) (lf 950362886474530852) (lf 679955) (lf 679955)) (lf 16175194289) (lf 1597456)))) (node (node (node (node (lf 1204359) (lf 13087522846) (lf 1204359) (lf 1204359)) (node (lf 59926672416781) (lf 9298059819944828796958) (lf 59926672416781) (lf 59926672416781)) (node (lf 680007) (lf 16376291444) (lf 680007) (lf 680007)) (lf 112434676557187077582389300)) (node (node (lf 13624500363) (lf 113254932381712) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 14227767348) (lf 1466419) (lf 1466419)) (node (lf 8389369933) (lf 104463000387596) (lf 8389369933) (lf 8389369933)) (lf 1139548161054703804)) (node (node (lf 188423) (lf 1144046255204073488) (lf 188423) (lf 188423)) (node (lf 12819284126) (lf 116561655005256) (lf 12819284126) (lf 12819284126)) (node (lf 15638257863) (lf 801734202898137130) (lf 15638257863) (lf 15638257863)) (lf 3326259)) (node (node (lf 8412490009117514285188) (lf 954873077803057180) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12249124504285601153036) (lf 9298276015816687157320) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104127590605) (lf 7010609521500759752752) (lf 139104127590605) (lf 139104127590605)) (lf 3178857))) (node (node (node (lf 2483200005) (lf 12215148598) (lf 2483200005) (lf 2483200005)) (node (lf 130304812916909) (lf 11274715176) (lf 130304812916909) (lf 130304812916909)) (node (lf 5973385289) (lf 792721504474628104) (lf 5973385289) (lf 5973385289)) (lf 8523817079)) (node (node (lf 112159649513604) (lf 92363272028176) (lf 112159649513604) (lf 112159649513604)) (node (lf 64325524299797) (lf 1117002666804314164) (lf 64325524299797) (lf 64325524299797)) (node (lf 1826975) (lf 7010609502809062080526) (lf 1826975) (lf 1826975)) (lf 1148555359906676926)) (node (node (lf 1946378259) (lf 11274616860) (lf 1946378259) (lf 1946378259)) (node (lf 1613893) (lf 139651802185806) (lf 1613893) (lf 1613893)) (node (lf 108807751456828358694338600) (lf 1098981673909780540) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3547567)) (node (node (lf 57727649128487) (lf 1135023662652096540) (lf 57727649128487) (lf 57727649128487)) (node (lf 12322920488879339945998) (lf 9298276037806919712880) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8523735143) (lf 8707746011679214305340) (lf 8523735143) (lf 8523735143)) (lf 3252619))) (node (node (node (lf 9597689991) (lf 15033983072) (lf 9597689991) (lf 9597689991)) (node (lf 4228259855) (lf 11543150636) (lf 4228259855) (lf 4228259855)) (node (lf 761931) (lf 129751499767816) (lf 761931) (lf 761931)) (lf 2039929)) (node (node (lf 26939175854089) (lf 136347495333904) (lf 26939175854089) (lf 26939175854089)) (node (lf 16577388711) (lf 112162400469046) (lf 16577388711) (lf 16577388711)) (node (lf 1876131) (lf 91269397528596) (lf 1876131) (lf 1876131)) (lf 3408145)) (node (node (lf 88521357615247) (lf 4295393308) (lf 88521357615247) (lf 88521357615247)) (node (lf 98531217785703672605851654) (lf 927851479636181056) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742763) (lf 6936768495413189017636) (lf 7315742763) (lf 7315742763)) (lf 3457357)) (node (node (lf 11342749833) (lf 10603626526) (lf 11342749833) (lf 11342749833)) (node (lf 16175079631) (lf 1062965520469164052) (lf 16175079631) (lf 16175079631)) (lf 62129856946281) (lf 3539325))) (node (node (node (lf 92368171745412) (lf 123151745286179) (lf 92368171745412) (lf 92368171745412)) (node (lf 4362477585) (lf 7600977387255553949740) (lf 4362477585) (lf 4362477585)) (node (lf 1827019) (lf 6272631652368769122316) (lf 1827019) (lf 1827019)) (lf 16980599027)) (node (node (lf 1946329107) (lf 112155286831120) (lf 1946329107) (lf 1946329107)) (node (lf 1548460) (lf 9371864823832450269238) (lf 1548460) (lf 1548460)) (node (lf 6778560549) (lf 127553281785876) (lf 6778560549) (lf 6778560549)) (lf 3490077)) (node (node (lf 303139) (lf 15033171996) (lf 303139) (lf 303139)) (node (lf 13490512009) (lf 1144030862041055296) (lf 13490512009) (lf 13490512009)) (node (lf 68726792429645) (lf 8560081975002093977638) (lf 68726792429645) (lf 68726792429645)) (lf 3490135)) (node (node (lf 1417261) (lf 116558836432926) (lf 1417261) (lf 1417261)) (node (lf 1728659) (lf 950357389721616432) (lf 1728659) (lf 1728659)) (lf 1085498367919587504) (lf 107212987154460)))) (node (node (node (node (lf 1335435) (lf 1008893184392323102) (lf 1335435) (lf 1335435)) (node (lf 59927477723149) (lf 7822347315643144585246) (lf 59927477723149) (lf 59927477723149)) (node (lf 974871) (lf 78074452492296) (lf 974871) (lf 974871)) (lf 139104664576213)) (node (node (lf 15944059559941) (lf 139646432673808) (lf 15944059559941) (lf 15944059559941)) (node (lf 100067571941522) (lf 16912449588) (lf 100067571941522) (lf 100067571941522)) (node (lf 15101305037) (lf 738678309348737038) (lf 15101305037) (lf 15101305037)) (lf 1139544861982818492)) (node (node (lf 12282159251) (lf 819741997224149020) (lf 12282159251) (lf 12282159251)) (node (lf 139650796011678) (lf 139651399532616) (lf 139650796011678) (lf 139650796011678)) (node (lf 16040911015) (lf 1044928582776586282) (lf 16040911015) (lf 16040911015)) (lf 3522869)) (node (node (lf 6912663591) (lf 1144024264971190300) (lf 6912663591) (lf 6912663591)) (node (lf 130305886871749) (lf 9150666036628746534988) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368016167116) (lf 8781496952580097933360) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3178861))) (node (node (node (lf 10000343173) (lf 1335360) (lf 10000343173) (lf 10000343173)) (node (lf 6936768500368374268044) (lf 11274813480) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8120967257) (lf 8560027915313891016712) (lf 8120967257) (lf 8120967257)) (lf 8523800679)) (node (node (lf 1171471) (lf 927836086473162768) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 954876376337989684) (lf 1499191) (lf 1499191)) (node (lf 1585320401457348696) (lf 129751902421006) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227907)) (node (node (lf 86871821664394) (lf 1080956277062172700) (lf 86871821664394) (lf 86871821664394)) (node (lf 97926681115941660810297348) (lf 138552693194836) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835915945) (lf 13154648132) (lf 136904835915945) (lf 136904835915945)) (lf 3293509)) (node (node (lf 57727112224777) (lf 1144037459110920220) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714439) (lf 950357387305697292) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735783) (lf 130854501072956) (lf 140203907735783) (lf 140203907735783)) (lf 3449251))) (node (node (node (lf 11208351879) (lf 16643981347) (lf 11208351879) (lf 11208351879)) (node (lf 7449436199) (lf 11543248940) (lf 7449436199) (lf 7449436199)) (node (lf 680011) (lf 78074720927756) (lf 680011) (lf 680011)) (lf 13872496543863466164312)) (node (node (lf 1225005488064806924) (lf 1144014369366392848) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 16644489384) (lf 131953610063926) (lf 16644489384) (lf 16644489384)) (node (lf 1990891) (lf 6936768486617095995412) (lf 1990891) (lf 1990891)) (lf 3522833)) (node (node (lf 105014166282383) (lf 900819985864507420) (lf 105014166282383) (lf 105014166282383)) (node (lf 15503843527) (lf 927853678659469376) (lf 15503843527) (lf 15503843527)) (node (lf 15906726091) (lf 6936777502612443775012) (lf 15906726091) (lf 15906726091)) (lf 3440975)) (node (node (lf 15637815465) (lf 954849988058710046) (lf 15637815465) (lf 15637815465)) (node (lf 16175079625) (lf 122606553661476) (lf 16175079625) (lf 16175079625)) (lf 13577312605488510992432) (lf 3441023))) (node (node (node (lf 109962438189188) (lf 1008922875703066708) (lf 109962438189188) (lf 109962438189188)) (node (lf 35737416605713) (lf 7822347323339725979692) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728667) (lf 90169349013516) (lf 1728667) (lf 1728667)) (lf 2072701)) (node (node (lf 5704491029) (lf 138546787123216) (lf 5704491029) (lf 5704491029)) (node (lf 1564735) (lf 9371954895824997842998) (lf 1564735) (lf 1564735)) (node (lf 15638241445) (lf 747687708834709540) (lf 15638241445) (lf 15638241445)) (lf 3440927)) (node (node (lf 1351843) (lf 17046683676) (lf 1351843) (lf 1351843)) (node (lf 128107668906181) (lf 1135039055815114816) (lf 128107668906181) (lf 128107668906181)) (node (lf 110016824881924623630434348) (lf 6936768498711723900970) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3318163)) (node (node (lf 59926672416811) (lf 139648580960286) (lf 59926672416811) (lf 59926672416811)) (node (lf 102762089264516544363790356) (lf 1062965522348212272) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9224480056519836713138) (lf 286748))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 109964249595932) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59927477723179) (lf 1008893184392560670) (lf 59927477723179) (lf 59927477723179)) (node (lf 8117540287063797563540) (lf 1062965522482430002) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 68727597867109)) (node (node (lf 9597722763) (lf 94560953008144) (lf 9597722763) (lf 9597722763)) (node (lf 62126769446929) (lf 12214255668) (lf 62126769446929) (lf 62126769446929)) (node (lf 6510321749) (lf 93467883945996) (lf 6510321749) (lf 6510321749)) (lf 114852565098911132447113276)) (node (node (lf 14228299922) (lf 1117005965339246608) (lf 14228299922) (lf 14228299922)) (node (lf 8523358271) (lf 14227767360) (lf 8523358271) (lf 8523358271)) (node (lf 16443547813) (lf 882795697656070180) (lf 16443547813) (lf 16443547813)) (lf 3326245)) (node (node (lf 29140078370853) (lf 123151745286172) (lf 29140078370853) (lf 29140078370853)) (node (lf 8634004080183119200394) (lf 9298077857433082495048) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104127639757) (lf 104465013653546) (lf 139104127639757) (lf 139104127639757)) (lf 3490145))) (node (node (node (lf 1089541) (lf 11544059948) (lf 1089541) (lf 1089541)) (node (lf 95119232770189) (lf 8855446048566051340318) (lf 95119232770189) (lf 95119232770189)) (node (lf 2023641) (lf 7010429355525432049672) (lf 2023641) (lf 2023641)) (lf 1135043461982863588)) (node (node (lf 42334217805837) (lf 900806791724777488) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538661834773) (lf 123151745286196) (lf 33538661834773) (lf 33538661834773)) (node (lf 794719) (lf 90169483231246) (lf 794719) (lf 794719)) (lf 14093884494345342271550)) (node (node (lf 153933104447496) (lf 927828389891653660) (lf 153933104447496) (lf 153933104447496)) (node (lf 175926223028272) (lf 136353133035596) (lf 175926223028272) (lf 175926223028272)) (node (lf 66528037642341) (lf 882802294725836848) (lf 66528037642341) (lf 66528037642341)) (lf 3350935)) (node (node (lf 8486322021408760414342) (lf 954876376337989660) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130306960629957) (lf 9298239990318203011150) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 129754184122416) (lf 1957999) (lf 1957999)) (lf 3408241))) (node (node (node (lf 13221601413) (lf 13826023502) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 900812289283194920) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101272277) (lf 8560081958509419560968) (lf 15101272277) (lf 15101272277)) (lf 16712130791)) (node (node (lf 86871016292486) (lf 426000) (lf 86871016292486) (lf 86871016292486)) (node (lf 12819292339) (lf 1135023662652096564) (lf 12819292339) (lf 12819292339)) (node (lf 1013431976714764448) (lf 10738630676) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3547567)) (node (node (lf 10478164998020038606860) (lf 927836086473162780) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 125908377247941) (lf 136355548954736) (lf 125908377247941) (lf 125908377247941)) (node (lf 136905372803241) (lf 6494001601647080685604) (lf 136905372803241) (lf 136905372803241)) (lf 3408201)) (node (node (lf 11879653543) (lf 92369580261406) (lf 11879653543) (lf 11879653543)) (node (lf 131405532684431) (lf 950362884998135822) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372026984762366017742) (lf 130857722298476) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3219847))) (node (node (node (lf 1140924423) (lf 16913031292) (lf 1140924423) (lf 1140924423)) (node (lf 11142328850567661928462) (lf 123156845821996) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 1007643) (lf 765699906978791436) (lf 1007643) (lf 1007643)) (lf 16712016089)) (node (node (lf 82814444134824463330082835) (lf 14227767312) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35738221977645) (lf 927841584031465526) (lf 35738221977645) (lf 35738221977645)) (node (lf 7315726437) (lf 97866467393556) (lf 7315726437) (lf 7315726437)) (lf 3473689)) (node (node (lf 8191210140077751713934) (lf 1116992771199516700) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12101532535098123534404) (lf 1080977167783411776) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16846250155) (lf 103365099356196) (lf 16846250155) (lf 16846250155)) (lf 3391829)) (node (node (lf 7181000715) (lf 100066161770526) (lf 7181000715) (lf 7181000715)) (node (lf 131956429390024) (lf 1826976) (lf 131956429390024) (lf 131956429390024)) (lf 16175194349) (lf 94568939094032)))) (node (node (node (node (lf 1335429) (lf 116561319460892) (lf 1335429) (lf 1335429)) (node (lf 59926672416805) (lf 1144001175226941470) (lf 59926672416805) (lf 59926672416805)) (node (lf 729159) (lf 1098994320709419076) (lf 729159) (lf 729159)) (lf 66528305913909)) (node (node (lf 11476787339) (lf 4295196688) (lf 11476787339) (lf 11476787339)) (node (lf 16107577516) (lf 13422362676) (lf 16107577516) (lf 16107577516)) (node (lf 6241820749) (lf 97865930522636) (lf 6241820749) (lf 6241820749)) (lf 139104664395965)) (node (node (lf 1237015) (lf 1144037459110920208) (lf 1237015) (lf 1237015)) (node (lf 69823216672799) (lf 16912449600) (lf 69823216672799) (lf 69823216672799)) (node (lf 6912794663) (lf 792724804620124198) (lf 6912794663) (lf 6912794663)) (lf 3359023)) (node (node (lf 125905692598437) (lf 139646432968732) (lf 125905692598437) (lf 125905692598437)) (node (lf 59928551661581) (lf 8265096218100487585864) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 130853293113386) (lf 132507057823917) (lf 132507057823917)) (lf 3195235))) (node (node (node (lf 4630585349) (lf 1335348) (lf 4630585349) (lf 4630585349)) (node (lf 103915728511141) (lf 9298275992726942973982) (lf 103915728511141) (lf 103915728511141)) (node (lf 9076798002143725928598) (lf 738678308946083848) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1135043461982748884)) (node (node (lf 81000834017453136398098436) (lf 1134993975837704208) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 64324987412501) (lf 139646432968756) (lf 64324987412501) (lf 64324987412501)) (node (lf 1843423) (lf 7010555459613533536270) (lf 1843423) (lf 1843423)) (lf 140204310388927)) (node (node (lf 153937533632520) (lf 1116979577059786780) (lf 153937533632520) (lf 153937533632520)) (node (lf 1614019) (lf 123159127523406) (lf 1614019) (lf 1614019)) (node (lf 62129453998121) (lf 11946688562) (lf 62129453998121) (lf 62129453998121)) (lf 3473729)) (node (node (lf 22542605918217) (lf 1144027563506122780) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 9371954912317672259668) (lf 1695823) (lf 1695823)) (node (lf 69826438324303) (lf 103366038880306) (lf 69826438324303) (lf 69826438324303)) (lf 3506545))) (node (node (node (lf 2617319431) (lf 14228676692) (lf 2617319431) (lf 2617319431)) (node (lf 4228259879) (lf 9371846801737359360040) (lf 4228259879) (lf 4228259879)) (node (lf 16711950553) (lf 104462731952136) (lf 16711950553) (lf 16711950553)) (lf 17114783975)) (node (node (lf 113260302033030) (lf 113254932578320) (lf 113260302033030) (lf 113260302033030)) (node (lf 12819292311) (lf 1144046255204073524) (lf 12819292311) (lf 12819292311)) (node (lf 1925349) (lf 90169885884436) (lf 1925349) (lf 1925349)) (lf 3244301)) (node (node (lf 10551960982613777399830) (lf 1144008871808172060) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670172895966150788) (lf 139654620758136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9150666052579047833768) (lf 6936741473815424745508) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3539273)) (node (node (lf 11879653541) (lf 7600833264370896437278) (lf 11879653541) (lf 11879653541)) (node (lf 16174932173) (lf 950357387842568212) (lf 16174932173) (lf 16174932173)) (lf 1144046262788341966) (lf 3441021))) (node (node (node (lf 4899086345) (lf 109962102112320) (lf 4899086345) (lf 4899086345)) (node (lf 4362477609) (lf 139649520484396) (lf 4362477609) (lf 4362477609)) (node (lf 1810635) (lf 1044923083876270092) (lf 1810635) (lf 1810635)) (lf 8523833459)) (node (node (lf 12013723795) (lf 16912449552) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311901) (lf 9298059833138968330294) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693637) (lf 103364025614356) (lf 7315693637) (lf 7315693637)) (lf 3391773)) (node (node (lf 15033704606) (lf 13690830876) (lf 15033704606) (lf 15033704606)) (node (lf 12101532535098123517960) (lf 1080980466318344256) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 68726792478797) (lf 130852890460196) (lf 68726792478797) (lf 68726792478797)) (lf 3539285)) (node (node (lf 1053936882281627786) (lf 9297978755151535980574) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1745107) (lf 14161313828) (lf 1745107) (lf 1745107)) (lf 16175177961) (lf 109964249595920)))) (node (node (node (node (lf 1335431) (lf 89620801388574) (lf 1335431) (lf 1335431)) (node (lf 33538124849165) (lf 8265060166213724373022) (lf 33538124849165) (lf 33538124849165)) (node (lf 778263) (lf 720652915320127496) (lf 778263) (lf 778263)) (lf 112434676543674628493180980)) (node (node (lf 7453250302387237781643) (lf 131948911755280) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 63225610002451) (lf 15033172020) (lf 63225610002451) (lf 63225610002451)) (node (lf 6241755165) (lf 129751768203276) (lf 6241755165) (lf 6241755165)) (lf 1139548161054572732)) (node (node (lf 450583) (lf 1135043453861691408) (lf 450583) (lf 450583)) (node (lf 17047216310) (lf 123158724870216) (lf 17047216310) (lf 17047216310)) (node (lf 15638257831) (lf 846770199171924010) (lf 15638257831) (lf 15638257831)) (lf 3391797)) (node (node (lf 1026913085091496068) (lf 1080973869248479260) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12249124504285601103884) (lf 9150512914241415659596) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 139104127590573) (lf 7231970450385677025328) (lf 139104127590573) (lf 139104127590573)) (lf 3211625))) (node (node (node (lf 4630683653) (lf 13087719478) (lf 4630683653) (lf 4630683653)) (node (lf 103915460010125) (lf 918826688061014056) (lf 103915460010125) (lf 103915460010125)) (node (lf 8120901717) (lf 10738532360) (lf 8120901717) (lf 8120901717)) (lf 8121147447)) (node (node (lf 112161729912970) (lf 1144006672784883728) (lf 112161729912970) (lf 112161729912970)) (node (lf 64324987297813) (lf 1144024264971190324) (lf 64324987297813) (lf 64324987297813)) (node (lf 1843297) (lf 8781496933888400261134) (lf 1843297) (lf 1843297)) (lf 1148553160883421374)) (node (node (lf 1946378251) (lf 92363272028188) (lf 1946378251) (lf 1946378251)) (node (lf 46734412161093) (lf 123159530176596) (lf 46734412161093) (lf 46734412161093)) (node (lf 136905372803303) (lf 12617777212) (lf 136905372803303) (lf 136905372803303)) (lf 3178821)) (node (node (lf 57727112241161) (lf 1144030862041055260) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920488879339913230) (lf 9372081032898448162936) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8523735119) (lf 107764756545596) (lf 8523735119) (lf 8523735119)) (lf 3375481))) (node (node (node (lf 10134560903) (lf 16107044899) (lf 10134560903) (lf 10134560903)) (node (lf 7449600049) (lf 900814488306352172) (lf 7449600049) (lf 7449600049)) (node (lf 1007709) (lf 134149546344456) (lf 1007709) (lf 1007709)) (lf 13872496543863466164312)) (node (node (lf 26939175837705) (lf 139646432870416) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653868811560468630) (lf 113261912113206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925351) (lf 6494019607249497178132) (lf 1925351) (lf 1925351)) (lf 3440913)) (node (node (lf 105014166282395) (lf 139646432870428) (lf 105014166282395) (lf 105014166282395)) (node (lf 13893181639) (lf 954873077803057216) (lf 13893181639) (lf 13893181639)) (node (lf 7449960523) (lf 8560081973902582349860) (lf 7449960523) (lf 7449960523)) (lf 3490125)) (node (node (lf 15637749925) (lf 86865713987614) (lf 15637749925) (lf 15637749925)) (node (lf 15101173961) (lf 1098994317488193556) (lf 15101173961) (lf 15101173961)) (lf 62129856946225) (lf 3359103))) (node (node (node (lf 109960357789828) (lf 123151745310784) (lf 109960357789828) (lf 109960357789828)) (node (lf 7583834161) (lf 8855355984270085161004) (lf 7583834161) (lf 7583834161)) (node (lf 2056415) (lf 6493992581253686394892) (lf 2056415) (lf 2056415)) (lf 16980599019)) (node (node (lf 5704425491) (lf 113254932676624) (lf 5704425491) (lf 5704425491)) (node (lf 2064573) (lf 9298086854736732602422) (lf 2064573) (lf 2064573)) (node (lf 15906709733) (lf 129752305074196) (lf 15906709733) (lf 15906709733)) (lf 3522845)) (node (node (lf 319523) (lf 16107044892) (lf 319523) (lf 319523)) (node (lf 128106595147913) (lf 1135030259721961536) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792233005) (lf 103365233573926) (lf 68726792233005) (lf 68726792233005)) (lf 3539287)) (node (node (lf 26941055131685) (lf 131951999451166) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 950362887279837232) (lf 1744981) (lf 1744981)) (lf 7852679219) (lf 107213926793244)))) (node (node (node (node (lf 1597579) (lf 1008895937332641822) (lf 1597579) (lf 1597579)) (node (lf 103915728511147) (lf 9298086841542593069086) (lf 103915728511147) (lf 103915728511147)) (node (lf 103367511432038938879508502) (lf 720657313366704136) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 139104933028069)) (node (node (lf 24740957921293) (lf 774706000279355408) (lf 24740957921293) (lf 24740957921293)) (node (lf 133053122240674) (lf 17046683700) (lf 133053122240674) (lf 133053122240674)) (node (lf 16980386013) (lf 765699907113009166) (lf 16980386013) (lf 16980386013)) (lf 2089087)) (node (node (lf 10671546503) (lf 10603446300) (lf 10671546503) (lf 10671546503)) (node (lf 1441187619047702576) (lf 113263388508236) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577781927) (lf 1062942981286101034) (lf 16577781927) (lf 16577781927)) (lf 3359031)) (node (node (lf 88859811120682653817520134) (lf 927853678659469340) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906480325) (lf 9298276018015710412876) (lf 15906480325) (lf 15906480325)) (node (lf 9298240007368016167084) (lf 9002857881465015205936) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3244397))) (node (node (node (lf 11074084997) (lf 548928) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488486564) (lf 112161460944936) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 794713) (lf 90169080578056) (lf 794713) (lf 794713)) (lf 8523800631)) (node (node (lf 2080514063) (lf 1080958476085461008) (lf 2080514063) (lf 2080514063)) (node (lf 34638307680295) (lf 1117005965339246644) (lf 34638307680295) (lf 34638307680295)) (node (lf 193520556818524) (lf 130851414065166) (lf 193520556818524) (lf 193520556818524)) (lf 3293443)) (node (node (lf 33537050976269) (lf 94561490010140) (lf 33537050976269) (lf 33537050976269)) (node (lf 97926681115943859833552900) (lf 139652204838996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136905372803301) (lf 15570567272) (lf 136905372803301) (lf 136905372803301)) (lf 3342661)) (node (node (lf 57727649128457) (lf 1117024657037197340) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893165199) (lf 950362884863918092) (lf 13893165199) (lf 13893165199)) (node (lf 132507192058063) (lf 134153036005436) (lf 132507192058063) (lf 132507192058063)) (lf 3473785))) (node (node (node (lf 13355835527) (lf 16644333688) (lf 13355835527) (lf 13355835527)) (node (lf 7449600043) (lf 109962706092076) (lf 7449600043) (lf 7449600043)) (node (lf 1007699) (lf 720657313635139596) (lf 1007699) (lf 1007699)) (lf 1693419988264484952)) (node (node (lf 1225005488064806920) (lf 524304) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 2031798) (lf 136351656640566) (lf 2031798) (lf 2031798)) (node (lf 1925315) (lf 7010555462912068419604) (lf 1925315) (lf 1925315)) (lf 3358995)) (node (node (lf 105014031999119) (lf 918834384642424860) (lf 105014031999119) (lf 105014031999119)) (node (lf 8486430125394151096454) (lf 1008918473160097856) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726059) (lf 9002812838871671652388) (lf 15906726059) (lf 15906726059)) (lf 3457359)) (node (node (lf 128104984289417) (lf 1008893184392462366) (lf 128104984289417) (lf 128104984289417)) (node (lf 123159128408264) (lf 122607493185586) (lf 123159128408264) (lf 123159128408264)) (lf 1657386792662171696) (lf 3473791))) (node (node (node (lf 1006739467) (lf 1008922877850550356) (lf 1006739467) (lf 1006739467)) (node (lf 62125695672337) (lf 8855364991469339918380) (lf 62125695672337) (lf 62125695672337)) (node (lf 2056395) (lf 91268860657676) (lf 2056395) (lf 2056395)) (lf 68727732084797)) (node (node (lf 5704687637) (lf 139646432968720) (lf 5704687637) (lf 5704687637)) (node (lf 4362592311) (lf 9372080996614564446262) (lf 4362592311) (lf 4362592311)) (node (lf 16443613413) (lf 765702107344224292) (lf 16443613413) (lf 16443613413)) (lf 3473695)) (node (node (lf 1368227) (lf 109955995140124) (lf 1368227) (lf 1368227)) (node (lf 8560262138234951729288) (lf 1135043453861691456) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 110016824868412175078228012) (lf 8707655929791062081578) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3375457)) (node (node (lf 33538124898341) (lf 900806791725056030) (lf 33538124898341) (lf 33538124898341)) (node (lf 102762974726248130400632852) (lf 1098994319367241776) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2007157) (lf 1335324))))) (node (node (node (node (node (lf 1106053) (lf 112163272884252) (lf 1106053) (lf 1106053)) (node (lf 59926403964941) (lf 1080950779504230430) (lf 59926403964941) (lf 59926403964941)) (node (lf 9003002018649834406036) (lf 14161428530) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 68727597867093)) (node (node (lf 10403029131) (lf 3489890320) (lf 10403029131) (lf 10403029131)) (node (lf 132503030833321) (lf 100059853537332) (lf 132503030833321) (lf 132503030833321)) (node (lf 6510321741) (lf 6936768482219049484300) (lf 6510321741) (lf 6510321741)) (lf 139105067245757)) (node (node (lf 116558232961156) (lf 1135020364117164048) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823350956063) (lf 15033172032) (lf 69823350956063) (lf 69823350956063)) (node (lf 15369543845) (lf 1062939682751217700) (lf 15369543845) (lf 15369543845)) (lf 3162407)) (node (node (lf 88255274378863047984037892) (lf 131948912050204) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1679437) (lf 9371864833728054919240) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 107763548586026) (lf 139104127639725) (lf 139104127639725)) (lf 3514795))) (node (node (node (lf 872488965) (lf 13087637548) (lf 872488965) (lf 872488965)) (node (lf 130303739125925) (lf 9298167906335885885470) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728711) (lf 7231790284410349322248) (lf 1728711) (lf 1728711)) (lf 1135043461982863572)) (node (node (lf 81000833945388945089052676) (lf 927828389891653648) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64325524299827) (lf 131948912050228) (lf 64325524299827) (lf 64325524299827)) (node (lf 778319) (lf 6936723447322287325198) (lf 778319) (lf 778319)) (lf 115457101795695841518534718)) (node (node (lf 1261056275651919880) (lf 954849988058529820) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 175926223011888) (lf 138552156323916) (lf 175926223011888) (lf 175926223011888)) (node (lf 62129454227529) (lf 1044931881311469616) (lf 62129454227529) (lf 62129454227529)) (lf 3375425)) (node (node (lf 1035927981061849222) (lf 1080977167783411740) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793800333) (lf 9298276019115222040654) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574799) (lf 130853695766576) (lf 69826572574799) (lf 69826572574799)) (lf 3441009))) (node (node (node (lf 11074183301) (lf 14227767331) (lf 11074183301) (lf 11074183301)) (node (lf 3288686631) (lf 918826688061112360) (lf 3288686631) (lf 3288686631)) (node (lf 14564368585) (lf 96766150443016) (lf 14564368585) (lf 14564368585)) (lf 16712130743)) (node (node (lf 927828394254614662) (lf 4295393296) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12282388647) (lf 1144030862041055284) (lf 12282388647) (lf 12282388647)) (node (lf 876645) (lf 6567779561946705330196) (lf 876645) (lf 876645)) (lf 3293449)) (node (node (lf 10478164998020038557708) (lf 954857684640038940) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8412670172896167502018) (lf 138554572243056) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136904835670185) (lf 8560036937906308562980) (lf 136904835670185) (lf 136904835670185)) (lf 3424585)) (node (node (lf 97318121824393) (lf 7822176178857304195102) (lf 97318121824393) (lf 97318121824393)) (node (lf 8781650092016033906830) (lf 1098994317085540366) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144046262788374758) (lf 134156391448686) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3375485))) (node (node (node (lf 2751537159) (lf 17046683683) (lf 2751537159) (lf 2751537159)) (node (lf 1450033) (lf 131952938975276) (lf 1450033) (lf 1450033)) (node (lf 104576584825608356753915930) (lf 792721504743063564) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1121531563521933528)) (node (node (lf 10134659219) (lf 15033171984) (lf 10134659219) (lf 10134659219)) (node (lf 35738221977629) (lf 1008906378532094006) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852597349) (lf 7010609506107596963860) (lf 7852597349) (lf 7852597349)) (lf 3490073)) (node (node (lf 1319070) (lf 1144014369366392860) (lf 1319070) (lf 1319070)) (node (lf 12101460469257547055112) (lf 1135020364117164096) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15772246187) (lf 104464611000356) (lf 15772246187) (lf 15772246187)) (lf 3424597)) (node (node (lf 10994736873683535806474) (lf 819741997895434270) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 696403) (lf 950356289404665892) (lf 696403) (lf 696403)) (lf 16175194345) (lf 107213926793232)))) (node (node (node (node (lf 1597573) (lf 138551552344092) (lf 1597573) (lf 1597573)) (node (lf 33538393350157) (lf 8265042151815214858270) (lf 33538393350157) (lf 33538393350157)) (node (lf 974937) (lf 14161576004) (lf 974937) (lf 974937)) (lf 68727329169461)) (node (node (lf 13624270987) (lf 109955994845200) (lf 13624270987) (lf 13624270987)) (node (lf 16107577512) (lf 13690830900) (lf 16107577512) (lf 16107577512)) (node (lf 8389369941) (lf 8707709956493916209164) (lf 8389369941) (lf 8389369941)) (lf 139104127525053)) (node (node (lf 188435) (lf 1117024657037197328) (lf 188435) (lf 188435)) (node (lf 8523341855) (lf 17046683712) (lf 8523341855) (lf 8523341855)) (node (lf 16040927463) (lf 11141382182) (lf 16040927463) (lf 16040927463)) (lf 3162419)) (node (node (lf 774711505958748292) (lf 918844280247222300) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12249052438445024641036) (lf 9298239987019668127816) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104396091597) (lf 134151828045866) (lf 139104396091597) (lf 139104396091597)) (lf 3309923))) (node (node (node (lf 2483134469) (lf 1597492) (lf 2483134469) (lf 2483134469)) (node (lf 97318390243469) (lf 9372062969021915398174) (lf 97318390243469) (lf 97318390243469)) (node (lf 1777753) (lf 747685508200841224) (lf 1777753) (lf 1777753)) (lf 2023543)) (node (node (lf 112711552835723) (lf 1144001175226662928) (lf 112711552835723) (lf 112711552835723)) (node (lf 33538661720085) (lf 918844280247222324) (lf 33538661720085) (lf 33538661720085)) (node (lf 1827023) (lf 96766553096206) (lf 1827023) (lf 1827023)) (lf 1148555360443678942)) (node (node (lf 1269787) (lf 1134993975837704220) (lf 1269787) (lf 1269787)) (node (lf 1630403) (lf 136353267253326) (lf 1630403) (lf 1630403)) (node (lf 66527500509225) (lf 882808891795603516) (lf 66527500509225) (lf 66527500509225)) (lf 3506497)) (node (node (lf 57727112241189) (lf 1008922871206674460) (lf 57727112241189) (lf 57727112241189)) (node (lf 12322920488879339946054) (lf 9298239993616737894484) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8523735147) (lf 134152364916786) (lf 8523735147) (lf 8523735147)) (lf 3178869))) (node (node (node (lf 4764803079) (lf 15033172003) (lf 4764803079) (lf 4764803079)) (node (lf 3288653839) (lf 9371864816135868874792) (lf 3288653839) (lf 3288653839)) (node (lf 16711885001) (lf 107761266884616) (lf 16711885001) (lf 16711885001)) (lf 17114783927)) (node (node (lf 9346855575561) (lf 123151745187856) (lf 9346855575561) (lf 9346855575561)) (node (lf 16577454263) (lf 12214337590) (lf 16577454263) (lf 16577454263)) (node (lf 1990885) (lf 6494001592850987663380) (lf 1990885) (lf 1990885)) (lf 3293453)) (node (node (lf 10551960982613777399822) (lf 100059182432284) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630279) (lf 139654889193596) (lf 1630279) (lf 1630279)) (node (lf 9150666052578913616040) (lf 8707628904894762926116) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3375437)) (node (node (lf 97318121808009) (lf 9150359766565317345310) (lf 97318121808009) (lf 97318121808009)) (node (lf 15101190345) (lf 950362885400789012) (lf 15101190345) (lf 15101190345)) (lf 1144045712696983758) (lf 3473789))) (node (node (node (lf 4899282953) (lf 112155286831139) (lf 4899282953) (lf 4899282953)) (node (lf 3288670225) (lf 7822320301741961707564) (lf 3288670225) (lf 3288670225)) (node (lf 2056413) (lf 1062937482385784844) (lf 2056413) (lf 2056413)) (lf 8523833451)) (node (node (lf 12013756563) (lf 17046683664) (lf 12013756563) (lf 12013756563)) (node (lf 33538661785629) (lf 9371846809433940754486) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315693605) (lf 104463537258516) (lf 7315693605) (lf 7315693605)) (lf 3440925)) (node (node (lf 15033704606) (lf 13825064988) (lf 15033704606) (lf 15033704606)) (node (lf 13490512069) (lf 1117009263874179136) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930637) (lf 134151425392676) (lf 68727060930637) (lf 68727060930637)) (lf 3359063)) (node (node (lf 1053936882281627786) (lf 10603724830) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1728707) (lf 950356289538883622) (lf 1728707) (lf 1728707)) (lf 16175177905) (lf 112163272884240)))) (node (node (node (node (lf 1597575) (lf 918841536971112478) (lf 1597575) (lf 1597575)) (node (lf 59927477723173) (lf 8855355976573503766558) (lf 59927477723173) (lf 59927477723173)) (node (lf 974919) (lf 76974940848136) (lf 974919) (lf 974919)) (lf 139104933028083)) (node (node (lf 1155085) (lf 136347495137296) (lf 1155085) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 16107044916) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8389369885) (lf 134149814779916) (lf 8389369885) (lf 8389369885)) (lf 1139548160517701820)) (node (node (lf 3691241495) (lf 1144050653250650128) (lf 3691241495) (lf 3691241495)) (node (lf 139650796011678) (lf 131954818023496) (lf 139650796011678) (lf 139650796011678)) (node (lf 16577847527) (lf 855777398426681386) (lf 16577847527) (lf 16577847527)) (lf 3424565)) (node (node (lf 1026915284114751620) (lf 1117002666804314140) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15906480331) (lf 9298086866831360507980) (lf 15906480331) (lf 15906480331)) (node (lf 130307497500845) (lf 8560136023695180660784) (lf 130307497500845) (lf 130307497500845)) (lf 3309929))) (node (node (node (lf 4630814725) (lf 954870335600754742) (lf 4630814725) (lf 4630814725)) (node (lf 130304812884133) (lf 954855485616848936) (lf 130304812884133) (lf 130304812884133)) (node (lf 729173) (lf 6125057697579801018376) (lf 729173) (lf 729173)) (lf 8523800691)) (node (node (lf 918828891447050372) (lf 94561490010128) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11363716799950764785684) (lf 1117004865827602484) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1585320401457348696) (lf 103363622961166) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9408965512754617893054)) (node (node (lf 10671579283) (lf 900812289282998300) (lf 10671579283) (lf 10671579283)) (node (lf 46734412128261) (lf 131955623329876) (lf 46734412128261) (lf 46734412128261)) (node (lf 132506789404841) (lf 1062953976402378814) (lf 132506789404841) (lf 132506789404841)) (lf 3195205)) (node (node (lf 26940786647049) (lf 1117015860944044060) (lf 26940786647049) (lf 26940786647049)) (node (lf 100949364644899552838074382) (lf 950340894631034892) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203907735787) (lf 127555966140476) (lf 140203907735787) (lf 140203907735787)) (lf 3408249))) (node (node (node (lf 11208302727) (lf 16107044931) (lf 11208302727) (lf 11208302727)) (node (lf 4228210727) (lf 954857684640104492) (lf 4228210727) (lf 4228210727)) (node (lf 761883) (lf 5460875833932270125068) (lf 761883) (lf 761883)) (lf 1693419988264583272)) (node (node (lf 1224988445433233416) (lf 12214255632) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16711606441) (lf 116560447045686) (lf 16711606441) (lf 16711606441)) (node (lf 1990887) (lf 6936741465019331723284) (lf 1990887) (lf 1990887)) (lf 3457297)) (node (node (lf 88521357582479) (lf 12214255644) (lf 88521357582479) (lf 88521357582479)) (node (lf 15503794375) (lf 1080973869248479296) (lf 15503794375) (lf 15503794375)) (node (lf 16040960235) (lf 8707655926492527198244) (lf 16040960235) (lf 16040960235)) (lf 3359055)) (node (node (lf 128104447385737) (lf 900806791724957726) (lf 128104447385737) (lf 128104447385737)) (node (lf 16174915785) (lf 14161182740) (lf 16174915785) (lf 16174915785)) (lf 62129722695729) (lf 3383707))) (node (node (node (lf 900812293645844612) (lf 954873083104755784) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7583703057) (lf 9298077842039919706156) (lf 7583703057) (lf 7583703057)) (node (lf 1728715) (lf 6936714439023520940044) (lf 1728715) (lf 1728715)) (lf 17114816755)) (node (node (lf 1946329093) (lf 123151745286160) (lf 1946329093) (lf 1946329093)) (node (lf 16912982188) (lf 8265096208204882935862) (lf 16912982188) (lf 16912982188)) (node (lf 16443580645) (lf 130851816718356) (lf 16443580645) (lf 16443580645)) (lf 3359007)) (node (node (lf 352291) (lf 16643981340) (lf 352291) (lf 352291)) (node (lf 15638012101) (lf 1144037459110920256) (lf 15638012101) (lf 15638012101)) (node (lf 110016824881924623630630956) (lf 104464745218086) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3391835)) (node (node (lf 33538393350187) (lf 136350046027806) (lf 33538393350187) (lf 33538393350187)) (node (lf 64327135043605) (lf 950367285326413872) (lf 64327135043605) (lf 64327135043605)) (lf 16443662515) (lf 100066497314844)))) (node (node (node (node (lf 1335443) (lf 1134996726899245086) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 8265096195010743402526) (lf 97318390292621) (lf 97318390292621)) (node (lf 1777875) (lf 6272559592575707807752) (lf 1777875) (lf 1777875)) (lf 139104933028053)) (node (node (lf 42333143965709) (lf 86864908501008) (lf 42333143965709) (lf 42333143965709)) (node (lf 1089971177395601554) (lf 112155286831156) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14832804045) (lf 792721504877281294) (lf 14832804045) (lf 14832804045)) (lf 14093884496544902529118)) (node (node (lf 12282224791) (lf 86865713807388) (lf 12282224791) (lf 12282224791)) (node (lf 1441187619047702576) (lf 116561923440716) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15503777959) (lf 1098971778305130538) (lf 15503777959) (lf 15503777959)) (lf 3408183)) (node (node (lf 819747502366670982) (lf 954875276826345500) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13758931085) (lf 9372062994310682837068) (lf 13758931085) (lf 13758931085)) (node (lf 8855504637150434525356) (lf 103365904662576) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3309933))) (node (node (node (lf 13221568645) (lf 1597504) (lf 13221568645) (lf 13221568645)) (node (lf 8707655931444491223180) (lf 116559507521576) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8120901705) (lf 6494001586253917896712) (lf 8120901705) (lf 8120901705)) (lf 7986798647)) (node (node (lf 43432789811215) (lf 1116987273641295888) (lf 43432789811215) (lf 43432789811215)) (node (lf 11437512784544503578646) (lf 1144027563506122804) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 193520556818520) (lf 765699907515662356) (lf 193520556818520) (lf 193520556818520)) (lf 3326211)) (node (node (lf 10478020865789331144716) (lf 11543085084) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 117111747322053) (lf 136354475212896) (lf 117111747322053) (lf 117111747322053)) (node (lf 136904835899593) (lf 15839002732) (lf 136904835899593) (lf 136904835899593)) (lf 3293511)) (node (node (lf 97318121824421) (lf 1144046255204073500) (lf 97318121824421) (lf 97318121824421)) (node (lf 16040714383) (lf 1098994316951322636) (lf 16040714383) (lf 16040714383)) (node (lf 140203907735759) (lf 130854635290686) (lf 140203907735759) (lf 140203907735759)) (lf 3506553))) (node (node (node (lf 11208417415) (lf 16643981379) (lf 11208417415) (lf 11208417415)) (node (lf 7449436175) (lf 112161729380396) (lf 7449436175) (lf 7449436175)) (node (lf 679963) (lf 7010429357724455305228) (lf 679963) (lf 679963)) (lf 1693419988130267224)) (node (node (lf 1225005488064790536) (lf 13422362640) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 16644489384) (lf 138550679928886) (lf 16644489384) (lf 16644489384)) (node (lf 1925283) (lf 96766955749396) (lf 1925283) (lf 1925283)) (lf 3375385)) (node (node (lf 8191075032088930599054) (lf 927841584031383580) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1646665) (lf 1080976068271767616) (lf 1646665) (lf 1646665)) (node (lf 16846282987) (lf 97867541135396) (lf 16846282987) (lf 16846282987)) (lf 3490127)) (node (node (lf 15637749897) (lf 1080950779504132126) (lf 15637749897) (lf 15637749897)) (node (lf 131955221430472) (lf 122608298491966) (lf 131955221430472) (lf 131955221430472)) (lf 1657386792662138928) (lf 3506559))) (node (node (node (lf 2885787659) (lf 1135030264486920288) (lf 2885787659) (lf 2885787659)) (node (lf 35737416572945) (lf 8855392013067104190508) (lf 35737416572945) (lf 35737416572945)) (node (lf 2056347) (lf 6494019602851450667020) (lf 2056347) (lf 2056347)) (lf 68727329366077)) (node (node (lf 46732801187861) (lf 1117002666804314128) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356211743) (lf 13422362688) (lf 35738356211743) (lf 35738356211743)) (node (lf 15906676933) (lf 792723705108496420) (lf 15906676933) (lf 15906676933)) (lf 3490079)) (node (node (lf 1400995) (lf 112155286831132) (lf 1400995) (lf 1400995)) (node (lf 5302231115) (lf 1144050653250650176) (lf 5302231115) (lf 5302231115)) (node (lf 110016824881924623227781164) (lf 96768432144426) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3408225)) (node (node (lf 24741897609229) (lf 918821190502973470) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510330671253) (lf 14161412144) (lf 121510330671253) (lf 121510330671253)) (lf 68727597867123) (lf 548892))))) (node (node (node (node (node (lf 1138821) (lf 113260637044764) (lf 1138821) (lf 1138821)) (node (lf 33538393350181) (lf 1116979577060065310) (lf 33538393350181) (lf 33538393350181)) (node (lf 9002984002601856041108) (lf 1098994320172548156) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 68727597867061)) (node (node (lf 11476770955) (lf 100059182235664) (lf 11476770955) (lf 11476770955)) (node (lf 11879678120) (lf 954863182198259764) (lf 11879678120) (lf 11879678120)) (node (lf 8389402717) (lf 8707655913298387664908) (lf 8389402717) (lf 8389402717)) (lf 139105067180221)) (node (node (lf 116558232961156) (lf 1117015860944044048) (lf 116558232961156) (lf 116558232961156)) (node (lf 4228309023) (lf 16107044928) (lf 4228309023) (lf 4228309023)) (node (lf 7449944167) (lf 11007164452) (lf 7449944167) (lf 7449944167)) (lf 3211559)) (node (node (lf 88255274414894044026257412) (lf 136347495432220) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 59928551710789) (lf 9150512912042392404040) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307900154029) (lf 127554758180906) (lf 130307900154029) (lf 130307900154029)) (lf 3539297))) (node (node (node (lf 1409359877) (lf 918841537910636588) (lf 1409359877) (lf 1409359877)) (node (lf 130304812884139) (lf 9371954882630858309662) (lf 130304812884139) (lf 130304812884139)) (node (lf 2023635) (lf 8707529810309797806088) (lf 2023635) (lf 2023635)) (lf 1117027414004498644)) (node (node (lf 81000834017446539126980612) (lf 1008893184392282128) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 29140480991253) (lf 136347495432244) (lf 29140480991253) (lf 29140480991253)) (node (lf 1040479) (lf 93468018163726) (lf 1040479) (lf 1040479)) (lf 140204578889919)) (node (node (lf 153937533648916) (lf 1008893184392282140) (lf 153937533648916) (lf 153937533648916)) (node (lf 565315) (lf 139651667968076) (lf 565315) (lf 565315)) (node (lf 66528037642313) (lf 1062946279820984368) (lf 66528037642313) (lf 66528037642313)) (lf 3408193)) (node (node (lf 1384489) (lf 1117005965339246620) (lf 1384489) (lf 1384489)) (node (lf 130305886822541) (lf 8855446078252865290324) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523751535) (lf 134152230699056) (lf 8523751535) (lf 8523751535)) (lf 3457393))) (node (node (node (lf 13221666949) (lf 14228414548) (lf 13221666949) (lf 13221666949)) (node (lf 4228259883) (lf 1008898681950699560) (lf 4228259883) (lf 4228259883)) (node (lf 16711885013) (lf 97865662087176) (lf 16711885013) (lf 16711885013)) (lf 17114783987)) (node (node (lf 113259295359110) (lf 109955995041808) (lf 113259295359110) (lf 113259295359110)) (node (lf 12282388631) (lf 1144037459110920244) (lf 12282388631) (lf 12282388631)) (node (lf 106994141370981130044981282) (lf 6936714443421567451156) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326217)) (node (node (lf 1302559) (lf 1080958476085461020) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 139654083887216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9150666052579048063176) (lf 91270471270436) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3457353)) (node (node (lf 128104984289447) (lf 9297915704756752678942) (lf 128104984289447) (lf 128104984289447)) (node (lf 13893214409) (lf 950349691261059092) (lf 13893214409) (lf 13893214409)) (lf 1080995317913796814) (lf 3391869))) (node (node (node (lf 4899020807) (lf 17046683715) (lf 4899020807) (lf 4899020807)) (node (lf 4362477613) (lf 136350985551916) (lf 4362477613) (lf 4362477613)) (node (lf 1827037) (lf 846764700271607820) (lf 1827037) (lf 1827037)) (lf 2056315)) (node (node (lf 10403094675) (lf 16107044880) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311925) (lf 1135007169977516086) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047258181) (lf 8560136008302017871892) (lf 7047258181) (lf 7047258181)) (lf 3522841)) (node (node (lf 15033704606) (lf 524316) (lf 15033704606) (lf 15033704606)) (node (lf 99135754527523827993837576) (lf 1144027563506122816) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1941613) (lf 127554355527716) (lf 1941613) (lf 1941613)) (lf 3473749)) (node (node (lf 94569476931722) (lf 7822239229252087496734) (lf 94569476931722) (lf 94569476931722)) (node (lf 942163) (lf 950357388916310052) (lf 942163) (lf 942163)) (lf 132507192074417) (lf 107214597963792)))) (node (node (node (node (lf 1138823) (lf 139648916504604) (lf 1138823) (lf 1138823)) (node (lf 59927477755949) (lf 8855337962174994251806) (lf 59927477755949) (lf 59927477755949)) (node (lf 729111) (lf 1099008065611399276) (lf 729111) (lf 729111)) (lf 64328208916533)) (node (node (lf 11476885643) (lf 112155286536208) (lf 11476885643) (lf 11476885643)) (node (lf 131953275011240) (lf 13825065012) (lf 131953275011240) (lf 131953275011240)) (node (lf 6241820701) (lf 103363488743436) (lf 6241820701) (lf 6241820701)) (lf 1139548161054703836)) (node (node (lf 253975) (lf 1135039055815114768) (lf 253975) (lf 253975)) (node (lf 140200551833759) (lf 112163608428616) (lf 140200551833759) (lf 140200551833759)) (node (lf 16577798375) (lf 792727003643379754) (lf 16577798375) (lf 16577798375)) (lf 3309875)) (node (node (lf 1026915284316102818) (lf 927851479636181020) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12249124496039062568972) (lf 9372026963314640552008) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 139104396091565) (lf 97868346441776) (lf 139104396091565) (lf 139104396091565)) (lf 3342691))) (node (node (node (lf 4630618117) (lf 116559171977268) (lf 4630618117) (lf 4630618117)) (node (lf 103915728511117) (lf 94569274638376) (lf 103915728511117) (lf 103915728511117)) (node (lf 6510288981) (lf 765699906710355976) (lf 6510288981) (lf 6510288981)) (lf 8121147507)) (node (node (lf 94567463469188) (lf 11274616848) (lf 94567463469188) (lf 94567463469188)) (node (lf 64325524299813) (lf 954873077803057204) (lf 64325524299813) (lf 64325524299813)) (node (lf 2089183) (lf 6936777490517815869454) (lf 2089183) (lf 2089183)) (lf 1148555360443547838)) (node (node (lf 2080612379) (lf 1144001175226662940) (lf 2080612379) (lf 2080612379)) (node (lf 1663171) (lf 138552290541646) (lf 1663171) (lf 1663171)) (node (lf 108807456308923179341512744) (lf 1062952876890751036) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522881)) (node (node (lf 26940786663433) (lf 1080980466318344220) (lf 26940786663433) (lf 26940786663433)) (node (lf 12322848423038629232654) (lf 9372081013107238862932) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 69826438291535) (lf 104466221613116) (lf 69826438291535) (lf 69826438291535)) (lf 3342709))) (node (node (node (lf 4765048839) (lf 15033172035) (lf 4765048839) (lf 4765048839)) (node (lf 7449485351) (lf 9371900844932887904296) (lf 7449485351) (lf 7449485351)) (node (lf 761939) (lf 8781695088973470040072) (lf 761939) (lf 761939)) (lf 16577781943)) (node (node (lf 26939175854093) (lf 131948911951888) (lf 26939175854093) (lf 26939175854093)) (node (lf 12282290327) (lf 109963377180726) (lf 12282290327) (lf 12282290327)) (node (lf 1876163) (lf 6936723450620822208532) (lf 1876163) (lf 1876163)) (lf 3375377)) (node (node (lf 10551960982613777367054) (lf 426012) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 5302198343) (lf 918844280247222336) (lf 5302198343) (lf 5302198343)) (node (lf 7449976939) (lf 93469494558756) (lf 7449976939) (lf 7449976939)) (lf 3391821)) (node (node (lf 128104984289445) (lf 819741997224329246) (lf 128104984289445) (lf 128104984289445)) (node (lf 16174932169) (lf 950367283447365652) (lf 16174932169) (lf 16174932169)) (lf 1974385) (lf 3506557))) (node (node (node (lf 79791760605864921497911300) (lf 112155286855744) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7583703081) (lf 9150485875051465343020) (lf 7583703081) (lf 7583703081)) (node (lf 1810587) (lf 10738565132) (lf 1810587) (lf 1810587)) (lf 17114833147)) (node (node (lf 1220629) (lf 109955995140112) (lf 1220629) (lf 1220629)) (node (lf 68723570810909) (lf 9298077847537477845046) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852564549) (lf 107762072190996) (lf 7852564549) (lf 7852564549)) (lf 3473693)) (node (node (lf 1835169) (lf 14227767324) (lf 1835169) (lf 1835169)) (node (lf 128106595147973) (lf 1135023662652096576) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129722466349) (lf 93469628776486) (lf 62129722466349) (lf 62129722466349)) (lf 3473751)) (node (node (lf 128654337392778) (lf 112160789856286) (lf 128654337392778) (lf 128654337392778)) (node (lf 1990867) (lf 14161362986) (lf 1990867) (lf 1990867)) (lf 16175145137) (lf 131954482479120)))) (node (node (node (node (lf 1204363) (lf 954870333990141982) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 9298077834343338311710) (lf 59926403915789) (lf 59926403915789)) (node (lf 581655) (lf 720654014831771656) (lf 581655) (lf 581655)) (lf 136905641320661)) (node (node (lf 15944059559947) (lf 138546786828304) (lf 15944059559947) (lf 15944059559947)) (node (lf 11289920812058490978322) (lf 16643981364) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 15101305045) (lf 6493920524759159963662) (lf 15101305045) (lf 15101305045)) (lf 9335178535360133824700)) (node (node (lf 10671546515) (lf 756691601501437980) (lf 10671546515) (lf 10671546515)) (node (lf 17047216286) (lf 138551887888456) (lf 17047216286) (lf 17047216286)) (node (lf 16040911047) (lf 882798996190953514) (lf 16040911047) (lf 16040911047)) (lf 3506485)) (node (node (lf 3691323431) (lf 1135017065582231580) (lf 3691323431) (lf 3691323431)) (node (lf 13758980237) (lf 9371873843126332932172) (lf 13758980237) (lf 13758980237)) (node (lf 139104127393965) (lf 8707709976285125509168) (lf 139104127393965) (lf 139104127393965)) (lf 3342697))) (node (node (node (lf 9463472261) (lf 524323) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 1144006672784982056) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510288969) (lf 6493992579054663139336) (lf 6510288969) (lf 6510288969)) (lf 7986896951)) (node (node (lf 112161729912964) (lf 11543085072) (lf 112161729912964) (lf 112161729912964)) (node (lf 11363716799950764670996) (lf 1144026463994478644) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1585320401457348696) (lf 104463134605326) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3162371)) (node (node (lf 10671579275) (lf 954855485616750620) (lf 10671579275) (lf 10671579275)) (node (lf 97926681079912863791333380) (lf 136353669906516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835915977) (lf 12751994942) (lf 136904835915977) (lf 136904835915977)) (lf 3227973)) (node (node (lf 57727649128485) (lf 1135030259721961500) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040714443) (lf 950356287794053132) (lf 16040714443) (lf 16040714443)) (node (lf 132507192090831) (lf 129754989428796) (lf 132507192090831) (lf 132507192090831)) (lf 3424633))) (node (node (node (lf 10134610055) (lf 16107724912) (lf 10134610055) (lf 10134610055)) (node (lf 2886000655) (lf 100067101294636) (lf 2886000655) (lf 2886000655)) (node (lf 778267) (lf 720654015100207116) (lf 778267) (lf 778267)) (lf 1693419988264583256)) (node (node (lf 10035244958226898321416) (lf 100059853537296) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1491112) (lf 123157516910646) (lf 1491112) (lf 1491112)) (node (lf 1892547) (lf 93468420816916) (lf 1892547) (lf 1892547)) (lf 3490065)) (node (node (lf 105014166282391) (lf 100059853537308) (lf 105014166282391) (lf 105014166282391)) (node (lf 13490512007) (lf 1135017065582231616) (lf 13490512007) (lf 13490512007)) (node (lf 16846266603) (lf 96768029491236) (lf 16846266603) (lf 16846266603)) (lf 3408207)) (node (node (lf 11879653513) (lf 918821190502875166) (lf 11879653513) (lf 11879653513)) (node (lf 16175079629) (lf 14966489108) (lf 16175079629) (lf 16175079629)) (lf 1657386792662171752) (lf 3408255))) (node (node (node (lf 109962438189190) (lf 954875284275494988) (lf 109962438189190) (lf 109962438189190)) (node (lf 35737416605737) (lf 9371864818334892130348) (lf 35737416605737) (lf 35737416605737)) (node (lf 2056403) (lf 8707601870102859120652) (lf 2056403) (lf 2056403)) (lf 17114816747)) (node (node (lf 3557007381) (lf 131948912050192) (lf 3557007381) (lf 3557007381)) (node (lf 16912982188) (lf 9371900852629469298742) (lf 16912982188) (lf 16912982188)) (node (lf 15638241477) (lf 134150351650836) (lf 15638241477) (lf 15638241477)) (lf 3408159)) (node (node (lf 417827) (lf 16912449564) (lf 417827) (lf 417827)) (node (lf 13490495625) (lf 1117024657037197376) (lf 13490495625) (lf 13490495625)) (node (lf 110016382146554406048989228) (lf 129753513033766) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3440987)) (node (node (lf 26941055131661) (lf 138549069316126) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974726248130400632900) (lf 1044951123838697520) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16846315699) (lf 107214597963804)))) (node (node (node (node (lf 1597587) (lf 1135014319085289502) (lf 1597587) (lf 1597587)) (node (lf 130304007577771) (lf 9298113863140357341214) (lf 130304007577771) (lf 130304007577771)) (node (lf 1827033) (lf 6493920521460625080328) (lf 1827033) (lf 1827033)) (lf 136905641205973)) (node (node (lf 42334217707533) (lf 10603446288) (lf 42334217707533) (lf 42334217707533)) (node (lf 133052920774802) (lf 113254932676660) (lf 133052920774802) (lf 133052920774802)) (node (lf 16980353237) (lf 855771899660582926) (lf 16980353237) (lf 16980353237)) (lf 14093884496544902398014)) (node (node (lf 12282159239) (lf 900806791724777500) (lf 12282159239) (lf 12282159239)) (node (lf 175926223028284) (lf 123158993305676) (lf 175926223028284) (lf 175926223028284)) (node (lf 1908841) (lf 11409817642) (lf 1908841) (lf 1908841)) (lf 3424567)) (node (node (lf 1035927981128999074) (lf 1008918473160097820) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 15906611405) (lf 8265096221399022469198) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007368015970476) (lf 104465416306736) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3342701))) (node (node (node (lf 10000375941) (lf 13423370312) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486540) (lf 123156577386536) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 729161) (lf 8560036922513145774088) (lf 729161) (lf 729161)) (lf 16712130803)) (node (node (lf 5301739535) (lf 1135001672419213328) (lf 5301739535) (lf 5301739535)) (node (lf 11437512780695877238806) (lf 1008922871206674484) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101304993) (lf 846764700808478740) (lf 15101304993) (lf 15101304993)) (lf 3350935)) (node (node (lf 10478164980977407000588) (lf 900814488306286620) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125908377215173) (lf 138553498501216) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835899561) (lf 15973220462) (lf 136904835899561) (lf 136904835899561)) (lf 3342663)) (node (node (lf 11342766245) (lf 1144050653250650140) (lf 11342766245) (lf 11342766245)) (node (lf 131405532717255) (lf 14161117196) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773485263) (lf 134153170223166) (lf 140203773485263) (lf 140203773485263)) (lf 3539321))) (node (node (node (lf 13356032135) (lf 16644595832) (lf 13356032135) (lf 13356032135)) (node (lf 7449600039) (lf 113261241024556) (lf 7449600039) (lf 7449600039)) (node (lf 1007691) (lf 81373255860236) (lf 1007691) (lf 1007691)) (lf 16712114409)) (node (node (lf 3422724115) (lf 13690830864) (lf 3422724115) (lf 3422724115)) (node (lf 2031784) (lf 139650191573046) (lf 2031784) (lf 2031784)) (node (lf 1990851) (lf 6936777493816350752788) (lf 1990851) (lf 1990851)) (lf 3408153)) (node (node (lf 8191210140627843104918) (lf 954863182198259740) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259986953) (lf 1135019264605519936) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 8707709969688055742500) (lf 16040943819) (lf 16040943819)) (lf 3539279)) (node (node (lf 8560081976655523119240) (lf 1134993975837884446) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 131956429406412) (lf 134155385176180) (lf 131956429406412) (lf 131956429406412)) (lf 1657386792527921200) (lf 3539327))) (node (node (node (lf 2885804043) (lf 86863432089616) (lf 2885804043) (lf 2885804043)) (node (lf 62126769446953) (lf 9372026947921477763116) (lf 62126769446953) (lf 62126769446953)) (node (lf 9224371956932425629850) (lf 6936741460621285212172) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14020088513050675216444)) (node (node (lf 10000416900) (lf 1144024264971190288) (lf 10000416900) (lf 10000416900)) (node (lf 69823350956087) (lf 13690830912) (lf 69823350956087) (lf 69823350956087)) (node (lf 15906676901) (lf 846766900637040676) (lf 15906676901) (lf 15906676901)) (lf 3522847)) (node (node (lf 1466531) (lf 113254932676636) (lf 1466531) (lf 1466531)) (node (lf 5302214667) (lf 1144052852273938496) (lf 5302214667) (lf 5302214667)) (node (lf 139104396091627) (lf 8707709972986590625834) (lf 139104396091627) (lf 139104396091627)) (lf 3440993)) (node (node (lf 59926403964965) (lf 927828389891932190) (lf 59926403964965) (lf 59926403964965)) (node (lf 134704470204565) (lf 950362887414054962) (lf 134704470204565) (lf 134704470204565)) (lf 68727329415253) (lf 1597468))))))
set_option maxRecDepth 524288 in
private def p23342 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3cae30c84e09e53195c15881269e4f0b9418f4e9d8946121c3348e9c9e4b1bd43e9814b08c61a7a791c1271c86195a790c0fd091e182c7384f1f8f921ed278ec6f10f0a1f3a77acef50ca537ae6f5814a9e371934782c4af1e093c660a58e579cae0c8a78bc3bd01913c5672a83209e2737ec3da4e6b894610e42438e6a9e230f9419983f68e371f5438d4f0f8f6a195a3b6c7d50eda106a786c6470c961382785cea106453a462318e908e5f1cc43974f0984e20c8a783c7db0eb71ea43ad4f058cde1aba781c06b02513c0607c81269dff02746374ed989520c2c76c4efd860e375277dc6070cad12e621c848909713a7634f8e9d09713be621e8ef78a4e196a289c5130a913bd620a83689de714ec77684e09de303dc17781409ddf01ac0924ee5894e18ec7724eed8afe19cc3474eeb89f2063a76cc6691db2375225bc437096d101624f84049dd3122425a4eb18e4a1cb43ea87850dea1e0c758814a9c6f0fac71b4ee7896a043c3c3814b0dff1cc437f4ee586121a7a38fc7b90e3d3b8e244843b096a049c770c77f1dbf1ee43704edd8c1a39da76dc6430c7e138276ccde91d21396672c814a9daf1f243e386809dab19a41758e8c9da70b9475dc3031d753b46392872d0faa1e1437a87830296115425c4ecf8faa3b32746c2ff1d1a3a5272ace550fa53b36392831c9d9709c46944ebb894e122475d4ec98cee19d42704ec787de19d42fc4e9f894612da3cec3eb0f391bf637e8e9f06413b161f58404867b0cf420044bb89461dec25d4e618e5a39840a64ec384e60c92760c3eb08013afe3c287829d7b03a414c4ebb88763a8c25c4eb98282393637586de9bdb04bc0878e4d029501e66f6812680ef01dc00280789d6f126c3494e698a7639a2714c50d09e638a275ac27106353ace25480bb029d3ac620784b89d5f01ac1b24ead84e60c8a754c641095e185430d866f1d513aae07c8e7187ca39c2754c6ad1d4f16d42dc84e09cef10d41f28e769d4b3764751c31f1d431e0c74fc7850e593a4e2418e929d3b1dec74dc7d50fa53a66250858d0d293a5e1758e509d2b129c31d82ff0d3d3a4e07d8e789d23129c31d830b0d3d3a3e34f8e8d8fa61f54392831e9d17169c3504e73895639ca744c27306413a1e6f9867e9d0b1f243e34e838f961d941fd4e818ed21e143e7867e9cff02740358c128ec71d8c73ec7c90e851d963dc87649cf7123c73cc3e5085e0fec6fe8dd89cef0fec0938e758ec61f2436f4e738896397a738c3fb0eca1ee4737c6ed028139b628686ac9cd719fc25c8df39be61f1a734c641095e14cc27086770b6a1ab2733c3eb0c3e157c2704e658bf619fa731c6150c361382730c7850df91bae3e486ea9cbf126c2614e5d8f061e143de4e5b85fa376c72cc31f1caf1bd472ac7d50e49394e25786410d5d3946334867e9c9f04bc6ed8e4d8282392e37a87d50dd104de09b815e830b00d40c24e49893a0cf4201451d888204a228dc51d0a3610aa723c5610b891ebe32686ae80bf05ec3d782d10856147402f47af82f6067c16c86430f5d391601f80b49c871ef4720c7850dc908a604380ae83db156c043822903d902de047847e816702cc00380b69c7f156c0f44e3d8a02188a71dc555048138e628981c70f1538de24b840480bf017c0d041eb811607aa71ac32707160cea39cc7790e7138ce0748e31807e03fa717c5510af51a662e886989c5b0c9c1fa83389c5711142154e298bc215223d7c51d08551afe35f87ae8d6f1adc001415b82b6030a6e5c56308fd1e663d8879a874705e46e5439987460e6423f470d8f821c32361c6c30dcd1a662a785070aea131c3cc87c10f111a46348846d0d310d2e195834a9c4f017c2154e258a1a15223cfc179008208cc0c6478b80b20682383c4c70e0e1f0c3c547098d7e1e7a382c7c10e0901f603e838b0e120792711c179009214140c945778f3215da3c7c4c70d7e1e3a710c32d00b60f0c28b835a8ab3155c2ac847e9c3f156c0f54e1d8656012428283469c370cac024850506911e7622384068d9b1e743bc86cc9c331b2c70bc7b10e6d38560bc80490a0a0642709c79b0e031ec4380418789da00c40c34e118bea0a7a384c5770b431c243e087988b3f167c26585a09c1f1b3c706c7d50de9032e27e868e8193032400780ca956323440358ab09c17022c2ad81ee9c1318c432d8e0786461edc3dc87288a9b1ea43a3454b8a9a13242a54e0589560fac221842a987306c40d48c389c0712ac22584c286f3021c10e80ae86df0de41b7842a9c0315842e346ab8d5617226ffc56303d5157e2af855d08fd37f63be8dfb8f921d8a049c137012537e63b287b90dd937de244813f096e37d63758df38f921df2691c37d0719340e68181cb1a4537c663081cb18c91d76321863f0ce61382353c4af08561a9c23f46c18d821d72209c41908261a7a6f7c5f7053d172e2b081ee8b93172c26985c89bdb1bd43ea86dc9bd71a7c6f4c6fd0f0a1f726f3c117026a058a6f2c4f50a8d160e2c1859109c1378e4b882e914c5378604e80d89bb712a40978dda9bbf16142c984e09bbb110432b4ddb85fa37526ecc4a3085e120c25c4dd782be04d407f4dd5822a052a6e9c48507193746251843b0979373e2428dcd894612d621d84b481130214044847e9b9701140ca4dc982e206126e3c03f0161) (q (ReplayFast.packedGroup 6 0x5fc14c429b82fe0a6a0b0c4b102c10576258815c82bf12c40af46af895e1aba359c4af0d653ece3378e529d8f191c76341ed82fa07b271cc17b1c71379e2588de682c712c40b14faf86aa10aa7d6c14908c20eba7d4c56d1a793d2e00881049e8f11347a0c5410cc9101624386690c621012774c11305813b661f586211e8d39b63258e6c9d9f188430c8ea68a5b19bc3d743678a5a0d9a2bfc57f1e193a0e2568353085539f61fa8bfa8dcb1834372479989463d2a39bc7990e6d20963068f408f0704bc76c47638f9e1d4e3c287528dcb0f9424a82ef0dc91d1e1a78d2306ca39f43a746e58cfe03f474146e18ec60d8a25ac4a3096a1e0c3bf87850f721ef43708ece8803128c774436787d601b422088250832105409486e30dca1ea43c287470f7a0d9c32e83310bf610027d3c7a9082a1d1c1b44f839e261962767c44100da14b47674f41892a0bbc7c14efd825e3bf2202c43908093c96319865694df3ae4091482587d6110429688250cb6105c3dd87bd0f521e143a386e506ce048c19880ef08052096220806d0a5a1f1e0948e430cb51e9e3188669092a0bbc30384058f8e19fa16eca6f0f4e0b742258a6285bb0b74412866f0f4e394c17c8a59145e299413f84049e171994347851f0ace1762202c4051e820c6c79287288f4f209416e8a590f4e28ba775c4a9021e052a3d3c66f14ce2994294827f08821e9c7a083248f4f12bc394872b0f721ea43db87a70cb6177431685a30d5929be412866f05ba29645178a6f1ca60be42518a6504fe3c2a6eac1791dd529be251866f095e299c5328439097209fc29487831e721e1417c87bd0f56196c31685dd0b461ad2412c2dd14b228bc537882514b228bc16e8dd49f470dc403b4f7181de048a6eaca6f14ca09fc7a083250e521ee437084051ba93d061728a509c1303bc7624a6f94ce2994535827f0a523822373c6730ce2138216eca2f0dce0b74412c447089a112c4128a628e8b1ee43a248258946296c530806d01f23ba4411cee102451b9e37382dd0cde394c41188251ee20b0c16b46e794b228bc37383d914c6128c7a08a6a93931b843dc8729063d1b9e16e8a2f1f46128c52d806d1dd21dfc3dc86e10246101607780f9080a298216eca59145e0b7453786e70892272453146e7945e0b74537866f0846107c356842d1f4e110c2de8a5b14c2297c0368fa901f20d3c52e812306661b9c1b287310e953ea63378fac9f4f296c7d48a6294df29bc22484451f4d1bce39886f29f4f298c53080f91bb21dfc792c7b90dc237560918069116d29be7d3842d14ce29ac52d8a630c6201b429684430cb629843de80f90f0a1b9409142dd94b228bc16e83d914c63ebc4e4ca670cde37543d78fb285bb28bc52c82dd139229bc7928a6294df19bc6ea8fa914dd3c9624d8f949393299c5358f2513910b767da866f0f5e0b727daca2f1f4e3e8e52d8a6300da0f5c03b88b701663e8c52e4ecf9f1e04a237ac6f504d63b3a6eac4a30cde12e43bd87d50dea12bc4e48ddb14ae19346ea86ae9f67128c25c87830f0a1cb452b826b1f630bec1914faf87b2299c53184a309721e0c3c2872d1e8629aa7d6c2f11d311f4e3ea84a70fa61a7a7d5c4ab1cbd3ea621b84af0946299c25c852d0ef61e0c3ea87850dea1ef432d8f9d0c5a106452b86af0f5e0be44e4812f02953e9e52d84370946299c53584b90a5a18c472e865a9f4b1bb476f81229f47027460a4e8b894e3a2a7d0c40d1bd53e7e17886909f3b18cc32d47af89620c3c3d747418eaa1d021fcc3e507f13e6e04e8142867f100419e833f0b393e6617280f71f2f3dac1924f95895605942614f93891e3e4607c8e769e3312a478c4f8f8832196a7c6c6eb0e4d3e2e17081409f131d543674f2d89263cb27c3c5df0f6e1ee43d24f85888e1012738c48f1ce13e0e07e8e709e7703f40a04f25860a18c4254810f08823cec79246bb80061de435d4ee7891204bc2548ee69f03043c0934f5780d204a26eac2f91ead29de04e8a76861712a41858dd49dfb12a477e4f7f8926027406e81450da31bac3684f7d8a9a1b8a704c441060638227a9c4931ea51da63c287688db31cc436c4f7b82463de676f86d28eab1f543aa4f7784fe09f445d4f73894e18c47b94e1f82fa387a095c6e101721ee436980da824704ac20781229eeb0c240cb4f738b4e17743518e9b0f413dc63208ea91cd319947638e689edf1c6c3924f6d88c6114c0a04f6b824e3da676f8728880b0fac2024f67881e10341604f6587ca10cc07e860b091e0fea19ec3eb067939261f58e489ec70d3c1b44f618f0e3d7e39783249ebb0bfc18f4f5b85f60c6a7acc4a309723a847934f5784d63ce27aac7a90f4d3d4e04e81449ea312842c6868e9e9f190c29986649e9b10ac332854106b53d2e0898ee29e9312843474f3989463ce27a3c33f08013d163968f4384d60c0c19144058c3a10127a0c26b06063c2a79fc72506453c0621a8f009e173c2c7744f3d89421a5279dc7d50e4a1ecc36e83230cb606ec0944197832e0b0279ccf0b09713cde13583229cb312a472c4f1f8c6219a41818e8e8f8f195c78f87c69cc312a413880bb1cc20c8279ace850e4d393624a80f71de239340934deb894e37aa791c4411e453cce78986569d1f129c7474f3185de181c7354f2f8a4e0da2796c09d027d) (ReplayFast.packedGroup 6 0x424633486e4a11f03e43cc508d821e422e07c84a2a11303ec093430b86161dea843c71b0db93ace0878eb2a10b0cbc23f508381820522840c30d1d6541fe05f83b29dcb19a47724ff380d6149c7f9507d8082065283dc6310cad41e627d90778aaa138283ace5d1d791cfe39f8739066d40f605e903d076141ce05e80d4a0e3169471a45c18e761c0a2dfc5c10b7e13821a3c4fd068d196631986588ecf0d6c21543f787ee1d9c1c9506f9f060fda836c6c90f7940fe81f81488ba737842e98390a0d702ec0a650698a020d12833c6ff0f7d419675f8e9ea0c716342c48346a0c3020c057505f8cce1a3a82ec6e70d1d416e3be8fc98dd63a147e4505988be0e42329c74f0e8a194a82bc12f0281415675f8dcc8aff16242bf5053808614041a45051869e38d27eac483085e0ccc7ea504f817e0eba2bbc4c70aed4136337904b8c821ab2824c5670d1d10a62588429084a1ad40a9847ea08f14fc2704fdf8e8a1d3c7ef462b869e18aa822c5050695410e2d186b2a0831d6c3c0503f882e0eba81ec461029140ee27990398aaa167281bc3330e8d1f5622187d4a06b0cc42fd8ec0a0671b7c801c09d200540c60898f00a05f0c3c0af4f339e660fea816c3ad1e0e1a72815c10f017a04943dbcedf0f6d40a61a780bd204e1eda758ceb107f5409e3a28368a04b123407d860d07f5408e19880ef0805408621f85fb08120cc47f6cfed06c9407e23d83a8a03b193418786b4a0370e4480cc7510ddd3fbe7f78f00a02f151429f8346a02b014403950058c624012809c0732023004407f500f817e32b2806c75b0df5402e07d8e76a013049c803c4190cad40162d2869ca007124c3758723027e4006230838c9fff00fc0574ffd9cea048a7fdcf650c163cca7fcc45f0d393a46231869e8617383474d8e9106151e9e22087a69fef19a47fac6310d393fce7f18e431f393fc600b80fe9fdf1b0c3ef47b78df21d643db4fed882e04a27f5c4471f0a18740778ec1024a0cc420b83649fd318c434f4fe78b661a8a704c5fb1c113f967a786e70d253f8e08981289d3b18c474e4fe1869e0eba7efc6051deb149c77a411f84ea036a08cc11f02313f76087812f02913f6e24186051bfb37646fe83f68d0f1a1c23f4fd989123a7c097877b1c1a05223b3c7510ecd3f5e1d98f070d413f561fc8dfb0efa3a7a370c48b06661b841fc4fd3875a175c7e8c6c10f553f3e1a78f2e9f9b045c0104fcb8cd21a7a7e4cf6d0cfd3f1e2b685da9f8b1f2c33f4fc38a020d1a7e0c34f076518ae2d483b28c4b18ac26686249e1f10d4302848d07f639dc6fd84191e1d3efe1be83ae9f7b11841d74fbb9d3e37f41fd4fb98ace1a427d6c66f0d61375e24980f91e020ccc6eb4f8f8d761cfa7bbc5a70d453dd627b83469de73b7c3a784411f1e3c02758ce750249194e75886529cf31d3c73c8eab066217ec2044ef180923b8e28281949da3397425e4eb1882a0d8a755c5270cb93a5e3bd84bc9cf31d143a7852706c6105432d4e678cde1ab271fcecf0d5938d61be83ac9bef1bac3ba46b9808e0d1a053c6b9014d37b62d383090d45375e73a83f898730e5423f46b98d721b2a3eac49709851f2601c803d08051f0e1a18ec08f8316a42ed411982320082299c5331de51ee630b8e668f6f12947d6433f87d60cfa03ec4eb00f9128e2518ee28f63128c76847a9895237b23cbc48f1d551e362518eb08f13128c6fb47858962375a3bcc63b1ee91dde2418e788eeb1254778427784ee3dda0c2c4f103091dce24a8e968973128c25c477182fa38fa398c4eb1c6906be0d78c38830f05c40c3414d8952053225ec4a309790a560bb8294852f05dc14b41e582ea079219bc327066d0ce6193833886770c9c19d43af894a0eba1fdc3e507f50fde1f283f68d3f129c34f4149895205220a7c4a9029d1a8625386a08d3b129c34e46a5894e1a921dac4a507690ece25283b2875b12941d643b1894a0ec238cc7310e311b263c286c88daf1e1436b46f18f0a1bc23a4c7850e911ae63d886b88e6b1f0c39a47518f521d4236ac7a90da91d3e3dc87b68e2b1ee438a473d8f921cf2040c7c901011c8e3e4874e8e271f2438940e38faa038a385c7d50e151af639186bc8edf1c8c3cb473b8e461cea1a8c77906a11b163bc86c4898f1f0426346b78f821ada263c789098d1cfe3c684c688cb1ddc232473d8eea119220dc76f08351b6e3b9841a8d931dc420d43518e7a0d4235ec73f06a1038e36d80e281031b2404040038d7a000a35cc6b90005066e0b9819a896f128c25b4fb7822a052e254814a9db317d407582c705390cf6222849d06791a8e25386a29d7b18cc6ee4e6d893e3b6272fc4af1cd904de258813682ff05fc75e478b895e397a0f5c17d03d505ee0bd878a9c1705f47054e1182fe38427dac5191c0137fe0be8dfe9bdf05fc6f745cb82fa172a0cac1790329064e0bc8192868b0cac1a2434986560d222fcc3ef0bf1063e0bc818e832305e40c8418d82f206320d1c17b034506960bd81a483cf05f40f344c38956130a0d0c17b0341067e0bd819e833b05ec0ce440987d61022201c3eb0805101e1f5840687070cbc1c14085810a371a1a3c32b068d0d6e196835a83df05f40f741e982fa07a21e2c4ad07891ad625786b48d5b12bc35646b1895e1ac214fc17f053d0a760bf829c8533))) (q (ReplayFast.packedGroup 6 0x3baa8b3c4410cb51f1e22087c6a2cb355482b8d7aa2c718cc3188ae895532aa4303860515412aa6554860b16dd458619683ed0855457e2b785daa2bb32541548c8a9b37364c6cd83f519b144d61f2848b0e79202e404880b00411fd63fb87f5004144ce8718fd10bb9195632a840d0cb9207e3518f0721c5207640e881f0041449e2d285daa18b122c85750bf8c9a44d2185c4890615429689391329f37124c7cd4eab82264292370c4310dc110de21b8eaa9cc30c047304659888219626f6c63b1bd9415e0f990c49fc742fc34d90ba9fb710bc7ed4f9d88823e7235ec4411fc50fa6244905681c70fa4071432986521af21a8c32906a1456e280915aa22b19a474a40b5810e02d2817c03b2229409608e902e830b10d4812417182e20612398c02f0e613a06221915c9cdb111473646b19c0a0eee1dd8e210a2e0f642e3464b8b4a43fc35046478c96191c7648ea70d6138ae1f58e2a9ae30d3c1d643bf9c0a145c1df85c68dcb209423186e49a8b01ac08f4c4386fa3f8261fc60d1d0106c622184971d8106be0d88c43035e35140da8c3e9aa706048928215226d310e0d88c431aa606ac6b85157839e455a2ccc4470805155e8a285990aae1ab2341c6eb1d0a3db4341515d892e100a8adc3ff0691411e29c90468f2f10d43cb455d8a1a15742704fe78dfe1f7c7f341e7a1762b7a0c8c1e703d2001c0c84a1b817602fc50d5159864639543514191899606428abc4f9008206428aac5f3052d453e01d8190852b17cc06f82948f8f043c3e34bdda29e2f728a9c519033d453e8a784af096227b40d0c30d1619015602a81a088cf11cc23390daa2a30c1417f89e2a29f12bc2588303060227e28a6c04b0335141e283852ea297161c270417b8a3205ea10fc44d00e9029601783371c320292014c0291b9107ae2ad821f03d500b60168dc8a2930ddc70e51478b661a828a2c5550b31450e223849f0c3a3b021fbc43107ed450627984fb0cc944fe21b84bc8d33138c34c4653887a149c329513d8fb61f743ad8ebf075a102c74f513b9d463a7a86fcc851aa2085c6cb4c3da1be07a205ac223008202d261bc3c90b8d30d607f8402836f13f42808690836330dc0db81b1037630d261bcc37037206b461e4d43a27644f46ce4c379a8630da89ecd570426322289dd13b1ac60824647513b840e083463c5139801202c2896d12d1a9e320c1098d80a25b44b410081fb18f144b68968d62a24b44e48928c7f03fe31d2892c205224944e66468d5f03fa35fa89bd1370402084c6a65137990207ec63b5113800e444a89ac83110663c32899c8b7127a027452e51318db21e1a897c09d01b944b664781fd1b0144ae281818ea24f449c894c0a30136237a88ec60b2239449e444809f12d5449610b8d4aa24701040c640cb893e18840658ec0a2431b7c375813ca23f20c44198ea6a23b3d9407e876b0e320ada88dc2a919ed44666ab8c79042235a288bc56103d1350e0d98d42a22b07340c65113802e041a790c4331e41444627f818e828b00fc083413d827a11540a2510f893e1624310868ea21b0ec42288e9ea217121474f51098bf60cf2883c0870161441621d806b097a3b847f150a98f2a14ba77bc04508113b4602280490805392626585c686170c2c74f457f8d2a15fc3494e098e9e3b7c70442bf88723b4477b4177888a0cf472485fb01de42a20b9c17302ee0afa881c4871d3d0dae220852700d604a47be836a88b311641d751018882049a7f9c4411fe538262208e091d7943fe22f83aca1fb1d3c77c4e099c12049a854c633215143de76090f71d8943ee6ef8694a1f33b1476080e921ef011c07f4cab817e32aa71fc03f0086100a2bfc66f0afe38fa87acf0d0d6542ce02090b2a1e7020c06350f1890e3732877c67d072143b604585ca9cbb3af472e8400a1d704d408b815e9f77120c7dd509b821e128a7dcc4a10b2e1a523c4c42f091e027474f87890efa11843918dfb07223ee41fd40998132426a874c1130945439e1de83dea1cb00dc05850e386fa0ec2870c23b21bf090c04381eea1bb110480450ad888203dc305848f21593fee2198ffaa1b7163c34a50d98c1625ba7e6c0bb04ea036208dc11b1f99435e0358122a0db41b432d50d581ee330a851c5672145434e08190d29f0710cc7c183faa1a703e46614f91891e044c7c850d1825e3baa867c44100d63f8a76ec0fb1db943361c1847e87ef122c19983f6a19718946a0502b869e40aa740ce8107f51c5e33b86b4856b0fec38b82b4a1931d541d850c783e6082c1038d7ea18b07ec0ff8d969e9700147a550c3808a43062818194a17f0c344f150bd8b4e36f285dc307061227e203cc10f00f23baa85cc047069540ae035902aa16f114c74f45118a22143c2154ba9886a110421d8ba8a12f13d484b50b583f6081c6be50b389fe08dc0ca4319896212bc18c50b18226049a857c33307f142b63188f32a15711043a78edf0cb610640935075888241d276ec48d1db942a60898f228e2f1da438b50a78892130a62bcc57182e034c64e5075890e181c83a8e9ea14b03dc09350a38b4617c2850cedf1e0104260348122820704240048102a13f181432b4edd82263b7284ec00700e53ee62fd8fb8894703dc251509b813a025c19b873b0005426602080aea12f13cc3485095821e128a849c0f91e1d) (q (ReplayFast.packedGroup 6 0x3512917c06b01b540fe1be80bd207d11560a4903d08aa12ee3aa84baa21b1bec706875b0ef64432789c60b1eca3c4c32a5187890a461a916cdf507d13b3e337910f1d9e3b1c75341978c66065a915c5a512fd48a607c83faa44f025409e522581f22a8200ec00b003a03fa911c0f9160544d62fd907a87130e2489a52219d8a10242228e1c8c8f191c3575009890603ec3059008a43f17ec792521d9d1e486e904831ea36301140834de59cbe46c46f2868ea2b7011c8ad5213887a484a833c50506911ec618f810f0f613f0e8338ef88807100c7e18ec4a4330d3c89f877b0eaa38d2832d0650e59485e022818ca42b03e403c5213893e39e257cc2571a3d2b1e5638e5b15f148463938324a41f30cc68381ab1a19243e21c890ea41b045417e814e921f1c943968e9b1d7e243a905c2e51e4e18c474792098e4e481e3758f6ca2eb0c148ba52058f16108c78252038bf638da900c12f01ee01e28ffc95301f626ca1a5c1b7069547f617c8f1aa3f719bc7a851d5821e47528fcc30d029947de1a78364a3eb03041da4197822a0c1c0cb51cb8ebe1bfc0a4506d888218cc83650b788da472a78ecf1d0d01134e269859a987f123461f402180a2008284fc433213d3fa64d8899706662682487d0b71fd11afe1388273121d184e38886bf0c2547ce26387aca3e309c406d4343868610228f7c0ef215547b61418320a3d703246504f198b523c628f4cf690649479e71f80b0927309ac49c505984e6406637e814a828715b424a809d02861bbc37987510fa241621c6c37d20320e328f2c439220546d613e8324a19710f4293834f07ca41b21b5d0cb06d62a62865c36b21962a4c21c91030f0e1cbc18091b504e2230a8dac321235f0bac4a750cb86d61f5486591738c0a2a42865c6510faa432a7e8c1d10f3d3d661a181b086d745cc1b58b3f06023d644bb4e5b85ca396a5c6c4551d3d114622f845122dd0dae8d79173171a0dac5924f8185ca25da1b5c3d3162e10f4293836b1fa2195459c87bd01f63e027e8c60b16710dae1e98b1706d623aa5c6d173235e2e345924f198bba3f441d94ba3860209cc78c436b821e0daa5c6c3d307ae0f244878b8d1746043c8da5173860245ca8f1cf5f0f7d3c3e07d8f0ea3c31cbc3b5517385ce181c18f87290e9e401c8b984551cb1401e2079006a37f476414191bea3bb0ee421551afa35e2a648d7894f05d6475e1798d32a35f475c8d78976a3af475c8d791dd167d38f62018e3d1d89475e3ea91d6a3bf0c040a651bb866246ea8e1cd29186606d468351af860246ba8c7d18f0b8d46be1738607235e0c7c394840f238547761808f58a3b73e3419251d98a4e10f43a7865d082a3be2730c12f1cc11b06360872ca3af47648eb86510c4a0bcc548860705ce34c28eccb3923af194431282f323ae181469882eb05ce253a8ebca991ce225da8eac12f0602052a8e9c27f064939c6219860b1ce1406e04e901b1f3539c609780fd05ca39c232dc5270c66196a8e8c6d90ed5473e6448c45019a32b28e6c64f1f5d472e18886aea3930c5469b506f886641ba703ce070cad471e2b28382a38b0a0c19251c38e9e401a8e0c5271f3946fe39483249c6f110c71b51bd882a38d272bc10f1cad42be36780da8dc3122c29390af0dc237ec20a87b51df146ee0778e80a373110c71f9194a06b04643248e828cbb1d3c3a2865d206a0d8a8dbc729064546d603580bd069e1edc28e4e91888218c41828e90a2e345c43da4fa7813e15bc1c847c78f8e3e9c3714411895210427c3cea70d591cf632686ac88230df405e8f870292104439e86f69c8701ac60a436b86d6390c19885fb0361390e220806b0a4e04a47218654987f03ec61f51b383e6358a8d8c4f30a8d395e1388e56a35f12448b951ad8eaa0ed28d5c63308821c94394871b0e9e3b7c15e8ebd0556049a8d4c5270bb9469e33790daa34b2c141828b408c4701048c044df899e137c3114f3388663cca8d1c08300a2030a8d0ce9b0d4541160249044a33f178c356519d836e0d128cdcf7901b5466602281929d23195c3d98e0d1d363a447755197808a460a7b9c0e9053d192632786491bbd067e2938f72833b06740cf805d0a3546562218e371f863a028c9c7b31eeb3a6c6f64e2b812207ba1abc3571c550e4e1038d68871f0e3c22883929ee709d47b9437586ea3dd28c8c4ff0325463e26584d90c45463602880708a031404021834aa31719a45a351898c9a1aca20fc41f08fd461e1be85b3227a1a8a864c37d017e43228c2c6072011460e27f8194a303140c0c94f819c823e028bfcd811afa081c6a7517d8cde1a528bdc23b0ce630f2854c4ad06a638aa1a8c351215145e6567806b11a916062c084e0a17302ec13480d8a01310e474f877f0e9e3b7c80444fd89fa42e26fec3331bf90f8e1e2835307c50cfe222833ea2ef118c0a6517585fa2b7a8a8d15113f145ce173831f1cb21c9c23191719d0a45be17386070cfd45b613986310b4e0c0c8ac51698b5240347e88fc6a01b16a48714f359e6a0c8272bc0bb0602395c0a74f8786fa02f40a4900d075d196e7c3865a9edf0c8c7b782bc9e53043c31883051e52383474d9168a0b31a0422990589e531c94794831ea2d7193c1ac8e049e5311043d986dd1e511f4e318830506463c6439284630fa545a61828fe908c6) (ReplayFast.packedGroup 6 0x4a9e10c82051a254a960f880b2a5474a8c10882051a1d4a8e68d81f71a4d1f1e6328c6d03f2318a2d0c10f0882149c03587c71e0507960f284ed0b4238ba5cbcb97019e3f82950c06b0a4e0c8c94fc7290e8a3b7c1b4c3691e0546ae08991aa8a3b0d8428e4a4d84fa2932360c6c106394a760898e08a5373da418d51598dfe1f7c37d875b017a16948ac45c189e20ce40b8c5c102e11d863b08e2a9def012477b5299a04a11f480e529780d6035208dc11b08553f5e2d98fd69cd319047344ff984e2243c191467d97e619f45fd469f9eda1a7a6b8c4b70b661dec3aa8e9b1ff235c21fcc0f907f14a561828ee6a343468420047618ec21d5482847638ec61a028c2c49501ee4612949d04705ad48a624792289f8b1d942318fc4a5230c94947cf69024549f63da87bd0f7e1bac720872f24f94a361988364a4fb03dc09e927d02453e967d2813ca5170bac192503f813a40fc3679072a513025c35b8733067501ce01b8073001e02c209fc48f01f204fa943c27d01b54086249809d1a453dc67b89020a50b127c23f4f2d81de3cb2941c5110a914a0613380a6a4ff377c348506b860241aa93ec0d306490e667c29143008e187422383eb0cca0b5c27b8539202e1b9c1cc868e8fa7043c3e9527b8abe411a360c6c1076146de76f91b68daf1b5c396527989ee1992923c4c90a1a18a433251998a064662273c4e7248d37861be8de1075d48e66dc8d8104b235ca7fec0f900da3ff2411c8231d3d3a8e7518400a4630f7c19e83e0a0af03bc71b4f63802600640634f19817e3c62758c2711219023604680c69abf31940668c3096f70c0417d89e2814b0d840524b6d840a3522269c4c909a52a9e5548b7b16da18345534d518856157c91843838abe0edc1c1454b860a04bc33482eb1d1e106472c445d869e129421f83e501f2123c75881250bf61b74371876d0a9a18b47b1851f0cc9113e0898eab01ee0b9436e86df0eda1bac22e844f0281143e0f491170d590d26287851106de0d24223854a9a97352c86390571af1352e6a88d5f03f2352a8cfc435025e03f403c41cf839e375279dc48f1e75393e17284891c9d0676115902e80bf017c0ce402d89da085c0164d5b8936356a7e3c5a50cd23f1c3d090df8eaa3a6c86f513b8072041a745c6691d1544de3c3872f1d853a7621c8e9ca03310ec89d4fb78e5e0c7a6d4c301025e0bac80c4d618c760bfc90e4d5b8cde19048cf8ea90d1d35663c38ce18e5e3ab2664cdb71ac607fc6c047c9887648e418f46fd8dfa3eda201c7c90805331624b87c923291cfe07d8ffc8d670c9c39f42af8c821aca02fc2cf00bd061e10a8186854b0a946d48cdf055e0a8467042a5854a33146b082ab1ab1331615182b11ab50a966628cc7054a332266fcda919be0aa46744da985660ab41538da8a24b449489b8219040631c20d4ccd103523372018c031006a33ba93bc11d0d6a49d623e81629e0710fc781405180a243ca939c13502b93ff67fe8e2aa07f1d54706812f207d0e362498e37036203bc198838d027938be0ff8e2ea4e30b0c14c526f99860a9c6954dab9b5649bc66582a31ab949be15682a119c536ae6b18ceb054e36aa936cc4906c236ca935c35506f549a60088017018d039e0738138933b120c24284891339499e21c8fd8a26344c406c4e659cca38da932c03b24c713e40c9526187e20fac08346878d1a1a1a92fc5f5053549761388fb09e57127c8878f2b0d1d496e04581eea4b33d9407e876b18eb1bcc09e4207840e31d21b4c40f082e0da292bc7551d36456292ac48d05d645d2901c0ef240546f62de904ca1bf46f434e4207a4aa437c10382091919437e92a8c870426437a92ac215042e082c6424c75a4aa31d4639821921bd31d61078c74a4ab355463b820d1abd1d9e28d8766a4a719bc75b45638c760b020f4c56303d1494607b87a8a49f0df405f83b11bc33e246f0524d893e19bc347524b81ce03fa8e5c3eb07de18a27bbc3031eed3ab617d8eac8d6b193435a515987660ec420a8ff89e0f16cc181827122b1174e1278322829b053c0a684170832118423183b51e0e1a920a4c37d017a124c04e812f0292472c37b86fb0e461b542e95249804a138c1c5924786c20cda88ac2ff1e2a44527b0c2831ec23732922c4891d3d45d607c87a8a2bf0c447d951519d5247ea5c6c14f029a103c5c6510d8eaa38348af503d8df644343ad840b07653ef605e8e0d0eaa3ef417c86b30b4640f23e1c61f088e1f0a862d17522a138ae21890c48acb15947154f4d9e9e3d327f5c49f1fd53f7e2188fde8d0712543414e4d822639326ebc4351bad3ac621a8eb080fb05d403e51778a6e1992209c30d1c1a45dc20942fd85fa0c1457b5177817645da8e5c0bd23960ec2921c45d0ed94206281862888273a6c706830d0826420263ac21118e90d0e27d8628832b43041a18194a48319a4340523f87e20fbc14e51f3a3e61842325c6a3082a192a91ec6410cca150c16b5041a0820eba91dc30d228d3ef63aa8e0d017a053c0a684171f7948e675084bca46f03346254ba3821e2e8a842c3ed210948d61008d7ca4670d6437351a1a3421dea918c5170b8d37ce6f98680a3df09e413e8a2e920b03044824e798872149c25e877f23de39e28afc0bd207909ee13d915e9deb01ac77a503da07a105c1d94d458176)))) (q (q (ReplayFast.packedGroup 6 0x3c1c4e54413939a22f405d841300d642ba51ac7d501c60ce24a4ca591292299449e88b705ba28d416a8a66946b18c478383d114bd28ce07c8122945f347c650825d049234fc2f48d28929329642d385cf04e645b408e869b09560a2c533844b0c8a36945fe842b128b0ee42e449418662408249dc2e5064917962f28dce917f02746e78df502791f1e05d8fd88ba71dec3c3871b0e5e174c160464b9d361d542d2864a8f6f04bc1728e588ef30c142d29159017a053217bc2f714b5167e78a86a085ef429c3bc849b0b3e0bdc1e98a7501663bfc45f42f794b2167c24d82eb05ee34ca2cfc5cf07a6126c2cf89491f5225023bcc77907b2251a3cfc6311e0d1e46182852e8ef30f641e98a7301663bfc45d43398206330a0a4c10f0291038e19c80e28edf10fc77747678602495239fc30f23111cee05e834f021e1edc7814739887e01ac8144195822606520e6c0bf03991cce71387668e0b03e40358e2b23a244ba363c12f0f2d1ade005801d23291ace09783e91c96052a317c645085517966fa8f9a8bc3044c3bc44e78072404a015c02b09cd1676035834f017e036c7c483b28b23044c94d8f028aff1bac7cd456f860e115a298ce2102c50a3e3dc86648513145c73142778592454a0c7d04d0cde3ecc32084af145e112c52c828907b20f4c298828f04ee197c30d818f05ae0b2c16481af06e210ac5fb8be5035a2fb2144c49b209a19bc32082890cbe179472f868f0a6216442a4428980ee3ecc225904d0c82199430d818f05ae0b242b78289035d15be2f48077035d14c624d844b0d1e19942f0849b08961a3c81d86648a5f04bc21a921481c7038c49d45098876131e0898f5688bb450c30e849f036e3f9222bc49505de494209cc01b003e04e4842441b8bf6494a1f3d11122561a421d8c06914dd0d062228ec11d8a0d043c2433981ee0ce21d2c0bd221a42ba1c3c48f22e90ce607c8a54852b01ac22e429380d61cfa143c12f00f107860b287d4839b01ac8cd8f02838b09c403580bf06fa036c7c483ae8383127c337857e834709c405f834f1bc106560358f0304e202fc8cd4175817e3782079c641209a19bc225849b247a1a3c33285552282143461b859c81c703ec07b89448067126c25583110536054c178810305161a542aa859d072a11fc5f98bf105462f22013c2710b66493a011c023004e08140fc82031a0a159c0f8803319fe34b469081cb1c2900ce683803318d237c470a4033a0fa1e7c2828d028047009c10281f91a0a07c401980231a0e038c63292ad1a49038e0e581cf0f3e31aa011c033004e08140fc8d0503e2008c1b080e301e61e7c0c6803b182503ce0e581d11861038e67e91551855008e0198027040a07e4682802301c633f43cf8c6481c7008c06cc1f1050d008e01382051a0a07c406c8023005603cc0ba80e318c2418412b8c9881c703cc0ba8205039a095c07140f3840a07e467e8c31038203cc12b8d0a81b3009c0fc8d0501b214240ca81cb1a0a036428481c319f1036601381f91a0a03640ca81cb1a0a341a0caccfd037e342a0bac175185a06f46154175838a073467c40f383e233f46328c9d0076418206cc1a7004e08142a881f902ea34140f0825704b2095406c80e31a52073468340e383e230ac6098c170082418206cc4eb064e012c0ca87910f261e5438284c70d6e1cd4362914d07ce139c19c806f02260a4c31b856f070e10d407980d90d9e1b543aa80e30762115c1a8841a832b012c27583270a6214bc2b784e70d661ccc39d862f0e0a1adc363914d00de044c14980d9057a1c7c36941078ede14ba019c027040634ca013cd050ace07c467d802718ce344c020820f1a1e072c0c64027874a345c27581951a0a33ec2b381f118da00cc0e881cb03a630bc9518d0f1a32009c3e38107255100ce68e84eb06ba06343cf818f000a0024022803b18c6132426684f9197a30bc1c58d1907ea00cc39987050e1a1ce468e8a33036634240d182b9058a0a546884a3394660cf451a41078f2632f40208106806700cc71643a59a0a33ec024c04903e23b8a0cacd0519f606540e583a4820f1cd408343a5832a341467d81f1074a073c68c43a59a0a33ec0f89217193630bc6828cfb03e2385468b8361197a448c631838b24921ccc382818d001244ac0c78d1d099a0fd41d287398556344414e82b9058a34240cdc04b0a1206cc0cd43a5955e2ab424e8ef6832b341467d856703e24a8c3e38041031a07c46828cfb0ace4a8c3e380411a1e430468e84e9193630bc0ca83a309f2141468c8d170e72041e01583610672139c1f98385020e005c722419583e2341467d856725461f1c0208c9b185e32f40138d171c3a419c1d28194804f07c46828cfb0ace4a8c3e380411a1e430468e84e9004e1ce639c879525514ab627c907ca553069c0df81d31a12346428483610baa14ba013c02703e2341467d856725461f1c02090c11a3a13a4716836103a6346264dcd0519f6159c0f8803b25524a8c68787c725560704684824d20c2326a955c1f100760632954cd0519f640be0f8902ea2ab075c1434513838e144a68dc1d90cbe0b7a06fc0df22a934160ff8d1e98db07c4895850320fa31b40e592a298db072c3e34c679a36319c631820318d933fe67d8d05040633fa953c1d705bd34be01e83469a374a9c68d82011a5d) (q (ReplayFast.packedGroup 6 0x3fda09cc0bf197501860308811065a12ac03088430ffe04bc45d884b086a123c07c850902721fa43338411205621041e9883e8a131ffc45d884b086a04bc24d8863104a20b222ac83f06662102030c06110a2217c006801f0896220c45d810108aa142442b844b1106210c006801b002a0f5c1ec80b10fea212c1ef80c701f202fc62a450991761f9c47187e10fde1fb408983d91bae1faa22ac85f1176112c441883d1086136c26b85cf08aa170c43485a50a121f9c47187e105fe18ec0898fef0d4514262d2800d003e040467a8a2f0fee03e441a44559176190440188b50fd2218c3ff884b02160a0c092928a87bf1ffc04e8840865b01844284125a1421ca206ac43b1d5a3a848854061824a217c42187e90a12018443180d5102221a43208fbd0ef629da06ac4550cd220542d9848506fa44f486f869d0ef6103474f406187be1fa4259884306560cb41ed844d0a820dec03080bf0cf21fcc40a8817090a10bc3f88e9f013a1e1c36c80d48fe70cac8a18679104237643f9877b0f0e201488686d90b46035406d809b04ca29744134821901a40fc43b47f3a07e37643bd8787221a1b642d1907301b6027c1328a5d0fe50f7e25983de8a13217c09285088f3b09c492747898f120274170813c8a1321042428dcd0efe3b7c28488630656450c425842f09661e744198883089a0f6a3ceca7f2161142642187e9090e210441e8a770efa1bac3918e850ffe0cac175809d20423e6c09e846301de19fc2fd83f50f3a212a22ac0c10b660c3481e814c824b049442f43e1817a3282092c8430fd228cc42b83e1107e29dc3bf8edf024a20442d48454824b10ec226832b065a220c41981130a1220842a2837b00c204940778599109629fe07c87fe94fb169431d869c94f719ec7b643e189660d741f04a3387aa20fc51987fe94ef0cac8788a7a94671fa424484b70efe3b7c0358a771466212a53dcdd910c6450c4254a79818247e253bc32b001a007c07f8599893a1662539c2eb248129c6087812f210529b604e8e4294d7168c7e04a6780d24a1a22ac10f017a40f422a4a65888a298624f832b001a007c61a4a5d8b1e17c2529c11320d929466c08d9d03f236da36bc6d7064528d61be834f209d252e74090c3036125262598168928f0c3c93b4943823a25060b78160927f0c3c3d7811d24e922f62178dfc903b354c89248178656003400f801b002a205c8a1881c90fb11f43474411821e1042405c641216d200e32088bd11691fd6006801f003600543fa880b0fc220144018113086a3c0c03583330dc615348fb47ed8fda0f5c3f7487b865621f48a1887a901b0cac006801f003600544059143101923061878fb2917b3ecc0ab8e7291770cac006801f01fe3a0245cc43505ce30fa45bc30d233d22d6255844b22c107560ea9264910719142bac4b1023a4582239c47708e610aa014c54f09da15d470980288fcb44c474f47e38b522d9a3dec49f1d811ce608787388b03162c2c0475d889619923a0c2ef080203dc82d46ab83a246022e9c0cf182511768c08664875f0d3c199837d23ee1d041d7439987320cac8a144138a8617c21ccc44708b90bde17f863b2342100408985d2831f09cc2cf41298fb61d6c828403394ee22f417b8a69127a00cc52c88b714ce044c31981290bf63c8c07b8a508253063c53084430226126c70486ed0e521ef4760812922020cc417086df0d22400c1cd8a5c831f126c7c880f9206217ec36e86df1dbe3a6c375872902520b84929869314d6199c74a41299eba04f48e28a6b214a47ec53240f38e523ab2071c113025100ce7398a5901c60f641e680331106251c4a18283145e252c7d98159146900ce07183cd093639cc1ec83d3031e22e445d87e30fca2964255828b05f609cc2d48d9f1b4a054c2e486ab01e622d41cc866f0c2a186c019418f94b202cc0c7875d05062304209809d1f6605641458cad017e29c23aeca7f14f629cc7d9809d02b225220c7c2ff031e0c8c1418a64831f044c39287270e523a6c37587231dbe3a547808463031e28bc53e8a731282450a0c7ca7914e23cb47c240e394b2044c071875d05ba220c49f91ef0252063c17f894a8ebb450c7c2804706561874225849b003a1d741a38f9e81c7294c53680e302063372536ca5904e222da529c11314b209945298883127e04a417c82ff1f66252a529c8b704ca044c52c8a5302520be417f8fb314d5294e53684351f32294a53bc2f714ad1d768a1861d0f861d741cd853920b91d768a1861d0f860e6c332875d0d1d29d630e8692825301ac21f91b7025128d6145900e945f0a0c17f864b1e7d23061458c88917b059451a450f8ca20b6a209c8c114ee252a18ac315218a34da17bca69082622f4535866f0c9a143c3d7873d05ee29d478b8a2e94eb29a42098a7514d50bde532866f0f5e2964328849b04e60bdc1ae852714be0a2c6d04a758cde1ebc0b24a5f8cde379217bc16505ed296e07b82e5252129560978ba2917b22f453389cd82ca39ca45ec52d150222f44a549cb869e169487f8ff48f7b03bc07c8e3714c11eee03585271df21eec3de854d1c820da24a4c0bf18b122f616a82dc882729a42098a58913748a41fc84ef23e5104e4a4816512920bdc739889b117a09c4209489b9292272c765889b1e5222d24e5c63104ca0a2c3e983d11136) (ReplayFast.packedGroup 6 0x181471b8a9090d32a5c4e8816906d520c60b48d3284b7096c0e182a504b60be4157864d0cee11f423b84af204a04740b1816f08960eee1dd842a854b0c044e8425b838646bc33782f31b5e21dc0e191af1061070e33782f303860a941738daf146619bc17981c3117221a412d864108ee12bc354816502de0564225805d05ce29966dc8cb504c235ca02ec51b00b928ce45c825b146629760ab8310946719bc17981c3054a28ca12dca5d0cde0bcc0e182a5117221a4173825b059636ba12dc2d50c82096c43bc30f02c9096e23b84af05a6096c43b4a5d8cde0bcc0e182a505ce19d414d82c31b5d28ce1738dae90d30a940e182e70cde0bcc43482da940f181c8b787cf0f9639043a790dc854b0a9445cc1c305ce20c633791d6854b20c445c82d502ca19bc17982f9106205bc08e847d02c622e48c48947054a37bc1de92689293110c71e42a5a312193433b866f05a606fc35882a4928f462408e847d02c6193433b86b10205241628b835a84b711f408e825b02c522e645c8164917b0bcc67548b990620be423e811d02c605bc419c64d04b637bc93482df089611cc1dc918884b7193412d483185f6070c173866f05e6199c4aa88311066111c2218adb1e622b5a419c95501ee040c56a860d05b61984674483183860be418089e30cce20c445c8ad4906319bc17981c312aa125445e85fb10621d0456b4831906220cc173867508ee11b425782db0c82187c701865f055e16fc14788d515a610ac05f8155196922f64188833117a0b6c45fc6750cee4a4c3ae48bd88da43dc0b790ea916b011493141c3838622d418882f90cde0bcc33788bc916b070c33782f31f0222d46d748bd9f0221a245ac30113ed220e3548dae90ef22f40b441c39106070c35fc4b302dd096e169817b2311070e35f88b5061e11f408e81630c9a21dc3378f8105e619d433b8477095e496c59f88eb01ee09c445f82d3117a070c66c8d790206096c3588d98917f3dcc66a8255058a333a35fc8b5061e21dc3378f8105e619d435f8f7301ee339235fc66f05e63e0445a8677061e11f408e816324b6193423b84af05a6016459f88bd038606fc6c886bf04ce0f4453490f3047122f602f844b05bd22d643b866f1f0222d417c88bd117e2cfc475811301ee09c418d87270e521bac76f813d1e06027458b83d3164922fe3378f8110ee22d417c8ea2917b19bc56e48b58cde3e041798add05f636ba147c4470c8211f423684af0a2e0a3a441c66f1f02475a43bc66f12ed21a633b8daf05921aa46b98db9247209840f7808b19690a761f783f105860a7213bc1bf04ed0fb61f783ed20f1218e0ac816890af09245e0485183a6498a421c3eb07e246c2420c4f30bd6152241ac50d106920fe1f783eb09ea197c313483587de0fb42799076807f00fc930403787d60fc489d4021806e0fb41f880830041107e20e841e905b07d46464827904e20b463e8203190920b610c82051af1209e6438d7b0402365a412c825041208440fb8d4c904b209463b81f3190120960fc820b18e1208670e91991d810a9631282a4902f05640b2481588623c421e0c4ad084a0f0423f45c58b8a391c71d47098e1215ea408c49909364512402c4bd090e37ca3fbc2d505351fd605d8904868b0d1483492788fe716fc82647f1817248ba3f7c5e921cd137e13a84de8fdb110485847eb892a29ca2e0c147129100d601a85c087f310d41fc47e9888633123acc75922a113b62768e2e89e3121445e407d840a01f218cc4f106311d76320875c81bf0aac06f47e785860a6a3f0c4352451061e156818686d719e41b546ab80761aaa3e6c22d22ad024604891c68f8712743e147598796003232ec43d0cb91b860068f4c8b8710f477a4575887e3faa04cc3270131150621986e089bf02fc8b4407d8aa201f226dc49b21b50cee24b91b8863300d419d405d8632069402e8e2689af124c26b846108be3c747cd44d7892602741c8901b0ea2118c3e6868088ab027424886eb1d0a3e6c09e846301de3992208d0550e590f8607c895287bf13b46e4432f81da3842196c2a7055635b2080d11b199503165048a010c0a281a030c3031d15007e06091de803712243a040158846399a006c00d028e059400681471086006c00a80c507c21fa2006c7ff065a214445d884b01f2003400f8101065633bc03083d707b21152030c061108620441968851065e21a431887ff1176212c07c848f1e6617ec006801f02020cac26d84d710ae170c2d28410865f1ffc328832f10c6424c425844307bd0cbe3ff84b1065e0fb424d88bb0cde1ebc425847f1066123c07c812d20623e4436f85fb0dd63e2c92944119b8a10446e044cf8eb21f644e5432d90220cb441f84cf106644143f444cf865a20fc03087ff08021dec3aa84df0c62133a26fc843065a20fc3ff84010ef61d542448d71099f150443444078c66044c3b643df8656003400f80ff09be101a196c0610872210c1ef87e7065a1f84425432d90c6136c26784450ffe100472e877b10663a6c2ba90bf065a21a23f3c7e714ca212a3f3c4390fc329fc7dd43df90860f7c42580610c1620b21efc5fb06561114532833d080e3b043ff8863108203bc240840106fa1df439187e9117e0f7c87745419086006c00a87e9018e02fc53589468a1316cc18186a288230fd467a432d8b66))) (q (ReplayFast.packedGroup 6 0x1d142984cd5821e09cc6d44cc5998a2c0c59a8b390ada0bac26b88e2998b2c7459b8b3916662cec2608b0302ca0dac4f84531888201ac7e744c199320c3c08e864d07a613043d7873f08fa14c42394cbd882a409a65dd1070475315662a8b1085a3027405d82d11f99155e32091410aad32ce07b8a9099633a741298ff68da311ac23d86928bc3131c84385e08c8f26b408190d5157d0eee1dd864681bb04f436880dc995f149c656c34f04ea3c62652c27111c5326664c90248b5f16bc2a784e8993b0174825462b818218aa640c41504a309441da4ac195b2396c560478d86021e3253dc2e505d62b0a422cd4303da30d23a0c96f0e822a42411cb0314f612e23a0cb030e822cdc25c87870e5e1df43758849108a10ec244882294f71dec70691d513e11d0621d8b031902327459c91030f0e1cbc3bf8edf0efa3a1437582eb109221142448a9101ee1d0453d813d25161a0416a821100ca28f264eca9116060b9475182f91f66326e1818b3a993311f43d74c8d8efa4912643c2ef19d51f167ba87c48d7f0bfc21d831f0d7e3a32411c2e501ee128c1928823027a05040868111004a034c099928099032b544b790e915211f764f38eab13b112f63ee8ebf097920861348c888d7f114c832452585d6471439586d50e523b7c141806b10423c0c09180dd0d7e1494086811101ea4a2263fd0fd099d31f617291d28f1b1e341728e8898ef395c4714c739fee1f7c397928a904301ac94f928a878302ec6a282d19c1e3f72167c2d1059e1cca18cced110424604910408d80d63dec06e405b80b6109423f83c1011905c60b88318873b0e747404c7198d22a22636c04124c531ae1738f8098d346bc54c486981ee21a2633cc8f1b6e08146c04c659cc61a42631c99d1d3d318621d882298ab48645944a639a820acc6614a5794c6295c3cc893c8b1316242c691431db6011c7a38346987f460c8608690904f209c6ce92351911209e4138d81041a320a61bcc371aea091c6b74c37848a092c6c14c35a2fe30d48d98d9c986b42d40fa8d569863352c6188c3503ea083c6a64c359aaa080c6a44c319a96431c10a9164985f021c0f68dff0d292056245881483cf3f8c0f34c2b88824802416c49f0ce218643494409830a005c003849f21ee10242228346904f07dc0fa8c8e83f3209c0fc8c2b03ee20b2615c1f91afe083464041f9841e08440fc8c7e904b040c00e882496db0fac94248258dce3caa053c825014d102624f840883e707cc1048c8283ff30ac6ab40a7814e07fc10b8b6c83ff31cc0ff8c7c985b163405940af802e00240574c2b9afa07f46444c179b46085c6444c1398f2355c0fb8d4e97fb00e407f4bf781f63f525f8c50320f92fb61329119041608246494be5830a492c8664015802a3eaa5d1d1311ba12dee2d19298955b0f342e44a818b52493a53fc0bf201929de00b913894d319345344a73854234aa535c64114d301743574577817e3f5a274c4e90aed29966fd87e0872315b41c84a339d521ee24a4c49522020bac75c40a7904a35546bd81fd190d019609e814102460094099813100d201940534753813a1bc43a990011f35251e13882fb1edd1cde24a809d0ada0e447cd457b89d60cdc39b857a917f2a5c172897491732dec566830713d921de3c6831e8f7311343208f408ed312547e446b983621ae471b40f3a1623b7c07947639bf238aa35fc43f0e8a3b7c7f6433789d600bc19b46a78c2a17e20adc4470855015e215805702b50e4623084630ec60e4233ad0f70205152622190f6877719d433b8ea721e90ec60029010851f03dc1d84185800e3fc202ec18500ba2c1c1dd887715120bbc1478b0507b20f5c57e8aff11b60aee04e82a581ee0a6e0358fa4851f017435f8a888387111c147418580ba2a2402e83bb10ee1da40e1812f08ae1dd417c86e90dda38343b281851606111c41e88390c8219d423682af051e16fc5388b0083871afc1dd887705de1da4320805d0cea19dc337847d08f611dc23682f3107220f44f68b051c06112c46d81c30d520c3c0ab81590d4e2b3476e8b03051e13841ac8b010b5202fc659428f89ea187c33241c38ed211f40e1811d05aa15220e1c2af00ba20f441c846d1c06236c225866f05e60eec43b82ef0c8219d433b847d095e2b3414d82d7117e3b748238b03051e187c3dc8473038614640aa8b01017e0a9465782bb19491afe1dd887705de19bc17986bf1a6520ce12a8d0c8ed30eec43b849500ba199c5848a890c0e0bbc33f87cf0f9639043b4874f1eca2c0c4198f31160920ce58486750cde11b44a480ef21b91526419816286930d242a44883886a30fa43bc05d12cd21a607d898089eb13dc27a8ec0877701743378b0a83870f342df83c90d6d017633781c300ba2a6212dcf350d0101760e1805d04b60eec8d7894f1d462a4a02ec25b0a1e01721ddc2fb150501760e18a9704b6070c8d7866f05e611b42258f9508da112c701864115060bec02e42a588da112c70186410cee11dc25782af196205541dd405d88ee12bc6d7888302ae056402e8a6484b70a9412d81c3152d0a9623e82a5204a05bc152830f04b6070c8d7866f05e619d42368947129218948b98dba854b0a9412d81c3235e199c54b894f13a221a409788770dee3baa152c1c3054921de24a86eb1d0a050433f80ef0bf6) (q (ReplayFast.packedGroup 6 0xc6c39387290dd637ec76f813d1e761f841fc8f0102462194307c1310c1e0444667412b823a1e5c17c82d5025519b63cb83e107e6040c15c82fb0626336c14587eb11d90a3e079828f168e0c0c0928a94863b0c7472a8508824b0b9407c921d063e1064092428f81e60a3c14b8679091e03e421a88231bb21dec3be8e9b1bf60fe419383030b4e33147bb86a105ca18e431a866d1052226a411c0f90bfe3312147c797168244dc6ec40e18a160382095ca9b14820a3c034812d024604ac0b147eb87c240c47c881130dbe20ac2fd86eb066204f404a809d164e165c80f878e8f5b192c392479785ca2a6a2ffc2e51525154e17f88d4852f154c5a28553139203cc8c58b4711ce214c42a827101f20a5c181859f064217fc2d885ad0e4e1bac742813d0fd6026c04e84e88aa7154c0798ccd16991c367b68e948aa731ec2a946119daa23522a9c0f30aa61c3416a86108e1b0bac4118ade8c230bac52080f919a5154e07988ec88cb1c9c8e24297891e1e5a070c5f3086a129c24783e51136184433687ad0d4a1c342a9829701c21192669c069251e47123cbc7971f8a1f82667c06b0131208e07c843510450f8607e83e0999b201407c8cc482970c14207840d029637a47bb4cc584e60c0c5d49209064132661728d60992f044c6eb4c7b8cd20bac5d44c7797522b624e7ced5139d318e6f68ce10fbd063e2d383030cd2063a5d4c5a70606063a5d2c34f0eaa3efa5c8c4a116571e3c1788692965339844fa462b87920f4c5d2862b17212c461758b488b2b16548a54adb85d20bac01947b984e63ac220dc2fb15b5095612a8c7a81e7106c07988bf0f722b7602e87ae95a73f047c4922e8f731ee43748e0d23aa27d23dcc0f9091e050409789f488371ee4079841b15b603e421a90b11dbe1ca417d831b04e223a220dc0f305c20bac56d8b4908363e4252bc2fb05811ee652b80f307e62ea424780f90f7214b459e8e9f0efa1bac5a482eb028204b40b790248f7303cc3dc8ada94af03cc4fa908d167922f60b78c989057123c7808e7507f11ee68478b3c8f3b32fc69683f51a61095e64b8cd304ae333236bc23b0c4608fa079c0f30dae29ac17c83f30206112c07c852f0f3a096c16a82cb05920b0c7ca882b08d2126c1798ccf0f7217ec32f87e119ce1dac38c89d1138606b415b47b987a200342258641095e1b840098e688f3b017482585a307ae0f44225923d0bf63e4456988d50f3a2b4236bca6b0f720c3c36b482b85ca27423dcc0f300ba412c2de800d0b7216d407c87b905c20ba4172880514ae20ac58847b980ba03cc82588bd0f7217ec30d86151f22447a3dcc43500ba412c2de85a3091e1ee48fd8b291d3e422c3be811315b92ca607c8b1316561d8458f48bd81f20fcc08188bc9623163c6324add9bf606645684acf9d0e440a540d1410936186c34747ed89aa1fb2512cec92095281e17288c293bf384c27649c985d62d124a3c2f31a6620161728c708673397c23b851081e720141f980f901e6059419c4849a1623b7c3948f5a81e7096c07c843501e62b648588edf11ce1ca492e425b861e29aa079c44b0c8203cc3378fb3209a126c17c85a304b60b8417292530bf63e44541425b90920a0c8f687270e5637ec7aa87e10bf63c2a079c0f9086a096c17580f315b9096e07c8435091e29ac17c82c1109247b439387290dd63b7c7b68add04b62b441e991790245212621a80f905822352411d0b11ed24712402c16f07e6434a3f6c4d90b8d1e3e2cb8f488e6f0b9417589de8e23289437289da8e1f1b8c2fd8f551e151b5e07c83f3098f05a419c42c1939242c212dc2730ada096a0ccc48f159e0ccc1fc41078dae2c0c63b89f081bf09c422082fb022618cc0718323128e381c39287290e361d3c76f82c122ce42c4263819909ca041c06f46d7966e018c58186d70e221cdc2968ad505f61c3a39bca7b11c609c4192872d1d7e12e459947118dae0f44388852d07b2238c5948ad50d762c42388c3d111c609c459c8b29251602fc39586d507b22c4403591f08daf326c36b870f9666329479c46d799360f644718271162201ac1eb8b1d0dae44ba35dc0bf08b3129422090cf069e1b743aa8459080d041e08387108c2703dc046460385fe038a2fec49501ee281a291cff721461faa1bfc0bf1f81018e0318b3483c70594853406380c62cda0a4d0511639018e0a48b0300c619e4319844102263ab413982fb0e4a1ca48d58e070e361d3c76f82bd22ce440406f85f30a46184a0a4cb371606018c0a48ad50a5a0dfa0a4c1e30c062c7447189f10bfa05241e68b288c07078c47183d30bfb27c42d08b1083c7078c59a452184e624ea1bfd16d1675078e5818b3308021e1c397827312762a4207ac275150100562d1801481e3172467a40978dba1b7c74d86eb1eda4012031c063166d020617591c51f1a1cda031cb3516722c0c402809711c62b5417591c50e523b7c35e80630fda03c407a874f1f3a14842208f250bfa180c392871b0c66044c0b98ff30e4e251c4248b1101be0f34387871116521aec3c780bf0266020204bc49516060bac4718f61166502061bf809703c60202402cb39166e33145818b350e8212cc5d4838518c61df41758e850ada1fac402866716761ebc4114cc5966e33145818ce522da2eb2672ccc516060bac78f4cd9899e) (ReplayFast.packedGroup 6 0xa0c07b85fb251604ac393429590ca2d1c4338081164e149419e8b1882e71844476415d800629ec1798103196633aa09ac2eb092e0ba43b985fb1c6e1524077813305f212da099d2691bcd028688a8c76806b0f441ec83d7092a00d407780f71d022acc55b8abd0662028201ac3d107b20f5c01a81350266048a09ac06900d6292c16a8aec82670bac1eb86df1dbe1bac394813d02e64a2c04e82d5149900d61758133170a2acc5c4809d09ae0e3409e85730bf61bb437786eb0e2a1d4439382b7204246d401a413382261254175806b087e3c0c53788490dba1b7c23087550dd604f404e8b9682632e3c04e829a81430274035843f0e8d019e21f80f705d6125c72690b1089e04cc09886df0dc618b431e86370dd615340e1813d0d7202842fd86830ae215ac1c58f8f00ce0d9202dc003052a16ac09a84b102de0bdc1f58447093e18747c2914314c2011c87b8185003a492c00880e502ba016c7c280ef0f323b4c54142f7826a238c3a08dcf0f0e1b6417b8ad504e244bc03482d5147904d633c887b0d3612c40b78b3307d6111c24f861d1f0a43dc0c2801d002204d407290eb02ba0c4c02dc0c70c8a10ac1ac805b03861b9a2c4c0f7096d156617f855906410ba63e8872f009d0a5600185ab052a0ba2194d14306563e1430e849f1dda16242094295865217ac0b782971f0a450c02383310656187424f844707d612c414a8645023a10ac3cb90f7003a492c2f2815d164e016c93487c324650a5614b82951f0917ae14b88ec86530a5c5a042dd85ba2e42174cb3b1f660c3c56a85eb0e820ba442583288bd705bc32345e5813a373c2f2877d08c21c8c6e9429581de0a522d5c16f128d12ee2de904a872312ec8714143813a0e440a1458186060f822acc7250e4e3a6c375870c8a171dcc7db87d089df03dc263c303096f486c1f3ce8f063e10642068f6a87c316cc0949146875f03dc64c43a9968e16a45984335a37a41342d1882f157228cc90c8aae865346f482685a3108e28cc62a432785ca2a4214bc49f0c3a3e148a1832b052d0ba606a8b3485bb19cc7c2861d088e0fac87b801d01ca1b9c76d85110cc90a5e00e805d0f5e19040bf86ad088e0fac258866521ee3b1c16b813524f50a563cc8ade851f1874250866f165504ae0958769169904962ac859a81e710c41d7400381e60c0c0928003152d086e077813c836b163c26d828522f506666628ad881e703cc0018b4a8307398448a412b85d62d32009c6430c7e1602001c0f30256004c0c183f301f21e4400189cd098d060e0c189cd052e2d020c1c18313f1000e095801303320f5c00182d5036a285c4e38ffd07b228420dac3d7086a42444eb89c11ffa0f644ea4003825606641eb8435002606d400189ea836b42444e74199886a004c39b8ebb0e21060e3b38b4c8007000c50b40e1813a0ca203ec0a31201013e1818eb4802704ac027828f07a2112c24d83d907ae12c41f980f901c2191408e82d5068a040c03b80130bf61f843b586f300fa060c04e813d05ca28c47fe8a8a830723747fe88ae80fb03e403e88de802700347a786650a7617ac34784770dce004c370407d8b9e2c3c5468a3b00d60b9413e8183184a308406e8c1f0b1e086c613807d18390386079812b036a03e41ec8679052a0b7404e800303321dac379813d05ca2a0a001c00305ca038216ec8d5192e237214ac3d108960f641eb88df15a2044c5878295163506d61ec83d7036a0b5459382e9064e0a4c58c41b581f20f641eb8b27036a027416e86ed0f2e04f216ec0f905b90ca63b1813c864f23fc7fe88b285d32acc7fe8a3682e72bec57888d905d63d4a070c4a7086a0f947c88113206218ec17f882b0dba1b7c76f876d064e13bc38d8e9b1bf6158c0b980e105790b7676f8765206238ac57641b591b2325c47f404f825603cc147848f07e603e40da83291cf637642fd877d0efe1bac6fd8edf07f240c4198804f066a0b5417482dd0b1e1a4408182e119e604f41c58303024a2a32174c0f91bb21df437587870e5e0ba409e80a31e8628ea19acad10f122352027c4a10b1a3d44348847b05c2013a194c2970369060e17882dd07ce060c6634297852e03e419485fb0eed0ca632282d51e8e03e42478a41163201b40918edf0efe12da14bd08f15bd06d607c8b41052e17fc19483350bf61f843b5872f0e321b0c5498303056e048c18d81b507510cd614b86451e8e0b5458f8b131ffa28fa194c5ff07e6040c14b80f9091e0e1419482f103e20cd42fd87e10ed61b0c379884d109e01941d4c2d5147d0cd607c86451e8e2c4c16a816f11ca01dc0358c1a865303e40b78cbe852f17fc194858d052d0ca62ff8ad700062c7a14bcad7094203e47c88113206217ec41586df1ea20cc4375847b009f489c1d44003886a03e4253848f07ca3e4408990310c760bfc64b882b0dba1b7c36186db064e13bc19a871b1d361bac15e856302e605047b685f3009e142c09981310d4a000c7c785ab06510a3e1f9810305e6201407c8cea825704ac0798b4701f20c0c14788e704e20b94247831b0e4e1ca43758dfb1dbe3cec09e87e107f23c0409188530c1d0a3e54a812b852e0a3c4e68297051e39cc22584ab01e60fcc081827302560c0c2d380f917aa33b467a831302ae2514317412b893619b454d8adf091e0f8447687970256))))) (q (q (q (ReplayFast.packedGroup 6 0x14b45a54027803e22fc0138303011a0f5c00f82dd05fa052c392864b07920c2a013c319004e007c5a188bf003e0c546624319804e007c3dc801f117e007c12d82fd02962ea439287271d361bac2318f771f3610642068f9915690bf607b8ac884b7007c6628b99013a096c09e4027811a007c1ec83d105fa0c2c013831581ee2342185c0f715750bf6174801f11d202341e883d905ef007c1388027170e2e4c0358f7e804f09c400f80270b6602fc5698b8085d3007c45f42dd803e33145a1425b8dd6096a128c5b306fd060e1d580bf23d505ce0c18a2c811b05cc00f88bf011a3aec5a5419985ca16220b9c19905ba05cc046801f0a5a2c44187805d0d6a168c2de8b4908021e1c397877d0dd61dec3aa801f152e2cb42518775082e3a8c192846104a10b760468003003e041c0b982dd1d46217c00f82e11622216c0e042dd803e106a14ac4610ee90a3e00f8b428513007c474424d873636da0ccc08d08021dec70691d502ff007c4fa4173811a007c5a184010f0e1cbc00f88bf1d85052600f8b4a811b007c59e40358c820a2430b8172803f000c01a801f011a05220b9c64100ba3e1a046c44b03c22734046817f02e629ec27789d882ff27340f0817f14f6066416a824d149e0c0437a91d4849b112c0f089cd1f2a11b453d81990c8a05fc234808d07ae2c7425583d120961abc2d182f9059610ac1a690d124a21bec55c875b06fa47d20ccc17f03c227340cc8baf15ee15bc56241998896202c7ca417f88963e5423683d703c22c744e68a1f14420bac32083d120961abc50c85a305f20df44ec80f703321c9c0bf831b05aa09ac4e2419987ae2c74375813d013a238a0bfc9e70e4e1b7c3ab871d06361f747b3840b049a0ed20b9c3050a9629ec9288ac282bb0b2c94141498292007c01a81e0829300d400f89cd000600d453d89f1025e0c040a48bad021e41620a4ccd5166902362408f9480cf190422591411021007e01a817300ce007c223849f0c3a3e148a18eed1e9e0cac023808d0c8a0a247a39063104902360b4915f0629007e0b98067006a000c4f8801f011a1d042448fb3237a0c9c17c800d24a20cd200fcabf143a04bc00f8bab060a04bc17280f724a201e4249843f163a0f545c5401fa37a05245cf875f0dfe007a0a4c8790cf221ec82691bd14661d642d18b9f02922e2a033c173006a000c033815d02fe06620d5c36f069105fe0bf8f8501de42520bfcf8502fe03bc0d58a2913ba0b9426341ab93a210043c3872f18fa0b544e1419982ba0664097817f0bfe46940d5417f9f0a00740bf41999f0a03bc4ed82e51446206c0bf8cc5144d05fe7c29143008e0cac30e849f088e0fac257904d0cde493414780cb207216141a38409206a2f920aecb3313e20574046d2950119057609784891f660c9c17c887682970c0c7444067806a05cc001806702fe05d47c280ef033243140a5815d1505052e0ba8f8501de0a540978e4f0616052c54a42959536396c56f415d85ca05720ccc1751f0a03bc4fc89d11932278a0bfc1751f0a03bc0bf8ac70bfe066472d8a9282ff27a44ed8c99144d05d68a1832b1f0a187424f84470c824134337924d038619942aa8e5f02fe1a9c00e84e080cf05d4033829513ce288417f82dc82eb3ecc17c817505ba04bc2448ac11b9a1dec7068ddb0f1a2a1a16ec48913b2104479341759f660be455f8ba7143a2bd4172812f02e90a5617e8ee68513111c30f853b0cc906ae0878e58834b175c7e987a308be3b5a0bac2730df905ce01a8169128d05761f486b30dd6103c646408da1362b12033ca1d15ea396c55f405b85d61da201ac00300b6112c01a849b00ce18748a181ab026a02341eb83d107b23d3c77686b909a206dc17882d7050a17341944135a286187445d849b0962191408e8e05038602841b686b8811b3e148a18047066203bc0d5861d1176126c22584b1062603fc00e80a1002204cc6f382d706ea0f3480a86651c3a18b4321863f026a06940b9808d03be09940ae417385c249fc56d415d8ab22b64568900308c902365a382830f2e2c9c04e838d011a2cc41e68b18826b23b42a98a072439028630e87c305b9019e033852d064e2a4459d8c9b0b11019e4718e730962019c32088031f66413433782f902ae054c0ac8103152209c4193849b089603dc18d87270e521bac76f813d02460274066806b163a2f041e98b910856157c43a828880cf2cec56a83af152100d602d815d006a06ac03383d707a223ac5a68b25004e2cba033c80500ce2d1466280f71531019e0d58b4c806b016c0ae849700060bac24a8173035602841eb83d900ce19140e186b90bf600d41748e5082572c9c0ba8b3080cf02841e881ab02e604d41e88066814306ac0b9812b0141096e393804e825705cc095866905d60c0c5d48589152904ae0d582d505290286175812b0cd209c405041ab84b60bda0b9c2eb092e0fac22584b1089e0f5c1ec83d104b605cc322811d05aa1ccc18c807705e635cc6b18c49035622ba12dc49707b20f5c45d844b0c82096c0e1805d247a1adc30b8f86889f0bac17b83bf91da19a45d488e685ef125c1f584b10c82380c02e8a6b0d5a054c0ab855f077e11fa14dc5fb0719019e1ec83d710ca2b7c4338b2716322cc4252834f00ce2a6a14ac2eb168e290454d80f719a504ae5a38a9b052a) (q (ReplayFast.packedGroup 6 0x110c24b81650f162c9c2498027115a23fc09791d91cdd04c6065814902560204221800306760dfc0b2878b031e04c47948a151cfe283a065c00306ca0524065916d02fd032e1b2814902560204221866f0a5a032c0a586b90bf60ebc46e417f80060b942218497164e009c0bf88fe87070e0c5a34365829204ac15b838302610ade17280f70006110409580810a5a2b6475586df0dd604f4473809d164104c617280f7164e04c4488414b8886125c0408003003e476439482db23fa3c9a0a4c3d30886020415b814b025605241b2807980f227421b2c9e114aa2b2a10dc89d00f2234a0bfc52704361ca429041498886020415b814b029204ac24b80030792063c1b28f29114605fc452436582920adc2218081029623b20c7c8a9031e244215bc081003e09f40a488c30006052415b836522da23fa1b2c2e500060adc07b852721561ca476142b7829204ac473427d8a5a0b6a0a4c3d3088605240b28fab010105261b7812b0102000c296827d152a2a2c0a487bb0c621e5a13ec443092e03dc1b7811d010214b41c2812b11760fac1f984ab04fa17ec7628f59172243e400e86e70c9e146c16982f903323c9c3948edf05b909f614782e501ee000c22090dd1bba401c36f86e3082a3e6437587130a9a0a0c13e8279027a0adc58a80d302e20d921d7c00308820a3c75e900715b20a0c7cc412b810207841b7852d025623b44618383860606620acc443092e3b0435c8e1d09ee077a095c497088602041ec83d707a23eac0f0836f0a5a0cec1c1809d09560fac0958159060632420acc2e91632184c54d412b823a0be4166815908560d34095819918b202fc547412b85d204aa1c1c00308822c9c3188a8d161e2c6c07b828f00d60d3c6ee81230bf61b8c760854d25190dfe27387e886df007c16d433b8886125c71f80b1030a0cea18cc47506310d7e6358c6886a33ce4001433787160cda1a4d09300050cd624783f8865739c400143298972000a00fc651003d0c9e2dc85b50b7a00342704321a09a16d42dc91bd001a398a18ec3031ff10c662358382862b1104203430b86062d02182c2832541020604087d485fb315c6af80d10ba50bde04491e6809b3a5422d863105fe1a8c1918113094e110479b85090b62093c2b187210e36390436487b30d7a01348b38ddd06be13941a842e984e223b216ed0d71631037692186dc81030374402808105d20bdc4758b2503460b7217bc0dd100a2d34174c00300b63c7c54d4079800611040978e91060a17ec82b807885bb000c318831f1d1e1c9c231857e851f0b9493e408187ae02020d1c3031699037606e808107b20f441eb800303c20b7414782e905ee2c5c0d18b2e85ef2e5435d8b8285d32bbc57981a315d50a3e06e88ea81bf033c60c40dd81020f641eb85cf03c20b7414780dd01be000a06ec49708860374077840306762b4404e9179182903761758ad1013a45e413880dc851f078416e800305d6125c22188d505f60c7c94e872885131ebc16d418f860a000c9058f270f6e03bc394840f1c6e1d3c89a41498006125c22191be810302044e48289168a000c78f8b4681030a24040800322da2d32040c149051e0a0c040818f164d0a3e17583be82930bac001849708860f4c1e48149050647140c7872923b22c620a4c00311da23740a488e085130a245a2828900b62a52144c443092e0a2414782e9164a201401342e98006110414184970886201454c91c524fa3e6439491d9200e442458b428f80060a241418165092e110c1f5808125161c943948755253a086c293828f15a22c3c326811d1c0a3a0c1a68b1b0b5241fa147c00305120a0c94587290436149c2218497253a016c0b28651088612ac1f5805d15062a2c80e864d023a0cf48e68e83231d0a26475805b1185096e8ea89f684371d3c85592030ca9063e001863105d612549458c730e4e1ca4742874f248217448b3417fa3b2133a0a4c149099d05ce778894a8293125c22191d880b7000c30385fd01ee118c02d89490f6a401a094c7090e05013e05f804e81ff16cc09485088007007c00182da815f13d42a3408d9c7e0e7405780fe80c33e2494b4027813a124c8e287270e5a1bac3a990230279000e00f802700062cda013c027003e2d240bf808d02921304030414980c20e141758173031e0522027c5b3060609c4027831d0b3e1c9420a845f235905ce00f8289169609c41758495011a007c1818669009e167c39287270b5a16c474d8e8502e63f2c3b9924110b2217404d863509d105fe013801f02fe28ac097821b17620184046891320d61bec3ad862a82ff086c0bf8cd5051d086e03083d701190186013801f1622086c0308027011a007c16e8bb304b62e7216ec11d0c9a0c3c3d7873f08fa19dc358816284b7007c474809d04e202348ed8f9b08c605cc908421b803e2ca41444061804e007c588806082e712540b94061804e007c181821b0f720c84392872d1d360b7412d8b9b00c22e6216ec91300c2243212dc493011a096c8dd87528437007c5918027011a0c0c00f821b01de3a0471b83310bf60b74285891285bb124c02787530e59086e0138303011a007c1ec83d105ee240c48988fd0cd20f820b9c6eb1d0a086c7324027803e000c0138106829705943c5402785d202340a580270886023400f81650f1605ca0a5c01f004e) (ReplayFast.packedGroup 6 0xc5838b01012e2bfa0ccc37f06760662078c63101ee000c1e983c901e2048c36e86df1d361bac7b6818f0d39086e00183d907ae0dfc19d88db0333000c57e8a6d15fd063e2d385b316c503c6001806b15f9028630e810280f30b6c0018099159a03dc00181130c76236c03c8b031e023b7c0784079800620f424d84ab0142450c30e8aff0662027403c838d15fa0f3458040e181f20382078c309031d019610d805b026204ac0018065033223e4032800303322dbc21a809901ee096c57380f116be0274070813d16ae1bbc36a82d507b229245bc828100d244ba078c0650332026408180f707920f5c0018b7916ca1694078425b81ee000c31d8eab0dba1b7c74d86eb1eda04f434e809d16be0f241eb8b650b4a2de20ccc0990cd2220c0a1c0031605037676f8eaa80cb000c585809901ba019400188da80cb04743228e050cd2125407b800300ca06640a1834d092a000c5ae8455013a1d0c09e86ef0de61d443e8867f0bf606c41988d2316c60d4c5aa843f1d5d066601383d300062bf408e86451c0a0d34001819907922c020ccc0f70b4a066420c876f0dba1b7c3aa86eb052a0eb20ccc669205a1a742308df70fad01963228495092e03dc00183d705aa0f640e186b90bf61da433f86df0f9e1bc409e809d10da21bc0328a4481bb026433484950006066406e825b0522235c478856d0f8a1a02148c00311ed096e06e800311ae23dc1e988ef087e19a40018eab0dba3a6c53e83c911e50376253800307b2235c1e888ef022618ec479843f069e3aac06e8e4c8333026424a80030332096c148814382862bfa148c00315b22d7422a87d71dc9096e17983d300062bf421f806b052217ec12d8e36852303dc00187690dbe3aac56641998cd2125407b80030b9e0f5c1ec83d106fe0cec0cc809d027a3054379806b0fa22d4414d867e833319a407b8003169e2b84436886f16b210fc31d81991d550a3e21a86e4843704ac10d811084fb33ac12dc4e71891086e10d87a70291086e0018aab16fe2df40d1c60701ee1da43da86df21b9066624a86dd0dbe3a6c742876908aa1a7434086010b5d063e37687d90d3d05fe2d980bf103d052e3188c7e8293000c5854131800627b2095c003151104460018b088133000c586405b80062c12013c003160d007e2d185da8007000c194877b1c1a475400f805b13a1007e0888003804e016c00189db1cae2332001c05b0006110400f83012401007e07b82e500061104013801f1032229c14782711276296c7cc80990e4e01ac80381070dd628342fd813d067a0274509411186521e1c397877d0dd6122402d909b05ca03dc49d8c61027a034c44f405b80b60dbc296812b02623aec0888a0682630ca43c3872f0f2e0ba4192412b86de016c296802706162d0401381991525016e098812b00b60ca43c3872f100a3b0c5a24131804e04ac02d83290f0e1cbc0019185251605240b4836b026105261b78027117a000c02d83290f0e1cbc945812b0ef63a6c6588273168d04ae0a4805b06521dec706825b02562b741b7414980b60bac75182f906de29a4095c05b0256068c1a8827111d504ae02d812b0006461454d412b80060ca43c3872f251609943bf874f0efa3a143bd8e9b0c6204ac28f916680b7009c549802700b62cfa095c5230005044618183290f0e1cbc784407d813601f207ec26b1a51032e39287270e521d54742874f08a20ed420584151df5009e07e800322da009c0658a948103149c0404027804e0f640658a8a804f009c00f810701960f5c0888333118603e403c411181962a3207ec12b01fa032c46140fd804e007c08380fd02920b840889252829309c4013801f020e032c41480988257032c54d41118bf6123c088800281fb04ac07e88ea826309cc4ee40fd81fa04ac138880510c20262088c0f9022104ae1a480fc822339dc20c8f32821b478c32b4099800603e424784331f2e0c9420c810d02221c9c3948f330dd637ec76f8ef30c1204f419a812306c2026207ec02701f9032e01380cb065603f600f81068197032c0018027003e04aa065c0fd003e032c44f827d11d903f60018027003e041c07e860b05ca040c31282f319d1032e00182e5004e007c06585cf00c647148f08f648197000c013801f0256032c00182e5004e007c0838433091e3d9479092590ed61d94231809d0d861f2c593916f164a27bc755852d15a1032e0018027003e032c095c6311ff6041a065c00305ca009c00f81070866123c07e860b1eca447415a876b05221b0c06582db02562d1c1ec82dc825714b41eb89f28197040c31282f319bd02062d285dd0f421d5474d89ca80f301ac8198122804f125c03c81e3004e052422184970006032c040916d02fd0206040801f04f9032e098802780f2125c01381e2812f18c404b40278006032c8b68026812f0df42d280972202105c71a902d240e1d5a013c0f700061104065849705ca0204221812b004e052c2968a5711a9052e221849705ca009c476412b8292020400f827d164d032e095838302920ada03cc0cb031e01e40c7814b0196000c040844302ca1e2c4f0821b0b422aca0c7c0030296032c0c7863115161eec461418f8292032c0a580810886125c00f827d02ff1e5c55b802711a5052e065813182562a52065c003026245b409880cb05ca03dc0a480030102))) (q (ReplayFast.packedGroup 6 0x5426283c907a62bf40518b01009f09d402740a387ae2c1a027c5a90b3900562628015009e126422584c302ca13041e483d707a60b8405184d70506000c22989548147000c0e68992809f02044b383c907a60b84088804f052a131414180a2809f0b8400a82f30222126422584c302ca0f241e984ab0c8a0474178804f13322264185828302461ca4369831b245e0be405c816308f211f4399878f065e0b4a091c7451dbe15d48ff8122809f1314027896c82230f5c4b940a980062b32051c0a3133216444b240a38146180c8f687ad12b9028e4bd898f145e2562040c4b300f30b8414040158792131400a8111002a000c1eb8079004e32bc580407980f200561eb82f307a600544bf897b1116261c4c284930a6201ac66c874b13161b0c29686bd12ad00560a581650faa0f5c179849907a6005444984b9112a129c44888e3021e149c2488d3b0c62297c44c401582ca02044ca83af134e24ac03582830ef20e9400a89be81033eac21182e10102481417c80a3060a02a44d240a39326247c4c780a323890206170841b050613443e980808297052c22183d709320f4c17083151126225425388910a4e0d3c32e872908b50c560a583d705e60b844ba83d309ae110c24c83150a5a46fc0e6c9a515b2044c0fe81cc862b0f4c27784d682970f5c1e9831511262254253889111c6149c252834f07ca294c44384c10296226218ac3d705e60f4c17084e512ea13bc296824d03fa0c1418d89a5135e2b6439284a5069e0f9418a44ef883613bc66c84d089df26944d586310f75124e4bd888b130e25fc4c28493123913a68e287bb0a4e32f439444e587a625a226bc00312d10a6e14d898489a3000c4cc89bf113226ac4de85310e961cbc8e2448d800625da1fcc48d07f1133e001896c810324bc4918081123d131e50080031249131620888da89732284001887e896f27ec001891e894f23bc001888c894710f479744938a4e1ce20c7c18f0fc5124625290ca88eb03e48908f0088cb18cc77440cb81960c92230c00312e91176001891a88b707f41924455800625e2229c11323d23c0a143c003050d1146001894e889f25e4838896c8867000c4b5441b800625ca206c44108220a0c19287290e9e106c76f874f0006254c20689b28837000c83d90d9129d10460018888881b182c206440f8a4e01ac1b4440d81f64372204c48b206d101e170804e880719a431891711df50fe62488b1c87d3000c4aa43e1820e26021dfc10f08763f621d7cb77000626ea1d6c4af0d52023a075c0eb05310e8e37385f91bbd0e3601d81928707045c939400f801e427210fc03b043d01be01c806e842f085c647421f843e11721b7c6610d210d962bc84c50af9088e04382232131023e23f808f0b950d4e3378fb885230a44449404b80764602012c04b00490d460748bfc86930ec4038433788da407a195c44d00ed0ca627c8e2480b30164879415b87d6056a052c671212e157203dc07b019a0292185c06b13310bae49c898483fb07f417540b7812202da08dc4d50a2a491a055c4b1023502a639d8928800302a400080aa85ef199432282d685eb109c23b86ac80df3d2c0384025804a01ba175c89304e22612174c1a705190b960b78d3285bb1744283402f805e08441c583371c3202aa052c4e30716029215bc1031b550ad6440806b12690a6e915898a852b259c4bc82ff12a90a3e05f897e849b09344b3428b92ce0a1e181897884fb49b46da424d85f62552104c49b22f907f613a8273111506960d280bb018223ca0d2c8a1017e27fa0b9c9291256149c48f40b7816e07ba0a3c88b017a25fa051cfbd0e49026e2b28dca811b000c450809d13f901960b9807d050201940f8808d01de040c0c28fff191e026c0518147119a234c46491970b1a0f4c6b188cf07360f2413e88c70412450c46580811561023667580f900062a8c0468aa082e70a040b98064828f07c46db8691042e051a0b9c0f719d6040c0c281f11ffe323c04d88e5191e07c40b981fc816707c4145408d83e205cc6b18e81011a323c1ce80b2811b026c0518217049a232203ec07d050201940018aa303e2000c46281a5013633ac64780f901662a8424c808c80fb019414080f719d606940c2810303e23ffc647809b00fa242c14387c3074607f66b1821703fa36dc70f8d80834b07c408181731ac606140018fff191e026c894821711f623e41e983d7079236dc24a84e711de23dc479839b24da16941a781a4850f24243d389068503086c032425b861a3f9c53c408d8886023210dc1f105e106660f882f4828f430c6b14141879a2cc2032c0650282051c0018aa301ee0c3414041478006051c10d8aa1061a0e1a0a3c25b043606640a389cd000622dc5b74281821e04bc3d4828708a63e8212dc0031512086c45b81068437051c0f0414180ca051c0018b75155605045be821b139a2dfa10dc0031556051c14781e116e1050607b810f025e000c88086dd0dbe3834375814109262d841e48a7116cd0666186845681e3000c580409787d60bda03cc00307a62bf2032c12b00ca016c0988079023a12ac07b8003012e040c5ea80f10896191416a842b1f4630a446d800300d228e209ac135116201b4477413580d601a452140f1820e000c04c90ad1611025e00181351612000c04c821b11b603dc0788199079a) (q (ReplayFast.packedGroup 6 0x81c1148c30817b19a405e413f9bf61bac09f838906690f9684b851287731b9c87d40dfa39e037c06880d318b1026e04d81ee876f304460683f517a904262268108875f343457c8ca0875303ec63043158b0a377c76d91768317132c0c58314874b181c202435586aa0d641ee439198a631341fa8c2886eb10d41fd407d85de01f20d1c2ef03450d365398d06868310ec08787c6817b10ec05e416782ce31ba19eccbb048504263218fae81bb10ec08480dd0255042608484b3117904261ba84b302de000c09581090722047407b834d0912100404c877f1612236c3a78edf201243743188c61020e17ec035849f15fa0d0419e83cf05f22bfc8c38b008723000c1798d3305de2c2a1a6c10905b612cc08484010efe3b7c3a7800302de04ac07b8cc30206047404c88db160e2c248c290dd0c622c2c3dd85fb2462127c57e8341059a42a2084c10906e9037600180dc821304ac07b800308021dfc46d8edf02120d321c3cc331a52034c637437f986a30bc6a14375800604ac21d80dd88021dfc06e8acc86db000c5528eab15b10d3616a8a3886370c2485e4319800628e20d5c4f703550c562c590e0831f173c0c742dd89c60b72169c47106310b3e00584da836b002c929404d9d5a0132053c0a703690aee242839085270e2c2bd428992b6256490c895c83e707cc4bc41ff800625ba0f9c6bf12a907162d9859c82e72b94001896082a324bc0018a0a827b07c4096877117da305c88c412d83fe07cc60941279406000c493410d800624a2070c02712e503160b48d36817b121c567408d888e1992040c003001625c2011c5c106d50076242809f0fc900560118d3c8017002c179801d05c20054053808d1ce6112c02e86411502412c535849b000612ac0b287af1006054c0ba810302c602041e683b7068a0aec23f80f907de2f3c3f9833310d502060ba816300ba412c2d180bd01020b3c00180a302ea04f437486ed0eaa3b7c062800305a62c0a062cae3018a4032040c00305222b640408b6a817b000c55288c5153e09d4927408d85e6029c005801d002a0b8405e81650faa481403182f9070e023205ec0bd0039031657180bf11ad023625c800313fa0fcc0b2808d01c2031425b84490f15029e053800b05c20f6400184c5013a054205ec05d0511029e086800a8067413433c80331ab617a40bc80a6801b168c2ce400b85c2005400e80bd05e6086c00589cd12e9002e444852d0cf200cc24d805d001600344b5894f025a261c4c2844b0c82412c0ba80a30226168c4c081fd091610d4805870f024d04b6296849b00ba12ac4ba844b0c8229ac82581751ce6200c54082f90b46055c0fe831b0e4a1c9c39587551bf63d541b683b9079a10ac4b983ef1e161fcc2fd8801102a2022006c52d12ae256c4a6896315b229ac0ba828305f2257c18d82930e4a25643aa83cd0699002e296805d07b20034096800b02e6261a005c49b0b1e1a3c82583210bd20064005817902fa02c411e4173832a2652096c957038a256a05ec88912ce0b8400a801d05e60c544b58375025a25cc14183250e521d1476f80bd12da0f342078968817b0a0c19287251c1a246c05e920d12a904b624d805d1e361cf40fe82f90b460c6c392872b1c1a3d54864896d079a0edc0b98165098641ac096841e82e7194449481730bb90dd6179801d0a5a143a1b6c96d017e40344b9434d95b229fc4ae431592ce25ac18a83d1069a25b445c80c906223eb42f4827119550d3602e8f1b0e7a0be42d1896d06fa09c405f86c0862b0f641e8896712da14b4126837d04e202fc76687551fc225a20e2c959069e0712006c3d1001a269c4038d5a84d709ac49840a78bc6445c053430b9a1a091469442f1974a1d32040c113013a11d200ec08100390b4e21a8eaa8577000c55088e305762d4a167c003013a236a086c003021902363f086c701f21dac0468c74854b03ec67741598862102200ec979003a259a051c0ef1f0a21a200ec4c5054a028c179849b0cf20564225801505c20bc4167896f101a450c30e8f85008e03bc00e83750cca190c322863f052a377c82f83e6859f25b41e6894f052625a2152c015054a028c17983ab1ce605940ac844b09560b8416983eb0c3a3e1407782f1059e0c2c33383e685a7040c4b780a302b20bcc15283ab1ce6059422584ab05c2253c07d8bd5059e0c7c392864b12e50b3e14a89730c8a04748e2842b0e4a0d343aa844e854b25e44b384c507a2101c4b640df81be3052140c069056907366298c47055230ea051c4b305c20194051416380062bfa051c0a30822222a0acc01512d5054654482a515f9028e05184b305c20a044b3410d802a2bfa051c46105c200540b182f1086607343ea8165021a135c035833b06fe110c1f584ab0146305420d82db05be163c1e8828518a20b3c622838b02b2033c6268685183238740a8823d01222db2086c433039a110c53083eb0936110400184ab07b239b41e6841b05064714394872b0e9e3b7c94e8f5507d204748e682d3101e1b9c18585fb021a437431680ef1c0a0db4740430b87d6126c25585491c6e1a3c004858517c90b4e001907b12da1fec2fd91270dce41220e6c4510006103420d83d909ae0a4c4b7416385c212340018f1f12f1052e4d4800316c9048e5048003125904462d383a8814701ac21f84e8802b) (ReplayFast.packedGroup 6 0x495c0bf86cf0c76036c1218958838b000c0358603038a268c4ae83330c8a0b541a280771899133e13880fe88c303fc1e883d900060f5c4cd8271000607144c6428187a20a02152c82704710a0626783fb0f3e03fa121c2d5050103fe1ec84a700060f5c44780ff0016090c44b8461233a238c199888502060a920a6c0c10b66053207fc00307ae223c44a863107b2129c1e880ff1121090e00183d7111e19a41ec83d1094e160444840f381e6033c0ac4207840e090a272c06b16a1115e5a88003131d102e05f8b00880304d40018280868f000c1a343a5932e000c5ab43a392f60bbc5ab434780fa274a19cc0dd12650c660e892aa85930bb4095414795ca03744ab412391ea037444540f7801605ba05ece0d0ef61bec3ad910b08163efa03cc3190b09006e19c85fb00160b8400d800301020b2409389290c3a10ec49691372205006e2fd812b00160b8405e801b024e1b1c5b4861d16e6115c17c8a6b00f1006e05e85750bf604ac07b801b0142330a05ec91d0672261400589830cbe15d42fd822708f204ac69d8d3d1d2617444c08d3f0c2e187430f8f17017a13740a38ca0803704ac170801b01ee10049168122817b002c1708983131602f44c443398aea11e409582f30c3a0c840d083170206330405182d38006020448d42c98256002c0018081124e3a4c263424786ba01d2122c2d70a860b6a11ac8e311de0ccc478423186122c32113c22709220bca113c227048a08d4179812b0d120402113c34709620e9411382c30fce054c91f82db0bee0bcc9388313067e1a1c00b82d32095089e19c8245044e08d4118812b059215ec1238d4f0746335a1d2c347048a08d4095832f0af10e8e1598d8c865f3b642fa832f0fce057a1a3c245046a04ac00581691986341c1598d4106731a2417942c99aae33741598da6848b089c1188339048a0ce4164811d020612c4179844707d611e4344868d21f2142a164c339044e08d411882e1048a2b741c482c902560bcc14586891b3e0b0c2c142c981c209cc4c383390462089c1228add131618c4005898301c212c408183eb08f204ac17083a5057e26244bd86890d1a0d1c27284450a2643e41d14245801605a468f8d2902d209141238d0d059203122c2c917010224ca2c1cd571b4e0aa46c7450b8a360d1c28385830cc90ce623c810305b60b5c22382f30d120cfc1a3851b2286141c02390170cc90b2e25782c305963b1c19c850a8b0714441d1457f9b9a3b8420f457d84b2351a256c4ad23b90e7e1cf8c3881db03b414c4575801605a2080c1011aba15d46d6457b9b7e35941598cec8af3298c68345758566338a2b9c41b025515c60698c5c81030c0404082e108761ec2095c12b129d15be17d8b04881b1454582405b80b625c20adc50702b5085e6458c5f055632520f8c1f1042d06360f8818c845307c4114418b8316103219ec33d08190dfe0f8837e806707c401943a3874610322b5c1f11859158e0f8914e86a70d4c206455f83e23ffa053c0a70819004e009840c8a17142c206412583e204922aec6d7081915667dc840c8aa707c461f454d83e22fc22a5c5c5081915260f88dd48a8f07c481c41cf83e2073a29dc1f1225507a60f881e8859f0b3c2064533a34e1032298c1f1230514960f8877089cb1394206446788ce10320c8c1f10321148e0f88e14897312e420645218b0e103228dc585081908d611a840c846f08dc206418983121032118c231081908ae115840c846708cc206422d845a1032117c22f0819089e113840c844b089420642218442103210ec21d081914560f88de2815b02b42064285850a1032121c243081908f611e840c868f164c20642398472103219fc59708190c5624b844300163e1430e9143105a06dc2498691008e19cc1cd8347062a0cfa289c11d23990ee61dc840c836f002c0db862103611186005861d228606dc35c43b988c20ee218ac461062900ce2308032874711841d140a588c20292287c461144900d6230803480271184009450b88c21652284c46118c9141e2308eda877711841dd44f788c21fca0e0c461038113be2308e6889d3118476744e588c2192208cc46102311386230904689bb11842df44db88c21b9a269c4610a6513462308e628987118478644c188c2160a25cc4611bbd12de23084e0815727f400189208127118421580ab02aa024a252cbf51cfa2f2210bc46109a6166c26e85551449085610a8d6318f208646b44215842a085c6db4215842a084c649449380163ada084c4610212398a248c58f0819100e2438439080512266838d2b0552350223cc83900061fea196c5ed048104061968100847708ec618840c88eb1324724418da222063402081f888e31d3c8e044618ffe000c41e413f827e1bda22dc78705ce3d7a11fc2151aad07e60fc823f081910262048a511afa080c6d1445396062bf41998afe8483090440e840c8343114c18081a088a727e418189ec889f19bc53a44318e523ec220fc1132111106e9378d06882310ec035913f0efe1d3c3a28edf1ee241ea0a6d23b1bd20532207c43b24ae3a5a206ca59000624f2204ca5103ea083c6c441fb999207ec6b482031a9d07ee0fd82151b11101e18c8930880b2d6c001899e87f7118458443e78006037458242ed85da0b8c4b3438981ba019219ac2191b4508161028d7c8453)))) (q (q (ReplayFast.packedGroup 6 0x1264007904501a207f402040578786022c02b404188c207e4876865f0d5613bc620807b190900fe02f8497000a0024068800f21021364236904b0896046c7298499090217ec019800b012a010411180b10106444c13b82d50b8e00fc1e68067064e25ec4c28989130225f42b683f680cf000c9118256807f07f401f80f906ea10d43b586c3098a09d41b6400f800a017c236800f2095017e002800b00be052c002800b00be08ec1038087209619dc0f7405f993a112c320805f1c06019c04484ac80cf112c0688005001600cc004805f00ce02440fc8503095e1fb4314805d012d024604883ad14d5019e068850300be380c002800908f200cc00584af00ce07e42b087ed0b8e18a428b808902b501ee6cb8d95195201ec6c9408994d6055c0b240679c0612bc1cb8a6b00ba11fc0a9816480bf0014068800b016a0bd4002800f8016052a004c00b041100160078009089600cc03383a107ba155c337800b000a11e406886150c8245041dc8e5f06aa0c54280837b1c0612bc02f803707e208dc2fd81650a5a0a640c6405f81124392007c44b0c824504068847900660f242ab861509ed0026225803301a2019c004800b000a024c11c80b707a6197c257800f00ee017c0d78e0b01be22ba007c44b00ce00cc0688009001600140498239016e0e541e9865f006604841578fb50b96003c0ef4121875a327205bc55b095e155c33780b68127024c033c03308da019c8254093800a0894004844b0066002c7018121048a3b442ab83d307360e542cc809302c907661d182e7162d024e70184790c82112c257809300ba0ec448284288243112c06880050c82450423c8033001600842ab83430a4213542e3850e80431aac32f8353209a185425c904507ba145c1bd4009800a112c320914101a211e4019800b07d60fbc17a84dd00124204010835307b9002617a844b01a211e41f684771ca619048a08519106a0fac1f880050bf600cc005829d0012155c09082d503be44ec0c6cdab02bb11842288aa11f222a12090c4691c060b5c460816480130cfc8e54005889619048a080d108f200cc00584af03e219bc7398fb3209a18542a384c10742145c292818d054a0b542a98005001207d41cf842b02a604820a5c1d905e1049616a831081d71d6c1da40d18eba06d423c80330c82112c00584af01a2052c09281d30a7214fc16a850f03b213841f78ec7053203ac008801706b6172c1e4815c83b315842aa823a82bb155c11d4125829603443ae8249029603443ae8033001619dc0ec844b08da380c33b847d08ee052c068875d036a11e4019800b095e1aa409281f702b90496257855709e6049442082cb14ba1442124c0330016412c7128e290652132c178415d85e20c4427c815c83ef12bc0ab82f10a2213e428741d9855e38a419482f082971d7401981d9051903463ae80330a8a0a34019875d0a7a14dc23c850f01a2151422581b507a6155c005823b055607e2068c3cd1c0100d65ff8be9054e2f32019c4c5006a0924019835e806b0924001864107b2112c1eb8035068a0f4400582930066265c0a589a113623fa424580d103ed00ce1eb866f059e4a94019429387b200d41eb83f90492000c320844b068a0f44005896d12de25a44b580d1066607de0fb8d9284930f6401a800b04920a4a163c2ef12cd0aae3118c6d0eb90a4e1ec803507ae0f442258479025632740e288690b462dbc5b283a50ec22d7a124c12b020621a4643896683ef17a464e403587ae190424b81c30d7211e401a413b8ac217c205ac47708d2140c05a403f91c6329413a8b6a804300841f590450a0a11dc8e5839b1e79008609d8319004204ec01f822117de1aac421835d049100fe09d86ab027600ec01f81d1232100fe23b84690d2e210c20e813b03aa0fac213866503ee00fa09dc293083a10941bd8843004211dc234883f0d2604ea14fc26f05d504ee41f81f707d62efc1db8c0917aa04ec4c041f787e20fbc14f81f685271074212837b0436089c2524249844e04ac1f783f105e60a7c33c8249058e0aac2a88292894b20fc23b84690d1e0bca155cbb5177a0aac5dc42c797a2303c1558c028493302c5e782ab180107de228835f09d100fe5538c108043109420e803f00421f34116902f06f500860208425083a0084428837a8043074401040b58d2a472a010c2c7254a08cc05a8bef02f20084859862303ee08cc311850b025609241588856849309245e141f788ee11a434b83eb17922fcc5fc867d094a07da285c249178907de5fd82b1158507d65f781f7177607d45db41f7840207dc5f944ef98d6259a274cbcd180e0aac5ff42c787a605bc5f040eb8cc610ac16380ea89a3286c3fa88aa899f17b4348432d865a0a92101c20319251186228895088af0e8495243359b3a0cd4644418d831a0a92207c5b3081d113e4a88c7100c904fe097813f21a1104e2dd85b709a1053e2488285082502f61be8301018202f40a78b8d082e410220fd1e51d423ec2193c35f1b390c0e4da89ad1f0a26da0c5c28503150bc661e823a84630bec1184281886a107a122c49f089d090e337847909d2443c2fa8326838b19bc729832109de190433282c3048903ce2b5849081a30ccc07980d301a20bc469140ff860615da06dc3d10502112c1ec80ff07ae11842678003038a115c2d980bf0606) (q (ReplayFast.packedGroup 6 0x3dc9538be3005d008602a8017012a01d41138001047a075c010812b001605ac68f841b0bea1f9c02b8d3705b201e6162883280ab005c04a8075044e000411e81d700aa00e41a440558042002c0b7832f000215ca010c017012a01d41138001047a01540eb802105bd01d60008017012a04b40eb80d880ab000404a801700aa04b40ed80d880ab005c04a8227000208f40ed85ef051900ee113823c80430cac17b40018002067401d81d1032603dc26480550615000601d81d11c46460404a819d0042089c0ea80170256361c6c48d7d00ea36346c285d500f2000400180170016048c0b58d1e80f3005c01d81d1033a35f4067918d194d0006000808f0d96183403d4075802e02540ce803b0042089c6c48385071645246c240218a620082038c1d10719008600b80891b460814644401785e601c403a866f15ba005c82582da802f086c179807100ea2b7400b84b1044204ac2e581850042021c080407580e2002c1708389051602dc02d82e10f9101c6179800b02d201d40c2810301ce0fac24f8071062e2f7404d407185e6127c0384075801605a409582d321aa259a00bc21b0442497c00b82da80e312bc04d85cb05e901be0ee807480af29ac00d40178256006c02e904b05e615840ba81ef0206005c14c810080a704ac6458c79054e317a017c03900e201dc037805306ae190400d4021825630145f582a717a9006e23c801b09620084223821b05e6089c7c2861d093e1a3c0458671005e191416a808d09a6025a017c0b1016e006a010c01b00160b841c48057004200bc16a8079136626b435f895e80f30b841c4800b086a01e44dc896105fe0b0203cc2e107120a54752402f8042040c02b82d700f23374170801b071209aa010c05705c2006c1c481030256002c4c089831bb23a4c3bf85fb1dbe0a044ab8081004201e466e800f005e06ec678408185c2006c1c4800b0256260c6ec877f1dbe0a0416a895680af002c0b7812b10d2006c17083890256002c07d91ff135a1afc4af82d500f203f449b401b8256002c0b4801b02060204661401b80ae020c00581690256006c7c2811b0af1006e00581691a0e069c22383f30256052c69c91430332089c00d81711a7a12241c58e3318dd020e0058169039634a416a81bf1a1a092c8e44057801605a417984470256187424f914321f2388c244402f9302029430680571312040c67580ed1996020c0e98e2318da0754113822b126633bc1c88c5f19e633740368069005d03b6005898317aa2f5c23c81810202054c16a85450a7214fc076897b09b63f544be839f1e91054e49982d7058a01e40d440a5820633da02bc2c905c2260430689890d22159c28f8491067e26144be8057130637647ea878112f63d540a940578d22124484b8479000a124c02b8103014a0a6c67a41538a8a054c2ef415599e633d42e88cf082a70a7c499414d858e2c2a09dc451089d04d60e58190824b04ec0fc411981120cd2050c0a105e5025e08183eb088e450c30e8665008e06aa03cc21b044e0bcc07b8079023a025c161832f024a057a04bc0f705e6086c113822b0ae6191423c812b020606141f584472286187424f80470cca43e404b868f09ea046428884da80f3086c11582f301ee04ac03c8103088e187424f813482970ffc1fe8135a1f2122203cc0f7025604d420d8d0700f2346c1628d3b035a343209ac12b001605ac2bc412588de21f2090cc230ae2336a08dc1990035045e0e885628213186431084b6812f025c5ec410583de172c38b40df817e103a068c43923ca39ac3bd877f0f0e117c3aa874f0e5e195c1928c81063d02de170838912cd02c6001800b05c207cc4b8408f811e0d92040c08110d1027e00890f30705025e5ef82a917b5020604080fb098d024e4b989671ab23762048c88907ae12742118447088a25a404891fb0486399a048c97512e210444bc408f8d9a0002045c1170ce901160228851011a0412044c0890422083410d8db68113324c107821b191d021e34586850aca023a041c1d30a9101ee70b873080cf156419f833680bf000c051922480af002c36884931ce6112c0b2867309b6141c1ac866508e614340aa83c4808305e40be823a807f15542614035861a0532019c11d061e19341dd873f127e132c3584025a2520092015c401026a129c001806d05690096445809f12f9008619c8a46801f120c1d4400786c21e4c3ca87350d8a00ac04f8024800b001406885fb00660a34003805d20960b54010800f02b9008606884790c82125c0e1861709b9003e0028033051a034416a81cb0016497c15b4007800a03442fd84790066112c00584af01660a340eb805d209611d43f68007093639cc18a800906a6146c1dc802107ba138493582d509fa057404481090fee00d40078bcb055a2f9a007c2a305422f1a003c033000a017482587ed08ea394c068800f007e001c24b8628807f0494146400f8faa18a2003c44b01a200cc32084af1ca6412c0ab815308ea472c6a8400580be11b4825800501a2002c007803f0a7646042ae80070b9500fe225864101a2003c355805f092e12648228005001211b4825811b1ca611a4019800b095e00fc0fc8e0100ae0f34020800300f6019c47c407b897e0bf2033c0030522231447882350ada0bbc6d84041800a002402f846d2096125c005803f0066) (ReplayFast.packedGroup 6 0x141fd83d707a22bfc580809d02b20f840198acd08161162006c08700b6131406480e3000600141fd827100d600344b987bb083210547818f7d094500361e8896d001a1cfa071c003098a03244aa824d04e2038a0a5c06b0a4e09d42ee87ab0f4a39043a4874f1fbe170c1f084971ee1021e06e84b30192259c2628093227e021c3c38271061e1b640aa40878006255404384c481270fec049867906be052a0aac7f11285052e00280108127024c1fd800500b5024e1fd80010006123414b88c112de024c4aa413f85ce4062076c3011d65039e22d90f08193135c57e40c381f212a424a90d10f5204fc37b867b14c9023e0db84430f7a00bc1cd86b8810f09c420f407584e61f0202ec16f070d005670880c280030014000801182de01ea000c4790002071401c4001811e000c2268447000a11e43288011002a19e419091fb0162055428a81030606000413380ec802b00440478003000a26dc047812b05ce004422380150c1a19840434015800a2cca008c08f089a111c2108005025600448de84bb0b7a0f2c23d82af00ea0f14431807a8023023c001844d088e10b409584790022017482587af0b46032419091fb133a0052064c039088e023c02e8e5305f23a940ff401180ba004203ac2e700ea2ce2008c08f088e04ac23c8e5305f20324008899d163a406417382e302aa287c05e8ba0802303240478447000a04ac008814b00060b9c4d840c9811e001409580e70022052c173816d0192134465040e79ca60be4047844d088e0014095847902b60c840588155020605a417180e682b73a9403ac1d905ce01d4592408f888e04ac23c815b02aa040c43482ed011d056e0958447020600e4434808e82ab1244190802e8027004c0928506826725f406e840480ff0394292801a80eb13c41588fd480a301d4028407983d207b409992a480a3055403c807f00a101e603c839282ab015403c8da282a7149407240018002133a0a6c0010659049600081248297000441840b5800202d2020c001008104e6000834a80cf0004033413380023cf2096c00104f904a6000837e82470004299411b8002091208cc00104510406000818a81fb000419e40f780020d4a076c0011b35039e000879c81cb000441340d380021422067c0010a95033600081f8818f00041cc40c580020702061c0011b5502de0008206816300048ce40ad8002119a052c0011b6502860008694813f00046dc409b8002090204bc00119d1023e0008cea811700046474089800236d2043c0011b75020e0008cb4810300046d7407f8416011203dc0011a6501e6107823e804300040108c6680170004005858d03f50166000800b225a0e8400081fb001500c6000912c8017000419f835300fe0f5c120869107920f4c005839d20a603841c2800104761724120867900f6020403c80310106016402284ed0f361c0417483de810700040aa83e504b2334203cc0011ad217446b383e50af9016603c825d1972016412c8d76810300046dc8d6b1b8601e467a407b8002360403d8d8a80ff0004005833f070a19e40b78d331a3e330c68380791a7901ee6a78cd71b0a36240c384eb0a9e04a203cc9df030d002e000833f0482002c718401180023a62005c07b0792000403f800b00f60f5c19f800900220904056823b051a031c16a816502660be41eb80e10b9202041e980788103000c07888db031e04e203fc00b00f60cfc004831302660592005c001067e090404f807b00120f5c0708e7307a6172418b81a100f2002c6de407b80020d4c000833f048219e41c280ad002201ec074816f00020b941f3834d08c101ee0b580c3062e068468a8d011a6a327c2a8807f03c901e64ba897912d2067c262407580022112037c24d000603742b7814680af0004624405580023672029c0011ae501460008d62808b00046db403b80020dba01ccc7106be053201bc001081100be0008690805b00040fd402980020852010c0211b12086464140218402080a00dc0010231005614480151346263c5fb899a802b00542bf8b1c802b48642bf89908017000c0c7400181ee0bcc00a8c6f000230cc10d800b1942005e06684c4801719e40008c33002a31bc005822b1a52034c262400b844e34f40008c33002e347c00a8c6f0042341c00d8d3f00160e14276879b0e0200b40d3817b241d002e00587ee803709646868e391a7606e42e88028802b005c005816f003600bc11990b3002900be00b8d1f0256002c2bc841b0bea0cbc3f380c500ae01e416d401b801605bc000812b030a040c719855f1b8e0fcc1178233070a470c683848902e20ffc69c4001805e005c07b80010bea1f9c02b82df03ae072461b8d288003000407b8fd1003615ca017c0f70256006c0008fd10af1000600d8001025600ec01780710d56133410b87e700ae0b7a017c0010036014c62f812b18f20acc64a803b0bea1f9c648801719060b5c16282548043005c017401b8036008401d82de8043006c16d80f7004238c4072810300720e0c3c28051059a42a4273402180360b7c0e48017234615d41d7401b814200dc01c8021008a38c41d881030036039422386410cca10ac1b9806e808b0004050812b00760b5c322835122ba31e40ea821f0022011201dc01703ae0744017c12d00750086257801a8003005c04a800100ea089c11e81d70042))) (q (q (ReplayFast.packedGroup 6 0x131405d81151dfa499c37c8edf0079005e00c8017000e0fec0058003007628140938491006e397200cc00313da005c24d800707f6002c001812f00322b641678123021e199c0f391631bd62ba200cc017000e0fec0058efd060e1be438f8197080e006424882cf005e19c408081e10c4d00661fd80030095005e022804c8017173c05480310016005c00c83fb00c60074849804c803b001c2e78063091e0fec3198003003a0324293805901ee06d42fd804280b301641fd401d8936078a00cc031000a005c00580a90032131c0a880711bd90066054800b0062001400b90bb0006434437f87df1bda14bc5b84017801600c40548017019200741fd8079000a42ec001843f21a2006437f8edf0fbe3aac6f68aaa80f3001425985cf0006204c18a83470099016602c8efd02a2464c8e0405988e21be200ec017019202a4319800b02623f0c77e40178062002c00b40198df21f6477e8ded02a1005e24b81e2801702a40188059009a173c03c800b098a0fec221849b04ea3fcc94e80c90fb21e940bb8ded00fa00241e685670f8203c2005c4430936131400283152286187404783cd0032005c7b183130462002c8f3801c80f300c402c804d098a02a42e7807900f601fc5568313063501fe262807b00f20f4c03ec00316c203d40a0407b8226000c0da80050bf63e4c1f040798192003413a8113009e3c0c36e8e9b1bda000c5b880490e0a0f245b0407182263fba02cc679006212cc02c805d80fa04ea02cc031000a01161fd81a3025500f600184411d562a8a01bc5fb005d00c61f38029815204c41838ee700b5008600380f6803b324491b8cb680370444070400b807a04e400d800b005e187416f400b800e006c01e800b03ae03f200dc3771a5d002e2828070800f006c00580070251006e00d8223001601fa00dc00b01ca002c22b8036801703640e580b3000e002c0f4801a8017002c952814c80371494050401782f205f402c4007803a025400b8029093605bc00e801b205e001c10c80171a79006e00e8017012a006a00bc01d012a005c01084ff022d0086069813c802f00740038213012a008409e8031187607ac00b8ca28043007404a849b00f20174262401d803a1284952401d8936059c24d801d01ba1034045401d80f6131413280210936127c250848108d626044be89831bb210bc3be87870f021c8c36c8f55008a26140418081079e0a3c00e4083898a42e448e4081804211ac24084a1093601ec4c1849f130210bc6ec877d0e461e047aa8045130a02340644045930625f426282650b9e09ec7d385a306fa25fc02283e280f7208426240218942131495282791912034c25092a5004101e60e580d880af121c09f405181ea1312026c14912ed00b612880c8804b0f3c0064015879a0322009c43b05f6243c25e804c8023004402a812b0c3a13140b78103198634a413880a28023004400980550256187410e822d00b229dc0a280148023004402a8025005a00860108135005100b62a6807900590096028854d0035004607980550b1a1244095861d002200940744055805e12442c692a5005e17b401781530921014e7ab8f7914cd011605c801c8077246400189e4800f0154003803b008a02cc05692a4808b015406c81c700f602ca003c0b7000e02d4014400780aa001c2f680b6800f02dc01d80eb00aa17a402280db00ae020c04080a50112022c029809f000e0b72075c1cf00a9036e02a81bd01b1034e2f680b2807700ec02a80d901a6072c014403b80764a92069c0b5016f02cc02a40b58bda0156262826900a902c61ea80c8815b0f5409680c88107022402b81b300a502061ae812d0076387203dc0530bce027c130808300f6205c12f808080ef1124064401f8012159c0da85fb1c0e0c8c316872b1cce3d5400f406793fe000c491403f801206d427d8f05007e3eb2025c04b130a30ac095404b821a2812024c9ab00062d9a021d06f1f060ccc07c897c80770e6c02480290076088c1d380370076072c291403b874e010c08c83a700860de4016401185c60042009c12b002600ec0b7804b002100ee0098491005e1874081812b07ae0f640588077005600ec4348453184900ee00080da80271244017861d0206186c2fd8001025611e40568543029e0a140098125082602dc069851700760b5435580b50856042c07580671ce6126c2628f9502ae036c4348121052a3e4c58140db8006036c4bc40eb87aa4114935406787b6386c03340e9814605bc0818c5a811b04cc19984f10bf600bc2b38491004a0e3a025c40705ae012c68382a1055a34ac66180e9058a2ff4907404b85ae0b7c203808d19860ac41518d411a56197c02582c51a7630cc0d98d0c811b0b5c16f86450206466445a808c81c703c44b640c18c9a04747414035806a118c06040c587a60322060c0c1006a29e412d845f0df610540754061817e018451a409387b20032043c46d0f5d00ce23c80c4801b00cc0498003001a03244bb84c50006021c4b6852d032a2552043c43d000609c4043805b07a214b4004897312aa159c32d408784e2000c89f87870e5e3ec429689548067236c00680c91616259c06e805b000a14b40da83fb159a17ec01990cf160e1b0c29387bf0cb100360648087098a016c00283fb001a00cc5838ff3159a0c3c3269043029500ce03589671072) (ReplayFast.packedGroup 6 0x100c303802704a6006c068802501c5000e0028003000d002e21d91030efe3b7c3a7909f0c0a3f6c20c851d0ca90006203800900da001402d812b001e00ec00083fb088e000c026849f1f0a18748a183b121f2011c71182470399000e0958021000a016c02b804101cd0006002800900da016c010800f0076000400d8003096a100c3188481090a013415f800b06cd0006010800900da000c002805b0256003c01d800107f612d42408487090a39e41b3804d001700b404880e08003000408d80e1009a09fc07340098042001402d8dd10ef63834004802701da1312004c009000a0084009802b001602e40064009800a016c6e887870e5e0024070802104e60a1c191400d823a0c3c4a0400b800a016c6e887811eaa1e1c36c877b1d361c2c00480e1004209cc009802b0016006400680e3098a00d40b7811f005a004400d82871eee18e42d385dd0bb6138c2b486a10cd6098c383819a802304741879299077a0582006c0050042004c015811d00b637443c08f550ef61d5400480e104e610ec20785a900ea006c1d985670c9a0c3c20b84c500a605bc5d18407026e0254082809b03960332004c0050042004c015805b01621314018802d02de038c05f80df017a0aec00d8b7b004d001e008804c800b0034262800700420a0c002801b089600242558479002e00b400e801501c61de47e38a2f004e0134015811d006e191401d812b020603ec5ea8c29005e10aa00ec4c5000e008414180050036180c01580290042001400d84c5000e00242958f451c821d241b44017898a001c06283c9009e038a004c00909890036010800500360fec8b680068013001c002801b001a0fec004916d12cd00360348407000e001400d800912ce318c16a802a800f008407083d101c600741a784c5000a006c00b80fe800b1314004800507f611e44b3800d004e05941b5804d093600fc3c5800705f201dc18280e0801b00141fd8967088211e4138800d009a126c01f800705f2007c070400d92ce09c400283fb008600ec24b8443007a0034015403da53a10c2006c44307d600141fd8093001a038407185a9007a04aa021c00507f63c3c095404180820004143403b828625ba010c00912cd004e01d805b0006004c4b7842f00423764008877f07f61d3c90f8054802700ec02d8021002200cc1fd8013003500ee01c803b00b6008435f801b000200cc1fd804d20ea04aa01dc00312de00ec752805a80770ae401d402181c200840268d5921e100860708c6301aa006c010802c808309cc070403d85ce09c405f80ca807701bc45c4037818e0c52003c007024500d61e380c880630f3c064402f86e20322016c43315fd00ae1f48acc804f11744f6401b88aa2c3200cc83700061fe2005c83b00061ff2004c0030012002c4f64009898a0d0402d800b000627b400483d1098a000c58382d10782031457f400d81820032005c3e7001600241e884c50036038413a8019004e0fec015802d1c6e3a042fd8331079a026406485a70ca61e948d4402d87ce00241e6800b023a0f9c004802b22d6110c1f583d1098a006c07082750032009c1fd849b000e11e425880c9015e139c293802d036204241c0867308fe0f2492580851da2033c04c85a700d6313a016d15b011d00ae1f3800907a2131407082750032009c1fd810701f2000c1e680c90a4e150478983c91539009e23c800b062a0b5402f8103051a337200cc00b07ce002401c80188037047400180050c9a14b400683fb215211240838aa90206189406080f917a5006606e811d00060194002864d0a5a00341fd90a9020e2aa4081862501f2025a004c0f1001200641f3816c8033006400483e68033060c2624009804e002406480190989002626283d900120134013800309be2c1a004c02d07f6009c1d5800b000600bc203801b001214b401a85670b5209bc29485d90f421d540d2900c803700bc203802d07f6009c1d5802b01c2006c1378529226602fc262402b805e101c01383d9098a02fc04e826d005500be003802d004e0e1401880e107b2124416782850202029c01780410ce2136c0c485350c4e0cec8ca85f1019a06142e540358936001c09180e080630144013402d804e002c26280bf013a00b407082d5080e09b41ec802b898a00ac06480d71f12310a016c0f5004f131401380e10016058c1e980c9195e32b41fd852b00530b54203402787ae058a00cc09d00c1005e3338669009a001c167400b8016009c00b8031012600c41e883d7003213140018b610092027405f837d00521d7c36c9297003900a67f0801d87b2032200cc4c5002e037400e869b0031007600e816f0006005c0a383090c76044c06e887310e2002c070804d000e004424883fb007a110436e86c30bc21c6c74d87bf080e119415e86a30cae3e7414285f3049e1a64693401d803a002c34d80e100060f5c1e88ae316b20c241ec84c50626139404e8c4b00e6324200ec003159a16cc00580e10c760c2435187d90fb61d3c3ad801d009a001c248802900220fec01b8ebc80530f6401684c4803b1a6c00b80dd003319e402e40178016005c0148005089603841eb83d103c23e5424d804d003200ec0a880ab00ce42ec31d817f09890066001801915d22b8c2d980348033000c183878316c2030c5b840178032005c26280bb003a0efc0b9401d87f6)) (q (ReplayFast.packedGroup 2 0x6a000c0050042004c01582d50001001e00080050042004c015800705aa0fea003c00500b6002400180e1227e1dfc3a2874f08763be42938437082a42ac1b180ef07ea484c01d400380060fec002805b0256402401d80070066006c010831d0989001e00183fb004204ac002805b009a00e402b802301ce) (ReplayFast.packedGroup 1 0x2805b0042004c01580090006038489f877f0e9e001c026800107f63be4011800b0c62009c01d8e79010e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23342 : (runProg 6 (evenMask 217) (s23342,get4 s23342 0) p23342).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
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
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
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
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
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
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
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
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h29 h64 h72 h76 h78 h87 h90 h92 h93 h96 h104 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23342 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4154 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1103,(R Z5271 u96 96),Z1103,Z1103⟩,⟨Z2202,Z6506,Z2202,Z2202⟩,Z2953⟩,⟨⟨Z218,(R (R Z4752 u72 72) u78 78),Z218,Z218⟩,⟨Z1220,Z5507,Z1220,Z1220⟩,⟨Z2329,Z6967,Z2329,Z2329⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4878 u72 72),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u23 Z1580 23),(R (R (R Z5710 u29 29) u93 93) u96 96),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2556 113),(R Z7299 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3491⟩,⟨⟨Z883,(R (R Z5151 u78 78) u96 96),Z883,Z883⟩,⟨(R u109 Z1930 109),Z5793,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2764,(R (R Z7604 u64 64) u128 128),Z2764,Z2764⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4272 u29 29) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1126,Z5302,Z1126,Z1126⟩,⟨(R u107 Z2228 107),Z6755,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2989⟩,⟨⟨Z265,(R (R Z4774 u72 72) u96 96),Z265,Z265⟩,⟨Z1312,(R (R Z5611 u90 90) u96 96),Z1312,Z1312⟩,⟨(R u109 Z2363 109),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z559 u76 76),(R Z5065 u78 78),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5728 u29 29) u93 93),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2633,(R Z7334 u16 16),Z2633,Z2633⟩,Z3578⟩,⟨⟨(R Z985 u87 87),(R Z5170 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u104 Z1985 104),Z5841,(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z2786,(R (R Z7681 u64 64) u128 128),Z2786,Z2786⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4524 u29 29) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1146,(R (R Z5372 u29 29) u93 93),Z1146,Z1146⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6820,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u23 Z320 23),(R Z4812 u72 72),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R Z1385 u28 28),(R Z5639 u90 90),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u104 Z2479 104),(R Z7180 u16 16),(R u104 Z2479 104),(R u104 Z2479 104)⟩,Z3337⟩,⟨⟨(R Z694 u16 16),(R Z5094 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1772,(R (R Z5746 u29 29) u93 93),Z1772,Z1772⟩,⟨Z2671,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2671,Z2671⟩,Z3652⟩,⟨⟨Z1018,(R Z5195 u90 90),Z1018,Z1018⟩,⟨Z2035,Z6102,Z2035,Z2035⟩,⟨Z2830,(R (R Z7831 u64 64) u128 128),Z2830,Z2830⟩,Z3866⟩⟩,⟨⟨⟨Z141,(R (R Z4545 u29 29) u93 93),Z141,Z141⟩,⟨(R u23 Z1167 23),(R (R Z5458 u29 29) u93 93),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u45 Z2310 45),(R Z6917 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u92 Z3094 92)⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4852 u29 29) u72 72) u93 93),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1519,(R Z5664 u96 96),Z1519,Z1519⟩,⟨(R u113 Z2521 113),Z7246,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3434⟩,⟨⟨Z775,(R Z5133 u78 78),Z775,Z775⟩,⟨Z1853,(R Z5767 u96 96),Z1853,Z1853⟩,⟨(R u113 Z2720 113),Z7459,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3707⟩,⟨⟨(R u23 Z1045 23),(R Z5246 u90 90),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨(R u104 (R Z2100 u72 72) 104),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u104 (R Z2100 u72 72) 104),(R u104 (R Z2100 u72 72) 104)⟩,Z2867,(R (R Z3980 u72 72) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4166 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1107,(R Z5275 u96 96),Z1107,Z1107⟩,⟨Z2206,(R (R Z6598 u64 64) u128 128),Z2206,Z2206⟩,Z2960⟩,⟨⟨(R u65 Z227 65),(R (R (R (R Z4757 u29 29) u72 72) u78 78) u93 93),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1249 u87 87) u96 96),(R (R (R (R Z5598 u29 29) u90 90) u93 93) u96 96),(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,⟨(R u45 Z2333 45),(R (R Z6981 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3202⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z4896 u72 72),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R u23 Z1590 23),(R (R (R Z5714 u29 29) u93 93) u96 96),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u49 Z2579 49),(R Z7307 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3517⟩,⟨⟨Z921,(R (R Z5155 u78 78) u96 96),Z921,Z921⟩,⟨Z1950,Z5801,Z1950,Z1950⟩,⟨Z2771,(R (R Z7629 u64 64) u128 128),Z2771,Z2771⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4425 u29 29) u90 90) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1131,Z5309,Z1131,Z1131⟩,⟨(R u107 Z2238 107),(R (R Z6763 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z2997 u90 90)⟩,⟨⟨Z271,(R Z4780 u72 72),Z271,Z271⟩,⟨Z1316,(R (R Z5615 u90 90) u96 96),Z1316,Z1316⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7109,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3252⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z5069 u78 78),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5732 u29 29) u93 93),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2646,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2646,Z2646⟩,Z3616⟩,⟨⟨Z990,(R Z5176 u78 78),Z990,Z990⟩,⟨Z1994,Z5854,Z1994,Z1994⟩,⟨(R u23 Z2797 23),Z7703,(R u23 Z2797 23),(R u23 Z2797 23)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4531 u29 29) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1151 23),(R Z5380 u96 96),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u107 Z2273 107),(R (R Z6855 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z4830 u72 72) u90 90),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u92 Z1391 92),(R Z5647 u90 90),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u113 Z2506 113),Z7200,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3363⟩,⟨⟨(R Z746 u16 16),(R Z5100 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1781,(R (R Z5750 u29 29) u93 93),Z1781,Z1781⟩,⟨Z2677,Z7411,Z2677,Z2677⟩,Z3658⟩,⟨⟨(R u92 Z1023 92),(R (R Z5211 u29 29) u93 93),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u104 Z2077 104),Z6186,(R u104 Z2077 104),(R u104 Z2077 104)⟩,(R Z2837 u87 87),Z3875⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4552 u29 29) u93 93),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u23 Z1204 23),(R (R Z5462 u29 29) u93 93),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u109 Z2314 109),(R Z6925 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4856 u29 29) u72 72) u93 93),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1533,(R Z5671 u96 96),Z1533,Z1533⟩,⟨(R u49 Z2527 49),Z7263,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3451⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u96 96),(R (R (R Z5139 u29 29) u78 78) u93 93),(R (R (R Z826 u76 76) u78 78) u96 96),(R (R (R Z826 u76 76) u78 78) u96 96)⟩,⟨(R Z1862 u40 40),(R Z5774 u96 96),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2737,(R (R Z7485 u64 64) u128 128),Z2737,Z2737⟩,Z3713⟩,⟨⟨(R (R Z1090 u87 87) u93 93),Z5253,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6314,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u104 Z2876 104),(R (R (R Z4008 u29 29) u72 72) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4212 u29 29) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1111,Z5283,Z1111,Z1111⟩,⟨(R u43 Z2216 43),(R (R Z6710 u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2968⟩,⟨⟨(R u65 Z239 65),(R (R Z4761 u72 72) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1254,(R (R (R Z5602 u29 29) u90 90) u93 93),Z1254,Z1254⟩,⟨(R u45 Z2337 45),(R (R Z7015 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R Z4900 u72 72),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R Z5719 u29 29) u93 93),(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨(R u113 Z2604 113),(R Z7321 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3561⟩,⟨⟨Z932,(R Z5159 u78 78),Z932,Z932⟩,⟨(R Z1967 u40 40),Z5814,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2777,Z7652,Z2777,Z2777⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4470 u29 29) u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1136,(R (R (R Z5341 u29 29) u90 90) u93 93),Z1136,Z1136⟩,⟨(R u43 Z2244 43),(R Z6767 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u43 Z3005 43)⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4789 u72 72) u96 96),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1326,(R Z5622 u90 90),Z1326,Z1326⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7137,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u45 Z625 45),(R (R (R Z5077 u29 29) u78 78) u93 93),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1731,(R (R Z5737 u29 29) u93 93),Z1731,Z1731⟩,⟨Z2652,(R Z7368 u16 16),Z2652,Z2652⟩,Z3620⟩,⟨⟨Z996,(R Z5181 u78 78),Z996,Z996⟩,⟨(R Z2020 u40 40),Z5869,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R u23 Z2805 23),Z7778,(R u23 Z2805 23),(R u23 Z2805 23)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4536 u29 29) u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1156 23),(R (R (R Z5432 u29 29) u90 90) u93 93),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u45 Z2299 45),(R (R Z6880 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3052⟩,⟨⟨Z359,(R (R Z4835 u72 72) u90 90),Z359,Z359⟩,⟨(R u92 Z1395 92),(R (R Z5655 u29 29) u93 93),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u113 Z2510 113),(R (R Z7214 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3393⟩,⟨⟨Z752,(R (R (R Z5117 u78 78) u90 90) u96 96),Z752,Z752⟩,⟨Z1807,(R Z5754 u96 96),Z1807,Z1807⟩,⟨(R u49 Z2688 49),Z7425,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3675⟩,⟨⟨(R u92 Z1029 92),(R (R (R Z5236 u29 29) u90 90) u93 93),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u104 Z2083 104),Z6218,(R u104 Z2083 104),(R u104 Z2083 104)⟩,Z2841,Z3879⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z4569 u96 96),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u23 Z1209 23),Z5481,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u109 Z2319 109),Z6933,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u12 Z460 12),(R (R Z4860 u72 72) u96 96),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R (R (R (R Z1566 u78 78) u90 90) u93 93) u96 96),Z5686,(R (R (R (R Z1566 u78 78) u90 90) u93 93) u96 96),(R (R (R (R Z1566 u78 78) u90 90) u93 93) u96 96)⟩,⟨(R u49 Z2532 49),(R (R Z7286 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3456⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5143 u29 29) u78 78) u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u104 Z1870 104),(R Z5778 u96 96),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨Z2751,Z7507,Z2751,Z2751⟩,Z3722⟩,⟨⟨Z1095,(R (R Z5262 u29 29) u93 93),Z1095,Z1095⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6450,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2888 u128 128),(R Z4124 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4233,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1115,Z5292,Z1115,Z1115⟩,⟨(R u43 Z2224 43),(R (R Z6747 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2978⟩,⟨⟨Z258,(R (R Z4767 u72 72) u78 78),Z258,Z258⟩,⟨(R (R Z1301 u90 90) u93 93),(R (R (R Z5606 u29 29) u90 90) u93 93),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u109 Z2357 109),(R Z7053 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u107 Z554 107),(R Z5061 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z5724 u29 29) u93 93),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2614 113),(R Z7327 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3570⟩,⟨⟨(R u23 Z954 23),(R Z5164 u78 78),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1975,Z5832,Z1975,Z1975⟩,⟨Z2781,Z7657,Z2781,Z2781⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4514 u29 29) u93 93) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1142,(R (R (R Z5363 u29 29) u93 93) u96 96),Z1142,Z1142⟩,⟨(R u43 Z2248 43),Z6788,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u43 Z3016 43)⟩,⟨⟨Z300,(R Z4806 u72 72),Z300,Z300⟩,⟨Z1360,(R Z5632 u90 90),Z1360,Z1360⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7169 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3321⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z5084 u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1755,(R (R Z5741 u29 29) u93 93),Z1755,Z1755⟩,⟨Z2663,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2663,Z2663⟩,Z3639⟩,⟨⟨Z1005,(R Z5186 u78 78),Z1005,Z1005⟩,⟨(R u104 Z2028 104),Z6058,(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨Z2818,(R (R Z7795 u64 64) u128 128),Z2818,Z2818⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4541 u29 29) u93 93),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1161 23),(R (R (R Z5454 u29 29) u93 93) u96 96),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u45 Z2306 45),(R (R Z6900 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3076 u28 28)⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4848 u72 72),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R (R u92 (R Z1461 u90 90) 92) u96 96),(R (R Z5659 u29 29) u93 93),(R (R u92 (R Z1461 u90 90) 92) u96 96),(R (R u92 (R Z1461 u90 90) 92) u96 96)⟩,⟨(R u113 Z2515 113),Z7229,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3399⟩,⟨⟨Z758,(R Z5129 u78 78),Z758,Z758⟩,⟨(R u107 Z1827 107),(R Z5761 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2713 113),Z7435,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3683⟩,⟨⟨(R u92 Z1033 92),(R Z5241 u90 90),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u104 Z2092 104),(R Z6236 u16 16),(R u104 Z2092 104),(R u104 Z2092 104)⟩,(R Z2863 u40 40),Z3883⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z4674,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1215,Z5488,Z1215,Z1215⟩,⟨(R u109 Z2324 109),(R (R Z6945 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3158⟩,⟨⟨(R u12 Z472 12),(R (R Z4866 u72 72) u96 96),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1572,Z5701,Z1572,Z1572⟩,⟨(R u113 Z2552 113),(R Z7293 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3463⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5147 u29 29) u78 78) u93 93),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1877,(R Z5784 u96 96),Z1877,Z1877⟩,⟨Z2758,Z7569,Z2758,Z2758⟩,Z3756⟩,⟨⟨Z1099,(R (R Z5267 u29 29) u93 93),Z1099,Z1099⟩,⟨Z2177,Z6478,Z2177,Z2177⟩,Z2942,(R (R (R Z4145 u29 29) u78 78) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4156 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1104,(R Z5272 u96 96),Z1104,Z1104⟩,⟨Z2203,Z6518,Z2203,Z2203⟩,Z2957⟩,⟨⟨(R u65 Z221 65),(R (R Z4753 u72 72) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1221,(R (R (R Z5587 u29 29) u90 90) u93 93),Z1221,Z1221⟩,⟨(R u45 Z2330 45),(R (R Z6970 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3183⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z4886 u72 72),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R u23 Z1581 23),(R (R (R Z5711 u29 29) u93 93) u96 96),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2557 113),(R Z7300 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3496⟩,⟨⟨Z894,(R (R Z5152 u78 78) u96 96),Z894,Z894⟩,⟨Z1939,Z5794,Z1939,Z1939⟩,⟨Z2768,(R (R Z7611 u64 64) u128 128),Z2768,Z2768⟩,Z3762⟩⟩,⟨⟨⟨Z35,(R (R Z4326 u29 29) u93 93),Z35,Z35⟩,⟨Z1127,Z5303,Z1127,Z1127⟩,⟨(R u107 Z2229 107),Z6756,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z2994 u90 90)⟩,⟨⟨Z267,(R Z4775 u72 72),Z267,Z267⟩,⟨Z1313,(R (R Z5612 u90 90) u96 96),Z1313,Z1313⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7081 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z5066 u78 78),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5729 u29 29) u93 93),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨Z2639,(R Z7336 u16 16),Z2639,Z2639⟩,Z3613⟩,⟨⟨Z986,(R Z5172 u78 78),Z986,Z986⟩,⟨Z1986,Z5848,Z1986,Z1986⟩,⟨Z2787,(R (R Z7684 u64 64) u128 128),Z2787,Z2787⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4528 u29 29) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1147,(R Z5373 u96 96),Z1147,Z1147⟩,⟨(R u107 Z2269 107),Z6824,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R (R (R Z4827 u29 29) u72 72) u90 90) u93 93),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u92 Z1387 92),(R Z5641 u90 90),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R Z2484 u128 128),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3339⟩,⟨⟨(R Z695 u16 16),(R Z5095 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1774,(R (R Z5747 u29 29) u93 93),Z1774,Z1774⟩,⟨Z2672,Z7399,Z2672,Z2672⟩,Z3653⟩,⟨⟨(R u92 Z1020 92),(R (R Z5197 u29 29) u93 93),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z2041,Z6134,Z2041,Z2041⟩,⟨Z2834,(R (R Z7850 u64 64) u128 128),Z2834,Z2834⟩,Z3868⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z4548 u29 29) u93 93),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u23 Z1173 23),(R (R Z5459 u29 29) u93 93),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u45 Z2311 45),(R Z6919 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u92 Z3098 92)⟩,⟨⟨Z429,(R (R (R Z4853 u29 29) u72 72) u93 93),Z429,Z429⟩,⟨Z1530,(R Z5665 u96 96),Z1530,Z1530⟩,⟨(R u49 Z2523 49),(R (R Z7247 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3436⟩,⟨⟨Z776,(R Z5135 u78 78),Z776,Z776⟩,⟨(R Z1858 u40 40),(R Z5770 u96 96),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2725 113),(R (R Z7460 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3708⟩,⟨⟨(R u23 Z1058 23),(R (R Z5247 u29 29) u93 93),(R u23 Z1058 23),(R u23 Z1058 23)⟩,⟨(R u104 (R Z2101 u72 72) 104),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u104 (R Z2101 u72 72) 104),(R u104 (R Z2101 u72 72) 104)⟩,(R u104 Z2869 104),(R Z3990 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4168 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1108,(R Z5276 u96 96),Z1108,Z1108⟩,⟨(R u43 Z2212 43),Z6646,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2962⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4758 u72 72) u78 78) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R (R Z5599 u29 29) u90 90) u93 93),(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R (R Z1251 u72 72) u87 87) u96 96)⟩,⟨(R u45 Z2334 45),(R (R Z6991 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3203⟩,⟨⟨Z512,(R Z4897 u72 72),Z512,Z512⟩,⟨Z1591,(R (R (R Z5715 u29 29) u93 93) u96 96),Z1591,Z1591⟩,⟨(R u49 Z2591 49),(R Z7308 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3536⟩,⟨⟨Z922,(R (R Z5156 u78 78) u96 96),Z922,Z922⟩,⟨Z1962,Z5802,Z1962,Z1962⟩,⟨Z2773,(R (R Z7631 u64 64) u128 128),Z2773,Z2773⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4426 u29 29) u90 90) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1132,Z5310,Z1132,Z1132⟩,⟨(R u107 Z2241 107),(R Z6764 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z2998 u90 90)⟩,⟨⟨Z273,(R Z4782 u72 72),Z273,Z273⟩,⟨Z1317,(R (R Z5616 u90 90) u96 96),Z1317,Z1317⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7110,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3255⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z5070 u78 78),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5733 u29 29) u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2647,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2647,Z2647⟩,Z3617⟩,⟨⟨Z992,(R Z5177 u78 78),Z992,Z992⟩,⟨Z1996,Z5856,Z1996,Z1996⟩,⟨Z2801,(R (R Z7704 u64 64) u128 128),Z2801,Z2801⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4532 u29 29) u93 93),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1153 23),Z5389,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u107 Z2274 107),(R (R Z6862 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z4831 u72 72) u90 90),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u92 Z1392 92),(R Z5649 u90 90),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u113 Z2507 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3375⟩,⟨⟨(R Z747 u16 16),(R Z5101 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1782,(R (R Z5751 u29 29) u93 93),Z1782,Z1782⟩,⟨Z2679,Z7414,Z2679,Z2679⟩,Z3660⟩,⟨⟨(R u92 Z1026 92),Z5215,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u104 Z2078 104),Z6190,(R u104 Z2078 104),(R u104 Z2078 104)⟩,(R Z2838 u87 87),Z3876⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4554 u96 96),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u23 Z1206 23),(R (R Z5463 u29 29) u93 93),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u109 Z2315 109),(R Z6927 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4857 u29 29) u72 72) u93 93),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1535,Z5678,Z1535,Z1535⟩,⟨(R u49 Z2528 49),(R (R Z7264 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3452⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (R Z5140 u29 29) u78 78) u93 93),(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (R Z827 u72 72) u78 78) u96 96)⟩,⟨(R Z1863 u40 40),(R Z5775 u96 96),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2742,(R (R Z7487 u64 64) u128 128),Z2742,Z2742⟩,Z3715⟩,⟨⟨(R Z1091 u87 87),Z5256,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6346 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u104 Z2878 104),(R Z4016 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4214 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1112,Z5287,Z1112,Z1112⟩,⟨(R u43 Z2221 43),(R Z6715 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2971⟩,⟨⟨Z244,(R (R Z4764 u72 72) u78 78),Z244,Z244⟩,⟨Z1270,(R (R (R Z5603 u29 29) u90 90) u93 93),Z1270,Z1270⟩,⟨(R u45 Z2338 45),(R (R Z7033 u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R Z4901 u72 72),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R Z5720 u29 29) u93 93),(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,⟨(R u113 Z2605 113),(R Z7323 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3564⟩,⟨⟨(R Z933 u90 90),(R Z5161 u78 78),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R Z1969 u40 40),Z5820,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2778,Z7653,Z2778,Z2778⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4472 u29 29) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1138,(R Z5344 u90 90),Z1138,Z1138⟩,⟨(R u43 Z2245 43),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u43 Z3009 43)⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4798 u72 72),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1327,(R Z5624 u90 90),Z1327,Z1327⟩,⟨Z2435,Z7142,Z2435,Z2435⟩,(R Z3262 u128 128)⟩,⟨⟨(R u45 Z627 45),(R (R Z5078 u78 78) u96 96),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1742,(R (R Z5738 u29 29) u93 93),Z1742,Z1742⟩,⟨Z2659,(R (R (R Z7369 u16 16) u64 64) u128 128),Z2659,Z2659⟩,Z3632⟩,⟨⟨Z999,(R Z5182 u78 78),Z999,Z999⟩,⟨(R Z2021 u40 40),Z5872,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u23 Z2807 23),(R (R Z7781 u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4537 u29 29) u93 93),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u23 Z1157 23),(R Z5434 u90 90),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u45 Z2300 45),(R (R Z6883 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3073 u64 64)⟩,⟨⟨Z365,(R (R Z4837 u72 72) u90 90),Z365,Z365⟩,⟨Z1412,(R (R Z5656 u29 29) u93 93),Z1412,Z1412⟩,⟨(R u113 Z2511 113),Z7215,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3394⟩,⟨⟨Z753,(R (R Z5126 u78 78) u90 90),Z753,Z753⟩,⟨(R u107 Z1815 107),(R Z5755 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2693 49),Z7429,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3677⟩,⟨⟨(R u92 Z1030 92),(R (R Z5237 u90 90) u96 96),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u104 Z2086 104),Z6226,(R u104 Z2086 104),(R u104 Z2086 104)⟩,Z2844,Z3880⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4571 u96 96),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u23 Z1210 23),Z5484,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u109 Z2320 109),Z6934,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u12 Z463 12),(R (R Z4861 u72 72) u96 96),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R (R (R (R Z1568 u78 78) u90 90) u93 93) u96 96),Z5691,(R (R (R (R Z1568 u78 78) u90 90) u93 93) u96 96),(R (R (R (R Z1568 u78 78) u90 90) u93 93) u96 96)⟩,⟨(R u113 Z2549 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3458⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5144 u29 29) u78 78) u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1873,(R Z5781 u96 96),Z1873,Z1873⟩,⟨Z2754,(R (R Z7538 u64 64) u128 128),Z2754,Z2754⟩,Z3724⟩,⟨⟨Z1096,(R (R Z5264 u29 29) u93 93),Z1096,Z1096⟩,⟨Z2155,Z6458,Z2155,Z2155⟩,(R u49 Z2902 49),(R Z4132 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4234,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1123,Z5296,Z1123,Z1123⟩,⟨(R u43 Z2225 43),(R Z6748 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2983⟩,⟨⟨Z261,(R Z4769 u72 72),Z261,Z261⟩,⟨(R (R Z1302 u90 90) u93 93),(R (R (R Z5607 u29 29) u90 90) u93 93),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u109 Z2358 109),(R Z7055 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3211⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5062 u29 29) u78 78) u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1646 u16 16) u28 28),(R (R Z5725 u29 29) u93 93),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u113 Z2616 113),(R Z7328 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3572⟩,⟨⟨Z960,(R Z5165 u78 78),Z960,Z960⟩,⟨(R u104 Z1981 104),Z5835,(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨Z2782,Z7658,Z2782,Z2782⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4515 u29 29) u93 93) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1143,(R (R Z5365 u29 29) u93 93),Z1143,Z1143⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R Z6792 u64 64) u128 128),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u23 Z308 23),(R Z4809 u72 72),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1371,(R Z5635 u90 90),Z1371,Z1371⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z7171 u64 64) u128 128),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3325⟩,⟨⟨Z688,(R (R Z5089 u78 78) u90 90),Z688,Z688⟩,⟨Z1756,(R (R Z5742 u29 29) u93 93),Z1756,Z1756⟩,⟨Z2665,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2665,Z2665⟩,Z3641⟩,⟨⟨Z1008,(R Z5187 u78 78),Z1008,Z1008⟩,⟨(R u104 Z2029 104),Z6066,(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨Z2819,(R (R Z7796 u64 64) u128 128),Z2819,Z2819⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4542 u29 29) u93 93),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1163 23),(R (R Z5455 u29 29) u93 93),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u45 Z2307 45),(R Z6901 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R (R (R Z4849 u29 29) u72 72) u93 93) u96 96),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R (R u92 (R (R Z1462 u76 76) u90 90) 92) u96 96),(R (R Z5660 u29 29) u93 93),(R (R u92 (R (R Z1462 u76 76) u90 90) 92) u96 96),(R (R u92 (R (R Z1462 u76 76) u90 90) 92) u96 96)⟩,⟨(R u113 Z2516 113),Z7230,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3401⟩,⟨⟨Z767,(R Z5130 u78 78),Z767,Z767⟩,⟨Z1833,(R Z5763 u96 96),Z1833,Z1833⟩,⟨(R u113 Z2714 113),Z7442,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3684⟩,⟨⟨Z1034,(R Z5242 u90 90),Z1034,Z1034⟩,⟨(R u104 (R Z2097 u72 72) 104),(R Z6252 u16 16),(R u104 (R Z2097 u72 72) 104),(R u104 (R Z2097 u72 72) 104)⟩,(R (R Z2864 u40 40) u64 64),Z3884⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4676,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1217,Z5490,Z1217,Z1217⟩,⟨(R u109 Z2325 109),(R (R Z6958 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3165⟩,⟨⟨(R u12 Z475 12),(R (R Z4867 u72 72) u96 96),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u23 Z1577 23),Z5707,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u113 Z2553 113),(R Z7294 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3464⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5148 u78 78) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1887,(R Z5786 u96 96),Z1887,Z1887⟩,⟨Z2759,Z7574,Z2759,Z2759⟩,Z3758⟩,⟨⟨Z1100,(R Z5268 u96 96),Z1100,Z1100⟩,⟨Z2178,Z6486,Z2178,Z2178⟩,Z2946,(R (R (R Z4146 u29 29) u78 78) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4160 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1105,(R Z5273 u96 96),Z1105,Z1105⟩,⟨Z2204,(R (R Z6530 u64 64) u128 128),Z2204,Z2204⟩,Z2958⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4755 u72 72) u78 78) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1240,(R (R Z5588 u90 90) u96 96),Z1240,Z1240⟩,⟨(R u45 Z2331 45),Z6973,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3191⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4887 u72 72),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1582,(R (R (R Z5712 u29 29) u93 93) u96 96),Z1582,Z1582⟩,⟨(R u113 Z2558 113),(R Z7303 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3498⟩,⟨⟨Z906,(R (R Z5153 u78 78) u96 96),Z906,Z906⟩,⟨Z1943,Z5795,Z1943,Z1943⟩,⟨Z2769,(R (R Z7617 u64 64) u128 128),Z2769,Z2769⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4328 u29 29) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1128,Z5305,Z1128,Z1128⟩,⟨(R u107 Z2232 107),Z6757,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z2995 u90 90)⟩,⟨⟨Z269,(R Z4777 u72 72),Z269,Z269⟩,⟨Z1314,(R (R Z5613 u90 90) u96 96),Z1314,Z1314⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7086,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3237⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z5067 u78 78),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R Z5730 u29 29) u93 93),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨Z2640,(R Z7338 u16 16),Z2640,Z2640⟩,Z3614⟩,⟨⟨(R Z988 u87 87),(R Z5174 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1987,Z5850,Z1987,Z1987⟩,⟨Z2795,(R (R Z7686 u64 64) u128 128),Z2795,Z2795⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4529 u29 29) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1149 23),(R Z5374 u96 96),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u107 Z2270 107),(R (R Z6828 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u107 Z3035 107)⟩,⟨⟨(R Z348 u72 72),(R (R (R Z4828 u72 72) u90 90) u96 96),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u92 Z1388 92),(R Z5642 u90 90),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u49 Z2491 49),Z7191,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3357⟩,⟨⟨(R Z697 u16 16),(R Z5096 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1778,(R (R Z5748 u29 29) u93 93),Z1778,Z1778⟩,⟨Z2674,Z7406,Z2674,Z2674⟩,Z3654⟩,⟨⟨Z1021,Z5202,Z1021,Z1021⟩,⟨Z2048,Z6162,Z2048,Z2048⟩,⟨(R Z2835 u87 87),(R (R Z7852 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z3873⟩⟩,⟨⟨⟨(R u12 Z149 12),(R (R Z4549 u29 29) u93 93),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1201,(R (R Z5460 u29 29) u93 93),Z1201,Z1201⟩,⟨(R u45 Z2312 45),(R Z6920 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4854 u29 29) u72 72) u93 93),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1531,(R Z5667 u96 96),Z1531,Z1531⟩,⟨(R u49 Z2524 49),Z7257,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3437⟩,⟨⟨(R (R (R (R Z824 u72 72) u76 76) u78 78) u96 96),(R Z5137 u78 78),(R (R (R (R Z824 u72 72) u76 76) u78 78) u96 96),(R (R (R (R Z824 u72 72) u76 76) u78 78) u96 96)⟩,⟨(R Z1859 u40 40),(R Z5772 u96 96),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u113 Z2726 113),(R (R Z7467 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3710⟩,⟨⟨(R Z1067 u29 29),(R Z5248 u96 96),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6302,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u104 Z2872 104),(R Z3992 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4184 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1109,Z5280,Z1109,Z1109⟩,⟨(R u43 Z2213 43),(R (R Z6650 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2965⟩,⟨⟨(R u65 Z233 65),(R (R Z4759 u72 72) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1252 u72 72) u87 87) u96 96),(R (R (R Z5600 u29 29) u90 90) u93 93),(R (R (R Z1252 u72 72) u87 87) u96 96),(R (R (R Z1252 u72 72) u87 87) u96 96)⟩,⟨(R u45 Z2335 45),Z7005,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3204⟩,⟨⟨(R u43 (R u12 Z516 12) 43),(R Z4898 u72 72),(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R u23 Z1592 23),(R (R (R Z5716 u29 29) u93 93) u96 96),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2602 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3553⟩,⟨⟨(R Z930 u90 90),(R Z5157 u78 78),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1965 u40 40),Z5812,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2774,(R (R Z7632 u64 64) u128 128),Z2774,Z2774⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4428 u29 29) u90 90) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1133,Z5311,Z1133,Z1133⟩,⟨Z2242,(R Z6765 u16 16),Z2242,Z2242⟩,Z2999⟩,⟨⟨Z283,(R Z4783 u72 72),Z283,Z283⟩,⟨Z1324,(R Z5617 u90 90),Z1324,Z1324⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7117 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3258 u128 128)⟩,⟨⟨Z618,(R Z5071 u78 78),Z618,Z618⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5735 u29 29) u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2648,(R Z7363 u16 16),Z2648,Z2648⟩,Z3618⟩,⟨⟨Z993,(R Z5178 u78 78),Z993,Z993⟩,⟨(R Z2017 u40 40),Z5858,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u23 Z2802 23),(R (R Z7732 u64 64) u128 128),(R u23 Z2802 23),(R u23 Z2802 23)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4533 u29 29) u93 93),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u23 Z1154 23),Z5396,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u107 Z2276 107),(R (R Z6868 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u107 Z3044 107)⟩,⟨⟨Z354,(R (R Z4833 u72 72) u90 90),Z354,Z354⟩,⟨(R u92 Z1393 92),(R (R (R Z5653 u29 29) u93 93) u96 96),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u113 Z2508 113),Z7203,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3378⟩,⟨⟨(R Z748 u16 16),(R (R Z5115 u78 78) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1784,(R (R Z5752 u29 29) u93 93),Z1784,Z1784⟩,⟨Z2680,Z7419,Z2680,Z2680⟩,Z3671⟩,⟨⟨Z1027,Z5219,Z1027,Z1027⟩,⟨(R u104 Z2080 104),Z6198,(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R Z2839 u87 87),Z3877⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4557 u96 96),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u23 Z1207 23),Z5475,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u109 Z2316 109),(R Z6928 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4858 u29 29) u72 72) u93 93),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1536,Z5679,Z1536,Z1536⟩,⟨(R u49 Z2529 49),(R (R Z7271 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3454⟩,⟨⟨(R (R (R Z828 u72 72) u76 76) u96 96),(R (R (R Z5141 u29 29) u78 78) u93 93),(R (R (R Z828 u72 72) u76 76) u96 96),(R (R (R Z828 u72 72) u76 76) u96 96)⟩,⟨(R u104 Z1864 104),(R Z5776 u96 96),(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨Z2748,(R (R Z7488 u64 64) u128 128),Z2748,Z2748⟩,Z3716⟩,⟨⟨(R Z1093 u93 93),(R (R (R Z5258 u29 29) u93 93) u96 96),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6354,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u104 Z2882 104),(R Z4020 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4224,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1113,Z5288,Z1113,Z1113⟩,⟨(R u43 Z2222 43),(R (R Z6730 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2973⟩,⟨⟨Z247,(R (R Z4765 u72 72) u78 78),Z247,Z247⟩,⟨Z1278,(R (R (R Z5604 u29 29) u90 90) u93 93),Z1278,Z1278⟩,⟨(R u45 Z2339 45),(R (R Z7036 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u43 Z531 43),(R Z4902 u72 72),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1621 u93 93) u96 96),(R (R Z5721 u29 29) u93 93),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u113 Z2612 113),(R Z7324 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3566⟩,⟨⟨(R Z934 u90 90),(R Z5162 u78 78),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u104 Z1972 104),Z5821,(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨Z2779,Z7655,Z2779,Z2779⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4492,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1139,(R Z5346 u90 90),Z1139,Z1139⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6779,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,(R u43 Z3011 43)⟩,⟨⟨(R Z298 u78 78),(R (R Z4800 u72 72) u90 90),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1330 u28 28),(R Z5629 u90 90),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z7144 u64 64) u128 128),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3263⟩,⟨⟨(R u109 Z657 109),(R Z5079 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1749,(R (R Z5739 u29 29) u93 93),Z1749,Z1749⟩,⟨Z2661,(R Z7373 u16 16),Z2661,Z2661⟩,Z3633⟩,⟨⟨Z1001,(R Z5184 u78 78),Z1001,Z1001⟩,⟨Z2022,Z6034,Z2022,Z2022⟩,⟨Z2815,(R (R Z7790 u64 64) u128 128),Z2815,Z2815⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4539 u29 29) u93 93),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1159 23),(R Z5437 u90 90),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u45 Z2301 45),Z6884,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R (R Z4838 u29 29) u72 72) u93 93),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u92 Z1448 92),(R (R Z5657 u29 29) u93 93),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u113 Z2512 113),Z7218,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3395⟩,⟨⟨Z755,(R (R (R Z5127 u29 29) u78 78) u93 93),Z755,Z755⟩,⟨(R u107 Z1818 107),(R Z5757 u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2708 113),Z7430,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3680⟩,⟨⟨Z1031,(R Z5238 u90 90),Z1031,Z1031⟩,⟨(R u104 Z2087 104),(R (R Z6230 u64 64) u128 128),(R u104 Z2087 104),(R u104 Z2087 104)⟩,Z2853,Z3881⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4598,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u23 Z1211 23),Z5486,(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u109 Z2322 109),Z6937,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u12 Z470 12),(R (R Z4863 u72 72) u96 96),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R (R (R Z1570 u78 78) u90 90) u93 93),Z5693,(R (R (R Z1570 u78 78) u90 90) u93 93),(R (R (R Z1570 u78 78) u90 90) u93 93)⟩,⟨(R u113 Z2550 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3460⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5145 u29 29) u78 78) u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u104 Z1875 104),(R Z5782 u96 96),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨Z2756,(R (R Z7545 u64 64) u128 128),Z2756,Z2756⟩,Z3735⟩,⟨⟨Z1097,(R (R Z5265 u29 29) u93 93),Z1097,Z1097⟩,⟨Z2175,Z6466,Z2175,Z2175⟩,(R u113 Z2928 113),(R Z4142 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4246,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1124,Z5298,Z1124,Z1124⟩,⟨(R u107 Z2226 107),Z6751,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2984⟩,⟨⟨Z262,(R (R Z4771 u72 72) u90 90),Z262,Z262⟩,⟨(R Z1304 u90 90),(R (R Z5609 u90 90) u96 96),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 Z2360 109),(R Z7056 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u107 Z557 107),(R (R Z5063 u78 78) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R Z5726 u29 29) u93 93),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2617 113),(R Z7330 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3574⟩,⟨⟨(R Z983 u87 87),(R Z5166 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u104 Z1982 104),Z5836,(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨Z2783,(R (R Z7659 u64 64) u128 128),Z2783,Z2783⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4516 u29 29) u93 93) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1144,(R (R Z5367 u29 29) u93 93),Z1144,Z1144⟩,⟨(R u43 Z2250 43),Z6794,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u43 Z3019 43)⟩,⟨⟨Z309,(R Z4810 u72 72),Z309,Z309⟩,⟨(R Z1383 u28 28),(R Z5637 u90 90),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z7175 u16 16),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3327⟩,⟨⟨(R Z692 u16 16),(R (R (R Z5091 u29 29) u78 78) u93 93),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1768,(R (R Z5744 u29 29) u93 93),Z1768,Z1768⟩,⟨Z2668,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2668,Z2668⟩,Z3649⟩,⟨⟨Z1016,(R Z5189 u78 78),Z1016,Z1016⟩,⟨(R u104 Z2032 104),Z6094,(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2821,(R (R Z7816 u64 64) u128 128),Z2821,Z2821⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4543 u29 29) u93 93),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1164 23),(R (R Z5456 u29 29) u93 93),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u45 Z2308 45),Z6909,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R (R Z4850 u29 29) u72 72) u93 93),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R (R u92 (R Z1464 u76 76) 92) u96 96),(R (R Z5661 u29 29) u93 93),(R (R u92 (R Z1464 u76 76) 92) u96 96),(R (R u92 (R Z1464 u76 76) 92) u96 96)⟩,⟨(R u113 Z2517 113),(R (R Z7237 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3432⟩,⟨⟨Z772,(R Z5131 u78 78),Z772,Z772⟩,⟨Z1837,(R Z5764 u96 96),Z1837,Z1837⟩,⟨(R u113 Z2718 113),(R (R Z7443 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3686⟩,⟨⟨(R u92 Z1035 92),(R Z5243 u90 90),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u104 (R Z2098 u72 72) 104),(R Z6264 u16 16),(R u104 (R Z2098 u72 72) 104),(R u104 (R Z2098 u72 72) 104)⟩,(R (R Z2865 u40 40) u64 64),Z3885⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4704,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1218,Z5495,Z1218,Z1218⟩,⟨(R u109 Z2327 109),Z6959,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3176⟩,⟨⟨Z478,(R Z4873 u72 72),Z478,Z478⟩,⟨Z1578,(R (R (R Z5708 u29 29) u93 93) u96 96),Z1578,Z1578⟩,⟨(R u113 Z2554 113),(R Z7295 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3465⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5149 u78 78) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 Z1892 45),(R Z5787 u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2760,(R (R Z7577 u64 64) u128 128),Z2760,Z2760⟩,Z3759⟩,⟨⟨Z1101,(R Z5269 u96 96),Z1101,Z1101⟩,⟨Z2199,(R (R Z6490 u64 64) u128 128),Z2199,Z2199⟩,Z2947,(R (R (R Z4147 u29 29) u78 78) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4162 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1106,(R Z5274 u96 96),Z1106,Z1106⟩,⟨Z2205,Z6594,Z2205,Z2205⟩,Z2959⟩,⟨⟨(R u65 Z226 65),(R (R Z4756 u72 72) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z1248 u72 72) u87 87) u96 96),(R Z5592 u90 90),(R (R (R Z1248 u72 72) u87 87) u96 96),(R (R (R Z1248 u72 72) u87 87) u96 96)⟩,⟨(R u45 Z2332 45),Z6978,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3193⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4895 u72 72),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u23 Z1589 23),(R (R (R Z5713 u29 29) u93 93) u96 96),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u49 Z2576 49),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3500⟩,⟨⟨Z908,(R (R Z5154 u78 78) u96 96),Z908,Z908⟩,⟨Z1949,Z5799,Z1949,Z1949⟩,⟨Z2770,(R (R Z7626 u64 64) u128 128),Z2770,Z2770⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4340,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1130,Z5306,Z1130,Z1130⟩,⟨(R u107 Z2233 107),Z6760,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z2996 u90 90)⟩,⟨⟨Z270,(R Z4779 u72 72),Z270,Z270⟩,⟨Z1315,(R (R Z5614 u90 90) u96 96),Z1315,Z1315⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7106 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3250⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z5068 u78 78),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5731 u29 29) u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2645,(R Z7339 u16 16),Z2645,Z2645⟩,Z3615⟩,⟨⟨Z989,(R Z5175 u78 78),Z989,Z989⟩,⟨Z1988,Z5853,Z1988,Z1988⟩,⟨(R u23 Z2796 23),(R (R Z7687 u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4530 u29 29) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1150 23),(R Z5377 u96 96),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u107 Z2271 107),(R (R Z6838 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4829 u72 72) u90 90),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u92 Z1389 92),(R Z5646 u90 90),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u49 Z2505 49),Z7193,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3359⟩,⟨⟨Z724,(R Z5098 u78 78),Z724,Z724⟩,⟨Z1780,(R (R Z5749 u29 29) u93 93),Z1780,Z1780⟩,⟨Z2675,(R (R Z7410 u64 64) u128 128),Z2675,Z2675⟩,Z3656⟩,⟨⟨Z1022,Z5206,Z1022,Z1022⟩,⟨(R u104 Z2076 104),Z6174,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R Z2836 u87 87),Z3874⟩⟩,⟨⟨⟨(R u12 Z150 12),(R (R Z4551 u29 29) u93 93),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u23 Z1203 23),(R (R Z5461 u29 29) u93 93),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u109 Z2313 109),(R Z6923 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3105⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4855 u29 29) u72 72) u93 93),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1532,(R Z5670 u96 96),Z1532,Z1532⟩,⟨(R u49 Z2525 49),Z7260,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3439⟩,⟨⟨(R (R (R Z825 u72 72) u76 76) u78 78),(R (R (R (R Z5138 u29 29) u78 78) u93 93) u96 96),(R (R (R Z825 u72 72) u76 76) u78 78),(R (R (R Z825 u72 72) u76 76) u78 78)⟩,⟨Z1861,(R Z5773 u96 96),Z1861,Z1861⟩,⟨Z2734,(R (R Z7482 u64 64) u128 128),Z2734,Z2734⟩,Z3712⟩,⟨⟨(R (R Z1089 u87 87) u93 93),Z5252,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6306,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2873,(R Z4004 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4186 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1110,Z5281,Z1110,Z1110⟩,⟨(R u43 Z2214 43),Z6694,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2966⟩,⟨⟨(R u65 Z237 65),(R (R Z4760 u72 72) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1253 u72 72) u96 96),(R (R (R Z5601 u29 29) u90 90) u93 93),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨(R u45 Z2336 45),(R (R Z7008 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z4899 u72 72),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1617,(R (R Z5717 u29 29) u93 93),Z1617,Z1617⟩,⟨(R u113 Z2603 113),(R Z7320 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3560⟩,⟨⟨(R Z931 u90 90),(R Z5158 u78 78),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1966 u40 40),Z5813,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2775,(R (R Z7642 u64 64) u128 128),Z2775,Z2775⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4446 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1135,(R (R Z5316 u29 29) u93 93),Z1135,Z1135⟩,⟨(R u43 Z2243 43),(R Z6766 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u43 Z3002 43)⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R (R Z4788 u29 29) u72 72) u93 93),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1325,(R Z5619 u90 90),Z1325,Z1325⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7119,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u45 Z622 45),(R Z5072 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5736 u29 29) u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2651,(R Z7366 u16 16),Z2651,Z2651⟩,Z3619⟩,⟨⟨Z995,(R Z5179 u78 78),Z995,Z995⟩,⟨(R Z2018 u40 40),Z5862,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2804,(R (R Z7775 u64 64) u128 128),Z2804,Z2804⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4535 u29 29) u93 93),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u23 Z1155 23),Z5407,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u45 Z2298 45),Z6875,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u107 Z3045 107)⟩,⟨⟨Z356,(R (R Z4834 u72 72) u90 90),Z356,Z356⟩,⟨(R u92 Z1394 92),(R (R Z5654 u29 29) u93 93),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u113 Z2509 113),Z7206,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3392⟩,⟨⟨(R Z749 u16 16),(R (R (R (R Z5116 u29 29) u78 78) u90 90) u93 93),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1789 43),(R Z5753 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2682 49),(R (R Z7422 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3672⟩,⟨⟨Z1028,(R Z5235 u90 90),Z1028,Z1028⟩,⟨(R u104 Z2081 104),Z6206,(R u104 Z2081 104),(R u104 Z2081 104)⟩,Z2840,Z3878⟩⟩,⟨⟨⟨Z164,(R Z4559 u96 96),Z164,Z164⟩,⟨(R u23 Z1208 23),Z5478,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u109 Z2317 109),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3134 109)⟩,⟨⟨Z459,(R (R Z4859 u72 72) u96 96),Z459,Z459⟩,⟨Z1538,Z5685,Z1538,Z1538⟩,⟨(R u49 Z2530 49),(R (R Z7277 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3455⟩,⟨⟨(R (R (R (R Z829 u72 72) u76 76) u78 78) u96 96),(R (R (R Z5142 u29 29) u78 78) u93 93),(R (R (R (R Z829 u72 72) u76 76) u78 78) u96 96),(R (R (R (R Z829 u72 72) u76 76) u78 78) u96 96)⟩,⟨Z1866,(R Z5777 u96 96),Z1866,Z1866⟩,⟨Z2750,(R (R Z7500 u64 64) u128 128),Z2750,Z2750⟩,Z3721⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R (R Z5260 u29 29) u93 93),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6446 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u104 Z2885 104),(R Z4036 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4232,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,Z5290,Z1114,Z1114⟩,⟨(R u43 Z2223 43),(R Z6732 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2975⟩,⟨⟨Z249,(R (R Z4766 u72 72) u78 78),Z249,Z249⟩,⟨(R Z1279 u29 29),(R (R (R Z5605 u29 29) u90 90) u93 93),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u109 Z2356 109),Z7041,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3209⟩,⟨⟨(R u107 Z551 107),(R Z5057 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R Z5723 u29 29) u93 93),(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,⟨(R u113 Z2613 113),(R Z7325 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3569⟩,⟨⟨(R u23 Z941 23),(R Z5163 u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u104 Z1973 104),Z5822,(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨Z2780,Z7656,Z2780,Z2780⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4513 u29 29) u93 93) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1140,(R Z5351 u90 90),Z1140,Z1140⟩,⟨(R u43 Z2247 43),Z6781,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u43 Z3015 43)⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R (R Z4802 u29 29) u72 72) u93 93),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R Z1333 u28 28),(R Z5631 u90 90),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z7151 u64 64) u128 128),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3317⟩,⟨⟨(R u109 Z659 109),(R Z5082 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1754,(R (R Z5740 u29 29) u93 93),Z1754,Z1754⟩,⟨Z2662,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2662,Z2662⟩,Z3635⟩,⟨⟨Z1002,(R Z5185 u78 78),Z1002,Z1002⟩,⟨(R u104 Z2025 104),Z6054,(R u104 Z2025 104),(R u104 Z2025 104)⟩,⟨Z2816,(R (R Z7793 u64 64) u128 128),Z2816,Z2816⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4540 u29 29) u93 93),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1160 23),(R (R Z5443 u29 29) u93 93),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u45 Z2305 45),(R Z6885 u16 16),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R Z376 u40 40),(R (R Z4839 u72 72) u96 96),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R (R u92 (R (R Z1460 u76 76) u90 90) 92) u96 96),(R (R Z5658 u29 29) u93 93),(R (R u92 (R (R Z1460 u76 76) u90 90) 92) u96 96),(R (R u92 (R (R Z1460 u76 76) u90 90) 92) u96 96)⟩,⟨(R u113 Z2513 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3397⟩,⟨⟨Z756,(R (R Z5128 u78 78) u96 96),Z756,Z756⟩,⟨(R u107 Z1819 107),(R Z5759 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2712 113),(R (R Z7433 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3682⟩,⟨⟨(R u92 Z1032 92),(R Z5239 u90 90),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u104 Z2089 104),(R (R Z6232 u64 64) u128 128),(R u104 Z2089 104),(R u104 Z2089 104)⟩,(R (R Z2861 u40 40) u64 64),Z3882⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z4628,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1212,Z5487,Z1212,Z1212⟩,⟨(R u109 Z2323 109),Z6942,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u12 Z471 12),(R (R Z4864 u72 72) u96 96),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R (R (R Z1571 u78 78) u90 90) u96 96),Z5697,(R (R (R Z1571 u78 78) u90 90) u96 96),(R (R (R Z1571 u78 78) u90 90) u96 96)⟩,⟨(R u113 Z2551 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3462⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5146 u29 29) u78 78) u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u104 Z1876 104),(R Z5783 u96 96),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z2757,(R (R Z7563 u64 64) u128 128),Z2757,Z2757⟩,Z3737⟩,⟨⟨Z1098,(R (R Z5266 u29 29) u93 93),Z1098,Z1098⟩,⟨Z2176,Z6474,Z2176,Z2176⟩,(R u113 Z2937 113),(R Z4144 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4248,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1125,Z5301,Z1125,Z1125⟩,⟨(R u107 Z2227 107),Z6752,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2986⟩,⟨⟨Z263,(R (R (R Z4773 u29 29) u72 72) u93 93),Z263,Z263⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R Z5610 u90 90) u96 96),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u109 Z2361 109),(R Z7060 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u107 Z558 107),(R Z5064 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R Z5727 u29 29) u93 93),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨Z2628,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2628,Z2628⟩,Z3575⟩,⟨⟨(R Z984 u87 87),(R Z5167 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u104 Z1983 104),Z5838,(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨Z2784,(R (R Z7666 u64 64) u128 128),Z2784,Z2784⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4520 u29 29) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1145,(R (R Z5368 u29 29) u93 93),Z1145,Z1145⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6801,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u23 Z310 23),(R Z4811 u72 72),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R Z1384 u28 28),(R Z5638 u90 90),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u104 Z2476 104),(R Z7179 u16 16),(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3328⟩,⟨⟨(R Z693 u16 16),(R Z5093 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1771,(R (R Z5745 u29 29) u93 93),Z1771,Z1771⟩,⟨Z2669,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2669,Z2669⟩,Z3651⟩,⟨⟨(R u92 Z1017 92),(R Z5191 u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z2034,(R (R Z6098 u64 64) u128 128),Z2034,Z2034⟩,⟨Z2827,(R (R Z7817 u64 64) u128 128),Z2827,Z2827⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4544 u29 29) u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1166 23),(R (R Z5457 u29 29) u93 93),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u45 Z2309 45),(R (R Z6916 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u92 Z3093 92)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4851 u29 29) u72 72) u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u92 (R (R Z1465 u76 76) u90 90) 92) u96 96),(R (R Z5662 u29 29) u93 93),(R (R u92 (R (R Z1465 u76 76) u90 90) 92) u96 96),(R (R u92 (R (R Z1465 u76 76) u90 90) 92) u96 96)⟩,⟨(R u113 Z2518 113),Z7239,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3433⟩,⟨⟨Z773,(R Z5132 u78 78),Z773,Z773⟩,⟨Z1847,(R Z5766 u96 96),Z1847,Z1847⟩,⟨(R u113 Z2719 113),Z7457,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3688⟩,⟨⟨Z1038,(R Z5245 u90 90),Z1038,Z1038⟩,⟨(R u104 (R Z2099 u72 72) 104),(R Z6288 u16 16),(R u104 (R Z2099 u72 72) 104),(R u104 (R Z2099 u72 72) 104)⟩,(R (R Z2866 u40 40) u64 64),Z3886⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4751 u72 72) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1219,Z5505,Z1219,Z1219⟩,⟨(R u109 Z2328 109),Z6962,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z4875 u72 72),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1579,(R (R (R Z5709 u29 29) u93 93) u96 96),Z1579,Z1579⟩,⟨(R u113 Z2555 113),(R Z7298 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3467⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5150 u78 78) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z1905 45),(R Z5788 u96 96),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2762,Z7601,Z2762,Z2762⟩,Z3760⟩,⟨⟨Z1102,(R Z5270 u96 96),Z1102,Z1102⟩,⟨Z2201,Z6498,Z2201,Z2201⟩,Z2952,(R (R (R Z4148 u29 29) u78 78) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23342 ok23342)
