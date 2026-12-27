import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s39345 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 129753513033766) (lf 57349)) (node (lf 319523) (lf 878304192522305566) (lf 319523) (lf 319523)) (node (lf 55531042054213) (lf 900803494800850968) (lf 55531042054213) (lf 55531042054213)) (node (lf 876645) (lf 9298023806540972556346) (lf 876645) (lf 876645))) (node (node (lf 79791760533807327459983364) (lf 3359031) (lf 127556503011396) (lf 79791760533807327459983364)) (node (lf 10994736881380184383522) (lf 864793393975787578) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 7181279307) (lf 927847081589604380) (lf 7181279307) (lf 7181279307)) (node (lf 128108541542600) (lf 1062965519932293132) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 113810124955787) (lf 3260771) (lf 113810124955787) (lf 113810124955787)) (node (lf 8929061900174174208146) (lf 1143997876691730448) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 44535523155985) (lf 900806793335734302) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449944145) (lf 8560226073697495678984) (lf 7449944145) (lf 7449944145))) (node (node (lf 10671546503) (lf 112163272884240) (lf 10671546503) (lf 10671546503)) (node (lf 864792845361676440) (lf 1135017065582231568) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 5973385241) (lf 7379535393577343860780) (lf 5973385241) (lf 5973385241)) (node (lf 16980599027) (lf 90169885884436) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1597587) (lf 3490065) (lf 107763548586026) (lf 1597587)) (node (lf 99517145063557) (lf 900827139132686376) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 774706000279355420) (lf 1630279) (lf 1630279)) (node (lf 1597603) (lf 7527172407557188288576) (lf 1597603) (lf 1597603))) (node (node (lf 1006739467) (lf 3522881) (lf 17181868148) (lf 1006739467)) (node (lf 11068532857727317475340) (lf 105564055797824) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114947140) (lf 954876376337989660) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 140752455139384) (lf 15906726059) (lf 15906726059))) (node (node (lf 1225023080250834952) (lf 3252619) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 134702591025331) (lf 837756396002066448) (lf 134702591025331) (lf 134702591025331)) (node (lf 114912858317001) (lf 7822194198753371848744) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007157) (lf 7674593209172499939340) (lf 2007157) (lf 2007157))) (node (node (lf 12416393365) (lf 810737553325326360) (lf 12416393365) (lf 12416393365)) (node (lf 9224227823600260169882) (lf 954846689523630104) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 680011) (lf 9298077842039919706156) (lf 680011) (lf 680011)) (node (lf 141304224768237) (lf 129752305074196) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 13221568645) (lf 3490077) (lf 127555295051826) (lf 13221568645)) (node (lf 31338833174565) (lf 878307491996762156) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259986953) (lf 954855485616750620) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 9298113881832055013440) (lf 15638241445) (lf 15638241445))) (node (node (lf 42332338626571) (lf 3391821) (lf 42332338626571) (lf 42332338626571)) (node (lf 1400975) (lf 1135019269370642508) (lf 1400975) (lf 1400975)) (node (lf 130306960629957) (lf 756691605259616286) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389500973) (lf 1062953972912513086) (lf 8389500973) (lf 8389500973))) (node (node (lf 29139004497941) (lf 3506557) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228325399) (lf 1144006672784883728) (lf 4228325399) (lf 4228325399)) (node (lf 64327135043605) (lf 9371783751342576058408) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706483601589) (lf 127552744914956) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10671579275) (lf 89620801110044) (lf 10671579275) (lf 10671579275)) (node (lf 17114341567) (lf 9297915701458217795608) (lf 17114341567) (lf 17114341567)) (node (lf 2056395) (lf 9297996781644673400884) (lf 2056395) (lf 2056395)) (node (lf 14093884496544365527102) (lf 1153019372147982372) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11208302727) (lf 3309863) (lf 7674728341350577111096) (lf 11208302727)) (node (lf 15637749927) (lf 864790095440904244) (lf 15637749927) (lf 15637749927)) (node (lf 114912455598217) (lf 900818886352863260) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 1135019264605683788) (lf 15638257863) (lf 15638257863))) (node (node (lf 112159649513604) (lf 3473751) (lf 112159649513604) (lf 112159649513604)) (node (lf 12953428137) (lf 138551552344160) (lf 12953428137) (lf 12953428137)) (node (lf 100948774286038799349235726) (lf 810734800788160542) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135037413527748780) (lf 91268592222216) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 810731505810817156) (lf 4496523280) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 466969) (lf 900822184887795728) (lf 466969) (lf 466969)) (node (lf 1827033) (lf 954855486422417448) (lf 1827033) (lf 1827033)) (node (lf 206715971502136) (lf 7674593210272011567118) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 86441664369572064459407374) (lf 112155286593564) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581247) (lf 7822230218754297856024) (lf 1581247) (lf 1581247)) (node (lf 16980353237) (lf 9298077846437966217268) (lf 16980353237) (lf 16980353237)) (node (lf 141304291885248) (lf 1153035864822644772) (lf 141304291885248) (lf 141304291885248))))) (node (node (node (node (lf 1138821) (lf 3178765) (lf 8560226090190170095654) (lf 1138821)) (node (lf 1368227) (lf 918821190502735902) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 9298077831044803428376) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 9298059835337991585850) (lf 1925349) (lf 1925349))) (node (node (lf 110511187370119) (lf 3522871) (lf 127557308317776) (lf 110511187370119)) (node (lf 11611234443) (lf 102261024309283) (lf 11611234443) (lf 11611234443)) (node (lf 13893214411) (lf 1144019866924613660) (lf 13893214411) (lf 13893214411)) (node (lf 128108541313192) (lf 14161313828) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 13892706439) (lf 3244397) (lf 13892706439) (lf 13892706439)) (node (lf 31339638579221) (lf 98959536390160) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510223439) (lf 9298077834343338311710) (lf 6510223439) (lf 6510223439)) (node (lf 202317522337872) (lf 1153051256106614792) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 31337759285257) (lf 13087014928) (lf 31337759285257) (lf 31337759285257)) (node (lf 11585104751532957843482) (lf 1135019264605519888) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 729161) (lf 9297996777246626889772) (lf 729161) (lf 729161)) (node (lf 17114816747) (lf 9002776801278559600660) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1409359877) (lf 3227925) (lf 130853293113386) (lf 1409359877)) (node (lf 6641602578041397330052) (lf 954855485616971816) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5302181895) (lf 900806791724777500) (lf 5302181895) (lf 5302181895)) (node (lf 7852597349) (lf 9298059838636526469184) (lf 7852597349) (lf 7852597349))) (node (node (lf 9597722763) (lf 3227973) (lf 8560226106682844512324) (lf 9597722763)) (node (lf 11611234445) (lf 1135014321366990912) (lf 11611234445) (lf 11611234445)) (node (lf 100344827939109294114897932) (lf 1135023662652096540) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846250155) (lf 14161674320) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403094675) (lf 3449251) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 1134993975837704208) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027440332) (lf 6862999535715749363752) (lf 14027440332) (lf 14027440332)) (node (lf 68727329415253) (lf 7674611223571009454092) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12416393353) (lf 864780748853870616) (lf 12416393353) (lf 12416393353)) (node (lf 69823350956091) (lf 6346391613663047041048) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007643) (lf 954857685445673004) (lf 1007643) (lf 1007643)) (node (lf 141304224653533) (lf 7674701299961603538964) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11074183301) (lf 3440927) (lf 8560226096787239862322) (lf 11074183301)) (node (lf 57728185999399) (lf 927848737165393964) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874249) (lf 810742494416699420) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547845) (lf 9372081002112122585152) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740957921293) (lf 3359055) (lf 24740957921293) (lf 24740957921293)) (node (lf 1958055) (lf 113262784675918) (lf 1958055) (lf 1958055)) (node (lf 8707854109071898132676) (lf 7379472335485979164702) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639757) (lf 140751447679056) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 46732801187861) (lf 3408255) (lf 46732801187861) (lf 46732801187861)) (node (lf 1396146674166186006) (lf 927836086473162768) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 134704470204565) (lf 7822284270745919422504) (lf 134704470204565) (lf 134704470204565)) (node (lf 134705544077493) (lf 17181016076) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 837756402512576650) (lf 94568939094044) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140200551866527) (lf 7379472332187444281368) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810525) (lf 7600923348458071916596) (lf 1810525) (lf 1810525)) (node (lf 141304358953199) (lf 107763145932836) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13356032135) (lf 3195179) (lf 1153049060304551992) (lf 13356032135)) (node (lf 11342749833) (lf 900827139937992756) (lf 11342749833) (lf 11342749833)) (node (lf 128107668971721) (lf 1135006070465789980) (lf 128107668971721) (lf 128107668971721)) (node (lf 15503777959) (lf 9371900865823608832078) (lf 15503777959) (lf 15503777959))) (node (node (lf 112161729912964) (lf 3490139) (lf 112161729912964) (lf 112161729912964)) (node (lf 3557187603) (lf 83564762955792) (lf 3557187603) (lf 3557187603)) (node (lf 131405666967695) (lf 7379535385880762466334) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523735119) (lf 97865662087176) (lf 8523735119) (lf 8523735119))) (node (node (lf 954862087049461892) (lf 107213658325008) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362543145) (lf 1144016568389681168) (lf 4362543145) (lf 4362543145)) (node (lf 1728711) (lf 1144006672785342504) (lf 1728711) (lf 1728711)) (node (lf 2056315) (lf 8560117990604973473806) (lf 2056315) (lf 2056315))) (node (node (lf 10671546511) (lf 116561319460892) (lf 10671546511) (lf 10671546511)) (node (lf 17248559289) (lf 7379535382582227583000) (lf 17248559289) (lf 17248559289)) (node (lf 778319) (lf 9298086853637220974644) (lf 778319) (lf 778319)) (node (lf 3195139) (lf 8781713118765142343716) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138823) (lf 3326221) (lf 8707908129171172032550) (lf 1138823)) (node (lf 29140078370853) (lf 89620801650718) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111478853765) (lf 9298086838244058185752) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925351) (lf 927843784262795322) (lf 1925351) (lf 1925351))) (node (node (lf 110512261111941) (lf 3506491) (lf 129757942218856) (lf 110512261111941)) (node (lf 12550758539) (lf 900825483422728227) (lf 12550758539) (lf 12550758539)) (node (lf 13893197963) (lf 109957605818396) (lf 13893197963) (lf 13893197963)) (node (lf 8255283307) (lf 140752454991910) (lf 8255283307) (lf 8255283307))) (node (node (lf 44531361898509) (lf 3375473) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987412501) (lf 112155286536208) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436448841) (lf 9371900839435329765406) (lf 5436448841) (lf 5436448841)) (node (lf 13651140117478999998514) (lf 8781289767206029213708) (lf 13651140117478999998514) (lf 13651140117478999998514))) (node (node (lf 10330573028832560988168) (lf 139651063988240) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 138001528610987) (lf 139646433230864) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368537) (lf 7822284272944942678060) (lf 14564368537) (lf 14564368537)) (node (lf 9372081034555501134010) (lf 1153019371074240532) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 2483134469) (lf 3408153) (lf 1153051258388316202) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 107213658783784) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503794375) (lf 1134993975837704220) (lf 15503794375) (lf 15503794375)) (node (lf 7315693637) (lf 918839883542921280) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 3162439) (lf 1153051260938453072) (lf 11476787339)) (node (lf 130303739125901) (lf 927851487487967304) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871749) (lf 1144052852273938460) (lf 130305886871749) (lf 130305886871749)) (node (lf 8389501035) (lf 15838576723) (lf 8389501035) (lf 8389501035))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 828761849185206420) (lf 837761893560287248) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 680003) (lf 810740298346299432) (lf 680003) (lf 680003)) (node (lf 8389566517) (lf 101164465455116) (lf 8389566517) (lf 8389566517))) (node (node (lf 7969822186296669536392) (lf 927848735823216664) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4228341791) (lf 711652310450946072) (lf 4228341791) (lf 4228341791)) (node (lf 1810635) (lf 1144008871808598060) (lf 1810635) (lf 1810635)) (node (lf 1153060609606975708) (lf 7674593222366639472676) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1105927) (lf 3178789) (lf 114361557975096) (lf 1105927)) (node (lf 57727112224777) (lf 1135001672419213347) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485861384) (lf 918828887084204060) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449944167) (lf 9298086864632337252424) (lf 7449944167) (lf 7449944167))) (node (node (lf 80999653353768227677749252) (lf 3391829) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819194023) (lf 1144027568137027662) (lf 12819194023) (lf 12819194023)) (node (lf 8707854107422429315212) (lf 9297933719155262193694) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590573) (lf 76974940848136) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 83418980840616371656237060) (lf 3539327) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3825639465) (lf 864790088797028368) (lf 3825639465) (lf 3825639465)) (node (lf 9002984002601856041108) (lf 7822320299542938452008) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1103514964915290292) (lf 8560226075896518934540) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1279072873654468620) (lf 102265520603164) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 175926223028280) (lf 774702705234247704) (lf 175926223028280) (lf 175926223028280)) (node (lf 6510321693) (lf 9371810779537410097204) (lf 6510321693) (lf 6510321693)) (node (lf 9445881521099733975230) (lf 130852890460196) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 40133852209159) (lf 3391789) (lf 107764890763326) (lf 40133852209159)) (node (lf 128104447385737) (lf 98966986031156) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443769540) (lf 918836583665713180) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047274569) (lf 9372081013107238862932) (lf 7047274569) (lf 7047274569))) (node (node (lf 17043571204103) (lf 3440993) (lf 17043571204103) (lf 17043571204103)) (node (lf 63225878437907) (lf 837753097467133968) (lf 63225878437907) (lf 63225878437907)) (node (lf 8191291231262545068174) (lf 9297996769550045495326) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718443) (lf 107761266884616) (lf 17114718443) (lf 17114718443))) (node (node (lf 204823) (lf 98966985670672) (lf 204823) (lf 204823)) (node (lf 106115288703129) (lf 954868679756480528) (lf 106115288703129) (lf 106115288703129)) (node (lf 2023623) (lf 7379508371979579588652) (lf 2023623) (lf 2023623)) (node (lf 8389615675) (lf 114358739402766) (lf 8389615675) (lf 8389615675))) (node (node (lf 12953313433) (lf 13087014940) (lf 12953313433) (lf 12953313433)) (node (lf 565315) (lf 837753100017549336) (lf 565315) (lf 565315)) (node (lf 2089183) (lf 1135006070466150452) (lf 2089183) (lf 2089183)) (node (lf 3285391) (lf 97867675353126) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204363) (lf 3293455) (lf 97867943788586) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 1144021518340046878) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7822338331541218279556) (lf 1134990677303361560) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990891) (lf 9371900854828492554298) (lf 1990891) (lf 1990891))) (node (node (lf 900812293645844612) (lf 3408193) (lf 130857722298476) (lf 900812293645844612)) (node (lf 24741897609229) (lf 927847087293972544) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162629) (lf 954875276826345500) (lf 59928820162629) (lf 59928820162629)) (node (lf 7181262891) (lf 14161428530) (lf 7181262891) (lf 7181262891))) (node (node (lf 10035389073414974177288) (lf 3506545) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64324987297813) (lf 138546786828304) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223433) (lf 7084324435803647606824) (lf 6510223433) (lf 6510223433)) (node (lf 16846348531) (lf 90169349013516) (lf 16846348531) (lf 16846348531))) (node (node (lf 10268893321) (lf 774702701744513048) (lf 10268893321) (lf 10268893321)) (node (lf 1126004372998078634) (lf 837753097467166744) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 761931) (lf 900814489917128748) (lf 761931) (lf 761931)) (node (lf 1711436586065756252) (lf 104463537258516) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 4630814725) (lf 3375389) (lf 1153022671622438962) (lf 4630814725)) (node (lf 15503532199) (lf 837764092583575587) (lf 15503532199) (lf 15503532199)) (node (lf 15503777927) (lf 837761893560287260) (lf 15503777927) (lf 15503777927)) (node (lf 6778560549) (lf 927847082797678656) (lf 6778560549) (lf 6778560549))) (node (node (lf 7453250302387237781643) (lf 3457353) (lf 1153055660595642472) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 927853686511222860) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 7084306415907579953182) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792478765) (lf 16376291444) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 46730922074131) (lf 3391869) (lf 46730922074131) (lf 46730922074131)) (node (lf 1098979476296204436) (lf 927833887449874448) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1728707) (lf 7379535391378320605224) (lf 1728707) (lf 1728707)) (node (lf 68727329169461) (lf 1153022669072302092) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1946378251) (lf 1134990677302861848) (lf 1946378251) (lf 1946378251)) (node (lf 12953575611) (lf 6862945483724127797272) (lf 12953575611) (lf 12953575611)) (node (lf 1826971) (lf 7527109350565335220276) (lf 1826971) (lf 1826971)) (node (lf 2089087) (lf 93469494558756) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617368583) (lf 3326245) (lf 134152767569976) (lf 2617368583)) (node (lf 101716168335525) (lf 1144021519279570988) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614601) (lf 1135001672419213340) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 927853679867445324) (lf 7449927719) (lf 7449927719))) (node (node (lf 81000834017453136398098436) (lf 3539285) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1071961176328683662) (lf 1135023667417153620) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 61028197556295) (lf 7379508364282998194206) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135037413930598572) (lf 90169080578056) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 99516071190661) (lf 139651063988259) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543129) (lf 98962489376784) (lf 4362543129) (lf 4362543129)) (node (lf 680007) (lf 918826689403387944) (lf 680007) (lf 680007)) (node (lf 17114783975) (lf 1153051256375050252) (lf 17114783975) (lf 17114783975))) (node (node (lf 10551960965571011592206) (lf 105557613084700) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926223028280) (lf 7084360455804573614104) (lf 175926223028280) (lf 175926223028280)) (node (lf 8389369933) (lf 9298059832039456702516) (lf 8389369933) (lf 8389369933)) (node (lf 141304359002305) (lf 8560226089090658467876) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 40133852274697) (lf 3277107) (lf 130854635290686) (lf 40133852274697)) (node (lf 128105521160329) (lf 1135006070465912884) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769480) (lf 1135009369000722460) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047028777) (lf 14161117196) (lf 7047028777) (lf 7047028777))) (node (node (lf 9961593089371192508422) (lf 3539297) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 133602810945683) (lf 927825091356721168) (lf 133602810945683) (lf 133602810945683)) (node (lf 1712209) (lf 7822284265248361283614) (lf 1712209) (lf 1712209)) (node (lf 17114718415) (lf 130851011411976) (lf 17114718415) (lf 17114718415))) (node (node (lf 10268893331) (lf 105564055535632) (lf 10268893331) (lf 10268893331)) (node (lf 105565532881064) (lf 918844280247222288) (lf 105565532881064) (lf 105565532881064)) (node (lf 1777753) (lf 810742497369554988) (lf 1777753) (lf 1777753)) (node (lf 8255332411) (lf 134149948997646) (lf 8255332411) (lf 8255332411))) (node (node (lf 1573022) (lf 139651063988252) (lf 1573022) (lf 1573022)) (node (lf 1630403) (lf 7527136356769936703512) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348696) (lf 7527136375461634375738) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3350935) (lf 104464745218086) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3227913) (lf 130853024677926) (lf 90119)) (node (lf 352291) (lf 864780749256523806) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 9298059816646293913624) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876647) (lf 9371810782835944980538) (lf 876647) (lf 876647))) (node (node (lf 79791760605864921497911300) (lf 3408183) (lf 129755526299716) (lf 79791760605864921497911300)) (node (lf 10994736873683535806474) (lf 878307492936286266) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 5167996939) (lf 954868679756480540) (lf 5167996939) (lf 5167996939)) (node (lf 128108541542568) (lf 14161133582) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 13892706443) (lf 3309923) (lf 13892706443) (lf 13892706443)) (node (lf 1089973376418857106) (lf 86863432089616) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53331750412361) (lf 9298059819944828796958) (lf 53331750412361) (lf 53331750412361)) (node (lf 7315726417) (lf 8707908112678497615880) (lf 7315726417) (lf 7315726417))) (node (node (lf 711652314142883974) (lf 113262784528400) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1531963) (lf 1144024264971190288) (lf 1531963) (lf 1531963)) (node (lf 6510288969) (lf 7527109346167288709164) (lf 6510288969) (lf 6510288969)) (node (lf 16980599019) (lf 1153011674492731412) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 7158066364012550996100) (lf 3522833) (lf 114360618450986) (lf 7158066364012550996100)) (node (lf 125906229469349) (lf 918841537642201128) (lf 125906229469349) (lf 125906229469349)) (node (lf 5302198343) (lf 810734797835190300) (lf 5302198343) (lf 5302198343)) (node (lf 8929278100447367282850) (lf 7600959383852160712768) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2885787659) (lf 3547567) (lf 8560226103384309628990) (lf 2885787659)) (node (lf 1351139264859291660) (lf 105559559266368) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 100344237589254090412032012) (lf 113256140750876) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846282987) (lf 14161526846) (lf 16846282987) (lf 16846282987))) (node (node (lf 1204243) (lf 3375481) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 864777994168942608) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912791199944) (lf 774711501327269928) (lf 114912791199944) (lf 114912791199944)) (node (lf 8389566579) (lf 1153012773467504652) (lf 8389566579) (lf 8389566579))) (node (node (lf 14563877013) (lf 810731500307120152) (lf 14563877013) (lf 14563877013)) (node (lf 1564735) (lf 83569326391320) (lf 1564735) (lf 1564735)) (node (lf 1007699) (lf 7822347323339725979692) (lf 1007699) (lf 1007699)) (node (lf 139105067245805) (lf 130851816718356) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 10000375941) (lf 3522845) (lf 129754318340146) (lf 10000375941)) (node (lf 22542605918217) (lf 900814494413422636) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874309) (lf 92365419511836) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 9371900858127027437632) (lf 16443613413) (lf 16443613413))) (node (node (lf 42333143932939) (lf 3457357) (lf 42333143932939) (lf 42333143932939)) (node (lf 1958059) (lf 1144026463994478627) (lf 1958059) (lf 1958059)) (node (lf 121509793800333) (lf 9297915704756752678942) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315497005) (lf 950373883738456132) (lf 7315497005) (lf 7315497005))) (node (node (lf 46731190542357) (lf 3539325) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228276263) (lf 810742494416699408) (lf 4228276263) (lf 4228276263)) (node (lf 102762974726248130400632900) (lf 7379562412976084877352) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664461525) (lf 129751768203276) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12550660251) (lf 107212987154460) (lf 12550660251) (lf 12550660251)) (node (lf 140200686117023) (lf 9371702677753190219800) (lf 140200686117023) (lf 140200686117023)) (node (lf 1663131) (lf 9371783757939645825076) (lf 1663131) (lf 1663131)) (node (lf 141304358985975) (lf 101166076067876) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 13355786375) (lf 3326247) (lf 8560172056890246201400) (lf 13355786375)) (node (lf 101716168335497) (lf 864790088998453300) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668906181) (lf 927840484519739420) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 1144026463994642508) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828891447050372) (lf 3490135) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12886311080) (lf 139648916504672) (lf 12886311080) (lf 12886311080)) (node (lf 100949364644900102929465358) (lf 9297969747952281223198) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 8781397851398063046664) (lf 1957999) (lf 1957999))) (node (node (lf 954846693886673028) (lf 13086457872) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362543157) (lf 918836583665713168) (lf 4362543157) (lf 4362543157)) (node (lf 1777863) (lf 9298113868637915480104) (lf 1777863) (lf 1777863)) (node (lf 206715971371064) (lf 93468018163726) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 10671579287) (lf 112163272884252) (lf 10671579287) (lf 10671579287)) (node (lf 17248559295) (lf 810731502253277208) (lf 17248559295) (lf 17248559295)) (node (lf 16980353229) (lf 9371864822732938641460) (lf 16980353229) (lf 16980353229)) (node (lf 17249059008) (lf 8707908128071660404772) (lf 17249059008) (lf 17249059008))))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 8707800042780114944038) (lf 1204357)) (node (lf 1400995) (lf 918841536971112478) (lf 1400995) (lf 1400995)) (node (lf 125907840344261) (lf 9371864807339775852568) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 7822338323837052616762) (lf 1990885) (lf 1990885))) (node (node (lf 110512261111943) (lf 3359035) (lf 129756331606096) (lf 110512261111943)) (node (lf 15772000427) (lf 102265520914490) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 918844280247222300) (lf 15772262603) (lf 15772262603)) (node (lf 128108407095464) (lf 14966620196) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 13892837519) (lf 3342701) (lf 13892837519) (lf 13892837519)) (node (lf 64325255864371) (lf 102258473926672) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750412305) (lf 9371864810638310735902) (lf 53331750412305) (lf 53331750412305)) (node (lf 202317388120144) (lf 6272532573176966791180) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 10330428896601853558792) (lf 138546787147792) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11585104749883086422042) (lf 113256140750864) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 5973286937) (lf 7379562415175108132908) (lf 5973286937) (lf 5973286937)) (node (lf 17114816699) (lf 6789203541226405904404) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 2483101701) (lf 3277077) (lf 134151828045866) (lf 2483101701)) (node (lf 8412526040113757855906) (lf 954870334661230632) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 6912794631) (lf 918821190502694940) (lf 6912794631) (lf 6912794631)) (node (lf 7047258181) (lf 9371846814931498893376) (lf 7047258181) (lf 7047258181))) (node (node (lf 10403029131) (lf 3260741) (lf 8707800059272789360708) (lf 10403029131)) (node (lf 15906218155) (lf 1144019869408149568) (lf 15906218155) (lf 15906218155)) (node (lf 114912724082885) (lf 1144030862041055260) (lf 114912724082885) (lf 114912724082885)) (node (lf 15772246187) (lf 14966980688) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013707411) (lf 3473785) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 1144001175226662928) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027440328) (lf 7084360464600666636328) (lf 14027440328) (lf 14027440328)) (node (lf 64329148440629) (lf 97865930522636) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 14563877001) (lf 878307490654584856) (lf 14563877001) (lf 14563877001)) (node (lf 4362592287) (lf 6641539518842936737816) (lf 4362592287) (lf 4362592287)) (node (lf 104576584825608356753915930) (lf 9298113870836938735660) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664527069) (lf 9002866873271107174420) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13221666949) (lf 3473695) (lf 1153035865762168882) (lf 13221666949)) (node (lf 57727112241161) (lf 954870334929666092) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877828) (lf 837764092583575580) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547813) (lf 7600977402648716738632) (lf 16443547813) (lf 16443547813))) (node (node (lf 42333143965709) (lf 3457359) (lf 42333143965709) (lf 42333143965709)) (node (lf 1564815) (lf 1135020364117164067) (lf 1564815) (lf 1564815)) (node (lf 8117504253868195217548) (lf 7527046288075924013086) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639725) (lf 140751650029648) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 83418980732527781374738436) (lf 3441023) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1396149973103722518) (lf 94564442800144) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 9003002018649834406084) (lf 864783493874843688) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041812513980628) (lf 1153025967607234572) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1279038238836817932) (lf 107213926793244) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 17114325151) (lf 7527046284777389129752) (lf 17114325151) (lf 17114325151)) (node (lf 6510321749) (lf 7822284277342989189172) (lf 6510321749) (lf 6510321749)) (node (lf 141304358953151) (lf 114360215797796) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 7305658333200028598407) (lf 3244331) (lf 1153051259327840312) (lf 7305658333200028598407)) (node (lf 15637749925) (lf 927848737702264884) (lf 15637749925) (lf 15637749925)) (node (lf 119311039013001) (lf 1144013269854748700) (lf 119311039013001) (lf 119311039013001)) (node (lf 9076870068535266164902) (lf 1144027563506270286) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1171471) (lf 3318163) (lf 1171471) (lf 1171471)) (node (lf 7717953587) (lf 756688302966505488) (lf 7717953587) (lf 7717953587)) (node (lf 131405532717199) (lf 7527109338470707314718) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826438291535) (lf 101164197019656) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 954862087250813060) (lf 94568939094032) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362543129) (lf 900825483422728208) (lf 4362543129) (lf 4362543129)) (node (lf 2023635) (lf 9372080988917983051816) (lf 2023635) (lf 2023635)) (node (lf 8523849851) (lf 9002839848374808018958) (lf 8523849851) (lf 8523849851))) (node (node (lf 12819095703) (lf 6442737692) (lf 12819095703) (lf 12819095703)) (node (lf 17248559289) (lf 7527109335172172431384) (lf 17248559289) (lf 17248559289)) (node (lf 1040479) (lf 954862083492184116) (lf 1040479) (lf 1040479)) (node (lf 3227907) (lf 1153051257985663012) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204359) (lf 3162383) (lf 8781695105466144456742) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 107212987695134) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377247941) (lf 954846690329395224) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990887) (lf 9298086856935755857978) (lf 1990887) (lf 1990887))) (node (node (lf 110512261243017) (lf 3522875) (lf 130857453863016) (lf 110512261243017)) (node (lf 15772115115) (lf 900825489529700416) (lf 15772115115) (lf 15772115115)) (node (lf 8634004080183119200394) (lf 1135017065582231580) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742795) (lf 14161362986) (lf 7315742795) (lf 7315742795))) (node (node (lf 44531361898505) (lf 3441009) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638464533) (lf 113254932381712) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223437) (lf 1134993975838244894) (lf 6510223437) (lf 6510223437)) (node (lf 16577896691) (lf 81373255860236) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330573028832560971784) (lf 107212584484888) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 102816351084699) (lf 756688302966538264) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564270233) (lf 864785692898099244) (lf 14564270233) (lf 14564270233)) (node (lf 2072701) (lf 101165002326036) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630618117) (lf 3424537) (lf 1153055656434892842) (lf 4630618117)) (node (lf 1368103) (lf 1134999473395925027) (lf 1368103) (lf 1368103)) (node (lf 13490512007) (lf 1144001175226662940) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 9298077853035035983936) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624270987) (lf 3293511) (lf 1153055658985029712) (lf 13624270987)) (node (lf 11611185293) (lf 109964249792584) (lf 11611185293) (lf 11611185293)) (node (lf 130305886871693) (lf 6346436652957855711262) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742797) (lf 15839420524) (lf 7315742797) (lf 7315742797))) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 1098979476296319140) (lf 864783491727163408) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 942163) (lf 9297969753449839362088) (lf 942163) (lf 942163)) (node (lf 7852564565) (lf 7674674273965792755724) (lf 7852564565) (lf 7852564565))) (node (node (lf 1269787) (lf 954870333587488792) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 9297870665461944008728) (lf 8523341883) (lf 8523341883)) (node (lf 2056413) (lf 9372080991117006307372) (lf 2056413) (lf 2056413)) (node (lf 1153060609606910172) (lf 8781397866791225835556) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1006706695) (lf 3195173) (lf 127555697705016) (lf 1006706695)) (node (lf 57728185999369) (lf 1135001675037114412) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455614661) (lf 927836086473162780) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274567) (lf 954873078608461896) (lf 7047274567) (lf 7047274567))) (node (node (lf 81000833945388945089052676) (lf 3424597) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11476983951) (lf 116554675683363) (lf 11476983951) (lf 11476983951)) (node (lf 8707854109071898083468) (lf 9371720695450234617886) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307497500845) (lf 7231754255613330292744) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516071190675) (lf 13086515228) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639449) (lf 900818886352863248) (lf 3825639449) (lf 3825639449)) (node (lf 9003002017000365523092) (lf 900812290893873192) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298262528114529304756) (lf 8707800028486463782924) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10478164980977407000588) (lf 107214866432028) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926223028280) (lf 9297933715856727310360) (lf 175926223028280) (lf 175926223028280)) (node (lf 6241820749) (lf 7527172400960118521908) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099197104318) (lf 134151425392676) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 40134925950983) (lf 3457325) (lf 114361960628286) (lf 40134925950983)) (node (lf 12416524425) (lf 107214464090164) (lf 12416524425) (lf 12416524425)) (node (lf 7969930299079227113608) (lf 927843783054671900) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 860261) (lf 1144052852273938528) (lf 860261) (lf 860261))) (node (node (lf 43432789811215) (lf 3473761) (lf 43432789811215) (lf 43432789811215)) (node (lf 92487031319405306755432466) (lf 864774695634010128) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8781650092566125297806) (lf 9371783745845017919518) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773452495) (lf 114358336749576) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2080563207) (lf 107214463729680) (lf 2080563207) (lf 2080563207)) (node (lf 101716973658265) (lf 105559559241744) (lf 101716973658265) (lf 101716973658265)) (node (lf 1630359) (lf 7527082324569524437036) (lf 1630359) (lf 1630359)) (node (lf 8523833459) (lf 127552879132686) (lf 8523833459) (lf 8523833459))) (node (node (lf 12886196376) (lf 138549404860444) (lf 12886196376) (lf 12886196376)) (node (lf 581699) (lf 9297996766251510611992) (lf 581699) (lf 581699)) (node (lf 1826975) (lf 1144013269855109172) (lf 1826975) (lf 1826975)) (node (lf 3293443) (lf 7674647266661679644710) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335435) (lf 3375377) (lf 8707664936990316838954) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 837761900606865448) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412634141899923931268) (lf 1143997876692320280) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925315) (lf 1135009369001033786) (lf 1925315) (lf 1925315))) (node (node (lf 900812294652502150) (lf 3440961) (lf 134156257230956) (lf 900812294652502150)) (node (lf 59926403964965) (lf 927848738507571264) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388872717) (lf 112156629106716) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 14161477688) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035389073414974177288) (lf 3359091) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11363716797751741530132) (lf 139646432673808) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 53331750363153) (lf 7379472340983537303592) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880243) (lf 7231862344203410636812) (lf 16577880243) (lf 16577880243))) (node (node (lf 12416393367) (lf 774708756306296856) (lf 12416393367) (lf 12416393367)) (node (lf 1126004372998078618) (lf 864774695634042904) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1007709) (lf 9298059827641410191404) (lf 1007709) (lf 1007709)) (node (lf 1711436586065690716) (lf 107762072190996) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 9463472261) (lf 3391773) (lf 104465550524466) (lf 9463472261)) (node (lf 15503515783) (lf 864785690750451747) (lf 15503515783) (lf 15503515783)) (node (lf 8486430125394151096454) (lf 864783491727163420) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906709733) (lf 9298086860234290741312) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155085) (lf 3244363) (lf 1153055660864077932) (lf 1155085)) (node (lf 1062944631225090188) (lf 954875282128011340) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960662733) (lf 7379454321087469649950) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389501029) (lf 2097235) (lf 8389501029) (lf 8389501029))) (node (node (lf 46731190509587) (lf 3416479) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228325427) (lf 954855485616750608) (lf 4228325427) (lf 4228325427)) (node (lf 1990867) (lf 7822257249148155150376) (lf 1990867) (lf 1990867)) (node (lf 112434676543674628493180980) (lf 104463000387596) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3959660571) (lf 1134990677303123992) (lf 3959660571) (lf 3959660571)) (node (lf 106115691405471) (lf 7084306412609045069848) (lf 106115691405471) (lf 106115691405471)) (node (lf 1728715) (lf 7600896326860307644468) (lf 1728715) (lf 1728715)) (node (lf 1720444884832075870) (lf 97867541135396) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 4764852231) (lf 3162407) (lf 17181376568) (lf 4764852231)) (node (lf 92919941079177) (lf 837768497676632116) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147913) (lf 1144008871808172060) (lf 128106595147913) (lf 128106595147913)) (node (lf 6912794663) (lf 954875277631717452) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552835723) (lf 3359063) (lf 112711552835723) (lf 112711552835723)) (node (lf 1417385) (lf 1144030862041055267) (lf 1417385) (lf 1417385)) (node (lf 43435743043599) (lf 7527082316872943042590) (lf 43435743043599) (lf 43435743043599)) (node (lf 1067481769849749676) (lf 7231862342004387381256) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117108257235077) (lf 89620398407696) (lf 117108257235077) (lf 117108257235077)) (node (lf 532537) (lf 1135006070465789968) (lf 532537) (lf 532537)) (node (lf 581655) (lf 7822347321140702724136) (lf 581655) (lf 581655)) (node (lf 139654554599654) (lf 81373390077966) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 10551960982613777399830) (lf 107215269134364) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 21475369016) (lf 7379508360984463310872) (lf 21475369016) (lf 21475369016)) (node (lf 6241755165) (lf 9371846808334429126708) (lf 6241755165) (lf 6241755165)) (node (lf 17249059068) (lf 8707800041680603316260) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 40134926016521) (lf 3391797) (lf 134153170223166) (lf 40134926016521)) (node (lf 8560118005452542083208) (lf 1135014320561684532) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262142083443753096) (lf 1144016568389681180) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047028777) (lf 14966423564) (lf 7047028777) (lf 7047028777))) (node (node (lf 9961593097067841052678) (lf 3162467) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 837768498751226002) (lf 954846689523597328) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 44535523156041) (lf 864777996316704798) (lf 44535523156041) (lf 44535523156041)) (node (lf 1144045712696983758) (lf 134149546344456) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10671562903) (lf 105557613084688) (lf 10671562903) (lf 10671562903)) (node (lf 105565532881048) (lf 927851479636181008) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510288981) (lf 9297969755648862617644) (lf 6510288981) (lf 6510288981)) (node (lf 8255266875) (lf 17181032462) (lf 8255266875) (lf 8255266875))) (node (node (lf 12886196376) (lf 878294296917508126) (lf 12886196376) (lf 12886196376)) (node (lf 1663171) (lf 7822284261949826400280) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348688) (lf 7600923351756606799930) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3514795) (lf 107763280150566) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 134151559610406) (lf 77978150488493595035746308)) (node (lf 417827) (lf 878307491057238046) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 9371846792941266337816) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 7822320309438543102010) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79791760605869319544422404) (lf 3424567) (lf 130855037943876) (lf 79791760605869319544422404)) (node (lf 10994736881380117200906) (lf 927848738104918074) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7181295691) (lf 105559559241756) (lf 7181295691) (lf 7181295691)) (node (lf 1049465172316979368) (lf 14161182740) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10671480967) (lf 3342691) (lf 10671480967) (lf 10671480967)) (node (lf 1482805) (lf 92361661317136) (lf 1482805) (lf 1482805)) (node (lf 5436465225) (lf 7822338308443889827870) (lf 5436465225) (lf 5436465225)) (node (lf 1657385143260479568) (lf 8781695088973470040072) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1253401) (lf 10939531280) (lf 1253401) (lf 1253401)) (node (lf 34638576115755) (lf 927853678659469328) (lf 34638576115755) (lf 34638576115755)) (node (lf 794713) (lf 7822257251347178405932) (lf 794713) (lf 794713)) (node (lf 16980598971) (lf 91269397528596) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1089541) (lf 3178773) (lf 127554758180906) (lf 1089541)) (node (lf 99517413499013) (lf 927848736896958504) (lf 99517413499013) (lf 99517413499013)) (node (lf 6912811079) (lf 837756396002066460) (lf 6912811079) (lf 6912811079)) (node (lf 1876069) (lf 7822320312737077985344) (lf 1876069) (lf 1876069))) (node (node (lf 2885804043) (lf 3178821) (lf 8707800055974254477374) (lf 2885804043)) (node (lf 1351139264859242508) (lf 107215269396544) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 100344827885064449117683724) (lf 1135020364117164060) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943819) (lf 14966833214) (lf 16040943819) (lf 16040943819))) (node (node (lf 3422724115) (lf 3408249) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573477) (lf 900806791724777488) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912791199944) (lf 9297933724652820332584) (lf 114912791199944) (lf 114912791199944)) (node (lf 7852679253) (lf 6567806579146423091212) (lf 7852679253) (lf 7852679253))) (node (node (lf 101715094446217) (lf 878300893584719896) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362592315) (lf 1134990677302804504) (lf 4362592315) (lf 4362592315)) (node (lf 1007691) (lf 927836087681400876) (lf 1007691) (lf 1007691)) (node (lf 141304224719085) (lf 134150351650836) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11074117765) (lf 3359007) (lf 134152364916786) (lf 11074117765)) (node (lf 57727112241189) (lf 918828892922937388) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120437257) (lf 1134999473395925020) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 1135012667535917120) (lf 15906676933) (lf 15906676933))) (node (node (lf 15944059559941) (lf 3490125) (lf 15944059559941) (lf 15944059559941)) (node (lf 1564839) (lf 1144026468625399884) (lf 1564839) (lf 1564839)) (node (lf 130305886822541) (lf 6641602572536254922782) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792233005) (lf 1062965523690389572) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46732801155093) (lf 3359103) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228276247) (lf 837764092583575568) (lf 4228276247) (lf 4228276247)) (node (lf 102762089264516544363790356) (lf 7527136365566029725736) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664461493) (lf 130851279847436) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12550627475) (lf 92369915805724) (lf 12550627475) (lf 12550627475)) (node (lf 12819325087) (lf 6641602569237720039448) (lf 12819325087) (lf 12819325087)) (node (lf 2056347) (lf 7379562419573154644020) (lf 2056347) (lf 2056347)) (node (lf 141304358985967) (lf 1153022670682914852) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 13355835527) (lf 3522857) (lf 8560226100085774745656) (lf 13355835527)) (node (lf 128104447402121) (lf 878307492533633076) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502109321) (lf 954862082686615580) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911047) (lf 954876377143345230) (lf 16040911047) (lf 16040911047))) (node (node (lf 112161729912970) (lf 3359067) (lf 112161729912970) (lf 112161729912970)) (node (lf 1466419) (lf 139651063988320) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929432590) (lf 9371756724247253647390) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449960527) (lf 1153012773199069192) (lf 7449960527) (lf 7449960527))) (node (node (lf 954862087250813074) (lf 86865915133968) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3825639465) (lf 102261024309264) (lf 3825639465) (lf 3825639465)) (node (lf 2023641) (lf 9371900844932887904296) (lf 2023641) (lf 2023641)) (node (lf 206715166064696) (lf 7674611224670521081870) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 10671579279) (lf 113262784528412) (lf 10671579279) (lf 10671579279)) (node (lf 17248559295) (lf 9297969744653746339864) (lf 17248559295) (lf 17248559295)) (node (lf 138553297895628) (lf 7822347327737772490804) (lf 138553297895628) (lf 138553297895628)) (node (lf 17249042624) (lf 8781695104366632828964) (lf 17249042624) (lf 17249042624))))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 8781587019075087368230) (lf 1335429)) (node (lf 1466531) (lf 927848736225869854) (lf 1466531) (lf 1466531)) (node (lf 112713432342661) (lf 7822347312344609701912) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 918836585008037946) (lf 1876163) (lf 1876163))) (node (node (lf 92919001325701) (lf 3391803) (lf 130855843250256) (lf 92919001325701)) (node (lf 102815948431499) (lf 102261024383034) (lf 102815948431499) (lf 102815948431499)) (node (lf 13758980235) (lf 927851479636181020) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 14161330214) (lf 1925227) (lf 1925227))) (node (node (lf 927828394254614662) (lf 3285391) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 29140480991253) (lf 105557411463184) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465169) (lf 954849988864278558) (lf 5436465169) (lf 5436465169)) (node (lf 1990771) (lf 78074720927756) (lf 1990771) (lf 1990771))) (node (node (lf 10330573011789929414664) (lf 138551552344080) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015911276715) (lf 116554675683344) (lf 105015911276715) (lf 105015911276715)) (node (lf 729113) (lf 7527136367765052981292) (lf 729113) (lf 729113)) (node (lf 16846315707) (lf 97866467393556) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4630585349) (lf 3293461) (lf 17181261866) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 92365419511843) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217785703672605851654) (lf 954849988058529820) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258149) (lf 7600977398250670227520) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476770955) (lf 3293509) (lf 9003074065242245660740) (lf 11476770955)) (node (lf 95119232770189) (lf 1144021520621748288) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323595) (lf 138546787385372) (lf 130306155323595) (lf 130306155323595)) (node (lf 9224444023324234301610) (lf 15570985064) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013723795) (lf 3506553) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 774711497837576208) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027423944) (lf 7600869298665473605672) (lf 14027423944) (lf 14027423944)) (node (lf 8389566565) (lf 8707664920497642422284) (lf 8389566565) (lf 8389566565))) (node (node (lf 14564139161) (lf 900827138058944536) (lf 14564139161) (lf 14564139161)) (node (lf 8523358271) (lf 6862900447727854010392) (lf 8523358271) (lf 8523358271)) (node (lf 1827037) (lf 9371900847131911159852) (lf 1827037) (lf 1827037)) (node (lf 9445872513900345131228) (lf 1153035863748902932) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13221798021) (lf 3490079) (lf 104465953177656) (lf 13221798021)) (node (lf 31338833158153) (lf 94568939520044) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135164195684672269221896) (lf 864785690750451740) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15369543845) (lf 918844281589432392) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217707533) (lf 3490127) (lf 42334217707533) (lf 42334217707533)) (node (lf 1958079) (lf 1135020364117164099) (lf 1958079) (lf 1958079)) (node (lf 8707800064226900869260) (lf 7822194193255813709854) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307900154029) (lf 1071984262045827155) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 83418980840614172431630340) (lf 3473791) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515577) (lf 1135001672419213328) (lf 1515577) (lf 1515577)) (node (lf 8117540287063797563540) (lf 9298023796645367906344) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135041812513980596) (lf 7674728317161321299980) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10478164980977407000588) (lf 98966985670684) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1144019871287689374) (lf 7600833261072361553944) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 6510321741) (lf 864790090944610356) (lf 6510321741) (lf 6510321741)) (node (lf 141304358887615) (lf 127554355527716) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1122313) (lf 3309867) (lf 1153052358839484472) (lf 1122313)) (node (lf 101716168319113) (lf 954862087988478004) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035209) (lf 864793387331960860) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 1135023662652194900) (lf 1908841) (lf 1908841))) (node (node (lf 17043571204107) (lf 3375457) (lf 17043571204107) (lf 17043571204107)) (node (lf 3959840787) (lf 774702701744422928) (lf 3959840787) (lf 3959840787)) (node (lf 131405532684431) (lf 7822257243650597011486) (lf 131405532684431) (lf 131405532684431)) (node (lf 13503584176538450182222) (lf 1153022668803866632) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1237015) (lf 107213926793232) (lf 1237015) (lf 1237015)) (node (lf 3825541145) (lf 918839882200645648) (lf 3825541145) (lf 3825541145)) (node (lf 1728663) (lf 6862999537914772619308) (lf 1728663) (lf 1728663)) (node (lf 8389615731) (lf 104463134605326) (lf 8389615731) (lf 8389615731))) (node (node (lf 12819095695) (lf 10939531292) (lf 12819095695) (lf 12819095695)) (node (lf 2105537) (lf 7600896311467144855576) (lf 2105537) (lf 2105537)) (node (lf 778271) (lf 9298113875234985246772) (lf 778271) (lf 778271)) (node (lf 3252619) (lf 1153055656032239652) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335431) (lf 3211535) (lf 1153049059096592422) (lf 1335431)) (node (lf 88255274414894044227608610) (lf 1134996726899245086) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 117111747289221) (lf 9298113859841822457880) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892547) (lf 954865382027067450) (lf 1892547) (lf 1892547))) (node (node (lf 756688309476966532) (lf 3350935) (lf 134155988795496) (lf 756688309476966532)) (node (lf 8633913990596238000266) (lf 900827140743299136) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1679437) (lf 1144024264971190300) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 14966669354) (lf 7315742763) (lf 7315742763))) (node (node (lf 44531361882121) (lf 3457393) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864357) (lf 116553869918224) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750395921) (lf 1144001175227203614) (lf 53331750395921) (lf 53331750395921)) (node (lf 16846332147) (lf 7674512144379207122956) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268893333) (lf 878288798956634136) (lf 10268893333) (lf 10268893333)) (node (lf 138001260109995) (lf 774702701744455704) (lf 138001260109995) (lf 138001260109995)) (node (lf 119311240331416) (lf 9298023798844391161900) (lf 119311240331416) (lf 119311240331416)) (node (lf 14020088513050675347548) (lf 9002839851673342902292) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2483200005) (lf 3490073) (lf 101167015591986) (lf 2483200005)) (node (lf 10847144904496058220550) (lf 1134999473396146216) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15503843527) (lf 774711497837576220) (lf 15503843527) (lf 15503843527)) (node (lf 7852564549) (lf 9371864829330008408128) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476885643) (lf 3342663) (lf 9003074085033454960744) (lf 11476885643)) (node (lf 15906218149) (lf 1135017070347386952) (lf 15906218149) (lf 15906218149)) (node (lf 121510062301381) (lf 6641584558137745408030) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315742765) (lf 15839518828) (lf 7315742765) (lf 7315742765))) (node (node (lf 15944596496403) (lf 3244411) (lf 15944596496403) (lf 15944596496403)) (node (lf 1098979476296319124) (lf 900812289282998288) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 679955) (lf 9371756729744811786280) (lf 679955) (lf 679955)) (node (lf 7852433461) (lf 8560117989505461846028) (lf 7852433461) (lf 7852433461))) (node (node (lf 2080612379) (lf 89620398997528) (lf 2080612379) (lf 2080612379)) (node (lf 69823216705567) (lf 6346436649659320827928) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810587) (lf 7084387492795500675124) (lf 1810587) (lf 1810587)) (node (lf 1139548161054703836) (lf 1153012775078117412) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2617319431) (lf 3227941) (lf 129754720993336) (lf 2617319431)) (node (lf 10920940896786378424328) (lf 1135001672419401772) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 128106595147973) (lf 954857684640038940) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 1135017065582428232) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000834017446539126980612) (lf 3473749) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819193999) (lf 116554675683395) (lf 12819193999) (lf 12819193999)) (node (lf 1695823) (lf 6862999530218191224862) (lf 1695823) (lf 1695823)) (node (lf 139104127393965) (lf 78074452492296) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117108257235091) (lf 107215269134371) (lf 117108257235091) (lf 117108257235091)) (node (lf 466997) (lf 918833285130780688) (lf 466997) (lf 466997)) (node (lf 729159) (lf 9298059825442386935848) (lf 729159) (lf 729159)) (node (lf 1135041811574325428) (lf 8781587004781436207116) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1279072873654419468) (lf 105557411520540) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 175926223028280) (lf 9371720692151699734552) (lf 175926223028280) (lf 175926223028280)) (node (lf 8389369941) (lf 7600959377255090946100) (lf 8389369941) (lf 8389369941)) (node (lf 9445881518900173848766) (lf 17181212708) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13745036271621) (lf 3506477) (lf 127556100358206) (lf 13745036271621)) (node (lf 15637881001) (lf 1135006070465789987) (lf 15637881001) (lf 15637881001)) (node (lf 8560226109437932765320) (lf 954865381221548060) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 860233) (lf 14161084424) (lf 860233) (lf 860233))) (node (node (lf 43432789794827) (lf 3490145) (lf 43432789794827) (lf 43432789794827)) (node (lf 102816485367955) (lf 900803493189845008) (lf 102816485367955) (lf 102816485367955)) (node (lf 8781650092566125265038) (lf 7379562407478526738462) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718439) (lf 127552476479496) (lf 17114718439) (lf 17114718439))) (node (node (lf 253975) (lf 102259078152208) (lf 253975) (lf 253975)) (node (lf 106115288604825) (lf 1135012667535654928) (lf 106115288604825) (lf 106115288604825)) (node (lf 2023575) (lf 7600869300864496861228) (lf 2023575) (lf 2023575)) (node (lf 8523833451) (lf 129751902421006) (lf 8523833451) (lf 8523833451))) (node (node (lf 1294488) (lf 138551552344092) (lf 1294488) (lf 1294488)) (node (lf 614467) (lf 9371783742546483036184) (lf 614467) (lf 614467)) (node (lf 12986944728738600517712) (lf 9372080995515052818484) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3318163) (lf 101166210285606) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597579) (lf 3408145) (lf 101166478721066) (lf 1597579)) (node (lf 99517413531813) (lf 864783498371137576) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670170696942895236) (lf 9372080980121890029592) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925283) (lf 1144016568389992506) (lf 1925283) (lf 1925283))) (node (node (lf 900812294652502148) (lf 3473729) (lf 17181802604) (lf 900812294652502148)) (node (lf 59926403964941) (lf 954868685058244672) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162573) (lf 1135019264605519900) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846266603) (lf 14966784056) (lf 16846266603) (lf 16846266603))) (node (node (lf 1225023080250851340) (lf 3178869) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 11363716797751741415444) (lf 756691601501437968) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 5436416017) (lf 7527046293573482151976) (lf 5436416017) (lf 5436416017)) (node (lf 16846315699) (lf 7674584201973245181964) (lf 16846315699) (lf 16846315699))) (node (node (lf 101715094462601) (lf 878296495538143256) (lf 101715094462601) (lf 101715094462601)) (node (lf 1126004372998013082) (lf 900803493189877784) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 761883) (lf 7822338316140471222316) (lf 761883) (lf 761883)) (node (lf 1711436585663037532) (lf 114359142055956) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 10000343173) (lf 3440925) (lf 107764085456946) (lf 10000343173)) (node (lf 1035920284480454790) (lf 864785697394393132) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1646665) (lf 918826688060915740) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 9371873836529263165504) (lf 16443580645) (lf 16443580645))) (node (node (lf 15944059559947) (lf 3293515) (lf 1153055660998295662) (lf 15944059559947)) (node (lf 1400999) (lf 954875284275494988) (lf 1400999) (lf 1400999)) (node (lf 121510062301325) (lf 7527028273677414498334) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693613) (lf 2097363) (lf 7315693613) (lf 7315693613))) (node (node (lf 46732801122323) (lf 3441021) (lf 46732801122323) (lf 46732801122323)) (node (lf 3825623079) (lf 92365419511824) (lf 3825623079) (lf 3825623079)) (node (lf 1728659) (lf 837761896110571560) (lf 1728659) (lf 1728659)) (node (lf 139104664576213) (lf 107761535320076) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3959676955) (lf 1135014318682636312) (lf 3959676955) (lf 3959676955)) (node (lf 140200686117051) (lf 7822176175558769311768) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056403) (lf 7822257255745224917044) (lf 2056403) (lf 2056403)) (node (lf 1720444884831944766) (lf 7674647265562168016932) (lf 1720444884831944766) (lf 1720444884831944766)))) (node (node (node (lf 9597689991) (lf 3211559) (lf 7674701319752812838968) (lf 9597689991)) (node (lf 12416524455) (lf 878304193998700596) (lf 12416524455) (lf 12416524455)) (node (lf 119311039013061) (lf 837768490630152220) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040927463) (lf 9298113888429124780108) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835717) (lf 3408215) (lf 112711552835717) (lf 112711552835717)) (node (lf 1581229) (lf 1144030862041055299) (lf 1581229) (lf 1581229)) (node (lf 61028197523471) (lf 7600869293167915466782) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135037413930401964) (lf 8781388844198808289288) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 117110136316053) (lf 107212584452112) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825541145) (lf 1144013269854748688) (lf 3825541145) (lf 3825541145)) (node (lf 12617996333166321254422) (lf 927833888658145320) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 7852597305) (lf 90169483231246) (lf 7852597305) (lf 7852597305))) (node (node (lf 10551960982613777399822) (lf 109962102112284) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575609) (lf 7527082313574408159256) (lf 12953575609) (lf 12953575609)) (node (lf 8389369885) (lf 7822338320538517733428) (lf 8389369885) (lf 8389369885)) (node (lf 141304291885248) (lf 8781587017975575740452) (lf 141304291885248) (lf 141304291885248)))) (node (node (node (lf 40134926082057) (lf 3424565) (lf 17181425726) (lf 40134926082057)) (node (lf 1400875) (lf 1144013272338382900) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 900825483422728220) (lf 1663051) (lf 1663051)) (node (lf 128108608430249) (lf 950367282910494732) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9961593097067773902854) (lf 3195235) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1089973376486105250) (lf 83569326358544) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 53331750412365) (lf 9298023791147809767454) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449976937) (lf 17180983304) (lf 7449976937) (lf 7449976937))) (node (node (lf 10268893319) (lf 107215269134352) (lf 10268893319) (lf 10268893319)) (node (lf 101716906541208) (lf 954873077803057168) (lf 101716906541208) (lf 101716906541208)) (node (lf 5973385289) (lf 9371756731943835041836) (lf 5973385289) (lf 5973385289)) (node (lf 114248139091603013227069498) (lf 8560226076996030562318) (lf 114248139091603013227069498) (lf 114248139091603013227069498))) (node (node (lf 1573016) (lf 810737553727979550) (lf 1573016) (lf 1573016)) (node (lf 1613893) (lf 864774697781821464) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315920) (lf 7822284280641524072506) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3547567) (lf 114360350015526) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 1106053) (lf 3326217) (lf 17181229094) (lf 1106053)) (node (lf 1351843) (lf 900827138461597726) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 7822338305145354944536) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 900822186498523194) (lf 1892581) (lf 1892581))) (node (node (lf 92919001325703) (lf 3506487) (lf 17181474884) (lf 92919001325703)) (node (lf 12550774955) (lf 954870335869190202) (lf 12550774955) (lf 12550774955)) (node (lf 99740291179273090748661770) (lf 1135012667535654940) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1049465172316979368) (lf 14966489108) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 113810124955783) (lf 3178861) (lf 113810124955783) (lf 113810124955783)) (node (lf 31339638579237) (lf 94560953008144) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535523123217) (lf 918821191845249054) (lf 44535523123217) (lf 44535523123217)) (node (lf 202317522370640) (lf 1153049057083326472) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 31337759301641) (lf 6442999824) (lf 31337759301641) (lf 31337759301641)) (node (lf 11585104751532957909018) (lf 112156629106704) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510288921) (lf 837764095133827116) (lf 6510288921) (lf 6510288921)) (node (lf 17114816755) (lf 93468420816916) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 872488965) (lf 3195157) (lf 129753781469226) (lf 872488965)) (node (lf 125906229502117) (lf 954855485616750627) (lf 125906229502117) (lf 125906229502117)) (node (lf 6912860231) (lf 864777994168942620) (lf 6912860231) (lf 6912860231)) (node (lf 7315726437) (lf 900825485033406528) (lf 7315726437) (lf 7315726437))) (node (node (lf 5033287691) (lf 3195205) (lf 1153035866567475262) (lf 5033287691)) (node (lf 11611234469) (lf 1135012670153392192) (lf 11611234469) (lf 11611234469)) (node (lf 100344827939109294114947084) (lf 116554675683356) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 14161576004) (lf 16040943787) (lf 16040943787))) (node (node (lf 10134659219) (lf 3424633) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573461) (lf 86867861291024) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912791199944) (lf 9371720700947792756776) (lf 114912791199944) (lf 114912791199944)) (node (lf 7852679221) (lf 93467883945996) (lf 7852679221) (lf 7852679221))) (node (node (lf 119309428007061) (lf 878304192119652376) (lf 119309428007061) (lf 119309428007061)) (node (lf 35738356244511) (lf 6198817661073102192664) (lf 35738356244511) (lf 35738356244511)) (node (lf 614427) (lf 9298086849239174463532) (lf 614427) (lf 614427)) (node (lf 141304224719069) (lf 17181081620) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13221601413) (lf 3408159) (lf 17181327410) (lf 13221601413)) (node (lf 31338833174537) (lf 918841537910636588) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 1144006672784883740) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 1144019866924875840) (lf 15906676901) (lf 15906676901))) (node (node (lf 24740152582149) (lf 3539277) (lf 24740152582149) (lf 24740152582149)) (node (lf 1368207) (lf 954876383787122766) (lf 1368207) (lf 1368207)) (node (lf 130306960629901) (lf 6862963501421172195358) (lf 130306960629901) (lf 130306960629901)) (node (lf 110016824868412175078228012) (lf 1062965524495695952) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 46731190509573) (lf 3383707) (lf 46731190509573) (lf 46731190509573)) (node (lf 1396149973103820822) (lf 864785690750451728) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 102762974726248130400632852) (lf 7600923341861002149928) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664330421) (lf 134149814779916) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12550627467) (lf 107213658325020) (lf 12550627467) (lf 12550627467)) (node (lf 17114325179) (lf 6862963498122637312024) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956932425629850) (lf 7527136372163099492404) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358985919) (lf 104464611000356) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 11208417415) (lf 3162411) (lf 1153035866164822072) (lf 11208417415)) (node (lf 12416524453) (lf 900818892459933748) (lf 12416524453) (lf 12416524453)) (node (lf 128106595131529) (lf 98962489376796) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 9298113889528636407886) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828891447050372) (lf 3391835) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3959857203) (lf 1144052856904466556) (lf 3959857203) (lf 3959857203)) (node (lf 100949364644899552838074382) (lf 7084387480700872769566) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449927759) (lf 93467615510536) (lf 7449927759) (lf 7449927759))) (node (node (lf 7822230218758660702340) (lf 107212987154448) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825639449) (lf 1135009369000722448) (lf 3825639449) (lf 3825639449)) (node (lf 1777815) (lf 1134999473396383784) (lf 1777815) (lf 1777815)) (node (lf 1693417238545760312) (lf 101164599672846) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 12819095707) (lf 116559171977244) (lf 12819095707) (lf 12819095707)) (node (lf 1581241) (lf 9371756720948718764056) (lf 1581241) (lf 1581241)) (node (lf 794719) (lf 927840485727911988) (lf 794719) (lf 794719)) (node (lf 3162371) (lf 1153049058962374692) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597573) (lf 3293453) (lf 1153035864956862502) (lf 1597573)) (node (lf 1351717) (lf 954870333990141982) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 927825092565123096) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876131) (lf 7822347331036307374138) (lf 1876131) (lf 1876131))) (node (node (lf 110511187370117) (lf 3440955) (lf 17181573200) (lf 110511187370117)) (node (lf 129205167038635) (lf 107214866743354) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772278987) (lf 954873077803057180) (lf 15772278987) (lf 15772278987)) (node (lf 7449976939) (lf 14966636582) (lf 7449976939) (lf 7449976939))) (node (node (lf 9346855575561) (lf 3342703) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987412517) (lf 109955994845200) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750395977) (lf 9298113863140357341214) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852679219) (lf 7674485122781442850828) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330573028832560988180) (lf 139646432993296) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015911211163) (lf 138546787385360) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368585) (lf 7600923344060025405484) (lf 14564368585) (lf 14564368585)) (node (lf 16846250171) (lf 9002812830075578630164) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1409392645) (lf 3375385) (lf 8560172049193664806954) (lf 1409392645)) (node (lf 8412526037914533249156) (lf 92365419733032) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893181639) (lf 86867861291036) (lf 13893181639) (lf 13893181639)) (node (lf 7852630117) (lf 7822338327135587500096) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624254603) (lf 3342661) (lf 1153049061915164752) (lf 13624254603)) (node (lf 130303739125925) (lf 918844288233209928) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082829) (lf 139646433230876) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 15571083368) (lf 1941613) (lf 1941613))) (node (node (lf 12013756563) (lf 3539321) (lf 12013756563) (lf 12013756563)) (node (lf 134702322458773) (lf 810740295393411088) (lf 134702322458773) (lf 134702322458773)) (node (lf 696403) (lf 7822230227550390878248) (lf 696403) (lf 696403)) (node (lf 8389566549) (lf 1153019370537369612) (lf 8389566549) (lf 8389566549))) (node (node (lf 119309428007049) (lf 918841536568459288) (lf 119309428007049) (lf 119309428007049)) (node (lf 69823350956063) (lf 7822131139562495524888) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810643) (lf 1135001672419639340) (lf 1810643) (lf 1810643)) (node (lf 1153060609606975724) (lf 91270471270436) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 7231862348606289805445) (lf 3522847) (lf 107764488110136) (lf 7231862348606289805445)) (node (lf 57728185999397) (lf 107213927219244) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754527527676485877768) (lf 900814488306286620) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9003074085041038983332) (lf 9298077857433082495048) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 42334217805837) (lf 3539279) (lf 42334217805837) (lf 42334217805837)) (node (lf 1958031) (lf 1135020368882270286) (lf 1958031) (lf 1958031)) (node (lf 8707854109071898132620) (lf 774706003769131038) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590605) (lf 140753327775852) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 83418980840616371454885892) (lf 3506559) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362543157) (lf 837768490630152208) (lf 4362543157) (lf 4362543157)) (node (lf 9003002018649834406036) (lf 9371810772940340330536) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041812513849524) (lf 8560172032700990390284) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1279072873654468628) (lf 107214463729692) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1581121) (lf 7822194189957278826520) (lf 1581121) (lf 1581121)) (node (lf 8389402717) (lf 9298023803242437673012) (lf 8389402717) (lf 8389402717)) (node (lf 9445881521099734106334) (lf 129753378816036) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13745036271623) (lf 3326251) (lf 1153055657374416952) (lf 13745036271623)) (node (lf 128105521160357) (lf 954870335466537012) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906121) (lf 900822184887795740) (lf 128107668906121) (lf 128107668906121)) (node (lf 860263) (lf 1144030862041153620) (lf 860263) (lf 860263))) (node (node (lf 43431850270731) (lf 3408225) (lf 43431850270731) (lf 43431850270731)) (node (lf 7718002739) (lf 810731499300257808) (lf 7718002739) (lf 7718002739)) (node (lf 8781650092566125297862) (lf 837756398552432670) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773485263) (lf 104462731952136) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 2080579607) (lf 98959536447504) (lf 2080579607) (lf 2080579607)) (node (lf 106115288703145) (lf 927847081589604368) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827015) (lf 7084360466799689891884) (lf 1827015) (lf 1827015)) (node (lf 8389615723) (lf 107761669537806) (lf 8389615723) (lf 8389615723))) (node (node (lf 8191210140077751713934) (lf 6442999836) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1597507) (lf 7822257240352062128152) (lf 1597507) (lf 1597507)) (node (lf 1827023) (lf 9371900851529957670964) (lf 1827023) (lf 1827023)) (node (lf 3260675) (lf 93469628776486) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597575) (lf 3244303) (lf 1153051258119880742) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 1135014319085289502) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172896167502018) (lf 9371900836136794882072) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892515) (lf 9298113878533520130106) (lf 1892515) (lf 1892515))) (node (node (lf 900803497552822404) (lf 3375425) (lf 17181769832) (lf 900803497552822404)) (node (lf 1417261) (lf 918841539252813888) (lf 1417261) (lf 1417261)) (node (lf 59928551710789) (lf 927853678659469340) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960491) (lf 140752455024682) (lf 7449960491) (lf 7449960491))) (node (node (lf 1224988445433233416) (lf 3482023) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325255864341) (lf 6442680336) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436448785) (lf 6862963506918730334248) (lf 5436448785) (lf 5436448785)) (node (lf 16443662515) (lf 6567779557548658819084) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715094462613) (lf 878294296514854936) (lf 101715094462613) (lf 101715094462613)) (node (lf 855786745484361882) (lf 810731499300290584) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 761939) (lf 9371810775139363586092) (lf 761939) (lf 761939)) (node (lf 1711436586065756268) (lf 1153022669609173012) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 4630683653) (lf 3522841) (lf 9002839868166017318962) (lf 4630683653)) (node (lf 11342766215) (lf 1135014319756378152) (lf 11342766215) (lf 11342766215)) (node (lf 13893165191) (lf 810740295393411100) (lf 13893165191) (lf 13893165191)) (node (lf 7852564517) (lf 7822347334334842257472) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624500363) (lf 3424585) (lf 1153051262549065832) (lf 13624500363)) (node (lf 15906218125) (lf 1144024269602144328) (lf 15906218125) (lf 15906218125)) (node (lf 130306155323589) (lf 6862945487022662680606) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792478797) (lf 15973638254) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 29138736029715) (lf 3375485) (lf 29138736029715) (lf 29138736029715)) (node (lf 1098977826827436180) (lf 918826688060915728) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1745107) (lf 7084387486198430908456) (lf 1745107) (lf 1745107)) (node (lf 68727329300565) (lf 8781478918390379118604) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1946378259) (lf 107212585041944) (lf 1946378259) (lf 1946378259)) (node (lf 8523341855) (lf 6641584554839210524696) (lf 8523341855) (lf 8523341855)) (node (lf 2056415) (lf 7379535397975390371892) (lf 2056415) (lf 2056415)) (node (lf 1153060609204256988) (lf 6567806592340562624548) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 4764803079) (lf 3309861) (lf 130854232637496) (lf 4764803079)) (node (lf 11342766245) (lf 1135014320024813612) (lf 11342766245) (lf 11342766245)) (node (lf 110514274869385) (lf 94564442800156) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927751) (lf 1144024264971386952) (lf 7449927751) (lf 7449927751))) (node (node (lf 81000834017453136196747268) (lf 3490133) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16040419471) (lf 116561319559252) (lf 16040419471) (lf 16040419471)) (node (lf 61028331806735) (lf 7084360459103108497438) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135037413930598604) (lf 81372987424776) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 117110136283283) (lf 113262784528419) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543145) (lf 927840484519739408) (lf 4362543145) (lf 4362543145)) (node (lf 729111) (lf 7822338313941447966760) (lf 729111) (lf 729111)) (node (lf 17114783987) (lf 1153035863212032012) (lf 17114783987) (lf 17114783987))) (node (node (lf 1302559) (lf 105564055535644) (lf 1302559) (lf 1302559)) (node (lf 21475369022) (lf 6862999526919656341528) (lf 21475369022) (lf 21475369022)) (node (lf 6241820701) (lf 900818887963639860) (lf 6241820701) (lf 6241820701)) (node (lf 9408965512754617893054) (lf 7674728330355460833316) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 22541666230281) (lf 3195187) (lf 129755123646526) (lf 22541666230281)) (node (lf 15637749897) (lf 1135006073083625524) (lf 15637749897) (lf 15637749897)) (node (lf 8560262138234951729288) (lf 102261024309276) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 860201) (lf 14966390792) (lf 860201) (lf 860201))) (node (node (lf 9961376916589078724614) (lf 3514795) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 133603213615283) (lf 918817891967762448) (lf 133603213615283) (lf 133603213615283)) (node (lf 8781650092016033906830) (lf 7527136360068471586846) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 129751499767816) (lf 16040911055) (lf 16040911055))) (node (node (lf 188423) (lf 107214866432016) (lf 188423) (lf 188423)) (node (lf 864792845361676440) (lf 1144019866924613648) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 9076798002143725928598) (lf 7822230229749414133804) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523833403) (lf 130851414065166) (lf 8523833403) (lf 8523833403))) (node (node (lf 12886196376) (lf 139648916504604) (lf 12886196376) (lf 12886196376)) (node (lf 1614019) (lf 7379562404179991855128) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 7379562422871689527354) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326211) (lf 1153022670817132582) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335443) (lf 3457297) (lf 104465013653546) (lf 1335443)) (node (lf 95119098552453) (lf 878307491728326696) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670172895966150788) (lf 756691601501437980) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990851) (lf 9372080998813587701818) (lf 1990851) (lf 1990851))) (node (node (lf 1138699) (lf 3506497) (lf 17181818990) (lf 1138699)) (node (lf 59926403915789) (lf 954870336271843392) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 1144026463994478620) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 140751649833016) (lf 15906726091) (lf 15906726091))) (node (node (lf 1225023080250851336) (lf 3309941) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 101716973740197) (lf 810734797835190288) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223377) (lf 7600833269868454576168) (lf 6510223377) (lf 6510223377)) (node (lf 9224480056519836713138) (lf 91268860657676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268876937) (lf 810731499300347928) (lf 10268876937) (lf 10268876937)) (node (lf 1126002723126591642) (lf 918817891967795224) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778315) (lf 918828888426643500) (lf 778315) (lf 778315)) (node (lf 141304224768245) (lf 127553281785876) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 11074084997) (lf 3473693) (lf 114361155321906) (lf 11074084997)) (node (lf 1384489) (lf 864785690951942188) (lf 1384489) (lf 1384489)) (node (lf 57729259987013) (lf 927833887449874460) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 954868680561950784) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740152582155) (lf 3375437) (lf 24740152582155) (lf 24740152582155)) (node (lf 1564843) (lf 112163273048140) (lf 1564843) (lf 1564843)) (node (lf 130306155323533) (lf 7822176178857304195102) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501005) (lf 2097375) (lf 8389501005) (lf 8389501005))) (node (node (lf 15944596496389) (lf 3473789) (lf 15944596496389) (lf 15944596496389)) (node (lf 4228325415) (lf 1134999473395925008) (lf 4228325415) (lf 4228325415)) (node (lf 1744981) (lf 9297996775047603634216) (lf 1744981) (lf 1744981)) (node (lf 139104664576181) (lf 114358605185036) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10671579283) (lf 1144021517937393688) (lf 10671579283) (lf 10671579283)) (node (lf 12953575583) (lf 756688306724732952) (lf 12953575583) (lf 12953575583)) (node (lf 1728667) (lf 837768493180338228) (lf 1728667) (lf 1728667)) (node (lf 1720444884026638398) (lf 8707664933691781955620) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 10134560903) (lf 3227943) (lf 1153025970560024632) (lf 10134560903)) (node (lf 11342766217) (lf 864790088797028387) (lf 11342766217) (lf 11342766217)) (node (lf 128107132035269) (lf 864790088797028380) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 9371900864724097204300) (lf 16577798375) (lf 16577798375))) (node (node (lf 94567463469188) (lf 3424599) (lf 94567463469188) (lf 94567463469188)) (node (lf 1581225) (lf 1144030866671910996) (lf 1581225) (lf 1581225)) (node (lf 100949364644900102929465414) (lf 7822230222052832739358) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298226494919463764140) (lf 1153011673687425032) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117110136283269) (lf 10938974224) (lf 117110136283269) (lf 117110136283269)) (node (lf 466985) (lf 864793387331960848) (lf 466985) (lf 466985)) (node (lf 1777875) (lf 9298086847040151207976) (lf 1777875) (lf 1777875)) (node (lf 206715971502168) (lf 91268994875406) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 10551960982613777367054) (lf 109964249595932) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575609) (lf 7600869289869380583448) (lf 12953575609) (lf 12953575609)) (node (lf 14832804045) (lf 918833286473154612) (lf 14832804045) (lf 14832804045)) (node (lf 141304291885248) (lf 9002947946860493013028) (lf 141304291885248) (lf 141304291885248)))) (node (node (node (lf 79790579942186610048679940) (lf 3506485) (lf 114362363281476) (lf 79790579942186610048679940)) (node (lf 10994520700901422022666) (lf 1144021519816441908) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 5302231115) (lf 918839882200645660) (lf 5302231115) (lf 5302231115)) (node (lf 128108474212521) (lf 950373879980359692) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10671480971) (lf 3228003) (lf 10671480971) (lf 10671480971)) (node (lf 1089970077883973778) (lf 1134990677302771728) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 5436465229) (lf 9371810767442782191646) (lf 5436465229) (lf 5436465229)) (node (lf 7449976913) (lf 8560145008904202862600) (lf 7449976913) (lf 7449976913))) (node (node (lf 10671546515) (lf 109964249595920) (lf 10671546515) (lf 10671546515)) (node (lf 105565532782744) (lf 109957605818384) (lf 105565532782744) (lf 105565532782744)) (node (lf 729173) (lf 7084387488397454164012) (lf 729173) (lf 729173)) (node (lf 17114833147) (lf 8781587005880947834894) (lf 17114833147) (lf 17114833147))) (node (node (lf 303139) (lf 878300893987373086) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 7822320290746845429784) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 864793389479493690) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 127554489745446) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p39345 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec291ec141039d48ee1d987bca473190411552258ed6489486452378b06146c2fb5235928e25148e351c38ba2470a919d1c302de23e40ed884f9146213a918c849068e22164948884a45f17442c391c3245b063c915c8f1245324a441952278d7e42ea8ebc94723ad489687591c4a4471ddc90d52218f0a1ec290fc897113e251c47b884511ea076c2ce85f8a43b46540ed521b875a48668e091c6a327464c4a251dba3b6211290bc53b0f0e1c7a90ac947108a433a909c5f10f160f243eb52118a6e177c2a7520f8a6e153a906c4090a9546de0ba91b6a41718ec36c520981760742903c5370a95481647b88f4a4071a6c8c2520182560bea8ffd1d10bf147f60b8818ea3f706ec0e751f9a33a20c28c7c1b502de463c0ed50efa1de063a8fbc34d07b502761d183d68137026c003809ca3eb197431d8684a3e71b8c38451f18be203cc68f83c70df21f5a8f7d0471faa3e9c18391ed8342416a8f5c2e7208d47a637886f50c45479e0a191a58a5e46928f2c63d0ea5478e3b88798a3c30b9c81d51df8bce432c4768947108a43228eec5eb23b1476e4a388eca3af17ac8eb51d98bf223b44a391d7928a1ef28eac8f71082073a8e9c2e721d122264518888a3a30f548e7c8f511ee227a8e6c8ed2397251c4a251c98ed6471e2f583ad0f7946be0a491aea38b17ac1db87bca387161c2fc51c1928a251c8dfc89707a946f60de8771237717b40ba82e707620e1c446893b108e076a8dcc93b127146de2f683a7037a076a469c93d11a6151a8dac8ef219546ce3cc91b1a20a432a469c92911a546be2eb91ad8a5e15ec2a391aba21a432a8d4c5eb0ed6464449c893b12921ef28d3c3c70fa146962a388d3125220f40e751a38cba1f3a8d0c7990bf244168828938a33f1c843cc484d91ee21328cec93b1075466e3b1919991ea23dc49651978756433c8cac3d5108a464e4a38896a3231dac3cc518f839e21144a38838842f00e410b518d8bbe10242a6518b86d616340c8485b8106216c49887fe8cd319a43338576a31345e438b80210c4501a6104866900d1461e496883591ee20d28c2c63b0db50ac635080ad05620a5205ac0b50b8d03a632187b081cb039400480e8a2c7083438d91630479460e31d866304c21a0a8bfc20d22fd4606324874c90d31a5c8be460180b207fc30082350bfe180c10a917b22f918060ff885b10ba24c4499885110d20854300917ca2ff04ac1939132a2fb0294141517ba27621428bcc20d06421c5c17f48ad91d622b28bbd14710a145d630586190db545ce25984c70b8d45c62188478a2df04ac8b6c04302c145ae34a86c6a2d310cc01151678146035a8b2c3f10a8210128b1c01306053c6e1068f1aa2c3163c2bb515f8c761a0a8aec63d0d05456e182837880d301a411e47cb80961f2a8acc69b0db1071e0e381c50045455e1dc8396901724cc40551558bc61ec28a9c86b0fda44aa3f3c7e7000945460e2839a8fd31fa4002514f8c8e1b628a6c9211211107e1fb84c5083d452e1f886350a82101a48fc58f0a9d20de26084b10b8d1ff63fe88368f6f1fd448f47af8f5e16cc3db5149830a07ca485c3f7083d219e4338931114923fe10388fe8ff31fe448551479262216a482c207009a1934117485f8cba1a0a3f6c7ed10bd13b68a3869510de10ee30287f9120901961fc806509da199421d51478d2a0a028a2c69d0d3e171a8a1c85d10f324cc43447f18fe221e28a0d13b101144fe1fb804d0c9a106a89ec7cd0fc520b61fb804d0c9a10723fac7f5105944ee498886690ef2174499887689a7177c26444cd89a616c426651398b2611e2407c8eb101d44de4069135924222a2899c717060144c6103804d0c9a08b242ac92110a944be3198035043544b635580b7052923fe32587170602002c11846e18fda23fc30246dd8dba1824370512b8406016411a51299036449e4a38844a24b19143d651238aba212449488dea2431c5c727c3250ea12dee5bd851d0a2244825bdce4f224213fc5bd4e4f8a2e14347254dd39c9e1cc46e95121970a14145bc511f80aa195411a511d816e171a88dc7170c7a1d2a88cc765222f0f6488ac9271252226a45cc6750cee32ea345c91711711a2634586070d1143de2f790f688c702b415480de88ab118c22a8576a2271e3c3c68622a223439c0f7847b8382008a23ac47b0ac611d23e5c3f70a92192420f46a58f961f8a351c6a50d46171a887c5930361443647788d192762342885c1cd11a624a441e51098ba207342fb91079076441649d88eea20711fc2515101892213da466c207041209ea3fdc7fb119943fe1b9815d036143f62f7842f0912148427850fb8f0a43e6143839ca1ef10bc27a50f58f161f4a879c7850f6943c616b839ca1df21144a3882ea1db1ef4875c84d11ee253a874c1bb070d0e6635585c6872f0e642e28396a1cf05fc0df81eea1cb18f434050e386c60f52870c6c921bf1b3c31150dd8a2e436e065811ca19f17b40da90cea1b31b2c3688622a1af0b9c1a350d58ae215940498476a1a70b9c18d50d18b1a0d843b150cf87564322866c7010dfe4242865c5e70af6172c2fc50c982ea076a863c5cd0a2a128a862c5e70a3e161c2fe50c38b9a179c28a90c18b0e17d285fc0ab015e171a78dc12b05fd3b6e0ff82169da73b6c018802b1da53b6e78d80271db5) (ReplayFast.packedGroup 6 0x21a2890c64b224144ce106913291ff0c9447f50f58be243d2880c5ef220108c61038230845f081c117441787ee105a20ec3f708391c7e29d871e826314f4098422b840e08aa116c207045908a61038228847b082411e45538a6e154a2a6c5370a99154629b855089270fec249441987ee106220dc3f7083513c62f784f0852b082c14a44f38bde13ca277c5ef09dd13d62f784f489ef17bc27b47d78be21f5a3e7c5f10f9d1f4e2f887d2860308341804303841a0c0a17fc20d05fd0bee10682fa85fb083417e47d18be21f423eac5f10fa9485e3ab92168563082c158512d841644b2873c5f321cd4c96020809483df17cc0f7532383b2169c270532188fe128298fc1712183161c2f381912456430298ec489099d4c6e3098682a53714dc3a1929aa3471d648d153198dba1afc82a53178bde10bc2bb5267862e0c647e1514d88b615da469c73911a52116422894724cd35fe91d8d7e9153453445453158bba47ea980c73926014c4e0da9224a6232504462c8f71189234e29785dd11a54c3e46b8940a61b02ec0ea530b836a073a984c6e30e094c1e3208684a60b1dac2ee8798a343179c8d053038be605ec0e180eb078a07ba469c7990292234a8d3c5f10f16469a8e1c5e7238546de2c685dd236d4c062ee91a4a5b7161433b92db0bf3179c2fc49398b0a24e247ac8f511ee24b495b52ff8ee2346a97ec76b0bba1cc449cc763124a24ec49c8798a5f724943af52f98b1a1d9297bc5ed02de076a97ac50325994bbe1b4867725dd4bce28c8708a473081c91c52f18266483a88cc3a7243a155c88c52ef87b6226c4948927255d4bb63c187810c454bae2da85c50f6922de49488b6a5d34b441e852e791f247ec421c8a310854b960da90c8a5c70da491152e18eca475c49152358bce1ddc2fc923511d925162f391c311da251c4a2923b8eee48ea8eec5d10eee06ec1da91dd0aae43b296fc7770766474a96ec5e706da163433b91c3252f4a5c47a528fa51e364a96dc8f511ee24b4957528f8b0a17442f3928ea493164492452d98b0a4b5e2e8924c8a8b14bc2a252d58a2a3d5a2a5c54b241a103c36d52d380f60482968d19d11314b3e34d8cb2a59b108c22752cb9192206a963c1b5258d49be2ed926ea5931c2c493892912254b1e33b835f219221144a389230ec94b161038332a58705240e752c19a4a06c2958c33325620cd28d2c14923494afe390854e8fe7001447587f2a57b17440da92338bda48ca924c7472491153e29b85e10a9d48562f6924f242a23b295dc077032143262f683b721914ae61298edea56f0d7c3b152b58a5e04cc2a3483b91de24ec41d81d0a51f4a3c41952b38cf64aba958c04904594abe1af8764a55b467440e529d924e24a494c4ee38bb64a7246bc8f711ad208e45188229dbb3c1476e82451dc523264a388c8832700ec06f418b8326155c0c552ab8b52166c0e752a98622073a953c50b0ba2179c23f92a31036207c4a38917119223cc27085550bed4a96297857f02921cd42eb8546a41b14dc90652a38196140408e518d8a6e4632950c3ad07a9473e2f3924f239e438a48ac91712294a7e6c6929d8196075294dc40f0a954a6644d83da923f14dc2f08747123d4a5e47b892d0ec94a560d981cea5270d5c1ea52518b024942924c5370bc24922948c5e30f654a3e2fc88f511ee24b42c2928d86be4a2e33b8764a513178c3da52878286073a90ec5ed24394a1629b9248a5071d8c931d26312714a062ee8141247a47e68fc818ea4ff0ed4876c5eb21d949a62c69268a4fb16342ee852f02861cbc2a38d1f9a3e1d8a93dc76b24ed46de2978143236d49e60af8157004549de3988d1aa4eb19d42275273837648f2938c5e10f6949be06581cca4db12242e3526b8b8613428cdc58521961cd48cd51d98bce173c3b591d8a4d3063c8c38762a4cf20e40e852658292175c39a91a4a4c724ec4925261908223dc4a0525f8ee249763988798a1db43b40ed51f18be21f6492e51e78b6616d41cd51c58a5e46de3978546a32b122429651938bba163439791e69a4f464c1eb4d258266073a691c5912421348637e87949a3f23444924d1d86c61cd43b14d1b8bce16142e791a091070d1c1c38883111b24ec4464881928e2202378c6f1196534668e589229a2f108c46dc94711b61572659c7570eb2188a61ac3ab232a46da5dac5a92389153e2c8854e9143228c4504b2d929a232e48b88ca906730d468c883319662cb46918175036a17b42c285d10bf223b447789471276211446090c903b20e8c1db83b101d603cc6938d171a3e17c43c591f10df215c427a90f509ee13e43ec847d0912349468e86bf0196129a419c1f1165a348c5da85e70b0a17442fc817106c223bc47a88f1245e24ec47b89290266050c41d88c1125a20cc6908763032214dc39080791a36163c8c685511a3a0ff406590c7a18e169c0e8525d8efe1f4292dc079032149663a385e10f6134666918d1906b630d42f3924f24af23d447b889f07b549562f3924f11ea23dc44f925386b60f52928c143031d48962f683b72449435e1aa90d6a32f0d6c8cb524f8b0a17442fc523b8bd648ea926c5e70eee0ecc8ec524b874a0f528ffc35b075a17ac2c285d123fd49260ae854ea48f1624922c6750ec9490e05d811c8beb160c28c85f4a483198c342523f8f02)) (q (ReplayFast.packedGroup 6 0x3ac8f984f6a7df0d3492253ed8df213da9f4c8df26e94e0e24484f6a61b1934485511b8662446c19c529f8ab61382256c4fd243d11ee6c88c4d251e07f46c9857b0b9617e447788d1254a35bc1b9919d01262d1c0fc817b221e04cc94f8d930af6172c2fc88ef11a207f404992a51ade0dcc9f48b4703f205ec88781330a8a0ff42a3872102b2054c2f9851f233a23b48e588c90b2628f452085e327da14846c793b308f611dc33f867d095a4a5498644ad8bc616ec24584ad0aee1eb465987e2a61b178c2e3853b21c24c34268447b947a2904219847b27054fb60fe80930b2628f4520847308ea10cc218867f00464bb40e09382a7d307f404985931b26172c2bd8d950bf223bc47888d111be4a9439793691ade151c1fe83730266443c2b993e8a7d70ec40de932ca7d311dc9f3c66d0ebd4f9637484e509c6156c9f1c5a703b14f862178528a7bf1b8c3eb53dd8d361b6a9edd19d03994f6691591b2a7af01e49bd53d58ae213da9e9c0cb27594f464789229266f05c499b538b80f24e2a9e7c04708354f3638e8f1aa797137c59687baa79302a407153c787fa04cc2a641918b161c842a983fd08a2064422653c58b8213429e1c0bb09a14f0607581eea77f230c41f53bd8ed64eba7acc6bf1eb14eee1e593b98f161f427acc0cb1eb14ede465884aa76b4bb42e353b38ed21dfc9d78d96a56b1c8495a53b186ce1d8a9d7c6e90f754eb62ed919d118207349d5c5a709454ea602180dea74f137c9d2c5a50f754e8e148839ca74342fc07150c9a24e472c5dacbb5219115762ae868b089d4e7e1b38735028a49a29cec721241d4e6e2c6836725f94e663b587baa72f0e542e3539580f2162c33a9187a6f6461c9c25393838607ba7a9c6bf1ea54e4600c8160a71f18f487286130e954e369bd918721a106462ad875d03214e2e33a938a812f004404b538b88a2113c1fe855b031a1d7c0999322a71315043af53878d5e1c1a978c7770f791a8e39092f089d71a8c2758492a70b0d843b253838be615cc2108569085e171c6c7847d09be138437480eb26e2365a9c0c77f0fc54dfe1ff9368a6fb1234265537b82e20d840c85379884613829bbc04108314dd639793738cea1d7a6bfc3cb078a35fc6cb5371879607ba9b7c6430db14db624585c6a6d705bc0da81d8a6d3172c39790cb221a150a9b3c5d10bf206d4476912703b14d968e587baa6c7234447785f891ab230c46a53619102435a9afc54511a24d7647785f68ff7137c38287fb12314d6e1b0818ea6b3108c93a417f82fe008a9abc3a326ab1dac3de53538b8613da9a8d2ab0f314d3e35f8706a69b1d1c2a9534b8c92106a3aac48909dd1d3e3aa860b0e9d4d2668f8546a68f11fc27053458b4e13829a1c62d1db54d062e5872f267f17dc8868546a67b05fc098533b8d5e1eba99cc7f311c54cde1b09250a66b110446d53338c7e106a998c58f241d4be646f92f8a65f17748f153238e42154a98fc7e710494a8639790d0a49f01343268230a47b46642fe523791e217f2917c8df24891f3e3bf87cea43f11fc26f490da33a24328d9c5d1265546b625085a50f354696025841aa31f12b42e351898c7e105a8bec133242144be1ae931ea23f1c843ca5111807a01042a6406380c615da884c7210266154287fc4a109be232445f49478bd24c8a2a5c5370a9513b610184ec9273173c49c493b8bae469249ac5cf236524ce2f3922e9263179c90f49298bda463a493c5f3222124862f391089237172c8d6491786b64a82487c585249924362ee923c920708348c44901869e434a47ec5e7246d085e31c821691f7179c92748f7840245f2475c24b223d23a60ff912e9147164487f41dd8bda07722fec5e70bf90bce10282f2846b080411a428384060a0a13fc20304fd0a061018280850b080c142440387e2100a202c3f10809101e1f88406842b07fc10a421b83fe086a270c5e909c1151e29785468a8714bc2a145fb8bce17ea3dec5eb0f7907862f681e083b317b40ec41df8bda077a3ddc5eb0f751f062f587c089cf17a427344e58bd2139226fc5e909bd138e2f484e2843307fc10c421383fe084a449c8a31125219645188648b5723dc2d548bb91ee22ea410c8f71041210647b88408fd724843f54829924220a2401c9211005238649988e08fd324cc3f448a79266229a413c933104d214e49988529187245c4614873922e21ca40fc917103d22f649488bc91bf24a4493487d925221f246ec93b11b9230649d88c090f724ec43d4871927621c2388c9470e2122564a388de9117251c44547f7912a1fda473c895121d22be44a88ae890f23ac24348b391d622ca40cc8eb1031201647588049057243441548e592622392216c93108591f9e49887e6902724c4409477d926a1df2388c91b0e211816480860491cb23ec30248e392061812470c8fd0c0916ae47485aa91bf23942d548dd91ce16aa2aec8e10ab922f646f855c9177238c2ae48b591ba1572243c8bd090d22c645d8486885b22c421648b3916610b23fbc8b5085900163fb80048fdf1fbc00247eb8fd6001293fc777037a49fa2fac5e70be94cb60ba81db8bda076a995c5870bef179c2fb532986421c5c993c12d05fd48362c785df24191efe2f587bea537178494d51a38be2468a900c20d2401458e3339162a29700dc8a548698406) (q (ReplayFast.packedGroup 6 0x527e3df949da39a17daa4dc57f0b1a304aa4cc6610cbe15daa4bc5cb0a8d52562bd85810afa3002a49c7812923192c3a8548f8dee13caa28c63d28a152368509047061e3f52a45c647057208c2a44c17121ad521e91690c2a90b0ffc2a254838e6a2d6aa40c76328ff46642fb54698b1a51a213fc0a504fd51f62ce859b21d951ee1dc90f8851f0a3c311488991122542a3cc17124d151de46b887ea8eb1cd43988c14a8e7346491d5283a506497a0a7c14f124a51c6397857f0ec5053e8dc872f265d030e0a780c30fe551be0dd85dd03a151b628f85faa8d717442c28d92a61717449854931875605d449883d4a8d3173c3989417a82e17e2422c84525c9519e0a08932a87b0504a1e546583764992a31d10d254905ae8ce91b482cb05ac0058164a8c314540658920a8bf050c499545d821643f2a2dc171126551162eb9445219551663978798a8474cbc9ffd1b9108d4cee390933aa517508c200928b27fd51560a09454a7ff4ffc6d485d10bf223c446f8bcf270a515e33b940ca8ab0d4c4994005915e00129cfc04501bd4a2e9ff942308024e7c5e890cb11de2344952928b06be5032058c0b100454a2e20090cb11e2237c5e2928b28a54e7e20093d102e24cdc9cf8361106a35e449693850cee20cc1b7945387da416a458c6e111614a2e1a6836f25154f469e890caa8a318ec3d7544f887601bc002544d914a100aa25c8e5114951260eb81f4a29f1a848a75447a62a441c8e1544591de4674985544386ce466aa20c515225d50fe914818ca87b0d4c0c752bb86da4aeaa1dd0c911d950e61fd85c6a86f1cbc68d5435a84e17e2a19c5cb0bed50c68ed90caa1d743ac3df542f89121342a16d12727d550ae2ba81eea853432ca13c3b1037a5096476912726594a2e9458832a847508c62b4bb5910e2214426894b1769508e2008b9518aa2c1c28f85cb225e5032a10c0450461507e33e867f0c4550763fb8004a837505c86554198c861d42a0bd19921a1505603b836d2181504e47188ad080550463c5839aa81f1dac3ca875f0dfa1eeaa06c2df10654f8e07993e309c5502e149839ca81303cc08c540781e60762a02d1b90baa1e62a01d0cb11e2237c9505401845a198c003823ca7ff4ffc5e785871b514ffe2c0857b17a14ff69468832a25f01dc89753fb8436216645788588de71bcc3778622a7f3191420d53f7836a076a9fac1491f4d4fc60ba927e91ab174c88188d50a854fa69f48542a7df1dc444a53e991a24bea9f3c73902923e9245dc8bb12594dce2c49372a53f4a7c0ec4f339e660c5478e53df8c261d32917c17503b1224e1c388931285123624684d09b2b4c2c6c9d1070bf1363690285f89b171c543a64d7f8152037a626c8df0ec52d1e3c587d6948315c423c4a3d8cc24392200cd9303fa4f7c0d08195033e10040ad8d95249229043a182310e4231342e885850bf223c446f88ed23960b8c0fc93e7147929066c98d95080217840fe93df026631342e885850bf223bc2c892071482363428983fd27a62d1a6b7c42f09dd29060fe84011b2a31346c985d10b0a17e447892491ade48346c58355245d28f651e8a4104f635fc11b82c7124d4f7e0fe84011b2a17842c88d93241e1c842c293df1b16146433a9237947e48da9efcd931b2a10042c285e103fa16449078721249235bc8c68d8d0a2617342fb88f126a3237c858c3550ec51d9e33b83650ecd36560fe84011b263654858813302ba31346b785cf0b0a1cc42fc88ef252b46748dc9350a1631f946c98d950b9e07f420085910b0a17e447888df252a362c28c86752766363436e86bf0a5a42c29d9d21127131c843af5295989a364c6ca85cf0b0a17e447791b9118207f42008591231a363428986bf252a1c843ce53638b4a129a94ac1fd0b2246346c6855107fa12a40658b46a51f25048c4d2050bf5429623f88949f5b108c90f4f4d8b9615ec28783ff26bd365e9b185469b2307bc07fc0ff020a008a6c7c8f1147f237c3af46938d26225251dc67b0ebd241e11b806a8f5b1abc385447b8d5e1342200cd9308f6362c28c8d910b9615ec0fe85f711da23bc8e5919d189a1eb40ca81f91e9a364c6c8847b1b161eb409993e903f2172c28c857b0bee23bc46885470e4a1cbc33a854507fe1004479891511da472c478852f0a56363c38486e91b2e4ecc2118d8d11be14642f38a3f147a28ec52086e30dce1b944728d7f120e1f5c3639245117a1d643ab834121c242927a6c1331afe042c94a81ee8f5b31349478d9308f6362c28c8d910af6172c2fb88f1116e23b48e581fd147a29043d6806d0332023404381f90cea113c21193f08f5b31346c9847b1b1614646c88b470cea1eb46c6852d01ca0ffc0658f5123123d323d6c1fd1b26364423d8d8b27d207e40bd857b0a32172c2fb88f111be4fbc0d8855f27e619d4479891511da472c2f18fad09124e246cb87e30ebe1c843d687690b8a1ef41d19309821607ba3d6c5f30b8e1eb40f286af261213da9c4c5f30efe171c0f293ec9f5b07f46c98d9108f6362c9f481f902f615ec28c85cb0bee23c446f93ef0362159433a88b711da472c2958d8f08464ecc22593df0fc64e247d653df91e6245447691cb0e1235fc9ef53f38ac615cc0d853f19b1e042c6bf8926a7d3364c6ca847b1b1614646c8857b0b9617dc9f488f0a3e7) (ReplayFast.packedGroup 6 0x1614a7285fc94872454479496b80361bc48f8877f0fb200843e986e30eae25ac17f92591496272c2bf85d729ce293a4b5d4190fb2411a00dd4190fb21dfc1068207041625ac522801b2ac6290a4cdc5e10bc6242a00dc00d0036038c4cd84c50f65291614b91f10eb21f64170935d21bd290e16f941923e21d643ec935d106619dc824499b801a006c2f180e692d747c43ac87d912d60b7c9ae496b841a5064a7782e12082082c103800d00360834a0c87d91336038cab1896b148a27240658f2e933753bc1058207041a50648f885710aca1dfc3ec85e30f621c84a9a95630cea290c23b90d5149a01b44cd8585271954d6006801b01bd53be1058207001a006c106941921be0a5c06f9562a1bf50641068207224a437c7dd512585ba20ca86fd049041208341228ff0a09308348204fbf8ae215947df4ff38c8a19243d74fbf8a5211c27dec6771aa13d2e28794ee9e47192c19587508de30b743784b7b9e460cfc7a546f18fb21dfc3788b7b0bc61b3c3d94b7baab21bc486f8fbf0fb21dfc8f8856528a250642b887d31f7a19243258b7a9f7b1f643bf91f10aca5144a0c85710fa61ebc323864516f71be416f8529106611c45bd8ff3209209147de4fbfaa6a1bc48f88757224a3efca7c82fca24b1f643bf91f10eae1d143d887af29f2191ca8183e70671437e37891f10eb21d5c3ec877f0fa60a5c89290df01ca5582ab1cfbb20320a6479555618fb2449432395352a6354c47ea555f9f960a6479f555d8672540e0958302a24b0a5ca0c87d90efe1f4c3d987af0e8a192c89282c329f2540c43f46f1a3e21f643bf86f0a59f55749678f2705363c62967c29d259d55767a18fcf0532409aaadc29d211555663ec877f05921f4aaabc0090032058aaaac0070026058aaa9c5850a265202aa8c01d001e039aa9ec20b0d4e54f414a554f968a312c0658d82aa9b19d4559554b897e14a2aa4c19f0129551e01f95458c8e08b2aa1d5410a32144c557554195661414564553f950e4fac507553d803a32ca99fc57b267d54ee1c2902caa7341d41c29024aa6f208c47c55358fb21dfc16187d2aa67032c09055319e920a64816547f86863eba638cc71019e03245b154198fb20f9c82d833b20f94d76a28868298e32c2c0668c70a59f0a7c7dc5297808a08a27dfd1f10aca1f643bf87d328321ecc7df92cea3ab0e1479d5125a3e215ac2b2877f0fb217c407285e32a5e506280dd0bf27513efe2f08743224a481a7dbd19d26b93cb6a3f87649e4b161433b92970bf13c5e134822890ff21fc78b829b05323cb278bcfbf053a3c5a43fd01b1f6e0a7c792431b8636475443f51f98b0a47e2a97d0bf2862037a115c647045554b6021816883ab00340078cb28397072c2ce81d4aa57197c3ad55298a3e144c57b55278b9e54962c285f8aa4704cca5155218ace481aa8fc5cd0bed54762e685130bed546e083810100455466023951781520382863c8ef118246742e890c6aa2b161c28d80790bfa48ac9bd5513809201342a65511a47a36daa3ec1750b0a0edca3e950fa87617e2a83c8df2452541a91ec5850a3248f4922518d8b1e48348c68721026651e2338c201040a0d22038c67100e154362d084deaa17173c2fb53db908e032c2ed93da831f16340c755078b1a541c868550991be491aa83c6a3031d0a8e06486c105455416321874ca9f7481ca7d920eaa070bf438e871b0fa154060e181f4a9ff1d34324854ca9fb483c903812b29f7012c0b054f98b6616d41ce50eb876e43ac9724d198ed61d8c68c87baa9ef37cc9f88dbea9eb14aca5185288923124401154f389ea13cc2b994f18b8607baa51c58f2319522e3088680a863010c023854ca79b0e749e68396a7b332cc3ea5251808a522a471d3d924a122ce3e886f18de21f4a3fac51b29451ade3ca80cd26c512062d0847f0902236c4718057116514d625384a90902512c20240c38b0e17e2038c50f0b9e161c2f390c1031e00a42208071088e236c2d085350946128435b88e30fea030a0edc175036a0edca1881daa9df0ffc2e5910311824d72a76c5c1099153ae1dd81c3073553a62b3857308ed466686891992385539e2fb94e591e6245438354e38c9211daa70c00b05fd5076329941ca9bf0b5c0f754dd8e72246a6cbc5cb1b2d216642c8402a67b06fc99e54db8ec6498c3ce54d98bae39b2a33c16f28cd437e34d90dea9af178c36a87b2a9ab1b5426851f982e247e2869d2a50292434aa69c8ef238547e60a085d123f249caa68c4e90a51533e01d80e0a99b11fc27154b58e4249a2932c57f24c952c6a5894b527d5532e1438396a9931e141cd54c78b821f4aa62c6e90f7d530e0e282fea83347c43bf87570f6250643d954c18e3a0bfa0bfc18102fd43be0a18581036a43baa5fc1490bae1cd49a452dfa5be22344a4923aa97b48ec60b53498afe4d22a5dc77f0f6122ee45d87649a2f17a468b4d1f8e5e347a2aec5e908461572a5bc6bf296d52e606585db03a152de3b8879aa7af16349eb4d1f9a3e150aa58c175296152d64268886a9671cc497f54b18762435aa57c5cf250516ae2d58940a95b215440654778d8a1e6a869d47721a5412e5bd852b20954a0e3989282a9571cc43978deaa9530124a53c64b0461526e2c2949aa1df05bc87792f6a94b012c48554a380f24302a50c59b0bf1)))) (q (q (ReplayFast.packedGroup 6 0x58fe1de93b8ac7b1b1406684a6a90f05c4a43563b8b0a17e447888df276158e61b09478a7c311dc9f08474ac6f076407584f6a94b1914a52563584be57f60308098892f46e446885d90afe1cbc2a184972bf958ce37c87d70b8258c627984f7085e14b288ec5f10f1644741ce562f80f20642b16c6c50f2d125e24b87948d6f46e446085d90d8a1ada228c67b08a158ae10383308a971ed42c7854aac53088c19c40c38b9a030ab13c6af0e421ed2b12d2630ec1588e0b7927e99e70eb41d28cf2a23306f488c43a7837a0e9c90e56218f364d8e2cd9362a3af0ebc1ec921d112e16a48eb561f8e621afc3cb561d918a2462b0dd2630f295866b0c87310e5e372ab0ccdcf0e6a3902b0bd077204e0e14821561587f214e42bb56138d861c1ab08d15f0c765692b07c2f52c1b05e4098560b82fa01aa483c433120d58267cc90710a8241eab03c43300d5581631f890aac07017401d8098a34f1f948d356018a2e144c27f8b8aabff25244468386abfb14bc2e988dc93cf279c4f480228c0b1fc430251a98e6246a29f7c1bd27dd57ee19c83310e2e0c0a50aca15142e008aafcc7772bef1ba49e555f58eae0bfaae7c6e909fe1c1a2f5c5eb2396236c2d187bca90b174ca42554f8ba2543a638cc712a9d52de2ec94b6a37706f48dd54bb8fb252eaa1ec17128794dfe2c1937ea48b160c92251878b1a461a49ac7391269566635095ceaa930824acc553d807a552299fc5cb267d4e1618b953ca6d315ec9b4537b8b1a4e12388c58d26f514ce2998710890f0fd424347f787e61fda216c3f308591e76324879cabe719748af4f17807e3c5a10bc1ff042d4d7e2bd85cb26bd52a619794a8a537163c94d55f18eee0ea43de55ef8f0a4962af6c2f7242d57ae2bf95e6a88b0524a22449189ea13cc21b8490abd317d428c88f322c3245438545038a6e4582275c5030846137a059c5c7016613aa87fc47f21fd5566aac8338aba7145425495d32865579e98085a911a557960e185f30f0a178c2e355e388fe4ed2af0c3c10035577e82a909b062a3f3a85cc6150c1a1a0a7d9c6bf0d82291a782c72f21713b767828edd049609447d955dd87ee187c30685910a9a481c0ae874cabb728c4aecc0932bad404e134822c9fcb17143d94f059e0a404c1218fe4aaa71734aa955d787ee0fe42c98476aabf557c811438f871e171aaeac7850f65143eaea84fd0a1e2ac2aeacab90a062abaae9c8c311e54ac613592b0aba309acada4f8b828a3e2aae7c2ab0db557365628ab707fe2b7aae5c36b031d4d3e28b934eab9303240658cca8f3b152420e47978f2e166c3ce53418b0a4d02917c0f3245d571e4769127245d571621e852aab8750ec2fd55c18b3616a4919558d8b1a51cc9c2557b8672190caacc3310e2e1d2a752c3b90561107e0238645083d3a865568aa528fa281274bce431c7e51f467c4e919d220f84aac4e919d4a5564abd8e91057a0fb474b4e9187ce0fb4750833f1d21552e2f7954aaaf756342dc85b7074609f41ce957aab7f0c8c1cd55bd857a19aaaddc6ad0c4523ae10088eaab7345dc10c55b7ab560e6aaa2c0452a8956d632095b3808a08b2ad8c70f05e520a6414886aa5ef06f497b4f4b8b123d2aad7c64104e256b601f822cab230994ac855ab857e0e7aad4c857100a01faad3c80510ad569630886daab4709dc17155a18b7216dc87c559f88da0262aced14110d1566e5818b1b28fa2c5aaccc6150476008aacbc663047956563318682ab271f8c3d8557f8376464aabdc5f10be655fcabbd57b2aee33fa474c85511d1564633180610479563e34a8282ab1b0fb475f558b807a0262ac4d47d183d561e087805300fd561621e8522ab0745dcab655818b063892abfc3ad0be217cc1d283ab19e555f6a5680d0aaf70edc1d98ce6aaf30154ab555778762380aabac0a5050555ce2f887e2aae31a5c141556f8be21f6aab6c0592ad7196411a46cd8d9a188aab4c0590caa08d2ab3c1b50ba20732ab2c5fb0bfa16642aa84e0a86715eca195561907617eaaacc5f303f145ee8bd8282aa7b0c4c7e955178666152419854ef8066100c89b80d2a9cf00ac76d54e580623b6aa0cc461227d502604188af100d4ed6211850309c12aee55e8abb00454e3638b82fea3e300eca8b4e4b8a26142428c8e4aa1bf178c9da504b88ce18fc020841ca0931404a044f2f8b06140c2fb4a458b0617f251fc5890cea28fa481c5090dd21eec4a6894f1196481426f85550bed21fe2e891d10bf11bc6020863f08ce106a073c67513bd006e8f887570fb2240c00d86f10efe1ecc2f194190fa60b7c16e85c9001e008400e860d01ce08b416194f9060621fc41992db149d240e00d86f10c36183448185e30db60b8448185e300361bc4306861b0db647c42da83f7004250643ac87570fb21dfc3e9915f0df243ec1818fbf2095240e481801b0de2186c30682dd0db5240e3bf87d90be2006c37883fb23e215ac2e3860d28321f4c36a89032a7a0e4c82349038daa006c378800f0c1a240c4b5c2df0459240e36a801b0de21abc007801d01be1dfc3ec85f100361bc41fd91f10ad6171c3d883f70c36008430694190eb21d5c2ba85650fa6132c27c896b2ac6240c17f8303064e070c3719501036201b452286e3142627c44c481750192048440d912711924f8c37c8ac8948b) (q (ReplayFast.packedGroup 6 0x5ea65ba924916e15e9e044910e89e7122427957a58daa1ed2bd1c735216122ae882879a905720ac45557a18b96150abcfc53d0a760c0ab74c4892dd213dabcec7712f371b043cd5799846e582abcbc093221d5e5603681b0af27163c238526d8bde49b2bc8c50b01e64a7e46491270b52169494f578f882a1532bc6c6e308424e0a9f2c0f327c95e2e2448af8a96b528c906813329695e0e2b8806aa7c75e0c28593e2af134834601578581e65e12bc3c36d1e4914d635f84a507e214d29c3c4890a425dec26786e3270d5e169f197838ab61392bc0c6c10e153486690875eaeff1be4bbd577d80f6113abbdc4890a4235babbcc47f2eef03cc94f57758cee59e2780cf011fb2090c80457738cea57a26c9c5d11b26559abb8c5091c455dbe1aa9508a8c7518c865576d8e4242c2bb5d4990d0536562e88d94aed31614aa753a3838e4e8c01157678dd23202bb2c7650ebe0c5c0e757638ba24b6abb0c00d003e0582bafc133123d5d764979246aeb7237cb5653318e424cc2bacd20f0aa6163c89f568988524ce2466d68911995d5e322890aaeab5d545dd836517b15d561b3836d1a555d4e3058300aea31c848c5574fa4325cdc1ea574d809205a2ba5c3ff157d1e76025879cae9314642fe52f38cea4bcaba3c13323f55d162a6934b241d5d0e2118a4511da23242564d8d9b1a227ab85d70b07a95d0687087b4ae7f0d8c1b4836b176d5cf644c83daac1f054cb07570b8b0a5c2ab9dc59302b65baab85c897113e472c902970aae7306d40e85737913246749555735828e4ce2b99c6770e115cc6106820b072d4cc62f09330a4e31d1c93854058ee25012b97c13326295cb646f85890ebd5caeb6789252372587ab94c35f18755c9e099930aae4b1cc485857238086058a467c8cf109e0762b90c6450db122ee2c6836111754efeb909709277e4d8ab90c5dd0d8a5c24930879aae3f1c842a853218a264c82919c3b124655c76b8b892cae371b0484d571992825c5e9029526ae2b1cbc97f52338b9e48cab89d37b0e461cb403852b38b124aca1ebc3d72e234b440e851d786b6475ab87c02b04315c3669395f0ae1752843de560f838a583a48ec8e512395c262ed80cf03a144a689481dcae0f1754b82c72f23c55c0e2c296e32e0323e4450835b07560f62b7fc3c72da95bf63a484130aa55bee316821aadf3228448b56f78afe5bd6397918aade7127c5cf56f181920742249d0bf09255bbe3608796addb50c407056eb88224444a189513009d588635f85dd0196145c0e888c3907e210c46189432c413eb627d8faca38b17548e256e98ad2171a61ac35b18695b9e24582930d59362e3a785c10b66362c209864309915b963b48d1aadc7173c2fc56e18b9e52062c29480adbf09d434456dd8aae1d8ab6dc5850b9a50d28c0c54d2302483ab6cc35b07b546b62ec91acadaf49840e84c4d8aae3132032c0650aed24ee2bf873512755b5614394f8927706d449d534789fa4d1ab69c58506b624c2b68ca3f12795b3e1b296b49f7b19d47de56cd8cee19d46a156c987fe5b229f4c5d307fe19d49f456af88fe5abab65c3732ce55b262bf85d30a8559b60be966cad8f05b488756bdad7a52ac6f856c59cde49246f956c3852e4e82a71c59301260dcc10e93f32ab20ce488d94e2a23319dc1b49118a7d316249f456c1a2d211dab5fc5d928ed5af618294ab0e6a39b2b5dc7450e7e188a8d1d1a30d015ae63f6880cad6f0d8c91148c78a2e033446396a2a3af05d48eb56b58cee1d8288bd1170ec544763c5911d073a5ace3558492ad63140488153ffa7fe4faab57c50109c15ab633a937aa2d30fe48b456ab96761cbc59f56838e625a0a463c11d1046231ab54c81b02395a9e13a8380ad4b202c40056a38a2e0334b50c6c3094d44a6894811cad3f0b6c200569d8ab22372b4dc3fd09415a663b587711c05462e1ad876290ef18ec34042f386d6237c914888526f64344ae5918b068e0d2c387812505e5216e475805510b50bce179887711d55a5e3a2873f23d15a563a1920ead271d0c36887b4a43f11fc46488950ab2487ab48c0450cb54f7e30393dead1f3f0c81a830d1f25224e44991e2ad1b183430f874cad1719a411e475b8c2a187c3ad9614ad13183c30b8680ad0f183430a8680ad0b526434056838e5e37bab40c60f0c2e1a0ab3fc2692cbd2bee5de807b15f54c36026930ca6bb468c9ae567d8c121844341567b809208bab3cc6c30e152ed65da83b7068d59de1108338aceb11b4344564f8092593ab39c21d06715576aae8332ace304ac180566f8c1e187436d566d8866140a254c6a1052912962528599095159ae1d883b71c39591e3ec9646acd319d4857566780ee19dc8c35161a2c224fa999c45f266547162bf91c4accb18ec8af86110dad1c5638a8790acc703cc2705657acae5412b30c05d0129597e32582b32b65597615a86dcacb70aa4b2645618ac2171ab2cc6430c8a154ab2bc60b0c321b5a9f7c5ed27dd59562bf85891ca5594e8de8d3caca310cc23c522b89fa547a061c17501860d84915818eac9f191c11853cd850e4f32b26c0ad01c50a36146839c8cb7192c1174605868e0d2c179865b0c09592e1b088df110a43441a3872105ca0cd2b24c43709ed591e3bf87b2ac8b17bc2178502ac870ef487a5641a20a478a1dac3b525e1) (ReplayFast.packedGroup 6 0x4d72933d2671f250c2ec46830b062a3eeac46cfc3061e40d2c45d38524cf499c82c588984d648e2c43c3bd00356216044808f051b008c0e3828ca587175c96158838bc61b548795881835a066c2bb587d834a00f41399660a15718cc14f94e49faf42ac7ed86311fad42ae31c863321552e36374876b269e4d944884b718b0e476259dc74f21412c565b88b3b162a5d8c5c64b71b0fa0b7c5b8587f82fa241abcdc5dd2f35547e06786c51e854416882951eabff1ddc1d982e72bfe48eaa1ac5d1286943a63b890e8adf35be447c587d86b62e34c3e858524ae17e2c3cc1c330f161f65c685d1162961ee2c291d8a4370d6c90d536da6da188ac3cc3c521f561de4979875914261cab8bd71730e70d6c92558718b9e161c6c6984cae2f5c5c44f48938ee2224ac37c4df0e0d61b6bbb88eca46b161491a535b82e24d6ac35d09d1faa5d1614d902ca85750ac3eb5659a40a23ea888d1112e8956ee06d80dd0045504e1f89412a2a7454c47b4d51acb2154c90784c50b1e4f3a5bec5390a7616ec2de95ba95f72bec6a8807d00ee2df257dcafb17fd55d634a9574a6531a2431e932906421c5c34194990b1e1d42c34c2970db501a6262959880cf159c034823d00ce15dac33c3b929956196233925aab07560c10c586383520dfa7e9c011001202627c6cf8d1f023f4c1888fba9f1b618c7c6830f1f49618e18c830d2089618600880090129617e13c81a906fe09e432f83c12a56182c341585d806e3e5ac2dd85b006a00e47cd585b9f0200dc7e4446f8076118a0d7c1af08de026a0a6c125029961662348688b0af18dc18c80350431569e01695a701056156052886901f2206443658538c5a0862c28c2410431218e431886f000708d40018282b09f17140f7584d86b2492a8fec35923f9496e31f86868b17162c92d584b8b2645a4011808908e55de61e1801aa2d7232489381b52ef140e614d916a8f6f04942a0870f029a1edc39d4f97829a20ac2034f919f220c4c18690389f233e5c1838f9080af015c04258499faa3e9c1869046b08f3bf42239086b08b10c423b5843864e3c6ac20c03910a6229c10b86c3080560fe31e874cb07b123c27b583b91da60e63749776b06f4a3466155c78ba206d4ae3583599861afc65e55c7ab8e17eac18ca1713fe0d54c1855a7ab4e085ac19c5db0bba3982796c5851e5960c62c285cf1e59559e2e89567305f467447785faae571cc4b95582d91be4a32b70c7312dc160ae2c29366b05314540669827919e6096a9b811ca9bf0f240e193b921ea15d4a6f5823a20e4c526c7c5850cea363c2fa5689884e5a22c10c03f303f19041174f4b819a3d2ac0ec71705f907860de8175076207827dbc5d901963edca37567b865e59eac0dc053004e043c04158198c5623acc0bc403302b229c42e581384e660460d48094b01f142cbf548d9a54a052446c884303956036059942a889f155c2ad844ea1e3070c3c590f12425602e2c5855b030e113a942c59125095bae2c796eaa323210c4a191908d531aa414a5809a08a3f4c1839058afbf16142fe57779192472c27154ff8b22177ca7f9210a70f432c882932ea63f0cac32d52cb814203520a5d31f0295429646491272eed2cb687e80eb270d233e2e685150bf5137e4888919119248142fd85fd0b32155426f47c18bd2173485244e7a5964a8a271d3a509c50bce47691cb2be223c40b883ad05e5077e28597ef11da5f7c46741dd83be07742ad85a70b52139c59687c083b303cc0da81d91096207c95153df8c7a4f7c3435807888e100ac02d7b10a3a389ac01c3ad1a4f349c8e45801a4ae51b2a57c585295d5ffe0b79454a3b74fac8ed9526affb0e8c8ef57fb8ba217e2bfcc1c724d95fde09997f583120642b1bc16d0ae658dabf9c1092c915fc63748e02afdf23248939784afdb232c2aa84e4919f17ec2fe8599119d5fae2e785faa76f142c9a288ed276d5fa647791b92fcf173cbce57a187ce0dea483c08b120d33ce1d58cf2a92f15eca4b56558af65e82a42c5852ca9167e2be94848903167c24053b38b124ecaa83c3612a0d5f962868708a3e7044c8f9552f8a6e54ba51dc58914754ec62c693b0a31b0d848c65721ae42132abf1d3d50fa95f8624586acac83173cb2096e28ea71c5c3a957db8b9e22aa1dad1cb07694e1e08e80bb270d598e0ba90eca76f03cc28597db0bfa16742cc855503ba4edcb3148cf8aae233abefc59d0bf5233e07988cf09c55f7637c97d8a7c703cc28597db0bf60e8c47687d7224e232437193e2948b146c52257db8a1617ec9a288ec8def1bdc27b522da45a17f2becc3c7168d5f5e2c78476afab1dac1a7921aafa7476c2fd4d51967601e46a857d18c861d4abe7c3e707da3f12be6c3fb07ee1342be5c53d0a760bfa498c58706b224c2be4d0fd059e5deab24c4892c915dc628c9770ac530dbcb1455c18b0e05bc1db950f2b8216748765189a312253a9a2c8c9224e03cc0ef81dd0ab64d12be3c0932f7d5f161b0835517b15e5e1b99796ad8f0dcc04996c6af8715c427a57c18a264d8abdfc59329d206c2bdec5cf24bd5eee39797b4af7303ac9da57b786d648f2a1cc53928715ed61b496b4af67147c2fe57b18a32147c5b557af89a21334244852aaf5b183430f8750af5714ec3a8494781e6142c4a347678ece34dab15c20d2c55))) (q (ReplayFast.packedGroup 6 0x113e03c86750a3a491c495892d0d1620d422745a18282175c896448391125222037c17126f64cd4388406580ca2f4c6d785870bce2d340b88a5514a20d84a8a8d9b123a36ac8c6858f1b4217348618515290e23b44778f2d2182520409988c100ea01bc390855107fa3164065980b026a128c2d08483283a236a48ec06517a636bc1b0817128be316239dc91d0e7501960328cd11b12369e0f884009b130d6c9254d7bb0ea23e2529c6af2785019662c81b500ca36bc5a690cb11da449c0ba92e527d6433c8ef94071b66362420083a31b4e1be41f690f480cb36bc5a680651b42233c477919d14a652e462c4a539af633440da8c5880cb35ec6688dab00ca366c62c81b51b5e1744a51815502b604cc2ef8409169a295c52999170bf6559c47680bb224e4df4290922f1b4d645e5a6851f1b5d35ee0f88d7ab21364244674d7b880236bc5a68dab18b21744c8b99211af6612e1a79800a6fb4df4c2551078196233c88381cab24336bc5a68c5902f601946cd815d2946443c6d0806d0a2a233ca9b9532b22f0d34200924b9b5e2d3462c85d1300101965a68daf148a23e445088f111be23bc4608daf0b0616445a68c59324233440bd9917106607c42008065069a0dcc9258d7b1b12438c8c583a30e424e4c0d0810b0aa248446d383fd30163682032d92119a2645c41981f1080205ec47c88a10b2264940d8808d010e01946bd88f911420d6c0bd8a5714a6492c1ea8d890746583c3934065880205ec6d78b4d0a3610f452b8a53069e438c925905107460eb46c489271b6662bc085829300ca1492c92c40111f222840ae8d7b069e0f6ac91c15d0aa1648662c81d703f223b489381b5169a05d497293eb280e36cc6c48da70df2647e1f696429b2b04cc6ca591d86b61d92c8dd2db2819646696d8832b22f23c446f92b2b2236444abc569da3965312824c50120914f2e3b584ff08fe4ef4374969d279557e637495f90f7516ae2d594b6b22b24dca5b55f9abf25a76b4e8948ae1b0ea4b8641dd8dd2138c07981dcb22745dc4755911a2ee539ac87c36b24f964360ba88bca94f544ca53590b8cea3322c84d107297163fe97298ff108d0e661cc83a0b0871c5cc2150d58b661ab23e5c57521aa024c3e5910eb20f2d2c03c8eeaa3f30d4c8fc52b1a5620cca8aac78122aa45d2c82c73521a70d5486959038eae0bf2c03c02d300d6406bcb8d98b1ff4674a5c52bb807a059a0d3c58702e24aea0cbc1a7032e15dac7ec84d27d563ee00e8021039250e2c7cc1b5260163de3098686a3c30e948f05281836a05bc94058f580b244ac07b881910c163ce22f8fb0a66712e499958f1831200a404258ef897203927cbc203014a014c3f347b78a8218c409287b70d8a3e5ac76c591240d63ae01d8d7eb1d3201c1b08084b1cf111c01686c33031459601b91648b17452c01b85410b15067602f819d012949061309240b1cb10f425c93ceab630494ad858e3915e201c04247cf859a1f3a809c03f20254fe602093f8b1c30cac133822ab1bf09acb0858dd8ffe451c4754af795ee03340678ae895ef2bdc0648b9e9cc70a5c36e482b852e03922c5c82b02a1113e227858a993f327c73198db91f623e445096d88e4f03fc49342eb8e4e0bac299519f8ed2467ac6cc35b2e3a51c2ab0d1310aa1541e88a918a92a3497c9309314909f05c4a83484b8ba206ec064956089c7213c4a8884b119603cc37484e2a89f01d4a2758d783fa07e40bd939280cb528c2ef8537079217c40bd8591272648442a6864919660194909563d88fe58f2c36d86d28656356be38b52a8ef042c6f453a58bba51da275d3a509d5634e2e880c9316d63462f186d52ba94af61d792bcb19f17448fd57e38fd6205c07b56bf8e5e365a988d3110f35572eb8485a92d7d4e5e1c99396a98f0dacb6e95caa2d7531cbf15049819645ac40d9048b19b057cb7558cb8e7a1e1478d839ab19306d4a5c58c78bae050c0e658c58a0e4de2c05c5db01965ac20c8d2e70bed06360c88133031606343ae980ab18706eca5c5279a4f2483ac60c5e10b8d62fe0bd83c5272562f62f196e8a32b465427b41d3a4c2074ac5dc08d036162e669294a2b16f60942fd579587b6047c1a69794813b03ac04e81eeb16b237ca3858b39042227aa6ac5e329a962c6320976aacf7192cb3d58078c56601ac57c1c30f160f241ce40038cb21a5c0014603a28e44ec895860311ed15be2b785630ae615a4a4c827708b61a127d8c2750d093c06c578fb104963c02c57c20f04a23c02273c47f09ce1382769c02d1da562b62ef840909914d261e5810b0fae17042e284f70ae607ba896c73506ce4d2205ad12d0d4202d414a58ab8b0e470c4789229287962a6087818cb14f14a4906852ab14b02ac07058a38f920b62c50c031313f1a5405180d731334504141558bb13662629b0c20d04160e82626c4a10dfa112a447c0612b15220e3b8873106c60b9c441859d24ba4a0c49b855726c1220e1c38883189a223ac4ec35514c96266c4c8ce2b1371cc439a8d0ea26f44dc06b58998e5e337ac4bc2452b05124e24985c6a907520c58a570f8c6e5c3aa41c72f2905115632f84550d11624ec499895a19a422437e908ab1274234849870321314c3e397932f261e4712c48d05b1faa0904803588f81ca178c85f588da1421d7484b535d8efe) (q (ReplayFast.packedGroup 6 0x633c4ef49ad91e217841fb85530e421d1c4d6836b2a1223c491488df298e29a44ef49ad8bc20fdc2a98747135a26941b1950894d305045344a85950a550c2918a65290a5a1c55d8ab306b60e9443f89de95770fdc33a90a91d922aec782951c9577003c010801d002e2aeca198f0591e2237c1ad92449d935d2c56b4d7b8a1235eca194a858f82178c1fb800f07f600742958a84989b1424a1988f1116e23bc46085cb0b06108c23f83ff189a5d0a3e0c61f0c1a29943f287c10e965a1c764954d15c23c1456b4ec98fca5a1c7648ab51ea719d484b4ec980e229943f287c10a1252142e78d7b0bed1f06b4383f71ea61f042ef8ac71d92433caa69096a19f177447d92ff11de1c848ce97470aa53b2686789bc8f8306ecb4380710a46550c76490af2a9a19d455a8aaf0ee21f027a9d6871ea6177c4f880e70a1e148c8574f539ea657744c950cf86d62b8491e8ab494d30dac539923d14d13d4e1b589f1247a277a45dc17111752b463a381608b571dc42f4847f0b552b3e3bf98fa959335ec47d44d38bba1dc41fb83fb265e1e6c39786af09a62b5a563c5df2bb929965528a65143e5d8c4ed4a6594ca25f255cc0bb28dd2a6e3cc91b925f52996038850d154a276c54d89ab14ca2ac633686752bb22a52532c5850ba217dc47888df11de4674425840103760e0c30f97650ebe3cb45328721069a0874aae4a9b93b62a942c280710a1a17442fb88f12452237c1fb83f923324f5c99b937b0e422a5454f866d314e5e4a542c4cb09921b5406f4a6b8cea5f9226fc4df0e1128960dd85d1236620ee064883a941b4fac4e1430b861660224f2d189247526c63b885dd28de4c543cd802f014603544c1d1412b1d24ce1a7921c8f8313f43e088ed2fd5167e3c285ac80e3167c4d8807115362b242c3893315a227944c18ace93cb24cc568859f136201c454d8ac90b0e27948e192bd11da23c450691cb2452289454287850b5a1784563814323f9289603895f1153524ce564859f136228944f28171126528962cf89b11592161c0388a9b159e5b8c47791b9233a29ac1b589e524fa2b1c5588a850f1616b42ef8ab92b962892558c59f13622b242c3807115362b3cb7188f911426132535c59f00e207da499c59f136201c454d836b07ee517ca2a8933158e29ac09985e12699167e2cf8ac8949351c4397940512492896b7f8a4893070eb48ec459f80e22a6c4f288fb11f222842cf98731509167e0388a9b13ca23ec47888df0b0a0fdc2cf8acf2e4a29ac1ad918b28e2521a2cfc0711536279447d88ed224e1e142cf85ad1305255e2c8854c8b5b17cc0e194388b3f01c454d89e511f623c446f88ef11a216142d685e30bc22ae45638f53254a29ac2cf835b23161d942a08ab106e6289433d895695630fdc827459f93ca23ec47788d10bc22b1c2f18ab91ea616b447888df0b0a167c4abcab10b26255cb0a4983a19e28324abc07115360fdc1ad87650cda3efa038c983159e01c453589570bc22b244f29463158d255e0388a6b07ee255c4d881f1141a2b242c289e50ba2518c0da97fb158e23bc2c8919d1a4a15324abc071030a2b2453583f7001e00844f281610ba21684b1d9323158d01c64ab8ac700e226c40b883611592517c4f2495780e226c40b8836113062b3c1fb85e10e8e154c4f2813312ad01c60388983159e621c56881f1141a51f4564498387ee2b242f3858513ca52ec47688ef11e2234446f8983069a4d54563852f0e5e4f048db9655136207c4506835f02ea1d7c46d8a250cda10fcbe38ab0a6ab4d54a4489b0a6ab01c4a5d88ef233a23b48e589e50f2607c4aee8a0d0bbe06d49aa8ab9077a5c24a7c8287149152261b08983a97623c491488df15920fdca448ac7295e1c843988a6b27ee26c4ab3858f156254544c1556787ee4fdc4d88551026605c40c754bb93ca23ec56454af959216143b1548993ca2b242c297fb316a23c29e0cac90b0a04ccb5f53758b0a5afa9aacad126ea4d52038ca8529122b3c0388a0d23b62b22038c07103e226c2038d489159e2a144f2877127820d840b8807112af24cc5644071a4fa2b1c2c6895707ee0fbc0998ac91272470c390872d0e4623b447788f10aa6154446088df2452177c2c78765157201c4558548995922a14a448ad1121e17444f25489a78229ac542977900361dfc3ec8a0d074649640de91df158d521e563941d8e424fde2c89922a7832a149fb8ac7060a4f04b46941ca78352c45069779278150761aa8ac9295e2b3c2f094bb27834f0456853f78042187c1828301150a14fc39a97ad06aa0b9c1f39036a7b709c4c1053c1a5be27927a9c4951592003c30d801d0c1a05ec506898301c2032c9e0851526ea0eac1d88a9b150a621c56785290dae3d4a9e0c16d13ca4fdc42393a7a33a63229bec1b527b64fda9bac3b715a14d962de85b70aed4cd62d685af29314bd62c192f4a63f60942fb4fe58b6a3f92940c1b32781492e2c68367250147362f09206a37f45149055169862a5c3a860c2a7202536ce136931e9b5f1a5c3764dab88fa1b8cb184da18a3e212a458c423084a22c26cdc57d26e936263bb87bd19a34734a924c598bc649b25e9c6e926c92d3628486e930d9120e1d98483247529561ad840094a30eb4871491d875a5a748df488988f211d42069168906b108c28286e9274d) (ReplayFast.packedGroup 6 0xfdc50b85cf0bee23b447891cb11be4ef450c85f125424dec86896ad141e19b43908a07030648347df44eb89d601c450985090b0a061c50089fb14b228643748a69142e173ca4e93bc94d316144e185d10bee23c447988df122a1d7c99d870494b327ec2c289c30ba217dc47888df1e5a29641ad9887140913ae4e18071142614242c28187140217442fb88ef11e2234446f922909d6285c3ed87e50be20ef45348995236e283c55a87c90307265401083f9002e060c28196ad140d2ad61fb83f9168e15949bd87112d5a19b40368477140d29a62758071142614242c285d10bee23c446f8a5913f719d44fd8a0694b3285c2c283f730621d7c390872f27ee283a4fdc66d0cee57644fd44eb83ea01c450985090b0a17442fb88f3122a23b48e588c9030e28040fc988714321ba42759733140e27ecaec866d0e11138e28684e294a723e441181188edb0eb43df409d8af6142c2fd88f9114223bc8dc88d111da23242a1933f0f321e5c01b85a50ede1db4318809d276a13842139412948f0fdc2ef9207233e16b2506c14313a513ae37484ea921b243447749498a823e82426c5291e291f063c585ad07925b5223dc133220d061e3e0838300e2061c2c2847b0a1221344fa85cf0bee23bc47891b911be5e74bde89cb139e187c010860d251a271c1b7821d2aba57ec390874b02ba22d68688992909b142442688ed2fbd213689391cb116a27e4bbc8a0c88f701c41c187c1030e16140dd85d10a1217dc47688ef224e472c8ce88b5129211ec5239273148e17441fb8a31039e213409985e111a6154c3a38a7e948f57844df4a318ba24a1a426cadf2ef254fa23dc949030e174403887c10b0a14242fb88ef2372467430a860d08f62134bce932f0e5e292c4d982e10d06294c33b836d212e0fac829484d8ba206ec4de928715b111ee03881870f8225242e885850a1217dc47791b908f62134bce94b705ba291a426c47b0ba2161428485f711de46740dd8ac12972263223dc5d10b0a14242fb88ef233a06ec23d89bd039e17442c285090bee23c445b9117156a19d497a8189247911ee2ef81bb0ee2213423d895c929325240c385d100e21f042c285090bee23b48938a31092a4fac0f88f0494a728dcb8a8a2a946325240c385d100e2161428485f711de46e48ce852908e206ec51895dd14a652e456097151579294e4c694b7130128c62f285910ba206ec1fb81cf0266154439092ff1b1e2ad24a4c7c12bc201c40c385d10b0a14242fb88ed239622d44a496870a562adc33a9088929301c40c385d10b0a14242fb88ed239622d44c8884b14b223bc8ce81bb08e214a42f186d524125f32238c59307ee0fe42388473012642e2469c5f1159d22d63bb93ae909b470c52988ee89b31614a1a44d382661c8453441878f8201c42f489f10376061c4268ae10ee217744a48ae509a60f047588ad70a5e15fc397930f11a64cbc0998a73126e24f48dc889511be136495b8a9b116a28c4b63954c9d632b8430d860d158e2afc36b85ab0d7e07c476083b11425134e4f8884d15c217743b88187037601c42f484d315ae2b1c55f84ff243e6452269c9f1109a2b840c387c100e21cbc9978937224e2324269494995c217a49de93cb12922afc8dc8ac70f32232e3978ad6909b1f04af081870f8201c457287770dd24ebc4a6894f11962134269c9890a1a5e140f88a12830f27c430d87c1070601c400780210c2a26dc26990ef0df62b943bb86e9275e252c0c390cf02c62b5c0a18fa2830f22dc46f858d00e217a4b43954d2a822acc76692cd0eca108c0c388bc89a701c43e08eb1136e27c41fb83fb15c255fc56b85df09a62504420946f262a02ec09994f50995134e4f885dd0ee21e642698721314d294e2ee83f707f646748dc81d114a61e6a758c9b713e206ec30d83830c1a2afc23f84ff0bb6462457290ef15c21b5c35f8eb10b5546262f487772bf143be4f885f12ef2006c3bf8a13074663ec1b085e121de2b5a88bc1330286528c56c4acfaef22b3a23dc5d10b0a17dc47791b9233a0fdc1fd87711f6e51bc4d7879b0176177c23d50cf8b1e24b62f083f7001e0084496854c9e0b282c50b8ac72e2a283a510c6750cee2882542cadf0e5e2b9a532d0cf2e091f065328a850f823c144c450cfa4c651c2782c9f10bae06ec2bf83f707f60d6c1d2911707ae1cbc05d80cb01922b8455f94d5149d3b261ad83a5222d35ee33695d89577541c1ed490191be462a3e0ca8513e22a143e08ad690f70e941eb47c1950a1f04038800f003a21ec4c48ae10fca14344808721241a629c55f80e101963d5a480c1bb265e29a44a081331082528ca5c8abe90f71f045328a850b1e0fdc2f0854d240e1d1c3908133120221ec44c9872920324045394a858f8229945428ac90b0a27a44b1858f2f6623bc47891b911be2aec4fa94b70b9e478c390920d13c52aee2c283f70bc25d449034a8594ca35ec0384a698bba4c544d6c8431286478a496cad1240d1f0653287c1150a17841fb89ad0b2249242a6920702661c84534858523162494496887b240a23ec48089ce94d31f0454285e107ee26b42c892070e421534099924914ca553453983630ec2249443d8900935b29943e08a85135a55344db836b25f24a624d6c0710b0a14242fe88ef233a26b40998a69319e264a534c36b247a))))) (q (q (q (ReplayFast.packedGroup 6 0x27403885850a1217f44769127119225dc4fc93e512c525de0da947d245e26423e0d47d13f11a1e079850b2b8d060e0c3809d00e22a3c2c289d3036a5fec4769127245e25da04ec09d030607f44db836128a6060c1f381fc8b5b1cbc68c4183813a16b457281830d0e07c4552817b00e20fec29c89f113121f0457095e5157e140406583c5272603ac08e881f113a245a3e0c09d030607c455285ad30062b922d6c1830d0e07c40bd809d00e20f243c593930b5a262455289f101d61f0452789a515c20d6c4ce49a58f1616b42e483fb0a72579455f88c788fe231a4cec3db1132226c8ce91b911be572ca388abf0bbe2b5a343c09d030e2a3a04ec183013a07c4343484d82e2236a343c84d07da01c430a860d05be1a1c510852b0a1242ba4acc323064a154a480d68d02c2154a426c84d133a1c842c2807107ee24042c7920d0aa2481c09985c9134a17dc478922912b1269628584fd130124060388509120221344ce800f0042007400b89a513ce16142fe88f124520fdc1fd85390e5e27d41b0935b2bca15041f3852920c1269642691c311e248a44d29337162926968e188f124521744007801d266e0d848978a2b07ce0b8452580df01923cc2426c99d120201c400783fb0a72008400e895d0a1626944d9872f286626f447795e5118226bc07081631326602c06585411099269639083f70b1e48342a8899308f626ba4cec9010776161403883f7134a163c50689930ba2257428585fd11de23048dc8a47133a5b5452b9206948f143c4de963d148e26ba52bd4cb2daa285ec21854c941b163c2c283f7142e28342a64a17826658e2506c5c9282d26964d2941b233227a24d2c90107f614e450695e5137a187c306874b132617444d9800f0042058c1e7858500e2007486595e712ba23c44d2850b11be4adca408997069a556410e928b01be03247a34a0d8b0a01c44d7847f245623bc47888df12ba264c46085d1079e161495b899705c25a8c94549a78286365a480c187134e24045438a0d030e2a1c86588f12452269c4acc58526b524064d3858507ee163c4e991c311e2237c9148a0091c7154c099935a813b060c0c3809d1506636c4e944e5920223c204ec09d09ca17cc0fe875b82f616443ad450f8bc2167a04ec50f013a16b43b4859f24362a7ca1b8aa88a1f02742d687690b3e13945738a851a35027647185c909ca070c03889590bca125404e8a170a1e600c4fa450f8ace143cc018ad88a1f23ec47791b90386295c1e296d50a1e07ba52bc72f2609285e03881c309ca17244ac85e5092a027454f8aa913f71daca1b495991c6070c03883fb0a7257944ac8a97153e0f1487d81fd0802164c4be8f4b152925661fd85392bca238c2e484e500e225644fd91ff13c527ee03884fd07f614e4af285650be60fe41ad83ad078a07f4c4085930a4a41724acc3fb0a7257942c28adf158a27e423f84fd245623b447788f11192230446f922906b64cdc3b289bf0b26573455b84a10dfa3eb2471c4e50b0a17cc03888e312b22b7c562922b11e248a44fc875b02f64cdc4df495991c6139403885850be6003c010801d002e25644fd89e313ce48ac47888df0eb605ecbd182f3132527ee8ff89598b0a17cc54b89db153e48ac47892290eb605ec99b89aa813b2ab44ac8adf15ce2a144fd817b013a2642471c8e307f614e4af284e50be601c43ad817b0dd227ee5568adf15ce27e4c8789be91c70fec29c95e509ca172430d86150df6187c306874b0fbe42f45428cd127321efc1d68aa88a1f03ac47144e58a1e1e2c2d685c90b0a0fdc2fc88ed11e2232446f922913f6285c27289db13ea2804b92918b132650744e74a178f1616b42e485850bf227ec47888df0a1e003c010801d002e276c4fa96f713cd27ee4fd878b0b5a17242c285f911f222842878071141e295c52c84fd142d2966b6c8a97153e2b1c4d54a578a1e0f240e18071137a05ec0f780eb0f82238a50bc78b0b5a17242c285f911da232428784950bca139447788c100e2285c4be963d0f82100250bc78b0b5a12542f285c90b0a17e447888df11de46e48ce83f72316572c39085510266441c3e0896c941f06140fe4a01a1a244249ad44e58f1616b42ef83c9038615942b3858f242607bc37180eb09c927ee3c585ad0b9216142fc88f124524cdc3c585ad0b9216142fc88f9104623c446f850f0792070c03889fb13562aa40bd96bf28e207bc4be8133069a03ac3e091a70a1610042b280c9036201b408c49fb8f1616b42e485850bf223c446f850f13f65bd44de49fb8f1616b428785c90b0a17e447888df0792070c038817b03de03ac3e096f711c7295c4c6850b31a5143e3c585ad0b0a0fec29c95e50bc2143c54b89e3157a23ec47888df24520d6c99b928d248a1d944d78a231af62aba287c78b0b5a17841e481c30b0a01c427e922b11e223cc91489150a1e4e4ca15817b0dc61f0447189fb266e584c4e549fbac26292a471d6131339143e0388585245623e441188ed11920fec29c95e501d6578c28789df21ba25fa287c52908e207f2272c0710a1e53342728423155d13ae1ad83ad2e15060e5098187140201c428484eb132a060c4718a07138646cc47688c9239607dc41a98871431238e0c184eb00e2284c28489951386433c1b0817111c6283a0c1c4eb132a01c450985090b0a) (ReplayFast.packedGroup 6 0x173c1e5907d22860cecc0051d99b7e473e1e583a520f944763c58205223a08148e7919724aa33828e7c20518ce5c0c6115165858640b28a1c3a5169d44761d283ab19a91f0e2c886a286f70c247d34205840a450c3bf87870ed216cc1b1873107aa22648dc925d0baa17748cf837b034206b48c087c286f70f3c102836306f6467a49ad11d1ffd1f0e68d8ca685d316448c04233aa7241020e9c5dd0376074c997420587461e2c3c382fd23c224d48b283ab0f161e1c17e83a30efe0f3c2e285b3239e08cc0f790e702f653ec8c0837b069e40d410281330a920ba41f8904e84670d3c8b289350f161e1c17e877f079e16cc3e1823323b246048f6c1a103f91f0e1a79165126a473c0f4877f079e1e1c2d985f123da1f0cb0a918103fa06840aa815b1fea082407f51ed8efe0f3c3c385b3230247b40fe51d9a06a0d0c7fa51cf87561e2c8a1876924ee33ba49ad1430f161da48e789352bd631da8e7c78b0ed2473a8b2c78b079e450c8b2876923b231dc49a8c74a3b315e4af391cfa4ee38528b2c59103f91a8e2ee87690b6646748dc81cf0d461e628a1d1650f161dfc8a183ab074a33c28a1d14322ca47648e7877f0f161da48dd8e1aa3fb46ec70b51d98efe473c689519fa09a1f1c82d5169ae421b728b2c3cb0f161e1c17e91e10f16450c3bf8e1b16ce1744c255161879e07f2174c34f1ece40d47c982e902c20094021803d1e623bac050810f00a65f8a8a1c78b0efe1e1c63c82fd074a0b9c81d9143079630c28a7c88b112d450e3bf878b18f20b9c1d28769037a0e1c448d8fd112144761288faea22f1afc8b094b69d8f0f146c84ec182ca4fd2758ceb11d823b1a884c49f1d4d43c60d4809aa1df11849bb50bd9d5a3a6c3ae8eb8a16f551c73a506d98b60edc6104539841614ec29c86a10c8e188a758c49b1d612df63318b7ca0c310f43425039867a3a327f5c8a52276563a7dfc03f04da6042137c26f303d2df61648b7c9f6f0104bab4fad90ae22b48a54fa3887a026a7b5c65d09ed3d2e0d292ba9e2b090cac14b01888e2c020b3c19f02cd3c2629b853d2e453c1674281891ce915862af85609da7090c0158313031256a4c284ecd80b2135c762d56d10c2206407c4ec3993e38d2760c49f1d853ac624e8ec49c9b393428b851316fd39365bc851f1c9936ce93393851f020c547d24d978c7a1d426bdd7af0a590e4634b957922860a0a1c7c391071d347e013811501053466095816299a35f6c2fe4c0b838650425dbc4470809019e2ba8066976b0f248784b01805a606256fc63930812b5e28a8fb694971754525499d80722672567c0272b0d269e2bd89a6958b16349ad48d3b10e234a560c5cd2881021e0439798957b18cc81c44078c72101a157c2af229d2ad6126916895670c44ad84ab18d36482a557c06d1da506be13c81ae952b18d48b247138e2660fa547c5d130652a1e01f8db2950b0accae842b98572551205bc0b72d6518162ad86048a6b176429a448187ea1202539c1712c95152e2f0854a94d316c488e4a598bd2487a52bc5cd2ba5292e2bf8d1e948f17bcb744a2b8a2e584a510c5172cf128360ba8bb4940315fcbd149e98b065d224ded73f2ea9101e01c8406936f508c9f549b38a2a609a4d7c1b52de126962c285d1284a17e24cec63910b2085a4c8d0b71fd60944784498d80920ca4114497f8c663b6a4bbc5df2f1d25ce37f906c92ab3bb41218fc492a72e7c5f592df1815238e31994e691bb4b7c58048cb899e14ac20684d0916b34c461b8d29176e251469a477d8c164c6a343c6f9269113761e586f9021645ac9a487c32855136e37c817b0796042c9a481ef03bb15c49a94187893e421a04ec5d7018a051c0e64071813a01c40c1c1d703f104360eb81f680e3060c08688fb11e2237c47691270b0a077404e81b5030e01c426d84dd0d0e5c944c644dda45e25ca26dc8fb11e2237c47691270ba206d4917858507ee263496d896903b2363c3af8d7b12fd0766390872f27ee2c52086c18715c2077404e8183036a075c038861f003a183400b810d131203cc26d8a7306e205d4a0381d910922afc46f8ac70e962b5c1f78f6b0afe366c3af835f156619b4aed44db860a1cc4b468f7887df232c57041dda89202720c1c9f103ba061c26e89e307de264c038818309b627d43488585245623bc8dc95dd0b6616d4b16947b13951a461fb87210e621cbc4e793f713d10fbe03884dd030e02744f183ef13be16144fa922b11e248a446f88ef23721afc3cb83f70e5e27a42c78a0087df05bc2c289f5245623c491488df11de2304476895307de4dfca3483612e26434226ec18713ea27c426e952711e248a44c9858507ee1a44390872f13d2177c4714691830e27d44f884dd2a4e23c446f88b489bb061c56384db830e27d400b801d0042003c4f3872f13e2027403889632a4e03cc28588ed253e346a0eec9f1030e02744ed970313e9061e04e818703ba465c4f841dd830e0774552418783ba1e4c04e81d7030e01c42f483ef0b0a07dc4bb85090bfa23b447788f111e6237c48a899112aa276c0da85d102ea4b6cc158a1f15623cb43af989d24922a7c29787330e4a236c21384dd09b61c1446e86910dc21df24c8d6d3013925dea3e809c823b032408e41dd8306621c4bb8ae500e202744c4850d076e07724bbc183310e)) (q (ReplayFast.packedGroup 6 0x1d3439889ee8b2b11742ca4ddd97c655fc6f54d8b82662d4c28c97f5247934960dd85dd0ed216cc670858d2afe254468d952719be336c39088ef11e248348ce88b7245233640e78c698a325fdc91e4c6183761774b6b932e980736ccb38830a974b37748c98bdc935b19dc4d64ba3a0fa54ec8234a77a92a4c02512ca25107929761b0905a94b346f4a598bb09203008400783f7120128969148ac493df3eac7c483851f1d27ae5f1971517c126b6b12932e8d47147c35143099f8a0c247e049518a264414a5b47c390fe0bac24b87c300dd250e34490968f870f043b4895124ee25443e185b30f0e1dfc4a182e90e9e4f9c58a87310a2e147428690a11cb6394c73287c52ef525463e184f903e21dfc4a88b590a2e14742868ddf1bae379c6c5977b241a1f14a5590a092a3147c8ed8b1e9287177409989508d4717742fd86a311dd1f0e1f681f10f0e1dfc83e83b1037617742d989ad0266068c98a87c3128526b6174874f135a3384ac592fe935b626c7d28149296634324a1c76919c25f7c68d88ef0d46562a49ad46d1629230e49a8ee0912315ec98048438d46534a3fac009272101be03782058efe1f92037c77f05d621fc24b82050ed2224442189430af2163c46189ad17b237343fa8dc50bce23b44788ebb11be48a403749ad828249dc5fe48c3840a21fc1758497108606ec2ee88c29287210c3b4877f040a21fc1758497112206ec2ee87870b66460409988c3839e467447787f505d621fc2ee84970376073c41e9229040a1cc497f8ac517f92246b0c889125fe3732448d0d324ee38fa213c4270615210e2d9878b0efe1e1c102887f05d6210c24b4863935a073a421c2fd108658643a7904525fe0b9c6e6484385fa06ec2ee82e90266073c8ce88ef23d61fd6a938dcc8f87210c4a1925e8b2f1774a5c86bf0196230a24bc87f040a1e2c3b484971b6a49dc6ff449790fe0bac2ee87870f1617142e087690b66165c52d8a5d1b7e179c2c287f503e233540da97fb11da23bc47888d12372237cbcd8d6d0f8636f439794970a86125c3ca813307fa36e435784c909a213e406e80db169e218c6dd86f92fe6008c17e960c90c73484bf747c38b0a1e2c0f88cd52ff623bc0da87c28feb1e2c2cb887f1b7e161417585b317ae470c47788f111a2237c45b9229236e36f43fa858f1b6e14649c58b4e8feb16cc427459790fe0bac2ee87870efe1e2c3b485b3144a165c0f88cef0e6206d43cc89411082235c9528e151a4a0ba22cbca250bba1e2c3b487310f3224f446f93b117e10bae43f878b05d6317463b843b8b0a1cc4b8e90b085d710ec63382eb23b621fa21dc2eb237a21fa175c43b05d607c443f8c23296630ba175c2eb10fe2e5ca598ba2887721fc102878b18da317ca598c84884f06847c642eb85d61fd463342eb8fea21fc3c3878b18ee1cc417582fd05ce4112175c7870efe1d34312887f0fea1e2c4488c7706ce163439889eb13de06142e2876909ba328c2f482fd02e20b9c52c823f2e4a4a0c49189250b3a165c440888b05d621348dc838b06925bbc21387970d2a10ec4314a5986fa40d2448c7f510fe1e2c61791bd18ed1fd643f8a591122173c2d9817106c2549c58488f10fea213c2c78c6094cb06f49194a5990fe289639896e49273159ca7d4891830a21fc3c3877f0f1605943a782fd2f4224e43988367112240dc1738c74927321fc3b48c6506c21cbc49c489186ce051439a8f9490ff21fc3bf878b112231e41738a25174a0d4c3c382fd0b6632b45328a7714b2147c58c4a778b1e48f46494a65974a0d4c0b297a11f1632a252cc58d288617f4654884f11e128963bf8891040a321c0f88c310f1631e453b887e9123224452c81f110fe08143bf878b1c020b9c3c382fd112216cc5128355034240d252cca5914ca21fa53bc769237529963bf878b0ed2299252cc87f0efe1e2c52c8cf1040a33f43c382fd05ce0d5453b904694f718fc31e920694ef1e2c3c382fd07d240d252cc89110fe51ac3c3877f0f161da42d981b526164b0c09982e923f92246448877f10fe62ac3c58e1b14b239b40dd8141171e2b149ca88311caa46748c694b91cc1224643f877f1832174444888ef0efe549460c48918efe1e2c5f988911766641460a8355183216142e881bb0b8a467426e8aff182252e428581cf181217dc09994a311e2542460148918efe1e2c5f98769076222448e94a659c3646ec6894a2585d239040a4874f144929662c09464944b58647d2487f840a1dfc6348dcf14ca338c3bf8b5b03e22f946f885d10f0e16cc0b88a2506c221fc3fa92291bb223c4861932b1bc2142cbbd8de890ff4f5c562933710fe3762512c77f16b617140f88be51be217443c58dc1037629dc53d87870b821da42d986e309ba47a46f4850b2366289447688ef00ca29648ce8de10da6073c0e88a31026602ec6f694f5099d4476005809894cb1dfc3c58dc118d213646f8487f9bda04cc2c791808f8f161c1ac83a510fd08163bf87c7040a37c43bf82050f8e31a43c58ac91b811f1e3e3971722c2081463385dd03760e941ad987314ca467c44c8deb035a1a8a3e3c5c5223a1374038916102f6450c3e385b3040a1e2c3c3877f0ed2296c62e8dbf169e36ec2ee980f11de46e43cc872f1b7a0ba40ad81551b21450e102911d0f161e1c17e904723b2) (q (ReplayFast.packedGroup 6 0x5eca2f2cc990bca382cbbc8e5d1cb607c460391c311de46e472d85cf25b65e746ab82e11b3948ae9158c9895f748cc64c45e5993248ccbbc85e507da2bea919d22b1c5d2bee3c581c30be60f249dd8afb21e948aec6d8e5aa43f0eb4c3d5209a32e32628e0d1c706b24702903c20b041a455a8fecefd1faa094484b51eb9e92427414e902ca3c316d41cf51d98b22069488851d38a6e50c49d051bb8c1663da1bdc37b208d46ce2b185650cd5467e3c2839e89df0fe41fd84ef00e1454617a9150a32702b415886a90f6546069f88db0a28702b414a51058072434e31c9582a18717843c0873d0f6141ee29b98c0a08b164481d4a25944a072a81dc5e1249e529c8e650378bc2154a7c8d4211f825d4a7c1c12f03910c267c883091f053f0600c800b01bd3eae0728f389f4b192ca104f99842233027cac0c911b13e3e1de868310be1d645a34ba78c821a0a559c6f50eb25f62517c01300160252516c51f0e1524a61cb94c10739224e2f197a4905f0124b38860b045d1fce8268fc70fe60c54189907b22fe3e623f9d04d1f8e0c1c81d47f182fa5e9a3f7c78527451a660b791c326ce364c478810f287d07861aa92fc80b7016c0f08cc0869705242a341e1996e173c3b8879303c22e9c7c797152a4e4bfc65f88ef0e4216440ae91b9242260d43cd43498b9e52dc289928e85db0e948e9914f21c50786c388cb92a4e23bc8dc82dd2fce20ca02dc05b1a7a30e4a9388ef233a465c69b85cf05ba20cc4d78b30814f46641b0937b026a1c4402987ef0fe61fc44308ab311d60d2202dc79303ae476c6218f8f232e352c2ee8a2d145e0ec402d8d6103c224a45df815d136e1c849f580a7108e0b9444690e883c328bc51691971a9617741d881bd0ee205d409989b70e421c8c39681e1124620bc41c89370f364fac4238849111a2214874838905ca0bb434a80a7177e0d84388937b027e51bc1a580a300aa195499c41e1a24e222c97b90e9177e0b94053c3710669016e2ee83b1037a1dc40ba85ed0a5e15fc397930f265e2a6c4498147027624dc4a082ef224e222c9f788db11ae07841c48699014e016c32985430c564ce27c7cf951f1e34c27cacf95087634fca588cc29f2b32d469991db1a513e3e6b39653198112362ef848c85d7145c35f82ea9f1b03249694f8b81fa1fa440a476f98d2363a349c76f0d261e6a529ca5328653e260d8817b03f1392e47788ce9bbf15043ca4ddd8f160e82462c0cb108223149d594b894e748a45398dd382662b12454c5dd0a2e032c35f82eb29711b1e31889ef11521b1a1e8d71107a134be97496f09a4b0dcc19a4c0b8ba24b9c8654ba582ca34641994afb8ad66032059c0b303dd2ae636784d094ef1784b4a4a6f86e662ea52ac1f10802295492b952694ab07c452a4a6d8fca43d2533c5dd252929661e48c0a93df18c4019840293d70d841ad8bba9347191c15a9013096e268a4dac30502d1268e15a882d226209ac23c49a18c5a094476d499f80aa090c041490185323a2243fc6072b49218e12587c290b7028c12182990721210e36a8fb68f8b178c26747c3804e216a3c4c2f90e3d1d362ef926c8d0b190413586848d47190413586828beb178c26545958486569a24bc5d1305e072a175c5a70b524c44253423983765882098c749241d01be43f82eb092e04c411c887f092e1f0c098806f0b8a137452c406f82621f0c24b82eb10fe01bc52c82398bba16341b3928280df08e4037455b86aa5a3a037c78b00de17141e084970f0e0bf42ad857507da1f522adc1ef07da0b045d1423980de08e43e282d7092e0f043c3878b05fa2e8a11cc5c500de0f0487381ef0ace1e2c3c38301134201c48f481310f8601bc175887f092e06ec2ee877f0b6608e48c094fb02661c844314239878205943a78f8d05ba193432082c305be3c5ca7481bb013629dc57d81d39dde3b9c1c28ee882631f0c24b887f026227ac43f82eb092e1f0c09881d31342050c11c440b8f0e1e248f493d88473163453781bb0bba1e1c3c485c50b821da42d98ddd238625444778ba5233a46e40e8879b01761abc26784d109f216542ad84dd162a14ac205845f08a632cc31191e926ca19ac11c816d282a34ba2adc9ef1bb9074e0e994471bb9074e9878be08263156c09882eb10fe125c3c3877f0b66074c2fa94b7128224f442088df262a04cc8c0858f2d5a375a2fac1311bbd074e43f82eb092e1e1c3bf85c10b6617d4a51920d081204cc390874d0c86074a2fac55b0262375c9ca8b5883a74f0c0e9455b82621f0c5f141318f860bac43f8497037604c42ad8bdb0b1e1a8c577455b8f8621fc24b82eb0b0a25445ee89a3133e179c0dd85dd0b8a17043b485b30bea19d428c88ed11de23c48ce91b9116e478c3cd872d0e461abc3588ab909a20ff4225855b0ab2108c44a8bdf11621374053982b175504c62d9877f0f8624044d0806f05d621fc24b87690bba470c47791b90f361abc0dd919d03a202ec98a813323c623c491488b71086163c2b3858712a21e1c3c585c505fa04c44da89ef94ca34924dac3c10efe17142e085b309ba36444658b551c9658bc6e949a18f86125c175887f0f0e1dfc2d99761136a2684abf8a6d2302163c5388a6706c248f24dac87f092e52cc3e189b510fe125c03787c32ec20bac1e0820b0c1e08343c3877f0282) (ReplayFast.packedGroup 6 0x62bc1f694de997f1774bce4ca183964ab40904bbd87da0f8483e4a55a7d630b2446c88d092a03bc6d48ca714a207c46868b1527e24fac0648e6f108e4674a3795e11cd929466d48a5114aa39ba539c3e714e5295665381bb162a07d4bbc8e6d0ee21774bcd92612de129466098361177a0ecc1df907d07d64132446c3e7092a03bc6538ca103e234349f883b129624fac7378deb108e29448ce888d237239b48748a55265d328614b85c8982f304cac6867705c235825decc132c463432241c48317410dee82d8fa706f60c5c89990a09593161449845c9879e0b7494540ef8bca03bc09a85c919060e941ad8a65162928a61d282e714520f4a532c585246517262e481f1185a161458a8931a84e5eca2e4cba1159230b42e48931190517265d08ac9185a172453295e119512b265de8c83074a0d648e88ac8977b1724bbc8ca9162a173c28f90c5225e23bc62091b905c25e7462a45c999561ddc91d894f2396481458a851f0b9251b4bd98ca10b321554afb4ac9a18a2c521dac3b511da5ecc2ab927e9453453c1c34a2785165f8209ac13501de289c56484011b422c52513c0ef026a2b242e8894da5b60b6c6a449358b461dec99c81770852236a3e3c5d128d90f5e06483d6826b04d40f880ef0f8e57844a682dd12692536b2c89410ba223ec47691272f3a305a49ac06523b633323e3c0ef026a07c496c84d91a2104fe28f89e4826b03bc09a813f126a470c47791b9233a17442f287c725b646646a48721129a39043b8979b2d3d25362f1877f162a2f84bd28400926b04fc0778135128a1f1c721413f826a2534077413581de2ef449a95e1162a0b7c8e188f12452237c47791b9233a17440d3919926f62b143888a271452358c39687230cde04d43b8946f027e1e6a60bd3eb1a1d2ef62e88b151b422f3c96d8bbc926b24d48e188f1245223bc8ce85d1162a2f844a28dad034e0b846b24935982e174491d894f240a24d25f0c1bb2de12ef61708bbc965b03ac4934a5585ca1c84b97833494a3178c36a9646929b2b245fd47878f0e37bc8fc8c168f0f251496f8be081df03bc3c38c75129a320c1ad8b152da630b40e1817b078a07bc0858ca1148b142c904494d83e230b4a3e8cab310e3ef2465c50b075a5a74a6286e911da2534bf697b28b93147c40d88ed12222914a368c8f0b922cb23c3c0ef0bca232c3c398db1bf91e1e52a8e19162a29442e892db1a760f9c2c297b311de467447691272bc2385c21d8dbd078206d40ba89af3056501c6c280eb1c1e087424486f921fa13dc70285711b1e1f5c39087872ab92956a3e8a5183e233b2465c5e501de32fc6d18a5119be0f14c6b8b1501d6042c28f8d771bca634c4658a5500c9232e2e885fb11f2228403883c502f6070cb0782872daa5cc41ce8d910b82056406e8225119647dcabd4de5878a070c6eec7851b970b041ce4d778a3e174471b8de50bf623e4411811d2456100266fc5d119f22c541ad980094a3174466f81c302f60f14c6b8b1501d6042c6e5851f0bf6634c47c88a1104635dcc3c828714a2469c6ee85650eae3c6cbca4d778ba2612c6bb4dcb81d62c5428f8dcb30f223ec20088f9104604726f2ce43307617ea66fc5d119f2337c1a79801162929462e88de50a1617ec4788a5111be39c4b418e0a9bcb379473497d51ccd294647c88a111da472c8e48a511bd9382e2c2918a9b4732fc90a85e502ea368cc1580eb1f1a38dc0798b149b97372c21d8e409b4751f47214cbf81de32fc2f24d5b89ee01c265fc1f10ba2397c6ad8d11310e343c58a952725b623bc65f919d23720b6c3388ccc9ab717440ba8b1511f660ac47780eb01e646747058f8d25b626bc6ad82db1b453e3624486f927aa5f6272fc1f10ba25da46c64e2f8a363e326abc5092eed03be2f28d5703fa38bc0778e5f18e903be0778fbd9952173c07a4e5b89ee063e2b9939281eb4b6c72d40ef9c5e03d47de82df238623c491481c3162a069c47c882311be23b444081711aca28a4513878b09ba51ec6ad851f06c2063c41980ef02393ef616f91c311e248a458a81a711de46e46b1876b2f364492338d6f10b525e6a09fc0bd0d62513a07ace2f0ba2363416f81710b0e4d9c07591c311e248a446f88ed110217441b092db031e4dec7de8671145204fc05390fd01ea356a931c13f014d38be71781fca4570a1cc5742a3838648acbf588ef10e246e458a9263182e1e2cc57947b04fa0a8c5e752638ed65e6c92ec2dd179d355e6ab81fc87b30d641ec522b8a3e2c52904d2572fbd0f661d6858707b1355e6ab91c198ea2fbc72fd1c311e248a458a81a705be34ea6abd49b1c5e2c546ab97b31cbb23c446f928d1cb70b7c6204d578bca178c6ab91989c5f2e842e892db05be2ef2705d2db05be35926cec5d12b82363696d82df197d355e39083ed244103be09f80ef014d3416a6f98ae993303240e54c07982e621c5f74afba9e258c22f2c5e51cbe396c64c8afb25b2382a1ecd1c107b2166c6c64afba45638bc16e922b1c5e367464c83b90bca397c58a80e501923cec1db8d0503e2301c1f383611e61179672d85e51a0a48247178afb1c16621c72e85cf2a4e23bc8ce8c99036a074458a92db0192355c16d8d9c95f72bec72e8e5b0bca476c6825255924642c257dc5e51a0a4824af08e2e8bcb179457d5233a3a2)))) (q (q (ReplayFast.packedGroup 6 0x2d6496f8b6498cb14346324cab8b4e16a40dc81b712063e2a632c11d0dd25ddc40d4c15a56a0cc2609c1c3078a43e2606c10b317d2ef6160902c95ab253459e4ad3929a2b0607f98be94df4b7c6f84a298c764902366c6d30d9926ce39f95ec936315944a6c15914dd1f5687382fe840b1f5410287d6918f0f2487a48bba7760f242ba939287430f240e183a0915300ec7e980e0911b12bc25e85c690f71be403891e88e7749843cb46e780b6330a177c14929b905361c5829d136103be0a688bb01de0bbc58a80cb0dce1cec4d980eb317e03d40fc473b962a176c07a8d0d06b60f1445498d71cda03ac08598791cca231c6d446e7962a032c2ed835b0dca600470a46e5837621ea317c78b078e43ec0e293a285df465c0a640ef829a22ec07a80ef162a0bbc737970d1c2a465c686817b03860f140f780eb02163994374850d2eee206c488811d2e6636a416d8d6085df2c540c291971a1a05ec26d83cb1cca14341ad888d05de3854c3c93931b5203ac2abc3db31660472177c79306b6143456a8ad3074a61cc44b889b113a220446f8915129a358433b928d2f6a5ccc38585570dce1b9431790d7068e0bbc39d494d86b661cc44d88df248e394c44c919d129a0b6c6d4494d837603245f081cb0b3604cc51497971bd522361e587e51cda031470a9393059e43d2062c35b07b622648ce91b9111a225c44585dd03760e943b8931524be51bc87480c50711053607a8e3f01de053472185852a3a23e44118513129a22ec5de817b162a2b046fe81c3078a61e40f78afb880203ac08e4ac19c7e1614a8e88ed2396125428985d103764bc45608777074638dc3dd810b0dc62bea5dec0f51d2d20a61e498d6829b03d471f80ef0b0a547447788c1233a17444a688bb029a136c71b8b1508fe5a8c2009879318637f20a6c0f51c7e03bc2c2951d11de467467c81b5177903163cd80c50146563c414814c929b03d471f80f51c8203bc2c2951d11de334420080f51c8217744a64bef8b365bc256dca2b2c3a5a8a45dc0f503f922a61ed92d1115122362ee8670890717a41b086750a0a491c211892311762324a8642a38b1a01e49ac40f589060a8c07a81f1185903d624180f515b6621c4468caa891f123c3564add94565a8c0758daa911b51f465340f5890632a444685e50bb203d46534adb890631d458a8ac9194d120e56d82a3090607c444685e517de1e1456e8b150f8e23bc8ce88c1180e3334a3d81b32971301e2ed96f10b4e5a8a56ec88d15b62b742f24bef95b60a8c0f8888d0bca176c58a80cb119e23bc8ce97391152343a56ecb15119e4e9c4774adb8546120c0f8888d0bca2b6cc438d0d1cde06d456e4baf8b1207825bdc6c300c92b6e151888d0bca07c46868e6d15b62c52413d205119d17268ce8e4a8b2f209c0a64483854607c444685e5162a120c2cb99091c29165e44685e5162a120c2cb99091a19165e9f885972bc2223470c95e11cde179428985db2fa617222cbc88d162a165c7368d0f1592385a2cbcb150bca120c11c8e150a26165a56ed8ff16292b6e28b81b50b2d2b0623f91888b934fac6884483836a06ec67642a385462e84653888d0bca161c72e951c85470a8c24183830b92301c609888d0bca176c2898ac1162a1f1c47788f911e62304411891530f22f3c3618a2b2d460474ae786e308fa03acb188c0c95831724609888d0bca144c15184830706301c2ed95c3175d172624182a30b920eec3c281c3073a22342f2987901ca2c5406583bb057a0f9c1f68b7b1e711a66b1885288b93172458a84830546621c1c18587238623c491488df11da22046ce8d1115b62b740b793670d3203b493145c99a1a05bc0da84830546621c737888d0bca43241db8923117e43ac8768b150196145c9b186fd26f50a8e2418bef18ca17241518c148b9331942e4888d0bca2c5456082df1ac517264468c650bca470c4778cd10b9131966098c651629361679883eb1e913196b3382df1ac12fbe44685e517de319460a949b2ff623bc668925c9acb17042e1839a99a346e48ce95ca98cb22345f785e50bb636348e188ef233a17940da97090b912fbe241888d1a1a0f9c7368c13036a489473783610f162fbca80947a97df39b498c85e494e713dc52ac5b114a317043d84483890647045284787819e5a82241ca5117de29543c38ca918ca29cc2418caa94e75de4a588c2c8f0f29ccaf0878694e730548fc8dec94ab29445f7949b111a17945398ca92a3a23b489391cb14aa48ec6554a55aef22952539ca5117de526c44685e514e63054a8e88ed23965784a5e4a7394a22fbc4468a730bca470c477919d182e0b744a28dac94e722342f291c311de467460b88f111be526c668801b074629ca668c065251a0b846b14c1783765c22528cbef1c2a39b452895e1182e39ba5f7cd6529362fbc63a888d12a217925f7cd65293622342f285d919a225445f791c325b623bc69d919d2e120b846c24cd18b52144c35f8cd09acb359470a4da3a7fe52da6b2cca7111a35926bbd30d210d35960dd85e5296e25044208bbda9722c5252ec5dd135e1cc48c8488d892a03bc6b28d77111a12540778e15310e39bc52e81f11a1a0edc5de4d779bd65af43a790a107d60d5482c4d65892a03bc52e837107da0b7c6b0835f20b529761f6849501de304c1f38a5c99bf) (q (ReplayFast.packedGroup 6 0x1f442ab859701de175c46c86e51b7d165e29f85910bc240ec90a8f311e3206a40d0827504ba3b449078f131e823c7c015981d11d63cac42e830d0b2d155e14b80c90eea0d6c26d98bf0a0e03ac07788d91bce14342ab47d1852e0f3c171477580de0f2c2f983cf0fca1f442b28f49242a5af459d44e789ce2e4208bc17b0fe2443c036808f165a045a273c4e7060a0d6c3ba96c50bae228c70e81bb074a34ba451c1c3317e0f146ee477586b6139c0648ae515c605ec73985dd0dca0f6c70e88991136070c1e2960f19a2237c9198d9089cf03246f988d91cde16443ba85e109ce0bb470e44e781922364737836315ca2b8c60698bf035a39ac0758deb0e422aec2aa858909ce3e2c72b4775819237cc46c8e6f06c62b94571829702f60f3c73987df1b7a220c7a48c9f1c3a3f0472f85db83863b1a062d8db0189141e1e281c30f164d845598c0d00e262fc2f985370b2217846f581ad14ee171c39e8ded14d10bae0ac9676835b303403898bf0b2217846f5920e818b45841758a6722c2136c03883cb035a03145b28b8b06b60e940ec8b8f249203bc826857f243507661d2835b14922c54c39815d0b2217744c2817b112e226444588c9237243a48f182e50e42076499e9285242216d45c381ef1b2203ac2088e6516fd03168b081ad018a1dfc2834579944e5aea283c17b2db2492407785d70afe22648ce8507037647eca5c81331136237c92480ef0afe0d6c8c591970e425b2c449928d1ab1141e6c392ef05b634f2062d6d922c206b41e584db1132226c8ce91b911be11341ad80c506e60f3c1d287e520bd0316062857f2e0e0e948fb40c5837652e48b080c51cda359c51d8e60889b226c45b88df02f6384470d835b28e238540ae85791a7a228cbcb806d1c0e162428384230ec6113439083fd27ed15e644e881f1136237c44c919d2566381ca518e0d23a24a04a5c41ad835a2d945ac8d57320a464458a41ad86b60f2c2bc8d791b0e641444183a5209a36a403281ad231115e61ad83db0796226444d88d111be1dd416d8579079e0de41ad8e708af30d6c6df8d3d25664a9486b92ef1c0e03bc3908579241a17842ed8e0c8eeb0b6c1ad83cf06f21dd2533d16105d638745c881bb1b6245841e798731132226c8ce88df2972327c53390dd2d8a1b542bf918b0e421f8c3d750ddb0e6226c46f835b1ce648240624a67837661cc44c919d2972327c8dc8a6724ca39cc73785e30b220bb2175d6d905d62d2c9158b9085d7226c46f8c0d00e205ec1e782eb2c1e4374915878b1bde0d6c0ac92471b325e5c17150dd913a207c44d88df317e03ac60680711b622b8cc3c80ff21ba0d6c919d209193e397c73742eb913a207c44d88df317e03ac6068071078a070c1ad82eb0f164d849198d79297e491c86e80ef1b32367c92ecdeb294548cec5f83cf30f21f9416788c685d70d6c44d88df113236c46f99879297e491c7398e6f05d6395a3dbc0370f6d486e88a8373167934460648d10a42b03942ef952e9aaf355c5ac5209a8e239ca8fbd1151acd47a62ef9284a3a32d9470892a31c1928ee2c8815d2946484472a8721147547062c48e06a32f226c46f8899233a492407785d7079e361c17191fb248e04ccc80448d817619b424696c0a32316448c4c5e105d9355e5b28883171d299e2ee925e85d717741758731193e548c53349178ed65e6a41ac6e91aad1efe1ad8a648eeb1f9482d4605881a14022f5c5050cea20d20bbc35b24460eb42eb857f122e486cba788971132226c2d487750ee6051c09d88812396467446f87bf03a21d8c3b28651017a1ccc99c860502ee17aa88ad28d222a4a4a39dc6c10e7626ba86bc369253a5ed2859d0af271e42ca488c35b15750bb6c3988971136220446f8363074a0bb486b8133273a5b7241ac6e90e12244446491cb106945f6483872694d3170c534449189de12428aac78f2dcd2ae62f18ab8976f18ac5db514f8c7e63ca033c56d00cd0e863c583a0905f0c8c41749a1805626824f7c49f13dd44be15a98e0990703d46414e5f8b22397a896c047266506362c4818ca20f5cc4c4248b187ea22c287cc74731951406b9893a289cf14042734a698b7629a2426c58d109943d605298f4a1db45543d750e38bde62f20a2c145225926be2ee89ae91070e9444150c7acda071a82cc0f322510ba638b82e89f7b42fcb764f8ba946327a79cc3cb08153c060bf8dee92ef1e2c1e3839a82bf057c4bb48c59e023bca2edc0cb0a2e176c1ed8899113e467446293c70395399623f8e649d2f0fe41fd8d5a91671e146f7440b881622ca738c3a520990e6688983990c45399e7338b149cd31c848be4e67b21204d2732c4fb26f1397e0ad89769cbb0e5ca61839c9ca7177cbf086cd294d392e9898df29c3321ecbec4e178b8a3642707c51727a5063e1e2810b031e13c2537ca6f1c3537be0e183c51bdd0bb61d282ed2e6e438a705c8cf220e642470288ef026616a41fe91b92e3e1e62702c0cb218e233a6f7d3611b2137b6889936c9bd705540ad80fe9bcb10442a842eb81960bacb104bf197e24b7c5f14dbd99a25cf26d6c40f0aa1134ea5184d3241936ae8a286d89b3b16d42e29592982b30541994d8d85aa41da6b1c159044a0cc26b0c10b21cd34460678b869a1f16fc0f74d0d8fd61b840bb842b117933b625780e4999b) (ReplayFast.packedGroup 6 0xdf441c8bee8b433f3c18390428b3304aca964557818a03240678b6c86373f447a282992051096612c8c1b018a391c08b82971722032418d80e507af0fb47a4431b822e031472381b51be6499407a859107ae2e4406485570e4247342a7920d07fa04cc72b81cb0b12147433a883d107e0c6c65088b7103e2454735844b023a122421091f28aaf045c0628e4717220f5c14b81b51be6499407a85912076397c2f080c90aae528c906813302aa1cf41f68ebf1e9247bca9787850601155e5c880c9018a391c14b8e570a3a19d418d8e6b09120fb47a490a1212e35fc8728a3d1ed50f5e6f98e730e62045c39d8b90863706d4079811d10362074852919d0b325bc212ccc1b018a391c0f88d14822f045c12c831b1b620f5c6bc431b85ba045c12c80c5063637341ebc14107ad0c6e0628e4684b3096408b831b0aae36c22cbd4b91b3d155e6bc84a1876e0d541f2c55707c90c6e12c831b022e128407a834d297e37cc1db85568943096418d80f5022e24ec6f983b707ca0d7c1708d308637096408b831b094259ac2ab44a1a9ee59ac1aa83e48637096408b84a106361e141dc8287240e1f4430f8e5c8aaf0f7c451431b86360ee414394f9072e0ba409983d685d3164417445079c9637c218dc31b15ca2b8c3e8431b9be60d5473987310bba16440da83b9050e53e41cb82e5063604cc174c2e9241d0f9682d83e52099128612c811717c6306c1aa8a0d05ca619a1ebc1b506fa432441c92aa84b303146e68117036a1dd408b80c51c8e2ff41eb8dcd0b220d542f080c5036a0df486490eb141a166c2d28923107222fc95592a9026609643b0854d0b121bf41fe8e27294638c438084a087af031472293131c8d0df61db966286bb14dc7de4259a192495208bc50706ba165c08b8ce11be635e40c297a106c261e46df83b3077e413208bc5070b2e045c667818506a6096482d82e106f9096668a83eb0b4203d496f8cef06a605040c28f9311362b142c787fd2eba340208bc50706ba165c12c8141030a045c1a987850776070c1cd855707d60f5c7d390c31e35155e0c28f9302ca3c6cc21812b0c3205842a5803d320e366212cc141030a0d4c12c81652f423e4a12cc353030a0fb482d837d0aae05047d3920120b60f7c12c45578bc205041dd81c30aae0fac7d390f9244122660c2889884b3228c1b3905b208e05c41a19269200e1c8412c948c8b2f03146e680c508020d7467d80c50b2d25de4bb8b3300fa2daa4bbc07900ee350a44ec48931591b960b28785073643e4a7e444fafe237ea1aec5070dca113c670889d06b9228e1f5907c913b0614bd0435d9be60efc1ae8dbf07660d84826435d9af20efc0e182e116b20614698835d00ee3bac1438a2f1251226e82d83e5050e53e41cb984329f9155e0a083bb06a6070c9e68f92889f141c372844f171e113c9cd8b90889f05042ab8367089e226c72a85a1231a03d244dce610196289244cc0f502ca050c7d346e58a0e03147228dcd2736391a2abc35302821cc4a3c45078a0e155c37281f1199e34545098ce114224b7c1e98cef01ea1f463c285910bc20a1c1dc94cb21f6568472e860b0e361cf4c41920f239a056c86391a4822f045c6d846e58a0e031420086e519f51dd69328e3e8dcb03146e685979c8e61e42aa45578a0e2ec45e898790899141e062850708022f440f88cce822f361c0dd81168a0f141c2ab859719c2345496f8cee8b2f07c42264557818a37347238555a5be37fa283c2dd018a39146e68aa119f62ff45528e47181a62fc39883d303c22dcc71c80eb260a38fc2aa8589126e37ac71388c929465abc71844e78e724c12226cbf11835046e075811a87af3b0407a43d386aa52fa1e8c5dd235102ce2f980b2818b03141e78a0e85db1c84397928501dd07666ce90fa82ef26cc55985e321c243ccb4b91552d75031606283cf03f1031606291ff018a45841ad83ad03b205dc60683d52432225c2d4859b23960f5ca628b8a83b30d6c0ec817785da0c141d6922324322d945448a8d0ed605dc70d92491c290bb61d6835b199a488c1ea92192e9e36fc44c889b0b521dac0998a6f297e467446f8e15297216442f0920f0a9a3834390840923821d8a0eccc0d075a0d6c90c8769182624746d241179af257fc6c340c5b1b603148b084e7022e07641769249162a175c2bf817b06b60f445b283a507a6445444c889b167a467446f924716fe5d1cbcb43d1a4922c542bf877f09b601c40bd98bf2c1e37bc5da92ef0aca2b520ecc2ed09b62e2c03883cb02f62e3c1ad81d916ca583c3c58def1b7a0f6c5c3889b1cbe237ca388b1485db0f445ac8363297e2c542c885070bc20bb45b243d196b20d8c14b83cf171e1cc46ab81c312ee469ca5f87572bea2c5478d8fc129fe34445c38f470d8a54147a14117a2c20314273855709b601c41e5844d249203bc2bf85d70b2e0f441b9835b01920f6c44c889b113a467446f881f17c2072c5458133022e491c70343d181920d6c37281bb074a0f42372d2ef1a79165e451844d81920f2c26d8297079e1f44372859706b611322cbc37306b6165a372c4db00e205ecb07878b234e26c46f7444d81920f6c44c844d233a2f84a3794d88b2f05742c884db00e20f2c0bd85f31e6206c4b158fc1242a00ec70b4557a2c20314273806f01920a5c2f9835b0eea))) (q (ReplayFast.packedGroup 6 0x3af475f823f23fa090c80385290a5a0b1c331985900ce10bc2bb877d2a560b24162916a933b55d47bd49859faa3bf44ce9087130a08fc8fe82430c7e565480349859dfa00ac4718857100a147c4c2863f0e06425a4c2cefd279e10f4041805300aa26124cecfd51dfa111424c899d0486401c37f8ad58592427a068c0d10a2a035a4cfcfd51e923bf40138645087a2a3c4cf8115211e13a422f862d212d2a3e7ea82992b3240b24cfcf4913663f5401380d1101a2024401913b151e3dec163899f200d2a3eacc902d1faa3d24c0d88690486210484f40d99faa0a7c77e802701b2423c22f90971342215c40788d91ef62a36a688a5c81b33f5414f86331dfa009c08a849d0dfe036484f880d10aa3b6c11f91fd0c7e217a545c647056a404a544c63114d21bf4050909f29a23dea512c111144929de53b82450fb529de34b917b042d29bea6882c91ef6401c122860310a2085a534c033226e100a533d09714bb1bf484f493b856a0ff4c6f847489d326cc27490971342214442b913b101e23647bd94d10582427cab8902c89d326cc31d9599205a13a4068880d10aa539c1219183200d13a608785291ef613a449d4a49822a126ca7748119faa3bf4019849f13de0a7c4ce88af0486204480388d9147b0b1c7bd4a3b8886100a517c65d04e24c1a507c513141d28962218a24944f0b3c7bd4a25893618aca7749b3814602844d94a118a5a423c08a849d141f14645bc4a0d8c8a4f3a4d9cbbd1ef524fe24e849f211e20f62309086830f326c58b883d0a2e423c296893f1886061c23689b18cee425a0c3cc431936145c8478efd030e0adc15a8f491faa043c12189859ef61f6e1639006830f3bf46218c9b0fb63af475f909d09421e143d78fe52baa17840c3839f130a3d241598fd523fa0934994905a930b427405d849f1aee0aea0c3c2a7055247f47a4845f030d24fe16d883c92770b1c84f885b200d24ce84e902d0d2a08fc14b827704d2097c84b82bb200e47c432a91531ef52366050810f01a11ff6134826b0ff922febb38c8890fb21f41d283ad18f5226e14b82e291330d0c823487d98da0ecc64447fdb08e425a3edcc770ffa20f43ed887d190a07f426d82db195e4b8c621487d85ba20f2288c511170d1f6e294908f2c021f6a439caf317ee01ec5dd4845822e20ca420c2c9200d20fe0ba89328ffb1ff463b8c2f186a321241ecc5719362c5c07280cd1e911ff661787fd18ee4fc465747fdabc21ff21f2c3e51c8920763978c828ffb30bc6568c9b1b4631da3fac52d211d1f6e5c385291cb2143484747d184c2401a3bac2c93121096612c8b7b1cc1128665686bf19350f9635f8e3084b31b0435f8d9e835b182c30c86d882cb53b426684c90b76406a0a0cdfd0e5e380208bc2972baa42748c99744812f050425081ad030a045c14b80970fea4ea47a480c916b1025e14b83e511322d640648f4901ca528c04b414189420edc0d68117030a05047d381650bc21fd414b93a91e9203240fe836720b61dd4b2782588eeb0a5caea87af0f662d948bf86a907ba2e8a39dc6c31e85128625081ac8a0f3cc47e18299203912860c2844d87da07f21e8cf311f860a7c82a43b7876e11340d687db1132045c0c2829716b203247a480e5012e0f44a51409796b206146eb80791dfa00ec04b80de889b0edc1f2c0c51b990ede08b81ad030a1f6c0a08fa70fea0a5c9d48f4901920edc5c8425984b23f521e8c7f527510ede9cd8b8e863b0edc1f2425984220b7c59e41ad863a06d412c8117035a1cec5ac41ad863a06b42508258863b045c1e88d11052e039418e844d035a141c67083d306aa03d479885e10dca0dd47cc8f188a0f06b40f8844c87a311340d683d103e22c9a1e8c31d089a06b408b80c90bc60a5c0f88ce111b203d437287d110390c7612c8117063a1ff422681ad07a207c468943d184b21dac08b831d1a220a5c072844d035a20f46708d070d8a4e941aa893f10e63cc41ba8cc104220a9218ec2590a0e2d645c783d1076e11342838b59063a2e3a283c44d035a096408b850703e21dd46894507822e113412c8507035a0c740f88ce0863b06b412c8117107a0f4c18e80f4907b07c40d6431d8e6207841aa93050b1224f4680887d294604cc18e8211103b0b7c66047fd9a222a3c0da88448fa308441b297ce8dcb164492794a731d9141e52e8506889b045c14b844d01ca2bf406483d70359113657e8259022e1dd45d8811715fa03245f181ad089a236407a444d95fa1f4460c8259035a14dc2f1844d0f0a54041dd926d181e17ac600858f0dca528a3e8c259022e03245f181ad0e624c144a088d7254a03d43989305128221040e5813329462ebc60045558e42139e099854e835b07e408b84e7018a06b471f80c51b9a38c406788d8835b09642aa80c517fa139c3e887850be6070c83d80c515420f140d68c0d0e7a02dc72e47d1822e0a5c27380e5018a38c406787e11e91139e0fc811709ce03146e68e3f1f2a2dca273c117018a2ff45b984e70a6e09642aa95e5091238e49818c648aab03142aa8dcc89cf03142738cfb036a3914912825889cf09640628e451b9a045c3e88e3f0292139c4a0884119322dca3e8c0c517fa045c12c87df018a2dcc0648e5f0b2205ec2f982971c8a37347a492151afe17140f783a307a11dd60da873ba192) (q (ReplayFast.packedGroup 6 0xa5c15b82ab1e9240b44d986970ff362644ce4117a13e42743fc8117127e40b414e829b1e923f545428a2594ce427249fc297213a24fcad780d89423092482d898d063e28447d3493fa13a3f5414f846f1e911cae02c86330d1e1254ab5885d127e229c32c81ff07e200e420388e12b0614fc395870d060a479485041178ff20a5c84f909d022e2894816829d1e922a1406c4a259dfa427406c82bd200e015410080d1092a2a14320826b24723d241169131004e01248438fa707e20b047bd810f0142034c40687ed226a1facab6914b024a091c85090470642416a08bcefd213e42747ea8a25200e036484f8659048642743fc829b205a0a7c7a4802b0c6603441608f7b2b0655b442e8117127f421c25c893e822f229c182909d053e3d2431981ff0d1e12541f886ff080e2384847853f0e561c3425e90a1022e4792517c0ad04ea416c18993a91f4d289684e87f91faa0a6c15e902c8ff3427c84e87f901b1267601891668ff3427484f80d1092a1fe4542864104d63d244ce8efd27b6430481680a32ae221b440780d7005e00cc7d390872cf6412c23385df250a026a4ceca851e92427c0688495004e267413586410d1e0af41539007045a48e44199131040219640248247210e3e9c82d83f10c620cac18f90a11423411c4f0d14b0e1e512a4ced89f2059260e4c180d68ff3427c84e87f9133a3bf24cfc6ff2cea423a4cec93b127f1bfc847493b84ee59d23fccfd50c66427c01587f91e9224ec80382c7057a3dec816959d11b11fe6319909f01a22674816893f0e7300ac3198495058e09847bd886910d621bc42a91350ff2086c37f8abd060a423c3c984b9210e101c2018739087a4f7c850499d8c660af449fd0071277090cc884827aada5ae406947db867e41f23b9c05d013113a62368a2e84cb01841328b2688b7009c050981b2d4a034a0c3c33f20b5036637e909681a303642748a8b01b21c147a489b31faa1dcc847845b01a21f6c84b8187053240b41608f7b02222894843864527ba427c87b84d71625061e0688773211e061c2898c508fb71dcc847845b087a3f5406c84e90e0a3d244d9863b0de25664843902d05321f6a068c773211e116c21e8fd501b213a43828f49006226cc0c3829701a2203442a87db210e1bc484b862d29ca091480382c916b11f6e31c849b14d11dce7ea80d909d21c147a4818709f214b429484590ee61b743ed8b11160e0a6481682c12b32190c94d8b15286623cc48a96130dc629ca3edc0d91faa1dcc36e84e90a5a118484387051e921f6c14c80cd205a5664321929b214217942a08fa7007a067c5d2955530251f6e3b984e9030e03642968461210e116459690970a5213e43828f4913661abc62887db0dc61c1c41389188fb71b7484f87db09ee60f42d885c101d21b6a3edc2c114ee40b23b9c4e9030e03642968461210e0fc459690970c5a14a426a843d09f21c147a4803103fe26cc14b82ab205a29bc84f86510d2e29dc7bd886910d621bc42a91350dc2239cb7d84051b5e1caca198773123623b418685328d7306a40fe44e981b23bf427482b50e0a3d243ed908f022a1ae421e893b210e44c41358257212e218c80347db81b213a432382b52cba1b6c34e87db261a496492747db81b213a432382b527ba14a436d869f2c6214b421e887f0d46425c3828f491dfa4f842c9899d127e218c3ed493f81b21c147a48af71dfa033403b893f1879267627480d9056a21fc35190970cee20cc49fc2df03f924ce380908e89d33bf406c81871faa13a484789331e9226cc507843d133e421c31c8a4892671c1406c44e99dfa3f5401580d90e0a3d24296843d133e421c31c84e9052e0a645479175205a190c31d82c12142425c8fe8f7b30362004429985330ae0c14a468f1b1f4d2046015957d13411c1615b80e48d7344fc843849b088a322a24ec8f3122a1c1222dc18708b614640c3445b8a26322a06cd09d08b63d2406c908f093a061c0cdc51f1621036622d8f49213a036459690970c4e066c7ea8269007e50648438033093e278461e8469087a2a2414b829d202640b432582bd21421ebc8038c9d0caa1ae4391941288d3026c04c8061200e092459d419b81b22cb484b845b1e92427414f852d087a24fc2308a89210d036606c845b1e923bf4013909d0a5a10f40cd8f7b021e2584588849f210e117c84b8469047e094c898890520b60a5c1538329063e23648168fa7208e20240928f9688d3009cc0d880110161b0c46c419ba13a066c54690968337036477e845b1e9242740c38ebd1d7e09ac1638a11200e117c2349087093e2c4461e8077048e2e7c82d819b3161036622d8f491dfa42740c38a1108b63d2484e843d01b2204484348a98dfe427a22dd09d030e039415482b31faa26148f8803b1266038445480af14ba423c4ce845b212e09144208b6488b7423c0c386f108b6421c2788499192e142c588499d960a145461e498581ca0acc7ea82a9205a0a5c77e8985211e019c471885122762674072829705663f5447188512276451c154902d29a2427c00187da96cb423c5acc701213d2cee0d4905a94bb00ecb2d902d05362cb484b852d08c2421c5378a5c965b11b4296446b833a0264235968a964f00ecacf4a0f8a3e283a579c703211d2b8e1218ae295bf2b7c42e4ae3857a401a033cfd51dfa) (ReplayFast.packedGroup 6 0x4f43e8909715163bf406884950eea3d244d980270592401c02a87db096e423c08a844901a65a9404147db81a2125408b8469027a2a2c77e87d1212e0b2444c90068fa31974351477595163bf424a84c5150a0ae4843909704ae099c3fe802d300e401c82d88af00aa63a209ec11708d23f5409e823f0592401c12295f3212d165601d819c8adf3f541218840827b3f54234811701a2125409e8efd0b2a1f6c816856f1e9200c414c899d101a215476d82170c5a421c84b827708ce47d22b7c2c9200e3f5425982b7059e3dec2b790970caa28ecc0a912a8adf1a6c31d865d04ee0b8c558856f2bc213c437d47558f4652322cac469022e034424a84b7097e421c7a482c3205a0a644ce94ad042d04f67ea811708d2034424a813d200e01543aa908f0fb640b43ba8f49053226742ca880d1012425c40186030c76197468f8f7b087a059c7d8905a8eeb01540158495098a421c31c8445080622bc40380830226289a3aacfd508d2034424a84b7097e421c7a486390fb640b414c899d295a539a234d09d0fa2425c5798117105e3bf43aa803f130608fc068909d0fa2425c4138f49092a0b3c1618f7b205a028414e958f10da203c3ba8033107a11a24c1c0d1022e42743e89097104e3d2416490070caa0b2480382cf1ef60b0c8168695053a454a417c7d1212e04f480380d1022e42744138f49004e12544178f7b0142043c069880d11ef1fb4475482f859e045a3aac7d1212e045c7ea8755048a21023aac0d1022e42743e89097104e1d547a448278c4e1254161902d04061a544138fd5008a0acc417823f2cbe08a489890a1210e0fc416490070caa2842417c8271faa0b0c8168695092a23dc77e82c9200e195415982692262421cb3f90a10592401c161902d31d60b347bd80a52256217443c88a7050a452c1c18ba3105e3e9a47bc2c9200e2bcc24a84b911332c0484348278592401c12282c9200e1954161902d05361a548a98a268fa3427408b80d10cba04f4803838f1e92209c34287d1022e0b0c816829d0146034424a80271305209e0688117027a401c1c78f49213a12547ea829f0fb6628481647db8586045a3e8cefd09d2119c266477581460a7406b4755892a0a7c8558857101e26748b2438f8cba427424a8a851faa0b0c816869505360e3c11f877504863bf41678f7b00b2029447b886b0eaa6194843475580721f421c7ca851faa0b0c816829b0cba0b3c7bd860310a2238c10b8efd210e09dcc32416785961f6a09ec2c9022f034424a909f022e04f45458efd02ce425c1c79007049624fc7a489b3004e2c04abc908710ba12dc405908f022a034a237c027021e209a1c7c167212e045c09e8a8b1dfa0ad4068849504ae0ae48988f49210e611c4d9862b29de043c51e4167822e04f45458efd0c8e0ad484f80d1092a2a1413592391e9208b489889b3004e01248438fa707e2059c81682030d2e0e3c803865900aa116c42e9579048e416c897831f2142411c31a89e088b7080c1f88879114e1fa4142914b024a0e0c85088ff208d0e3e09e8117056a191c135940082cf04f408b82b50c8e09ac1168009150a3d245458efd01a2125416082bd055e12a47bd90070bc61e1444c87b10d1244bc21e905b048e116a09ec117213e03447ea846f071e425c09e8f7b0582292209ecfd5071e425c52e9007048a18b40ff8117213e034424a80592ada217440588a714763d244d980310eaa034cac18111060a423c25b908707e2101c3f4853f024604f47d3803d02cd28ee3168495097e13148479087007228ea52ed09f071e425c7ea846f022e034415e8a49a05a0a647a4893f897e24ca3aad09701a2125477e91fd021e116c2249847096e423a1c7c46f1faa24fc08b909f01a2125431d8a49200e0e3c81682991e9212fc262908f210e24ec77e856f04ee1d5452e989131d63dec26b8c3e927718e401c824300aa1114c0b956a871f034408b8fd5127e11bc5249007213e125435082c124163dec1c78f49136600c444c80d3101a1fb4ab6989104863bf41f395a29133043c0888efd1276423a1c7c0d10bc6045c8038ebd1d7e12cc158838f0f0a41f48b983931131292631d909f092a0b1c9208f7b087a0af48168299014a3d2425f84c5211e421c26b80390c72100c45288130ff2564477e47f980a6044c07c446f9faa11bc84b8a49205a045c84f869701a212543fc84bf16c9165606884951342215c40788ad133a601c2ca4a499faa11bc84b862d022e427c06882c11ef60af480382452ada2174429821729ca165684384c51e9111be7ea893f022e427c068849508de40b434b8595047e2924803989104863bf452e87f99e9226cc3fc4a5d85c663ac1ee82d89493045c31d909f01a2125416392411ef610f4434886b10da44d4407899d1e92131484380390c72100a2cad02d213e20cc13b82611dfa401c42d95791e9221742628853042e421a237c1171faa24fc84f80d1092a0b047bd8595057a09dc803883300b262442378f49136600c406b880d1012204c3e89087096e423c26b811101f11f4689a885503fe0fc431c84070fd6086c29f8123027a0c147a58fa68b2b3f5449f82c11ef6427c77e802b0b2a3d2446c880d0fda2b8c419956d0fa1165608b82c11ef6014c06884bf098a0af48479087200e044c2228594927f045c84f80d1092a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bf412580551ef6061c8478113089263745d7418782ce180c7a489b31dfa043c125805502ce23ac3e18861087a611c40c84b701f213542914069a00e061c03446a382ce0ae415b8d7f01ca3f5402384951276421a0c3c2cb20fa0f9c0c3406982ce18ec16f90071dfa3dec5f8909f0d46423c0348243048e3f5482d915f056a2a148978611230a482c898898480d3135c089805502ce55e4430880510322ebc07c8445014a26cc843902d00d23d22351c6a317ef059c3018f49021e26cc02a957910c2201440c981b01f210f426a852a97e3059c31d82df23ea2fc487e82dd27b92fc632e869b0df60b74af08ab08c0712fc38245ff82ce1ffc4009147114e08d42ff8403092a4f74acc82970c0640b25d7c1671a3e020c7a4802b05723f5236ec495089201540b388eb160221848438805098a347c7a440e981d21b72544ca89175d055e0ab891e97df0c7c1bb4be39ec60a647ae4b9f973e3b425dbced91dae0c347744a51805a2eda4f6ca5113d92ef60628b3297770c4c8284bb5a812601a5d8cfc103912ebe8448ef3088e41fa5d2d2ed0e3e43625cfcee705323b625c8cf1f1e823b445808f3c95ab409414c8fcc94a3031455049858bc629442fa49018ada06c2474ce93120239e2074c69911d216c42e080e891d31b6c454c69f0d31219ea9a90e101c9209e7e68f4105324092342cfc7203e0a6479d41678d0a0af40b34739853e3d22342c739205a42740b3868515a9094e12988a88d0b1a5437e86ff212e423c33182c7150a1a147bd8f49087a117c052829d210e0a0c43389ee8e73059c39c909d04c2425c37e8ad48e7340b484e8fd505361ce4892816715aa1ce4816909d1faa209c0b34739a05a42747ea829b01a203140b38401057623a46a58ad505361bf437f9097211e099477e8739130923a606880c5205a42747ea829b08020aec0b38ad5205a42747ea829b02ce1bf437f9097211e099403387391df9209e1f3905b053609341638efd1ef60184a9e88691f4e21ac18988e8871f00b40138f3c800f001c00880de82cf059c16f838e82cf209c7a4816701a2031484e838f173e2e448164b9fa12e427437e82c3213d2e4614e969e904f059c06880c5213a0e3c41382690076118c7ea902d05365a7a413d09717220acc37e909f104e03925c8cefd212e401c11f8fd50dfa1c0c84f908f0586209ca68902d11c63dea0b3c0d1018a42741c7826b1faa059c7a4829f2d3d28be28c8b7282cf0e3c8038a2f04ea059c82d4a2f84d63f5413b8efd00564274319823f1ef6238c81682c30552427c517958291c70a6c4714b8f8aea5e0a156c0ad055a4e7a5c5d0232ab63cfa06ac0a1021e606c06a843d092a14b25bdc77f29ad2d96159939e966f10f4296499f859641da409c8130ffd238e301885111c5018e02f8062833b06bc0ce9498907b0a5c06f438f933e0e3c5b28f49200e42740688b37052e0a9c816869517163bf441e90970caa454c7bd86fd16f52e2e16e8b8a966f20cc89880c9019e2cdc360872b25222cfa5c5c0d1018a0b8c5998297054e02f4087902d1ef60e445bdc2cf213d250e21e867512852d96803899f071e3d2484e8fd5053e20cc15d90ab10a2451c1608b6500b23dea5b2c2c32ad6427a4cfc38f200e42743518efd133e2d9441e9097049222a61f3905a907b59d441e88a9211d2d961c7900716ca267e7a486a31dfa42741718297133e1ae4153905b205a092405186950506425c4358689226a10f423389ef210d267e84e8fd5057609141619097133e427a351cebf1d7a090c12582471faa425c82d86a30cc2197c1f3988103f91dce01f84e908da14ac04c87732c912de639587b2908b24143a3930c8e5716cc9e2449782f607ba1c7c38f213a0b0c84f9007015a0aa423180e5273e011c01d82c1092a21147ea90871dfa3dec58082430e56425a1c7d09d205a125c16e902d200e42740728b791faa0e3c14d98eb1066090c77e4b79a13a2a1484b882714490e3e8169007213a3f5414d8833312209141ee9097071e0b62422c7af0bc6597c5bc88451fa9125e80380d101760b8c14b82b31faa125cc4882430d723bf224bc0c51a962ccc2e8851f316e125c301803510a225fa5bccfd5200e3afc75e98910486091477e90970b2a51440d7976a96cb0f9cc484b3b9dce3bdc14e8ed0947b0b0c15f8a3c95e73c1474d4a3dac8628f2234c61f07f621ec2344ae3807657f2547d01d20aa0a6c7e14a5d8a3a3932524ca4914ba414c1208fcc951b3f4414d902895132a2484084491de12a2622184451de929a6534909094ef3b6477b829b1dcd297652e8a48942328448454a73a03e3f1c14d907694bb09241228fc2918729744614a6f9eea3c3414f8f5c93c327848004a699f9a0a6c8124a5d94ba09141258ed894cf3d7414d8f6294bb3f3477a82431ffd29267ff8faf049e3fd251ec6a90fa528ee8458fcb053e3cfa513cfc905364082508d02305363f2a4f0cfaf05363fba4cec0a114d1260e0d581990aed217e81f8fcb061a3e7241ec64110bd20be0bf81ee901b44d454a446f814211ba404c49f17f11ff68028ffb0a823e123edceb91d4e150474247d1a276000a235c061007611aa3bac6510cb23ffa234c3f91ab504f621e841a822f085c84140d1822e11a409e8a8b1dfa1f4484b80d104962102068c11708d2) (ReplayFast.packedGroup 6 0x4b6c575418f89f214240c78af89aaf014c2e881cb03a200a46554bcd823a094c5e64bc797e619c45e3491fad5a2b1499b891e9707148498e491f8266247c5c14d41a5b6350248fc91f01e92d0696d8b40934f269c07a4bafa38623bc8dc8baf0ce2245c5b44d3d8ba2032428f931e9a5f144cbef4d1f82f65e5c0a9815901fe45f268ac17b0aca15c44a680ff010e1c9a689c57b0a5e49141a08d169a230d347924d0d8a1215ec33a8423089615046c74d078af64b5a680c5e10b1e213a67ec58724992a964f880c5154930ce61980c519fd2d8e41d8b6299f32bc45f48cf92a6e23f267ccbb915e238bc5f44cf5968220ec6234ce78af6339a617ccfb018a30ba679c5b524d532c672480c5196133be70098bf181a03ac7208b4d1c75339e0a18ca0946306d45184ca1b0465b8a242c58519421c84242814099c32c843388cf094631b045188797236204d2666c57b2b013296106820b07422a02650c5cf234128c636080cf0a264efa497c135037628c2432c865125d12160ae859127ee48441fe8e051bf10fd61fa853116450e266c78e28868b222c44a84851a1a21ac141838b07120d14b4488bc993f0ff4c058df898630314b698c30992f4b6c6a64c2dada6307a5f8c6c5019e17742fb88ef118246e49b193a4936f05745f848478e421cbc6164597936e4fac390872f108e03d48ce92850bbe165a632c13302ba4c3c07a4c3582660574985816b01e919c62ee8670985b47a407a4c299b1e2d8241dc5dd1076549a60dc58f1bc916ae2ec85aa98335c5407a4c0f836a0ec48ef48ab9156549a600d6ad1a052fe63a48bf78b1e36b25f8c5df2df92ed628e807911be22dc9148bb48ce31f1c477919d237219c251ec0ad14790636a9392ff0a3601e447888b7245206325dac18d26e52ebebf491c296b35c64bf34adb87fe174c56d4b238ee206ec44a4b03848a3b9256dc42321fd2ac60cf91108bdb17b40ba912327d528be0de8c6c93d719d485949b3994a031471d498599fa0314618493f99e655da499c47f0dd22b6a410c821024122660a9960c86fb166c1be485b90b20862420d28d1665204e67c80c518591f0e5af80c516151c1659180c516051bee67a80c518511b765b580c5161d1a8e2c492748d370d4c62f45ff836a339a271c4e325c91636304948a8adf2c5439a8b508aaf46e40b3445b87fa116a291c58d29b5116e46091b923590b8e286934484a71434c1c41e986be27aa0c3c0ef1905059e2ea945881f703ec78881151efd03ee089810f1ea903460688f2902263c2a068c10f022a3d92033c16700ce0b0481680d500d23bf4163900701a2427c0c3908f0d4603ea0c3c0d1213e019c163900702ce0b0481680d500d23bf430180fb9e920b8c42d82b51fa9034616780679dfa3dec033908f01a2425c5ac80fb0592401c125825281a3019c8478efd1ef603ec03480d1018a061c84f84d716e62dbc87b97b0830f3bf47bd80fb01aa01a406880c502ce061c0f4438f8a262db20f4c65d23ea1a6c55892032f924d7437d40679dfa059c06886031e92009c7bd80fb01aa01a406281e9213e0b8c599829705560ad4033902d092a21a48a092ca83d303540348efd01a203140b382e3030f2ccc15a856e81ab01a477e80d1018a059c06a80fb1ef607a40c3908f300a045423a8f49098a54620c3c167030e03520f4cefd01aa03ec7bd806901a203140b38275071e423cc0281151e9207f40fc81e9056e02a49d4910e871f059c0c3c06901a203143018f4901925a7a07dc89902cd035606a82c7200e03ec8478187213e0e3c7ea826b0e02425a1c7cefd047e401c0c3909f2af2218440280fb211e015403480d1018a00ac5178082830f0b3c06a40fb9dfa01540b380d5058240b411f806901a2180c7a489b301f6425c167909f10c60e44c2384b70aad03ee06880c500d22dcc2e881670c063d2411f8efd0d5e19b413595e91faa2dac14c845f2b4e421a06ac0fb200e098484b8187213e24cc0c380fb200e098484b82571faa18b477e802b1ef608fc0b380d5205a0aac291418781f6210206ac23f01aa3bf207dc23f01f6425c77e8187211e094e22481670f861b743828f48830f061c7bd40fb9dfa3dec029823f00d209ac7ea802b071e423c129909f09ae55b44308805103201fc07d810d830a0432129cf7b22ca0e3c8478efd04d63f5401581670c76014c11f806901a2094c7a482b727ba131484384450bfe020a1c7c26b1faa059c11f80691dfa03443018bf71e92427c8b28253818a0a64b4f406980d20b1c77e81671ef622641c78efd08b6094c84b445b80d2460c0b3438f9dfa01a416f8f7b127e427c1c7909712660b7c16e8efd00d23dec49f909f071e425c0b386031e92009c291438f80a6059c31d9241087a0af481680a5071e423c26b8baf10261fe21c7c0a5087a059c31d80530c06117c7a49087071e606c3ff88012276034434b8869052e0a640678fd508b608b40248fa6927f0b2403448998226043c84786031e91148e77e8f7b00a6059c0748495096e421cc238bb481ab00ac0b386031e920a64a728857101e201406a4069a00e3bf40b382df00d2425c291909f130a3dec160902d11323d2415b893f01c9226612580d11366216c1c88fd5052e033c8988898930b092c02a956d17ee21848478805022611245d74523859e)) (q (ReplayFast.packedGroup 6 0x163c91e8c048a9704fc1dd81e1038643ec2a580750f0a0e6c3e388ed11f2208c2d490e705fe4e341f690ec8a9704fc1dd81c303c21e141ce80750be6174457783d306aa03d483d86ab21f61e140c787072902152c57a45a98a3e2f320f0c5a903c210ec60e41e18b52078435d45a980ea2f9c2d48be48aaf23ec2ab88ee8d772bfc4dd89b9183a04fc03a81d70f8e23b447788f92396467441186bb0e5b1cb403246bb8776070c35d472d8a3e032408e8d5702411aee143947b12521da487393af021630422d4c76b00ea2bbc09f83bb03861f1c33888ed178a472c14393af125235845ef413f8b525de409f86bb08762fca35dc1bb027e16a4bbc872d32121aec2e8876f18120d5428f9481247a1c84bc4476fa96604fa396d4b315fd1aee07a81490f6e246a2d4c6bb0e5a2fd409f83bf15e21f1c47888df00ea17442c281e115f21dbc8588bf321ce16a439085e1127116a60d985a70b5207bc481810b17d91dbe47d88ef233a1744c8481cf17d604cc3b794a317d11e3eb78928102391aee396813f00ea17440dd88dd3212254c1aa858511f623bc478919d11be47ec3b28133294619d435d476f9b1e0c5c91e472d827e518c07a43c38292302a09fc07517ae2bbc39680f5027e01bc1e1977917ca4bfca9385850e4223cc6508ad7122a04cc5ee921109a615945ed87d70dc64bca09fc07515de2f5c5f385d1027d1cb603a8bd70e5a15ec5eb85d1249a2f9a396d7792e2a2f921a5c0f506964434a1941e18b0a07821a5c5d101ea526c3db834a8e0f146433a8f2c8d772f6c60292df17d11ac6371870680eb01d40fe4559a51a34da29ad88d20b5035606280f52516050c64c40a78366642203bc5152a6501d616e8077014e147c1e1801b0f8e23c447c9229104603542ac807500ca032408e812101d601e4358853506de01940648e0906c24cdc07783ed231a3eaa358c3c300361744bc38d3f0a6b0fb445d40758f8e23bc46891b701de337c3e388ef11a246dc33888f12452237c460851f14721c449ca919926f601d46c0872d0e4619bc8c68c710a6a360a2acc3c30036337c5e340d5814e1f1c47888b711de46e48ce88ed00ee147c1e1801b0ba2368403282390ee251bc98a932f0f3602ec05e81330e421abc35d86b10ab25e1c419836f2c520ce480983ed01a915662f3899917961614b8a8723179e134c2ef8bc92f5e19d41fe844b0ab222c455840a785ba029c03b82df0786006c2e8876f12da5cc455981c314b21e3c26e82f700e2188c49791c311e248a446f88ef11a217448db80ef0e924b6c56296ad02662fdc59a476fa38623bc8dc85d125b62cfc65f8832814f01dc053922b15e201dc05383c3003635641b7821d15fe161497f8ca101d31c840998338814f01dc1e1801b0ba22bac4ae8aff12b62bb42c286c12dc6029c47788ab15e246748dc92ab1566070c52c879702661e3c17b87212c52188a053caff16b22bb203bc2dd05be01da04fc5d1195501de053851f01d2470c47c882311e248a404f8881077e2e24064811d10960484075807900ee1dbc3c297312726070c2b38181073a0a4499b80ef125a265a3b7cd39266e2b14baf8d3a814f03a48e188f12452237c04f891f01d2027c0538881238623c491485d10ede0dbc6e996729563177459148ab8b9e22aa51ec591156111ae0558bb084c7098c23547b78a7e51d2188c3110f6d13ee27d8ada946f0d6cbe248e38486238a51ac2a91479236601388d8902703d44094a3384be2b8a2cac2730b2928369249044926b131450645e98bd224d24d3c6111ca50dee182837a8547147415149a393464c32363c49f0d8d251602a8ed28edf61e42c38b48814f470c478922911be247c1df80a705be070c3c2878f0edd22063908747134d1dbe8e188f12452237c96e96ad266e434459a80f50a971c842a540a785be1744bc389451661027e16e83bf17025cc40e183830ede147c07491c311f2208c478922911be23b444082df17120324338811d024203ac03c807700ea05c46aa8a35146628dc8689337158a029c39080f50266027c60d882e97031dbc0748b8105ba17445d786712f0e50325d7c0651b42387a5c0c2dd0ede03a48e188f1245223bc8dc82df1702245c5c4c1a710652e062e880651b425e1c69f476f8ba21dbc5a0c2df16811dbe16e876e81ff042c03880fe969349344b6d2db16611dbe07491c311da472c1df80c50ede2e04032896d0ed64ebc3dd8b490dc6042c72d94f321ce4e4c2d885c109124a2c0c08501319a14b25c0d1c311de46e42e8891705be24be96d8b3e8f1f1e3ca05476f8ede25145a2476fa38623c491488b711de46742e88baf16ce06ec60b892f039e2e242ef813329461dbc5c040e985ba03a257cc7c711da03ac085825325b22fb2074c5d101d24b6c16f8bc281d3356c5e082df01d1265e2f0927881d30efc3e388f9104623b428f8bcd11e2237c2e8991901922ee40e187852e624e4c1ce856d0ae615d4149858525b6265c1f682bd058603a439096bb0ebe19b433540e994aa1ebcaf280e901ca3d5a0c7c5092a525e2c0c74aeb95d619dc1af8f2d0a121464a948af928ba2bd25dcc7c711e6245428f85d11b4233e45dc97332eea1ba45f5945d17d92f36075810b17992f062e882df1ab62f0416e99189783174433892db1781356e16f8d598ba2) (q (ReplayFast.packedGroup 6 0x3cb439287330cde05ac0e8813b017602f41a28b831b910d162f48344869703141e98b508203147c1c494a31cbe055408041cf8fca019a0d3c58501aa174406297b10bee23bc8ce81a70266633a0d3c075069603bc2c881cf0cea17442c280c501aa5ec42fb88f111be05ec9d9852d071e1784a84834d034d0e3e3f2908e8697073c2e8813f01aa03142c297b10bee23bc46892a50a7e152c47888b7037601d40b58d0d09b637220e7c5d10b0a031406a97b10bee23c446f88ef237223448ce813f00ea371492f92a5216238a4077872109ce47ea0d3c59103624ecc51e41918aaa073a09fc0750376069c924834b027d04064bc8509071204045b7810721f904fe03a81a7249203bc0c88585037603540bd85d1018a5e5c09f834d071e36843e3851f080223bc46086ab0cee4b646a794810efe1c844498d45019651842a0910309b6351a355c7c711e2237c2c28764871f4b6c599413f80ea05ec0c89797034e4924077858501aa031488787f12c5601b404788fb11e2237c4208da10a3e100409f8677143e4b646a7838f1a8a032c3558a52871f1dfc50f8893079615e4b4b8204827f031406a858500ea05ec0c8979711f623c446f88411b42100428f910f011e069c92480ef03760e0c2f9838f0efe1aec39083350672224cbcf930d027e5d8c6a280cb28c215048548f4f0a52629426e46bb8b0a1d7a1c7c8fb11e2237c477919d01de16143f1875f0e42633c3d785411086421a080c4f90a3e14241c4847116de008c08090fc834f064406a80750fca069c0498066834f064421e85850376035403a80c5034e04cc0ae80ef261e2dd46a68da10f8e147c33b892126be23cc48a86bb2e65069e0c8858501aa174406281a701de528c1c485f711e2237c94680c51a9a25446a243898a3e0e3a0d3c0d50ba20314b8a8c968323069c09985d10b0a031406a97b10321069e03a8389249203bc29781a70efe1c8c1b9823f0ba2161406280d52f6217dc47888df11de234446088ed03760e0c2f985e70e5a1c84a4b9655028e1d344258401043a0cc4afd979f0032002c0df876f112a11f42e387a70bc61fd23b7c3f1018a1de43bd875f0cde19d43398a9111ca504c428849501964d8c4bf852d01c23c723a6c5d11b1e1b72396c07507124924077872306e617442c280c501aa5ec42fb88f111be23b40d396cb067210044168da10dba0f2c26d96091a262dba1c4c7230ba2161406280d52f6217dc47791b901aa01d42e880c50e5a1004b658721265e0e22396c0c51b425f9c5ba47238ba2161406280d52f6217dc479891511e2237c0d386892d9a1c8c3bf93890e5a14b4844472d8bc61eb43da47238d121f9484b41a780ea03542e88585018a5ec42fb88ed23961c8c0d3884b08025b2c3908d8f121e38aa391c7e3018a1a24b6690968af31d643ab90d90efe535c44987c90af11aee385868f0d8d1aae07583cb124d152e0dd85d1018a333424083c31ccd12069268dd0869704cc0b541e1841a4b120b5c5d1039e05ac73341a7a4762dda0c7c43b1c3d04fe3448593316103560f8807583fa04fcc5581a700ea035409f91c311e248a446f88ef1182063c0e19779069607840b8937b266e1c441b0866d01ea01b4a5a858f27c237841fe980b09ba37a21a5c13f238623bc46891b701ea069c03a97a111e248a428f8ac506c204cc1a594f507da419a1a5c0d5031e070c26e41a780ea035409f91c311e248a446f88ef118223b4bbc85d116b64344388948300da4344391937b0c5219b40b8896f0b0e5ab43378b53231a163c5aa93e10d7e144c240969a831f04fcc55813f00ea0354bbc818f27a203d416e81a683c354546ec41a7a38623bc8dc919d034e01946b6932f296e1c846b9920d0bbe470c477919d11e2069c5da8d70834f17443388be11b81063e0c78b5a81ab04fc0d383bb038603543c2839d073601d49e880f50bc20fb4910938d0582439a0d3c13f0b0e470c4789229287a174403a813f0b0e07848e188f1245203540d3854b0695069e8e188f12452545499b81a71bb5152e2e88cfd027d0d2ea8a93371b6e069e68080f481ab04fc2c391c311e248a4a1e80d5034e04fc03a8b5b238637d453c8a7511f2208c477919d11da472c0eb872d03860efc60982870ed224a49d7947721cd035609f91c311e248a42c3943d034e0d2c03a82dd01aa19c46be40d5877e01d416e813f238623bc8ce88ed239623c43b587bb0dc6152c08593931cb603542b385b1109d152e8e188ed23961dac33893af1ae90d2e09f91c311e248a42c3943d03860efc09f91c311de46e447691cb00ea2d743b5891716860a1c49493af21ce042c5ab41a7827e01d40d391c311e248a42c3943d0b0e17446e0924d1be907865a7924d16b9069e09f91c311e248a42c3943d03c204fc8e188f1245201d40d382df1169078609f91c311e248a42c38075287a063e8e188f1245222dc47791b90b0e2d3c650932f296e339c5aa80f509a6177c6c5413f80ea0784037813f038651ec1dd97790ba2063c3e3851f11de23c447c8585233a230446f88230d560d2c2a586710192301c3c790b1039630242b38e688d572f943388bc4831f2bfc577818f06aa5b822d4c5370e99152e21d806483c304fc1dd81c300ea07843c2839b0a962f9c1e983550b0a23ec07a88f10bc2237c858872129fa) (ReplayFast.packedGroup 6 0x81468987590eae15e46868fa921c2059203bc10101aa03140068b5f0f8e23bc4688dfd254a36d447888df0a3e161403a8e01268204cc04684db00ed02360bd97970ab101de0a087e51bee14ac4f5400d801a01d40bd810101aa17cc2e880c51556380c3f1808d03861e1408c851f0f8e23bc47c919d1046057c721859120f611f403b8e3531a210041e2878e82bf035400680c50202380c03a8c0d01aa031400685d102322aac0808e030f8e23bc46892a51ba24b6c6a780752c1e23c446f88ed0a3e1f8c556817b02be164c569415f9c7a38ac2958d13078a429a08cc0d5001a03145bb40778bc217444678515019623bc46084a307fa11ec2a6400d80ea003408c815f0bc25cec03b850f0f0a094c0bd80d5018a30346f78155294653d41c4834a82bf094c03b80750a3e30340af4253823201d4006859300ee1ee406a85d1018a25e404692490bc25cec2878253092a0d140aa920f16a21c841aa838929010d164bc8ac084a7143c4bc8b6d24ba62fa08cc07500ee30341e1811900ee03542e880c504a638dc09a847f119e61e4477840111825a8a129c119219623b41e1834500ee1ee406a8075018a14a43f19879317e100407280eb01924b541298e2c87871ee406a80c5011a2a7486588ed23960f0a1a2c495026a046486588ed23960f0c03b88f9104601d406a80c50a3e0d121e1c0770f720354062808d154e4d5cb9841198f72035406289790231003603b8075181a00321a5c0750b2201dc0af87850f7203542f980c530f2100490a80c90fc63d5a006c00d01aa0314bb8815f0ba217ec47c882300ee01d41a2d87915f662fa0afc5d10bf623b403b87b901aa01d4062808d153262fc0758834801b01dc03a8c0d00ee01d40bd807102be1e14006807702be1e140e187b901aa01d42f985d1018a046483d847d16d62dbc79788ed11925ee4c5f415f8f720354062897902bd0036006801f1bdd01de03a83c301aa040406280771bfa2a043dc83450bc25cec9248db50ba20d2ca9288f111be23bc2c2817b0a3e113cb2284851bf2032c22887210ebe52043b3866d069a1f2a227c51f2a4a23cc48a88ed15062a043dc8dfb089e5a7441a9733074603ac69b8907124d01de08080d5018a12046fd85d10696549447788d1254a36d403a83c30b2623e4411919d02f612146fc8ee302665e5c03b8d111a6d1216a2e83c28903040406a80c50ba2549447788d1254a36d41e188f111be23b42c2807515022a0cb4e928d0746347c69b44518b22153c8e6813307fa4eb21e1c34b020203540628df70ba25494479891515021ee41a2851b0f721f8c33a8d8f0e421eb43d7438f886e021a0d3c07b08a101de03a817b036201b403b4119823203540628b1516a215bc8d7411980ea0d2c6068075069602343c980d50ba20314bd4811916dd064603a81c3317e0f146e541198af62d34374850901d6527c1d198d6811b035406281191c92023421d8dd0811b023406a80c50232040470187df071d023606a80c5023239240af952711f2208c47888df0b0a2ab40808e0300ea05ec72195eb26d24dd43978dd107fa04ccb0792b71a9e5e5c715851b317e176c075808d0442490c027411982be03543ef807502f617cc06281a70b220d140e198bf181a03ac0388deb032238ec47d850b11da23bc47c88c91182208c24083c31c52528c71980cb268e602c08c842107fa01b428184770e2615421e1c5371cca4ed41e18e328903035403a8c0d018a38ec03898bf01d605ecb0785db1cbe4a9c719419180ea62fc60680711bd603ac0e1859101aa17cc062952724f623b4464838f1b9212046e294a30322371a240c5371cca4ed46e383c388fa177ca7f878d0b8d0e3e03a98bf181a01c46f583c50b2203540bd960f0bb6397c1c780c52ee21494847438f811e306cb7581b122f2479a1a2c15f01aa040403a80c51c025a6493d84851b69069e0af80d5020201d406281a719de01d460698bf01d6035406283451c6e4a9c09a41a781aa04040628e0102825a6468d415f81aa03145bb8075034e164406a817b018a0d2cc5f83c5181a03ac0388b6f16ea23ec93d8deb0b0a23b45a888c92c1e176c0af8b6d09fa39945f88b6b08025b54b75434b820203543e141a781aa03140d38b76868b1dac2ab41a781aa03145ba89fb162906462e88e0a82d704ecb9a413f82665db490841018b0a06ec06a80750ba203140d3816b020217dc47788f1233a46e446f813f24be0d140c8990923f638cc09992bf2161064606a81bb034e05ac2e88585018a01d408085f711de467447888df027e46e492f8b75032242c21a2c5d1317104fe2e88585018a01d406a81a702d604042fb88f111be23bc8ce813f037605ec5a88da1251a10046958093068a371c56b94611b9e04cc2a7910f0e420d34aa94345818a29842c981bb294610249068e5f09a604cc0aa87211b9e07343af86d5091905ae0d3813f0b0a06ec06a807502f6174406280ef06961f1c1e1848111de23c446088df251a34ac049816b1b8e032ca308133221e0d343b184db0a825ac46e4416b834e01d409f80ef01aa0d2c1e180c50f8e23c446f8585251a34ac04988ef233a17442c981bb02f605ac1a692c082d703141e197151b9e178c6d084010daa06ec3e388ef233a027447888df14be298c476851f0a5e16142e885e70ec6)))) (q (q (ReplayFast.packedGroup 6 0x17e447688ef224e23040b58ce3036a07140ba92db26ce501c69980eb1bd23e3437c8de12c620b6c23e96a300c9071605e816b001a338c07a857b0ba2543c6fa416b811a02f408c816b038a1e2c07a857b0ba2006c2fc88ef233a26bc0da83b911e2237c1a581db0df22d1c3ab8375050e39721bacd731b365dfc6b841db8af617e447989150a3e1e2c1dc88f111be23b489381db050e39743ab8b4727c61b8cb9993750e5e4da46cd8d2d02660ff43af8dd506ea112a0edd22f1ae9071607a857b0ba2006c05e85f911de46740b589af03b60b746be416b811a0ee407a857b0ba2006c05e85f911e6245447888df0232003428f8671198a0a1c1cb816b19ca1e2ca3d958b038a4dd49b495f502660ff45a386e30df25ccc66e8cb514d60dd42278cd882d703d42bd85d10bf223c446f88ef237223b48e580bd001a562ca0740bd878602341c583bd2e621e2c05e81192c1e0dc400d80f50af605d49b380eb071e0b7403280c91b2604cc0b587f10a02023c887857507da58fa0b5c0f50af60f0c0ba936701d602341c583bd02d61be47c68b470a5a5f0a0b5c01b078603d42bd85d10bf223b489381b502ea501c47888df017a39445668acb251a05ac6af43c3817a00342e892db05be330a0b5c17501ea15ec2e8801b0bf223b429785e711b64d9c07680f1017a046433a8d8f084a1c84399872502d6019461a96ca82d7147c2bd85d10bf223cc48a80c90e16364c35a816a871702f407a857b0ba20b7c2fc88f111be0e2c9468d6a871700342e885f911e2237ca879836817b02f400d80f5036a15ec2e885f911de467404e88f111be23b4893852f0bce0d2c0ba9367280e03c439793691b361d7c46d866f0ce610b4a2640bd82320dc400d80f507160b7405e438b803619c407a857b0ba217e447888df001a0e2c9468d9b05b632ea05ec57b0ba217e447888df017a4dd4397936902660ff4227438b9b3633221a5c51f0af617442fc88ef1182032c35f93630af617442fc88ef2372032c35f8a571bbe518205ec5d10bf223c446f867127f9023607a857b001a17442fc88ed224e023405e8dc127d6338a05ec08d01ea15ec2e885f911e2237c08c80bd26ea1cbc9b4928d02661d7c3b18d8f07fa34a4336834d2f8e36da05ec16f011a03d42bd85d10bf223bc8dc800d0786562c997408d817a02342e880f50af617e40b9c8f111be4a3416f8d3e811b05bc04640bd811a04641b8800d01ea006c2bd85d10bf223c446f88ef233a26bc05e8173251a016e170805a82e715ec9ba872f26d24a3409983fd1b361d7c02d844b1b0102f62bd85d10bf223bc8ce89af036a02748dc88ed1192222c893852f0bce4e1c650877107ea2b5c9f7946f0e421cdc394813302761a4c05e833505ca0e2c101828310d621b43f586e1090e05cc215894682df303c07a408d811a006c07a857b0ba217e4477919d001a33c45f0806511e2237c94682e10dcd057e6c78d02811b03d42bd85d1003617e447888df11de467408c800d011a306466393750e5e04cc95b8d9b196e538c674414191e248a4477919d11da449c0da814302de4dacc5498c6811b00342e88be119c1006e07a808d02be511407a801b011a0504c43815f28fa2d72177c5e32e81057e0069463163d050604680f5290646bc07a808d2906050408c857b0a5e179c5ad93692a4e4dd41fe88ed11e204cc46f8175256e236c3af8763165e19b421f834d31a905060068b1f05de2ca204fc02d013d023600d80f5011a0464b0781410772057c3c5988705be05d486588ed0a5e15ec2f388db0842174496d834a871f1834234434ba19623c446f857b167e5aac4b493691b3628c43af83fd166a20cc3368593220e11da0afc5d11681050607a801b011a0464b078371001a17444b38b2b077a1e2cc438b290e5e363c59291b511a24714b2a813307fa2acc3f88501011e5efc16f834a823300340fa408d81ea15ecaa7808c821304241c7408d801a174496d82df1639006e04680f50232057c0a081b5003603d408c815f028206d42288891169d0506006814088a3518c6e043c3801a33541778cf082bf046404680f502be06d400d80f502320f0c86588f111be0dc42bd85d116ce1cbc9ba936902660ff44b68c29089f1d7c225c66d2f8d0f0e04680f5078606d4225801baffa006a225c0f50232432c47788d1089646dc578444ba7a22fca1e1c0f50232003486588f124524cdc5d64253801a2ecc8fc8ce282330464129434b974e446a129c08d2bc2094a1a2c67706be41a2129c0f5001a5c54594419187c6416a0b2c36128b502360468b6901ea076c046815f801a2c820a0c3d319a9023607a9429001a02345954119a85203d2080c1db01e9023668380f480ef147cc5b4075864e0c843f8400d801a01d43c5819080eb003403a84db00ea01dc2c8810101aa03145af87c711e2237c47788c10a3e16146fd808d249236d4bb78df72eda483464f91cc811b031470087e502320234b928db4811b057404641198a56423a03bc00d00ea136c08080d5018a00345af87c711de23446fe92a51b6a23c446f85851506329403a80770796347c2ac4077820203540628dfb00ee00345af87c711de23446fe92a51b6a23cc48a88f1116e237c476851f0b0a2a0c65285f30ba237dc2958675189a29ac2118df90dc6112c2f183cb07fa) (q (ReplayFast.packedGroup 6 0x1cbcb0d94708233311c5c995c1183d04066b48cc118864c4c6b340f1ab12311a076c5090a3e2c4a061c5cb1e49016e289805a814f0464002805705ba029c05ec37102ba58ac2c882df00ee1d043a4887b323d029e08c800502ba0b741b88591036a0b7c03b872126261614a9388f111be4adc67a883280ef0ce403b8334813f5cc4146409d8e8257b203bc3232ac1015e006801b013a161402b8d092a3a23c446f983711de467403b8c1705c2019204ec4d900ef006c2c2817311f5006e03b801b00ae0d24006877111561b04a9388f111be1614665928d05c232f203bc00d0036015c675952711de23c466888df198e1614006928d05c232da00dd1db013a06d402b80050ba2006c2c8952711de46748dc809f0a261afc03b80cb014e49ba04fc43b1b7101deb0f8b4e803702740da8057000a006c47d88ef0a261afc8dc961f17ae0d848cc80c300ee544204ed1db023200142c88057013a549c477809f19a246740da85d1168a31c428a926f0d7e029a04fc371000a05740da85d13212027a053d1b911824d8c88f805a813f25b410e96cb2bf61c840bc9797185102760da805716c60b746c140778e42163c02dc13308b6154200dcdb900362faa02bc09d014e015c04f805b036a01dc47d88ed11e2449c6e0817506aa501ca848e132efe3822053c09f013a016c02b8077087601bc0da87c711da449c0ba932d3056501c1d180eb1b76122437c84f70ae21f5a04fc09f013a029a04fc09d013e49ec0c740a79c3e016c03b85d12a9e570c87585830a161b8c704977b1c25027e04e805b00ae4c4c6e1409d80b62b2403b405b80ae003402d8cf10876335202dc057001a016c67180050ba2094c2c8858511f623bc478919d11be04fc8fd405b80b60274002405b80ae01dc00285df001a134ca598cd9031a2eaa02bc057000a177c08c928502ba1c84a51805b013e382202dc5d1001a015c00281190bbe4a14390815d294613640af405780ee00142ef85d102321644942815d0e42528c02b80a7036a20ec05e800d0ba24b6c02d40bd9b1e3602053c00d19d2027e47d86752e5a23c203bc09f16ce1614bfd88f111be027c03b8005014e5c945a740a7908e0574a518a3f16c1027e2c29435001a2ca40028077013b164402bc58500ad01de04e807711f623c446f8005231a5ab45b0409d95e201de26c8005001a01dc5d988fb11e2237c8c68c0080ef161400285df001a027447d94b309a601dc97f409d8b0a001424a800d09a64bfc650872102660274172833506de1a2445c83eb212d02760dd85d111f623bc8ce81d1237223b44458771029a22aa03bcca111e22eac66c88b7245231a202bd6411cd2328200dc90d2385001600d80f50af617442fc88ef00ae06d446892a5011a57840028077013a64246f1409d81ea15ec2e885f92876015a03bc01b0a3e03d42bd85d10bf223bc8ce8057036a02740a088d1254a23cc48a88f9104623c446f808d2bc2001429785e70bc604043c282dd017a032469e81c5024203cc078866f0cee19d404287ff085a643202bc0f50af6174400d85f911de2344952808d2bc200140068ce502d61e1403b8cdb00ae3314053947a80af003466d85d100ae24cc66e4077811a178c046816b0f0a001407a857b0ba2006c2fc88ef11a24a94006851f11e6245447888df038a19dc16f8cb480af17442fc88f3122a23bc4608add1a79001607a857b0ba217e447888df028e006c28f80f50af617442fc88ef233a00140da809d02820034080808d310e23cc48a88f9104623c446f88c111da449c29785e7052e032403b8d93024203c40768133027601b402b80e52a1e05d494688bd07e607d41b8834b0a5a14a421e910f010a027c3ff8ac30fcd015e07a857b003603242e8807701e203cc2fc88f91046147c09081b511de467404e814111e6245447888df011a1e1429785e70bc605d494688bd038a194c22080570fee201a04fca2b2d461b8c23e9636800b006c07a8143123617442bd85f911de23442a28721001a0404046988711e6245447c882311e2237c4608871233a1e141dc8005013e4a340b6947b0366518416d8cbc82db23bc8ce800d2b92072a04fc7851126076a002c51f0f0a00342e880c900ee073409081b30b4e06e40db8053073a5a8c13e80050d5e43cc2f18d0b1412027a002c02d07e21c2c150980703fe001204fc51f07e2174404f414381ea17442bd85f911e2237c0a18147a51a0b74a064143801a03d42bd801b0ba217e447888df028607d41b8851f02de051c09988f3122a23e4411852f0bce0a5c064807701ca0484029806d251a0d2c2968529087a443c26a808502da1ffc45e842d0cde195c384434b87da3d5a0b7c2dd020203d42bd85d10bf223c446f800d03ea0dc40b781dba51a50320b7c01b019203d42bd85d10bf223e4411851f024201b400688f111be0ee40fa808d0f0a45442f1813311e6245494681c50cda19d40b787f12f7e575c30241c58ebe589c385416f85be32ea080c08d2bc205bc2e8810105be3502080c10102d505be0b7816b85ba0234af0801b01ea1744006816b25b60b7c65b409f819201dc09081cd00a6027a0b5c57b0ba217e4477919d11da472c0068be12476334a0a4c0132239023607a800d011a0c140a494452b16246a05ed50f1af9023605e808d003603d42bd800d0ba2) (ReplayFast.packedGroup 6 0x8431080ff1d2d077e0ef89f10042005c007801d13ce57844ed89c32e02432a0efd5e1018a2a7c2bf8621154a0034502817526ce0636075838e82df26ac062899282cf258c062897c82bf1b64be6414f88a202f2072c303066902f615d92cf0035016e1d282e700b60f5203bc58500cb0e94c3982e700b7225c44f888b240a0e1c2fc40578b0a1394a93401b83be006c02b8077076e006c0ef807700ca016c02b8d79017a057c28140bd80ae016c03b81df003601bc29b80651af2492c5e88731149a293c2ee80c5080205d48de8d8705be20ccb9596cf1b3e248c4928e5f0bbe46e43cb87990d5e168c2d280bd1b32162468b8da50df25fccbfc40bd836a0a346d28b4b0a1a429203bc1df018a1004af081df00ae006c04b405b83be006c02b8d7907a6140c0728cce80af077c2e880c53236100200dc1df018a100400d805717a20d8402d8077199e578418e8db080ef006c0ef80c50a35016e02b801b17a20d840ef806524fa140c072801b03e9015e00d81df001a23ec47788f111be01dc032805717520d84868945b26f61c8409980c508020014006990b2946163c66586bf00b501de47d88f111be03142008005001a178403b8ba926f6213c2c7990a80ef03142008005031a23ec47888df0b0a553c5ea945726f5015e0628401014e019200dc01b03be03146d3401b8036077c06284010706015c667918103be031420080772bc2019203bc01b03be0314200838300ae01dc05e85030afe175c1b8877118ca1cbc0b38a9b128219b446b854307fa5f1c33a8d98817b077c06284010706015c0dd924900ca2d2c0f88597199d015e02b9249000901de419835f018a10041b880bd0a061644924815d00ca01dc39089ac817b20cc1af80c508020dc42bf814f00ca0b8494694731b61006e0ef80c50802006c03292490a0600142bf8d87310e36c42a58833018a10040f892c7199d006e0ef85470a06006c0ef80c5080205742c883710a9620cc03b872102de077c0628401017a031420081f10aa9006e3c980c50802006c6c3454b8a96077a2aacccf262636c22a5c0c505be10022a3c1df018a100429f872f000a361c0f88ccf262636c42a380c507da10022a3c1df018a10041b8940d047e0d7c1a2906f0c7a3e3a1c3c59d0b360e1a0efc1df0a062c1c62b8547184251f462d81f503f21614af08065126210ec62580bd1891077e62b8547184251f462d81f503f216140ef90cb11da23bc478912711a2237c9f58a0118963124c4397dd00ca15d46cd91c5251a313c09997971065151e0728547079e152a2a3cc5701ca140c2e5854718b6243c62581df181a07f22a3c1df0aaa0f3c26d81fc83bf314c5838c570a16151c20085571842077c9db97df076241b447688ef11e2312caf097912372237c03285850876173c6248d210e5e140c05e81f48aaf151c2aac40103e2146a2a5c1f12515151e6298b0718ae142c2a38c5b2df25f7a2a3cc570a8e1efc5834547960e314c62b854718420f3c28583a5189620a42a582d7315d152e3c583cb18ae0f3c4e589c9242607f4bef80e511e2140c46f85cb140231248a88d153231151e1d593b68a37039494545119ef607b60f6907c81cb039462b85110a3607f492480652a4e23e445088ed239610048e4987318b6312c2a2d8af058220a228dc1f1172a0d841f394528a23039462b8585160e31242888c51119e23c446f92290a3607c45ca8ac508765454858813300ca4cc4627451b81ca315c583851118a2233c47888df03fa05ec6248585139610ec85880650e4228342a781550342056c45981da8a2303946248b0718ae177c288840103fa0d8c372851b18960e94532451b838616442c28b070be614dc21d80650f0a57942d4921508fa314c28585fd11da23c446488df21621c842a7842d241a06840cf84ab189e3ccc779810f318914460f88b952a2a1442072c51b001a031420081f117a22d2c1b0918d1b3e03940658d8485230a44780451b801a3664062840103e22f449ca8b4a8a234634627450f912e227c46492052ac9140e07a8401018a3152273cf671ee61d747bc44d99c62031464d44138bc21d0c53d84130c9d134e2f0969289472a84246c00d13ad121e53080c51399121650e80c513890a3e105828e89033c1c121901488f71c0437f8fe32022090c78144699972031460f445b8b0a2aea228c2c305823a5a227c6c12ee5112e84e87391fa906363ec818c888327f44ff8022887f363c6ed44378ba25ffc6c78c04885b177cc76442b94ba283c2888b7e884b607491f82fc87eb05d4996835f24610fae3a38374878727e40028ae4877b16f42db949925d90ee6588800d170d0e2e2c889052a26196cc764375a47e55721a5c1b513490b8611f87d926ba0d12150c5851e5a166c970428d8a422272074d6c901d23d3213ecff71dca09347da42539fc2419c120900e83b70c2c9008db28117022cb2841d1867204ac19941cb839615cc21b89268397440427b85c3105d03560f880d5177d07161208ede83733f9c834824d1e0d0406078808d020106de3c581c70739063e43d87d6831b1dfc92c4173800a025a0b7c5d10b0a23d42fc416d801a025a0b5cc7b18ee51f4612415f8afe63e20a6c77d1b2d046608c8c42828f0ca4bac40f181e2310a0a1c57f0b59050665993b8827f16042a341218ed6))) (q (ReplayFast.packedGroup 6 0x3c86f41c7801e071a179c00f283d0b6e00786f28577003c976428d801e32ca143c00f22250a06007892684fb003c8704259801e4362108c00f0c45008e0078022836f003c0db41b98372084412782511dd9084695c8fc483bf0a1c00d41c5858602f20c8ccf7018a30aa0c6c25909420b7406283e482df5dc471385051c71059e321875282cb38643f0415f869e0d4461d4135af6260145b9411f8c7200e4127844310b2614a08ec2b304ae56ca071c27d12aa091c0e240a7ac02029c284850d170d029eb008b85011b147c72c40778aca15c423b84b708f101c60388077014e298404689a906ce275c0069467140502360388077014e123403b80711406023455380a70b0a29844eb946311f62a7447788f1233a237cbb697270a9d0236038807714c210ec053407780ee03144f980e3011a031408f40e380ee0234b9883a3018a082c10689f301c627dc1d0878b1382047441f40e3ae620e8c693407780ee04d406280a713ee51f44e04077818a082c106807701c627420a7d2572f6504d609a8077814e01c403b8486826b029c062820b041a27441d096d31381047e44189d0823b082c10681b3037a0e7c4e840e38386467a058c2db0035029e03889ec811b121c038c2dd003601c4058820b041a047430e82070c1e038c04680a71f760a6c36c9616816302c408ec07107c6081c1068fd5208e0c1c1ee8190816301c405880e281cf3f6c7ef87a51fc1038e071820b041a0e5c16e801b040e082416f8a1b042251fc7e340e3841608341cb82dd0036081c7dd821105be286a058c07105ba006c1058207041a02340538fbb0536585c5d183e90f4a0c2a053c08d00e2082c1068397040e0e1445187f2811b01c41058207041a40647dc8307203a0fa45d1407192e2481c52d808d13fa01c41e08a7d076a29c2038d20714b625c416e801b0416081c1068070811b481c52d897105ba006c1058207041a0efc038c9cd2a6a01c406491d52ac501c64b882dd0036082c4e6953501923c9a010d88300350076007820b0161005e8bf96710e3a1ed2007c0710bde023405385e101c6234c00789f113f2005c4e1859f13a6258c91d894f240a43143ad8992802f003c07180a713e202342f088d30f81003e04680a70bc2038c46983f701ce161408f924931da1c8400797fb023a23c49a88a7e801f023405385e107ee047cc7687212492039c2e8800d001e008400e801708820d546c79481140e13e4238411f81ce0034053808d07ee047c09990370e4204d48cc8994826b0474053808d07ee047c09990370e8e1c8486780e70ba2003407185e111a6286421b843e823f023405390cf01c6039c2c285e111a6047cbfd811d11e22adcbad89be823f039c006816513290476bb480e781c60b7400d800f003a037c4c480c907ad038e0c180e3018a28140068aa481c7023405385e113b60fdc071924931da273c390836308b62a92071c9db011a029c867816f13be5edc55240a7814e039c55280e3018a27d4348805681c7029c3f28167001e007407180e10c1a186c36b8aa9152e3d644ed40e7814e07f2071c0a7011a2b1c0fe40a781c6029c16e801b0c36183436f955115c227c4a8f8abe81c70b74007801d01be038a053c00f0042188400e8017014e27d40068a1528fa05d4573818d3055029e2c282dd011a0fdc30d83f90c1a029c08e80e30dbe278c289951d11de23c446f928d138e053c08f899326f619b407382692fad047e16e801b0d221adc4b140e3811a186c30680e2823b003c00e80de814f0b74007801d01be0b74046861b0c1a029c071c5df02bd029e00682dd0036003c30d860d0dbe053c11880a72a3e282a046c11d011a038c5548a9f0e5e04d454b861f0c1a1d2c30d86d70fca489a071c1df051a04d4071811e83bf023408e87e50c1a04d430d86d7051a3ecc84e411f8c1a047430d86d70c3e1d2c16d90b912d2260458a86770d7e1cbc85a40e388a2023408e87e50c1a04d430d86d7051a038c0ef861f0e96147ca3688f111f223cc46f88a11046245415d829705b60bcc35f934f069228b481886e30d2e3a5c14082c701d621ac80b88f7023d0bce2f297bb14450aee28f801b1f665e041ed875d21750a36062811d13e9077e08e85cb0b9e2b6209ac49503be0a34071808d023a031409a872f15510a3608e800f0042007400b89f50e5e279a0efc08d023a1f9408e861f0c1a1d2c85040e3954a023604689f105ba186c306811d0db2077c046801b001e007407180df0b9e01c41fb84cd0a42113c4ef40e385ba186c306811d0db2007400780e30575077e08e89f5011b0b7400d811d011a2b841f7861f0c1a1d2c30d86d92e35047617980c5051a077c75082f3051a077c1e1800514260b7400d90eb21921b8c40d84ef1d2e13e4075811d13110bce14681df13f2270ca3e89f085c30fb4c3542bb92d6053a146c1df00e20fdc00783fb003a1854306828d05ba006c07a83c301be0aec006898901920b842fa85212a9a1a047a042e185ba006c064800d0c36183455f86db0e750aee16e800f003a037c4f88963057650cc47691cb2476274c3c283bb038611441ce42bb87ee0fec27c85150bea278a146caa503be003c010801d002e00344fc89e70b9600342c289db00e2432c91a88f113a6237c68e82f3181a264a0efc1df0c3e1884306887b001e) (q (ReplayFast.packedGroup 6 0x20ac15941658fb614dc2d780f50abe15a4423847308ee210c2f284f90c8219b410385bd0a7615ac425856f0f6a2c540658ca906ee445c767816518e915be135856e909709ac425856f8ade0ad2425c84b1d01211e5458846909714dc1bb87db0bc9211e42185a78a6e1f6c2f28eb306ef442473c409f8a6e14f4ba685690abe027c23b85a704d60b741bb83790ef10dde16e8377137a3a6a04fc54305ba07f401f85bf0a860a9c2dd8847040e14f4044802301720b3c2de82dd0ad60b2c07f809f0fae24fc75148478ad2157c54282b30a8611da421c8430b7615a42d7855f108e13444258a8b08ed212e135889b055e20ea423c843108e09ac2aa4847908615a42af847704d2226c1f68ebc908716ec2d782b309a211c416e87e51d79210607a8bfb018a2e8241fc3cf17b120ce7c382991f011f6616e8e6305ba1f6441983ed08b654c20cdc513033520ee1f682dd00d22a2ca9848338d420b74c3486430c760fb41f38534905f04bc0948334904705744ab446b88d645ca40dc7a9098e398a408c78501bd1fdeb42827a8feb415414e8f30887f111cc03802d31c503b621f80ed0a1a328a3f9c3232ce11fc679a86fd1e6d10ae27c80a721ee10aa3f7cd532f923572282c7ef0a0a14646f347ef9bae14246ea443f81da2c5a157c43f055d1f9e03180948493415412490008f3715b42b4853d0f351f862b1856700d51f7e5338f748fb320ac16e47d1946657f401f80bc8f972f8c78647c7905620f426380ab217e1f063d086a88f77191c024822c8f5b20ac73c8af315ed1a6e1e78c5e8bfb12fc41543dba942471a1e7c0c5079e308cb698c66879f0f3c06287ad172e319c2c387b70bfa23e4450869b07b51ede28f8b088f5b1eb40628b0918ce0f3c39b83a50f7d1eb606298bf181a03ac5848c6318ce232c63582c1315d1ba630486e8801f082c00745d5860a300a0edc30503b5069e28e81a688271b3c20941218baa0482175c37305d507860f080708ee758ac03843e5841a1c5c10843d58c3a0f520ecc2dd03b109e625083e4833b09e40ce427184e21dca2d6c1e10b5916ce2d991e08f4f388c0628c8c8f3701ac01147998646165a31ed0bf0c791e5e4bb88728f233a4c759829b1d11124687b814909211e3e23884cc8f1b003461d477b8d2e029414247798abe24023b8c0c5185a310a3b7cb73001a2c323b3c0591d891d8e37c8a6c8eb71c743c84753833e07f23a6c0c510210e2625d918e826b1d041c481348e83144c28b8b7287131d04389977b07111d06718977b0e251cee14697d88e271c4c71c850d16e51c4e28f850916dd05be0b780c50e251ce62c2814e8e6f31740628db48e6737fc0628c768e5b191c246469b86b61a6c5cd4729a0ee1c9e19f90008daf191c370426d8ab21b5c13685348e47070c9c6919e8e271c4c651850519211c4e28c850919191bce3858a430bf91ba6308848b06391b9e14480b8852f46acb2a40df852e037a372c29722851b8614b915889a70a5c94b401b89a6006a147c28f00351b7ea65801a87f70fec00d409f813e006a1fbc3f700350b7616e801a8db70a5c9e44193852e064a1f2c3e500351b6614b9534800f0a5c00343e3852e0f8a36bc2972b591b5614b95b288d70a5c23546d396f6006a368c29719d91b3614b9202835b0a5c0d646cb852e4ea235dc29723a507660ec801a8d6b358c00d46abad96006a1e0c3c100351aa614b8daa8d27304c00d43bf877e006a348d4d7003519c614b887e8caf0a5cc474653852e406a327c2971f4918f614b939e8c5f0a5c7c84623852e63aa310c2971f8102d614b80b48c3f0a5c905461b852e42da30ac29722d112a614b84a88c1b0a5c4c64605852e46fa2fcc297230917de14b93dc8beb0a5c80945e9852e63ba2edc297249d16b614b92b08b53634400d45a7852e62222d2c2972841168e14b86a88b3f0a5c9b7459badfe006a2cbc2972c9d160e14b91748b030a5cb374579852e59322b7c2972c21156614b95ae8aaf0a5cad14555852e56d22a5d5a10035151e14b8d7e8a870a5c78b422b852e08aa28dc2972951145614b91308a070a5c47f4501a1f6006a12cc259003513be365801a856b0ad400d421f843e006a112c225003508c614b823085670acc00d42b7856e006a06ec0dd00350a9e153801a85570aac00d42a98552006a145c28b00350a26144801a81b7036c00d421d843a006a116c297045908a614b8228852b0a5c14a44e58da6006a250c6d10035089e113801a891b0a5c36c44879126006a238c6d50035116e16f843e88a361e400d40df800e037c0e380ad0739113e7fc8eef20e241d4c739076888332d46988c372ed234d221fc3ed05ba10fc32584408887566c002835f167910fe21f864705ba0fb4220d5ad00d110fe1f687ae886f41543ae909088172cf40068b048803451c3e84291848e55e2007c00f05210ef600783bc851f003c14741cb801e072a1fdc00f2b750bbe00782ee87f3003ca8d4141801e050204fc00f013d0fde007857887df003c68f43e9801e34521f2c00f17490f8e007886687bb003c4174177801e05da1ebc00f1e710f5600789a68733003c1cc43c3801e1c9a1e0c00f0d990efe007862e876f003c3f743b5801e36421d0c00f0bb50e3e007840a870f003cb5d417f801e05fa1b1c00f0a010d460079696863b) (ReplayFast.packedGroup 6 0xe640b5437dab8616741be439983e22e64b33834f85be30e202dc34f0e72016c91e86dc80b70d3c3f287e30e7255cc2c983990b0a016c8cd87c3162a0f240e185e1239a43e44ab4739869e1ce21ccc34f0b0a0c14037807102f6016c8cd87c3162a0f240e185370bc24a6c20480b307721f5caa987570eb21c841cc8f1b0a9d1cee5cd800d17f917fe39d81bb0bfd1cee5178c268e2702c48ae46e584ea226a348c0450c8208c2330d9030fad18a6013807e8c4f0e8c0c745c99c8a147c643800d130a17244d980f32b8d17267228c870ba2172471488fd11da449c0068985036a4b9499693eb19620e8c3b18e008b93391428f8c87001a26142e885c92b8632c22e4d77f1c6639142e4977f1c66321c722800d31922612007c1c3078a4544007839c8c3703b40628712871f190c3d2838f051a1f3a16ac2d505ae0812306cd4b018a310a304c69108e21caa2fad02b05323d1a2f2c0b106f116be25f8e628b5b208448c45a78f161a4c2d1c2dd03f1165e731908a80e72dcc5bb876f00e512667ba84991edd15aeb03806b0cc2496a2afc7850b4514e61e583b48a63171405a44cf977a2c12265cf731ebe3b54c738f6e8527082c149873a893f10e4b05444d9e9254c47ea82c1057a00c43168f7b312e401a1f9c7f520390e7e16080bc865f2a3484c43118b62435215cc1f904571e346a542219fce3ed41258ede835706ac0cc968a82cb18ac3148627215904968488b01210503967e69081212a3e7c7d6985681733a64744830d1d09026e0fa8ae9001a2bf203ec05d004501cea3e8704809301cc4c789870b0a0124aa7896080e701244c385e70a620fcc4b080c512f616142f6817511b623b44ba9527310e262a024c98712ca00344b040378a6e01cc07a809f009200dc1348fd316c900de02482b3150a00dc04d807d0ef1026e0248a851e1201cc01b8537013e20b47538e7515e63ab42238bfe8093012403985370b7616bc04f882d09a217942968eb11cfa3a0424c8e7e8093026c188856b056a026c3dd825700922a2c10385bd024a059405c82cb059e3a8c3eb822a81372a2c01b8af3006e2a2c3bc80730a6e2102039c32f0442026c15c82b501ca140c03940e581360884928832f006e0ae429d853d01c908861cf82b9006e026c5458779056a191c29b809f105a081c29d853d03e6226c12b81650fb61d4411080ff01710e7e2d78537013e20b42dd809b057216fc3ec84cb07c200dc54587790ada07d4984852a865f0e7c161832e873f026c04f85690ad60cbc29c95bd04d61a22197c2b90136191c29b809f105a16fc2de853b073e393c3ed42b981360ae4188c2b50f76095c135823f151614dc04f882d1e1220ac0c284951d4e39d47568e8d00aa10fa15cc09b056a1eec12b80491516081c0b280b9059e081c04d8a8b00920ad43dd825702ca02e4165856b01360ad43dd8207009204942de87d71d460b7c115c5bf0a7a15b41da893e817316fc2dd80b882cb095c13585690ad614e4161866a824b0ad42cb83230b7e16f4ad595be813714dc29e809b024a059205cc0b90f35059604d8537013e20b40b283250fb5059629e853b05fe026a0a5c64f05650496024832302d1026e75985bb0b5e14dc04f882d013613442de812504ae0af4749832f029659ec3da8e791d4e095cb3d82dd093e05943978eb882970af4749832f0b7616bc29b809f105a134401b822b029639e2115c2bd04ae027c3e8414b85ba14dc04f882d0ef2052c7538af32de5052e29b809f105a03143bc8ea715e62022092c0370b59026e1598a85006e01cc03ec51b217901ce01b8537013e20b474d87db1d32192c08e9038806f01cc13382b3008a0ae42a38eb300e60acc1338045045a1824269831f00fa1b94749860d2cbe2a1429b809f105a1f6c75c8e991d0a3ab474181251d4e0c4401b8185013639d201bc3f1006e29447cb88a480fb16fc2de95b680e701cc29b853d02965d3403e414b8a7614dca48407d84ce01cc226822b056901ce1338537013e20b41828329063e0cac22682b502963a4c03980c51d723a9c3ed8e791d323a1430d863501ea352406781251c4a01f4c2e414b8c8e0ad411680090b7e16f425482bf073501ce323822d004a14dc04f882d04063a9c3ed8e791d323a1430d83f1191e3104051812500e601f40a5444d8b5e14dc04f882d0b7613442d3432f9d660a7473c409f865e1134421809e889b027c22f84ce865f1eb4423809f0a6e4c3410385bb0a7a15a42af832f08f211342fa82dd08e21f141fd808b011207a474d45f58ad2157c23c809f0c9a17d2226c7ad013e14dc326853b0e950cbe3d68537013e193429d874b0a6e027c9868461096e211c2de856d2522212c197910f0899212e29b809f0c9a5eaa423c5370a763c8a267c537261a16ec2b485af0abe268c15984ce908709ac28a47ad813e1eb429b85690abe268c75947ad8b7a16bc35787b51d7a15be1f687e486ef02c448241659c66031464e409f813e0ddc113816506460ca410382a7056a15bc5be85ad9d3640e474c456f813e0594197832921790dde04f816506520cbc19190bd0c8216b20b2c56f013e0594195856d06ee443c42187ac8adf027c0b2832b0ada0ddc88782dd03f90dde54581650c9617d40b2864b087a3a9c75982b3218239e474989ef01463faa0b2c1651086))))) (q (q (q (ReplayFast.packedGroup 6 0xc13998931f9e61f47d08035069e1c0c7598eb50ef2420c31c82c1017a00ecb01819d087a457484d874b27f62a52001c0311f9e41540018241007b0b1c8004003a0aa000c0d7803080073f3c01e8fa1006a058477b86e331260d3c001827710a2226c09d403d8062058477b805d1f9e00f403e9091042621441a782770132226c2338116842701f484881611dee00c482a8003035f0b4c800833f1b19000e89d91470062409c1a782c704ee400444d800280fb1c04845401d80ba3f3c18285a1062601c47d0803d0256007403e80bc827741547e782172686084c84190912bbe0c4c233813a82c300c4c4a82c702c2400482a833f133d05860b0908b00623f3c1639001035e0b0481341af84860b74015840100fe21440c28213060a5a9a0b0d08b006262541608fcf00620b1c8008243005602f4054807f02c2415413a808280ff55e4430880500aa021428e807e826f4154189813682c3062409bc6cb1f41034e4d08217212244b4841404984c64152018c0311eea3f3c7598eb500923bdc01d80d30552409c434886b10aa1fb409b908b035e058480082652c6a098c848846120aa18b4841824f00723b6a0d7c23f04be1c1a0b0d56d048a59d4848413780923bdc01880d30552409c7ba88690e02424443587ed1f9e56447ba86e31d663ad480082d92ada090482a8595035e5b7cc2f914c81a71b8c0248ef7069e226c06982773125034e0248ef700623dd47e7834f105617a444d8703092a420c11f825f20aa00e431c90012ada560c42e8305062616844538fa10b3214fc203404980623dd47e7805300560d3c069889b0c4220ac11f8495026e01242f49091210610fcc0388a5115a451c42b956d30a640041b3825d20a9012611f8261200255b442e8853114e44b402490831f4218e42038043043214fc4da41379eea1b8c84584f30226135c5b780c51625034e1549027014a21a4435886d10aa20644d0909101a6085c841912d2116135c3fc40d38552409c434886b10aa2684848834f0056090c800866301a6086c31b87132135034e1269055047e456a024c23f04ea098489690552002420c18990d280633dd47e78f43017a034c0188ef7069e014c08780a1057a4004121956d10c2201440c8acf021a03da018c031017a11b413b82bd029246ec1a790010aae077c15f907706061a42018c0bd1f9e424401882450e1d00c6024908321223d0c05e80311dee111cc0d87ff228e55b43874031817a0af4024908307e23f3c848862d1e8600c405081ff20020164ab6958310ba0c1442987e92686048c1a7870320aa577c9c685a08093424424880491dee118413990f080933f3c12880490ffe20048a388532ada2684800825d01070d3c44d40499e86043c0248fcf04a2014c31680310142020c567843d030a05847d083e7026e400412e889b0e9904de01880a103fe55b4ac1885d026e1fa20b0cfcf04a23d0c5678185021e014c01880490c5a02840ff804b0f2e4004ab6958310ba0c140b087e88f2f0af405e474d8e9a1e5a248cfcf212218b47a18031017a415412784911dee1c3c0878fcf20aa093c3168031128a560c4318fa12bbe1d8e21e879c892341547e7804108c258d480095830626577c09dc79d1f41034e37180d3312503e62488b3881a71d8c77b8f751e86422c088804909ae082c01880a103fe1b8c13b82bd20020164766824101f2415440b8815226a1fac40587792106133424d8b85080e034c248813b007a3e823bcc4672dbd1d8e7ba908b1e860444050908b0ec6090c38747639eea3b34387c2bd20011c1eab6900082c3048c0b046918686410a0d0c3050e9606847d0436f867e41da194ca870652252484d4361887a111c20d9082869f0fb484e40f58a8a07e204dc09b162e07f4c438b1906c2173c3838b0f05ba1b04a01843b2f0e03d45848b05231a0dbc1a7464fa2fe0e4c1ca83888b173a247538e831d6e441474643bd8352019a0a8c7af22ba5144b409335077a1eca077c0ef04ae226c1f6909681df08a47ff80ef031205447cf40ef84523ffc07781518646162a077c2291ffe193c84a87791ee60d3401683fd060a3e7c2a080ef02a220948a3956d21260cfc166907481df08a419a882b0ec603ba327c3250b170cf48204229808a494432782290d2208c42ed823f212a182c31282670a86095c8298ef50e1e151c7b94317862e162a387d0811ffe015401683f108c63ffc1009091204a1a540528809059a424c3ba956d10ba21e43f488e10ef6048c387838306024102404c33f20e91fd60be806303610a56181861905291bbec3081928d4f1bbc247442d82c210b40b4407d807602a403e41418d4e05023edc6130c160aec24347d184ce095c832833f20111f3e2b28a408f7700ac7b88f151ff915e625c80470af11eb6af281f28f37190c24644a7965e032461b448d8d421232252d68b01c50ece49f887d018a003472383b30e650ffe25284a708fe38dc1ff8e228e871cf43a18210861f0c3c821478d87760e5a3bcc0450a8d1d8e2ef89588e970c647e7442b89f2133421547398b0e48b20d0c1a122dd18f601b863c8e0709cc44d459d892a2c021ccc3990e061c047f443999fb61bf47ee416b82d631b40a7c58506b6053a1a7c7d907da41aa0b5c16b18ee578463c8b0b0b0a147ca8588f111be4a341a7416b9616) (ReplayFast.packedGroup 6 0xe1c21c80ff2a921d4cb05405188e20b743d79381090d00fec21919e802704a429e8471017a0b7400985f10efe121c44681f905ba02c401f40498d360f3c0068dcc807f04a41e581fd092e054c0aa82cf029a624a009c47105ba02c409380130fc607e401f860d2a7a47b40fe81a302a206e201fc00d0f5e1c840938013026654f48f681fd0346246c0aa81510372310201ecad102c500c61ad835f04550076099873880073c7c14e8fee80030d3c0fc801d000607f40bd83b90ede031458b85cd0a26000c0628b17213a000484c8eb3211617ec296852911da164c8e593170f921db458d401d803a000c00081f90ede031458b97c91626186cc37401d8006000400e86dd03f21dbc0628b170a3212744f4401d800619d436e4003869e000484c8031007a00747a180032002000484c8111021e422c77b803f054e09a4274902721220b340248249035243c45438fbf087a11840b28013210600cc02888a5227609fc5f7961680a32a1c84d8a95080a3e8429f83291e95012683b8001213213a48488655204e016411a885d10f209fcb0b833f20aa06a45f7403f8002071484c403d803a000484c889b007a3bdc13481c4807b00747a180012132043c018c2cf1ee9007600e8003200241540009099059a0dba00ec01d1dee000484c82c3204e000c800802f1f9e00c4121865d04ea226c16787131eea426c01e86008063007477b802f1f9e000c8009091006220ac00e8ef7000640040009099092a0b3c7ba8125022612e48454031b2262682017c267006100760019001005e000484c82cd016241dcc31801c807b3f3c0d0830e805f000484c800320020b34381802e803b0cfc82a400380020b2484c4001803a020c000908b000609ac8664027831201fa00ec0012116000c01e8f43007e007408a8ef700ba3efc165905520ee0b1c393401d8006009c77b82dd003a09a426740278092400400182a7004e409a024c2c7007f00f47a180012116007400186e31eea028426b81110ece400401f8ef700a66154040403f840e00fc12d80f8807b0acc001400180060004153803d1dee09a4041403d8006000415e9001054e0d3c44d826b212200f48418579009a19347a1805106c20122028c00300020a9c01e90830af23d0c1a7889b04ce415415e900100aa007424a82c105223dd4430810f08de201431480c5030a1dbc0f940498582218c0878f74807b000c00082a7069e226c1359091057a40042ce800300020a9c1a7889b04d6099c10386e3086e427484d852d0a521f8c32582c1057e10bcc1e828d2c65000600e8003204e0d3c000826704d209ac12b90551dee42448008055004e55e44308805007a0124841844731e210dc7d0851b2135012600e8003009a19342ed890b06c263c47d0815d03f900f60019027000209a477b825720020074abc8861100a09ac3ba8267069e125409284b91e8600bc1658f75021e43d40868ace805f0dbc82a4001869e1a5c00e800311360acc7a180a3050621ac43687ed101e00f477b8001005e125406b80c5057100be1a7909d007a3bdc34b800311360acc7a180a3050621bc4738b2d0a52424426a86510dda1ee43f14001803a000401780332ad63e84841900108c2223a01ec6970006226c1598f4301460a0c436880f003a009c80082c71eea043c5de88d8804f007400182b30722028c7a1401d800608fc013803f003a3dd410380d3007a014402c8095200206641628280807b00747ba8003047e009c0248f43007a0444845834f11360a9c813886910da206405080d303ae03f426a834f007e081c0fe86b90a5214ac0cc827101120a0484882c50491034e1a781f8807b08fc1a7889b003a3dd400182a7204e21a4436881900923d0c050803d030603da01ec01d1eea000c11f8027007e3acc75a805100b202540d59000804f000c01e802701030a9c8134027800608fc00e8f75009200f416e8ef71e86009c0878053014a21a4c2a886b10da135426b8803101e206484592cb01ee12540eb8527087a4524040403d847e020a00ec003003a3bdc11f803d058e40041239055174e000c16390010c260b2c83b834320860c7ca70826e807b007477b9091049600f200ec23f00060074024c34f0063226c159401d858e3d0c001801d047e0d3c44d82a7204e028c845803f2cc2017404c8593087a3acc75a957110d644d40d482492122119c84180330936100c31a909b03325264389401d9e8608fc001834f11360a9c81380a3058e000c11f834f11360a9c813805d007e0264230908308da424421e82492ae22a1cc3e886b213620347d040039f9e00c4001801d01a63bdc02e839f047e3acc75a8b272122091412780492001034e121803c80fb20ac310888d072a44ca00ecfcf003a3bdc015800300620b1c1609001017a55e4054885d10a6034c03e90830c72086409b8fcf003a3bdc01882c7200255e442e885300060b0405e80d300fa2184402909d2106229c429805500560fb4372909130a60494223811794a2174c0a2808480fb12e402386da803b00c402e8003003a424413b8b27073d0076018807d20aa0d3c00e889b0596097c394401d9f9e18b4018807d20aa007410a8851058e0b048008401204d01f61a7800300623f3cc3e82730e063e8401a82c70582400481384012cea21449a19090800700c437181611dee)) (q (ReplayFast.packedGroup 6 0x2cf46608d6909c63572083c2df021a15b429b85bf1d963a7c0f78106823f0434a9882dc821b0fb4086811f024a0b7c157811f003e0b7428a83e105820b0c8f38d650856134434c908e824b455c00f410d85be0b742aa86d50c9604341f68534821b007c08683df063e0ab41cb411f821a0c7c1f6832505ba01a42ac8534821b0fb416e854300d1037e77c9093088e421206cc6c10001007e1f680df003e0b7406c91eb150a0b7c269965f00d21bbc1b8853481b3037c00f82dd05860d3c034909f0ab2036206fc01f05ba61ac01ec44b015a064c034401f87da007c16e8069007a12a4008801905be0f9ca9e837a807b007c75e8ebf00d20c143ec82dd1076064c54584c7006a02ac85f914500de1c543ad948c803f007c1f6803d0fb2125416e80691d7e3af441d81931516131425f84c701563f54843908f228a0f9c82d811f0c3e425a01ec3ed003e0b7435082b105861cb430f9097089a427a00fc3ed07ce116c3ec85e305ba004caf082df057a0ac425480090032037c00f803d01c661840cf95fa807b03c40f88375007a57ea00fc2dd003e62447a480c91679037ec4884a71e9100ee5848c67186e147c2c286770de5007e1f580048027035c009801f07da54c200fc0d707da007c0099157041a1e141f080df007601a2083c4430a3e147428687ef01c6565c0dc401f802600d406b801f1d22178c31083e72bf60dd43d18ebd0ca5007e00f80d681ff19d407cce27001a31f206dc0c5001a38e206bc0db0d9e00d400980d70f4a1f8c07c889b11d23a440fc98af079607f40bd82eb06e60744afd81e10786067c0d183ef046e1fda07cc0d701b61e9436786c9006a004c0fc87e30796226c74886d9010214ec3e382eb03f9035e0fc80db01f212fc01a8013211e03fc3c080d681ff178c3d8873f01af12fc1f1861b0216035a07cd5310025036e06d80350026178c3f1877f0f6a1d1439f81f91d221e4405e90bf0fc60f2c07c8a72810321ec04040f98db220f443d86272fc2075206dd86b0025035e244948e806b036c07c85e30f624a4406b8035002654c407f86210e4607e207fd5311d7e019c75e87030ca645cc184812f06f503e600980db01ae1e143c0986b2a621e8ca468621060103de5cf81130f9503ce00089e11602289a06dc035002e1f8a06bc035009207e201ac01f01b61e8c1f68035002e004c2f19531097e423c75f80d70a6e42fc0c9806681b70fb4009953107da295401a801f002e004c25f908f098a12fc2f180d71aa248348e680430a0a158c2a384f081af05cc3db8c66806b0fb400f86cf00e2004ca9884bf0966423c01a80691d7e3af40c9862301da02ac27984f10cca0c7201ac0132a6200d400f80170bc605b475f8ebd084a1d5423540358026178c3c283ed2a623afc0348ebd217e064a00fc2e10025005eaf081fd03f262bc3bf807100920f2c00b86c90d9e0e3c14684270fae0bec16790e6802f07e400984db079662bc024889b02f61dfc2f880710bc6125405e87910f6a000431080070cae194cc0e83c30326186c2ad8bb7008e2844372825d111a29a44f081e516021f7c81088e31f91004e16e8013002e007c01a877f090e07e40fe80d705ba0124c0e85e50ab5035e3bf84870e420b7405884db0c3602e44f680d3090902e63bf84870e7e1d141fb818e810749241bc405d86d20db45cd403f9a6e031461c4035807e11c400b8013092a40b43c987af1f4e00047ea8633157a00d4484885504360c14c0e9848803f02c400f8471017a004c02e82dd01ba0b2c16697c92fe64e0c04c856303fa0ef47c4405d859a11c400f87af0bc61ecc3c186d30746004c05e82dd00ba13e425c80b1058a14ac0fc81eb03fa164c041815101721ae41a282b908161efc30640d38cee161491b40b98b26443cc22838706f1020e16e80b10f5e185c3b989ed090a0d3438986b9001a264476e89f70dfa0a8202ec01f05ba186c847401f803e0f2c01f401f85ba11c400b805d017a036c04187e30efe1f3435384870596178c9c18a47086a072400f838681070b74238801700ba02f404183cd05ba17fc16683a3017611c43bf813524e202e40698b7323be2c52069c3a3225203cc71b8dfb285238e205cc2dd184e30bc40985d701624b6c234408385ba0e8c05e80bb01061c1405c80b108d102e61b48a65185d020e06283a305ba020c05c911901622c1205cc1bd018a02e40589119187d02e6286905881071f0c639850d01e60b8cb54405d85ba07e42f98017002611c405e82dd0596079c01f877f0f9a0124243981d21c602e430d888d10bd00fe16e87e2802f16a416e85a3315e1f8a00acedd08f62312009c5a3002600840e1803e8027005416e85a3009202c416e80150b4611c405e80dd002605a4038916d06f2178c00b859108260c2c39e805d0efe21ec1e597e101030a34102405d802a11c405e801322da0b742f1801702661f8c8f7405185ba179200ac5a3002604cc23880bd01ba036c05d82dd00a21c843a3832d0e8a1cfc193805d14b200541fd80830c36020406987331c7e32140dd85d70afe442c60a40d3801a4cfc6414081810203143998ca70afe3b22041c10705b65922040c0c5123631d42c28ec880bb1d1c390813301ba036c16e805d002b00544f6800d1236279a02ec5e308e20b743f187b30f06037401e80db07f6) (q (ReplayFast.packedGroup 6 0x4dc02b80ff0b1200143f281291d7641f482d806d068215720b0c00500ae033c06d842300d204dc1a6924712561a2c351806d039d057e8ca84f482a3001424b81fc826f00140a280570b1219d406780db084604dc01f92af12561a2c078876e826f00140a280cf01b6015c3b781510dc604dc0248355248e24ac48a8a6a826f00140a28057019e036c09b81510dc6120c39d817b0dea1f24295842300d20f2c33a877f01ea0e0c1b9815f0d4601b4466835105d6058430587890d020f0c85182370fa209ea0b0c87b044655720afc8b712261c220a8c005028a1dbc1e580570b1219d43bf80f507061f5c3ab875902a222dc34589131256491c3af834d06aa1c840f0804905de557406a8a2104390546002877f07961f5c3ab8565019e14ac0a2876f00ae036c211806901ea1a8c151806d0e76057c0a8837300e905460028383009219840a8415f800a01b41c1830302a201241f4837311990546173903e826b1c8409a414580ae162407a814530ee64720a2c67500ad04de09b8f5300ad04de3bf9451234503d609b800501ea03143e1816b0e6503d607a814481b7001406d8c808293001439d40f5800a03d20a2c00518da003439941418a3a59a209dc07b007d04de0028544819f042c0674135843a557208cc3a50231047e058803e82330f2c83940f99cc6047a043c6bf0001015e0028057010e031464a80f90df60f2c09a86dd13ba04641d28c6f10521e2cc57869301d60b5c682982914da040402d8c8b02ee1a6a08cc005010e1b743df813481f3001436e81350a3e021cb8097de819f1a1c26e86f903b9015e02b8087800a04d463e80f90df623ec47888df11da449c2c281b50ba205d4a3e92db27d64cb4c158e2b1a8637dc1d180eb0232021c0678dc528c642c471287210b2217846ca920e819f001409a8c7d01f21beca3e8e2b0ba24b6c6a188fb11da449c9f58df7036a4cb41d18175305603ac08c808711de23042c285e7152649240bb8e2501623884507852f0d86033c3c388db07fe11f421093ec810f00143c581351c52469c21d85650aea15c46e2894d010e583c1b14119800a03e40fb40578276031409a8057192604dc08c8c6e826f03141d48d892d6e172c1e79249191d046600286dd027604d42c297b311da04dc6068119317d015e00280c5026a173cc3d923507460ebc63786fb00ae042cc6b411981d6046209dc005018a04d45ce86dd06d60eb45324119906a046209bd47d0df504d60028e27018a3242094c005039d015e00286fb0202031402b8c95243e324202bc005018a32440948c8f0b2205ec2c281192a4e015c21d88f111f21c841e788df114205749fb991d30e6484489f866d18de322c19c98af07924e4c27e83730a4a1ae416988c5007d04a606298d91921049600287dc823f1b140004119800a1e9a078c6790a3a5df201fc005023e03140928c470c1a00fc1ec8b92807f0014078803f000a047c062860d024a311c91d894f240a5adc86583cf1882492409440f1823e031409280f1000a046408f80c5024a311c1d6860d317e30340758b05187e142c28792528233001408f80c5024a311c1d6860d172604642c3817106b22dc41e281c3188a53241728347110e2214902894b07b504a66228005023e03140928c47075a61ec30641258202001408f80c50c1a161458297b311f222840929873007d0496002860d023e03140928b0502f60f2c0948c45090a11449c98d0501d6016cc1483cf02ee30f2094c793024a00143f28129007e473c08f4129800a1f946828124824f00140af41258ee2047e00282b8821b00143f140f9800a03e2083c5b5038602d2080c00503f9038e7d383192141035e899984881ab001463f800d09b101d60bc8153036101a6002816e809f01fc7fd403d800a07e201dc005040e082c06b401f918e0f240a098ae800f0cfc19d8ff0800b0fb41f3810d05ba0014c358005021a00f416e400585ba001401d86a10f36187c29a4005803e1f6408687850bc6488400294eb03ea001c00f878529d6004cc4382df057a013c2ad98910881013e0cf8068800f1f64009820b0d921e1474883870662067c0ca81a302b20f84160839b0b7e071c334849e800b007c3ec85e324420434009820b0f0a1b24367800707260f941c682c13086038c74882f5000a4e4c2b685730aea060441b82c3076e013c16f82bd0cd601b433681f100ea461c06a8b9280eb0434c48400583ea007c3ec85e324420434009838d01c60bd4af783930582610c1058785310e001c16f82c3057a291c0028075076e1034047804e800b0434c4880f1000a35a46ae85eb1aa5038e00f87d90d9e043400982c130860e3438b87510faa528c0fa859105fe05e40d882df029100ee08f8007803e00ec8ab80070fb2043401d801305ba18840d682fe800f007c01d810d1d221f6400984c5098e0b7400383392af6190c29b88232a021aa2003c03b0fb2043426284c705ba1b2c36c80070152038c0f8819f032a068c41183e10086007c74887d9002606dc75e82df094a0402071c01f03ea555c1dd878d2726610ca90403b85ba02b436582df146a1a843ec84c5098e1abc08680e30b3e36cc2a9833902e600ea071c0ad0fb212fc75282c3058213cc51a82bd0562131425984c705ba064c00386cb05be043407181072bca07d40788957000a) (ReplayFast.packedGroup 6 0x7cc11f801f0022000415e82bf05860b0408a808b02ca06fc0878f451e3e55e442e88530d7a1bf47a0826b04ea117c78c83d10056560c1898ab51e261e747a341bf806e07cc0088a6f1eda176c13380f7023a3d9a0b2c03703e600440008ed11dde0a7c76c85db04ce03dc775811d864a001a08ac1150dfe3be208ac113022a3c32045cef302c63dc201bc037105612e4023801108c6007c53b8a110226151c3ef403782ca019c41584b9008e130c748864d023a176c5428037040e03dc3e78129021a1e7c39f887b0c4242fc10282cb0115059603385db105a03dc3a3856e81ef019c00880f70add0416161807e81ef1ebc026864d1336090203fcf45053e3f42034c675104d005e09280668023004400b8e630812015c00f84b700d21474092908e80d3005c7318011081201a401e4017802214dc32282e1054617c43bf8017059e0b2c3e987d70f4a15942ba920f009603dc038807f007a451408281bf0785005e00880f7002e0a8a07bd2490201005e00f80f7061a19142ed8017173e1f2c2fb98691152058a07bc011061a19141609599096e102407b805680ff0a341024011861a19140088057105a105c25b84c1096201fc16080f7803e147477981630a3a3dc203fc0572abe004c5cf84490c2a163441340779fde0a6478f40279f02009c7d74011861a191421e8011096e117c73186710b0261a4acc9757294a4c3441382e105761a7c4748b9f004a01dc2e3807f1e32007c0f9810f047e1f2c16381e51f5e23ac02a886103e220140c2808480ff566403f8f132b32209c5cf825130d21a7c73185f70d320b1c78f88eb10ba54c442987a530ae17d203fc827173e398c419829900fe40ac05ac7a52a6101fe14c825130ae21448a3875d203a07cc12e88eb1fdd01de73d8e9505323a2a008c2fb002213043228067061e12c42b0830d03e63a440b2883704161a84179401185f6103425884c1061a1914008801f03e608fc03b82cf05820b1c0f2831b2abe2e7c0f88115030a3c6478f802b00fd01de00f81f300ce0c3c03b848d01ee557a03bc5b90b7e004c10580b5038e61fc16a40118c8a0bec2608067061e1034186822d046209ac03b80110dae123413e82cb0fae049213ec6d704d6099c12b801f05b2079c0f8913927e6146c27381631da2044477941638226043c79f408b80461f84444401184d601dc1338257040e019c3d2882f0632058c13e871f0f320c74008808b05ea04143f04319863a0c64045431d8046070401e4319859e1f82187c5bd0b6e17143e0416582ca23a441b42f38ad214ec179847885f70c3432285f730d25664986869f05f6557a186c645098a24d420f858f1cc619c42c082e10576019c10a86ba861311dc02b42fb9ade029a17bc1c5018a328a17ac7a504fa0cd417b8f8285df0aec94442e38cee00fa170c7a900cd0a8e086806681e7042c01e40e58c4220ac25784bd092a180c00085e901e60b0c23180250086091c4618eaf1dea3ab47ff90931f9a3e7c07295790c6621744298219060a0c348209397226503ce53480f314ed09be01b802f0566011413780010bd22d9405582a3059a091c77a905301df03bc84042a38a8e054401e426f8b5e12fc40d954b0f425b0a123c6fd1df2400cc739084848304340a3c77f0f690516195814681db044c7b340c38dfe000204dcee11ff6111c7ff407383e60acc7a04065856a133202dc42f00ad007e00f8073018a2c6c2758b16803f00f415180c500d22c5c032824701360f240618b15003e0f3c02d8d04803f0a8c0628065048e026c034924902ba007ca518b1081870a8c1ad80c512be466c06183cf07de00fa032c2a3018a040458b806900ca033c0764065854603144af85852fbe019447883cf11be4a3401f83cb07dd007e0628b19162e007c04d8349048d007e0628b17163205144af85850ade547447791b9296e587c12383cf003e05745fc41d184de075428f81d0810741941209008800b0014041402f800a00ba02ec00500b90b7e00283b2810300140404049800a0122018c00500610b7600285c885b700147c442d5800a1eb202dc00500b50b4e00286e485730014b9442b1800a0b52157c005107d0ab60029592854700143b74073800a01ca150c0050c350a46002869a8507001465841e9800a07a213fc0050e650646002819084f700146174271800a29b2137c0050e810996002873684c7001426c425f800a30ca12dc005117d093600289b28497001449f4249800a28da123c0050f8508de00286b8840b0014102422b800a44f210dc0051d85085e00298d6842b0014ab94213800a1a920fec00506f107ee0028aa283f300144eb41f7800a2a820f9c005113507c600281fa83c3001471a41dd800a371a0eac0051c6107460028b6c839f001464041c9800a37220e2c0051c71070e0028e3e837b00145fe41b9800a31b20dbc005190906d60028c7e835f001464341ab800a32220d1c00513b1068600289d4833b00141c04199800a37320cac005184d063e0028cfa8307001467f4181800a335a0bbc00506fd05ce00283cc82df00146e84169800a391a0b2c09f1d2220da0b1d1b322e1027e29b809f1059058600284a2826f2a2423a805681ff16c42e087b281eb024c02b40db891235bc02b4069800a04dc03487e5239e03d2034c00502c2033c06d80690796)))) (q (q (ReplayFast.packedGroup 6 0x98403c80a91056125426380131276019cab78e8d1f0a0c3c32940a99ee23e7405486ca80f3007c0898eab1d523e74365882b0156131c0098604808741fc7cd8043003e044c2a38f6e80ef00b43018002805b009c0018011000229dc197829b005640841f8802d0fbe014c03b86fd204901de3ef81f3047e000414d8633065e1a3c0ff82d304c22a3c4f086592ad6560c42e830506260c1c18a88e100e23e1c80c902b0e1a010c095917f007a4c9c1d0402d83e608fc0158001053618cc05482c713c20154c73956b14d221741698853151e086418986cb1f0d009e0088ed91f923f447dc83f1005a1a5c1018027000218c403b81f3047e09844f080550cb255ac42e887911c21c3403c87df014a1dec3f4838305e2048c1818fba80f3009c03b80031db2030c50881f304c2278411f80552ad621844028275151e02a403c843d0a5a01fe009812880f363c43658f8080ef009c00086fd14d1009e0088fc91db2000c01380598c0604da013c0270c063f2a013c02d00b23d7405482c703e608fc13a8fc30d96009a02cc113003d00de828904f20ae24ec7fa400380b2000c03b807f006e007c08782bd057e3d7c7b3833f1ed90166001807700fe00dc008801f03e6045408780cd04ea09747af8b011ee5000e03f803700ee000c02c87ca80ef01fc03c80370022000c55782c1058e0b3c165831b0d0a007c0f980cd047e02fc14c807720422c04abc863915aa217413a8853114e141c55a8219080e17d418283070a7e558c05a8166817f03347e48faf16022b5413a833f0a0d01fe03f8f0d058e01fc78680111e7a000c78c8639006e2abc78f8055048602fc7a08447059e3d14abc8b9110ba218442988a7100a045c10c40bf806e000c78c8f1f0486015403f8f0d00223cf431c8aaf059e3d1432c823510ba214c10c81f304ea3cc455a80be80ff004479e80031e3218e403c8037155e07cc11f807f00ae111c7a0863b145209d478f8f3101be560c7a282c30bee004c37040df862a02fe18983071e8e3c4cc218f2a80ff07cc11f803700a6004479e80031e3218e403c8aaf087a01fc31d826104ea3c7c79880850806101424a853f0b061b347a29583060a0c543a88f46810b22b44578857100e08641a9808480ff07cc11f803700a6004479e80031e3218e45578f41017e086403f88a5115e451c40388eb010a3c7c12e83671e6101fe03c80370022000c5578f3d1e32007c0f98f4100fe3d1c321816301d6601c24a98690bee22a205fc079006e00440018aaf1e7a3c6400f81f31e8201fc7a3864302c603ac4288857228e22b447598071e3e125416488a930d101fe11f863900fe0864428914711d63c7c12e875d1e6101fe11f83151e62097478f956910ba229c39a8a5080f3000c03c8a3b000202f437f810480f3000c01b8079017a007c08782c114dd01e605f80110006000403c803701be10f478c80bd000207cc11f826105863c7c03f8adf2af1037e00180bd002214ac6bd82bf05860b040af85b50ae607bc01e40bf800600dc0088001017a0af411640799e7a0a7c7e44003841e000c3578079054a21d446b803701fa3c7c02a820100223cf401683f10c8e07cc11f826b04ce3d047988b9111d6111c32a862b092a21744309869114e20143468a51010a63c447085d30e4a04fa03cc03701fa000c0e380f70022075c04d8011003e07cc03d8079017e03240668267046242040888f7320a6409416782cb01be1a5cabc885d10f20a141c182330f32140c7cf8317212908c600881f304ce111c7b7904f05960cfc83841d783e6099c00f80cd017e075c7fd8f5f1ffe3fd416782c10596601c8018fef1ff2229434b913b050a0e0c1c2875d1fe2140c80241d783e608fc00f80bf00aa075c0888f7320a6409416782cb21261a5cabc885d10c221e4402828531e208cc3cc8f9e83af01540f9823f003e033405f88eb1602217443081151ede413c43c880520420b3c16598f1210a41c47cd86970f320a141c2903c838f00dc02cc10f003d000e07e80370002000c02c81c7006e00440eb8002845b071c0ebc1151e79071e16181c71e8a1bf47a041c78582007c088810f31ce3d7a08ac01f021e0b047b74111803e043c1608f7280b3000c13582bf0c82081c033877d021a59f4040400381ee0044000811101fa000c01b98e700b1044679e829d204103f612b81f280b3409414e8f40806f00dc5cf81f304ae099c7708eeb00b2028676a82cb01f9016601b8b9f03e609ac77a82571dc219540088ef10c56099c775823f1da2007c0668ee70146080c59d83f1006644ac02c885d0fd2028477c82cd01fb0cfc77740a1914e21e410180111de20fc434b877b11c20e0c1788ee90f32140c76b914b1df500de0088ef11da200cc73b8e75022a0b043508ed5006e17e416182bd1df23b8400f81f3022208fc13582751de63b6477586392b060c5418983071df63b5c3278ee8806f07cc11f80111de23bd43158ed105823b540508033003e033415e8ee1006e21744538403087a004409b8ef5047e0af4770803710c220641608ed500b214ac26a80fd037f075c01e41159da2004400082bd022a3bd41618246822b0a7c76c80f784d607ca01bc2c12ad23b52008c03703e600440008115017a176c12b826700060fcc07b8325067a406414e8f2a82cb0b3cc494115806e) (q (ReplayFast.packedGroup 6 0x10401b846121de106c2f091d90c16006c87985d50efe0a441e7804904ca06640b791dd0301023601b808d01623f4a046c00f033e115c020800f0a9e242c305801f003201b401b8289017a47c405784f1009e023417f885e811b0a441e781dd03924124024818080d3043410998a2801f01e401f800f00d21bc49928061033a292203cc0370161003e0348041001e242c03c808c81230e64122900b0dfa4032046c7450666346419c408381063f62007c00f00d249c43a387850f02557403cc27302ed003e11b8fb727f201e402080370942266c0349517011a1e840ab8091001e0c0a048ce910b1e14dc01b871b01621f9a046c7472bde0dd203cd3f9008200dc250899b1f6e01a41fe80790f4a5e84124905a80f35e842c7806d0492007c907813329fa0c2c14882af079e062c0ee8e0f106101a601b82b5227e115c98680410c9a266ca0c86f104d2211411787b5028a170401f801f2cc213c40f48677009e4192007c00f03e101160f18068806f00dc022802f002620aa022c045006e0232022c037008a01e40094045808a01e6545800280d307940f38280808b00dc0348079105614a4aaf4037808a0b0415f8037007a17cc10b81510a6202162b68d0e808b00bc03c807d147601a40f9852b008a040203ec0ad0326000a034c06903e601e403e80850122000a042c82b03e614b4042802d2abd021616182bf058253cc01e407f84ee000a034c07d00fe20ac046807d00fe021441580570ce200bc43b8068811b00bc05e408580fe01f401b882b010a023401e9531019e1e843d282ac811b01f4042842f0c8e17dcc3480f33079021603e882b03e601fc01680bc80ff082c16182bf0582021203ec03b091201f416182bf058213dc2b8856900fe02160e5803c80ff17bc01b80090abe31643eb807f021a1eca03fc107007901f6017801280f301e402b851d003d01e602197c90541015602a80b680ef142427f81d480b30814086405585820b0c87b404f8a1a145c0464037806e178c021c01f0073074428b80c50336098a01bc5e30b6200dc05d804f007200bc0214039809e00dc05d85e30b621ea43d580030072191c1364039807254c2027c04f006e02ec5c58a3b00061564029c2c33125013e3d4908e808b024c00140378bc620ac2d881f3008a1ea43d58f570a5200dca98826704d614d2022c5e3105616c40178a3b008702f401cc529006f0b041619630805f07cc016c269000500ae01580c505ba007a015c02b050606bc1d6801f0f7e32b2015c1af195a30c46568101035e0d6c26d801f148a0932013c3cb317e62bc16b8270802f038c7ea40118b26015a003c5850afe329a001c017000e009c0018011150a04dc0f98257047e09bc5124017800600440138a850bfa04da003c0110006009c5428137000e191c25f85f6800f000c0088027150a0b3416782c303e6095c11f802f0002132c0038ee71dd63b8477a8695014a55a442e8879050a0e0c0e985030eba3bea003c02700060044542813703e6095c00082cd089e00bc74880370056005c38e8006802f000c0138011150a07cc12b8001005a16940178037059a113c08e8016805718f425e882a802f00440018027150a07cc11f8257000200bc01b80ef005a081c43d802b004e000c1668045040e204400b402b8022000c0138a85005e07cc12b8001006e00b42d282cf0996014c166844f067600440018027150a00bc0f98257000200dc11f802b114a22bc8a3880711d6026c7f898f106463e1201bc04320a500ae077800100560cfc7fd402d80060b0c0138011150a07cc12b82cf0002132c166844f005e182c3258223045200e4021802d006d010e82798e71fe900e681098e71fdd00b6052802c806f009c00181f3044608a4325825710ba23ac3ae9004805b000434a822910f2229c1428383070a00ac317903c8057639c5288ff10fe61ff2013c003004e0b0c03f882a804f00ac15e80268057000c008802b01ca04da015c003004e02b400881f3047e09d4130802b1de23b6477c8eeb1dc200e431c82c11daa560c18986cb1dad00ae0f9826104ea009c0018011057e00ac82b9003067e41e2015c1f304ea098415f802b1f863ebc19f8fc6805707cc11f827504c20b040168603000218cc01580ad0d9600dc021858b2b0607cc13a82bf04c23a3c7fa8ff903e6098441586d1097a001c31080ad272e0a52021c0ad0d960c146d9855b0e2e013c1898e871d0a010a027c7171d363a74021c62100fa0e4c180403780563dbc7af8f671eb618e4abc83132b7100b600f80ad0d9600b400086a10c7661a424a804302263d7401b8f768087616c83f8fcb1ffa42347b88f9d0c722eecac1402d8d5e00b40218fcb1fae42343dd83131f39010e0898f5d1eee126401bcf6f12763d7a016c0ed20a1009e0018011004e00b401b8ef9210a010c31c802b03e620ac11f827504c2125425f90572006423402a8445010a100a021c011005a01640014037805a009c0018011006e01640088ef1007218e473b8e75000607cc415823f04ea098426380131dd63b8430f869d0ca63b5c1899583014100de0138003002201dc09b8043005607cc11f827504c220ac24a8037009e0c4c83f8ffd0c720154ab5917730a1013e015803706260624027802b0c72111442d4043805a004403b81370c76009c001804303e6) (ReplayFast.packedGroup 6 0x1b9c011400b818a024c005819907a6006a005c09300ee00dc00d857f014205ac04680c5012607dc005815f00ee0544146815703aa1abc028877f0be2006c0bd83cb019e0f5c0408205038a029c3d287a90a76485c17c86e3016611fc27d81c10022037c2bb802308420bac17187fa801701dc0498051014205ac0dd8037001602a439f8757242e4bac15882e5018609ec1d883f5023d030e0bd9370815300dc005828b003601dc062809303ee0144050816b0afe14bc0548387042202b4975822703aa55741b9803f251a248c4959127103e4fac13d817b0796033c0f781c501d64a8c00f40a9851605ac30386f50eb202041e582d104f64fac2f688490842237c335928d0cda00fc3af83730269002e00d8077018a024c0fb80a102d615fc01b800b0c0e184430980810796023613d93eb1092237c046400b80ee031404981f7014205ac0dd80370016182c39f8757242e075c97582e5003e03140ea80510152081401e817b059e07ba054c05107460f2c13d817507ea4df4054803e8017006c02880770afe031404981f70efe002c061872106a20e1cbf0848f0d5a07540e280a70b864fa444c8011003e032c29488d507fa00f40bd83cb076a081404785710255030e0058077012602840b580ad25d6007c0288899018a07540dd81f70036175c06580c3026605640e68839224e4fac13d817b0a71030e6928337007e2e9c33b80728017006c03b80c5012607dc02880a102d615fc2f880372f3e0c0ca818019001605e409780c3015a1aac0ea803f251a248c4959127103e4fac13d83cb019e07bc053801f01d6436a061c387064a072c07080bc814300dc2d340938142006a03bc0f3012604340c080770a26030c39080d300f200fa061c09301e604340c08077018a006c86588ef118223b48e5800d0f5e030c35783a30696060c3de97c10196007a079c09302d604c40a0851301e504c60b585e302ae024c00d810d0f5e03fc390829707fa132427c80f38036432c4769127001a03cc9f5825e81e7006c2eb89e4812f16c42e087b4812703140b4809702d648ec4a588df0126006a057c01101ea06c204bc01b0afe03140b48037031209ec8648923011901de00d857b0bae0314057950f03c101be0a481f48037006c028c0c500fe07240de401b818a07240fb81c3012e01dc0cc806f01e6006c098873d10f601441e382931cb901461aa803702d60bf41738051206904c600d85e10be2164429b854f015a1ed48e6815b027a057c021828d01be077490081db03b203540cb40df82fa037a079c07701e6177c0628199005615bc094873121420d5482d81a5150e0ba4c2440f3818a0664015818d000215bcb2b809d8e62428203bc097018a492403b816b013a075401594b7126e449c0dd80c50ade3aec2d581c5019e4fac13d409da49201dc0b5802b0bba057404b80c503ee26dc69187210ade478c1eb818f126d01de924815d012e164406281f7078e027413886f910f607144db81310e9201dc0c6859b0aa2079cac280f2812f03140b4816d04f6025c9249313005505b60b6801f02f603140b481f7249200ac10d8c0d2c1e07141d08b8d1cbe075210dd249005603140b5823903aa177c41182ed02265b449824185831205aa0a0c0af23ba086a03fc185020101f606a8056805b00b401b856e805b01fc41584bf00fa07cc016986a80ff007c08081f300fe05040dc42218a3a423a10cc4b70279063ea16818e81e319e407895c52f1a1c220f8c48903e1084e030809882d705ac13f41b981ea000a0b5c16b0079018e0318577013204120b5c00d02d606e206fc0df0aed05ae13f801f018a05aa02dc05b09e9080e07181130a99080601d80b883ff015cb02812a83e3016c27841e7806e165a05cc0370171078e14e989e83bb00dc1df41d9806e09e20ebc15705dd03e624a80f883a7178c5bc41d18b9a4c820e5c61d0dd10726006803c838f00dc3ed41af806e1e6a0d6c0370919067601b8608833700dc3c7419382ae1f120c8c0370a01062e01b8258804300dc0104189806e11420c0c0370b5105be0ab929082cf00dc731401b806e006a0b1c0370359057e01b84ee82af00dc2384151806e128204cc43d0131051e21e841c827f10f420c4137887a1a2202bc47900ad04ae23980568247104402b411d8a42015a08bc45f00ad045623080568227102402b4111881a015a083c45900ad041622b805681fb114c02b40f78cfa015a079c40f00ad03be33f805681db119c02b40e788da015a072c45d00ad02260448056811f023c02b40e38b1e015a06fc43300ad03562188056819b18641ea40c3806e076205fc4350ded02de110848104a22c0a05ac5c10b8602dc1ce40af818a03540c840ad806e178c2388146815304cc35540a1a19623c446f80938afe00dc046d28d023d015616181ca809300dc15d82590f69010e01b82b5009a19344cd8079108a09043d7400f842a41ea002c041001e0014326930d227e266c92480930715001600786f10082012439086492696266c485809308c2119401f80a100aa1abc3d280050086023407340a1807e1e7c0218677215d015692480710a6e0224748803d06ba011405e80550b8d026e0ef981c8093003c02481a9033e0ce2024c00f00923edc0cf854e811b419c12790ae80931bc4024808d299e014c05e4049801e))) (q (ReplayFast.packedGroup 6 0x11a005c2c70046082402080b1008e018408280771d22002c030823d0cce260a023c2c70116007a020c0b1003e008c01880470082015416382bd017a013c7798059007d013e28e811100b6013a02cd1830cee3df40878f5080ab010402380b1003e008c018805d0cda00fc02a8ef300f6048c0038059017a1abc385982d1225016602e80b10c7e0104341865f057e0164033405d8162007c0118031007e010446280558a3a145c28f811104c5014e0ab80048097198c03e4035808e038405584928047047c01e8031006a045c08a804b016e017401182c300aa014c294405d8582042c2948055896e12e405e4023806a045c08a8031009602dc01183cb0219008e01a8117022a00c402580b701fa0b64873820b0512014c2948111004605fc0354053819e0432025c23f006a03f40728031058e0b2415e82c5009600f408080518be6125c0bd98bf0b8615dc0b584f722c614a45d180130add012e01e8043858e0b140424035803e00c401e8053009600d409f81470972183c02180bc8097014401e81010062011c0258b37096e12ac05e81df057e0b0416180b12b8a4e0c01f80cf017e4fcc33c807b229e0b7c77f405380a6105459b4053966e00d401e8031097202f410580438582010a028c101006201040cf81a9006a013432498e5017a0b0402080310202067c0d4804d0c9200d4c7280bd0ee600f4021c0432b8901366d9833901e5010e15f8054802f035c00b40358c8a0862018c37700624c3401a8043054e0acc326804d027a038c02985a302ba05ec00f81b1063e014477e8f4902d6043c5d183a30a21014e01880350086087401f86f103520d12021c031008615ba028c31f0b66051201ac0310086087401a856f007e017482d4035843a05da018c101006a00c4089821d007e01b410780070cee014412a88650ec900c6018864d009a051c9428721043a007c01f867b0b120ff43af892b0d16069a028c36901fd00d6326804d006a0874028832b2cf60b6a028c06700e615ba018c5e30c9a01342ef8147096a00c400f856f211e147c28682f7020607c2018c01f0c9a01342ef81470bc612d42da821d040e014c018803d02a601442b7812680a7081c18f88990ade006e00d80668063193402685df028e16d401a8207007a05ec0d8801b218222642ef864d009a00d401e817b0362412c26084b502ca00f42da804d040e0f74260864d009a177c0a384b5006a3a4404f8207059a0b14095812d00ea018c01e80690062014a095c02300362e3c3fa4127a11e048628f850d05ed002e0308094800f002c003405d8016017208dc00b03c503fe00582b881e7002c14840f18016049a06fc00b04b50356005881c81a7002c0fc40cd8016073a065c00b036d032600581b4818b002c0d540ad801632ba054c00b0345026e00581a0812f002c0ca40798ade003c2944071841a082cb988ba302d5014e835897320cd008606c802a801f003c0ab8037016200940cd8193012e00840ab800f004a00dc058819b120a014c0094025806e02a2010c14d026e044a007c025006e0a9c005800f00f200fc14880ad0e42009427c803700e2125400f83650cee00843cf96b512561a2c40f89152e661c2c371809b018a0afc160828b2b8a04340fe87d70eb20a348ae86250c921fc47b4899d20c5031601280370551026e27c811d00f6026c2c480bb023603c2010c16f0f0202b40128157006e00842a480c4801f01e4007800b052207f42ad40c585521caa04dc5e302ae57143b1942e806b00442c88146804b055c01a80250026178c0ab809b2d222414062409b82ae178c00980250136192c01b821f028e0acc062c4d10912571204dc09b0b22040204dc013006e026c1bb91cc8137055c2f180c5013500960098157004a038c08991cd0192052c0e940c9821a085408080e3022647343cf80130bc6080cb3d853702ae00dc03880f502aa03243a180cd09161f2426880df07f5032606a80f7061102b60ab8035815a04343d74025806a0094039c0ad02190096005801309f200dc3c984950e42026c012804d043e00fc0a682912d9e19dc4958073122a5ccc385868f03c61b1c817409b802600dc058865a806b004c0ab816f29261eba007c5e3001e0322010c15701fe00dc3a88ff305522ae2007c0d3004200dc00780e3224200d2007c00f0196008201ac09b0069003e010812101e6003a090c0210bc612ac50b9120801f00843cf800f2241034e01080d301e704bc9c640d38042034c3c2981c81a75f2c62c95c4804301c40e3802105f9032e01a8037013503260c08424818b544ca1880bc8037023c00d40b385d61c5c35a40a985520acc00940a783d205dc125817320b902861e3816a8127169c0b5408182d60624015405187f207c200dc0890045003608581f0801700f4049800b0056006c397857f00a2020400880c502c205ec00681fb014205acb0783c5181a0e840e28159011e253400181b1007e077c2d386930dbe08941a692b702d204943b482e506423fb452581430242248c29990330c721bac27640a18016007c015801b0e5e15fc630932f019224f446f92b7023d024e00d853f00161d3c015872f011b15bc85040818102002c058856f1285020600d857d001600acaf380510a7e031400181c90ade066433a90970352067c88d826b026d01de29e85bb0b7e) (q (ReplayFast.packedGroup 6 0x3e065809700135b6c0064007801a001c06585130b9a2792003c00d00fe01bc0658d2f11da001c004802d001d001e003800c8027015c0118308800f1ee40658513000d003e5e980cc801b009c00a40018f260004006856f20b500361ad80cb037e144c2ec86bf0bf623bc8dc800d0692004c3ca8769001e00d2009c0270e6203cc39085d90a2617ec479891511de00043c9856f01aa007c009810127ee0574018804c801b176428985fb11de46e4a5b800c80271afc0208a210d6e1d74835400d812e176428985fb11da472c00780932392097a000c7930001002e37180208003009c0008012800b033c0624001800200e40054001802e00940158001069a1c0401e80f30cee19d401f8373000a007c00680d500de038c2a88171003a032a002c6e30082001200bc02b003e005c0068517269e176448c9205007500f60158731004900ee2fd80ca807309d401c4025811a0006390834d000209d401d801e8003000400f40138056021c00a4001802600ac00b86bf007a0094000403d801a00ac00b86bf0bb21c841a683730a4601ba01dc02b007e005c33b87610d7e145c9644027801a007a00bc015001b053c00b835b004e000c067827b02ea0e9c0064027820200f401d8185004d00ee01d8517023200f200bc00d2e1a02b2006c03b001a00ac07c8093300602b2006c35b001a061413d81750756475c90e80ad0366028400b400d86b600341d298732446225c056912727d609ec06783cb20e6000e00185288087000c0ff40418006059a01dc00304c500e60019664804b000cb2b401580060322007c00302ce0362006c003007100263bb876b0101001e062809706fa032a001c003003e001c110801f000e000c01e800d024d001e2b78157000600940cd8037002a02f41618004800700ec003800f0006037400f8009013201b401f80bb09f219e4ae297f30dc616b438440098076003c00182b30552040400380dd0022041c02080090079010601f80e70112604c524403b801e00940944009858a0b1c164804300a1001e00381010082067c0944007801e000c02084bd007613e4080803d12ae00ac2b7800902f600ac1b980070196061c2e785fb11e2237c6cd80ae800f1aac390800712210106012800e8077000c0114027804e05aa01ac69302d500cebee816a805f0a3c0b5402d981a05aa010d7d902d5006eaf6816a803353e40b54017832205aa007c017021a0064007856e802f000c05880030032005c272803f073e19044d840198006005c2728019017a008c6798101007a0afc24b40198006005c11380030046005c2728cf3020200f4061810d0035003e007803b059602e200bc019002e04040018023092a421c0338f4901620b1415f8033035200fcc48902d056a046c000401b820203cc03380b1035203c482d40178006008c01e8019033a17cc0808071004203cc00b95c500360794033802d059e039c512402d8976000c0118ebd00ce0e24083819f035203d404789831f4e255c11787192fa2622a00dc49721ce070400d401781e6000c011803d02023034085849721ce019c67982b5033e005a010c0190006008c038803d0042040401695c50912042c05f849719e60f04017803f20c219e484b402f8216439c0bd810906e602cc1e1402d8006047c08e823f05c613e401680cb01be137c066402d803e000c011819d005600f408084f9005a5fac4798915145a1abc3958cf30d26125c16f81ec805b0bdc0568357123900861eb83cb00e1006601e810d019e01e401e810d079608042b7400981e61d3c04e4003805e002425f800303e600dca988125020206e4ae280cf00790026001802d0179000e0108037006a049401b84b7000605ac15f82c304e1000e0d7816303e60e0c00184a904e6002400c804d2aba10b201ac2bd05860b0400f8021097e058c0d681af0c4a00d40f9823f00063d2484f8f7b1faa401c13980c70baa560a01ac2bf0582085a010c037004100560188064802700fc33b800b8ade425a002c01f0046001428e85170a1a147c13180db05ed0016011801505820b2c0208013006a002c0588031000a00fa009c0230c8a013a002c2050ade1d640098683000a2312020c10d006b008c8474015807a007c01180350162010400a8047008a002c011803100960254c09819f0ee600fc14083cb00a5012e01880230162002c00a80450095014e041809100a60494129404b807e04040d480890cf2020a023c05f02f60252022c5f30c7e03b482590611f4614dc0bd8454802b002c0588015008e011416c85a3079617cc31f802303d61a0c0868ecb08a9011600a800b008202c41058289057e00f41ee817f0ad60112023c01f004600d200ac00b003e008c0188015056e0aac01a8ef3118a03ec0688047072202940518f0e802b002c05880230062005401f40479ec2043c790400b858e008c00f800b006b147402d812080170104058802300160adc01a821301da624a01ac00b056e02c401198930c7e198c8308023058a002c15b803531260b1c02080b10d06082411d86670096159c0088281040a029a01ac00b006a0094011856f211d00d6163802300163bcc023805b057a0b14a7c854b056e082402080b500aa242c29b80e300960a1c356803480ab008c00582b7009f18fcc494047816204ec00f400b808202c4011800b0426) (ReplayFast.packedGroup 4 0x4e003400180010055000e006800b0196144c2e680370b0a17ec47888df251a00fc00780030e421d7c6c7866d0025000e006800f0196002c00485850a2617342fd88f111be4a3401f8007018a1dfc01b80050f6a17840c38a0101e60bac35581331e9a004407a80030085003e00680cb0012144c2e685fb11e2237c91488ef118223b400380c50efe001406685e70152026c037937b21a22b14388866f0ce61c8401487b50bc2061c29787250a8204e442681d1220610a435993390182007a004c009000e03141e5800d0196144c2e685fb0d5e23cc48a80d3000e03140af8151051a1dfc35887d68017003421085710ae6032c2898009000e031469788ed11920014066847f09c212b407586e30796613c3eb40058012001c00240098196003c2b88097000e031400580cd001200ca005c0cb084215c404b800d000e0314697800911da232400584ac801f003400780cb0b9a001c06280d300024b6c015803f006e005400b81f50027004407a8012802f003428985cd0bf623c446f8001005600dc2c2866d01de03dc796875f06aa1c84079801b00920844017818b0622006411587ae802b003406585130b9a17ec47888df11de2344000802b006e4b6c01f96ad248e01bc1a6835501e6492410e80e9030d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39345 : (runProg 6 (evenMask 217) (s39345,get4 s39345 0) p39345).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h56 h60 h64 h72 h78 h80 h87 h88 h91 h94 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s39345 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,(R (R Z7535 u30 30) u94 94),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4212,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1745,(R Z5024 u112 112),Z1745,Z1745⟩,⟨(R u49 Z2491 49),Z5715,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z163,Z3572,(R (R Z7777 u30 30) u94 94),Z163⟩,⟨(R Z1064 u23 23),Z4514,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u45 Z1898 45),(R Z5150 u78 78),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6086,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z341,Z3771,Z341,Z341⟩,⟨Z1305,(R Z4750 u72 72),Z1305,Z1305⟩,⟨Z2053,(R Z5280 u112 112),Z2053,Z2053⟩,⟨(R u56 Z2846 56),Z6869,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4020 u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1465 u124 124),(R Z4874 u72 72),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u43 Z2246 43),Z5455,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3137 109),(R (R Z7193 u30 30) u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3397,(R (R Z7598 u30 30) u94 94),(R u65 Z32 65)⟩,⟨Z923,Z4280,Z923,Z923⟩,⟨Z1784,(R Z5058 u78 78),Z1784,Z1784⟩,⟨(R u113 Z2520 113),Z5753,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3619,(R (R (R Z7796 u30 30) u64 64) u94 94),(R u1 Z195 1)⟩,⟨(R Z1118 u24 24),(R Z4570 u112 112),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1964,(R Z5172 u78 78),Z1964,Z1964⟩,⟨(R u113 Z2714 113),(R Z6568 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3854,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1337,(R Z4773 u72 72),Z1337,Z1337⟩,⟨Z2076,Z5321,Z2076,Z2076⟩,⟨Z2946,Z6953,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z603 80),Z4070,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1518,(R Z4915 u78 78),Z1518,Z1518⟩,⟨(R u45 Z2306 45),Z5486,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3186,(R (R Z7261 u30 30) u94 94),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3456,(R (R Z7700 u30 30) u94 94),(R u65 Z65 65)⟩,⟨Z991,Z4332,Z991,Z991⟩,⟨Z1847,(R Z5082 u78 78),Z1847,Z1847⟩,⟨(R u113 Z2552 113),Z5777,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z251,Z3672,Z251,Z251⟩,⟨(R u88 (R u87 Z1177 87) 88),Z4644,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z1986,(R Z5203 u112 112),Z1986,Z1986⟩,⟨(R u56 Z2749 56),Z6613,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z471,Z3878,Z471,Z471⟩,⟨(R u27 Z1366 27),(R Z4798 u72 72),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨Z2175,Z5372,Z2175,Z2175⟩,⟨Z2982,(R (R Z7004 u30 30) u94 94),Z2982,Z2982⟩⟩,⟨⟨(R u109 Z659 109),(R Z4122 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1607 87),Z4950,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2325 109),Z5606,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3237 u59 59),(R Z7443 u64 64),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3505,Z7748,(R u65 Z117 65)⟩,⟨(R u88 Z1022 88),Z4430,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1876,(R Z5118 u78 78),Z1876,Z1876⟩,⟨(R u113 Z2604 113),(R Z5830 u112 112),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3721,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u88 Z1238 88),(R Z4704 u112 112),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2018,(R Z5242 u112 112),Z2018,Z2018⟩,⟨(R Z2786 u120 120),(R (R Z6797 u30 30) u94 94),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z3979 u72 72) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u60 (R u27 Z1423 27) 60),(R Z4850 u72 72),(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨(R u107 Z2227 107),(R Z5403 u112 112),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R u60 (R Z3074 u59 59) 60) u64 64),Z7089,(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩,⟨⟨Z750,(R Z4157 u78 78),Z750,Z750⟩,⟨(R u88 (R u80 Z1659 80) 88),Z4985,(R u88 (R u80 Z1659 80) 88),(R u88 (R u80 Z1659 80) 88)⟩,⟨(R u109 Z2361 109),Z5630,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3314 u112 112) u120 120),(R Z7478 u64 64),(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3372,Z7552,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4221,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1768,Z5034,Z1768,Z1768⟩,⟨(R u113 Z2507 113),Z5723,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z176,Z3579,(R (R Z7782 u30 30) u94 94),Z176⟩,⟨(R u87 Z1071 87),(R Z4533 u112 112),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u109 Z1918 109),(R Z5156 u78 78),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z6314 u30 30) u94 94),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u87 Z345 87),Z3813,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1310,(R (R Z4755 u72 72) u78 78),Z1310,Z1310⟩,⟨(R u56 Z2057 56),Z5290,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z6880 u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z579,(R (R Z4032 u72 72) u112 112),Z579,Z579⟩,⟨(R Z1490 u30 30),(R Z4881 u72 72),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z5462,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u109 Z3145 109),Z7225,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3415,(R (R Z7602 u30 30) u94 94),(R u1 Z37 1)⟩,⟨Z930,Z4291,Z930,Z930⟩,⟨(R u43 Z1802 43),(R Z5064 u78 78),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2524 49),Z5759,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3635,Z7818,(R u65 Z221 65)⟩,⟨(R u88 Z1124 88),Z4584,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1969,(R Z5181 u78 78),Z1969,Z1969⟩,⟨(R u113 Z2725 113),(R (R Z6578 u30 30) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3861,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1347,(R Z4782 u72 72),Z1347,Z1347⟩,⟨(R (R (R Z2099 u72 72) u112 112) u120 120),Z5341,(R (R (R Z2099 u72 72) u112 112) u120 120),(R (R (R Z2099 u72 72) u112 112) u120 120)⟩,⟨Z2952,Z6965,Z2952,Z2952⟩⟩,⟨⟨(R u80 Z608 80),Z4082,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1576,Z4922,Z1576,Z1576⟩,⟨(R u45 Z2311 45),(R Z5494 u112 112),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3198,Z7266,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3463,Z7718,(R u65 Z69 65)⟩,⟨Z998,Z4344,Z998,Z998⟩,⟨Z1856,(R Z5089 u78 78),Z1856,Z1856⟩,⟨(R u113 Z2556 113),Z5788,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z261,Z3680,Z261,Z261⟩,⟨(R u88 (R u87 Z1181 87) 88),(R Z4656 u112 112),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z1990,Z5213,Z1990,Z1990⟩,⟨Z2768,(R Z6669 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z478,Z3882,Z478,Z478⟩,⟨(R (R u27 Z1384 27) u59 59),(R Z4806 u72 72),(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨Z2201,Z5376,Z2201,Z2201⟩,⟨Z2992,(R (R (R Z7008 u30 30) u64 64) u94 94),Z2992,Z2992⟩⟩,⟨⟨(R Z665 u78 78),(R Z4130 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1614,Z4957,Z1614,Z1614⟩,⟨Z2329,Z5610,Z2329,Z2329⟩,⟨Z3242,(R (R Z7454 u30 30) u94 94),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3519,(R Z7762 u64 64),(R u65 Z130 65)⟩,⟨(R u88 Z1027 88),Z4436,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1880,(R Z5125 u78 78),Z1880,Z1880⟩,⟨(R u113 Z2617 113),Z5842,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3739,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u27 Z1257 27),(R (R Z4733 u72 72) u78 78),(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨Z2032,Z5259,Z2032,Z2032⟩,⟨(R u56 Z2795 56),(R (R Z6830 u30 30) u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z510 u78 78),(R Z3988 u72 72),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u60 Z1431 60),(R Z4858 u72 72),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u107 Z2232 107),(R Z5411 u112 112),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3105,Z7132,Z3105,Z3105⟩⟩,⟨⟨(R u80 Z755 80),(R Z4168 u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u88 Z1669 88),Z5003,(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5636,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3319,Z7483,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3380,Z7557,(R u65 Z24 65)⟩,⟨Z894,(R Z4234 u112 112),Z894,Z894⟩,⟨Z1772,Z5040,Z1772,Z1772⟩,⟨(R u113 Z2511 113),(R Z5733 u112 112),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z183,Z3595,(R (R Z7787 u30 30) u94 94),Z183⟩,⟨(R u87 Z1082 87),Z4553,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u109 Z1931 109),(R (R Z5160 u78 78) u112 112),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2686 49),(R Z6400 u64 64),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z357,Z3826,Z357,Z357⟩,⟨Z1317,(R (R Z4760 u72 72) u78 78),Z1317,Z1317⟩,⟨(R u56 Z2061 56),Z5302,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R Z2916 u59 59),Z6898,(R Z2916 u59 59),(R Z2916 u59 59)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4048 u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1507,(R (R Z4897 u72 72) u112 112),Z1507,Z1507⟩,⟨(R u107 Z2272 107),Z5467,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3153,(R Z7247 u64 64),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3433,(R Z7629 u64 64),(R u1 Z41 1)⟩,⟨Z934,(R Z4296 u112 112),Z934,Z934⟩,⟨(R u107 Z1818 107),(R Z5071 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2528 49),(R Z5763 u112 112),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3642,(R Z7839 u64 64),(R u65 Z232 65)⟩,⟨Z1131,Z4596,Z1131,Z1131⟩,⟨Z1975,(R Z5192 u78 78),Z1975,Z1975⟩,⟨(R u56 Z2736 56),(R (R Z6585 u30 30) u94 94),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z455,Z3866,Z455,Z455⟩,⟨(R Z1354 u94 94),(R Z4788 u72 72),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5347 u112 112),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u60 Z2959 60),(R (R Z6992 u30 30) u94 94),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z615,Z4096,Z615,Z615⟩,⟨(R u27 Z1584 27),(R Z4932 u112 112),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u109 Z2315 109),(R Z5502 u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3207 u94 94),Z7405,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨Z88,Z3488,(R (R Z7735 u30 30) u94 94),Z88⟩,⟨Z1005,Z4361,Z1005,Z1005⟩,⟨Z1863,(R Z5094 u78 78),Z1863,Z1863⟩,⟨(R u49 Z2576 49),Z5800,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z268,Z3708,Z268,Z268⟩,⟨(R u87 Z1185 87),Z4672,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1994,Z5220,Z1994,Z1994⟩,⟨Z2778,(R (R Z6722 u30 30) u94 94),Z2778,Z2778⟩⟩,⟨⟨Z485,Z3886,Z485,Z485⟩,⟨(R u27 Z1415 27),(R Z4828 u72 72),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨Z2205,Z5384,Z2205,Z2205⟩,⟨(R Z2996 u124 124),Z7022,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4146 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R Z4961 u112 112),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u45 Z2333 45),Z5616,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3260,(R (R Z7458 u30 30) u94 94),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z150,Z3528,(R (R Z7769 u30 30) u94 94),Z150⟩,⟨Z1031,(R Z4450 u112 112),Z1031,Z1031⟩,⟨Z1884,(R Z5140 u78 78),Z1884,Z1884⟩,⟨(R u60 Z2636 60),Z5862,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z305,Z3760,Z305,Z305⟩,⟨Z1273,(R Z4740 u72 72),Z1273,Z1273⟩,⟨Z2044,Z5266,Z2044,Z2044⟩,⟨(R u87 Z2828 87),(R (R Z6849 u30 30) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z3998 u72 72),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1451,(R Z4862 u72 72),Z1451,Z1451⟩,⟨(R u107 Z2238 107),Z5434,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3115 45),(R (R Z7139 u30 30) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u80 Z809 80),(R (R Z4172 u78 78) u112 112),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5007 u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5645 u112 112),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3324,(R (R Z7513 u30 30) u94 94),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3388,(R (R Z7579 u30 30) u94 94),(R u65 Z28 65)⟩,⟨Z907,Z4252,Z907,Z907⟩,⟨Z1779,(R Z5049 u112 112),Z1779,Z1779⟩,⟨(R u113 Z2515 113),Z5742,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3615,(R (R Z7791 u30 30) u94 94),(R Z190 u72 72)⟩,⟨Z1101,Z4562,Z1101,Z1101⟩,⟨Z1955,(R Z5166 u78 78),Z1955,Z1955⟩,⟨(R u49 Z2700 49),(R (R Z6498 u30 30) u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3831,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1327,(R (R Z4766 u72 72) u78 78),Z1327,Z1327⟩,⟨(R u56 Z2066 56),Z5317,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u113 Z2930 113),(R (R Z6937 u30 30) u94 94),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u80 Z596 80),Z4061,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R Z1514 u94 94),(R Z4910 u78 78),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2299 45),(R Z5476 u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7257 u30 30) u94 94),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3451,(R Z7696 u64 64),(R u1 Z45 1)⟩,⟨(R u87 Z969 87),Z4325,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u107 Z1830 107),(R Z5077 u78 78),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2532 49),(R Z5769 u112 112),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z244,Z3656,(R Z7848 u64 64),Z244⟩,⟨Z1140,Z4624,Z1140,Z1140⟩,⟨Z1982,Z5198,Z1982,Z1982⟩,⟨Z2743,(R (R Z6594 u30 30) u94 94),Z2743,Z2743⟩⟩,⟨⟨Z463,Z3874,Z463,Z463⟩,⟨(R Z1359 u94 94),(R Z4792 u72 72),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5364,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2965,(R Z7000 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u45 Z627 45),Z4113,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u87 Z1600 87),Z4941,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2321 109),Z5600,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3211,(R (R Z7414 u30 30) u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3496,(R (R Z7739 u30 30) u94 94),(R u1 Z100 1)⟩,⟨Z1017,Z4368,Z1017,Z1017⟩,⟨Z1870,(R Z5100 u78 78),Z1870,Z1870⟩,⟨(R u49 Z2588 49),(R Z5818 u112 112),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z273,Z3715,Z273,Z273⟩,⟨(R u87 Z1200 87),Z4688,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2008,Z5238,Z2008,Z2008⟩,⟨(R Z2782 u120 120),(R (R Z6784 u30 30) u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z499,Z3970,Z499,Z499⟩,⟨(R u27 Z1419 27),(R (R Z4833 u72 72) u112 112),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u43 Z2216 43),(R Z5392 u112 112),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3042 107),(R Z7033 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4151 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z4981,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2337 45),Z5623,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3294,Z7474,Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z159,Z3559,(R (R Z7773 u30 30) u94 94),Z159⟩,⟨Z1035,Z4463,Z1035,Z1035⟩,⟨Z1888,(R Z5146 u78 78),Z1888,Z1888⟩,⟨(R u56 Z2647 56),(R (R Z6066 u30 30) u94 94),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z323 u23 23),Z3764,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1290,(R Z4744 u72 72),Z1290,Z1290⟩,⟨Z2049,Z5271,Z2049,Z2049⟩,⟨(R u87 Z2833 87),(R (R Z6853 u30 30) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4010 u72 72),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1461 u91 91) u124 124),(R Z4868 u72 72),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨Z2242,(R Z5438 u112 112),Z2242,Z2242⟩,⟨(R u45 Z3124 45),(R (R Z7143 u30 30) u94 94),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u112 112),(R Z4188 u78 78),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u112 112),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u112 112)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5013,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5709,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3328,(R (R Z7531 u30 30) u94 94),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3353,(R (R Z7536 u30 30) u94 94),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4214,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1754,Z5027,Z1754,Z1754⟩,⟨(R u49 Z2495 49),Z5716,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z164,Z3574,(R (R Z7778 u30 30) u94 94),Z164⟩,⟨(R Z1065 u23 23),Z4516,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u45 Z1899 45),(R Z5151 u78 78),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z6134 u30 30) u94 94),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u87 Z342 87),Z3773,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1306 u91 91),(R (R Z4751 u72 72) u78 78),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2054,Z5283,Z2054,Z2054⟩,⟨(R u56 Z2852 56),Z6874,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z559 u91 91),(R Z4024 u72 72),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1466,(R Z4875 u72 72),Z1466,Z1466⟩,⟨(R u43 Z2247 43),Z5456,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3139 109),(R Z7201 u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3399,(R (R Z7599 u30 30) u94 94),(R u65 Z34 65)⟩,⟨Z924,Z4284,Z924,Z924⟩,⟨(R u43 Z1789 43),(R Z5060 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2521 113),Z5754,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3620,Z7803,(R u1 Z200 1)⟩,⟨(R (R Z1119 u24 24) u30 30),(R Z4571 u112 112),(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z1965,(R (R Z5173 u78 78) u112 112),Z1965,Z1965⟩,⟨(R u113 Z2718 113),(R (R Z6570 u30 30) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z406,Z3858,Z406,Z406⟩,⟨Z1341,(R Z4774 u72 72),Z1341,Z1341⟩,⟨(R (R Z2096 u112 112) u120 120),(R Z5322 u112 112),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨(R u60 Z2947 60),(R Z6958 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u80 Z604 80),Z4071,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1572,(R (R Z4916 u78 78) u112 112),Z1572,Z1572⟩,⟨(R u45 Z2307 45),Z5488,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3189,(R (R Z7262 u30 30) u94 94),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3458,(R (R Z7701 u30 30) u94 94),(R u65 Z66 65)⟩,⟨Z992,Z4334,Z992,Z992⟩,⟨Z1849,(R (R Z5083 u78 78) u112 112),Z1849,Z1849⟩,⟨(R u113 Z2553 113),Z5778,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z256,Z3675,Z256,Z256⟩,⟨(R u88 (R u87 Z1178 87) 88),Z4645,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z1987,Z5206,Z1987,Z1987⟩,⟨(R u56 Z2750 56),Z6630,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z472,Z3879,Z472,Z472⟩,⟨(R u27 Z1371 27),(R Z4800 u72 72),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2176,Z5373,Z2176,Z2176⟩,⟨Z2989,(R (R Z7005 u30 30) u94 94),Z2989,Z2989⟩⟩,⟨⟨(R u109 Z660 109),(R Z4124 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1608,Z4951,Z1608,Z1608⟩,⟨(R u109 Z2326 109),Z5607,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3238,(R (R Z7444 u30 30) u94 94),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3506,Z7749,(R u65 Z118 65)⟩,⟨Z1023,Z4431,Z1023,Z1023⟩,⟨Z1877,(R Z5120 u78 78),Z1877,Z1877⟩,⟨(R u113 Z2605 113),(R Z5831 u112 112),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3722,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u120 120),(R Z4706 u112 112),(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120)⟩,⟨Z2020,Z5245,Z2020,Z2020⟩,⟨Z2787,Z6803,Z2787,Z2787⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z3980 u72 72) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u60 Z1426 60),(R Z4851 u72 72),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u107 Z2228 107),Z5406,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R Z7098 u30 30) u94 94),(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u80 Z751 80),(R Z4160 u78 78),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u88 Z1660 88),(R Z4986 u112 112),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u109 Z2363 109),Z5631,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R (R Z3315 u112 112) u120 120) u124 124),Z7479,(R (R (R Z3315 u112 112) u120 120) u124 124),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,Z7553,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4224,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1769,Z5035,Z1769,Z1769⟩,⟨(R u113 Z2508 113),Z5726,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z177,Z3589,(R (R Z7783 u30 30) u94 94),Z177⟩,⟨(R u87 Z1072 87),(R Z4534 u112 112),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u109 Z1924 109),(R Z5157 u78 78),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z6316 u30 30) u94 94),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u87 Z346 87),Z3817,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1311,(R (R Z4757 u72 72) u78 78),Z1311,Z1311⟩,⟨Z2058,Z5291,Z2058,Z2058⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z6888,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4043 u72 72),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1491 u30 30),(R (R Z4884 u72 72) u112 112),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u43 Z2251 43),Z5464,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3147 109),Z7238,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3417,(R (R Z7603 u30 30) u94 94),(R u1 Z38 1)⟩,⟨Z931,Z4292,Z931,Z931⟩,⟨(R u43 Z1804 43),(R Z5065 u78 78),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2525 49),Z5760,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3637,Z7819,(R u65 Z225 65)⟩,⟨(R u88 Z1125 88),Z4586,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1970,(R Z5182 u78 78),Z1970,Z1970⟩,⟨(R u113 Z2726 113),(R (R Z6580 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3862,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1348,(R Z4783 u72 72),Z1348,Z1348⟩,⟨(R (R (R Z2100 u72 72) u112 112) u120 120),Z5342,(R (R (R Z2100 u72 72) u112 112) u120 120),(R (R (R Z2100 u72 72) u112 112) u120 120)⟩,⟨Z2956,(R (R Z6983 u30 30) u94 94),Z2956,Z2956⟩⟩,⟨⟨(R u80 Z609 80),Z4084,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u27 Z1578 27),Z4924,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u45 Z2312 45),Z5497,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3201,Z7270,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3464,(R Z7722 u64 64),(R u65 Z70 65)⟩,⟨Z999,Z4348,Z999,Z999⟩,⟨Z1858,(R Z5091 u78 78),Z1858,Z1858⟩,⟨(R u113 Z2557 113),Z5789,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z262,Z3684,Z262,Z262⟩,⟨(R u88 (R u87 Z1182 87) 88),Z4665,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z1991,Z5214,Z1991,Z1991⟩,⟨Z2769,(R Z6670 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z481,Z3883,Z481,Z481⟩,⟨(R (R u27 Z1385 27) u59 59),(R (R Z4808 u72 72) u112 112),(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨Z2202,(R Z5377 u112 112),Z2202,Z2202⟩,⟨(R Z2993 u124 124),(R Z7015 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4132 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u87 Z1618 87),Z4958,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2330 45),Z5611,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3244,(R (R Z7455 u30 30) u94 94),Z3244,Z3244⟩⟩⟩,⟨⟨⟨Z139,Z3521,(R Z7765 u64 64),Z139⟩,⟨(R u88 Z1028 88),Z4444,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1881,(R Z5126 u78 78),Z1881,Z1881⟩,⟨Z2626,(R Z5846 u112 112),Z2626,Z2626⟩⟩,⟨⟨Z300,Z3756,Z300,Z300⟩,⟨(R u27 Z1258 27),(R Z4735 u72 72),(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨Z2038,Z5260,Z2038,Z2038⟩,⟨Z2804,(R (R Z6839 u30 30) u94 94),Z2804,Z2804⟩⟩,⟨⟨(R Z511 u78 78),(R Z3990 u72 72),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u60 Z1432 60),(R Z4859 u72 72),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2233 107),Z5417,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u45 Z3108 45),Z7135,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4169 u78 78) u112 112),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u80 Z1670 80),Z5004,(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5638 u112 112),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3321,(R Z7485 u64 64),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3382,Z7558,(R u65 Z25 65)⟩,⟨Z904,(R Z4236 u112 112),Z904,Z904⟩,⟨Z1774,(R Z5042 u112 112),Z1774,Z1774⟩,⟨(R u113 Z2512 113),Z5736,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z187,Z3596,(R (R Z7788 u30 30) u94 94),Z187⟩,⟨(R u87 Z1083 87),Z4554,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1939,(R Z5163 u78 78),Z1939,Z1939⟩,⟨(R u49 Z2687 49),(R (R Z6414 u30 30) u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z360,Z3828,Z360,Z360⟩,⟨Z1321,(R (R Z4761 u72 72) u78 78),Z1321,Z1321⟩,⟨(R u56 Z2063 56),(R Z5305 u112 112),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u113 Z2921 113),(R (R Z6908 u30 30) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4052 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1509,(R Z4905 u78 78),Z1509,Z1509⟩,⟨(R u107 Z2277 107),(R Z5468 u112 112),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3158,(R (R Z7248 u30 30) u94 94),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3434,(R Z7632 u64 64),(R u1 Z42 1)⟩,⟨Z936,Z4305,Z936,Z936⟩,⟨(R u107 Z1819 107),(R Z5072 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2529 49),Z5766,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3649,(R Z7842 u64 64),(R u65 Z233 65)⟩,⟨(R u88 Z1133 88),(R Z4604 u112 112),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1979,Z5193,Z1979,Z1979⟩,⟨(R u56 Z2737 56),(R (R Z6586 u30 30) u94 94),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z459,Z3868,Z459,Z459⟩,⟨(R Z1355 u94 94),(R Z4789 u72 72),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5350,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u60 Z2960 60),Z6995,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z618,Z4100,Z618,Z618⟩,⟨(R u27 Z1585 27),Z4935,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u109 Z2316 109),Z5508,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3208 u94 94),Z7408,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3489,(R (R Z7736 u30 30) u94 94),(R u1 Z89 1)⟩,⟨Z1009,Z4362,Z1009,Z1009⟩,⟨Z1864,(R Z5095 u78 78),Z1864,Z1864⟩,⟨(R u49 Z2578 49),(R Z5802 u112 112),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z269,Z3710,Z269,Z269⟩,⟨(R u87 Z1186 87),(R Z4673 u112 112),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1995,Z5221,Z1995,Z1995⟩,⟨Z2779,Z6724,Z2779,Z2779⟩⟩,⟨⟨Z488,(R Z3902 u78 78),Z488,Z488⟩,⟨(R u27 Z1416 27),(R Z4829 u72 72),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨Z2206,(R Z5385 u112 112),Z2206,Z2206⟩,⟨Z2997,Z7023,Z2997,Z2997⟩⟩,⟨⟨(R Z696 u30 30),(R Z4148 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),Z4964,(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u45 Z2334 45),Z5617,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3261,(R (R Z7459 u30 30) u94 94),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z151,Z3531,(R (R Z7770 u30 30) u94 94),Z151⟩,⟨(R u88 Z1032 88),(R Z4452 u112 112),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1885,(R Z5141 u78 78),Z1885,Z1885⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z5868 u112 112),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z309,Z3761,Z309,Z309⟩,⟨Z1279,(R Z4741 u72 72),Z1279,Z1279⟩,⟨Z2046,Z5267,Z2046,Z2046⟩,⟨Z2830,(R (R Z6850 u30 30) u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u43 Z530 43),(R Z4000 u72 72),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1453,(R (R Z4863 u72 72) u112 112),Z1453,Z1453⟩,⟨(R u107 Z2239 107),Z5435,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3117 45),(R (R Z7140 u30 30) u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u78 78) 80),(R Z4182 u78 78),(R u80 (R (R Z824 u72 72) u78 78) 80),(R u80 (R (R Z824 u72 72) u78 78) 80)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5010,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5646 u112 112),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3325,Z7516,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3392,Z7584,(R u65 Z29 65)⟩,⟨Z908,Z4270,Z908,Z908⟩,⟨Z1780,(R Z5050 u112 112),Z1780,Z1780⟩,⟨(R u113 Z2516 113),(R Z5745 u112 112),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3616,(R (R Z7792 u30 30) u94 94),(R Z192 u72 72)⟩,⟨Z1102,Z4564,Z1102,Z1102⟩,⟨Z1956,(R (R Z5167 u78 78) u112 112),Z1956,Z1956⟩,⟨(R u113 Z2708 113),(R (R Z6534 u30 30) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z376 u24 24),Z3833,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1330 u30 30),(R (R Z4767 u72 72) u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2067,Z5318,Z2067,Z2067⟩,⟨(R u113 Z2934 113),Z6939,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z597 80),Z4062,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R Z1515 u94 94),(R Z4911 u78 78),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2300 45),Z5479,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7258 u30 30) u94 94),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3452,(R (R Z7697 u30 30) u94 94),(R u65 Z62 65)⟩,⟨(R u87 Z981 87),Z4329,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1833,(R Z5078 u78 78),Z1833,Z1833⟩,⟨(R u113 Z2549 113),Z5772,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z247,Z3665,(R Z7851 u64 64),Z247⟩,⟨(R Z1146 u94 94),Z4626,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1983,Z5199,Z1983,Z1983⟩,⟨(R u56 Z2745 56),(R (R (R Z6597 u30 30) u64 64) u94 94),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z466,Z3875,Z466,Z466⟩,⟨(R u27 Z1361 27),(R Z4793 u72 72),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5367,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2971,(R (R Z7001 u30 30) u94 94),Z2971,Z2971⟩⟩,⟨⟨(R u45 Z628 45),Z4115,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1601,Z4942,Z1601,Z1601⟩,⟨(R u109 Z2322 109),Z5601,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3232 u59 59) u64 64),(R (R Z7435 u30 30) u94 94),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3498,(R (R (R Z7740 u30 30) u64 64) u94 94),(R u1 Z101 1)⟩,⟨Z1018,Z4426,Z1018,Z1018⟩,⟨Z1873,(R Z5101 u78 78),Z1873,Z1873⟩,⟨(R u49 Z2591 49),(R Z5823 u112 112),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z283,Z3716,Z283,Z283⟩,⟨(R u88 (R u87 Z1228 87) 88),Z4689,(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z2009,Z5239,Z2009,Z2009⟩,⟨(R Z2783 u120 120),Z6786,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z500,(R Z3974 u72 72),Z500,Z500⟩,⟨(R u60 (R u27 Z1420 27) 60),(R Z4836 u72 72),(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R u43 Z2223 43),Z5397,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z3047 u91 91) u124 124),(R (R Z7044 u30 30) u94 94),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4152 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),Z4982,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u45 Z2338 45),Z5624,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),Z7475,(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨Z160,Z3564,(R (R Z7774 u30 30) u94 94),Z160⟩,⟨Z1039,Z4464,Z1039,Z1039⟩,⟨Z1889,(R Z5147 u78 78),Z1889,Z1889⟩,⟨(R u60 Z2648 60),(R (R Z6068 u30 30) u94 94),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z325 u23 23),Z3765,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R Z1301 u91 91),(R Z4745 u72 72),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2050,(R Z5272 u112 112),Z2050,Z2050⟩,⟨(R Z2834 u120 120),(R (R Z6854 u30 30) u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4011 u72 72),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1462 u91 91) u124 124),(R Z4869 u72 72),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u43 Z2243 43),Z5441,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3125 45),(R (R (R Z7144 u30 30) u64 64) u94 94),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R (R u80 (R Z828 u72 72) 80) u112 112),Z4192,(R (R u80 (R Z828 u72 72) 80) u112 112),(R (R u80 (R Z828 u72 72) 80) u112 112)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5015,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5710,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3337,(R (R Z7532 u30 30) u94 94),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3357,(R (R Z7537 u30 30) u94 94),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4216,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,Z5028,Z1755,Z1755⟩,⟨(R u49 Z2505 49),Z5719,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z165,Z3575,(R (R Z7779 u30 30) u94 94),Z165⟩,⟨(R Z1068 u23 23),Z4528,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u45 Z1904 45),(R (R Z5152 u78 78) u112 112),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2677 u120 120),(R (R Z6198 u30 30) u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u87 Z343 87),Z3774,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1307,(R (R Z4752 u72 72) u78 78),Z1307,Z1307⟩,⟨(R u56 Z2055 56),Z5286,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6875,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z565,(R (R Z4030 u72 72) u112 112),Z565,Z565⟩,⟨Z1477,(R Z4876 u72 72),Z1477,Z1477⟩,⟨(R u60 (R u43 Z2248 43) 60),Z5458,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u109 Z3141 109),(R (R Z7206 u30 30) u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨Z35,Z3412,(R (R Z7600 u30 30) u94 94),Z35⟩,⟨Z926,Z4288,Z926,Z926⟩,⟨(R u43 Z1792 43),(R Z5062 u78 78),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2522,Z5755,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z206 1),Z3632,Z7804,(R u1 Z206 1)⟩,⟨(R (R Z1121 u24 24) u30 30),(R Z4572 u112 112),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z1966,(R Z5176 u78 78),Z1966,Z1966⟩,⟨(R u113 Z2719 113),(R (R Z6572 u30 30) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3859,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1342,(R Z4775 u72 72),Z1342,Z1342⟩,⟨(R (R Z2097 u72 72) u112 112),Z5325,(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨(R u60 Z2949 60),Z6960,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z605,Z4072,Z605,Z605⟩,⟨(R u27 Z1573 27),(R Z4919 u78 78),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u45 Z2309 45),(R Z5489 u112 112),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3195,(R (R Z7263 u30 30) u94 94),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3460,(R (R Z7703 u30 30) u94 94),(R u65 Z67 65)⟩,⟨Z993,Z4338,Z993,Z993⟩,⟨Z1850,(R Z5086 u78 78),Z1850,Z1850⟩,⟨(R u113 Z2554 113),(R Z5781 u112 112),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z258,Z3677,Z258,Z258⟩,⟨(R u88 (R u87 Z1179 87) 88),Z4648,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z1988,Z5209,Z1988,Z1988⟩,⟨Z2754,Z6638,Z2754,Z2754⟩⟩,⟨⟨Z475,Z3880,Z475,Z475⟩,⟨(R u27 Z1372 27),(R Z4802 u72 72),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2177,Z5374,Z2177,Z2177⟩,⟨Z2990,(R (R Z7006 u30 30) u94 94),Z2990,Z2990⟩⟩,⟨⟨(R u109 Z663 109),(R Z4126 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u87 Z1612 87),Z4953,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2327 109),Z5608,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3239,(R Z7452 u64 64),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3515,Z7754,(R u65 Z127 65)⟩,⟨Z1025,Z4432,Z1025,Z1025⟩,⟨Z1878,(R Z5121 u78 78),Z1878,Z1878⟩,⟨(R u113 Z2613 113),(R Z5838 u112 112),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3733,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1254,(R Z4708 u112 112),Z1254,Z1254⟩,⟨Z2021,Z5246,Z2021,Z2021⟩,⟨(R u56 Z2790 56),(R Z6805 u64 64),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R Z508 u78 78),(R Z3983 u72 72),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u60 Z1428 60),(R (R Z4854 u72 72) u112 112),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u107 Z2229 107),Z5407,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R u60 (R Z3077 u59 59) 60) u64 64),Z7101,(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u80 Z752 80),(R Z4164 u78 78),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u80 Z1661 80),Z4989,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R (R Z2381 u78 78) u112 112),Z5632,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R (R (R Z3316 u112 112) u120 120) u124 124),Z7480,(R (R (R Z3316 u112 112) u120 120) u124 124),(R (R (R Z3316 u112 112) u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,Z7554,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4228,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1770,Z5036,Z1770,Z1770⟩,⟨(R u113 Z2509 113),(R Z5727 u112 112),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z181,Z3591,(R (R Z7784 u30 30) u94 94),Z181⟩,⟨Z1076,(R Z4535 u112 112),Z1076,Z1076⟩,⟨(R u109 Z1925 109),(R Z5158 u78 78),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2681,(R (R Z6366 u30 30) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R Z348 u72 72),Z3823,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1315,(R (R Z4758 u72 72) u78 78),Z1315,Z1315⟩,⟨(R u56 Z2059 56),(R Z5298 u112 112),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2893,(R (R Z6892 u30 30) u94 94),Z2893,Z2893⟩⟩,⟨⟨(R Z587 u16 16),(R Z4044 u72 72),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1503,(R (R Z4889 u72 72) u112 112),Z1503,Z1503⟩,⟨(R u60 (R u43 Z2252 43) 60),Z5465,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R u109 Z3150 109),(R (R Z7239 u30 30) u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3418,(R (R (R Z7604 u30 30) u64 64) u94 94),(R u1 Z39 1)⟩,⟨Z932,(R Z4293 u112 112),Z932,Z932⟩,⟨Z1807,(R Z5067 u78 78),Z1807,Z1807⟩,⟨(R u49 Z2526 49),Z5761,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3639,Z7828,(R u65 Z226 65)⟩,⟨Z1127,Z4588,Z1127,Z1127⟩,⟨Z1972,(R (R Z5185 u78 78) u112 112),Z1972,Z1972⟩,⟨Z2731,(R (R Z6582 u30 30) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z446 65),Z3863,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1349,(R Z4784 u72 72),Z1349,Z1349⟩,⟨(R (R (R Z2101 u72 72) u112 112) u120 120),Z5345,(R (R (R Z2101 u72 72) u112 112) u120 120),(R (R (R Z2101 u72 72) u112 112) u120 120)⟩,⟨(R u60 Z2957 60),Z6988,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u80 Z610 80),Z4088,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u27 Z1579 27),Z4926,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u109 Z2313 109),Z5498,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3205,(R Z7282 u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3465,(R (R Z7733 u30 30) u94 94),(R u65 Z71 65)⟩,⟨Z1003,(R Z4350 u112 112),Z1003,Z1003⟩,⟨Z1859,(R Z5092 u78 78),Z1859,Z1859⟩,⟨(R u113 Z2558 113),(R Z5791 u112 112),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z263,Z3686,Z263,Z263⟩,⟨(R u88 (R u87 Z1183 87) 88),Z4667,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z1992,Z5216,Z1992,Z1992⟩,⟨Z2770,Z6677,Z2770,Z2770⟩⟩,⟨⟨Z483,Z3884,Z483,Z483⟩,⟨Z1413,(R Z4811 u72 72),Z1413,Z1413⟩,⟨Z2203,Z5380,Z2203,Z2203⟩,⟨(R Z2994 u124 124),Z7016,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4138 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1621 u91 91),Z4959,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u45 Z2331 45),(R Z5612 u112 112),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3246,(R (R Z7456 u30 30) u94 94),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z141,Z3524,(R Z7767 u64 64),Z141⟩,⟨Z1029,Z4446,Z1029,Z1029⟩,⟨Z1882,(R Z5138 u78 78),Z1882,Z1882⟩,⟨Z2628,(R Z5855 u112 112),Z2628,Z2628⟩⟩,⟨⟨Z302,Z3758,Z302,Z302⟩,⟨(R u27 Z1266 27),(R Z4736 u72 72),(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨Z2041,Z5262,Z2041,Z2041⟩,⟨(R Z2813 u23 23),(R Z6847 u64 64),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z512,(R Z3992 u72 72),Z512,Z512⟩,⟨(R u60 Z1433 60),(R Z4860 u72 72),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u107 Z2234 107),Z5432,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3111 45),(R (R Z7137 u30 30) u94 94),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4170 u78 78) u112 112),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u88 (R u80 Z1671 80) 88),Z5005,(R u88 (R u80 Z1671 80) 88),(R u88 (R u80 Z1671 80) 88)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5641,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3322,(R Z7488 u64 64),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3384,(R Z7560 u64 64),(R u65 Z26 65)⟩,⟨Z905,Z4246,Z905,Z905⟩,⟨Z1775,Z5045,Z1775,Z1775⟩,⟨(R u113 Z2513 113),(R Z5738 u112 112),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3613,(R (R Z7789 u30 30) u94 94),(R Z188 u72 72)⟩,⟨Z1093,Z4556,Z1093,Z1093⟩,⟨Z1943,(R Z5164 u78 78),Z1943,Z1943⟩,⟨(R u49 Z2688 49),(R (R Z6416 u30 30) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z366,Z3829,Z366,Z366⟩,⟨Z1322,(R (R Z4762 u72 72) u78 78),Z1322,Z1322⟩,⟨Z2064,(R Z5306 u112 112),Z2064,Z2064⟩,⟨(R u113 Z2924 113),Z6911,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u80 Z592 80),Z4056,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1510,(R Z4906 u78 78),Z1510,Z1510⟩,⟨(R (R Z2294 u112 112) u124 124),Z5471,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨(R Z3179 u64 64),Z7255,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3437,(R (R Z7688 u30 30) u94 94),(R u1 Z43 1)⟩,⟨(R Z959 u23 23),Z4307,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1827 107),(R Z5073 u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2530 49),Z5767,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3651,Z7844,(R u65 Z237 65)⟩,⟨(R u88 Z1134 88),Z4616,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1980,Z5195,Z1980,Z1980⟩,⟨(R u56 Z2738 56),(R (R Z6588 u30 30) u94 94),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z460,Z3869,Z460,Z460⟩,⟨(R Z1356 u94 94),(R Z4790 u72 72),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5351,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u60 Z2962 60),Z6996,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4102 u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1588,Z4937,Z1588,Z1588⟩,⟨(R u109 Z2317 109),Z5598,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3209 u94 94),(R Z7410 u64 64),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3491,(R (R Z7737 u30 30) u94 94),(R u1 Z91 1)⟩,⟨(R Z1015 u24 24),Z4363,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1866,(R Z5096 u78 78),Z1866,Z1866⟩,⟨(R u49 Z2579 49),(R Z5809 u112 112),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z270,Z3712,Z270,Z270⟩,⟨(R u87 Z1188 87),(R Z4675 u112 112),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1996,Z5236,Z1996,Z1996⟩,⟨Z2780,(R (R Z6739 u30 30) u94 94),Z2780,Z2780⟩⟩,⟨⟨Z489,Z3934,Z489,Z489⟩,⟨(R u60 (R u27 Z1417 27) 60),(R Z4830 u72 72),(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u43 Z2212 43),Z5388,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2998 u124 124),Z7024,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4149 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z4965,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2335 45),Z5618,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3262,(R (R (R Z7460 u30 30) u64 64) u94 94),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z152,Z3533,(R (R Z7771 u30 30) u94 94),Z152⟩,⟨(R u88 Z1033 88),Z4461,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1886,(R Z5142 u78 78),Z1886,Z1886⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z5994 u30 30) u94 94),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z315,Z3762,Z315,Z315⟩,⟨Z1286,(R Z4742 u72 72),Z1286,Z1286⟩,⟨Z2047,Z5268,Z2047,Z2047⟩,⟨(R u87 Z2831 87),(R (R Z6851 u30 30) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4007 u72 72),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1456,(R Z4866 u72 72),Z1456,Z1456⟩,⟨(R u107 Z2240 107),Z5436,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3119 45),(R (R Z7141 u30 30) u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R (R u80 (R (R Z825 u72 72) u78 78) 80) u112 112),(R Z4184 u78 78),(R (R u80 (R (R Z825 u72 72) u78 78) 80) u112 112),(R (R u80 (R (R Z825 u72 72) u78 78) 80) u112 112)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5011,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2456 u64 64),Z5652,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3326,(R (R Z7522 u30 30) u94 94),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3393,(R (R Z7588 u30 30) u94 94),(R u65 Z30 65)⟩,⟨Z920,Z4274,Z920,Z920⟩,⟨Z1781,Z5056,Z1781,Z1781⟩,⟨(R u113 Z2517 113),(R Z5746 u112 112),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3617,(R (R (R Z7793 u30 30) u64 64) u94 94),(R Z193 u72 72)⟩,⟨Z1105,Z4566,Z1105,Z1105⟩,⟨Z1959,(R Z5170 u78 78),Z1959,Z1959⟩,⟨(R u113 Z2712 113),(R (R Z6536 u30 30) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3842,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1333 u30 30),(R Z4768 u72 72),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u56 Z2068 56),Z5319,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u113 Z2937 113),Z6940,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z599,Z4064,Z599,Z599⟩,⟨(R Z1516 u94 94),(R Z4912 u78 78),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2301 45),Z5482,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7259 u30 30) u94 94),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3454,(R (R Z7698 u30 30) u94 94),(R u65 Z63 65)⟩,⟨(R Z986 u91 91),Z4330,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1837,(R Z5080 u78 78),Z1837,Z1837⟩,⟨(R u113 Z2550 113),Z5773,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z249,Z3668,(R Z7852 u64 64),Z249⟩,⟨(R u88 (R u87 Z1175 87) 88),Z4628,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z1984,Z5200,Z1984,Z1984⟩,⟨(R u56 Z2747 56),(R (R (R Z6598 u30 30) u64 64) u94 94),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z469,Z3876,Z469,Z469⟩,⟨(R u27 Z1362 27),(R (R Z4794 u72 72) u112 112),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5368 u112 112),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2978,(R (R Z7002 u30 30) u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u45 Z634 45),Z4116,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1602,Z4946,Z1602,Z1602⟩,⟨(R u109 Z2323 109),Z5602,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3234 u59 59) u64 64),Z7438,(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3500,Z7742,(R u65 Z115 65)⟩,⟨(R u88 Z1020 88),Z4428,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1874,(R Z5116 u78 78),Z1874,Z1874⟩,⟨(R u113 Z2602 113),Z5826,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z292,Z3718,Z292,Z292⟩,⟨(R u88 (R u87 Z1229 87) 88),Z4691,(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨Z2015,Z5240,Z2015,Z2015⟩,⟨(R Z2784 u120 120),Z6790,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z501,(R Z3976 u72 72),Z501,Z501⟩,⟨(R u27 Z1421 27),(R Z4837 u72 72),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R (R u43 Z2225 43) u59 59),(R Z5398 u112 112),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,⟨(R u60 Z3067 60),(R (R Z7073 u30 30) u94 94),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4154 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u88 Z1656 88),Z4983,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u45 Z2339 45),Z5626,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R Z3312 u120 120) u124 124),Z7476,(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨Z161,Z3566,(R (R (R Z7775 u30 30) u64 64) u94 94),Z161⟩,⟨Z1042,Z4466,Z1042,Z1042⟩,⟨Z1890,(R Z5148 u78 78),Z1890,Z1890⟩,⟨Z2664,Z6074,Z2664,Z2664⟩⟩,⟨⟨(R Z326 u23 23),Z3767,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R Z1302 u91 91),(R (R Z4746 u72 72) u112 112),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2051,Z5275,Z2051,Z2051⟩,⟨(R u56 Z2841 56),(R (R (R Z6855 u30 30) u64 64) u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4012 u72 72),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1463 u91 91) u124 124),(R Z4870 u72 72),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u43 Z2244 43),Z5442,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3127,Z7158,Z3127,Z3127⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u78 78) 80) u112 112),Z4202,(R (R u80 (R (R Z829 u72 72) u78 78) 80) u112 112),(R (R u80 (R (R Z829 u72 72) u78 78) 80) u112 112)⟩,⟨Z1731,(R Z5016 u112 112),Z1731,Z1731⟩,⟨(R (R Z2460 u16 16) u64 64),Z5711,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3339,(R (R Z7533 u30 30) u94 94),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3359,(R (R (R Z7538 u30 30) u64 64) u94 94),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4220,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,Z5030,Z1756,Z1756⟩,⟨(R u113 Z2506 113),(R Z5720 u112 112),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z175,Z3578,(R (R (R Z7781 u30 30) u64 64) u94 94),Z175⟩,⟨(R u87 Z1070 87),Z4532,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1913,(R Z5155 u78 78),Z1913,Z1913⟩,⟨(R Z2678 u124 124),(R (R Z6200 u30 30) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z344,Z3810,Z344,Z344⟩,⟨Z1309,(R (R Z4753 u72 72) u78 78),Z1309,Z1309⟩,⟨Z2056,(R Z5287 u112 112),Z2056,Z2056⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z6877 u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z573,(R (R Z4031 u72 72) u112 112),Z573,Z573⟩,⟨(R Z1489 u30 30),(R (R Z4878 u72 72) u112 112),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2249 43),(R Z5459 u112 112),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3143 109),(R (R Z7218 u30 30) u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3413,(R (R Z7601 u30 30) u94 94),(R u1 Z36 1)⟩,⟨Z927,Z4289,Z927,Z927⟩,⟨(R u43 Z1801 43),(R Z5063 u78 78),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2523 49),(R Z5756 u112 112),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3633,(R Z7807 u64 64),(R u1 Z207 1)⟩,⟨(R u88 Z1122 88),Z4582,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1967,(R (R Z5178 u78 78) u112 112),Z1967,Z1967⟩,⟨(R u113 Z2720 113),(R (R Z6574 u30 30) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3860,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,(R (R Z4779 u72 72) u112 112),Z1343,Z1343⟩,⟨(R (R Z2098 u72 72) u120 120),Z5326,(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨(R u60 Z2950 60),(R (R Z6962 u30 30) u94 94),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z607,Z4080,Z607,Z607⟩,⟨Z1575,Z4921,Z1575,Z1575⟩,⟨(R u45 Z2310 45),Z5492,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3196,(R (R (R Z7264 u30 30) u64 64) u94 94),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3462,(R (R (R Z7704 u30 30) u64 64) u94 94),(R u65 Z68 65)⟩,⟨Z997,Z4340,Z997,Z997⟩,⟨Z1853,(R Z5087 u78 78),Z1853,Z1853⟩,⟨(R u113 Z2555 113),(R Z5782 u112 112),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z259,Z3679,Z259,Z259⟩,⟨(R u88 (R u87 Z1180 87) 88),Z4652,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z1989,Z5211,Z1989,Z1989⟩,⟨Z2759,Z6658,Z2759,Z2759⟩⟩,⟨⟨Z477,Z3881,Z477,Z477⟩,⟨(R (R u27 Z1383 27) u59 59),(R Z4803 u72 72),(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨Z2178,Z5375,Z2178,Z2178⟩,⟨Z2991,(R (R Z7007 u30 30) u94 94),Z2991,Z2991⟩⟩,⟨⟨(R u109 Z664 109),(R Z4128 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u87 Z1613 87),Z4955,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2328 109),Z5609,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3241,(R (R Z7453 u30 30) u94 94),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3517,(R Z7758 u64 64),(R u65 Z128 65)⟩,⟨(R u88 Z1026 88),Z4434,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1879,(R (R Z5122 u78 78) u112 112),Z1879,Z1879⟩,⟨(R u113 Z2616 113),Z5841,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3735,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u27 Z1255 27),Z4732,(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2022,Z5258,Z2022,Z2022⟩,⟨(R u56 Z2793 56),(R (R Z6809 u30 30) u94 94),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z509,(R Z3984 u72 72),Z509,Z509⟩,⟨(R u60 Z1429 60),(R Z4857 u72 72),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u107 Z2230 107),(R Z5410 u112 112),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7128 u30 30) u94 94),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u80 Z753 80),(R Z4166 u78 78),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u88 (R u80 Z1668 80) 88),Z4990,(R u88 (R u80 Z1668 80) 88),(R u88 (R u80 Z1668 80) 88)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5633 u112 112),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3317,(R Z7482 u64 64),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3378,(R Z7556 u64 64),(R u65 Z23 65)⟩,⟨Z883,Z4232,Z883,Z883⟩,⟨Z1771,(R Z5037 u112 112),Z1771,Z1771⟩,⟨(R u113 Z2510 113),Z5732,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z182,Z3593,(R (R (R Z7786 u30 30) u64 64) u94 94),Z182⟩,⟨Z1077,(R Z4536 u112 112),Z1077,Z1077⟩,⟨(R u109 Z1930 109),(R Z5159 u78 78),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2682 49),(R (R Z6368 u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z354,Z3825,Z354,Z354⟩,⟨Z1316,(R (R Z4759 u72 72) u78 78),Z1316,Z1316⟩,⟨Z2060,Z5301,Z2060,Z2060⟩,⟨(R u49 Z2902 49),Z6895,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4047 u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1506,(R (R Z4896 u72 72) u112 112),Z1506,Z1506⟩,⟨(R u107 Z2270 107),Z5466,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3151 109),Z7246,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3432,Z7613,(R u1 Z40 1)⟩,⟨Z933,(R Z4295 u112 112),Z933,Z933⟩,⟨(R u107 Z1815 107),(R (R Z5068 u78 78) u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2527 49),Z5762,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3641,(R Z7836 u64 64),(R u65 Z227 65)⟩,⟨Z1128,Z4592,Z1128,Z1128⟩,⟨Z1973,(R (R Z5186 u78 78) u112 112),Z1973,Z1973⟩,⟨Z2734,(R (R Z6584 u30 30) u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z449 65),Z3864,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1353,(R Z4786 u72 72),Z1353,Z1353⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5346,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u60 Z2958 60),(R Z6991 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z611,Z4092,Z611,Z611⟩,⟨Z1582,Z4931,Z1582,Z1582⟩,⟨(R u109 Z2314 109),(R Z5501 u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3206 u94 94),(R (R Z7402 u30 30) u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨Z87,Z3467,(R (R Z7734 u30 30) u94 94),Z87⟩,⟨Z1004,(R Z4352 u112 112),Z1004,Z1004⟩,⟨Z1862,(R Z5093 u78 78),Z1862,Z1862⟩,⟨Z2574,Z5794,Z2574,Z2574⟩⟩,⟨⟨Z267,Z3688,Z267,Z267⟩,⟨(R u88 (R u87 Z1184 87) 88),Z4668,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z1993,(R Z5217 u112 112),Z1993,Z1993⟩,⟨Z2777,(R Z6698 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z484,Z3885,Z484,Z484⟩,⟨(R u27 Z1414 27),(R Z4827 u72 72),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨Z2204,Z5381,Z2204,Z2204⟩,⟨(R Z2995 u124 124),Z7017,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4140 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1625,Z4960,Z1625,Z1625⟩,⟨(R u45 Z2332 45),Z5615,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3258,(R (R Z7457 u30 30) u94 94),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z146,Z3525,(R Z7768 u64 64),Z146⟩,⟨Z1030,Z4448,Z1030,Z1030⟩,⟨Z1883,(R Z5139 u78 78),Z1883,Z1883⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z5856 u112 112),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z304,Z3759,Z304,Z304⟩,⟨(R u27 Z1267 27),(R Z4738 u72 72),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2043,(R Z5263 u112 112),Z2043,Z2043⟩,⟨Z2827,(R (R Z6848 u30 30) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u43 Z519 43),(R Z3997 u72 72),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1450,(R Z4861 u72 72),Z1450,Z1450⟩,⟨(R u107 Z2235 107),Z5433,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u45 Z3113 45),(R (R Z7138 u30 30) u94 94),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z776,(R (R Z4171 u78 78) u112 112),Z776,Z776⟩,⟨Z1678,Z5006,Z1678,Z1678⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5642,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3323,(R (R Z7492 u30 30) u94 94),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3385,(R Z7563 u64 64),(R u65 Z27 65)⟩,⟨Z906,Z4248,Z906,Z906⟩,⟨Z1778,Z5046,Z1778,Z1778⟩,⟨(R u113 Z2514 113),Z5741,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3614,(R (R (R Z7790 u30 30) u64 64) u94 94),(R Z189 u72 72)⟩,⟨Z1095,Z4560,Z1095,Z1095⟩,⟨Z1949,(R Z5165 u78 78),Z1949,Z1949⟩,⟨(R u49 Z2694 49),(R Z6448 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3830,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1323,(R (R (R Z4763 u72 72) u78 78) u112 112),Z1323,Z1323⟩,⟨(R u56 Z2065 56),Z5316,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u113 Z2928 113),Z6935,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z594,Z4060,Z594,Z594⟩,⟨(R Z1513 u94 94),(R Z4908 u78 78),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2298 45),Z5472,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7256 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3439,Z7695,(R u1 Z44 1)⟩,⟨(R u87 Z968 87),Z4308,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u107 Z1828 107),(R Z5075 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2531 49),Z5768,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3654,(R Z7845 u64 64),(R u65 Z239 65)⟩,⟨(R u88 Z1137 88),Z4620,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1981,Z5197,Z1981,Z1981⟩,⟨Z2742,(R (R Z6590 u30 30) u94 94),Z2742,Z2742⟩⟩,⟨⟨Z462,Z3873,Z462,Z462⟩,⟨(R Z1358 u94 94),(R Z4791 u72 72),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5363,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2963,Z6998,Z2963,Z2963⟩⟩,⟨⟨(R u45 Z625 45),(R Z4104 u112 112),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u27 Z1591 27),Z4939,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u109 Z2320 109),Z5599,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3210 u94 94),Z7412,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3495,(R (R Z7738 u30 30) u94 94),(R u1 Z92 1)⟩,⟨(R u88 Z1016 88),Z4364,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1867,(R (R Z5097 u78 78) u112 112),Z1867,Z1867⟩,⟨(R u49 Z2587 49),(R Z5810 u112 112),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z272,Z3713,Z272,Z272⟩,⟨(R u87 Z1190 87),(R Z4676 u112 112),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2006,Z5237,Z2006,Z2006⟩,⟨(R Z2781 u120 120),(R (R Z6755 u30 30) u94 94),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z495,Z3946,Z495,Z495⟩,⟨(R u27 Z1418 27),(R Z4831 u72 72),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u43 Z2214 43),Z5391,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3037 107),(R Z7026 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z724,(R Z4150 u78 78),Z724,Z724⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z4980,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u45 Z2336 45),(R Z5620 u112 112),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3263,Z7468,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z158,Z3555,(R (R Z7772 u30 30) u94 94),Z158⟩,⟨(R u88 Z1034 88),Z4462,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1887,(R (R Z5143 u78 78) u112 112),Z1887,Z1887⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z5996 u30 30) u94 94),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R Z321 u23 23),Z3763,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1287,(R Z4743 u72 72),Z1287,Z1287⟩,⟨Z2048,Z5269,Z2048,Z2048⟩,⟨(R u87 Z2832 87),(R (R Z6852 u30 30) u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R Z4008 u72 72),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R Z1460 u91 91),(R Z4867 u72 72),(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u107 Z2241 107),Z5437,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3121 45),(R (R Z7142 u30 30) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R u80 (R Z826 u78 78) 80) u112 112),(R Z4186 u78 78),(R (R u80 (R Z826 u78 78) 80) u112 112),(R (R u80 (R Z826 u78 78) 80) u112 112)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5012,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2457 u16 16),Z5708,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3327,(R Z7530 u64 64),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3395,(R (R Z7597 u30 30) u94 94),(R u65 Z31 65)⟩,⟨Z921,Z4276,Z921,Z921⟩,⟨Z1782,(R Z5057 u78 78),Z1782,Z1782⟩,⟨(R u113 Z2518 113),Z5752,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z194,Z3618,(R (R (R Z7795 u30 30) u64 64) u94 94),Z194⟩,⟨Z1114,Z4568,Z1114,Z1114⟩,⟨Z1962,(R Z5171 u78 78),Z1962,Z1962⟩,⟨(R u113 Z2713 113),(R Z6566 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3848,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1335,(R Z4771 u72 72),Z1335,Z1335⟩,⟨(R u56 Z2069 56),Z5320,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z2942,(R (R Z6950 u30 30) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u80 Z602 80),Z4069,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R Z1517 u94 94),(R Z4913 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2303 45),(R Z5483 u112 112),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3185,(R (R Z7260 u30 30) u94 94),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3455,(R (R Z7699 u30 30) u94 94),(R u65 Z64 65)⟩,⟨Z989,Z4331,Z989,Z989⟩,⟨Z1840,(R Z5081 u78 78),Z1840,Z1840⟩,⟨(R u113 Z2551 113),(R Z5774 u112 112),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z250,Z3671,Z250,Z250⟩,⟨(R u88 (R u87 Z1176 87) 88),(R Z4632 u112 112),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z1985,Z5202,Z1985,Z1985⟩,⟨(R u56 Z2748 56),(R (R (R Z6600 u30 30) u64 64) u94 94),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z470,Z3877,Z470,Z470⟩,⟨(R u27 Z1365 27),(R Z4797 u72 72),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2155,Z5371,Z2155,Z2155⟩,⟨Z2979,(R (R Z7003 u30 30) u94 94),Z2979,Z2979⟩⟩,⟨⟨(R u109 Z657 109),Z4120,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u87 Z1606 87),(R Z4947 u112 112),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2324 109),(R Z5603 u112 112),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3236 u59 59) u64 64),Z7440,(R (R Z3236 u59 59) u64 64),(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3501,(R Z7747 u64 64),(R u65 Z116 65)⟩,⟨(R u88 Z1021 88),Z4429,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1875,(R Z5117 u78 78),Z1875,Z1875⟩,⟨(R u113 Z2603 113),Z5827,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3719,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u88 (R u87 Z1232 87) 88),Z4692,(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨Z2017,Z5241,Z2017,Z2017⟩,⟨Z2785,(R Z6792 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z505,(R (R Z3978 u72 72) u78 78),Z505,Z505⟩,⟨(R u60 (R u27 Z1422 27) 60),(R Z4849 u72 72),(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u107 Z2226 107),Z5401,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R Z7086 u30 30) u94 94),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4156 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u80 Z1657 80),Z4984,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u109 Z2360 109),(R Z5627 u112 112),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3313 u112 112) u124 124),Z7477,(R (R Z3313 u112 112) u124 124),(R (R Z3313 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨Z162,Z3569,(R (R Z7776 u30 30) u94 94),Z162⟩,⟨(R Z1063 u23 23),Z4468,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u45 Z1892 45),(R Z5149 u78 78),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2670,Z6078,Z2670,Z2670⟩⟩,⟨⟨(R u87 Z340 87),Z3769,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1304 u91 91),(R Z4749 u72 72),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u56 Z2052 56),Z5276,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2843 56),Z6858,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4016 u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1464 u91 91) u124 124),(R (R Z4871 u72 72) u112 112),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z5454,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u109 Z3134 109),Z7160,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4204,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1742,Z5023,Z1742,Z1742⟩,⟨(R u49 Z2490 49),(R Z5712 u112 112),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3351,(R (R Z7534 u30 30) u94 94),Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39345 ok39345)
