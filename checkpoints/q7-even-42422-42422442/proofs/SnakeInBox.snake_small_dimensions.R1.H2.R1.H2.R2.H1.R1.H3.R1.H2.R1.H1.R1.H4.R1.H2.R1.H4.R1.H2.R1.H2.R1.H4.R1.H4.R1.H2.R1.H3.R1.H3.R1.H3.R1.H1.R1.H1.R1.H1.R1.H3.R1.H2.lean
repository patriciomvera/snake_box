import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s38928 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224768245) (lf 1153049059901898802) (lf 57349)) (node (lf 10847144907794593103878) (lf 13423370312) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377247941) (lf 819754099771097140) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 846753699786244108) (lf 1925349) (lf 1925349))) (node (node (lf 9731907719) (lf 3293449) (lf 9731907719) (lf 9731907719)) (node (lf 61026049810447) (lf 86871082516496) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535388872717) (lf 1004407179904008204) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145189) (lf 134148203610126) (lf 16175145189) (lf 16175145189))) (node (node (lf 9346855575561) (lf 3473729) (lf 9346855575561) (lf 9346855575561)) (node (lf 16443154597) (lf 9371810764144247308312) (lf 16443154597) (lf 16443154597)) (node (lf 114912858317001) (lf 1044957720505810986) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735787) (lf 846766893926055972) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671546515) (lf 3408241) (lf 10671546515) (lf 10671546515)) (node (lf 138551351550132) (lf 13825065018) (lf 138551351550132) (lf 138551351550132)) (node (lf 1777753) (lf 1099008066416705644) (lf 1777753) (lf 1777753)) (node (lf 66528306159669) (lf 8707709972986590625834) (lf 66528306159669) (lf 66528306159669)))) (node (node (node (lf 1335431) (lf 9445872513900345131196) (lf 8560226102284798001212) (lf 1335431)) (node (lf 1351817) (lf 819741998096760862) (lf 1351817) (lf 1351817)) (node (lf 15503843527) (lf 7527172400960118521908) (lf 15503843527) (lf 15503843527)) (node (lf 7315726437) (lf 7010510422517748121612) (lf 7315726437) (lf 7315726437))) (node (node (lf 1812045835) (lf 3359007) (lf 1812045835) (lf 1812045835)) (node (lf 62126769446959) (lf 8855148803294062952464) (lf 62126769446959) (lf 62126769446959)) (node (lf 130306960662733) (lf 122608700391438) (lf 130306960662733) (lf 130306960662733)) (node (lf 16846282987) (lf 1044949469739221006) (lf 16846282987) (lf 16846282987))) (node (node (lf 3288473609) (lf 3359055) (lf 3288473609) (lf 3288473609)) (node (lf 16577388723) (lf 12081004596) (lf 16577388723) (lf 16577388723)) (node (lf 679955) (lf 17180549168) (lf 679955) (lf 679955)) (node (lf 9372026984762366017710) (lf 9002857874867945439268) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1269787) (lf 3219847) (lf 1269787) (lf 1269787)) (node (lf 34638576148511) (lf 116561655005256) (lf 34638576148511) (lf 34638576148511)) (node (lf 1007709) (lf 936823494652575752) (lf 1007709) (lf 1007709)) (node (lf 1135041812513980628) (lf 882803388063301680) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 4630683653) (lf 141304358953151) (lf 9003056047545201262654) (lf 4630683653)) (node (lf 1053937981793255562) (lf 900819991971561526) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 99135754527527676485877768) (lf 7600977402648716738632) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 9002866868873060663308) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887797105876965343236) (lf 3195179) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 819754100241744018) (lf 7600977371862391160848) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 12322920481182758551622) (lf 1004393987374891044) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 132507057873069) (lf 936830091722620948) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10403094675) (lf 3391835) (lf 10403094675) (lf 10403094675)) (node (lf 1482905) (lf 109962840309806) (lf 1482905) (lf 1482905)) (node (lf 134705007206549) (lf 1044957721713770556) (lf 134705007206549) (lf 134705007206549)) (node (lf 13577312605488510992464) (lf 9002776811174164250662) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 4362330137) (lf 900827137522073616) (lf 4362330137) (lf 4362330137)) (node (lf 140200551833759) (lf 131955623329876) (lf 140200551833759) (lf 140200551833759)) (node (lf 1826971) (lf 855758700152225800) (lf 1826971) (lf 1826971)) (node (lf 16577781943) (lf 140750239547440) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4764803079) (lf 141304291885248) (lf 1153051260938453072) (lf 4764803079)) (node (lf 1433647) (lf 927853686511222860) (lf 1433647) (lf 1433647)) (node (lf 7969930299079227113608) (lf 950373879711924232) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911047) (lf 747687700647411726) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891447050372) (lf 3522869) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11363464594523139899412) (lf 10201530392) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 44535523155985) (lf 140751649669156) (lf 44535523155985) (lf 44535523155985)) (node (lf 9298240007368015970476) (lf 1153025968144105492) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 117110136316053) (lf 3211625) (lf 117110136316053) (lf 117110136316053)) (node (lf 94905178124558541550600218) (lf 12080578612) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12618104419557378146326) (lf 1071979320014913604) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 1153054011731837136) (lf 1153029267886997542) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1351717) (lf 13087522846) (lf 1351717) (lf 1351717)) (node (lf 17248559293) (lf 6715425577628246376478) (lf 17248559293) (lf 17248559293)) (node (lf 16980353237) (lf 7674701293364533772296) (lf 16980353237) (lf 16980353237)) (node (lf 8255266875) (lf 1099009158747635760) (lf 8255266875) (lf 8255266875))))) (node (node (node (node (lf 90119) (lf 139105067245757) (lf 7231979464182001549372) (lf 90119)) (node (lf 15503581351) (lf 13826023502) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172896167502018) (lf 1080962878159061044) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 140746883710988) (lf 1925351) (lf 1925351))) (node (node (lf 13490004103) (lf 3260685) (lf 13490004103) (lf 13490004103)) (node (lf 61027123585039) (lf 100065222246416) (lf 61027123585039) (lf 61027123585039)) (node (lf 100344237589254090412032012) (lf 1071979316256817164) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 1098976173398310926) (lf 1925227) (lf 1925227))) (node (node (lf 1140973577) (lf 3195205) (lf 1140973577) (lf 1140973577)) (node (lf 134702322458773) (lf 100066161770526) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912858284177) (lf 140752455024682) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192058063) (lf 140748494602276) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12282159239) (lf 3506545) (lf 12282159239) (lf 12282159239)) (node (lf 1564735) (lf 16912449594) (lf 1564735) (lf 1564735)) (node (lf 5973385241) (lf 140753462091886) (lf 5973385241) (lf 5973385241)) (node (lf 66528306044981) (lf 1153025969620500522) (lf 66528306044981) (lf 66528306044981)))) (node (node (node (lf 1597579) (lf 9445872510601273245884) (lf 8707908141265799938108) (lf 1597579)) (node (lf 127554490237064) (lf 107214062059566) (lf 127554490237064) (lf 127554490237064)) (node (lf 1646665) (lf 9371873831031705026614) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 855760899175481356) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885804043) (lf 3178789) (lf 2885804043) (lf 2885804043)) (node (lf 1369155863667154990) (lf 8855220860888101011472) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 121509793800333) (lf 130856849883150) (lf 121509793800333) (lf 121509793800333)) (node (lf 15772246187) (lf 140753326931982) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697043081) (lf 3375445) (lf 114908697043081) (lf 114908697043081)) (node (lf 16577388711) (lf 13423181896) (lf 16577388711) (lf 16577388711)) (node (lf 1728659) (lf 1004406082942500914) (lf 1728659) (lf 1728659)) (node (lf 9372022478413690945710) (lf 1153025969217847332) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671579275) (lf 3441021) (lf 10671579275) (lf 10671579275)) (node (lf 69823216705567) (lf 139651399532616) (lf 69823216705567) (lf 69823216705567)) (node (lf 679963) (lf 1153002877594271752) (lf 679963) (lf 679963)) (node (lf 9298262528114529304756) (lf 1098976173398310960) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 11074084997) (lf 140204310388927) (lf 8560226106682844512324) (lf 11074084997)) (node (lf 103915460059277) (lf 109964249595962) (lf 103915460059277) (lf 103915460059277)) (node (lf 128107132035271) (lf 14965956656) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892455) (lf 8560226075896518934540) (lf 1892455) (lf 1892455))) (node (node (lf 1207006482650996740) (lf 3359023) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 1089971177395601554) (lf 86871619387416) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 131405666967755) (lf 1004400584444756004) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091621) (lf 140747420860436) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7748434236364146507923) (lf 3375457) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638710399019) (lf 131953073193006) (lf 34638710399019) (lf 34638710399019)) (node (lf 9003002018649834406036) (lf 140750105501756) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107241) (lf 1098969576328527910) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 204817) (lf 10200834072) (lf 204817) (lf 204817)) (node (lf 1144019871287656606) (lf 16107110512) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 2056395) (lf 7674647250169005228040) (lf 2056395) (lf 2056395)) (node (lf 1693419988264583272) (lf 140750642249776) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 11208302727) (lf 3162371) (lf 9003074085033454960744) (lf 11208302727)) (node (lf 61026184060971) (lf 112163273244748) (lf 61026184060971) (lf 61026184060971)) (node (lf 8560262142083443753096) (lf 1098994316682887176) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9076870068535266164902) (lf 882795691481792526) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43432789811215) (lf 3506487) (lf 43432789811215) (lf 43432789811215)) (node (lf 12148170917) (lf 6715398552731947221016) (lf 12148170917) (lf 12148170917)) (node (lf 7583965263) (lf 1004406082137194534) (lf 7583965263) (lf 7583965263)) (node (lf 62129856929871) (lf 9003074038853966594068) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 954862087250813074) (lf 3391851) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 68723839311931) (lf 105565330604086) (lf 68723839311931) (lf 68723839311931)) (node (lf 2023641) (lf 1044957723055947856) (lf 2023641) (lf 2023641)) (node (lf 7852679219) (lf 9003083055948826001446) (lf 7852679219) (lf 7852679219))) (node (node (lf 10773348927598900822020) (lf 13087653934) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630403) (lf 7600878300367170224158) (lf 1630403) (lf 1630403)) (node (lf 2089183) (lf 7674728314962298044424) (lf 2089183) (lf 2089183)) (node (lf 17114816755) (lf 7231970451485188653106) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304224653533) (lf 8781505966376422457404) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 16107724912) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172895966150788) (lf 864786790262194222) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 9002677717688710758412) (lf 1990891) (lf 1990891))) (node (node (lf 110511187370117) (lf 3211535) (lf 110511187370117) (lf 110511187370117)) (node (lf 131404458746027) (lf 112159850332176) (lf 131404458746027) (lf 131404458746027)) (node (lf 114912724082885) (lf 140752454778892) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742763) (lf 936852081955274766) (lf 7315742763) (lf 7315742763))) (node (node (lf 5435957263) (lf 3162439) (lf 5435957263) (lf 5435957263)) (node (lf 34638307581975) (lf 112160789856286) (lf 34638307581975) (lf 34638307581975)) (node (lf 132505178579089) (lf 122608297689136) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507191861423) (lf 9002812838871671652388) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 13745439023113) (lf 3375481) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823350956091) (lf 113262583201856) (lf 69823350956091) (lf 69823350956091)) (node (lf 8120901705) (lf 630578717843881992) (lf 8120901705) (lf 8120901705)) (node (lf 112434528969722038816768052) (lf 1153049059365027882) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 1089541) (lf 1720444884832141374) (lf 8781713131959281877052) (lf 1089541)) (node (lf 10994736881380318601250) (lf 13087637624) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 57729796874311) (lf 1144019866924613690) (lf 57729796874311) (lf 57729796874311)) (node (lf 6778560549) (lf 9002812825677532119052) (lf 6778560549) (lf 6778560549))) (node (node (lf 10403029131) (lf 3309861) (lf 10403029131) (lf 10403029131)) (node (lf 1369155863667154960) (lf 7379562399781945344016) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 8117504253868195217548) (lf 122605479002132) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792478797) (lf 7010501419716539875348) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13959831692) (lf 3490133) (lf 13959831692) (lf 13959831692)) (node (lf 12953510069) (lf 16107536496) (lf 12953510069) (lf 12953510069)) (node (lf 102762974726248130400632900) (lf 1071979318806954034) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946225) (lf 1153035864822644772) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 4228112399) (lf 3408255) (lf 4228112399) (lf 4228112399)) (node (lf 69823216607263) (lf 13691191372) (lf 69823216607263) (lf 69823216607263)) (node (lf 12765696388744587329562) (lf 7674584199774221926408) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 8523817079) (lf 936852081955274800) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 13221601413) (lf 9445881518900173848766) (lf 9003074065242245660740) (lf 13221601413)) (node (lf 130304812884133) (lf 1080969474624847936) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455598217) (lf 1004392885984198664) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927751) (lf 9003074034455920082956) (lf 7449927751) (lf 7449927751))) (node (node (lf 95117487743109) (lf 3309873) (lf 95117487743109) (lf 95117487743109)) (node (lf 64325524299827) (lf 100065759117336) (lf 64325524299827) (lf 64325524299827)) (node (lf 999913480378728646) (lf 1004410480049553444) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 132507057627309) (lf 9002812830075578630164) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 46730922074117) (lf 3490145) (lf 46730922074117) (lf 46730922074117)) (node (lf 33539064487963) (lf 100067638165556) (lf 33539064487963) (lf 33539064487963)) (node (lf 729159) (lf 1004417078864248894) (lf 729159) (lf 729159)) (node (lf 132507192074449) (lf 1153019372282200102) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 303139) (lf 819744752580083736) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 17046683768) (lf 1581121) (lf 1581121)) (node (lf 1810525) (lf 7010609499510527197192) (lf 1810525) (lf 1810525)) (node (lf 1693419988130267224) (lf 140751447654448) (lf 1693419988130267224) (lf 1693419988130267224)))) (node (node (node (lf 1122313) (lf 3227907) (lf 9003083094431732973676) (lf 1122313)) (node (lf 34637904994319) (lf 1080980471888609364) (lf 34637904994319) (lf 34637904994319)) (node (lf 15772262603) (lf 1004384090159480844) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642341) (lf 846767993437601806) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 43433863667727) (lf 3440955) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915996995733) (lf 9371765728147973521432) (lf 103915996995733) (lf 103915996995733)) (node (lf 62127843418185) (lf 1044957720237375526) (lf 62127843418185) (lf 62127843418185)) (node (lf 61030076637231) (lf 6272640672762163413028) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 2080579607) (lf 3309933) (lf 2080579607) (lf 2080579607)) (node (lf 1423205656064114740) (lf 116560447045686) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1728663) (lf 140752455336016) (lf 1728663) (lf 1728663)) (node (lf 16443662515) (lf 846770192460939306) (lf 16443662515) (lf 16443662515))) (node (node (lf 15369412773) (lf 13087719478) (lf 15369412773) (lf 15369412773)) (node (lf 55530505183301) (lf 1144001175226892318) (lf 55530505183301) (lf 55530505183301)) (node (lf 876645) (lf 8781587002582412951560) (lf 876645) (lf 876645)) (node (lf 68727732084845) (lf 9002857882564526833714) (lf 68727732084845) (lf 68727732084845))))) (node (node (node (node (lf 1335429) (lf 139104664527037) (lf 8707746011679214305340) (lf 1335429)) (node (lf 15637733541) (lf 16912769148) (lf 15637733541) (lf 15637733541)) (node (lf 98531217785703672605851654) (lf 9371873826633658515502) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990819) (lf 7231862344203410636812) (lf 1990819) (lf 1990819))) (node (node (lf 13490135177) (lf 3227925) (lf 13490135177) (lf 13490135177)) (node (lf 130853629149350) (lf 9664659472) (lf 130853629149350) (lf 130853629149350)) (node (lf 112713566560397) (lf 14965669902) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960235) (lf 140750105313294) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361882121) (lf 3457353) (lf 44531361882121) (lf 44531361882121)) (node (lf 11437512784544503480342) (lf 10604183582) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1080978823360118928) (lf 122609505796144) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 140203773452463) (lf 7674692301558441803812) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10268876937) (lf 3473785) (lf 10268876937) (lf 10268876937)) (node (lf 35738356146207) (lf 138551351017536) (lf 35738356146207) (lf 35738356146207)) (node (lf 14564270233) (lf 1152998479547695112) (lf 14564270233) (lf 14564270233)) (node (lf 134706483601589) (lf 1153052357899960362) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1409392645) (lf 141304358985975) (lf 1153055657642852412) (lf 1409392645)) (node (lf 783720904639398026) (lf 1080959579020197934) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 57729259970569) (lf 900825486644019264) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 8560136003903971360780) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624500363) (lf 3227943) (lf 13624500363) (lf 13624500363)) (node (lf 63225878454323) (lf 864770301345923088) (lf 63225878454323) (lf 63225878454323)) (node (lf 8707854109071898083468) (lf 1044951121959649300) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13429734148749317144652) (lf 1153011674492731412) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1812111379) (lf 3424599) (lf 1812111379) (lf 1812111379)) (node (lf 12953510041) (lf 98967723868206) (lf 12953510041) (lf 12953510041)) (node (lf 134704738771141) (lf 1004407183125233724) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129722695761) (lf 1153052357497307172) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 999903581552459926) (lf 3539327) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140200686117039) (lf 131955220676686) (lf 140200686117039) (lf 140200686117039)) (node (lf 2056413) (lf 6936741458422261956616) (lf 2056413) (lf 2056413)) (node (lf 17114783987) (lf 1098981670956531760) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 7231862348606289805445) (lf 141304358904001) (lf 8781695128555888640080) (lf 7231862348606289805445)) (node (lf 1062952877763674276) (lf 1080973874818842696) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668971721) (lf 846751502306869256) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577798375) (lf 81367081844750) (lf 16577798375) (lf 16577798375))) (node (node (lf 774698310208405636) (lf 3375413) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538661720085) (lf 112160387203096) (lf 33538661720085) (lf 33538661720085)) (node (lf 1712209) (lf 1044957720103157796) (lf 1712209) (lf 1712209)) (node (lf 139104127393965) (lf 9002857866071852417044) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10182981059645083369476) (lf 3195235) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 34638576115755) (lf 112162266251316) (lf 34638576115755) (lf 34638576115755)) (node (lf 974931) (lf 140752455188542) (lf 974931) (lf 974931)) (node (lf 141303419347153) (lf 8560136018197622521894) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1351843) (lf 1135014318682636312) (lf 1351843) (lf 1351843)) (node (lf 4362575921) (lf 6715398556030482104350) (lf 4362575921) (lf 4362575921)) (node (lf 6241820749) (lf 8707709954294892953608) (lf 6241820749) (lf 6241820749)) (node (lf 8389615675) (lf 140753058463792) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 9740205143286557491204) (lf 3514795) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 25841409253391) (lf 131954482544752) (lf 25841409253391) (lf 25841409253391)) (node (lf 8634004080183119200394) (lf 1004396184787566604) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789404873) (lf 103358119936014) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 81605370723245044590043146) (lf 3350935) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 12685058213) (lf 7600923333064909127704) (lf 12685058213) (lf 12685058213)) (node (lf 7583965257) (lf 1004406082405629994) (lf 7583965257) (lf 7583965257)) (node (lf 110621361578709332567834670) (lf 8781397866791225835556) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10268893331) (lf 3244399) (lf 10268893331) (lf 10268893331)) (node (lf 139101174472877) (lf 139650191573046) (lf 139101174472877) (lf 139101174472877)) (node (lf 2023623) (lf 1099005867393450088) (lf 2023623) (lf 2023623)) (node (lf 9224480056519836713138) (lf 1153019372550635562) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8412526040113556504708) (lf 12886237248) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747322053) (lf 7600959365160463040542) (lf 117111747322053) (lf 117111747322053)) (node (lf 942187) (lf 1153052355618258952) (lf 942187) (lf 942187)) (node (lf 14020088513050675347516) (lf 9002866889763781591090) (lf 14020088513050675347516) (lf 14020088513050675347516)))))) (node (node (node (node (node (lf 90117) (lf 141304224768237) (lf 1153051258925187122) (lf 90117)) (node (lf 10847144912192639614982) (lf 13691543628) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111747289221) (lf 98967589699636) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 936825693675831308) (lf 1990885) (lf 1990885))) (node (node (lf 110510650499207) (lf 3178765) (lf 110510650499207) (lf 110510650499207)) (node (lf 34637770711055) (lf 11543904272) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928820162573) (lf 1004410478438940684) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638241481) (lf 17180262414) (lf 15638241481) (lf 15638241481))) (node (node (lf 1140973581) (lf 3506497) (lf 1140973581) (lf 1140973581)) (node (lf 16443154581) (lf 11544018974) (lf 16443154581) (lf 16443154581)) (node (lf 132505178595533) (lf 1062972119015325738) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192090831) (lf 882795691481890852) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12282159251) (lf 3441009) (lf 12282159251) (lf 12282159251)) (node (lf 138551351550124) (lf 14227767354) (lf 138551351550124) (lf 138551351550124)) (node (lf 729173) (lf 140753327775852) (lf 729173) (lf 729173)) (node (lf 68727597867109) (lf 8781496949281563050026) (lf 68727597867109) (lf 68727597867109)))) (node (node (node (lf 1597575) (lf 9445872513900345000124) (lf 8707800054874742849596) (lf 1597575)) (node (lf 1908901) (lf 900827138461597726) (lf 1908901) (lf 1908901)) (node (lf 13893165191) (lf 864791188308705334) (lf 13893165191) (lf 13893165191)) (node (lf 7852597349) (lf 8781397853597086302220) (lf 7852597349) (lf 7852597349))) (node (node (lf 2885787659) (lf 3490079) (lf 2885787659) (lf 2885787659)) (node (lf 62125695688721) (lf 810742500590780432) (lf 62125695688721) (lf 62125695688721)) (node (lf 121510062301325) (lf 122609505796110) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943819) (lf 1098992666072973326) (lf 16040943819) (lf 16040943819))) (node (node (lf 5435957257) (lf 3440975) (lf 5435957257) (lf 5435957257)) (node (lf 12819292327) (lf 12215222326) (lf 12819292327) (lf 12819292327)) (node (lf 1745107) (lf 17181597744) (lf 1745107) (lf 1745107)) (node (lf 8855513644349823500462) (lf 1153024869706203172) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3959676955) (lf 3375485) (lf 3959676955) (lf 3959676955)) (node (lf 69823216705591) (lf 131954818023496) (lf 69823216705591) (lf 69823216705591)) (node (lf 761883) (lf 140746615275528) (lf 761883) (lf 761883)) (node (lf 1135041812513980596) (lf 936846584397054000) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 4630814725) (lf 141304358887615) (lf 9003074061943710777406) (lf 4630814725)) (node (lf 103915460059301) (lf 900827140072210486) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912455614661) (lf 8855355999663247949896) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547813) (lf 1153025967607234572) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887797105876965343236) (lf 3244331) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1089971177462849698) (lf 8855355968876922372112) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 12322785372643846045710) (lf 1004396186398179364) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 139104127639757) (lf 1044916484390125588) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12013707411) (lf 3440987) (lf 12013707411) (lf 12013707411)) (node (lf 1581209) (lf 112161863598126) (lf 1581209) (lf 1581209)) (node (lf 134704470204565) (lf 1062972120223285308) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312605488510795824) (lf 1153014974235623462) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 253977) (lf 918841536031588368) (lf 253977) (lf 253977)) (node (lf 140200551768223) (lf 14228062292) (lf 140200551768223) (lf 140200551768223)) (node (lf 1728715) (lf 936823494652854280) (lf 1728715) (lf 1728715)) (node (lf 1144050111280365750) (lf 936856480001851440) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 2617368583) (lf 1157564759124345024) (lf 1153052360450097232) (lf 2617368583)) (node (lf 26941189349415) (lf 954875282128011340) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560226109437932765320) (lf 1004417075240370184) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 90163174998030) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828891648401540) (lf 3359031) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11363716799950764785700) (lf 138548666662936) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 5436465225) (lf 140752454975524) (lf 5436465225) (lf 5436465225)) (node (lf 9298226494919463764140) (lf 1153029266679037972) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117110136283269) (lf 3228009) (lf 117110136283269) (lf 117110136283269)) (node (lf 94905178124557991190806554) (lf 138550545711156) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777875) (lf 1099000917779185732) (lf 1777875) (lf 1777875)) (node (lf 1153054011731804368) (lf 8560226090190170095654) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1315079680977813508) (lf 1409187) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 140750441922748) (lf 7084360459103108497438) (lf 140750441922748) (lf 140750441922748)) (node (lf 16980353229) (lf 8560145008904202862600) (lf 16980353229) (lf 16980353229)) (node (lf 17114833147) (lf 140753461166128) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 548871) (lf 141304224719085) (lf 7674701321951836094524) (lf 548871)) (node (lf 12282290311) (lf 14228414548) (lf 12282290311) (lf 12282290311)) (node (lf 7822338331541218279556) (lf 1080976072298594380) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 6051198665889813790732) (lf 1990887) (lf 1990887))) (node (node (lf 84122371432581) (lf 3293453) (lf 84122371432581) (lf 84122371432581)) (node (lf 91277957943850287122169870) (lf 9664151568) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827885064449117683724) (lf 1098994316951322636) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976939) (lf 140749434142734) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175854089) (lf 3227973) (lf 26939175854089) (lf 26939175854089)) (node (lf 9002857884217955877012) (lf 10603675678) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 132505178595473) (lf 122607492284464) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192058031) (lf 6936777502612443775012) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6715326495144419672198) (lf 3424627) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356244535) (lf 17046683706) (lf 35738356244535) (lf 35738356244535)) (node (lf 729161) (lf 140753864646772) (lf 729161) (lf 729161)) (node (lf 66528305913909) (lf 1153029268155433002) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 1335443) (lf 2089087) (lf 8781695117560772362300) (lf 1335443)) (node (lf 1400875) (lf 98967590559796) (lf 1400875) (lf 1400875)) (node (lf 44535120453701) (lf 918839882200645690) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693605) (lf 882782497342357516) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033287691) (lf 3195173) (lf 5033287691) (lf 5033287691)) (node (lf 1369155862660497424) (lf 6715425569931664982032) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 130305886822541) (lf 17181696014) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234301610) (lf 738671705970737172) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731932296) (lf 3391829) (lf 9731932296) (lf 9731932296)) (node (lf 105015642841255) (lf 13691617356) (lf 105015642841255) (lf 105015642841255)) (node (lf 1744981) (lf 855781791305809970) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 8560172045895129923620) (lf 1974385) (lf 1974385))) (node (node (lf 86871821664394) (lf 3506557) (lf 86871821664394) (lf 86871821664394)) (node (lf 34638307647519) (lf 113263388508236) (lf 34638307647519) (lf 34638307647519)) (node (lf 1007691) (lf 738665108900970504) (lf 1007691) (lf 1007691)) (node (lf 1135041811574325428) (lf 140749434142768) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 13221568645) (lf 9445881521099734106334) (lf 1153035866970128452) (lf 13221568645)) (node (lf 130304812884139) (lf 116561319460922) (lf 130304812884139) (lf 130304812884139)) (node (lf 128106595147913) (lf 1004379691844468744) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944167) (lf 9002947933666353479692) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743115) (lf 3178801) (lf 95117487743115) (lf 95117487743115)) (node (lf 1482805) (lf 11543969816) (lf 1482805) (lf 1482805)) (node (lf 131405666967751) (lf 950362886474530852) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057823917) (lf 6936777493816350752788) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1220629) (lf 3408225) (lf 1220629) (lf 1220629)) (node (lf 34638710399003) (lf 11677925422) (lf 34638710399003) (lf 34638710399003)) (node (lf 9002984002601856041108) (lf 140751649865788) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419363565) (lf 140748628820006) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 532505) (lf 10939990040) (lf 532505) (lf 532505)) (node (lf 1144019871287591070) (lf 138554572243056) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1663131) (lf 8560090965708674318344) (lf 1663131) (lf 1663131)) (node (lf 1693419988264583256) (lf 1044949469739221040) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 1153051262549065832) (lf 11208417415)) (node (lf 34637904994343) (lf 1135019269370642508) (lf 34637904994343) (lf 34637904994343)) (node (lf 1663051) (lf 1099000913752653832) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 1071946878649925646) (lf 1908841) (lf 1908841))) (node (node (lf 43433863553039) (lf 3522871) (lf 43433863553039) (lf 43433863553039)) (node (lf 12148170901) (lf 7084333434206809341976) (lf 12148170901) (lf 12148170901)) (node (lf 5436465169) (lf 1004407181648838694) (lf 5436465169) (lf 5436465169)) (node (lf 69826572574799) (lf 1153051256911921172) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 954862087049461892) (lf 3178861) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 68723570860085) (lf 109963377180726) (lf 68723570860085) (lf 68723570860085)) (node (lf 1777815) (lf 1062972121565462608) (lf 1777815) (lf 1777815)) (node (lf 111830139851395719213236274) (lf 1153052357631524902) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12148121765) (lf 12080930868) (lf 12148121765) (lf 12148121765)) (node (lf 1663171) (lf 8855256897381701435422) (lf 1663171) (lf 1663171)) (node (lf 1826975) (lf 1153029265873731592) (lf 1826975) (lf 1826975)) (node (lf 17114816747) (lf 7674692309255023198258) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1106053) (lf 141304224653501) (lf 1153025970828460092) (lf 1106053)) (node (lf 8486322024707295297670) (lf 1335416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 1080959575597203502) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 6125057699778824273932) (lf 1925315) (lf 1925315))) (node (node (lf 10268844169) (lf 3293455) (lf 10268844169) (lf 10268844169)) (node (lf 131404458746023) (lf 113259361976336) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323595) (lf 122606552645646) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449960491) (lf 1044938474622779406) (lf 7449960491) (lf 7449960491))) (node (node (lf 44533509398543) (lf 3342663) (lf 44533509398543) (lf 44533509398543)) (node (lf 11437260579116744491030) (lf 113260301500446) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 132505178546321) (lf 116011630624816) (lf 132505178546321) (lf 132505178546321)) (node (lf 140203773485263) (lf 1153019372147982372) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1677893641) (lf 3408249) (lf 1677893641) (lf 1677893641)) (node (lf 35738356211759) (lf 116561118134336) (lf 35738356211759) (lf 35738356211759)) (node (lf 8120901657) (lf 6936606350433440595976) (lf 8120901657) (lf 8120901657)) (node (lf 112434676543674628493180980) (lf 9003074050948594499626) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 872488965) (lf 1720444884832075838) (lf 1153051259596275772) (lf 872488965)) (node (lf 10994736874783047434250) (lf 139651064365182) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 57729796874309) (lf 7600959383852160712768) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 7010609501709550452748) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476770955) (lf 3326245) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 7527136352371890192400) (lf 1466419) (lf 1466419)) (node (lf 8707800064226900869260) (lf 950357387842568212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129722662989) (lf 7231862348601457147924) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 13959831688) (lf 3539285) (lf 13959831688) (lf 13959831688)) (node (lf 1499317) (lf 1409144) (lf 1499317) (lf 1499317)) (node (lf 102762089264516544363790356) (lf 1099000916571226162) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913489) (lf 1153049058962374692) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10551816850382935736334) (lf 3441023) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 106115691372703) (lf 138552156323916) (lf 106115691372703) (lf 106115691372703)) (node (lf 1827037) (lf 9002749773083725561864) (lf 1827037) (lf 1827037)) (node (lf 8121147495) (lf 1044938474622779440) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 11074183301) (lf 9408965512754617893054) (lf 1153051260133146692) (lf 11074183301)) (node (lf 130303739076749) (lf 918844288233209928) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906181) (lf 1004393985495842824) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927719) (lf 1153051256375050252) (lf 7449927719) (lf 7449927719))) (node (node (lf 112709673787525) (lf 3326257) (lf 112709673787525) (lf 112709673787525)) (node (lf 29140480991253) (lf 10201022488) (lf 29140480991253) (lf 29140480991253)) (node (lf 1071978771065200842) (lf 936838888017231908) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 139104127590605) (lf 1153019371074240532) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46732801155093) (lf 3514795) (lf 46732801155093) (lf 46732801155093)) (node (lf 67624059232307) (lf 12080070708) (lf 67624059232307) (lf 67624059232307)) (node (lf 974937) (lf 1044957721847988286) (lf 974937) (lf 974937)) (node (lf 141303419363537) (lf 7010609516003201613862) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 319523) (lf 864780748853870616) (lf 319523) (lf 319523)) (node (lf 35738356260913) (lf 139654889193596) (lf 35738356260913) (lf 35738356260913)) (node (lf 761941) (lf 7231970428395444469768) (lf 761941) (lf 761941)) (node (lf 2056315) (lf 1062977062656868400) (lf 2056315) (lf 2056315)))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 1153052362329145452) (lf 40133852274697)) (node (lf 61027123601455) (lf 116561319755860) (lf 61027123601455) (lf 61027123601455)) (node (lf 13758980235) (lf 1004392886252634124) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642313) (lf 801734195516096526) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81604190059559036492267526) (lf 3195197) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702859460787) (lf 864774695634288664) (lf 134702859460787) (lf 134702859460787)) (node (lf 7583965261) (lf 1062972118746890278) (lf 7583965261) (lf 7583965261)) (node (lf 69826438291535) (lf 6936723459416915230756) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3691192343) (lf 3342701) (lf 3691192343) (lf 3691192343)) (node (lf 1423205656265465908) (lf 131953610063926) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 1827015) (lf 1062977070374420584) (lf 1827015) (lf 1827015)) (node (lf 16846348531) (lf 1098971775351783466) (lf 16846348531) (lf 16846348531))) (node (node (lf 15369281669) (lf 1335354) (lf 15369281669) (lf 15369281669)) (node (lf 97926681079912863791333380) (lf 7600923336363444011038) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942181) (lf 9002947931467330224136) (lf 942181) (lf 942181)) (node (lf 68727732084797) (lf 1153024870645727282) (lf 68727732084797) (lf 68727732084797))))) (node (node (node (node (lf 1597573) (lf 139104664395965) (lf 8781532987974186729532) (lf 1597573)) (node (lf 1368201) (lf 16913031292) (lf 1368201) (lf 1368201)) (node (lf 13893181639) (lf 7527091336166825705524) (lf 13893181639) (lf 13893181639)) (node (lf 1597603) (lf 8560027917512914272268) (lf 1597603) (lf 1597603))) (node (node (lf 7379382255801213173892) (lf 3277077) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130854635823274) (lf 138548129792016) (lf 130854635823274) (lf 130854635823274)) (node (lf 130305886871693) (lf 122607492284430) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846266603) (lf 936853181466918926) (lf 16846266603) (lf 16846266603))) (node (node (lf 3288473613) (lf 3375437) (lf 3288473613) (lf 3288473613)) (node (lf 12819292339) (lf 138549069316126) (lf 12819292339) (lf 12819292339)) (node (lf 1080978823360086160) (lf 129757338239024) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 131407143362735) (lf 8560136017098110894116) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 14563877013) (lf 3506553) (lf 14563877013) (lf 14563877013)) (node (lf 69823350956079) (lf 139650862661696) (lf 69823350956079) (lf 69823350956079)) (node (lf 119311240331416) (lf 738665108095483912) (lf 119311240331416) (lf 119311240331416)) (node (lf 139104664461525) (lf 1153055656434892842) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 2483134469) (lf 141304358985967) (lf 1153029269497610302) (lf 2483134469)) (node (lf 1053937981860438178) (lf 819754091852234787) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 57729796874249) (lf 9298059838636526469184) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 8707709956493916209164) (lf 16443613413) (lf 16443613413))) (node (node (lf 909820593553113227) (lf 3309863) (lf 909820593553113227) (lf 909820593553113227)) (node (lf 32439284424723) (lf 9298023783451228373008) (lf 32439284424723) (lf 32439284424723)) (node (lf 1695823) (lf 1044957719029415956) (lf 1695823) (lf 1695823)) (node (lf 13429788191944845590604) (lf 1153012774004375572) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 3422724115) (lf 3473751) (lf 3422724115) (lf 3422724115)) (node (lf 1499289) (lf 100067235512366) (lf 1499289) (lf 1499289)) (node (lf 134704738771093) (lf 1004410481660166204) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129722695729) (lf 1153055656032239652) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 122058542669978) (lf 10939924496) (lf 122058542669978) (lf 122058542669978)) (node (lf 140200686117023) (lf 13825409102) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810587) (lf 7674611221371986198536) (lf 1810587) (lf 1810587)) (node (lf 16577880247) (lf 140750105313328) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1105927) (lf 141304224686273) (lf 9003056057440805912656) (lf 1105927)) (node (lf 1062944631225090188) (lf 109964249989192) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311039013001) (lf 1004406080123928584) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257863) (lf 936830091722391566) (lf 15638257863) (lf 15638257863))) (node (node (lf 918813498284261508) (lf 3391797) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64325524299813) (lf 113259898847256) (lf 64325524299813) (lf 64325524299813)) (node (lf 44535523156041) (lf 1062972118612672548) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298240007368016167116) (lf 1153024868632461332) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117108257235091) (lf 3228003) (lf 117108257235091) (lf 117108257235091)) (node (lf 94902964506261946789871642) (lf 113261777895476) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 974919) (lf 1004417079266902084) (lf 974919) (lf 974919)) (node (lf 141303419314385) (lf 8707709970787567370278) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1368227) (lf 10603487262) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702576) (lf 783713200473751582) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8389369941) (lf 8781496930589865377800) (lf 8389369941) (lf 8389369941)) (node (lf 8523833459) (lf 1071986461069115440) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 9740205143287027277830) (lf 3178761) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 61026049810471) (lf 1135039060579942512) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679437) (lf 122604942131212) (lf 1679437) (lf 1679437)) (node (lf 16175145191) (lf 104457765781518) (lf 16175145191) (lf 16175145191))) (node (node (lf 81605370723245044590043142) (lf 3375425) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12685058197) (lf 7822284261949826400280) (lf 12685058197) (lf 12685058197)) (node (lf 5436416017) (lf 1004407181917274154) (lf 5436416017) (lf 5436416017)) (node (lf 110620845065368920025317422) (lf 1153012775078117412) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10671562903) (lf 3285391) (lf 10671562903) (lf 10671562903)) (node (lf 139100905971885) (lf 12885426234) (lf 139100905971885) (lf 139100905971885)) (node (lf 1630359) (lf 140753059340392) (lf 1630359) (lf 1630359)) (node (lf 2007157) (lf 7010609518202224869418) (lf 2007157) (lf 2007157))) (node (node (lf 1368103) (lf 12885450816) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 8855337962174994251806) (lf 112713432342661) (lf 112713432342661)) (node (lf 876611) (lf 1153055654153191432) (lf 876611) (lf 876611)) (node (lf 14020088513050675216444) (lf 1153025970157371442) (lf 14020088513050675216444) (lf 14020088513050675216444)))))) (node (node (node (node (node (lf 155653) (lf 141304224768189) (lf 1153052358436831282) (lf 155653)) (node (lf 12282355879) (lf 13691805772) (lf 12282355879) (lf 12282355879)) (node (lf 125907840311429) (lf 864790096044884020) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876163) (lf 1071933684510212108) (lf 1876163) (lf 1876163))) (node (node (lf 10268778631) (lf 3195149) (lf 10268778631) (lf 10268778631)) (node (lf 61027123585063) (lf 95667175669776) (lf 61027123585063) (lf 61027123585063)) (node (lf 59928551661581) (lf 1004417075508805644) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145161) (lf 846774590507466766) (lf 16175145161) (lf 16175145161))) (node (node (lf 26939175854093) (lf 3522881) (lf 26939175854093) (lf 26939175854093)) (node (lf 103915996881045) (lf 95668115193886) (lf 103915996881045) (lf 103915996881045)) (node (lf 114912858316945) (lf 1071979318270083114) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192090799) (lf 936838887815643172) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10671546503) (lf 3457393) (lf 10671546503) (lf 10671546503)) (node (lf 138551150149804) (lf 16107044922) (lf 138551150149804) (lf 138551150149804)) (node (lf 5973385289) (lf 140753327874156) (lf 5973385289) (lf 5973385289)) (node (lf 68727597867093) (lf 1153024870108856362) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 1204363) (lf 9445872513899808129212) (lf 8781587031169715273788) (lf 1204363)) (node (lf 15637717129) (lf 918841536971112478) (lf 15637717129) (lf 15637717129)) (node (lf 15503777927) (lf 1144014369366425654) (lf 15503777927) (lf 15503777927)) (node (lf 7047258181) (lf 1153012773467504652) (lf 7047258181) (lf 7047258181))) (node (node (lf 5033271307) (lf 3211553) (lf 5033271307) (lf 5033271307)) (node (lf 62126769446929) (lf 918828891647868944) (lf 62126769446929) (lf 62126769446929)) (node (lf 130306155323533) (lf 127558314950670) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943787) (lf 140751447654414) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398537) (lf 3457359) (lf 44533509398537) (lf 44533509398537)) (node (lf 12819292311) (lf 1409082) (lf 12819292311) (lf 12819292311)) (node (lf 1728707) (lf 17181696048) (lf 1728707) (lf 1728707)) (node (lf 9372026984762365821102) (lf 7674701308757696561188) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 3959644179) (lf 3391869) (lf 3959644179) (lf 3959644179)) (node (lf 34638576082975) (lf 13422755912) (lf 34638576082975) (lf 34638576082975)) (node (lf 680011) (lf 7674512142180183867400) (lf 680011) (lf 680011)) (node (lf 1135041812513849524) (lf 1044932977064558640) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 9463472261) (lf 140204578889919) (lf 1153052359242137662) (lf 9463472261)) (node (lf 95119232770189) (lf 918841538581725238) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147973) (lf 8855365006862502707272) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 9002893890470824935436) (lf 15369543845) (lf 15369543845))) (node (node (lf 1207006482650996746) (lf 3309867) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 8929043885775664726162) (lf 8855364976076177129488) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12322920481182758551566) (lf 122606552743972) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 139104127639725) (lf 1062930883168043028) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12013723795) (lf 3473755) (lf 12013723795) (lf 12013723795)) (node (lf 105565331554456) (lf 113261375242286) (lf 105565331554456) (lf 105565331554456)) (node (lf 9003002018649834406084) (lf 1071979319478042684) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312605488242360368) (lf 801731996492890150) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 253969) (lf 107212048367632) (lf 253969) (lf 253969)) (node (lf 864796144030826654) (lf 138552693194836) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 2056403) (lf 140746615554056) (lf 2056403) (lf 2056403)) (node (lf 66528440393833) (lf 1062957271447273520) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 2617434119) (lf 141304291786944) (lf 1153055658985029712) (lf 2617434119)) (node (lf 34637904994347) (lf 954875284275494988) (lf 34637904994347) (lf 34637904994347)) (node (lf 8560262138234951729288) (lf 1062972116733624328) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781927) (lf 846766893925957646) (lf 16577781927) (lf 16577781927))) (node (node (lf 17043571204103) (lf 3408183) (lf 17043571204103) (lf 17043571204103)) (node (lf 11363716799950764785684) (lf 139648178307096) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 62127843434569) (lf 1004396186532397094) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298240007367613317292) (lf 9003056024455457079316) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 810731505810817156) (lf 3309929) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1548349) (lf 139650057355316) (lf 1548349) (lf 1548349)) (node (lf 1827033) (lf 140750642372676) (lf 1827033) (lf 1827033)) (node (lf 1153054011597586640) (lf 1153035864956862502) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1315106070263537698) (lf 1597612) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 565315) (lf 819741997492781086) (lf 565315) (lf 565315)) (node (lf 138553297895628) (lf 8707718961494147710984) (lf 138553297895628) (lf 138553297895628)) (node (lf 16980599027) (lf 140753863868464) (lf 16980599027) (lf 16980599027))))) (node (node (node (node (lf 155659) (lf 141304224719069) (lf 8560145037491505184828) (lf 155659)) (node (lf 15503646887) (lf 14228676692) (lf 15503646887) (lf 15503646887)) (node (lf 8412634141899923931268) (lf 1080977171810222158) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 666609713886167052) (lf 1892547) (lf 1892547))) (node (node (lf 9731907717) (lf 3326221) (lf 9731907717) (lf 9731907717)) (node (lf 105015105904807) (lf 105562780467216) (lf 105015105904807) (lf 105015105904807)) (node (lf 100344827939109294114947084) (lf 1099000914021089292) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8255283307) (lf 855787287454646286) (lf 8255283307) (lf 8255283307))) (node (node (lf 44531361898505) (lf 3293509) (lf 44531361898505) (lf 44531361898505)) (node (lf 1499191) (lf 105563719991326) (lf 1499191) (lf 1499191)) (node (lf 132505178579145) (lf 103359663538224) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735759) (lf 7010564478907416199204) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1253401) (lf 3277173) (lf 1253401) (lf 1253401)) (node (lf 35738356244527) (lf 109964048269376) (lf 35738356244527) (lf 35738356244527)) (node (lf 991321) (lf 140753864745076) (lf 991321) (lf 991321)) (node (lf 68727329169461) (lf 8560226092389193351210) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1597587) (lf 69826975227967) (lf 9003056046445689634876) (lf 1597587)) (node (lf 58827831894059) (lf 112161730093132) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729259987013) (lf 1080969471201902650) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 936825693676109836) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885902347) (lf 3227941) (lf 2885902347) (lf 2885902347)) (node (lf 11216124835161333678096) (lf 7527082309176361648144) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 130306960629901) (lf 950349691261059092) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941613) (lf 6567779561946705330196) (lf 1941613) (lf 1941613))) (node (node (lf 114358941221000) (lf 3424597) (lf 114358941221000) (lf 114358941221000)) (node (lf 105015642841239) (lf 13825835086) (lf 105015642841239) (lf 105015642841239)) (node (lf 64327672045589) (lf 1004410480989077554) (lf 64327672045589) (lf 64327672045589)) (node (lf 62129856946281) (lf 8781532974780047196196) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1302559) (lf 3359103) (lf 1302559) (lf 1302559)) (node (lf 69823216672815) (lf 116561923440716) (lf 69823216672815) (lf 69823216672815)) (node (lf 614427) (lf 6567779555349635563528) (lf 614427) (lf 614427)) (node (lf 2023543) (lf 855787287454646320) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10000375941) (lf 9445881521099733975230) (lf 9003056050843736145988) (lf 10000375941)) (node (lf 130303739125901) (lf 13087211578) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311039013061) (lf 122604673417224) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047274567) (lf 1153035863212032012) (lf 7047274567) (lf 7047274567))) (node (node (lf 112709673787531) (lf 3211569) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538661834789) (lf 95667712540696) (lf 33538661834789) (lf 33538661834789)) (node (lf 131405532717255) (lf 1004406082002976804) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104396091597) (lf 7010564470111323176980) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 46730922074131) (lf 3440993) (lf 46730922074131) (lf 46730922074131)) (node (lf 67624193466427) (lf 138550143057966) (lf 67624193466427) (lf 67624193466427)) (node (lf 9003002017000365523092) (lf 140752455172156) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107217) (lf 6936777503711955402790) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 532497) (lf 10201096216) (lf 532497) (lf 532497)) (node (lf 9371810785588483047582) (lf 139654083887216) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 2056347) (lf 9002812823478508863496) (lf 2056347) (lf 2056347)) (node (lf 13872496543863466164312) (lf 1062963868517138480) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 13356032135) (lf 3195139) (lf 1153052362060709992) (lf 13356032135)) (node (lf 26941189316623) (lf 1144026468625399884) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302231115) (lf 140751649439752) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642343) (lf 140748494503950) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 25840603750411) (lf 3359035) (lf 25840603750411) (lf 25840603750411)) (node (lf 16443154611) (lf 819738698957897752) (lf 16443154611) (lf 16443154611)) (node (lf 62127843434513) (lf 1004410480183771174) (lf 62127843434513) (lf 62127843434513)) (node (lf 69826572574767) (lf 1153052356423565332) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 954862087250813060) (lf 3195245) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 68723839311925) (lf 112162400469046) (lf 68723839311925) (lf 68723839311925)) (node (lf 1728711) (lf 1071979320820219984) (lf 1728711) (lf 1728711)) (node (lf 16577896691) (lf 1153055656166457382) (lf 16577896691) (lf 16577896691))) (node (node (lf 11611185285) (lf 13087703092) (lf 11611185285) (lf 11611185285)) (node (lf 1613893) (lf 9371765731446508404766) (lf 1613893) (lf 1613893)) (node (lf 193520221225040) (lf 8560226073697495678984) (lf 193520221225040) (lf 193520221225040)) (node (lf 1144052860663513322) (lf 8707709977384637136946) (lf 1144052860663513322) (lf 1144052860663513322))))) (node (node (node (node (lf 1138821) (lf 141304224522429) (lf 7674728343549600366652) (lf 1138821)) (node (lf 1368229) (lf 983107) (lf 1368229) (lf 1368229)) (node (lf 5302198343) (lf 1144009971319914542) (lf 5302198343) (lf 5302198343)) (node (lf 1925283) (lf 738667307924226060) (lf 1925283) (lf 1925283))) (node (node (lf 110511187435657) (lf 3358995) (lf 110511187435657) (lf 110511187435657)) (node (lf 104465350082726) (lf 116557896908816) (lf 104465350082726) (lf 104465350082726)) (node (lf 114912724082829) (lf 122606686879758) (lf 114912724082829) (lf 114912724082829)) (node (lf 7181262891) (lf 1062952873400696846) (lf 7181262891) (lf 7181262891))) (node (node (lf 1140957193) (lf 3408201) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578662) (lf 116558836432926) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1080978823360118984) (lf 122608700391472) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 140203773485231) (lf 7010609514903689986084) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10330573011789929414664) (lf 3424633) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356211743) (lf 131954281152576) (lf 35738356211743) (lf 35738356211743)) (node (lf 14564368585) (lf 7010393326728413020168) (lf 14564368585) (lf 14564368585)) (node (lf 139104664576213) (lf 1153051258388316202) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 2483101701) (lf 1720444884563640382) (lf 9003083068043453907004) (lf 2483101701)) (node (lf 96218878664843) (lf 918841538044854318) (lf 96218878664843) (lf 96218878664843)) (node (lf 44535120437257) (lf 7822320312737077985344) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 7231970430594467725324) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 3162407) (lf 13624254603) (lf 13624254603)) (node (lf 32439284441139) (lf 7600923328666862616592) (lf 32439284441139) (lf 32439284441139)) (node (lf 8707854109071898132620) (lf 950362885400789012) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930637) (lf 7674584206371291693076) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 114358941221000) (lf 3359063) (lf 114358941221000) (lf 114358941221000)) (node (lf 12282405017) (lf 16912842876) (lf 12282405017) (lf 12282405017)) (node (lf 102762974726248130400632852) (lf 140751649783858) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913457) (lf 9003074047650059616292) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 105014032031895) (lf 3473791) (lf 105014032031895) (lf 105014032031895)) (node (lf 140200686117047) (lf 139651667968076) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810643) (lf 6936723444023752441864) (lf 1810643) (lf 1810643)) (node (lf 8121147447) (lf 1062952873400696880) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 13221666949) (lf 141304359002353) (lf 1153055658179723332) (lf 13221666949)) (node (lf 130304812884109) (lf 927851487487967304) (lf 130304812884109) (lf 130304812884109)) (node (lf 119310502109321) (lf 1004396184519131144) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798631) (lf 1153052355886694412) (lf 7986798631) (lf 7986798631))) (node (node (lf 112711552868493) (lf 3195187) (lf 112711552868493) (lf 112711552868493)) (node (lf 64324987412517) (lf 105563317338136) (lf 64324987412517) (lf 64324987412517)) (node (lf 1071978771065200838) (lf 1004417077119418404) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 139104127590573) (lf 7010609506107596963860) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46732801122309) (lf 3539297) (lf 46732801122309) (lf 46732801122309)) (node (lf 33539064422427) (lf 105565196386356) (lf 33539064422427) (lf 33539064422427)) (node (lf 729111) (lf 1062972120357503038) (lf 729111) (lf 729111)) (node (lf 141303419347177) (lf 7231970444888118886438) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 352291) (lf 878307490654584856) (lf 352291) (lf 352291)) (node (lf 4362592317) (lf 810742501530304542) (lf 4362592317) (lf 4362592317)) (node (lf 761933) (lf 7674692286165279014920) (lf 761933) (lf 761933)) (node (lf 8523849851) (lf 1071984262045827120) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 9739988966106397196292) (lf 3326211) (lf 1153055660864077932) (lf 9739988966106397196292)) (node (lf 61026184060943) (lf 1135023667417153620) (lf 61026184060943) (lf 61026184060943)) (node (lf 15772278987) (lf 950350790235832332) (lf 15772278987) (lf 15772278987)) (node (lf 13282196226605860044900) (lf 846770192460890126) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 81605370651179753903570950) (lf 3244349) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 134702322573477) (lf 7379562404179991855128) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436448785) (lf 1071979318001647654) (lf 5436448785) (lf 5436448785)) (node (lf 69826438291503) (lf 7010510435711887654948) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3691175955) (lf 3162479) (lf 3691175955) (lf 3691175955)) (node (lf 106115557138605) (lf 12214796342) (lf 106115557138605) (lf 106115557138605)) (node (lf 2023647) (lf 1071984269629177960) (lf 2023647) (lf 2023647)) (node (lf 16577880243) (lf 140748897255466) (lf 16577880243) (lf 16577880243))) (node (node (lf 99517413499013) (lf 1597498) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 8855301933377975222302) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 1153035862943596552) (lf 876647) (lf 876647)) (node (lf 68727329366077) (lf 7674701316454277955634) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1138823) (lf 139104127525053) (lf 9002893916859104002108) (lf 1138823)) (node (lf 1908903) (lf 17046986878) (lf 1908903) (lf 1908903)) (node (lf 15503794375) (lf 8855256909476329340980) (lf 15503794375) (lf 15503794375)) (node (lf 8929278100447367282850) (lf 8781388846397831544844) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1138699) (lf 3424537) (lf 1138699) (lf 1138699)) (node (lf 130854635823270) (lf 139647641436176) (lf 130854635823270) (lf 130854635823270)) (node (lf 130306155323589) (lf 122608163454990) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726091) (lf 936856480001851406) (lf 15906726091) (lf 15906726091))) (node (node (lf 5435957261) (lf 3391821) (lf 5435957261) (lf 5435957261)) (node (lf 12282388647) (lf 139648580960286) (lf 12282388647) (lf 12282388647)) (node (lf 1080978823225868432) (lf 130856849883184) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 140203773255855) (lf 8707709969688055742500) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14563877001) (lf 3539321) (lf 14563877001) (lf 14563877001)) (node (lf 69823350956063) (lf 112163608428616) (lf 69823350956063) (lf 69823350956063)) (node (lf 761939) (lf 74770012028936) (lf 761939) (lf 761939)) (node (lf 139104664461493) (lf 846774590507466800) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4630618117) (lf 141304358985919) (lf 8560226103384309628990) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 819754092724666420) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135754527527676485877828) (lf 9371846814931498893376) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676933) (lf 8781496932788888633356) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155085) (lf 3326247) (lf 1155085) (lf 1155085)) (node (lf 92487031319405306755432466) (lf 7527172381168909221904) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 61028331806735) (lf 1062972117538930708) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429788193594314358860) (lf 1153014973027663892) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 82814444134824463330082835) (lf 3490135) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1581237) (lf 11677417518) (lf 1581237) (lf 1581237)) (node (lf 134705007206597) (lf 1004417078730031164) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129722499121) (lf 765703199339659302) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 122058542669974) (lf 13087408144) (lf 122058542669974) (lf 122058542669974)) (node (lf 105015642808479) (lf 138552290541646) (lf 105015642808479) (lf 105015642808479)) (node (lf 1827019) (lf 1153014972222357512) (lf 1827019) (lf 1827019)) (node (lf 17114783975) (lf 936853181466918960) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1006706695) (lf 141304291885296) (lf 1153049061915164752) (lf 1006706695)) (node (lf 1062952877763674252) (lf 1135017070347386952) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128107132035209) (lf 1004407179635572744) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257831) (lf 1098959680723648526) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046280383705464964) (lf 3424565) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64325524299797) (lf 116558433779736) (lf 64325524299797) (lf 64325524299797)) (node (lf 5436465229) (lf 1071979317867429924) (lf 5436465229) (lf 5436465229)) (node (lf 9298240007368016167084) (lf 8560145015501272629268) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117110136283283) (lf 3342691) (lf 117110136283283) (lf 117110136283283)) (node (lf 94905178124558541550665770) (lf 116560312827956) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 581655) (lf 1044957722250641476) (lf 581655) (lf 581655)) (node (lf 1153054011731837160) (lf 8781496947082539794470) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1400995) (lf 10940039198) (lf 1400995) (lf 1400995)) (node (lf 12953575613) (lf 7084333437505344225310) (lf 12953575613) (lf 12953575613)) (node (lf 8389369933) (lf 9002857859474782650376) (lf 8389369933) (lf 8389369933)) (node (lf 8523833451) (lf 1099008059235991600) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 9740205143287027277828) (lf 3211529) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 34637770743823) (lf 138551552344184) (lf 34637770743823) (lf 34637770743823)) (node (lf 42336231399437) (lf 1004406080392364044) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257865) (lf 107756703318030) (lf 15638257865) (lf 15638257865))) (node (node (lf 81605370723245044522893318) (lf 3408193) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 16443220149) (lf 864774699392434200) (lf 16443220149) (lf 16443220149)) (node (lf 62127843385361) (lf 1004410480452206634) (lf 62127843385361) (lf 62127843385361)) (node (lf 110621361578709332567638062) (lf 1153014974101405732) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10268893319) (lf 3342703) (lf 10268893319) (lf 10268893319)) (node (lf 105565801316524) (lf 13422362682) (lf 105565801316524) (lf 105565801316524)) (node (lf 2023575) (lf 1071986468652433516) (lf 2023575) (lf 2023575)) (node (lf 68727597867123) (lf 7674692304856976687146) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10846928735012479320070) (lf 13087801408) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377215173) (lf 8855364983772758523934) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 738667307118739468) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14020088513050138345532) (lf 1153029268692303922) (lf 14020088513050138345532) (lf 14020088513050138345532)))))) (node (node (node (node (node (lf 548869) (lf 139105067245805) (lf 1153055656971763762) (lf 548869)) (node (lf 11745419399) (lf 13825761358) (lf 11745419399) (lf 11745419399)) (node (lf 125908377182341) (lf 918833291573428276) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876131) (lf 1098955282677088268) (lf 1876131) (lf 1876131))) (node (node (lf 110511187370119) (lf 3244301) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026049777679) (lf 98965710602256) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 1044957718492545036) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080992019110461640) (lf 936846584397053966) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 44531361898509) (lf 3547567) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702859460757) (lf 98966650126366) (lf 134702859460757) (lf 134702859460757)) (node (lf 132505178595529) (lf 1099000916034355242) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203907735783) (lf 1098968476816900132) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12282224791) (lf 3482023) (lf 12282224791) (lf 12282224791)) (node (lf 1135012671898681516) (lf 983098) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8120901717) (lf 140753461166163) (lf 8120901717) (lf 8120901717)) (node (lf 68727597867061) (lf 8560145027595900534826) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 1335435) (lf 9335178535360133824700) (lf 1153035866433257532) (lf 1335435)) (node (lf 1908873) (lf 1080953531370700830) (lf 1908873) (lf 1908873)) (node (lf 8486430125394151096454) (lf 9371810780636921724982) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258149) (lf 846753699786522636) (lf 7047258149) (lf 7047258149))) (node (node (lf 1812062219) (lf 3277089) (lf 1812062219) (lf 1812062219)) (node (lf 1369129474381430800) (lf 6641611572038928285712) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 130306960629957) (lf 129757338238990) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846250155) (lf 140753058463758) (lf 16846250155) (lf 16846250155))) (node (node (lf 5436219409) (lf 3490127) (lf 5436219409) (lf 5436219409)) (node (lf 12282290327) (lf 12886310976) (lf 12282290327) (lf 12282290327)) (node (lf 1990867) (lf 950362887414054962) (lf 1990867) (lf 1990867)) (node (lf 9372026984762097385646) (lf 9002866882067200196644) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10671579283) (lf 3416479) (lf 10671579283) (lf 10671579283)) (node (lf 69823216705583) (lf 138551887888456) (lf 69823216705583) (lf 69823216705583)) (node (lf 1007699) (lf 8559955857719852957704) (lf 1007699) (lf 1007699)) (node (lf 1103514964915290292) (lf 1071954575231434800) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 10000343173) (lf 140204578824383) (lf 1153055657777070142) (lf 10000343173)) (node (lf 130303739125925) (lf 954870335600754742) (lf 130303739125925) (lf 130303739125925)) (node (lf 110514274869385) (lf 8855365009061525962828) (lf 110514274869385) (lf 110514274869385)) (node (lf 9003074085041038983332) (lf 1153029266142167052) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1207006482449645572) (lf 3326251) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1089970077883973778) (lf 9298239956233342550032) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 12322920481182758518798) (lf 950357388916310052) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 130307900154029) (lf 1098959680723877908) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013756563) (lf 3318163) (lf 12013756563) (lf 12013756563)) (node (lf 34638710399027) (lf 116559910174766) (lf 34638710399027) (lf 34638710399027)) (node (lf 8117540287063797563540) (lf 1099000917242314812) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312604388730732592) (lf 846767993437683750) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 532511) (lf 1135014318145765392) (lf 532511) (lf 532511)) (node (lf 1144019871287656622) (lf 139652204838996) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1728667) (lf 6936777487219280986120) (lf 1728667) (lf 1728667)) (node (lf 13872496543863466164312) (lf 1098986069003108400) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 4765048839) (lf 141304157569216) (lf 8781713156148537688168) (lf 4765048839)) (node (lf 26941189349391) (lf 1080976073842098252) (lf 26941189349391) (lf 26941189349391)) (node (lf 8560262142083443769480) (lf 1071979315988381704) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15503777959) (lf 855774093314916366) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603766799) (lf 3424567) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685058227) (lf 7600770210677578252312) (lf 12685058227) (lf 12685058227)) (node (lf 44535523123217) (lf 122606686961702) (lf 44535523123217) (lf 44535523123217)) (node (lf 1957999) (lf 1153049057888632852) (lf 1957999) (lf 1957999))) (node (node (lf 954846693886673028) (lf 3342697) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738222026805) (lf 12214288438) (lf 35738222026805) (lf 35738222026805)) (node (lf 1777863) (lf 1044949469739245648) (lf 1777863) (lf 1777863)) (node (lf 1990771) (lf 1153051258119880742) (lf 1990771) (lf 1990771))) (node (node (lf 1315106069256880132) (lf 11678277678) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1614019) (lf 7084369466302363254814) (lf 1614019) (lf 1614019)) (node (lf 1827023) (lf 8781505937789120135176) (lf 1827023) (lf 1827023)) (node (lf 16980599019) (lf 7010609522600271380530) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 548875) (lf 141304224719037) (lf 8707718990081450033212) (lf 548875)) (node (lf 15503515783) (lf 16107462768) (lf 15503515783) (lf 15503515783)) (node (lf 8412670170696942895236) (lf 819750793585803310) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 7231790286609372577804) (lf 1892515) (lf 1892515))) (node (node (lf 110510650499205) (lf 3162383) (lf 110510650499205) (lf 110510650499205)) (node (lf 131403384971431) (lf 109960827043856) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114897932) (lf 140751649472524) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742795) (lf 882808885621522446) (lf 7315742795) (lf 7315742795))) (node (node (lf 3288473615) (lf 3342661) (lf 3288473615) (lf 3288473615)) (node (lf 34638307680295) (lf 109961766567966) (lf 34638307680295) (lf 34638307680295)) (node (lf 114912724066449) (lf 122608163455024) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203907735727) (lf 7674647265562168016932) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1677910037) (lf 3252619) (lf 1677910037) (lf 1677910037)) (node (lf 35738356244511) (lf 112163071557696) (lf 35738356244511) (lf 35738356244511)) (node (lf 729113) (lf 630578715562180616) (lf 729113) (lf 729113)) (node (lf 112434676557187077582389300) (lf 1153035865225297962) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 7158066364012550996100) (lf 1720444884832141422) (lf 1153049060572987452) (lf 7158066364012550996100)) (node (lf 10994520702000933650442) (lf 131952938975299) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 40136939708425) (lf 105561169854522) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 140746883989516) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033517067) (lf 3260709) (lf 5033517067) (lf 5033517067)) (node (lf 11216124835161333678096) (lf 8855247882485865283600) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8707854109071898132676) (lf 1004396185324437524) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722712141) (lf 6936714443421567451156) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 114358941221000) (lf 3473749) (lf 114358941221000) (lf 114358941221000)) (node (lf 9076653868811560468630) (lf 14228488276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135043605) (lf 1062972119552196658) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946257) (lf 8560226089090658467876) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 2080563215) (lf 3383707) (lf 2080563215) (lf 2080563215)) (node (lf 69823216672799) (lf 131955086458956) (lf 69823216672799) (lf 69823216672799)) (node (lf 1007643) (lf 6936714436824497684488) (lf 1007643) (lf 1007643)) (node (lf 8121147507) (lf 882808885621522480) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 11074117765) (lf 9445881521099197104318) (lf 1153049061109858372) (lf 11074117765)) (node (lf 103915460010125) (lf 900827140743299136) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035269) (lf 1004384089891045384) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274535) (lf 1153049057351761932) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552835723) (lf 3244337) (lf 112711552835723) (lf 112711552835723)) (node (lf 33538661834773) (lf 98966247473176) (lf 33538661834773) (lf 33538661834773)) (node (lf 8781650092566125297862) (lf 1004407181514620964) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091565) (lf 7674647256766074994708) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46732801122323) (lf 3473761) (lf 46732801122323) (lf 46732801122323)) (node (lf 33539064487979) (lf 139649654702126) (lf 33539064487979) (lf 33539064487979)) (node (lf 729171) (lf 1004410481794383934) (lf 729171) (lf 729171)) (node (lf 141303419363561) (lf 7010564480006927826982) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1297071879068254224) (lf 13087473688) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 1144019320927797406) (lf 16912449656) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 9224371956932425629850) (lf 1153019370268934152) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1693419988264484952) (lf 1071971067906097200) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 891803995751907463) (lf 3219847) (lf 1153055660595642472) (lf 891803995751907463)) (node (lf 61026184060967) (lf 1080980469741125716) (lf 61026184060967) (lf 61026184060967)) (node (lf 13893214411) (lf 122604941852684) (lf 13893214411) (lf 13893214411)) (node (lf 66527500755017) (lf 91262686642190) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 25840603750407) (lf 3391803) (lf 25840603750407) (lf 25840603750407)) (node (lf 103915996995749) (lf 7084369463003828371480) (lf 103915996995749) (lf 103915996995749)) (node (lf 5436448841) (lf 1004417077253636134) (lf 5436448841) (lf 5436448841)) (node (lf 62129856700463) (lf 1153055654958497812) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1237015) (lf 3244397) (lf 1237015) (lf 1237015)) (node (lf 11658900736126696767540) (lf 113261912113206) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 2023635) (lf 140751650029648) (lf 2023635) (lf 2023635)) (node (lf 16846332147) (lf 801734195516145706) (lf 16846332147) (lf 16846332147))) (node (node (lf 15369347237) (lf 12215148598) (lf 15369347237) (lf 15369347237)) (node (lf 46734412161093) (lf 864777994169171998) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 8707800026287440527368) (lf 843877) (lf 843877)) (node (lf 2072701) (lf 8781496953679609561138) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1204357) (lf 139104664527069) (lf 8560172059089269456956) (lf 1204357)) (node (lf 11208532105) (lf 1597560) (lf 11208532105) (lf 11208532105)) (node (lf 5302181895) (lf 9371810776238875213870) (lf 5302181895) (lf 5302181895)) (node (lf 1990851) (lf 6936714439023520940044) (lf 1990851) (lf 1990851))) (node (node (lf 13490069641) (lf 3424531) (lf 13490069641) (lf 13490069641)) (node (lf 1071961176664260774) (lf 131951059927056) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886871749) (lf 122606955347982) (lf 130305886871749) (lf 130305886871749)) (node (lf 109412288176133265261412394) (lf 1071960072789655566) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 26939175837705) (lf 3424585) (lf 26939175837705) (lf 26939175837705)) (node (lf 11437512784544503578646) (lf 131951999451166) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 941365585509941392) (lf 116012436029488) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 140203773452495) (lf 7231970443788607258660) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10268893333) (lf 3449251) (lf 10268893333) (lf 10268893333)) (node (lf 69823350956087) (lf 12885884992) (lf 69823350956087) (lf 69823350956087)) (node (lf 14564368537) (lf 7674476113383164837896) (lf 14564368537) (lf 14564368537)) (node (lf 139104664576181) (lf 9003083058147849257002) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4630585349) (lf 14093884496544902529086) (lf 1153052359107919932) (lf 4630585349)) (node (lf 129204361732267) (lf 954870335063883822) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933166948361) (lf 8855337980866691924032) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241477) (lf 7674692288364302270476) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476885643) (lf 3211559) (lf 11476885643) (lf 11476885643)) (node (lf 63225610018867) (lf 8855301925681393827856) (lf 63225610018867) (lf 63225610018867)) (node (lf 8707854107422429315212) (lf 1004410478975811604) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429788193594314408036) (lf 9002749779680795328532) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1204243) (lf 3408215) (lf 1204243) (lf 1204243)) (node (lf 1581239) (lf 17047060606) (lf 1581239) (lf 1581239)) (node (lf 102762974708232082422267924) (lf 140752455090226) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856716849) (lf 1153051257985663012) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 122056462254230) (lf 3506559) (lf 122056462254230) (lf 122056462254230)) (node (lf 106115691307167) (lf 116562057658446) (lf 106115691307167) (lf 106115691307167)) (node (lf 1810635) (lf 7674593206973476683784) (lf 1810635) (lf 1810635)) (node (lf 8523800631) (lf 1071960072789655600) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 13221798021) (lf 141304359002305) (lf 8707908152260916215888) (lf 13221798021)) (node (lf 846771849111306380) (lf 954873085252239432) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128106595131529) (lf 122604673695752) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 1153055654421626892) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835717) (lf 3227955) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987412501) (lf 109961363914776) (lf 64324987412501) (lf 64324987412501)) (node (lf 1071978770998051014) (lf 1044951123033391140) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 130307497500845) (lf 7674692292762348781588) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10182836929063844724740) (lf 3162467) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 67624059232299) (lf 109963242962996) (lf 67624059232299) (lf 67624059232299)) (node (lf 680007) (lf 1071979319612260414) (lf 680007) (lf 680007)) (node (lf 132507057856721) (lf 7674692302657953431590) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 417827) (lf 1080971123154092056) (lf 417827) (lf 417827)) (node (lf 4362592305) (lf 954857689606422558) (lf 4362592305) (lf 4362592305)) (node (lf 1024093) (lf 8560136001704948105224) (lf 1024093) (lf 1024093)) (node (lf 8389615723) (lf 1099005860212703280) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 9740205138888510980100) (lf 3350935) (lf 1153055660998295662) (lf 9740205138888510980100)) (node (lf 34637770743847) (lf 1144030866671910996) (lf 34637770743847) (lf 34637770743847)) (node (lf 13893197963) (lf 1004393985764278284) (lf 13893197963) (lf 13893197963)) (node (lf 13282160193960349040712) (lf 97859890708494) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 81605370723237347941498886) (lf 3277117) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 134702322573461) (lf 7527136356769936703512) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843418129) (lf 122606955397162) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826438094895) (lf 7231871364596804927524) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3691241495) (lf 3211631) (lf 3691241495) (lf 3691241495)) (node (lf 139101174472885) (lf 138550679928886) (lf 139101174472885) (lf 139101174472885)) (node (lf 1826967) (lf 1099005866588143720) (lf 1826967) (lf 1826967)) (node (lf 16846315699) (lf 7010564482205951082538) (lf 16846315699) (lf 16846315699))) (node (node (lf 125906229502117) (lf 12885426211) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 9371810767442782191646) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942183) (lf 1153051256106614792) (lf 942183) (lf 942183)) (node (lf 14020088513050675347548) (lf 8560145031993947045938) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1204359) (lf 9445872513900345131228) (lf 1153029269363392572) (lf 1204359)) (node (lf 15637733513) (lf 17047249022) (lf 15637733513) (lf 15637733513)) (node (lf 13490512007) (lf 9371765743541136310324) (lf 13490512007) (lf 13490512007)) (node (lf 1876069) (lf 6936723446222775697420) (lf 1876069) (lf 1876069))) (node (node (lf 1006739467) (lf 3490073) (lf 1006739467) (lf 1006739467)) (node (lf 35737416622097) (lf 7600770206279531741200) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912724033677) (lf 122608297689102) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726059) (lf 1071964470836232206) (lf 15906726059) (lf 15906726059))) (node (node (lf 44533509398541) (lf 3457357) (lf 44533509398541) (lf 44533509398541)) (node (lf 12282388631) (lf 11678351406) (lf 12282388631) (lf 12282388631)) (node (lf 696403) (lf 134155384815664) (lf 696403) (lf 696403)) (node (lf 9372026984762366017742) (lf 8781496945983028166692) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 972861642219094152) (lf 3187075) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638576148527) (lf 113263120072776) (lf 34638576148527) (lf 34638576148527)) (node (lf 761931) (lf 846751500762988552) (lf 761931) (lf 761931)) (node (lf 139104664330421) (lf 855781789896425520) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 2483200005) (lf 141304358953199) (lf 9002947961154144174142) (lf 2483200005)) (node (lf 1053936882281627786) (lf 1080971125033140276) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135164195684672269221896) (lf 8855365002464456196160) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676901) (lf 1153024868095590412) (lf 15906676901) (lf 15906676901))) (node (node (lf 1206973497100812292) (lf 3162411) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 133602945163411) (lf 8855337954478412857360) (lf 133602945163411) (lf 133602945163411)) (node (lf 61028197556239) (lf 950350791846445092) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104396091627) (lf 801722100888240148) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10134659219) (lf 3359067) (lf 10134659219) (lf 10134659219)) (node (lf 12953493657) (lf 105564793733166) (lf 12953493657) (lf 12953493657)) (node (lf 121510330671253) (lf 1044951124644003900) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129454063665) (lf 6936741474914936373286) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 999903581552459926) (lf 94567664214032) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140200551833775) (lf 139651802185806) (lf 140200551833775) (lf 140200551833775)) (node (lf 2056415) (lf 846751500763267080) (lf 2056415) (lf 2056415)) (node (lf 17114783927) (lf 1098982770468175920) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 2617319431) (lf 1157564759124345024) (lf 8781713142954398154832) (lf 2617319431)) (node (lf 1062952877763625100) (lf 1144024269602144328) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8560262142083443769540) (lf 936823494854443016) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577847527) (lf 140747420631054) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828891648401546) (lf 3506485) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 64324987297813) (lf 131951596797976) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843434573) (lf 1099000915631702052) (lf 62127843434573) (lf 62127843434573)) (node (lf 8855504637150434525356) (lf 9002866873271107174420) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117108257235077) (lf 3178857) (lf 117108257235077) (lf 117108257235077)) (node (lf 94905178124558541550665754) (lf 131953475846196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 974871) (lf 1062972120760156228) (lf 974871) (lf 974871)) (node (lf 1085498367919587536) (lf 1153024869840420902) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1466531) (lf 10603749406) (lf 1466531) (lf 1466531)) (node (lf 17248559295) (lf 9371729702649489375262) (lf 17248559295) (lf 17248559295)) (node (lf 14832804045) (lf 1153024867827154952) (lf 14832804045) (lf 14832804045)) (node (lf 8523833403) (lf 140753326932016) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 84122371432583) (lf 3227913) (lf 84122371432583) (lf 84122371432583)) (node (lf 61027123585067) (lf 83572547584016) (lf 61027123585067) (lf 61027123585067)) (node (lf 59928820162629) (lf 950363984375562252) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388489) (lf 114354578391054) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1187857) (lf 3440961) (lf 1187857) (lf 1187857)) (node (lf 12148056213) (lf 9298023787849274884120) (lf 12148056213) (lf 12148056213)) (node (lf 7583965201) (lf 1004417077522071594) (lf 7583965201) (lf 7583965201)) (node (lf 110621361578709332299202606) (lf 801730896981262372) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12282175639) (lf 3375473) (lf 12282175639) (lf 12282175639)) (node (lf 1135012671898681516) (lf 13690830906) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 9076798002143725928598) (lf 1099008065611399276) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 66528306159701) (lf 8560136020396645777450) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10847144912193109418018) (lf 13423108168) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 117111478853765) (lf 9371873817837565493278) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 76969035284492) (lf 1892581) (lf 1892581)) (node (lf 14020088509751603462204) (lf 1153035865762168882) (lf 14020088509751603462204) (lf 14020088509751603462204)))))))
set_option maxRecDepth 524288 in
private def p38928 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8546db864f21b60adc0f982cb03b20ae415a82d71b4a014c0fc863f0c8a37bc6f483e520fe36ec85f869103fe43ee2fe88b71342256283fc2cb20fe014c0ec91188dcb02cc37250f9a1b60b2c55282cb21b60cdc1be4aa583b22a9286dc2b703e60b2c6e181d921b636ec87d8dc9042a088c6db90bf1bda193c87f8dd5049e09446cb8def01461a44310873b21f208cc18688bf058621ac3b8895f12d637cc33a8787213143fe16583491bc20c6c16182c10ee2050c6f982dd1b4943ee86d8dbb056e07cc15a834f1baa093c1288d971bde028c34890f99b7608541118db7217e37b432781ff21f208ca86dc1ed056e07cc6e18247048609146f78dd51b2e0dac86d8dc9059e444416882b51b4a37cc10a8223222636dc6f6864f03fe188439d88bd0d7a21de43b8972a1b70adc0f983670596370c0ec90fb0286369416e8df30ee2085411182c31b6e37b4186831b21b543ee15b81f306ce0b2c6e181d905820c3410a8223063636dc6f690db9bc2193c39d826b222e0aa2439c99f11690ade0e982151b6d07ce88881f3056e090c1238dc3044637b46f7873b1baa08546db864f10e621ac45a895d8402256e0318da090e7232c88542b783e6088c6f682151b6e193c88890db1b9236ec8809103056e230443788b70402002c4398def0c422572439c2151b6e088c6f6864f222207cc6dd9103118221bc45b82010016002400088c310e6256c45f886b21b6372488082b703da07bc1658dc304a2094c6ea8d97059e0b446d28df321f637a485685430db21eaa87dc8830c4a17f434486931be243b487d811b018543ee23d91070db543b63a58df483e7088c6f682151b6e193c88890db1b920b2c0ec911b002a005c018804f00ae07cc0298d971bd236941f28625059e0b5c6ea8df3145a36ec87f90fb21ca0adc461847b090a21cc6f7895b103217f434486e2945b43b46f48d971bde12cc2428a2ca237088c6f682151b6e193c88890db1b920b2c0ec81f90c02187c31f86450c8637bc6f48df307ca1da44ae8dbb22331b94059823ea22f233c0ff911590e622e2372c1d903f219146f4863f1bde370c6cb84b3090a1b924aed0fd0d22231c2fe887712b9444e23d8485215a37a2888cdc3042a437c6db48a792f6229a887c31b1bc1442e1ec82a8a20b1a6c34e85cea20344146dd50dba1b636940a180530596076488082c0a21322d44cf88caa2030cec0b250db8596436c6dd91010486375416e8df30ee237546e181d905860c6c19b8de107a62dea880c2cb03b244043008603058e009411f5101859607640fc8015002e0b1c308823ea1b70b2c880830d2212088c6f6822b042a42fc6db8dc303b2442c301863f0c8a07cc86d82c51bde37a423d80250d221cec24282311b2e22fc06e886b01fe443646582aaa2170b2c8858df30c9e0b746ea81d903f2005c018804f00ae0b146cb8de90c22439423d84851bde1b8c4098df4a2170764321877103f2005c162510984560b2c6e181ef042a088c6db90bf1bda193c8848def0d22188439d8231117e21ac4af896b0cea42643f787871be61dc43d15109859609446ea82dd1be61dc43d19107901637d2880c22b2202441610a82231b6e42fc6f6864f03fe22dc43788c1220743ec1188d970d22094c6f75101859643fe11581d9042a088c6db90bf1bda193c0ff88b710de230487d8d97009e07e431f8def21fb1a4411850fb814608ba87cc8b721ef268446050f591aa220a177c1d905de2a92879c3e700ae191420650f190862192877c3e700ae191420750ed8d3e08fa46ac99f117d12e645b89a111a912ce25c85b70965222e4a3888a9217263c48550eb809e0362871c96f180f263c4564a2d980e28b41698db103f2438c6e150e98d5202e411f50e78ee20b1a872c0a321ca21ac45a88bf03fe08bc18682b505823722872c883018d438e02786e4a1c3435c6d050df84da368286ec6a50479436e30f863f1bde1a4439d823121b31ae445f899f12d52a9616082c3002e180c0fc46e59b2e3684097810515491b8637086010dc9435e0ea806304f20802450c9af1141435631b8686a1a718f440f50d18ee20bd43d350cf85da0c6c1a250cd9b62375416c8da4a197017c3278200a19302e42e750c78c3a1c2436f50c58cc61a6439450c3932a265c47f50c1933224664c38918a17f36dc6e182631b7542f62f3909e9de3074c0e881d51de134561478d14a177114c222857e9a2b1a943914d139a2a344c2bf4c7f98fe32042bf50b990921c9285bc5e9079a333a85ac6a30e3d42ce2bf85cf0ee618743f587c2a16342540df90af835200ba234c41d083e084a231c4690ace118a856c3e70a86190420850ab90822192351c6a30d42173a854c94b214f269c49550a5934e252a851c46d09113836760849f1c19249e23b84d6908b17a42bf88450b9d21e643c8926a143179c20d846f0a02134284fc41b09a9427623784ae8e4f1a9412047258e4e1824392509b816e08fa84cc6910d6d425e32586930df542560c081a7037d424e31a86868d871b0c369861ca1231b1436a861ca11f0ad418b508d82e6054c0ca508b856a0d9c17250898b261f2a843c093033d42160dc81a702c9420e6f88def0e62370a840c0b1016a173a83fc6150c02014c0fc427f83aa09fc1a48230a0fb050c162507b83a2079a83cc04d01b5) (ReplayFast.packedGroup 6 0xc6c0de478f828617e60ef82c68bef0b9c0f98db10c5e37cc3b881f31b62187c3158def10321e8a296c1f31b6207441b283551be60bb43b8852d1bde18ac0f281e7219a010c6f486410a861e9a296c1df0ee221bc17681f31b6207446308c630c7610440f181e7219a18c4313907d1bd237b419083e700aa150c85d840e882318ec0f98db10062010c01f803b1bd236946cb83e70a8644821aac1d10c5e0b6c0f240659b6e0acc0ef81f31b62074445a88bf12b6104416582eb05ce0bb46d28dd51be630246dd895d06ae0d241aa8de1217e01943f78df50a5a37c43298693226d14b61ef90ed1086217a032c1f31b62074401f81e3115e25ec4c6862f18be17dc11985f50bf21a540ff82010f1e1e4c03287b50a5a0c5c2d888e5134e25022fbc1f31b6218bc0e88009014608046cb85f70c9e1e4c6f6852f0c6637a40289124a17f07cc6d881d11bde1a4485f4c0983e636c40e88dd5007e078c456898f12de18bc88786a50d3e3024883510f83e636c40e88dc31baa00fc0f188ad131e221c887911d9b2e43846d0510f83e636c40e88dc3007e078c457897b131a22b44c7896f11562684466862f016608fc120824d1bde1fd488382911bc236841e98063054e080407f85f50bee1aec3c9847b0a5e036c0288de8a20f37bc6f8908322071a2c35b50e1813e041405f495b916a07cc6d881d1061a256c0fe441183be1044160495d917e22d4118822f0bea002410044119b86077c0f98db103a2009400b802d026e051c0a281431b4a00fc4ae82c30c0618443b387770eea1dc46f9862f05be07a445688af131e25ec4b7889b131a438411f91031baa092c6f784110f261fbc6fa83e1070110460f98db10c5e3184631852b0a5e37a42078411217611ec6f6873b0d71440e0f98db105be18bc8818def0fea441c35d510383e636c416f803f18c2318c0ac852b0a5e37a488e8410a1c307cc6d881d1117e36ec85fc233180b02a46d0495d83e636c445a8db703a217d44ae4aa583a208ba4dfc2411b75258e39586da90df0bb418f8145058921b62ca857e90d701542a1816a897320643d542ef9bd207cc6d882d305aa36946f982e980aa42b215cc2cb03b607cc6d88dd5219a0b3416d8dc91be60c743b8907c83e708540f9400f8466003c2fe42b7931e258a0f9cdc3056e37541ec82b91b7636dc85f82231bda193c436913710d6232c6e182a705521cec6f781f304a6365c0828da083e712e417481f3180a0cdc55242b789720ba40f982b705de21bc60242b7857236ec6db90bf044637b4327886d226e21ac4b5895f1b8609441278def1b2e1cec31082b70cee1ae46f4842908f643ca177c4b9137e0c6c17749bf9b860f5c6f0486d89720ba443689be90df0f846fa486d857236ec3488def0bf612e46db82231bda193c85f81d504a2094c6ea8d970146368403190d7116e443c4378137028621b489a44b99b6e372415c8dbb044637b432784b9118221bc45b90e0897336dc1118ded0c9e0ae485f8dbb03e6440c25c834f06b237546f082f907ba0df24dfc2b91b7607643488def0c7e26fa25cc1d5046208bc2fc8009001a080425c82bca2070ae46dd81d5220644c41a780a31baa093c6cb49bf83f2013c4df513783aa22d445f8201001208ca442c9a1110944d600880391b4944ce4d78990a2630ae46dd81d5220608cc1a786911baa09446f7512f9186445486b510f83d60ae46dd81d503b222dc43788c122060d2488782c0a1f318443904c098fea37ba551c869002128be08282a6937f365c0f98dc31b4204bc0828aa28dcb195c3a790f88573370c0ec8215044636dc6f681d30c9e0ae451786a50dca090c1228dd51b2e26fc12082911bc236841e98063020a0804553c8b5133e232c15349bf8dca091451786a5137e08546db8235154d1b9651786a5137e076411f80150dc928be10a8db703a6088c6f68dc31be21cd460481eb05f20c041748dd51be637243118769137e1a7c6f7875f0fea28bc88949bf85d2372417f8da5027607ac1118ded042a36dc32781d31b86076411d823f2256027405988b71b4204bc6cb886f00c604144df8039223721b40084c09844637b46e18df10e6a07cc0ec912f18121d7c31f869f223607e2897c2231bda370c6f8873503e6091c122875f1b2e3684557c12f020a2aba553cd9703e6370c6d0812f020a09b455348f5931e23d2896c3d106890dc63fa8370a257074c130895ca2531a9c2e742afa2120aba893c10f1b414496295852f1bd2448e1f391218956104244cc899131e221a88fc5950a91447625384970b9d446e00a823ea233210c1e351178b9212d2883c79308f6441a889c68b0c961adc2fe896b133e255a414c2931bc1208641085b91051444608d80bea20f14ac29784111bd144061f38410a1ff01b42bf50f990861c82872c97b1319436e23d80daa1b31adc154907f86fe25b215bc69103aa028c24282b6945b22141bfc9a111990ae686f8dc2856f436411941f3a1b60adc0f982cb03b208541118db71bda193c15c864303f2005c018804f00ae014c8738d971bd236946e482cf1baa28b46dd90bf06b2378487283dd090a0dfc40c8dee945b0764165864303f2005c8738dc900a636940278057002a28b215cd0db056e07cc0ec8df30572372487c8dd521fe0b746dd907f1b490ae61118ded0c46)) (q (ReplayFast.packedGroup 6 0x1c548b051338f9644cc47151659bea26428b1c415126b26bc49a8560a2c31ee43de861c8a93165c2a44905920e24128afc9b5124b261c492515d8d9a144425a515b8fc621328acc79f0bc2208a8abc2b302e60c5a8aac7870f95454e3da908ea2a305842a4514f8b2219cc3e7514d8b1613e42f6514ba10200ba8a4c7e51045451e28584d4a28b1afc3f3881ea2871734411514185b63c4a89fc31711cf265c473513d929a22764cb889c981330244d6513b8fd61fa430e5139809a059401280e0a26f149c3f48778a26b0a047db512b8a4644aa898c4130afd44ae2ef8548a24f148c2a4512587f21512890c46b096d4476291854492a3254c4a844b98d321d2425c511382860b02887c5e907861c3c4285107830a107c2bf51038e2a1c6430e50ed85423eea86fc7d906d21fea86ec2b51fcd433638087070c3942fe0d481b691d7241c47550bb92a2254c48150ad8d3e08f2852c9491beb26bc4d64df18bc61b344124def8f6e0e5c4184ded8f6e0ebc4184de9873e3fea6f0c41b08cd24b64d389a4925724b43fd899713510b9615a82e4922b24ac4d389149b770ad41af4db7932e24b26d2c7d5180a20c44d28da1934e26c26cbc6571095318685289a49147254c4514c5f92a2254c4cd4c09935e23ea602c7d50ff506e60d481b897c7177c1fc8546916b02cc14790dc8ccf22d44cf887a8ccb199c332857e92bb1a9439048b98f7e2132163c6110c2a051c16348ad83ba2f8a15ccdc3224e0ae244fc2370c390bbe4a9889e8573370c1778de107ae36846e182ef1bc209840078dc903e636c40e882b91b6e0c3c03182a7221207f215cc00f1b9207cc6d881d11bea25744c788ad11720b2c16982d5057236946f9880f12e637a40f3c6310086079a4b9c6410a861eaa4aecdc304c2233c15348b9915a301225cc6330dbd10460ee80b3049208fa1c3c1d106b243f2177c00f1b9207cc6d881d105de36dc14682931b7637c46d08693137e230c463898f11f222b44b98c0505960b4c16a82cd1b4a37cc6ea83870c3e18c43158de91bde150c25c4387801e37240f98db1180a0b546f982d31b4a07440f38031008610446f48def210642b423d86b885df09840078dc903e636c40e882ef1b7630246f7862b0d220e1c16582d305aa36946f9895d056a22e44c788c30466000c00481e7095a07f245cc1d1115a22e40f3800103f925760f98db10c5607446308c6321fa2574461899f131e22a445c81e700620004021803b040207f46f48d970c92193c18683e70c82150c85684a91bda103c0b6849902d6114c2228197005605048594c0998be30246ea4c5f801e37240f98db1059a0e1a604c00f1b9207cc6d8838705960b546f9881907ba0e021c3c2ef1b7607cc6d888c11b410bbe1488df10ca644ac45a899f12d622a46f8800f1b9207cc6d881d1180a0b2c16a82cd1be637541ee83871bde420c315868b0d72079c23d804305dd0e1e1258386980b07cc6d881d103c607940188043007e00ec315862f1bd236946cb8def1be612ac8564be38d3e02cc126823e86ff0dfc4554be1903218ec3714aaf8cc61c823c9c0b70b9d038e0ef879281bf037c00a80e291eb23d4456495b83be256a552c6410f4526fe3498281015208ca460c06304f2074446082010bde17d40f2886f121923060e888b5116e267c4d088a9118207942f8890c91ef25ec47b498d8cae1c824adc14305ee439a486c0a904f208ca45fc3e5090a0fda437c8d5115121a64a3890c895b21cc454449b893612b42e7438790320e1a414c1430ecf01340b245f78cb21872296c72d220503f6396911281cb107c017406584ce02a4552400f80ca0c746e181df03e636c40e885f710de03942fd82411b7614b430587670ee2084c6f9801f00b6087431782c11b4237b416582e7067a02a40f28dd51152267c45f888f12ae08cc552800f0d220d246f88def1bc243b41e28723035a12ec07e452d90de077c18e85fb048236ec2fb82c305920b9c00f8dd5042614b410e833d0c92198c4548ded1be2267c39a869312ea256c37c8de110560f1a2fdc1df0c121844109801f059103966e18065063a17dc0ef81f31b620744631821d1bda189c4c68dbb1052375417382c305821d9c3b88137028e05140a18df31b4a00fc16f81e3115222ac4cf89a110d222fc4ab88cd001e37c41498de1037e36840548233154a17ec00889bf054e03946fa83e117c526fe1c7838b17c1003e349864b001d20a629688a9133e22fc602882884ff1a4c13f498d9bda370c032886f063a17dc147828d1be2378439a898d12b637524c6cded1b8637c439a8da103be07cc6d882e705860b043088771028608fc6f98da50496092416f875f155e365a4adc52d07a622ac1bf82a890df0c742fb81df03e636c400e8025013a0b0416482eb05ce182c6d28dd5042600fc29688a9115a267c4c788bf110e20a46dd80b3223920a60f98db103a208cc5528693069220a46f845f783be09842fb8793803a0094109860b059117de13081df0bee084c00f82c91b42184413389be8bef09843048663048237c41348dba80cb370c6db90df03be07cc6d881d118c2318c032899f115214b46ea82e70bee079c0188043007e00ec6f48da51b2e0f9c0a1816502d6066c0cb853f0f1e180c3bb8775210215fc017841f081a12642e781ab0582) (q (ReplayFast.packedGroup 6 0x104c1f68897214e14c2912c02502c9488e31a90932443182c3d0521f8fbe48763d88830a437106c268521988e612c290bc41509854856025840aa42718ec36e5211812e04ca0c1c1890305483e41787c70fee1b9c33586ad0ebd42a68548530a41b06ec2be85cd10a5482e1f78533090e24be48f892ea413238c8a951f78ba61e2c8fb52078a66429c4a585ec922b17641f789150a6521e643c8988a40b060401752038f621f544185201878e06f28ffc641081947f68ba85308f57105426347a58f56180c3d2437fa0f60dfc15851fb88da130a8fcc62720f547de2f690a90a6947d60c08148a3ab198c1095107877a441a1a9c35311f147463df884ca28f18dc206511b8cae214a883c205053942c635a8740a11b24e484690b107da1dec2a650fd8d4a08fa863c785211142de02b864503f142c633987d0a11b245c49c8673087a156c3e750858e1a2a8e3f1884a935f433442549a788da13024d0c0550819267e23784d0932f1bb41d688348927124c2e749959162222c064497d92fa1d8a4c7c41b08bd262e023804b0a8d060e0c1802e930f121c2608921123525f634c90c692f7175c8e849758bd642c24b6c5eb210925a62cc91d492cf17ac85b49598b1242324a9c5e7228d24362f591068a5b1884296490783a6243245fc629117d0af60ea90fc83fb074c0fe41d783ae0af2100c1d3040107fe0e981fe84670754119422f83aa08ba118c1d504610fce1f283f287eb0f941fa43f787ca0fda29bc51f0a6d07960e881e48a6b147c29a45318a3e14c20f4c1d103d1078e0e881e291c3241c470491192a62442438c98f10e121fe4c7887e927b268449e49579342446a484c9a1121123ce4d088f2915726844554947934225b248fc987123d1dae4cb876a9227265c489413d932e04f249cc997132923764cb88dc8d2f269c34b4937934e24da48ec9a71239236e4d388da91f326bc49c4875935e21d2476c9af11d923264d788c8912b23e444a494591f225f24a1c8f912cd243e47c890e9127251c4494881928e220244dc97b113517f64cf85fc8833267c20c4941933e2a8a49fc99f12e9223e4cf888e8ed7262c3b5469792d21a5a2fec9570bf924f64ac85fc8b6325142d8493b928616c249cc93f0b6124de4a085b08ac324ec2b0491392721582488c93d0ac1225e49b85608833244420c48959226106209ec897027921d644a813c802321d4008487190e200428f9c64f0407074c10151f185da1dc40a2831f058944962ca85df2249470e0bd81bea1131ed484445458bc215126cbc5e91b2d46962cc91c2a13f141c84f51138fc646920dcc5eb0371439e0ef9112937f07544df48b583ba22d2868c64321a1426e0ef90e688d3076c2344d158cc63452493c5e7124d1c9e0ee872683f307640fc440987ce1022207c3e7081d1de629387789b93077484d41498a520522109c1db042508e60ee82388a9b148c2a645478a46151a2a5c5230a9511e61f5847888170f9c205440d87ce1032268c5e709a1109e1f4842684830774120423b83ba08ea11fc1dd047d08f60ee823c89a7179c26944cf8bce133a26ac5e709a9135e2f384d690a717a4429484b8bd2212a427c5e9109d36c60f98db0801f003c6e442c983be0b22162c1df05890b060ef82c08587077c161507d83be41f20dec5eb037906de2f581b6909b17a442648518bd221428bdc3b522f544de3dc9136a1d3077487450958bd642528f7c179033d47b60c383bd037f17ac0df51eb883a15fa8f4c3ef087d479e20d850908cd47962368486a3c711bc25a51e1a17e00ba0ddc5eb0375477e8b287caa3bb175c3ea87b123a1476e0b983188a8b148c3cd85449b2f1ef46cb50cd8f361e5486651d98d7e45828ebc5e7083615fa85fc5eb217d245648a843ca3ab144c04a819f0af6119a8e8c58d23a1474e3da87caa3a346043fd50c3a1860f6a8e7c4f90e89473648283da981330241ed51cb8fce1f9430e51c98a0a12ba8e3c5bb0b9a209a48bc997122d471636486bf0c39470e0bd8095033d427e388909ea3831f8c1e191a4a37f1ec43ef8391237b1f3c4c889ad935e26b441848d7931e235a8ddc6cd104136863ef83a30f6e20c2477cda111dd46e60bd85eb026606dc03f808b034e42ba890c74109821ab489051b18bd246c28dbc5eb0836142426851b58f6a1f3a8a8c59722a122e62f583c1117146ce05e848ca3631c344258579228d427e2f5909e8a67147c29951af882a11028d6c747235726544cb8982a2a31e7c8a845498a4617842a451a9812a144c09951a78af6067a498c953126124864d78920a15b077485651a58bd24692892c52322492f8e2918be2a34b2154387884ea347269c46d82e0930b261c4c251a18bc61b3440f519f8bc6207a2a2c3fd0a89447e29185e10f3e447a8cec8e31291454629185e122a1466e2f18824a333141c85e51978d9a178c41347998f3218728cac52322a146063e589a5a30226928c9d1750f9546460b1815d005d463e3398440a31b1784413518b88de173a8c4c5cb096d461e3878866a30b09ac73851838f2a18728c0c9a7132545fe3ec878722fb0dac3fd517b8f7e456e2f4885722b545e628f87850a6945de237851ca2eb429c4c95173811601fc01751718f161f2a8b7c7b11b4945b618b916b86be23948b4c9a711dd238e4d788e2a2cf) (ReplayFast.packedGroup 6 0x108c268414f8f6a174c28f8011067a2a1c5a983a31b421f7c4d989ad1272239c48984d90f9e0c64335843103f62d5c04b8463026a08a43228051220203540fc40f181e2215c1f18379164103c61dd806183862c1a008c06105de03c42c6833700221e2c2e981530a6a36dc4d4814f16ee45fc5b3414f8ba614d485389932111004603082ef01e216340088337029d0556313907b095a08020a7c78b0ba6054c29a90a7132624cc84492db0f5a456c5bc40f185de01841a1858d066e0554078885715a6053c56840f18ba603c20aac01102aa0d0c1f183791595055617785d300c20d0c2c6833701e32b4c568841915c500461c482ef00c21e2c1a1858d066e05c400880f115a6053e6a3878b0f9626446fa8da115c903c66a38af115da1f7c8ef4011866e01841a1858d05de05c42e983bb07720042077c6110f4d03b604b92f480231e2c28f8ad3159227244e68ad1159a4bfc45181770f6a239447488e301de03c407690a71222264429a85310f9a05540a7842d0c9a00420b8c3890ba61e2c0a981c30a6a24a447188e1077605c45849153161523863c58153126623845bc49338f624b6a470c78b02a61ed496d42ef8686018419b82ef16e22b740b981c3162a0eec5c192bf178d0bbe19b806105de0d0c5b88add02e623845e3885707c60de459748e1a57e2e0a37ac04f25c90bbe5e280610b1a0cdc17744198f6a4b02177c5d716e21ed49608b8280c32f0c6998343067a0cdc9898ae111c22f3c5ba8b8703862c6415a85d30b060724030909505823b341cf83a316962f44983857d22b5018615a8173142a147c1c483b707762d2c5e887b70fbe0c5c47288e911ce429c1778911136614cc4ac883700c200dc21780770dea1bdc20c887a91c30d0c570833716ea4c4c2c1878d248624cc47082e5170d4a3694683f2a3eb069c8fa532983460dac3ec916a91470e840bb92ff034623a445181b2a64f1f2c4d287fea64b178c991c6d910494c8633b8077263f22044b2531d8a26484298dc04501b54c6626e931788da131298ac6cf10494c4e5e1815315c148160c29204a2d70ad41d0916b25fd4c461668ecca5771ed495d530fa0de064c1138dfa82e305cc0b88b08a61b1ed43d88b78a5074a0c3e7530b8b7616e41dd924726130eec4265307876e06f2982c70f0eb94c0e3ec86b50ff94bfe0bb92fea60311e42e7492f8bb20fbc49752ff8742454a97ec5d725814bee3da92c6a5f31fac4294f31a0ca3ffc16a8f30a5ef301c44352f58d0a144c23152c18f0e4b02979c6cf04bd4bc63f287a6a5df182c3d352ed80a6303e32181f897b34bb45ec83b1074e2f925eccbd90752303a976c3ab07460ebc5ed43ab87560e7c1d68bf0a5d71b3c12c52e980aa440222cd0a50bd9112622c84490afd196e32d86590afd4b9e2e98534a5cb4b7c412882125c71f9432187a6a55718d495552c983aa079a47ac1e511ea0dca8a0d2c925c645047f952e385a20b5479152c99e764b2481c529fa53e0652970c7b7135b26b42f652df8c7e094c0fc52dd8bd617a41e752db8ba6493296cc17322a54b5e1f78532a5ab1e1c969c7d523bf477c41852d192a217b2967c7cb259b317c2f64d478f621ed45784d3386860cf40b44d29821e0ac2664ccc91a8e333416a8d2899934b3469982db19914b3616882cd19bd42b612690aca597338c6a682cd1a6d4b26166900691d723ac4dc52c78b0e1e142ed924c91b336846fa88d8a58b23844ce42e586d60b92961d08922ca3682960d18122fd44fe6d083a302e60ad43db913ea57f1ed46d083a3056a44fe89f89b2a57b43dc46652bba3be368295cc79d10414ade43b86b8a56b1c3c428509d8d9a4272959c6e70eb926b64d6894882db178c36684ae82d305b400b8168a5631e143e552af8a2204ba905c58524154ab63768834a55718cc410423d8d4a0a3c11e52a98fbe0e9c41852a78ee21e9a952c0b304794a8e28184d2a5430fac2e7529f80e2118a94ec70d099d45f63c6917ca5370e9c91b5299a276212a94bc04f03f14a563d887ca912b19f4341861c8023225400852938c761a6430e517d8fb245f2948c7d50f621fdc3e3872d105d4a3e1da913b10994a3648788b2a5171c5c389861ca513449c88e881f02be4a1e31e840c8f9b1ed43e65285884e15fa497c531125e123a941c91113354a0631a909324ff182c3d1527d8fc617842cb9127219a212c2be91d9033e49ee113875ca4f311cc25b52778ede1e8a93ac6cd0d921032939c65b212549c620d84cea4df02140be819ea3b31b248ec526d88da23e2935c5690afa067a934c6cd0a221d92933c5cb096949960288641081d498e20a89a6a40f174c2c184ef07de481a930d241104d4276281909ca4bf131c0858744a4bb1c7426b525b8c8a440292cc925129d495e26e89a6a4ab1a6436f525387da1dec88e5251878206fa927c6cd0a1a12bc2e48826a49b464c29a524b80a21032924c4c122be20ba923c57d037d491624685ab0fed490e2ed81530f1a14d2920c5c9096d083610687c10cd148fe025809aa47b1efc1e08852a4671ec4919523b803e059291cd1cb0b9d48de3768832a46b157c3e552338dd620ba918c6c3245f11c4257522d8c3a11d438184cea457251c4b0520f8f621f544898911136626a44cd920ea4531f54913c7b1105d225e28f846708c6)))) (q (q (ReplayFast.packedGroup 6 0x4d762f785f50d714d6e051826304654d661db81baa6af1bdc4194a65882a138c2614a6394ca298c01753558ee20b12622cc451886138c6234c4189e613a427c8c40988b13742778c44a6a71a6436d47098e1210842675351880212ba91cc5e324714d3e22b86370096103a497c585125d4d362c584e30bd94d2e2c593498bae17b207ec62101f94a6e3ef929aa68f061c1d981bca68b13a43758551105e154c2ad85ed268749642604551936a26dc4928951098215442f653418b2e022c0af819ea67f162c27c89aca67b08ec12080b304bd4cee025863708ae103299cc69f0c7e091c36f5337848a013c0705335942219cc5004bd597aa2c6260dc7b118354cc64c2894ea62717842f19100a5eb10a434352e58c7a190441052cd8c860c043d352a5802e036a8bdc6a52549456e0a182c8a1fb163427992cea1a700a400d80e09f0f129428c4e0f807e010c01d8e0e9eef3ddc52c84f314a53dde27c84ef14cd3dbe7b78359068e3dfa7b7d00d069e3e1a0dcc1b910ae0f8a7a7c01901b13d1605990fc88231a942084e738bc21e6c869911c98070b547774c01a59a1f3a5ebc6a5047506e61bc8b2503720de41bb917b16460ad45904bd583862b82218cb75170e0ad45b041b9a2b645ec1bb88571a8e0de41b2856f0afa1f8c42785e9086208ac87486a5047e37240dc85cf0bc2206c5998bd717aa300460183a11ff52f5e5eb8b251646068c97f83a126251c56012816a88634cc48ad917b06ee215c6a383790fc6213c1a180110bc2207c2188f771ede39cc13887148863215c8bd87e3109e0ddc6a3915b266215f400885e1103e1e6c1a192f504c23d140ed8431037a007c00e856f0bd24b940d586a29e8b3d3c13282771e893d3e7cf82631e9d4bd642b87e3109e0de41bb915b266200442f0881f06861c52972c56926564cbc8b0802325e91c563cd85e10ad2278c58f871526564cbc8b0816525c94cce840895f01b14cc640e881910ae1f8c427869906ee456c2b48343002234cc88e863d265d2f5e5eb878b200d4cbe015802d22c14cb6026816aa657006400d9160a62723948b4835aa61f4bdc83d530b88be089c23052f582ca00bc972c3e70a8d0f7e19e834307be2b3a96fc5e10d921e6c40f52c7909e21443de913aa57f181c20643df83920f7a907c5d50bd9477e1dd87b2a2cf175427985ec9acb175427785ec8faf02cc06d43df867a0f7c54347af83b60764114440780a615321efd167067a2c1c1ef801106860cf419b83bb212a477c2b5857d030a456c20387d7241e359400d808d0f5e23841148213086217fc93b912700aa4472470c05300ae151a3ebc3df07761f5a203c3df0776101c3ebc5bb0375101e1ef83bb22b642540088343067a483c6b287d70c6a101c88e47d78022006c1dd833d11c201343eb48e18776456c893854711c21e8c1ff88590c161a1a907c607003218640b287a3224d477e1ef83bb037935964f687b28863084c3de866310a50f7e19e833716a20cf45b081730b1e004419e87b516ca477c4d989b71272239c4a887cb0f9e1dec3358b5307460c640fd83df0bda175c2ea8b6316b244945ab867316be216c93443df8cd60cf44f689eb22ce2c1c26c920f0f660f7c09884d90cd6490c04b8b5709f210c421984ef16be244c6b28b5909561d92921c4d90265483e0468229009e04d28efc33d1b422d4a499c8251266208a8b3c343067a070c56751538b4a1302863c89b02b137ee3b88db78c761e8a699d11d1a66449a6a3c2c30eee1dd44264d3380aa0592610c5130d0a119a60fc2090cd130763ea8c1b8f9645944174be3a39649da578c66504252bb684a8aab037e25d4556c5cb02e12aae2bd818509a228f623b802e94771354269857b0b9606fa50ac59517c5273634e84789393165423349af8c121a1a3d7c3b7260e06ec3d7856b0b76257e02680510a8d256690281b692671f8c8ec89ae91c34c2c984915b0a8e449c3f484070f451f5e095808d0f6742540de81bb030a42ba3d7d095260e06140dd812b03520234017464da2c22142215c08d010200ba0c7c04f25bd03c63ec87fa80230cf400880f116c105464269167109d03c60788011067a2d8c0c785d302a21934008833d066e10ac4a68939218e2d42215c64d0392163c008833d0bda453426c84f309d210ac358cb5b21422d5a215caad242230820c7c011067a2d720a8c011067a2d74326858f067a03c43d28011066e174c0c7894b129a429c496893908561e1486387cb0a6214d43e88a3b147a30743d787b30f62054460f88590d620fbc2198c1b20ca14440e48aaa8d63189433b895f12c217f448487d707e61ac43fb442b81e2004419e8b62831f03c4008833d16c6004419e8b5f0f0a19342c785d3067a004419b818f0a62429c4c9908916a1063e3c2833d01e21e94699818f258e3bbc2af842a831f1e14326858f0ba617b419e80f10f4a00440a8818f032610ac9878dfb0c4a10cc10d82211eda3cec32781e90f9b19dc4a188b288571e1432681c90b1e174c2f6851f00220cf442c83ed09b22d9454380ed241e10ac5ab464d867a00441a18ace81e300441a1833d01e22b3a216c7df135910662e484ae85df15ac2bd8464829f143c23140f1867a00445b0833d01e200445ae40f180220cf419b8b5102e6163c008833d01e22d940e4814e82e3) (q (ReplayFast.packedGroup 6 0x18bc31588f3049a24ec1348232927733f46578d070956150c97448f3997a35ca1b8c22f057a07ac165825f18fa1bcc1b8872b2216233c603882d83c620b40f243718de60b2c2f4837103ca22c44558869119a324447988f787a22192479c5e70ed60a9c39b80ff190a146c28c849d085211ec641804307e50dc62f4862f191a0dc4648482d8c5e32343138c870c62320c01a803f1896330c638476b85521bce13a8c6e86e3202c42e434d86460f32187c063050e3062117c22f057a07ac1658c7b1a1e3444187825919ee32c445488d5097e0dc41a68d1c86e3179c2f490c506e112fe1a68d1d05260dc667388c119310d364df8c98861f08bc6888c7b057a0b2c1268d1b0c5607944548873061e098414682911932339c68e806318310d2e19983cc861f34442f485eb07960cc496e428598ee31bc03181fc845f08bc15e82cb18f6343c1268d1b0c56079445488af10e623dc142834b19ce09fc1a6830f1a160bb41b88d1e869b17a42f583a307420d3213fc26104fe07f21a5cd0f0596093468d862b03ca22a44398285116621dc0e885e70bd217ac1478d1d19320814479834b097e2ffc1d18be8897f179c2f483a9074230a21a5c4bf0362312468785e90bd60d2c5f6834d87164e021a5c34d068e0d2c34585eb074620b437986eb144217f435c86b70bba1fd43b5893a91e717a42f581b117e22f941cb833d17dd0a1605985e904821c9c30486111a3a0a146738c990512331400f820b059223cc6858347182933161998212850b194c142820104ff018c64c422f857a07ac16585e70bd231ec687825919ee0d2465888a911aa09fc68e822f0e4a1d2c692422f84c208bc0548c98996307442b985750aee15940f381e306aa344c01f8d1f09560ba46584cbd98ca32f46c08d5f1987150c9a74c9390c63422639c06304012f6605488c1046633cc461862b06df301c0f242bd83d631cc1b782bd17b23374628825906ea0dec9c485e91999314632b85e70bd21a643a4871e97b32f641308cc30bce1a4c62883d106ea09646628c9301524d9407f8cd0999f03fc1534c51998633146498c5101520b2c1bd9377021e4d9a628cc5104b133364318ce298a317a4671875510c92f662f485eb18a2331466c8ccd17b20f4c1e58cce99b30dec66ac5e910c2338a628c3d106ea2f6666185e7198a09645ec8cdd0d2609a46288c9301524d94668c11319aa12943ab851898a309a434980ff26ca02a46494c198ca608025ecc5e70bd21d24392496781524d9a15ec2bd03d617a42f58cc506660cf41e48ccf07ae2e6a15ec1eb057a0cf4199896711e717a42f58bd8857b07ac1b782bd067a23ca5f5c72b26a52aa6363861c91e707ac66d85e919c621841b9c6cf10c90af666c8cc30bd217ac3568373199a0dd4662873b057a0ccc1e442bd8bd6333c15e8397073a0e441998be4857b09842f582a91196235415e83a907460ccc5f3437386ca09621b7c1eb18e60b2c124824d199a336c6628c19155208dc1b783d9049a336c66c8621198a1cec1308249199a179c15488cf119a0adc88a894706e623cc66e875f0d16192c35c867708f610a428b80d10252314421c8cd1081a14b432087f519bd23ce130828f1926330403187998c9e08021b9ccdb199a338c39d82a9119a23cc2f4885d0fde0dca1b7c26103ba0b2c2f5938319820a3c146865d19ba333c649868b0e620f4c1548ce31196233449f88f30f321bec25e8cd50eb643641b783a9074608145f550d98bd21fbc42e4799855223344a385e90bde4d7486c847b0fde1fd466f863510ba1d6c66a847f19a20f9c028879922014e0e2f385e919264e0c66e86570e3e4e263a78ce2a7071cc43299382955333141268cdb15524e1466e8731043a33043298c932707179c031936101fe042c0898c5119aa117428d875b19c52aa6662824d19b617a466c873b2706324c9c38cdd04ea2aa407f82ab119a251c29687ef19c60cf44304aa999b233743258cc504ea336c34586210e76179c9c582ab1552233c46693890ebd4e2e085821b18a14e2615b89470cee1ae4214847b0a2d4e1e2f385e927114e0e1268cdb198a336439d8c9319823364662937f821e4d8a60cc1eb18e633141268cdb049233342f385e926fe4e0c649938719b2306466e93898d4a198c3944c198e76179c2f485eb0d1609d43258bdf18321be4074893f22194e1e6498cc50bd24e1466e8275169d4e162f385e90d4a195c3945383998233142f4833d0666259c1e9826b182d4dfe0f58c73198a093466d8249199a17a42f5937f270633741489384a70717a42f58261199a1a2c398938319820a349c2cccf07a64e0619e8bf6a6ff09846628cdb26fe4e0466e537f85224dfa9c0c68b0e624e0466093838ca61be44bc91150402018c6495381851a4dfe66781b119254df64a188bca6f702a41339365a6ca0a9a9b7c2cb06f64ddc08d936ea6f300ec0f153778bd21cac39888631b0a0954125825119223424671803b04d21a4c05181e310de08ca2afcb03062b070c5654313862a157c1895375806a41ea9b9d0e30d714dc6325936ca6df028c9b3536d8c4e1f349b5c03b20f54da622890f2a6cf1a4c13482ab26cb4af4119423d8cc60f9c0ee823d2396005405b80b92626173a9b1c06326c528b61558a2d01854d8e327936184da4d7e15591090401) (ReplayFast.packedGroup 6 0x22ac46681eb11aa07fc126836f04c201c422b9387270a08a2101c05f0405194621d867688af08bc00281d705960af401a81e3115623346a283d905621cac6c4833d079b17a4432436f8bd2048415382ab07a21cac1a588651b1107fe03881d104b2095c1b7865108ae07fc2f385e90bd6351467a805f03fa080418685f504620d246ab83c907a20a9c15480ff024a1cac1e644578bd217ac22b8d451952042c03282a7069e0d241e88d311aae0cac1e444578bce17a434c86630e3e1cac3a684568ca3179c2f48cf91a0a314468090cb19ca43141498cfb192e0f4c08582a683ff314411441d7800a08bc15e81eb0596075c12c825703fe0dbe13085e70bd20dbc8628651192e098c64a465184ce09b4672436f9a0a099c65441ff83fe34146a28c67195202a432880ff07b20a9c9b288cf0be20dba328cca9118233d42f385e90bd6087c6ba862703ca22a445588d5119a01941a783491a62355c19583c907a20aa4395873f079b3e1c6b641ff98a20f346808ca518a235042f385e9118233c4862829303fe354c465834911aa01921e6c5e70bd2189c0f288a911aa0f3462a8c5b189a23040328c53069243141498c5c879b189c0f288ab119a07fc3e6862703ca22ac4668651079a0aa23e6c5e7094a1d3409485188ca3189c0f288ab119a24ec15583cd8e7e33fc65188c119dd07fe34c85e70bd2198c38f872b0e9a0aa449d82aa83af001411782bd0596075c1268c8918a2321c31381e5115221cc0ff834d869a31dc1b8c28f270d0d36327820100c631ba0ffc5e70bd209848628c7704da31ba0ebc005045e0af40f582cb0bce097c0ff88ab119a075c130837118ce35f4654826d04e233d46ab834d1a521cac39d873d1aea35b422e81290a350d362f485eb07a20d321b8c0b306af098439341ff83ca312c3158d4283af075c07f82a705560f640ff41d78596179c0eb82a90e5607fc62588a910e60d2c6338d7d0e761cf46ba8d6d08ba146a1a5c72b0bce17a43528d150e3e192432b834b0e76329c6398cf2869733c46398ca483ff1cac2f385e91a86351439d86a50e3e195c6a041d78596179c2f485eb07a20f5c0eb83d91a86351469c862b0d4a4e1c39483cd03ca33a4324830d115221cc0ff41d787ae0f646a282911a71001616582bd045e0dc45108005049a075c3e6835711ae0aa41a5865107ae2fa462748d78e62235c6324c4f99d20a3469c4be9989e0f6408782a68ca32fa432884ad18950d5e07f835705561cc46324c4f994e3254398828d05520f4c64f46518dce17a42f581fb0ca60c3c0ff829d194e0c3439883c907a20aa21a5c2bd045e0dc41658a21000a09340eb87cd06960d5c46b865105520f645f44c4b83a2079c0f181e506aa00fc31388f38c5623ca5f4cd43193a18ac18784ad03c924ee1ec8c9d022634f21abc0ff02520d5c1554651845e0b2c15e83711442001412681d70f9a19441a5c5e90bd6316c632873105520f441e9834b18b9194615e822f06e20b2c5108005049a075c3e688d70552194415548d78bce1cac398873506ae146c22e8d728ca308bc0878c9d07a619423e6c0b305960984137827504e619446268ca7008a1cc4315868b0562079407f88b310ee436c35c41d7849a0b2c51081d704c209bc13a82730ca200d40f188b310ee179c65387310c561a2c15886b9195603fc624847b0a2e1464214875b0f9a3292328c5e90bd60f4464a834d193d075e12682cb1442075c1ab845798960aaa1abc7370e6235aa0ebc2cb006a078c4588881049a28840eb8429006a048415580770e62017465341d78bce02b406a851b0e5602be09082aa815b179c28b86510a29001616582bd045e0dc451081eb04b22fa400288a91162235449f88691102075c22b8631008602b41ab893b086a02bc25288d692772fa41f9847b11ae24ec625c10b18930494651493b855601dc39b800919fe246e349823291af179c28a88d70ca31cac07f82aa86af01c42f385730aca10a42308465094a1d5c28c80ff054e01dc02e83d9193902b622b80430c621ab4510835708521f3405643578ca20fcc48d873706ae1294057491b97d20aac07f88d709f602ba46bc5e7094a145a328cbe90bce11ec1ab82ab01fe145c27a80ae86af179c39587370a2a02be67f89bf194502b622b842907ea0fcc28f85d917d2235c34989bf046208cc05780ad0ca21cdc246891b11f20d5c64e4651855613d4246891b124223e43ef86fd0df2194426148d798aa089c68041d7800a0b2c02884ab0c7a103421488d70f9a075a002c2cb03c600140f241d797d218f402884ab081a075c34988a911aa08cc04e80db01fe0a9c155873712760f646a0493ba676113c63148d797d20b2c21487cd03ae1a4c01a88d710de078a0ebcd011276075a3e6c6270e6a192c3e681e491af10a45f482cb006a078c45888b31102250c46b862718531cd45ffc64b0ced2fa61348275192d235e46b8d011277113c67f8737024a0aaa46bc42900a208cc04e800900ee17ce07f80da88af33f44df8ca083af315422b8d00800b18bc31386310be617c430f82cb0062000c0028035007e24ec13482331186235c5f48d3b196e358c17b8d2d069e075a5f4c4ab081a2fa41748d79267631aa5f4cc4f08ae32ea510c1d1119e232c60388d503ce078c0f28003006a00fc30f85f10c4e))) (q (ReplayFast.packedGroup 6 0xa16147832e84ff0d441a940c7818e070c117c34115a9031e2f58b0c815f07345404005800a031c19980ae818f08bc19980c6845f34441ec8d38818f17ac06381ff873a0e5c1c88be4818f17a42f580c7184a0e3c5f640c78bd217ac1c5839517e1030e97b80be815f17a42f583c8815b222c05f4065875e0e8c5f7400585f200141bd837519a9001605682cb000a4de445588cd03c20dec1ba80bd04b6030c03280ae81870b2c9bc88b1111600ec67b81ff014602fa056c0ad059600149bc88a9111e21cc1ba80c3018e08bc6888c99013e017408081b101e509ce02f8c18845f17a42f583cb07920a34186827f19cd075e1d08c30818f179c2f485eb04c20f2c68883ab018e34743528729270e19241018ce6818f0a2464c40c3815a0b2c0029379115623341bd83750bce17a42f580c3022e031c13083cb0ca20984158845703ae355c9c293871aa633ac9b18c9e83af09d464f40c7915623344548873050a0aaa056c2cb000a4de445588cd115221cc0f0837b06ea02f40eb86ad045e096c06380ad013a027c139828502360aaa142c6ad0bd21cac9bb834b10c63622139c5e90bd609841e58727193e09cc65440c791562334063811b050a0aa462e826104e61c9c63342a991562334454887305564ddc1a58c66850b17a42f583cb0522098463393770555031e2f485eb046a313408d83cb050a3172056c005017a07840eb86ad06ea00ec16593791162222c12d822f115623341bd85e90bd60aa411a83cb018e11ec241848502360af41428d511a9e1144056428584e21f32056c5eb0bd20dd411a83cb015a09c41428d4e857b328c650845105090aa616593791162222c01d80c705964de445588cd08f6120c24282a91ab64cec0258d690e760af4214840d0c02090413082ab020a328a15ed37126da35b43278727051e33ba154c48508f60aa4214845d08a2357439d937126da35843278727051e33b2154c5e70bd217ac05685150a2e098439580ff07961c9c1588457193e09d46ab422f800a00ec16593791162222c0eb85e70ae615d42bb856518ae08bc063847b0906121468c8d1308a2145c07f80be850b16cc2b280150816103432082fb224d08be04f8c9883af001406181d701460b2c9bc88b1111600ec05f81ff820632620ebcd1b049633da061c2cb000a4de445588cd03c20dec1ba80bd00ca02bc12d811b115623344548873018635f40eb834b0555075e2f485eb04c20f2c9c38d5504d633ca061c5e90bd64ddc155826104e60f2c6aa40af8bd217ac125811b015e34149bb82ab04c209cc1e58cfa815f17a4057834d055502be2f385e90bd609841e590c519f609ac6724065859600149bc88ab119a22c444588a911aa00ec0f0837b06ea02f411580a304b6030c0328265015d019605e81e10456096c051937911562334458888b0076046c032937726cd019605185e70bd2355c34c806504c2098c8628cea8187001405e81e10456096c05182cb26f222ac46688b1111622a446a803b06f60dd42f485eb07960984057d36f04661a2408d80658bce17a415580c30e5611ec43186db0bfe1c7c6c44005859617a42f582bd000a0dd41bd80af03ae095412482a91152235403281ff045e340c6aa83cb194e23044df8cf3052635f20ffccf703fe3442117c255055222ac46688b310ee22a446a82490bd217ac1b7822f0d2208cc05482850e564ddc49d886314420f2a142c09d0c560aac35c80ff08f6036c0228c4c845f0e1c155810f192d019616582a911562334117828500ca235c1c3c5e9069b1cac649406585960aa445488d500ca329c1c382e719350aa60e881e703c6079401f86270c5e23ca032c34d00ca1a441ac82e71a5d0a1668d8cf70c561a4464c81e510de0d32117c36f097e33da0ebcc7b105a22a44558873119a08bc63c828519020aa437981d719110aa612582a919120d2c46b42a9a6ee0f5c3b542858bd217ac1e583c904c20a341868284845f31ec2b985750bd215dc2f58565045e2f6463f83cb04c20aa40e682aa97b3099446bc3d705510d3613e80a9046502be0578c7b015e0b2c15e803503c622a446a800506ea09541248d1b19ee07fc688834d097f09f464c434d859600d40f188a911aa0e1c1738d0a83ff17a42f584bf079502be16582bd006a078c45588cd115221cc002837b06ea17a42f581ff069a09541b788d7015e0f2c09082ab0e564ddc4318a219b1234246c282930d222f6465540af815e24ee2f4872b10c6356246bc2cb006a078c45588cd115223542f4812105561cac4318d091b0a0e1c1738d368f9b179c2f482ab0ca31cac9bb88630e4a36221b7c5e90bd609841e5836f04ca09c464b44578bd217ac1cd8399071a2fc21b7ccfb04ce327a1a6c5730aea17a42bb85eb0aca31e4090822f0556098413283cb18fd08be2f4872b10c632420ffc249049607fc64493770de602ba0ffc1d706960aac0858c6e83af17a42f58261270e0f2c63b826b1901001615e81eb0596179c2f4822f000a075c01a81e3115222cc455887311aa250c46681ff06de097c644869f18a2321c313834d04c21c94394872b0e9a19243288c8486df07ac15e822f000a075c165803503c622a443988d5115623340ff85e70bd209341b7826108ae042c6248ca90e4a1d4c6554457845e00140eb82cb057a00d40f188a910e6) (q (ReplayFast.packedGroup 6 0x4e1e88a8886a70b081411451b384b2095c35691b2a6e343cc9b8840ca7071aa423c5235927248d29c0c6730a414dde18f857e81cb0fa407253718c7a0962922c91d125a4912976d1cb25d9494e442887c8fa324e448b87d124a610f29b7c7bf077e214a9b6c7bf077e4ad29b3c7bf109524ae0a9892aa6cb1e143fd52f7a5ee00ba9b0c2070451350e3f188551a86337a8c3c84d230e214a99bc79b0daa209a981c7e310aa4c5297bc18304160204211806ea5db2094411879521214ba604b8466a5af181c30c87a2a5ab023496a527f8bfe49fa96ac25b0eb204d286cc2130842198c26b4ee98bfe4362772cec71dd21cec77252d18c1a185c3e18d048c1f181c3078686a53f18143068686a4b7196c3434c678c1a0fa430983eb18cd0c261228308a4a3161c926524f80ae496a90dc69f048147f69728408a3ef142409951ef80a635f28d6c7c10f7642428d3c0b90481464e20f886c891f07640ee82568917122c2cf848ea2cb1f7c8b2518190ae35a28bcc67320b945968b2921ca2d707ac12f5147889e451a899c58722f1448e31e869d0db534a62e786a31a51442e021863107ea43f643488b103a1436e34f86daa1b3182436d50cb8fea41aa862c6010c221e8a856cedd1b6d42a6476835e98ef1f5463b50a584a61b8282bc051220135b676e8d6ca0831efc4284c7798ee480a7fbc5650b9d3e1e3b88d309dbb180c30886da9b1311b426e86f70aa220d26c2c69f0475360626e920e9afb18fc0fc4d79816603726bac759026135ce3d892d49adb18ec3d04d6b8846135a6b4c7e31049358e38884d29ac3179c20d886c9abf0ed442c83e2925f1ab44974d5d87da14bc94f4d5b8b1a17543c58d389a5b34b44d1497792ee1bea6abc8ed06c135561d389ac9aa707d412f4d518d8218726a2c3a9243d350e8ec88249a830eec0dd4d3d8faa26b269dc63d25d134e627783ef215217b2698c6430f4534be26984d708361472696cdf5240534a638e84789a4b13bc4d640ef8c0203ba55fc4ef157d14d63c585349a3f0ee40dc4d1d89b24b4268dc98b033d2406150838d0dde0f6c3a289851201330e3c58cc2984b0e541c78c2497db07fc5f68bf09a270db43c387fa9a231bbc98b4d0fa35a1f3a359c5f9065d1abe35986af1279342e2c987ce9a1319ec340913a9a0f1ed43d88c269a0b0fa4292857e9a0713bc26e8b9e9a0307344de4cff8bd2148c2f087e3210133f60e389e099f7032c068802e99f3165c0ad91ee99ef071c4ee4cbd8b0e32f267ac1c7015d33ce6798fd90eae3f7a679c75b0eb23f4a678cff71dba0b5c8204cef88461452676c17d00dd33ae20f886e99d3159c8d34ce7883e01ba5f6c38f17d9339631b910099bf1f8c3878855109533762cc8cdb8132067a66cc58722e133564d8916906bd33465058a0d005d06be4f889ef005d01f63d88921035e169a03dc07b000201f23e4c7c90aa61f42666c9911bea321a662c83522be4c5a661c5d90b0e19cc1f78cbda3fa1f4265dc7b522664bfa65bc17d010e067a658c509243532be3d887df0dd649220d7c1af098532ae2ee83ef190532a61c8838b16f1329e0c38ca5877a06f2650c71d09a9169e6fa89350b4e487264fc5cb036d32762ec92d697db0e2c1c88bec983b1ec460e4c9b8bba4c0a64cc1a322d5325e2f1924e988b16348fb49158b0a2452032c39700c931066208c44932f1edc4cb4c95830206da290c593236904f6290813c90eb148443a4be98ba62fa21aec64106b9324e3ea8dee991b02cc99b41e7830e49420e8c1d103cd22fe01e88be99131dd4308860b0e461ddc429430986124bb22a2c5950a89321e3ef8391243928f626a84d3084628f2642d14d09f2253c4c2874690db148c4364c838f0a464c2984c8189c610542604c7f8f624604602498788da261a63ec7df268931ee1b4930298e70f9c1f4859518e524ae3c6892a98f3160c2ed8785125724ac29a4c77936224b43fb4c73812e1182627c50f189d31c61f386170c0a165c2a3911d02c21e8a62bc09918ad31be82b8fcb0e624162635c7b10859319e39084d698cb17344124c5586863152631c7b518bb175487e4c5b8a26313a62bc3e707d216642324c558386273a629c01b00520364070816d8a2205b2628d33d04b129b63df8a6c94c3140c0b64a5594c213742778a5494c329842718a5282db0f9c1f5816c923f247c4a74c4f87ce0fa404a859908c1312e2858c4a989b0f9c1f585e30d9a12da625c3eb07d24a7253bc6cf06f62082536c17f0afd297e5368a5f07de29da624c47709a130c69a986db0d36212a5f4c5830bd9263e283898e8fff1b9c335875c86bb150c207435b86ba16bc1ad46a18cae1a8430e47f98ff216843ff4be58bda2f6685288329443014431e9122937f1c2c382861c9277070c57c48f3816642b246bc1290ebd2306031936083a7074c865486f840e01ba431c5770aca067a416c01901c10ec601d83b08f9b22c444080748ed701dc379c8811161194644780f68c931d6c09945b38266036a2bac9cf097f070c4f044578076027c1d8c0c303d10dce4118373104d0eae5cd83a916f5075e0eb8bf6870f0ea4611436f915223544df43538d2208ca1a8cb17069b070c56f434b83862c6a17cc3b118610af634586b8855316fc2d99314800b0cf400240c788521452002c005018d) (ReplayFast.packedGroup 6 0x1aa62cc8cb68bf7069c64a432b8d52469a071c32b051a038c2fd8240a4bf13b492f527d90aa49f2944c52326650dc62f09288847b0dc411e4aab83022aaa96dc58725b54a3e3df928e98f7177463d54478ec612743ae544588e21aaaa21c6d10a1a12d2a20c41d08bd50fe38d84d6a87b0fac1f384b6a8771f543fe54399c06045c73f54378a52149c1624c378e3a4a72450c46f1ad51e263c488a1186d1e2627c87888a6b163429a4ca18a123282a1ac65f0f8550c633f9430a867013c9c7517f8bae45faa18c6790c3902ee23980baa5431494950542d8bae1ff2683c70d1a0d508e2758c32a72f10942bf4ab1a72e2ac427f8c36a823198439150cd8fc62154425870d0e0e17a42918597219a15fc0108426a7af19cc3a053bf896e12cc237851aa72f13ec27c8ab6a653175c60252cf8d9a143425752a38e1a219a94ec505250711bc269524d8db2209a8c5c78b23a514d62e98534a2bb31843fe45318ba614c28a5c46f277e135a87dc20719d937b623785030969341e23792a2997b179c8c54c3f8806151a60bd0270fea41824bbc46f0a0249c248fc78b272d225e237850325391f4648f848880cf4fa404980668b4f178c8ae406780ce50b444b94230b4e071c5ca84f917262da45aa85d30f164f6a033d42d112e169c99480670bc64fa40e3859719f225dc0af8c1713fa27e43e8850508de05c401780cd02591f462c88b69172a2e440bb87b50ce610543e89283129a16748a64c1789f22e524bbccf90b2e178c67490872256151c0b7877b07ce25dc4fc8c1727ae504260bc59116d22e545c887b50ce610549678a518b3a4a0a4bbc5970a8e0f9c26c84f9114229446249410927b13e462248a189f230fa44bc0670fbb144409947db8ce632122d7d4151361169ea16942300ce50ac28793e9012a169c0e385ae8f1313a461945af8b322d545b48b930f1605dc3da85870ba6493444b814b0cd632f22d3d3e900ce071c994942b189e27e491841b38ae205f48a5407d884215fa033c1c7171e169c03e8067038e356c5c9407d838e2e3ca1693e90b2e4ca42f08067038e13bc2ea85a7182e341c2c685ed129a24e44a48df511c622845cd8b6913f627dc1d78ded02ee474c41a83190b5e16ac3ee87db273e1e2432981b300fa24f41438976982f16342ea806709de17b49f481c7265250b44a687e31272165c2f084290b1a2da43da91d3229e1dec5ca88552511169e0e3942316a9019e60b942b038e2e3c0e3942d28464c742ea8d070b1a2e5427985ed129225344718df512722e6c5b48b5513f627dc0bb83af132e37b48e985a7063220d43ee87db0f12019c60c865321f550be3bd91d2a85b0cec9f44d898baa3622a15c1c71719305e60b9429838e2e3a60bd3e9182e0cec2ea858d2846071c5ca8b6916aa13cc2f6894911c64bfc5bd4c17a7d2071c99481ad0676305c5c654278fbe46f2a12c6eb1721508e1a093e8a8431f8c42a8df0a83f02f4095541d8db203541bd916aa83700640158164a3631f8c8d853f3812e4fca918c5e30a1e025c89283f90f2a118c33e923111295066893854d0b2a43caa0bc3ed23c950568b48360987f138c61f54138c7a4402a08c59724de151c201802ea81f18ac0f2540d89b204c2a05ccfb02550d7602a835ca813082c037508d89f216442f0908ca80f1ed48a7540596e20fbc5b65109855644240fe5403928a22f28e7c673239d50062a391ff224d01f62c8841500f94ffe1c7839d17154ff61b393b6a37b1ec48de53fb8bc6035436c93cea78f16640af93c6a7f3077c0ed832ea71b09fc18b4cbb8b0e1e2c65d4c178a26305c9c64c25873a30929fbc20b19cd328620d8ca0a7eb1e549e153f38a1e4eba8c6c79f2319468642a87e323414fc621e90c1a182453a994c1c726522e629f7c33b16d14ca69f4833b038e2da41a08b5526522dea9f6c6d104bd32f66748cbd08c14fae20a84db087d4fa60e181c715a94f9e67c802ea7cb1e1c8e948798dde21e29f1c04d02cd4f862c987b525054f7e426884b0e1e0f1260bc5790ad21a14974499f8a0a267a1d2c3a5182d4f760498134a7b71ed49d3428b8dde0a2a495c5db12554f6628783f909614e769ce85329957164465553d78a0a31229eac78521bd4f4e3df83bf230d4f462888130a79f11bc28284b4997b0fb465e52b18b0e4ac29e6c1eb15954f2e04b8134a793257c06d53c787fe262c4af88e100b14f1605e8130a4c7136c93153c3a2064dba899c5db2265053e1fc8095029d4f062728744a77f15b42e753bd81aa12ca9ddc3f90b2a03940418460a773164433984150a3e4a0a9dbd0c30f914ed62ed90dea767089c09a53b185420f6a9d7c0d5026949de3d285c90b7249dc200863b095d4d0e20a84e326854eb60e886f92757251445953a98bae4e9e2c692cea74b1c3c9b753a38f161f2243cc74510f2131a265c4cb0afd2a962a38aa5224d121e2ee87fd0b56121a9d0c5130ec948d62aa9234a73f19cc2c889390fa2156c8a7539d87da118a9cdc14b19b947ee26e91fa870f0ebc1c3539787de4e5a9ccc36707b54e5e2c385d90a614e5671793939b8a040474151eb8f8247aa9c8c5270f7615fa9c7c2451af1102631e8408a36321548d8538d8fc6215466f83c510994c9e3da9326a717177486f479d8f3a1e5c30e53898d5a343a6cbcd970d0d))))) (q (q (q (ReplayFast.packedGroup 6 0x4c741d38b24a9f30e8c5925399964a4e649a38b22a7334e641a18acaa9d713e45f45399a9d60f7a66accd5072e0e6c98ecb23194e2c7a66ad31d166a33546538b1f164a0a8494d89b9120a072c565833527322c8266ad4d916462c946d089b712a226cc49c87b702f606dc0d08cd5164245445998b2f229e2fa459484d9242133563ef836719a94c7698e8b3516622cdc366851129f22ccc2c694ff1596535c983885b164a1d9458f866b1fe1540619d83c6a9ff278c4f294fd8a2246e2a7dc341159553e60c3817b16462b2ca7c913f164953e65908b3329f2216ca6b54f98b1e1edca7c877b0f9626446fa8da1164953e6366882106ee535a98ed31d166553ae3db94eb1b414c7698e8b23166e2cac2c68ca7030e1ec42ea8b1f164a1f7c1d3948d135a2cb42778b2929ef06dc2e591b6a63b2cc459b8b25165617542c687b50fbe0e8c4d684ef263a2ca2692c5d51a4953d64da892524c553ce33991bca9e31c947f154ef8b9612baa76c3c1030e06fc2e693d2a9d723ac84754e9a49e08a2847c173211d539e0b0854aa5b71e2c3da92daa83f0f0c89153278b0e1e1499353eb89b64fac038941ea9cb23846075451a1fe5142a71c45d0a3942762f1909ca2db05dc8b642f78ee20bda6abc22b1aad438e87181d0a9c31ee41614d11806e3442a6fc7010d554a3e1da90410e0e4a3aa6ec50f0969536e7a38e7904f23dc2a6cc1cb1595535e0e58b26a2db0ad40d1836b22d953562e69246a613066c0cb857ea57306f40dd857d0b9a4c22950c029005a06ac950511f8f3e178488f854d28324a1c95c830aa9a7141c93854d182a614d286ec38b21b924ce2f087e312651b7631987490db9533e17382c2a1af09e403190d7299b03cc44988baa997127c8a3537d8c6e492a4a0c64f0cee4df486b41d583aa02a402e8940a993165c88e51f380be47caa63c04b250d531654387871535530e214809aa97752ec2c2440780ae101a98ac85b06f24c52a60c1e70b9a48f2a5fd2050afd507ea0f90a289cf024c09544c7882a139c26354bd8fbe20ca90ec7df25c147368e6895494cb163427194bd14ca24844928949136a17b42d0921ca97b16343d885ab0b3e26b2969c7850f624b4aa5dc9291242498aa5cc7b312be262c09554b78bc2173aa5ac5e3229545de8bb84d6a967026411454b182f642fca3f91729b130e6c6c4548d8baa1374a4653bb87f6172c2dd850f142a4f6490c8141266603349dd919087f7172c2dd850f07f6034c2584837874e1bdc3ef8836a4c3178c36c92609a23189468854878ca61a4c13d9486920f21cc46a90d70bea241aa57c7b1106952b631986daa957177c1fc84aea9530f0c42985c90b9a135c2bd81bea2df176c3c2916ea4a31e2c92854a78162036aa52c64f0d223c2a91ac5270bf148260bd81b690f303ac43c45558fb21e1c1b682b50f6a48d42d18d132582268c2aa9208a46b1ed41af916d246a23c2a51c8430531528608481031b2129b62f48a6ca93f076c0ee8298a93b367408a8dfea82315fc3519410a93705fc0bd83c4836705e40d94d298bd220ec694549989fa19cc7e550cba19641ba95cc01705911b2636492b8895b1c0c9384203806a080c256907aa92f18ac9b5549584de1beaa49c9211bea269c2ad882ea923011c0b54c6198c2483aa47c7df0746335615a8cd51b4148de3ea9236a91b1bdc236855126ad522e45c944b8b9a079aa13c98b280144be06780d7005d415e0c381be9fe30e9ca134f1189ba483ca2589489e1744bc4834ed988fe10d41f94ed18c6e415a765c6d109653ade87181e89d5f3abc0e381c515193abe67a8b0c9d5b3ab47f88ecb05b60b347684ead9d5a3abc79082d71e153abe16782dd1e213ab67568eaf05a23ada765cff11d960b5476c4ff185be0b641698ff09dc7010c01f8ee2857b1cc415e54898eda1dd418550c785be18b40f4852f218e22baa32c03728ca01da463c8bd118e521e10080090465021e2cc80e5005e021c2305485877606e2a41c50b237152064a48df5253551fe0d381b6a78f05f40db5219812a16642ef83f9142a143c9e3846102b603940669218a8fb0f741a2547b86360b02a3cd47928f63ae41678f12a8f70b641668ed2a8f33c8c76d82d31fe541f66ef8439203d0bde17b907ca8ef18d43d1547588ea135aa39c7350e7641caa38c2c121ce05140cf546f828206aaa36c5d30baa2eb2a35c4f309d22eaaa34c5d51801519e3da8ceaa8cb1bcc0e8546384b2209c3f382409803163460054618f0e1ed49d4545f8f0e4ea262fc58d0ce6453462f87c6a8bb26ac4a88be8a8b726a449c92b0a8b314a4291816aa8af515c7ec87331fa1515e39b873520b9346e2cb815f1a3551563b882c2a8a7034c09a52df8fc6215445c51838bc24b7c8c1881ea3770174019810100ed4656310864f08761ce433b49098c4a074c1f98909116d3ace2cb91949c331e7c1bb91ba9c1f1a9c11f4e0b80c609b410040419c1e3acc70580411c313ace01c803d1d6551463329284a89f1a9c11d544d937e1d72a25c5d524d951262f087e3103d4cce0a08164a55b0e6c95652fd87be0d12973c7bf10a5469e2bd81b6a24705ec0de4d1188720fca675c58d25f932de0088344984b022467544df89be34425f6cc2517d932762c192e68a63160c2984c95892e448a2c2c5851939) (q (ReplayFast.packedGroup 6 0x99c054835285e70bcc638c1472135316e16386a298a7072454d4c4f85a60b5c79d4c3f8bbe30fa601cc031d71313626e8ac4983b077400a80290f6529c684a85f894db1edc99f4a678c564dd2531c121022a38b252fc29d0471296608782a7119e301c88a907b0bde382a52bc3dd2129294e16f8fe4884f10a42134a47a7d22c340e58ac8846309a4349834f046129161cd923694871c74a544a3382964692512c0671d5d28263c28c1c926b1ed40b9893481b303644fa49ed8ba61e2c9d349c1873645ba2add0bb22cd154e26e85d50aa6156c2f69259134d20be038866b235d15462ea846d0aa2524c41789490aa617b21d9c5d508da1f549a2416d838e27f206cca17141203640b68a110766286c274858d0bae17b44a5892d22fe0cf44f643b389d2163451989490bda2fa42e8859f18aa283451289e1143e17ac6578415140227042ca817b037a0ecc9684a339bea28a450f8a31a90a31544f04a258bd22892514c7df24652896a4292a0938316542bac5e107ce006c01685472a6244720b6ca2501b20f9c00d83eb0c2e00b40148023139e05b42e885d50ba6175c5198a0519a2286c4de8c4d259e216c6298a01013638641bc80730bf205944f68ddf1b9e0b3c6d4416d944a273c06c8a0902da07244de44bf8f6228a20b6c9cf003600b4014802302da1eb43da87b1035e287c1da8859109a17340f384be82db273c5188a0102da27a42ba85130b1a0f9c00d802d07d200a401189c1194e4c1c51b81af0ad6287c1d1845f147f19ac8de416d939e0f9c5188a010a2616341f48575146e287c5148ff1074e13743358a0508be05b42ca8a1b25a6283251bc859146b0eec95c4a319462287c9a6894b125a070c4f09485143645fc1ef4a3189c610542c6801b005a00a401187df038628c44d689e113d20e8c65381ae946717542eb952c94631ec43ef8a290dee167c9244a298b1a1f7c6aa4a25868603624ebc3bb238527063ef87d9143e521450d4191a8b64f5206cc0d913fa06444e049c589ba540a0c8c19118b634024e0ca1701b227f4504801b005a00a401187c5142213a44e081af138a0cec4e749c5839627f24e0c1910f6a0f9c1f48599012a313c2328a050cd651a23e2cd0113f918362cc8a6c887f07344e240d9942e27f479e8a3101b217841f3843f0b2e45442a3911d02961dec30693350f91183600d802d0052008c4c889931bea236c6438a1f13da549c84581ae887f27f40c8c1cb139d036679e80d91eee145450b858d253e28241f3860d14b229c453384150a3e2fa42e9920707de34e46ad8949129a41243e28a3f122e24d421f81910682275a306cf3d01b23ddc28a89fd1462285c2c6929f141218343f189c10dce1bbc50083e70ce64124512916707de253451b893926de501c5234a25803600b4014802314c628d45f4936f129a291449c9406938328a47bb85150b1a4a7c50489c10ce64164421883f207a0e3c1c58a23144a28cc5224a23a2ce496493149c194523ddc28a8a0914ae294c5f485d308da252449092570ab6300452b8be9129e26144a5891d0ba6270439d8fcf108620fc7de838f0716288c5218a339a0a0cec2cd49c1891a1d0c05e82a502622702514cf770a2a4a7c504905d0ce6295c5298be90ba611b44a5891d1fa20a9439d89c1278a1232306cf770a2a28241f386130c1a1c7c432906320961bac52f40d9941a28044fe8f3d1462285c2c68a090ba6138c2f68949129e261452a80d9142237d46438a0909c6178c1f383eb0ce628a425b80d513c928a630980290d5a1b646428741047e0a843738a292a5228ca06cc5e307ce006c1f580290a36036252accfd13f928c650b8a1b141227f479e886714622954274858d003600b401480230bae17b44a5892d21be296e3c28cd094ab296453c8a7b14e2138c5f48785276a252a518ca0907ce28c452c8a7914f6138c3ec85d72696252c49690df1a261dec51f94e70396275a518ca0907ce0fac52a8a5b14fa13a49a587d906d2175c4a5892d18f61ff453486ad1462177ca1e84af01aa146a52ad29f18e2177c99a8a550a2a4172638c1cb18e2273a9f0c17327c154c63cf8164aa5f1cec1ed552b872245ba79eca012a5628244fe8a1719fa162c6c089491bea321c50f892124c61b9c4a68939129624b400d8613005a00a43068023298206bc8e9952f143647041208f3d13d154be3bd83e7003600b4014802322fe1e140e589ed19a2539c4e749d983962762a95c9fd2a563402a96ca0502da286aa95c3e7140a3b2c4f2552987860a6a765c51101aa3b2aa93c52507d2165c5364f3d8426136c236841524c63cf426155258a1a1b44a554f3d850e09d41408f3ca5431f8c95040d9896212bc36c80d8a4bf13b42c88673082a497a07ec78101f9548e1e09521830e06f2a8fc5831a713e9e7db834f1f4d54762a78936903f173440f551987225462a8dc1cd152954663ef86eb10654ed649693b4aa2f165c2a354e78b2e539a682c5eb030e3412a8ac5c50b7e15faa89c0d318cb023c09a46ff8b76319237ec6fd0bea1bfaa88c5e1223935463658d50aa1f1efc432545d893e036a8bec5d728ba45f2a86c1611429497e92f91aeaa1736fca84c10f1b3d541e5a08b4307de2d1aa82c2cb07bd540e3bd93a6a9ff1b443b053998bc632f266acb3719aa2c9c9cc94f9263b) (ReplayFast.packedGroup 6 0x13cc56f515d95be44c656686ef15b544b65c781cb15b13e9e2f485e70e493cf62f184b49bd3072c59f4d5f904a178c06d4d318216099c65792bd055534ae6998168993323844af825e98c317242dc93508c9b1fa43f591030c990d6680983591fe5275e0ed81dd052d262e009923a86b30d647c2492ba82a2392488c199025523762798c61193520ee18683448f470054912417782f64f1c8f0406180c21e8c0bb87fb86862b4a0bbc7a3068620ec0bb87fb00c2228e568946715c120ee19b87a2907345742f647fb87be1e8e41d85cd02ee2dec5aa8b9728ce2da40f383b9944a2c321c2c1c915110d8e0e18b0885df0ad46f442e583922a2a140c153172501860c68177107617340308b9716f62d54a338b6903ce291a030c28100c2512c140818d25f90a06140858f031a05dc3f487e30b9a17242dc82e50392070c1c283b907760d8c0df909524fe1e8c69886410c6a18ec2b5857d030a2a940b2895f131612dc17787fb10b24ad410982288ff71e1c3fd8b67170a318c5bf47fba8ce45fc5b98b6d16d626a4279939e87732c24a338b0a870b05dc3c385d70fd61f8c2e685c903ce27844ee8b0b150245fc4d589a912a224e42f687c909b219ac1c28b170ce6459c5878f3d16210e163f18859251e357c3b286cb07090b9617285cd03ce0ed60c68bd485cb05dc5c3836b0502175c3f487e30b9a1f4c2dc8b7503862c641dd83b50ef606fc2b58aa502960b9446e89a90ff50ed60c683638b9a16e40df90950ad634ca140c18d196e173414081c303ce2c1a140c1770b9a0a040e195448503163c2e687d306d624ac0e181e7162905de3f1817715c60a042e681c303762c6a140c7e302ee2b8c41d8b9907760d2a0bbc7e3171220ec5cc912d0fd217343e989d7163605dc1c483b5108e0ee41618b77169a2f3c15a81a311464bfc64c88e506ca45a41b1828104ce3e9a0bbc83b0fc62e640bb85cd13ae2c6c89687d306722f3c5c48b7719320d941f141778fc6173441d8b9913ae2c6c89687e90b8a16e42f48839179e163419c8bcf17120b0c5bb817707420ad465d87b525fe34ac5e288e90b2e550c0cb91311221447631b86352239484e09f95149e7b3cf4a55912501aa484a896c7e316c520ee41d912d0b9a482441e512da25a17340f3883b107b071c583406b8cca01aa41dc83b06da1f8c1e883810b9a552c0f395390f0e0d142e687e90fc616e48e1883d20721e943d18d310a56550c32086351e46066480f902f20fa442aa9cc7e307a20e0441d953f2a961fa42e681e705860db42189538aa97551c41d83d1038e291c58c94672a930cec5845547838e2c2aaa0d173033d54fe2e6953f03ce55041e88a46aa83071caa0554583ce2c2aaa1c597154955062e6953f03ce20ec1b683d107ae55043c38b18aa831f8c1c08fb90fc60e043f485b90f4a1e8c69886410c6a14ac2cb8aa503323ecc6df8f011f5e10e4885553f871220ec1b687e307a20e043f485cd058654fcaa090dd225a470c5845541aa8254fc585554187120f442e681bf02f60d12a9fc395071e2d9aa9ecf47050e3eda742c2871d0920ee3f1953707a20e043f48b8910760b0c5bb838b056a54e67f3883d1fe5415e47688fa90771f8c82b95370fc62e245a6838d07a20e04a9c883b107a404474682751f5954ee0e68a9aaa73404c19188471ebe40dc1438e98a0af1f8c2e683bf06762b8c0e09057163554de1b38b88aa6b0da45a952358a5248d275bc62b1d6e1ae2a99c341148d54c62e38571064606dc1e2552d8d0a2cc2a93c1170191547e0088b26aa2709d415555039116046c06454df8e621a2c24286b8875f2c8c59b83af1605533e1368aa6a953007439354938e9a4d4aa48c33305914a4e33182930425149629385252525444601c9110923709a448d490f921e2234064497190d225c44b2935d0ced51de39590a4a8d3143c097545b8a4615b42b1846508ce127c92753f78c9e382a9f6c04b28254f6615893c5839601ea9dac26f04e54e0e291852905f65242950c2fb2541242621c8908a68b149c29187a6a66b072c03a52d18d321c8a967c09701bd4ae602e810b00ed4a86026945894b309b452c4ff78ac63fda946c5df09694926a0186faa46f22ec44980f68e4317fc3008720988713ec27f8c42a46715e442484cea45748ac723904b0906414a915d22b20c21204729522b88fe12147265229878a4d9c1e546f3a77e147203cc03503c61bcc03c42038ca6080a905c429250d0466019811900ed17de3dd85f6a35f072c0e68a7ea18f10cc68044598bae163422c92288a5b1884325852d245619da01fc03f218d242601b89089907176c6414d0180863402531c12314c5462e2879512a2bf1faca6f50fb810a43ea76cc6291db1452e2ea951e87ef18c41fb46dd8d321b72256c31b299d11d623a84aca10b1db4a3b4f7790aa42120c4c1891eed319e63380d89abb02e49c14c4b98960362530ca6101b116262c48d5c9907161c64143718b2e0dc286fc5e7229542ee2ec920aa11703549f650598b0e462a81ec5e3259d308604b8c209eef02249fb4f3d8bbe4f621c3c39d070d0c16182805302c90fde02183f69c33457c2634d558e8a4cc45f4406ba5ba084c03590fe9a7305ec9a087b29a0b0f740de4d018c624a340e849c980a2288425589c9250d33f6315907a995f))) (q (ReplayFast.packedGroup 6 0x43f48c5918103ce2cba946ca9524f607345c951c5a4f647126bec4e91afa2e8293dc339268e555a87ed18b17822f1c87e8b710f6e36844d9893900222e4c0e68a95178649a68a78ba127e62cba87ed0fd06762b728f7c011172547165c991a783962b728c5c0111726546c8a28b2ea1fb00446c2433f96e22f0ca33833ea0af415c1af41e78db21f8c91e83c102f61efc9fc85e301aa42fca0f943d03ce1c9c3d985cb21f946060f385cd10ce22e287ec4b707f643f27fecc4b1ff9451606a93d0a273035c0fa92f289873c2c261511f8a2203549ee50fda1de096a874c5110da23b2c9a78764a133178c1bc86d92301400e0e38b14867f0cfc5ae4ffd8a221ecc04594529aa7035c6a94fa981aa1b5c12d4f8389ae03627a2c50f012a4eba707c6c7046e09726e7d18b0f65372624f825e9b0b072c5c94d7da1422eda692c70f0786213a682c0952519303e87e83f68beb17d41194be193e628641b489f8954b1f0c5aa497d83be0764756482d86da54da3e1d53516c50a061408ad48d7f142c5f089530e1a303c11f850b12fa1afc0c387c28d7f142c11f897d12a61c443868c0f105a06dc2e581652aaa159c0db85bb037a186435f83c700622a9400846bf83ba07649a386be981f05ec4a981bd06861c4438695008d7f077c4f192eb10c21afa416c23f0a1628ac416897d17c304cc022813094bf08fc215813294571c344a9482d8a1604c44168a2b0af6061c0bd95550b9651f40dd4a578396272a515c1b7037a172c1be8389236e03545098a1d13e6280c4ff87b10b1a1f7c692482d847e142c0998131008a25f44a9870d1059254e28584d312a6172c8d3497d805e2aac4accc9f02e120b6416817b1a0920b69a3850b026204cc02287c3804227ac0d789cb143a44fc4f946bf83b251e44f543cf8f6a30020dac5970332509a0c5c76d0f8502e616f8fa880630d0c018837901724bac42d86cf1042190c0ec825d01a2032c37f833707c6559c00882232ac61d744df823f12b20f3a018c0b9066e216c1e8872b01fe1fbc0c58377036a55b4416855f12fa3de47898fab0562233c4668c07128e1afc964937520f642647fe8dcf0062400c04b92748d7f18ac3179003200e1b3435f8be092fb295c160482d964a0ad459141b5aad2062c1bb90b710b64a5ca25863924d244e4416418b90b6062c0da804f067a35f460788208aeb09b415793f68477272423141f980be193c99041b590b60cdc11d80112ac60cf41ef818b24d244e4a3c955b0589062e11d833710b607e452f80112ac6456c19e83df14561e8c8a0879b0a7615d40c5880717c636143ae813f0cc610ac114418b90b607e452f833704760044ab1915b07be4b2c8a0853b0aea1e6c19e87a3145617842919269104a1afc4be91c508f24c042e78013002e02341148665031606d41f14d85900e2f8c3ae86610cbe545252fc85b03f20cdc11d92691b0a00446e4956314bd3726ab1911e9b0b07e419b885b00222084ab1879f14bf0b0ca3c92fc83f3297c321833d03f201240954cb78ace15a43344bd79f0609d473a4a5f94be0cf485b4a5f90b6208441682ff23dd20b6aa18010847f0facab0423b844608fc11d93b28df7224c46845a78bde17c437d423f847e1b3411d86bf0e92104442d92ab002219ecab1882d0c3910461f483eb099e036211fc23b066e216c4108011067a0f7c2f09563104a0b0c2e494790a8612bc89c423b8eae144426c833710b620843bd823f159502e619e8337196e1784aaf885b0476361420885a7052202e493d812a8b4f216c11d83e2882302cc4568e0f104908ee1ee83772abe43a42f085a710b608ec40c88090f2a1e6c2088bd70a261d74ab5821d14bd08ee42d85e12abe45146e4823b26b2157a2d3c85b0a221b3487487611e8a169aa0dd5630c3908fe2c78b231656483c4a6893921122cca05cd55f0d9a1afc456823f017204c42898011067a1784a0d88072ad555b61bb8b2088231d84208813097af07744df8bd6aad7005405b87a31fee5002aafc85b06f20f8c367882103ba00442f0879b262a17243f3956b05225584aaf875caad731441229569844204aaab3c85b06f2312c4998010a89f07744df87269b0b3614a278824aacb1d8432b8764aac717843f28795104555861f4955501b1506e3d18025002a178469995430b2a4a1a515c1df1456506ca3c49bf8e2203644df482d804e20b24bec50b12f9557e33d91caaabb172438491caaab7009400b80e0aab309b479f54b78a4652da15fc6190f760afc017555795ba070c58a42bf857e1de2359c60b0f821acaaaac50b09a1554e00f801302d5554638a946eaa9f13c41f7848a847308e4aa6c0b7036d552e2c685ecaa8b11bc38455438bc2153238ac0150e2954fe0238164aa734ccc2e7544b8c864a5aa1cc125021650e2910c5ff24414c063d19333260150563f4876d10a54a9601292a4a64717342dd9322a6a3160c90e50f98c1643e2926c5e324994cbe2c691d2a6571b642f193bea51b16648f3412d8da23b2c06a851121160974877832b2519034e2e585bb01a61414258804b02594b863c2914aa39311bc8e450b189e642c295ec85514ed4ad61cb92e0a51f05ec0cf523b8ce613f43a25175a6564cbc0b54cd996c20d9c5c345378f1633648ba8536a44b18a401e83f28ccf01d43338272a3c3) (q (ReplayFast.packedGroup 6 0x3eec08b803d1e460744a3288b1001202b291bc09f27ee018c91b55bb83a23c8aadcce3f007a3eec79181d12b2b22c444590e11d31537e39590330c523eec01e8e99020a4384446887729be40dc3a8902f042e5652adbce3f00663eec08b930f9e4618c498780c8ab6b409c01981170c521214064888711062234485888f10ee3444a6f902f206e1d4428a84bb1d32017404f80f72b6709b4ad8c21d1ebd2afe004811892cb10e43128c2912ca22048dd8e98957b2af42798abe957b2b0c27c8abcab5f18f492555ad887610d4817937d203d512e36d94ad289556ae241873d175d56a61338f84ab4f02f4819825f090a568aad2c09f020202faaccd599205d568e879901eab433a644838f5eab3f2694689559d8852145aacdd16f152956669fb8f5eab2f21cc8865595a6c63d7aac9c6ad287552a6a549292a84b50945cd5591ab2232a45c5839716cd56465bd8b9b07462da2923c5bb0b720f0c923558f81d62e42ac5d58f2b162cf41c58b3aab1f2dec59f839f16d15606ac0958f071a0e6c5c5558f967a0e445a7558da0fa40baac5c38d07262d9aac4d589167e0a94542558985460a845465247a48e2132ac3d5830dd61bb45a2558580ce2e5a074c1131d31039e07380e91689560e5e68b4f0dde2efa9ffc2671d311e4e34f832b0f260902163c2c70b9d0eae9ff83aaab032cfc5bd83a7173553965cb878523dd4f262ee943aa2530cac89450b78d4e1fb2617cc2f00ce2fba6f9c597216e5394a644a25835a28926d8c5232791003e6d88df305aa003aabfc13f1a6553d61d394f4a45b558c1618ff2998b141c9168d6089c31bdc27080eb198955862b39126a4cb1ed40b99264a81310aca049560a7eb1e6c9fa557d841608a29d2c1eb045149961c98316a13b01849d24fed901e202c7f787311fd937b67d582d31e1125de2f186cd213a25dc6f69265104d319e11f8c6684030804a0186f8a7cf4d049f34f4f804e3d3a944c0df0bbe4a228c9d1a502b60392173c2e723e933be291919319de15faabdcfab1ea2098c7bc52cba5962642116c7e1045a0d829d7c5110d9a1d7a224c4490d0d4abe06a92ae925f1dec49750e9a1d24eba861d0c323a520e6276867310714ab615092ad07363022a4ac46f00fa48e22a8c4dd0aa114b6396852ca8bb0144a2e41918bb606428b6c3a122d94bbe3299494947b104451e51b9937e46e2416c5ff25dd1f0e41687c2a7ab176c9ea52d38b0e4b4a4dfc3e9137d0bc617890e6a44b00d48fc4f87890a489217ac2f51f0d3b6601b8ed8aaf3189c9b54c3f8b2e30faa65c051299511d62838474aaef1c1c380870d01b21872993c5db264d45b63ec916c836715dc0d949358b2624d2511c58b1445435e05490d6a96b179ca5a525182a649422aac38b0aa90bf617e8eb2a79342049e44307942a0c1c892522d8af21eec9165575820a368a985c3f926154f7e3dc93deaae70f0c0a8557184be095c3608240a9734a5ca5c526da23a1a1a2acc55924d932960bf8ca4a9571b342868087295555be8fa9540aadb165c0b08eb32a820bb48fa407d8bce1f0403e556b92be238412d408788e628541fc850d02b6021a90bc46d242d55060bd90bf2a8126fe3028617137d559e89d8852926721544994f8387d23e0a326c17b210d0546326815090630dec848918c8ab31564418556199f604baaafc0d90a16104290bc4db242d30fe0af8c3eaabb177ca228aa929c94f0637793c0aab744dc8814c4998921afaa7ac6f729ea4d5a6c4c6f70aa63622aabc4d101b1454e35a9152a52f076c0ee829488d305ec94b40ed81263084076868508d15556a3f86be86e716ec2e68372aa9b1b9c4a949bf937e3e0e1f58f82aa7b16d42e184b6aa6f06840db5535912603caa74c17b217e06dc0d3917302554b2e47188ed2595514e34293a0a3331c348cc4aa98dae2aa248ac41509b62452a25c63d08c550f61e18a4301b21eca521c3c3148615f40de54279026219a84cc7bf07822146428909910a54fe655186c522c144d673c91351ee14f86a9e8e78a7a32144a6a884ea767553439344a3892a128c2e75285803e05e4942446988d253a2990c3c1148d4a36305928ca2071c7406c910298270e2c6095301812a04ba965c31304c60d6a609c39318254a5e2dd81b6a51b1844391519f8db2467a93dc7d906c149a62b581bca38b1bbc640518b854213cc3a2515389e61d0a87ec70d1477142c51d44c78dde03ac26350998fc6219a82bc7b50ce613948a7841513224f8449091529073105441c47d78fae09626b1c50b1ac5386633985912379373e7178e09022639326becd2f0a313506281909d25ca557241bc8370dee03ac70c48798e663eca41cc2a310f10fee395885c867f175c3ec836b1071079e5d68b8323162f0487e81e716e20fec19f8b9307162f0c2c687b5039a2a540e38b15283e2d1c1508a0d178a35046be85a30b4236145ae941d165d36161c58367056a415c1ed4d7da29a35f42f64d418f6a253449c9268941b16342eb87d906d20f6c47e88ff120624b449c89510ffa1f3c39c85ec867f43f419f8bc521322cba19fc3fb03ce0cfa1fdcadd2aae36140f38b7121fa462c5e08a0b141a52141dd8bc50bae2f0c3da81c9152a477c6e78c0109f22e841fd8d409b9f282c50686731b9e2e820f3d27b1726400c94691c524f6) (ReplayFast.packedGroup 6 0x91c05f80a31f09038671f82b10eae4ce47c280a3017e220c10c95a0816302b47dd8ddf05623234129818f1f0a434c74c823b0162409c07084631392493c20e836f0d321a6c3b1915921490dbe31f81d928361b8a0f1cb2b09ba2cb2070c4b9043240dc7af87370d2612f4a0140b184763eec05682b104a6013c74c80e10162037c31f8d4b1a9a144cae990a50dbe40dc882931303c508ee7dd80ad191a3e141588253009e3a6413380e1016a037c6ef823b204e56b45ce8b4109e6340c6b18ba2847743cc74c82530c7e3eecae9903703c75754111902e815b377c11d836f015a409c2148f231f76078c817873f0c4e03fc01a922506fe22c444093c483c702b47dd82b1204e10a479180350d0a302c204901f07ce121c9ba81e30c5e0b2c81c82e928f2077c3b8867d212242b2243c0ff1162220403b805f2b61102607f81d11a0222c445584f3110223349ec40ad885203fc7dd8f23006a102471f80ad203e113c81795792b7a22c444395c888133eec79180351d324ae443e88ab0812489481744099e46532c0e8901e86df08ec1b7812f06de409c6ef8fbb056256b45ce84f31a062e8c20487630e2223ccae78b4088130dbc8138ddf2b5a2e742798ba31f763c8c11d80ff05621d2481b82b12b5e407c59481d12b8e51921b7c23b01fe377c791803505620dbc71f8409205e55e4458888b110202fc004807500ee41f40c9863d13423b6a204c2b104760dbc71f8ddf1e4600d46a58d4d0c661d5c5ff936b03a2078c317901f207210244d0853928f218cc8f8925a86df03fc6ef95af1d320dbcae8902e86df0174ad7901f1f763c8c3ab836f0a2a093425d81d11f0a22a405482670ca108ee6ef8fbb1e4608ec71f811715062a442438429015a407c45f9027157e13cc4588a972af21a1481748bf8852113c48744879522175415886ad151e13bc2c590270bda14744a587570d9e2474496902f153610e4243423b9f76377c15888bf0852258481380e9152213742798a93152e106c342823a92c33c8c7dd8c4d121f40bc6219224917f3eec6ef82b1117e409c07495ad151d22fe6ef8c4d2b8a40ba158c2b11c7e40cc7dd88bf204e120cad58b2b0eca097c11282b11c7e40cc7dd88bf204e120c595825f2b561d9431c896101fe377c01980c9110e242c76c81ed0d0a103480f48bf92c20ac471f90331f76243c6ef8e99181a4da480f803d090a4384443890b117e14ac0498011225930364878ddf1d320ac471f90331f763c8c12f803b165643842428887203e301c99d9579205d243e26c896101fe0ac471f90331f7600cc6068c290852243c80f844f205e1cec31081f90d2930a61588e3f206656d4ad14c0d9c7e00cc8198f23292e2ffe458888b2b4a3a624b0cfbb056238fc8198961204e03a42418a9092c325846ef8fbb056238fc8198bff04be4da480f95c329be14725ffc2b11c7e3eecae08a8292c30ac471f8fbb022e2a4454195a70dc310a4ae58e9885630ac4370812920663eec813873d044e1d945d7809709de2e8a370c2b1008a037c06d80b3181a096234ac2151ebd0ac68198fbb1bbe0ac46468f85009e1a5407f86911d32017465780a904ce231444980f3038e4dea34ac0db013a3a64085805d195e099c54888c511aa224c46580f701e612ec26e81ad204e14643958cf505590ac66ef8fbb20663c8c01a8a67116222ac44088cd0d2a03fc3708e99205e017439d807503960ac2370c0ff1d32017403a81cb2b660a9a34acddf20663eec7918a6711622204434803501be096405980db00a2407c76c90270d2a40dc370902f20fa4d6a370c7510a3a3a6421492b88d2b377c53388b3128622a4439862b276a3d7c10e902f20fa2ffa2bac73f0ae903767918fbb008a1ab405e84d9025230a46bc80dd1f0a02744b08e99206e099c3a692550a3a1b8497284290d2930a609484d90d5a02f41268f8512c240dc3a6851d1d3210a4228826701521a5680f92c92216340445485d317d223544a58233123a1a542464961a9c640bc313909708521144614901f12c222ac964509784d2538c81787350a2e531c25d901f212e4eac96454e38eae538aaebd33122cd57566ef901f20fa4c7aae9c74d24a94c7e01b862525724c7c6144c0b8c66409c34286df24aa1a7481b92710e6e302aae8cf231bbe017480f907d28c90dbe79186330eae532c36f9255203e1a7c81b86311f0a0dbc9ba55cfa7fe3e12ae3c8a90012093446a891b1f09310e01a8c42ab8b3c8c3138fbb0a3a1d3481b95af203e41f46148961271f22ac0e84c4d9e463eeca65901f0c621d5c28e8429006a4dd4621c8b111024d6a194c3290afd30368198fbb181a409c39e8045271e3e143488c430852089481786212b9a5712621cc0d204e2af41128764981b0114094938f1f0a3eec8198e99044a32bc81795c711852af655e84f51885302e60584dd18192b0e6268ac2ab9b098c32786771286231aa01d3b528064bbaa89c10b2a252ffe3968bfe957f00cc4458881157e02faae5c0332b4a494c95c55c9910202fc0048076ab8f44549fb95c5842e3d7aae1c429121e57060828e98ab7f5654abc55bd90fe4d6e95c8e989f0f10a46ef8117121e40cc01e83ed204e118c24080c9110e220c48588d507e617c47c38f850d0a4ce27c3d35b04323d7a487c03d090a243c7c340ad9c7e)))) (q (q (ReplayFast.packedGroup 6 0x40846ea8439202922668e587792121223644c888d116522fe2fd8a46916b0fa41f595569133226470048b39cf2041c7d848999c4e044c71b488d823e041474844cf899e48cc210929881bf3d3c36180de90ff476455148698daa4fe23f8c28f0d4a4cf23e6c28d29510ac6331828f12b90436158913481eb03d40868dbe8e930a1c34580c88dc7299c02f876a855f09bc15793b48dc30fe486a46df8166091487546dd8b9e02dc39342b7856e542a35ec05f01911aee425944522c104360868fb0856f0adc0848e788d731f8c992469588521472349c0350f9a299a1f9c3f329b51a3e3cb95768d1b16eca7744b9897238040848d928cef195441246758b72445a32ac5b9248119462dd92668beb50f475745f18a36228428e45ef8be2405c21d8dd284ef09dc2f745f1886610d46eb42778be239c413b8e748be30a0c13e8f3e8bdf3a347a982791ef515860848111057112e608181151b3d121e148815089032e6422ec1cb15c504360868e78815b562405644379fd63c641698ed6885f17aca5f4409848a45ea1fbd205037d0fce1f98e7504c639c21f9c2672ab103d607a8dd50226367a1cacb0501ce2a12100c7ef0d6d03263298200818b013c02b84b68007031400180c886ff0efc820436f824207ca188d115053d0af646a9486856f0484a8442b197ae09a41338e96853f09bc60c418fa1c6063a139c8ab119a093608782aa847b192c3298f588477138c5dc42198c564dcc533418f8c560af20abc4290819049621c931e81eb04940858e908183194c9248272815b2a5c5a4829f1729029e08582aa8137029c0ab902701363eec056847b1e46030481780f51c7e12ac863901e82af029c04d80ad094a38fc24e901f007a3eec23d95bb2a0622c204dc09b014f08840534139820a4d8a07ac11f00762654abc409b9f76026c8199027015a11ec07a8f5f01d23a6208cc69104c64adc46340f58436029a074c73d022609b446082ab20fe4d72060c227014d026e8198f23013638fc01d8fbb2b2a33f204dd0331f763c8c31580a7015a11ec6a48045093e04a480f8043044e40bc39d8cfd1a02303c45488af116610a42958873113621dc4a1935d0d7a1ae433a87ef0bb61a34347878526ca40e44d189ab0f4a3a6447c893105964fdc8998f5f0272055c034818d013502ae019809f2376494c06040a781d2029c6ef8fbb015a11ec07a9027024a063c71f80330192221c43f80ab205e10ec08c805f0d29063e6ef80f5204e02b42558253203e10d41118463165103d6056847b093a129480f8e3f006e045c06488871106222c485887f11a2344407a902e81d3029c6ef8fbb015a11ec81980e91c7e00cc08b80c9110e220c446888b222a21fc43b88d108f603d4817873b26ba08540c740f5911e045c0198e9900ba027c10c8f5f04da01d415381c101e503a68198fbb01d2409c39e823b01ea2cc211dcfbb1bbe03a4813812520661cf405680d5152e03d6055876481d340cc0538ddf1f7602b423d849f203e18a4111902f0e7641f44b88d108157088c053cddf1f7602b423d8f23006a029c0558e3f2b6e045c80f80c9093a18f444388831116409c603911511aa2344abc937526f240bc2f785f10c5e40e407a80e9206e1b7411d8f8501464ffc119423b9a9608f40c7ce991c163d7a07ac2cb093a409c1f38fbb0156123c36c80e9206e195c554877112e651e2074c7372a263a62055cf2308f612942559027203e10d468040a79bbe3eec7918035015a11ec8198cfd1162222c05395271c7d029e056847b1f7640cc791862b1bbe00d467e88b310ee22ac46680a7204e1cf409286b905561a243488261267a3e12053c0ad08f63eec8198f230c56377c01a8cfd116621dc15e90371156233445888691152223c46a88731a92136424f901f07e610dc21780a71d32042c02e8caf1f0a22d48bd8f5f04c20a4470581fd054e404c32a8311072a158407980fb124a02ac26040a7815a11ec7dd90331e4618ac01a8cfd116221a424f901f1a2240bc1f9842907ee220406a8e990216017403a80ad08f622cc43b80e90a5613646a485d317d2146c4a484bb01ea02ac05388f90fa61a3499286bb0fe2488c81c40f59152223c0e180f481d31cac3a886b90d1640da070cadb03962e4206ec89902b102b605682211f7602b479180dd204e038471f803b01d2407c99d818e81d33c8c01d80e909024c3a070cfbb01ba409c0748f23015a0ac474c80e1205e189c39f823b08524b3c1268f8504ce02a415588cf11960adc46a85f50ced08ee7dd9027205e1cfc0568e990562531c80f8433173a2e8c68187630e2223ccad48b4081c3089c05640dd9e463eec05682b101ba38fc01d80e108ba063eadf902e81c302b415880dd298e56e480f40b1994e291a056cddf1f7602b40588e3f01c2409c11d836f205e118c39f924f0b2a37840f1823b0852045c01982b1031e2afc44388d110fe4f621b7c0e1204e3eec158836f097240dc39b8ddf015a02c471f952d04750dbe6ef80ad016238fc070902704763eec08b8033056218fc0ec8247031e3e1c7c28883203e028c46a83e7249e246c81b87490cae4d4cab19090847743cc80f8481086a2e72070cddf1f7602c471f86e11bbe3eec0588e3f022e00cc15880ad0c7e43cc80f80e1205e41f4ade8887031e574c4b29036831f) (q (ReplayFast.packedGroup 6 0x5249a383508663052446e8335180a0cc45bd48dd932a05244b8833506ca1f541c881cb0bae2b843d8858d267e2374557497182920cd40a4833115aa03c44ca87d50292175c1b2858f11ba25c45238b97171e1ec41838ca7171a560499f4995829203c40ff81cb066a2b920ffc0f117360dd459b4149829226545f38b8507a226e40ff8ab316ea28945844ab38faa175c1b287b71bde4cfc4d8892d1772071c67a8b1116064fcc58749b9980a2d9c3ea85d706ca1edc6f78397267e26c44dc81cd125a2414559943b0b1a4ad439e83da9873072c5684c0583962b4a5ffc1cd15392f9e0788995171528360e58ae4932b03c40a48995141a397c5e48a11141e071c58b839106ca45bc0e68bc105ce2a5a506c14901e226540788a0d0722175c0e387d906ca2c2458c87b70b1a45bc99f88dd17fe400a506c39106ca07345068b7513de27c45448c3903960b9c5684a0d87220d942eb81cd0fb2072c3db8da1267e26c44968c7b28762abc559858d135a1cf45064ab3974a0bec54c4aaf87a20d945708ad7225a0c1c55f4a4f838e2c724cac1cb06822b922afc2e515a505260a4899506ea0d042af499582920ece1dc8b96829305241d9837516490ece5bd81499d160cf45ca83b30fb203c42eb836517360e8c3db8da1267e26c44db892d12a2301464d8ab30ef62abc55c82fb149e05244ca4ab981e20d9457e8be713912ace2eb85ed0b1a2e5a557c36509fe2ac455c8ab3060e2aba745cb6906ea2c8a1d9c3b31d160cf45934e8b86ea072454643b381e20cf41c18b6906ea3a2c04b93f323ee2e6c5ca8b8f07662e42745c7d90bae56445cd8b9514da2e3272fc1cb15bd37568f08ad891cb168c2d090a881e323940788dd51c53073454c4dd591ca03c45e78b331baa38a46c785d7142e284c1b282fb05ce2e945e1858b1cbe252c4a68955123a245c4828e8b179245145158bb117760fbc9f54e8b970e2d2c1c693b09cbf162c2f6914d09de2f248a28bb09c5303c44728dd5283e363a6eac8e501e235560e58ae097db3b147e2852f1fb92396a8288e4942b210c0dd497b8b7615aca5c48e989d21bbc6aa48e581e22e5a3fecad303862c2a2d2c51117d903c607885a503960d0457145a581e254145cc44c389f219cc60042fb85f64692078d5052a660d04078414982f6165c0b082e729ce4d0489591a5257d03c6a828dd501e2072c2d28383235e2b344e789cb0292130c5684149871a072c8d787d90bae16341b287b512f606443bd8add0ffa2b7c5158adb0cde255448283db05f605223fec7b5071a0a84506466f9b024d3418ccad9224a2b5a0a4c7b5071a072c4e589cf235e16341508adf14562b6c3fe8949129a238c4908939236a19ac0a4856b02de44ac18c912d04da09bc98c414991da0d9485f866f03f6098c1b0835b03420acc0a493a48ffb36049a68ad9142a2b5a337c8e312420c4c18c82b30aba47d421592af225a495c2d4c27523f516961a08ad281e354141dc83412a0a27f44fc8b271baa2b540e48a8d01e22da4261c3c1030e5304a4587b32766219c06881f525a903c65bd8b3f05f603c2116c195227a17b2078c7d90f6a0d9456a897b0ef603c48f781c9151a1634261856b0af644ac89688dd172a28ac6108b91045a2e32261cad503922a3459387d90f6a0d944bd877b01e247bc1cf89fd13f21ff40db81a71c5108b61cf87b50fb2175c9a684e3082a2524600893511c623b4490866f0b5216945eb8361045a130a3fec5d70b1a07ec5eb88e511d2238c496895113221ff42f685210d5a136439c866b172a1d7c3b2884303790b9e2cb816105ce5502714d0bf036e10ac2dd940b2ac201ba6eacdd51af1382e1a091ae9bab54146ea4de191e62a326eac3c3037606f42e6857d230d35e61a08d789b871444a7f4d95972e363e0e38b189af354145234d4d97d213a45dd4bff97fe2c426a5ce5f1d160b4c7364d1181de20b43914c8d868629fa63fc78b23dd261e1f785d9130d3136aba8d9898871f543ef8b88930f10544c34c3ba2d230ea522cdf5148a2d2a5f6d0e90705269615090c28bb7195c22440f18f0a176c95889a501e1047e082811f1d4901965f68064906f1ec441b4c3da84a2e524b8c971172d30ee3ef836098732de48b78b70986b474c19a8b7292e32e6c4b891ee829305242154c338ce62daa614c591231d2bce5798da115dd309e3ef94f498333064a50949c98330484087811b1b1d2f761d483a717b926be30089ae8b5f16bc08d81211b2916be71481151b810e1e3ef85ae83af2bcc1d18aee80cb01940eb8c2680cb0e1c0324be795ee0c1c57a406580ca2f9a606c2a1163d302e1e1812b252e03443d94bff860e2c3a5ebc7b523b52ee635a93c887fb0ff46624b0194c6370c57fc11d1b212bee3ea87b12b3e455255fcadd2a562b4a55dc113023e363a557d59b157527265808aff22de2bea4d1c9a3168127065a58bd10dee2eea4d1cba9174a2e9c4e08ba0932b30d461e8c39187625c62ed87850b0e31fa459c43b0ed648922f7c5ef11650ca634c8aae864f0c9c1944965837a3aba06fd09101bd1bf6465893f0df9258627784dd1865257610b812a8dbb149c3f486dd1099121e38e80d903ba121a498c221025d211e59c815315991b762f488470db9243e0ee83c70f6523e60a282c091e746bc0e48ad49167) (ReplayFast.packedGroup 6 0xb942c78011067a157c1bc885b0d9e17846b1882126064c543bd879b0632063455981c91b910c663e9877b170e27d418c8b8a8abf0f7c5f1818d0abe314c0e4946715312f8e17288a306f2358c1bc885b0d9e20843bd8011067a0d0c57085e10f36273c2c69303262a2b943e9831997c6306c33d92b285cb0c6462d83df066e0b940e4818d1b4a070c54e948515010c6662d8c8d066e00441a18ae115a62b7c568858d0f6a13fc0e28ac9290a2b941d192bb0fbe26b4a79877b0baa0c6262dc8a3066e0e144518c5b11460f7c3da81c91bdd30fe0e18c3e9bdf2a6c6758a8a91470cf419b834315c62b3c4518ad29b932a649618a889b4b2a2489f8a7e869f3fec1a78f889ac7009c00c81d903ba123c06d86d104b11bb65728ac9159e2b443db916c874f0e7c1d38b3a8b272e1c5698b8b167a2d4c5c2859318861bb43c38c1a9aa70e7c59d83a716f135069868cea99eb2f4c5bb8b63227e2b8a1d6cb7716ce0dac5a8439f99ea0e7c1d68b8a99eb2cf41d18b4e998b175c1e741b58bc206d265ec2ff2831327e0cc8c189413161c5044c9b893a3722632c77522b5316e0e48a9898a33c541698fe68fef17743fb4c499bea265a61fcb09162e2c6c3da87870bae517c62f8c5d09b213a45878b111626165420d930a913f13e49cf41f784be09740fb889e984f1e149484135833204d2530c4d927b92726998874086e321548d08370922b108c87d4087aa1a021a3ffc5971ce61b3ca2487952aee178498191c114c21aec1958249096e150c93e44b1a9761ffc48a40878b32272428685df07f2449404384b124ee54949444c2181e2354a604c17b2682165c85f919318412bde57b954097ff108c2bf884909ad2f9e1c0886701351f5e3eb825e97bb00bc072806e97734cc48e74afd8b1a3fc257ac17b15e92be63968fce95ef05eca3f4af5836e33b48574af38a162bcc2bd818118912bce85f955495df07ac1854aed81e245aa575c5bb228525ee078860103ee1b2e3658c50876f0edc983897b26b121fe104828f2acd0a2e151828a8203215443f40ab820202aa574c105246d021e1f58086939329844e449b9937237c2555c8b515552afe45a8aec827b069409e498789b6261a479c0ff11e52ae6078947c949f03c48c646c981e21b2251fc0f1291127560789158861703c4185437d81e20df21c0c0f1070126fe25595ae8c37186c4df49d38c125572076c33b01d901ae96e806a810f30fc04349c9987e52aa4dcca611a81268e29492848a6f161c29b4995851a54c246ed23518b50afe30b82be8cff03c489c466f937e53f22d2c36721b90e0e237850502e232f40d481a701a600ba1bdc57d293621321bbc3892226562a1bac5830b1e2b72145c0eb05150cc63888952860f1f7c19842fd9812321a078c34101e10bee27c83ce85cf1ed426140f181e20deca6c80f106ee0dec59340f186820b9c078845c85cf03c45cc80f111b9075e28581308293071c58140f1829203c4aa381d683ff4fa458641498292075c07881cd151505260ff82fb03ae0f4417e80f102922e0c1c18b7d228a2dfc9708b8683ff075c0788c0483af03c45bd8375164a03c607881ff05ce293c0eb82fd05ce07fc0788bff01e20cf40ff81d702920bec4308bd1178e2ea42d292e117690b9e19e80f1173607fe078833d10c207fc17381d702920cd42eb81c707221f641b28b0915d22c643db89b10b1a26b44ca91bc83ff07fc173839103ae0d9417e81cd2b362a620ffc1d705ce0cf40a480f105f607fc17e886107221f642eb8365060e169490481a10b96358c3378bc316e22eb45d0858d09de4ad2337c51f0b0645bc5d88f1117750c1e633886107221f642eb83650b4a268c2c583070f6245bc4d684ef17590c1e5098b4b1762520c6138bba85cf0cf41d9833d03ae03c41738a8d066a2e5c2c687b10fb2175c1b28b692b2236844d689b109f613d44968b8d171e4ca418394e485cf03c419e886113fa27e40eb814905f60b9c5c685a523de53948a58b8e85fb11a417e41ff866a075e19e8a4703ae03c450681ff03af075c8d7833d1bc2075e19e8bb90292075c1c887d90bae0d940e589cb139e2b843d8858d157e321c6d289ad136e1dec26c895117ba19bc56b8adb137246dc5558c9e83af03c419e886117721f642eb814903ae163c5cb87b10cfe329c8a29591225a26b426e84ef1722427c5c6467f8f62163c3ec85d706ca2cfcac084bf255213644d8892d28761ab451f41d7829203c419e88610fb2175c1b28afd0f62163433f81d715de2bcc4d689b113661364496893928761ab43b2866b236919fe19e8afd0b1a1ec44ea89d302922ee407888610bae0d940c38ca715d60e9c25f92a9139213644d889b7125a2544a1d86ad0eca559457b8ab915ea360433f8cc515f126e606889b897bb4d2c277914522592bde277914515ed2ee619e8382947f28fc3b24ae99b42487c5ba4ab395ca072454e4aaf87222f724dcc51318c9265626c866b125a564c3b2497187460e9c574413d857604f2240c5bb23110526240897102922c6c0e38b98890303c40a48bd302922f2c2408149171112064b8814909022e645e78c87136e2544a9d8a1b14320b9c17d8bc529d62e9a240c149090225c60a488dd86ea2cd2198c4d913590526198833502910cc619888dd15be072c5ca48dd8662))) (q (ReplayFast.packedGroup 6 0xc1c1d786ad10ce21b430b87a101b20fa41ef899f1422285c06c89bd068613fc3ed90650a022802436c3070ba6175c53a43af875e0f7e183801b005a00a40118a1b14b6285a1d7c011060e219c30b86050f4200c41d783431fc90ebe06c83e70a0a4ef21d0ca1b060f0c1c4f08c5502d90c1e00883a1003600b40148023143e285c66889fd0f6216342e981cd137a319c65388b52b220c1c4fa43a1803600b40148023146233444fe85d307420ea650b858d01b20fac1f481cd148626f44f4899f189646dc26b8a1110ae280437382a117710e865188a54873b0a848e743998b163592008c0110061097612e8030870f3bfc78382d71d550d0e4fe89bd054a284219ec1b121ad0be617c8bdb182a0e7460842f9867a0e6417c433d97e20e6c5f74339856a0d9c3c590592596430a18ac58d18d508e63d8917083c713bc8f441b9929a24e44a5892d129237d4613414987520e1c90f403182922b2ca6b803103c62c0c0dc8b37263a06e459b94f9006106e60f18b0300620e240dc8b35066e2c8c19e8b21146e2cc4599823928c1078e18a8149806205240f18b2706860ce41d743438712448a0f1c149166e00c41c88b248293052458181e3038e2c9a0f1cb2502922c0c01883a1187d05260188389150627944f1941f1a722c9458f838d2a3d00c6599803115960d0c0a4403182920cdc59187b50b1a00c459881c3160608e40f19485166a0cf4a2f8b2083c700c4598823915062cdc6268cd480632ccc0a4833716461ed42c68a8300622cd42eb81e325822c920f1c3df02932ccc592814909b22c9c54189e513c60df45948b23038e1ed458182391662078c0e5819115962cbc8dc886d1a7228ac1e341e384722cc459a81e317c52ca6a6b833b1595078e54191b12842078a11cc4e909e613e45968b2b21422ca20a4cb270396306c59a8b2702922cdca7d8b211596071c581941f02f62c941be823916661634606833b164530361b38b1f056a23ec1ed8c0d16622154ae748fb91f6240c47689510bda168c2d0835e98372c9c0a48b3729f62c845658a8313ca278c0e38b03164a45f45978d3907822c8ca338b32829305245934be398a62a0a0a4c14917c6316c60d8c4c98b720ac66a8a8298a733540a44c4d8bae34f2541ca83039207345658343164d31269518860987f0ce45914c1b8b1a2cca5f1c7b1166521b659689e309d6138c0f18a8324322ca2072c0e510d925c64b8897c97ab111c22a857e95f32df41b38b5686e31f8c8668370880317843cd911d0802191a559c5e1266d29b65ca8b5f06ce2e12528d4571fc641b439f9062946b28944f8c1c7172d273e0498eae935b1ccc7e58fd30e5e3f52399c9ad0e721ccc7ed49ad95f23f324becc6f0e6e1cf483349718e6a1cfc82f48a38f0a1e345b0485d96ae2d7c8e78b6090b7163c2c58ad690af45348b38b9c9047177ca6447fd8b1e4d223fdc5d513591f4e5a88a6d16bd1bb62848c728d9713e49eb4395a8aa452416140e7872a039c0758b128b27178497643e38b8a16fc32d91ca87bb174c92843bba72a313408581171c110ede23f8c76876b44a412043a78e723eca1cfcd2d22fd0e1627d934a86f317148e58661085d0d8e2ea93a6869718040f786ca867f37140878da2845b175c2c7822c85df0ad41b58ff285cb174c9d3401185ca004419b833d07be0d0c177803111460f8c2c7833f146e0edc1a58cf51a820ed45ba434b970e2d9c5c48b8b073e35ca19fc7fd17aa0d8ca33834a85df0cfc17782e500220d0c1ef833706f252141c283a716ea2b841dad13f17a10e9e2c6930d076a0eec4f88b7316da2de41db85d509e60e9c21643bb8b1a44fc50f8bcd176a0edc8b38d531292238c96c43b5a61a16346ea8ad9139e2b942ea83b712e210b21c2cb8716ce2e145bf89f5171616348b383b71292312459e4379802217841bc82ef06860f7c19b86ed076a2f541c288570fc6208c3bd836303861ed45888c5d162d0ed65708adf15b22b44564858d22ce467497f433f85ca0044451834307be0cf419b83b507c60edc19f885d077633d41b585931aa60f7484a82c11ff63504218459390ba026a1ddc59317110cfe19b83df05ca00441f1833d0686228c1da83bb067e0f8451a43e3942e27d44f8946714350cfe19f909501a205948ef92d712f90ed661f83b485df0b9417792af05de1b44172851101aa089c110876507c2097a177c2ef05ca03541bc86d904be088406a812a870b0d8c0e1913f16390cfe24791df212a004c046940a85df0b949f988a301aa0cfc177850502610bbe00883370fa6163c1a183df067a0364177838519ea0edc1b58d530e4a026c1ee9045138235ccac142ef81b2004419b87d307be0cf403083e307ba351c426884f0f5a1b9c1778bcf17962e9c5bb905717790bbe2eb858f2582070c5ba8b1905de0edc5a543e3866e1f4c1ef83e30776026c1b5834a867f0b9419f85050ff50cfe17288a30b1e4fcc19b87fb09b20cfc5e78bcb174e2ddc5de86730f6a05cc20a8a5118010cfe1f082e50ff6136419b93f30fa6228c2c780d507be0cfc35682e52ad2097a3fdc2e501aa04c23e9cb8716ce2df45c28b890f6a175c26146ed9616070c3fd455f81e200540fa80d12ae10e1667a86ed03862c2458e913f160d0b961728be3066e0e1218ccff321ce3b6a172c30d17c6) (q (ReplayFast.packedGroup 6 0x3ea4018467f8cfe00c2534d145006129769fd8030825b04b40184a5ba65600c247dc8fb006129567658030949b46cc0184a4ba4c200c2524d46300612906845803094734fcc0184a37a83a00c2518d3030061289e9b880308dc71b8c01846c38d8600c250fca7700610aa61548030800b00140184a1ba5e600c2247c48f00611b1e36380308d8b1b14018425184a200c2129c253006107b60f6803083eb07d4018425584aa00c2127c24f0061091612280308493092401840d781ae00c2125c24b0061091e12380308487090c0184237846e00c211ac2350061033e067803083d707ac01846c18d8200c2368c6d10061096e12d80308daf1b5c01846d58daa00c20f7c1ef0061095e12b80308197032c01840d181a200c250bd24d00611b6636c80309423061c8f545599bea156206ac0d5006107de0fb8030925f1bfc4978aea941f3a644218e8c94130efc8e844798b9e441423c4013802623de0088b94802723dc5e68b1700260f44433401380260d045af401386760b2c5e4858d02f6283c1e88b73039a2a5c85f941f1692304c5c283391782148c2cb88fd0c9a21040cc806b0026278247bc82b11ed0ebe1e89209170a29b41d74a05a17e00ba2a5cbc1178619cc5d042ff85fe0c042a5476b95120ad454542bd90e60af20f4c03503d105260d1814883d31dac0f443e38d4a10fa00dc01b07c5164e00d859283ef006c0fb437980360de2500c01b2add05de00d817693fb006c89749f580362bd24f7c01b17b927ae00d8af68707006c1c1487f803621fa4f4c01b18150ff600d83fc9133006c44c40df8036037a267c01b099d040600d8100921f006c48746bb80361aea4f2c01b258d10be00d842e87ef006c1fb49e380364fd24f0c01b27cd277600d940893b3006cab949d38036274a418c01b1061274600d940a938f006ca4a49c3803652e24dec01b2ad925d600d94e89267006c5544869803621a20a8c01b02a123f600d8d388bef006c2fb48fb80363542475c01b290510ae00d842a916b006c499489f80364eea3cec01b0f39225e00d94b0912b006c90241b3803606ca436c01b28991f4e00d91828f8b006ca1847b380364f0a3d0c01b24611e3e00d8d428ddb006c97b46e3803646b2367c01b1a111b0e00d8cfa8307006c0c146a180361a8235fc01b2471187600d87b28c37006c44a461980364a2a30bc01b2395184e00d91728c0f006c8c84605803645822dcc01b227514d600d90b28a07006c4ba44c980361b0a247c01b212110fe00d861c805f006c0174419a40623ac5eb441190861c8212fc25f00610fae42984c919110e9655783a517ed0fa68d78de0858f48d416343e7806a1b8a1efc5e70a3235c41dbc3df076e13ac56183df89d213cc27f8ac0876f2b0c27a8c46873f1b3c018402b802200ac4fc437d8bae163457d402b805628644f589f3038e27741db837d073d0ebe0d0948e86fb0e844f78555142500ae0e389eb075e00440158027142627740e689bb0d7e27cc1ef8a1d140e07344dd858d03ba076464389b712a2360450186cd04b245141be43df83ba00ac00c802703b6077c010885523824b7c4f989e7035e0ad4abd43af93e60ebc50c8cf7075e00440158019004e076c0ef802106d227ac1ef83a1070206bc17785a5056a210c1e18fef1e9a3a144f343df99ee27ac1db839f943a0e7c50943b787160e4450e83a113dd0ebe4f98a1314ae16341d781d903b6287450787df072246f4a79866b296627fa1d7ca0f13e60ebc2f08a1313d633dc1b3858d074227bc1c582b5039607344e589bb02f6507c2cb89e705420f6c47f88fb113e13a44ff94f7140d0ebe4f986190c0e1e9c509858d03be0ebc5af8a6f0f16071c51383a116e60e2c15a83391ff20f0c51c43af93d60d9c67b83a1076e0ebc50543b7805600640138021071606ba1d7c78b074216340e583af07b6430c9db88fd13a219cc853817b14824e6c29a43af83960a844f3941f13950ea6975803087431efc0ed81df0782061c1974371a64600c217ec36705f90d0e6278c02860f123c018425984b200c211fc1cb159d05b60338b17161e2c546618b1081b316e420c4013803605f400f801d002601bc9e387b317ba159c2bc8423084a33a42dd83c7025604ccaa9837124da145411480d51be500b64ad878f0eee209a014cb5116a62d5c3ef83a30fa5008e5ba8b871b422f4200dc01102da285c06c83e913fa27844fa87c5133e006c5028a01073217544a48df5190e0ea450f401b80361bb406c401b802227f401189e90c362844008830710ce181400d86130db60e8430b87a101b20fac1ef8fe520ea0a9439d86b520de270c658929e80470c1c011802d047e00a2011c02d0036008c0e6823f1385008e016802301b20fac1a1955f29a60ebc3c2951a875f21b42c6841109b217b44a5892d271629248a58a4a868700b406c870d00220c1c62486e7004621b430b86050f420f9c1ef8a1f20aa11641cd83b6805b008c2c6801b1f061b9c0168a0514220a84aeb9152805b3e0c37380230b1a006c1838a7b14d6459c27982a1129e26143a291cf0cd6297462b89d8805307344e3402380360c1c5398a7d14d2160c0118a7922ce252c4968c7b1499008e11f843e8037285c06c83430a06104437383e9112e0c1c00d802d0052008c50d8cd11412287a1a1c0110c0a) (ReplayFast.packedGroup 6 0x13bc547489f80220e7c1c0434d80220d341c048979722216e0e38b12869b0d3426c80f100561b64409886910b613cc27c946b217a2e721a6c89f112e1c441a684d904aa0ebc27f84f9026224c4547493b9502071c5464931a1422a4244fc8970e220d3427983ae912f0d34426946b15f6216e1cf83ae909b1b6457d434d8e1e0d343c4c011284d0d36387871d0d3213641a686d7109a310404b83b6869b1c3c38e869904aa03c401580110c0a276442d8c310f12225c44f8931038a0d345768ab69263136427f84e9156a04bc04a893a913f2fcc2748bf4912f004438e870f01e200ac4ec878904aa071c44b84d909fe13a454f812f012a072c573489789b22ff427581cb15424c0456f47898f12071c44b8bfb09c62ff244bc4f909d22fe242dc4d904aa1b6409883b6909b1b5c36a944b188120ce0e395848f432f2451280128cdf1c3c14d45df86460a62258c15b005d11a67b68efb05aa3d421d6c51327950d4e23690bb0d5a12c201cc03901e206e60088b54807300e40788b608277546437589b5124a320201cc03907a20e0201cc13b01e206e45b287b100560d940e581cd159e2a1c0bd803916be4ab40498b390bf604cc09589d101aa24541038ce70a2900e607881cd150e04ec5798b5b03962b3c0bd81b916ca16340158b530722487c3ef839f136e46f44a8866b1b022d6406a8039275e19bc9d9825a837304ec2c680f1039607345678a87283e2d4c59c838d06762d443da81b910aa0e7c8d88b5b14de2d642ea8d8109ba25241e789210cd61d749d086e724c62d5a0dcc58d01e20d945af82a107b623fc481893912a2453c8b38b5715da2d6209dc1c701e22c1a070c605109902ee09d80dd14d207ac05d81b910860f041c080e109764a34161835301360bbe1c087c3075a2e641778b7a88b3162c2c68ba486a70e045af8b5516722a9487640e181aa139c06a80e10a0a24c20dcc1ed03b2187205dc1ed03b2187406e88430d72090c06a80ba827703740ec943d009227a205dc0bb03b217ec215812a81bb0d4c53483af00220374373929d2b0e30f42eb813b0a1e2cac8a689491bea11643758b8b0fb206e222ccbbf1926329c5b7413b81aa04c206eca69075e004406e813b09f213a45c690a1172104ee00880dd17360d4c22c8b9681bb0354a0681d900220d4c06e813b1472175c3ea80d50256225c42d8ca70bda56445ec413b827628e45d4413b92fa29a41d7801100720d4c09d8bbf09d2175c20a914d1292248426085ab0373175c8a6894b125a07ac5b28d1317a104ee282846f236e2ea41c08b8b09f20da481340dd94d20ebc4be801101ba2d3c5cd82a10276141423791b7175213e47e8413b875e2d3c15094f081bb0d4c53483af12fa00440ec81b9027603743928b9109d211a4831858b0a1e2e3206ec5052506035406e44698bae1f5427485ed129237d4ac0883282770d4c3ea8a69075e25f4008803903b211a40db857b02f6061c4cf87250bae04ec5668b451676163c27492b488d31f54ac08833136e25441c085cb075e175c8a681cb08d21e8444f8ad688d3026c1a087c28373177c2e885b7075e11a41ba87a115aa47bc52281b9172d29162e885b7229a1ff45c684e9236e2e423d0c375234e1e840e5914d26922b5c27491b715b51e864a481b914890d4e01c8011070225f401c801103d62e643e1809a82770a847f140dd8e4a43e44cf93cf084224ca01cc97d0072297406a86d901ba29a41d780ff08f61e8409d8e2f1fbe000c051888311aa0d4c13087252b0e3f8a09dc0ff05422cb472980030146220c46a823312361a24839813b0e3d2cb639d80ff165a393c753800321ea32ba596c22502551e867ba8f950e76088c7c8413b8cc63d9c4838ea881bb00445cd813b14d2004452e81d901ba2e5a09dc7df16f503762c68b9b075e30f45c8922709d226d44db892512a22fa42f691ef0b3e1e846408b8c807300e42f1801112fa1b6406a8243104229d437f85c90caa48248f694dd21de1e7c1a240398bc625f453480ff08f61b6406a8a5d048620841d7872514ea0cac3f286550fce53741ae824121de0094295879f0bf2561c72a9037200a3bb4001813b00720b3c06e497d802225f2595cba90dd62e7a594c4f909d22e7a4d6c895036d25f6534886492e326b44b8873b12f91afe30484710d7d03365b48b9b15aa2d5489f8b7a817703340d480ba964b144409880cd16492c9e4308760964b17ec52f4b238cd210fa590c7df170d2c7e0e58ad69607072c56d4a65972e2e345c88a6517352bee008838083f3189421c81f895ef1b3c3ae4af5a8522c421d7c011172a2e141d780f110ca2bd45e5836901352bd65e683af170a2f2443281cb15be321c4d989390b1a071c58b8af50ef630d257ac0f115d648221d7c1cb15be0cec0e38b1716be2f341d78b7295670f1c47e4031956600c2577cc990061164e2c9803095db3d140184acba88600c21a5c34b0061157e2af803093fb27f40184ac3984200c23ffc7ff00611f5e3eb80309583326c0184aa995de00c2541d2bd006125ee4bd803094fb2bb40184a7b9b8600c24f4c9e90061226644c80308d731ae4018437386e600c24eec9dd006120c6418803094f355ac01849d193a200c2499c933006121a6434803094ef467c0184a75a64a00c2539ce0f006129be88f803094d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eec5a8803907a216348e988611b021dec8cb8b58832300a45af813b0f8a1eec5a885eb005600e41e8885516c62d842eb87b516a62a941c581cb0fb206445678b5d02f6165ca0f8af30a4623f46049341210e2ce45ad884116ae056ca28934d02ee0fcc4a481a11aad04ee5b0858d02761eec5a8803916a616145b28da1136624e48e9877b15d6482411f45858f762d845a887b502761f140148b5f005600e48d89421116a2d6c5ac946d09ba4e9c3bd839f104104ee3dd8b6116a21ed45b1823f02762d740c88b5282771f140148b5f15e62d6c0bd8b610b1a2d8c015803907a2165c9a089eb16a62a940ad87d91a9205dc59281a11e222d62014c7bb25fa00a427984f909d21ac45ac402980522d94030817b039a2a1c85f813b16720a8401588e916b6034ca7b894b129e06dc2fd8b57214e26142dd85c70b96184c37583830dce2d6426b8ce90846052c4f0858516b923a60e68a8716a604ec59c82a10f762d441c986ef12fe46940a588e916b217542a9898f1b0216345b0498f88da25244aa88e3124224144d383db0aba155c9c648e9812a00ac287921916ba160c2e98be911d2252c33590a7273925fe3778b570dd621764bf8989124225448e2859f22991bae395885c80530734543813b16721eec5a88997136e2544069802916b504ee3dd8b5116a6507c5b28da1136e254409d8b5b0f8a034e0bd94f701a62d5a09dc7bb283e2d940e68a8700531bac5a98b511b4226dc4a887df0e5600ac274855117d22d645ae921900522d5c2cf813a8f8b073454347bb867608fa1fec4750a4616546b0807d0f760ff43e2898e8a8b0fe4892903d0a8a1e54238843e82e31bdc9ab89b5136e24944a88c810b3e4d32069d0bf005607341cc8a8716b2141423781b70bf605c4069802e97c7023430e46bf8c021afa073c0ff01cd2f7e00891808da74cf412c41f9806e07e217ec39105f91006369840097bb06140374ae984da2ba21f1c01100cd05d60ee83e2827b05d409e4bdb864231924f2c1df0ee210fa4e9c61513a5271e2f389c6921f0044487437786ee564244cc6d511311b763dc86dc899f133c4f2437380220dca076c59901d92f66ac383ae93c71f8c4f14bcd834247b259bd1d3151107de47d81f695ff563c59f4aaf81ae2aba55bc06f005d298e21f9397005d07ce53181f3156e2bfa557c1ed04bd041e53182b9020e2abc6ce4b31a70a0d12597c8fb087e1a043af4abb8db212ca55bcaaf287207ca557d43915750f8e32b83e2849b232c1264a9f980e33f2538ca710e6e1cf48394a71a0c21cc483149a18b2e53244d091269423061c47c49cf9fc23dcc13d8f48913f3d041378f968ff7065c0cd86648f1316e442944a1868a066411443a58bd628421c3c53b0f490be63a5923d10c1041e08981071b21092e44f824a84cb0044757425585f20e94557838d038e2f7a05cc38701723afc16a8ec681730b4c05c4251960e2ada125c7890022509c12540c3818641ea125c7fb094209541258251007200441798a5314e2273c1328efd05be3e6a4e7c0f1139d29c63fd803904a212841798a5304aa092c07880111d7a09944e7c31b103a23e40db426580722a7c13283d7167d213607884ad14e10bce8f8877105e612b40df47fb8022291c00889cf0ff62132529cf0914a63b22426c4a1033e16642cb803900223abc419884d16222c3c58a8d5b16311fee078817f02f20b043c4c7890942094401c8b2f0685128659884a104aa09440788011284e291c5dc87fb00720e04ac088191f820c6c59647fb89422cc4008942704aa291c59b80f117720ebc1508ad517362e5c2c787b107022decac086d91fe21f7c5c7873f0ff52ee603088b8966f095459ac0111bd22b32598c33b09430044a138011094220641c04b2f903203c442690ac894300442508380965b3c247f282d51f551286597819b032e095412880f1005600e400890e71662128459a83c7037a2cb259ac6c50daa21a4302857f0cc22262599cf39200a0b5483b4b31807203c491a8d3519c20b546c544cb8bce132a597c0f1165700441a244a19a6e338c16a8d8c89271284249481d81e2051c1604255909a0952371c31d06360a5a2efcded1d91095644f825488b7177c14d405982be016222cc011148d0d363df832e84ab095457d434386863c4c22d900684ab207422c834d04a20954078802b0072004440c86d510262cac7988b2d0dc62264597871b0a2a146404b812a965f004401c825108b2207440c881301e200ac5958b2d0daa1b8c44c821104960a62596c0650792411c79482d51ff52cae36a955b10d1197632b865d052d2c1e5838f2705ae3c32583c2df05a63fe255bcecd1d620b5476f481d88b20944078802b002248d458382c1058600940a38edd0eee2074409847907922ada583c45915cf004419d8a4688f317a4434871d08f12ade07890e728aa00e46a38065153f411c79482df1dc1116622c8afa88b70b7c76944598daa03c4015881313b20e7c40c834d04aa0044653959108b604ac4ba80cd03962b645698ad115ca025c22c85d52439116e078899f00720d9454f851d08b62a745458ab595123694550d48f02f654da22dd5911832114422d951128da07345b48b9b16f64d448f74a9f80723ffc3b581cd16d20ad45bd4a45a07e3c9416a8ff4933f17ec160493189ea) (q (ReplayFast.packedGroup 6 0x15044b98387005611e4a1e88e1008e0164653834488f30c0c03080e50c760ae4862802b0c0a0a1449d84790a4b1d2c433447986064dbc64f8344850b121c42540e5860600ac072822100a60914a1e8c0c81cb0ae418180610f4a15041c380b10056256c14280e526de0d140af85f481cb256c11a82b906061e942a083870bd202c4015870f05220a3c5778479068a12840cb815b210a0394940447983060d32142c23500c200ac12f8aef01aa11e43df936f077e060c14244798a4601842f4802b068a06640cb815b283e27840d589150276173a224c02f084b02dc8644309877e1ecc0c1877106990ae615c885510160c0c01580b10ef610940b48199032e066c19d82f70612096412f804d28b250f42248229051e0a3475780d5047e11e43d085251f6e3ed43968fb28a4b202c5f78fed07ae30bc15a8b68889303bc2f486350cb6496c8ba844924223aba184c2b9060610940b481990056215410a8053287a3034184829921e20a52212c2b9101a202c181802b0bd202c4291879b0a761e544f18aef068a06640cb815b084a0854292825d046e08d43028a628a4b0c0c015879b0f2a440c1848298884b00ac12c825f016608dc017843f040e109403742b986061f8c50480b10ef629d415c88250a82491c38a80ef0a86149431a81ef260a097c04d847920f114968ba8487154511e611f84790c3614945b4461b970e30ac6168c631845150e18180b10fc60ae441285410e2a28241a292470ba206643bd825d009a026c6af813309b208fc23c8b690a4a4f6c5c34525a3de2c3465d8b9688f333641b3806716150ae63f180b114ea0c0c01588170c7621a44ec91030e321494ab187152aa211e2058cafb101e206440483030056004405882b90f361e54436867b04461f4c11b8bf885730c0c0b48199057202c432c83df825630640d142b98162004457d8249134502c60088afb1036203c40c830300560ae41218249046e302c2a1879b0a761e5421f83df067602c21efc2090a4600ac1a284a10332065c30d865b02564efc1ef4c0b82d2066419d8c0a981b04ac7574c0b82961974601cbfd1c52546c60181cd1511300e96d803897fb00e45b48b9725b647ba32ec24902550ae60088afb10320c0c15c8169067619740268bfb80a6096a32ec169029605ac0a0865d241229e6419890980722c5458c92db161119760b585fb1d5d0ae60088afb10362064181802b0a7629e45fd8199032e056c15c801d217e274475742b98a762bec40c881b14f22fec0ad87950f360c0c015802f040e0ae488182988573004429d8afb1032206c53c8bfb02b60c0c015802f040e245419d819703321e6c2a18523101e09841d78bfd16521974114824f0256146c9158f6505724174484904a8cbb496c34385eb079219725fec303005600bc0cb8c2497f700441818345266647b45234bf995f620645fc465995f6347c4078819060600ac66f93050cb21ee431a8223087e08dc5fcc9a304b52fce5388fdf1fc61cbc7e8432f83060cba4d1c819101e268c3ae821d0531268e407881910120c0c015870b0e0a1f4c0b4932d03360504387870b0676062c4d18bf317ef48241e44bf3a3863aba4d1c70f0e221c2c904945300ca0f246ac89a297e329d436c865497df403c39d900c96cb095c3c9825e8c6318bc318904c85a33eb41688f9e85ab0b546d78db305a236b216ac2d51b9a0b6c6e342d5859a0b546ee452d9bce14b46f24b6383b2077412c4a3f8ff62c92164c30b147e0b225b0c49f15692d7eabb875c96bb1dec50f4337839a0cda5adce9508fe3a3a3f6c8010fd92d66164883c96af1c4426a49658afa2592565cacb15192d462dc915f167318144254b25884a33b219bca9b066e2a72567c7b105c92b2e27d94228347068c54e42d385a62b2c65982d9198d2b2e16782cd19592ad62f480611b612a1e36989eb8d4a1a6412c42d39a4e332c1698cb4918b2a2c1b487a980222a321b5c36b16f50f46969878507aa477219bc3d107d20d04014837d1531068e545833700720d940d18ab51501068e545833700720d940d1948f151108e66668238866f0cdc3c6c33b07d112d628b8760822f07ac5438645002212d43f78523249e170c293856d0b6a158c3d4822304422314a2d8467159612744f58abd047e1e346bf8c8b18d235dc08b873b152d2af654a8bc1054a47ba4f5c7ef10ce348a2b8c0b3005d12d62948523157a03c4543805702d6493c12785c30b6a092c25a84510ae2158c0cf89ea958f18843278118957b2af4291852725992af61118a870a46493c2e28a1704422a1c291924f0b8616d4a2d8acb150e0044291924f0ada158c233850f093a516c4338d7b1b06348c6368c8f0e76045c56348c58ada158c28792e88217099c657810b00ba54d44624ab780220fa2543c56d0ac60884111846493d700442e38571036e291a4cbc4f309fe2a424c3c4dd15b51af613786bc92ff24c45ce84fb152123a64249434907b0c2c75681b8850f0a1c5eb47c582c2545a1dbc4d9076e42f455e47bb8ae215b42948ab68dd7159c2b5806e8d63398c0848daa8b0b1d5c12f423f80522d520dcc0290371064626e91e4827735744e6825881a71ab44c34029907a072c567819116ca1eec5a88b531b4226dc4a887c52412034c2e68b5b16c226dc4a889b3127206440148b5f0276) (ReplayFast.packedGroup 6 0x5041428344858f2b5443281c7159215ac0de81c7159203c414bc3c106890a162e780f100561efc91e91ed085e1334a0841c395f6215440a852301e201840158b95050a15348938595171a42340e18923129a2c341f48399229a44b42cf8403070650f45c891c5167d0a1657d8813001e0a145b4829703862c3214bc0f10f46018491e83c1030e0a5c1a68215040a1c9c12d804d12d90a5e0788143063a0c14a9f8228850b03c441d426981e20d120bacaa3050a05d419586dc84a3057c25841ab81264c6a072c89f04d2098c7b4400f87c2003c07281ab06362ae440e8afb10aa2fda0d5c1ab01ca1d543a7800f04460f84078866b15f62054402885504a20d1440e821d24120bbc178829684a303c491a831d04a20bc42f58425053a0cac1638240863f0e4464382f591de0d6a178c22b06ca05240e38b1d16322c2c2c691be82932e6c5cb8b7b02922c3209ac1350a91094612d86e304a20bbe51a8b1d16322c1457e8b0a84a30344078802b0c3906ae12881ab001e0f843c680f1142220740df425181ca1d3c3ad800f07c20c6c57d821d044e21540d183c70532092408341ab87c23aba072c00f07c20394078886500c206ac2a1831b095a2ae419682f10c16337434341ab81e2003c1f08867246a20544328061079a03940158657107e43c446e8687044e10fc1288723083606ac2e783eb026603c491a886505de18341f441ab81ca195c343800f07c20f34433881501e2237412887230836088ca13886500c248d421285cb028e20740d5860d236e0fa2128c22307c2509c433881501e22194030800f246a0f3407284250cae1a1c41f802b04a2051c40e81ab06760c7c2ed83e90896159c4ee425187c22194111942710ce20540788061001e48d41e680e5084a089c32b868721e234a4128946907c2039400786570d0e0bbc8f68eae85df03c41a290e711f23372128c0f101aa3abc50881be801f03941f0800f10ca03c4177852505ea0cec10e8251070e089c0bd8867102a0f344068223005600e405680b90296066c6018d1b0a46056ca64925b088a27d21c3c3c3070d094607282f5001e0f8443280f105de0cec4338815284e09444068223005600e432b90f12ab605d4343825b0b3217dc601958b160d17de8928ab48a4b0f841778eae870f03c40158851052e08dc302400f85de0f8475785eb0eaa1d3c3ad82ef04a2203411183e101ca17dc4308815100a068c078802b0072089c33d843f001e02e4580838725424202007c1270242003a1c3c03901721c6458042f58c360bbe12883e101e20bd443282ef068a08741c344938782124a1c3d3210a490bbe1f082f5079a039417781990336065c1c3925b254204aa1c3c3e105ea219c177833b043a065c0cc8815101a19ac1c38561029603c4015886917f90e1e0a58867102a2194078802b038e1e84426941f29ee28e4434946b00720d941c3946d188a0f3c5b84869a17e346c0ad89ee909b24245848b19224a196458885d5079d0bbe1f082f510ce20342a4886504a2088c01c866b0676089c05c877905de174c3d091a50ac220660e382a116122c6458283cf194213a444b4779978247bc1509003283e2d1a2fbc85507010bd63ad82f48ac320cc58642f5844e04ca128c80d04460f8407280f10056184489b886110ca2054402875b0ef215a42bc85f7043a089c342856101e20d1440c83c900ca03c41a2803904a22c1c09a80d513420bd240cc02b241219345ee81410d864f722b0c1a306ee15e401c8819078e2d5c2b081cd14c92066522812702463702406c3e1101e0e02212d0810849112e2f5857f121a112c361812e884b109412d45db8bd61d6c432950f0bb648f23e9c14126591e962cc859502d11c66124944520f11a0e0c0817b1a5519662798b108c370f841f4432d865a23e22facb97171a47bc6618b8e8a87214c97394e08a834254523430980720d945cb8b7b16d216343da82b50f9e4b1417040e581ca0cec07286030d0208741f08865061243c4292ca47109a124e0c3834c88f32b840e58b968613426452340e58c6e18d431986390c0600e407883650cd60f841a286810d06089c4328867102a532407282ef17822e845b891ef1786162c27c9003236a0f3ca0f89910b4616845c1958b11da36ea177c865007203c42e987a105ce0bbc0e682fb129a24e416180b905424e8ca0f8b4a85f7174c5f4914d09b204cc54742ef85ce071c5848b0f05f62c62173cb69172e0b9c5c640e581e20d140a582ef01ca00e41b2830925b62e945cb84f9240e071c0e68bb112122a648e4941f070f2eec5c38901169503960a582ef01e21c543008ba116e247bc5e180e509f2400c1e7941f28da0904535430996ea24f45b542f594f23aba177c03916e62f2496d8bc082a3054476782d91e1d054616782cd1d690396a8d91ee80b30ae418187a50a82018429185e901620164072825d2102013401582590c860bd410a8309052a0a64387884317ce0bbc55240e585720c0c3d285410a4601842f4802b01ca0efc1e183450332056c0af8c0d210251bc01785cf093624544e640e586060ae4015863b1b6e5054292815080b30394181802b0572018486287a50a46150411a863b0c0a0a1445680591b6e0e1c2f48479282a270c3a5946f0db6124c0984479877e24441a2405981ca22b418182b90f4a))) (q (ReplayFast.packedGroup 6 0x7fe42a81ff039a054a0ffc3e101e200ac01c832d058e07b430e415387c2053c49d40dd815e204c12d80dd07c207840a98b9b10ca0cec5cb8b7b00720d941bb8b69243e0ad48d189b082a70f845bd8815101e00e41b28855172e1e842c6815329920cec5b48309056a19cc1708b8d11be0fe44a89167171d054e5cb803923de4b6c9f740dd815e204c12d83e1101e003c0788ad501ba21545cb8b95038605a42ad8ee481bb150c1f08ad516f62054407803901e203345cd8b9710ca1ec41ee91ef080e0374aa1951126661e948f68b8d2b02487c4db895107322e3c52a83e881bb205440783e100722b545cb8b9b0f620f748f7840710ca2dec3ef80f1019a061c01580dd28322e3c879933307fa47b45c89581291a2cfa057c81304b60f8440a880f0072052c05781530502506406ec80f07c22e5c56a81c307d203740ff415380720a140a982fd95a6071c564852b06ea0f8401c80f115c208e45728855068a08540f68492850b052c1f08815101e072c56e9419050a29a41f442e383960b5e42a83e1102a0a1456e40af85fa052c409825b07c2203c01c83650a9202bc42a833b05ae071c1718b7117062f1c5508b1485c70cec1f0881304b60bf40578855101e052c2a482d7038e03c4015800f0b06174c0e681a312d243bc52a82e317a22dd458c8bb111d6340c59092b485c7215401c81cd0346174c986878b14c24e9a16bc039172e47bc3c5959117362dec5b49165265d02be19d880f029615240f083e100720d9429280af172e2dec2ad8b6920b20ad44c988db05c502be1f08865038e151405782d7161515160e383e110ca2c2416bd41f2b160b5a057c1c707c221941c582d7029e02ba16bc17b07c2052c3d08865101e15244098815001e337487782d721e21334379897085af00e48e1881d05ad14961f08865101e1524402803917862dc45e091ef17060e2c801832d234a507c15c8ba085af052c678873b1f7e0b5c7cf42fd8a4a15140bd880f02961524409825b07c2003c01c854d1fa63f742ad856117da2f0c5c181cd05fa2a545e391a510aa152a2b0ccdd21dd156e2b080388a9b203c0a5854907c200e42a6855b0ac331fc5cb455b8ab615842cec1cd034515861f0803910aa0cec196455b829605ec843819d025515360d6818d07c2204c4078f931ca2028c08d91111106222446a88a71236073c83883d7208643c4421875327ba068a2a2c80f029614942a483e1102600e42258eaf10662c345858b190b061e2c7ee83d72086133458e91652529150e1f08a468a4b204c12d83e1044204ac1f4449390ca124c078802b06361872266c3e110aa0b1a262c847168d02ee05d92e701b912c62b58682829f00e40e38b09029e2c62225cb15038e2e4a201d42b161d019e0338b0e87d747541e081870a050f8e286834c877307345bd438785220fda1a6c5950a8a0fe433c944085731ed4165802b229e130c4c885d10b4616842cf85d50ba623b4490816f167a2dfc5c191c50a460e0c5c0416f86ce36ea0a7c7b5069a21542c681c7162e053c58784f9229e130c4c8859d0b3e17542e9892116222c542cb8387160a30dc589841522c60bbc0b783ed210e0ae4a884387a38a2974589414f869a21540e38b170b1a1ed41658061005602542cc835f160a0e4c1c38b150bc248640a78659162217548b38c5d079e252c3bd866b123a544441391e707da1ab40c88b12870f071c3da878b18ba28e4588435f93be276c3da826119422c4c274835f13da2c521afc4e90b32163407f87b5059600ac90c8b110baa459c62e846d079e25244a5877b0f0219b4490891d2a220fb40c884890e5a1abc26084c51122105c04f80f2869b0d341f18b1a869b1554aa3432d835a004c0e68a9915121ed4196834d151e453c26189910b4616844768a8b0ed60d9c1af434d835a004c4338865039a2a241968a990b1a0b2c015817b0b320d3466e8a8b02960d9c96d8a950bc2544468d877b287a02b4861434d8b1a0b2c015817b15120cb466e8a8b029601541b392db287a2a5405683f907b6156c548432d87162a2a177c6730b224fc2163c8651082219c407800f05de152419d82c705de0e242b0814f90ce205440794c907da15240a5833b001e0d940e387a116322c243da858d01260c145878d05029e213444b8b110baa459c4a58955123a2414a978190860b071c26185d516220bc606a812a85df0e24432803906ca0bbc17881c70f422c6458a858d0f16174c19d8b090f6a430c9d384c30e7e206458742f1972e0ee4177c865035a05ec1e0801305de47bc5fe85d30296337417342ef835a004c43283c1078643c41c4942700720d9417882ef16ce2e0c59e858d0f162692178c00f06ca2f0c5a585d30b060a841ed89031a3a25c2177c03910ca0f040d68013078643c41c49427001e0d941788b7116761e2c15093b712e2136417742f180720ad41c4886507860f042c681ad002643c4a13800f06ca25c426c82ef236a0f3c472899085df06b4009867300720bbc5b88b6b14663112177c58d035a004c339803905de152c19c8b4085df1ed42c68039035a004c432800f1a0a4694576814b28da4b6c2f68b47175a1de45db86ef131d0b1e2cb852302f60f0c0cc806b0256093c114428590ce20144078865079a148c0788ad5038e2b2416391272a2234cc3d1868300aa) (q (ReplayFast.packedGroup 6 0xe407882e5068606fca3d84ad254a1ddc53b406b80223abc1258afb156e003c03582e5241101ae55b819b00223abc078806b0bf64cb2035c06b00223abc078802b009a1872035cafb0f2a004412592a11d5e17ac404824f1036109483c840101e200ac55b8251016205ec070800f0486522c35d87ff11d201ac2bf890d24e61282121cab7002254020a4c011029209241f4819d02920c7c121926f1d5e0114078802b05e647d44fe94a724110c7e1108243001e00e41a1831f064a0cec40e92091d5d0c961f4831f8292092606580f10056024c45f842a848705240cc80f10022291c0cc85fb0ecd052607082210291075e0078d4b0071070e07081498496096a070c0e10492052411383de8293075c070814902f605d4249414983860384008822b06ca05220e1c0e103ae0924008822b06ca071c5858b19163a0e440e18a611d5d03860eb831f01c205ec0bac1bd05224eca070c0e102ea075c1218011080d038607085ff063e0a3c393801d064a084a070c1d715f61f8c0078011063e121c1bd86a501c20c949d983c4864b0cec0eb417582ea09240088227181905d60078afb02ea092c172920903ad05d618f86a515f61f8c078802b001e206c31a860502e90c7e0078afb0fc6213c1248011063e089c19283c3077604ac49d4325801e2bec3f181d7063e089c425926b15f6003c00887e3109e48a4078936703ae0c7c10e822710961ee42bc857d0056197419285e11a36056c4fa4325829603c416182430022003c01c8715048203bc5968469064a09bc54281cd17f90c960078b3300710c7e00781d70022092c124875d07c22e540e684e7152d075e22c800f01e2075c5dc8b2a83af1164078831f064a08dc0088afb049608ac015800f007213340eb8b97173647b40c383bd0f620b940d383dd23de0b8410286b2899b072c18fc32500221164115803906ca2b845698ad515ca0c7c15a8ca715a10c9622c84cd064a124c33582c703962b845698acd1fe22b92192c4590e4e005405b81bb121e0c949d944cd802208ac0eb8b9716f62cfc5cd81870b1a3fc433593b30927092c007875d075e0f861f0906d20d61cc47ec40c38076030a070c0f10056003c03080e088972e3c5cb891f23dd101e75780930451100e078802b001e2d7a1f0d4731fbe1cb439d8fe286d70dac5cc43b38c16180c30b8a16874f00d445943759f6221e47db42e785ce2e52189cb15038e47ba184cc3316e50bf642a882085eb03c401583c7079202c450042eda0a61cec82742e58b76207a171c1990b5d03ee0d88bf481f303e400480fa85c31e543cd843e85af1a9437242858eb6146a140c8430e4909a6134873d074d09a6810873b1f6107fe7da90290e6a40c20f0c80b05da37ea0a9c7a310461c520a7c2410e4e4be209ac6912b9902e62b68527164502be23b802e801f2bec1f0800f076602bc00783e1039a291c19d8152815f003c1f08a47001e02bc11583e106ca052400780af049208ac1f0880f00720d940e38b0b163a0e4458c858d039a070c11c81a309b204d4225400f8172053c1f080af0456003c0eb824901e200ac0e689750345075eac8803906ca2dec5b48b9b056a0bd46d0414f87c209a4007d521064602bca9083bd0656090c1f08805102a003c19d814e8387321c18a89b10b4630ea0a7c1870bd603c4114831b029e011c9c19538829f03c401591f507d242fc21540b9aa462154057824307c2204c4028815101e03c4007834502f61e84a0f93b312e2053c42084cd015a02e4250819b132a01aa05cc03919ba02e428d851d103a437a0a7d123068903761e181bc815f0f8406e80af076503364198eae815f02bc19d80cc815f03741f0814f151a2dec06680af102a203c078802b00722da415a81c310aa2e5c3d087b509fe075ca6485490b2e057c5b090e7287a02b47d141d7a3de156c17241c396d22dec01c836515422e6a0a7c3e101ba2dec06680af01e200ac01c836501a218742668b9b029e2a845b4414f87c203745bd80cd01e200ac05780d10c3a13345cd87df071203545c78ca710ca2cfc475948d1721033606e80af07c203c401583e9148e032c06880d50c3a2b5444a8389029e2dec0668b9b171e163c3ef8ca70baa2cfca468b9115e653dc1d7948110ad053e1f08ad5101e00e41e08b9716d21ed40e183dd23dd03761f080dd07d202bc07880dd029e093c1f0800f148e032c01585fb0d8610acabe414f81e20f841a240dd815e0f84078802b01ba0cec0eb84cd029e034430e41d790aa0f8401c81cd065a24ea06ec0af01ba0cec0e38b1d0b3a093c1f080f10056003c0eb40dd838e02bc12783e101e200ac00780dd16160cec0e681a303af482406580d1034e1874361861326c20f1a06ec0af06760e440e3824f07c2003c01c80dd16120ad46d08eaf136626dc06a88e712a22bd4189839903f6100c04a822881bb093c1f0880f001e03740bd80f1005600e45ba858d047207345b881a30a9223f485f82510942081c1e340dd80720d9455040af83fe0374057881304b607841f08281050a21941f48a69148e28340e5912d03ae329c5698ae10baa261cac08314858f163c2c68ae0850b301461c803906ca0ad40e582e111b22b92140c4e70b3907fe06e80af1026096c0ff833b1026096c06e81cb05fa0b5a0ffc1ff1aaa30e401c92db05c5) (ReplayFast.packedGroup 6 0x354153823303821a2403d871f0bfe05fa0a8c00f1f6a3a540cd80ff02a103ce0078fb51d2a40a40cd80ff04163764079812902a3408c0a885750e7e0752079c00f1f6a3a549fb88bb112609b4031819b01fe38ec04f8ae901e612ec0d8900f05221c9442190328417003c0388fb51d2a4fdc45b88ab0256082c1eb900f052210249128f1c8417003c74a93f710e6232c1368cce8407088c0ff41d780be09bc33341d5838e072c0098ade838709bc51682ab00120c44467419b801e075481481c303ae29a40cd825f0d0a1a0492590192046376421a8f1d01fe08747ad805f28c9075e00781d5044e40a20eac00f1f6a1cac07f8e9503aa4d8c10d8f5a83ab003c6ec800f1d2a01740cd8f1d006a3ed439580ff23f20e9c4559023119a544c81987532061070e007875b2065066e007819b001e070c534872b01fe088c10a90291eb607e480c83ad21e5070e0078fb50e5603fc1228f81044237640078223042a40a47ad864f00be098c9af419b844237620bfc00f085210e4206901882ef17ec22c416d9eb609bcacb93b482a3003c8194149866a00a209bcf05059a3e8a078c01110cd02e62b780b881cb003c0a8843681c32a943e1836a819b003c41e8777292217e2035c00f04bd016e00782588073165c4af81b2806703944e7400f82fe033403580f10056070c068861d0066052c0b6806b019a04dc0e180f1005647d436181d700b6003c01c83430bbe1cac0d6801101fe2bec40d817706460d140c680e104ce02a415586fb01e5038603581c301e200ac019814b019a05b48fa86c300b6092c07f814901c2003c7ca8dbd0d263bf20bbc033029605b403580cd038603c401591f50d86075c00780390bbe032c068889501aa00440a480e113de1baca008a0102ee1314133826d1e8505de07883bd068905b603581c301a20334078802b0c3a0c6c4cf4137826e00cc0a580cd001e00e42ef82f314a504de03581c301960354068803302960334125814901e200ac007816d17720ebc09b831d041647d4361416d819a01ac0e180cb01e200ac068889501aa00cc0a58011029200e41a2819f234a33a430e85810b2e0e240bb8249019a00cc0a5806b234a00e407880610ef2507c0b68b4916962cec15c8b4082ef17d45ca416d85422e145b98339179100ce01980cd001e03c40b68bb9049601ac0a4802b02fe070c06880d5019605dc1d781370646187209bc18701c2003c09b8229033626bc0ea898d14e10756078802b0a2a17ec376419b81e200aca3f89ee82ef01ac0e180d501a203341258149001e514c0cd822926fa1cac186824b00d603fc0a480e1001e05dc7ca8dbd1dfa3e2c7a1862907ce080c21a8f990ea23e3a0bbc30d049601ac07f8149001e093c0bb8df703aa3d9a127cdeb1ec20756131805f2211066e0c380f100560c8c105850282ef18a4348800f002201ac07f81770d6e1fbc1c0417792de21dc60388d303a20aac1318efa826f0ef414a403380660cec0b6403382da0c34125806b02920384078802b001e00e47648f751b8a3f7c4c58033049e035441486c3165a3c2409b82e9006a299c7e488a907ca075474140338292003c0358dc501c23dd412580ff04b638bc10a8223014600cc7a58fd9017e4e1c8f9416d82da0c14066817700d5042e054810a82ef03c48738afb04960044015800f068a066c90482e502820bd447e8176860b05b400880cd00d60524078802b001e0d143268ce90b2e3b245fe83d71dc2092690483c7034e43ec4e8416d81e20184066824b002201ac07f8149001e0d140c6941f2b1605b4775926b1dc236a442582490d2605fc75c424980b6017c9498eba82ff01ac0a4824f025505b6066814900d603c40308afb02da092c2fd817781c203c49968bfb02d505b600880f1068a05ec85f941f0bd6092c070802b001e148ca2488fd0b2e33e49a089e10c9a05dc51f85cb025604cc17086ab17fe035438090b919dd03360088a47001e00441258d950b1a03340b68afb161609240358149248605fc9078b170fba2bd2124cb0d129225346fa8939190e2c74a24833b0ef6474c584417f867605240b6859715f601ac0088d95019a2c2c01c8b0d001e03c458494710f6a0ad41c58ffb060a0f241e2835f161d05b600884590702033400880391b2a2c543c585d300d605240b68b090f6a490c9d3416d81e2033400880391b2a163458a8b0d161608e458e80610f16174c0358149001e28249b386e702da225c0bf8af50fba344453b417f89ba154c9d3416d819a2c540088b0d1b2a00e42c68b0b04722c7400787bf02fe01ac52e91b116222c5c0b684f30b3214246b791d6819b00440664243a4c6068e92c839881630594411816a80d701ac0e180b100220fa47578a99151a1634545800f0346522c544838b00721dac57d824b029203c401581ed03de088ca1e8a8506722a542cb94490f2a51c420180ad1f5502c60a4800f0162046c9c940b180d605240078d99024238ba035c01100d63abc1278149156e02c417991f501e200ac12189fd01ae003c01c85df02f6067c2cb858119d218740eb806f0712043c1918a8d03462a645458a95151250f419c8a8484870044127806b001e00e47578149156e02c417985df0ef605ec0cf85990b2e075c0878a91152a452c54740b18022093c55b806b1d5e05ec1258afb001e)))) (q (q (ReplayFast.packedGroup 6 0x377a12bc00f2071093e0078ff2849b003c74c424b801e3eea124c00f202508ce00786170992466a10fcb970ce62e3210cc00f04ad053e881814e82d34c240b44217801e11bc38482e112ed082e0ed861c83af003c0eb8c511da907fe06a8ab683af075c75882cf1e19075e16c931083370ee4545414f8c0a214209cc6191141044e06a826481d31b6402d40db8fd24f7a055c00f0e56000438780db0e9e1d4c4218113081202ac44680e91d22408471b8139042a3d5a074c00f0e1e000420480a9029e03a470f8e011c724fdc11088bd1b26250c8ca40e9801e1c3c0548483150a03a48c28a0e81d3003c07482711ea5053e10a80008157003c0548fb31f623eb471384831cf222340a78f47042e36fc21d80aa829f0a0c5424113801e036c42187530e9e1c3c000872b0152044c7d98621001e3dc47d68fb11cf209f454280f5042e3d1c27d89408227036c3a9874f00021cac10a800f029e3dfc73a8f3f1efa044c9b1414f801e0fcc12e804f0152053c0cd8d311ce1066e00782211b69053e007814f20423a4c08989072219053e00780a90d22188432795cd02323c2c214847b1d22289c5ad40db801e000439580a91f76036c7c28e99001e32bc69888c31bbe445410b82252b31036e007870f0e56102471f8e990446085481781391ebd000600780db04b21c3c130806b10561cac054814f051a063c0008fb71d2e3d740cd937f2055066e00786850d021d6c81280e908f611fc925901a8003003c395868b03363994738865301921be40008a9f12f1066e007868b0e5605fc7a3819b1eae1d6c11e86f9127e09320cdc113097a1bf4155418f801e40dc74c8f5f02ff018c3a4414f801e036c5b1870f029e2bdc427414f90b2036c387814f10a617340dd8eae829f21644b240db801e2a1c007806b00220964059817f029e1d7c75794c1048218440c7800f01b6005c0268b5881b7004406d819b02a206e20cdc00f05960b0c41e85fb0161063e0078ac100a21f5a0a7c06b029e02a4342819b001e0a14a6585171f763c8c81b901f08f6063a0cdc00f04b201ac5b180b3029e004475782410d121844367923d0d0a05fc415872b015207fc23d81d703720b0c113821d05aa08640cd8f0083af003c05482cb03ae082c78f41ff801e41e498d92a5107a03d40ff82c08407003c17e417f801e01ac5b1814f0e5605fc34286cf04062154a1084b48407003c12c80b304821a240548203043e0b2c0eb90251e3e24c4105421fa18a09020ebc00f01521a2c008825901660b2c10f820b08f64c6c1a080f503ad087e00780111e32382c565420b8c564dcca074203801e0a14a6585171e4640dc425901f08f61a2c842804305963ada0bfc00f00d60964059875d10aa0904008817e829f003c035820304b202cc386824106561a9ca3a84d30af2108c425814f0eb608a419190d88407003c12c80b31a0e4c6a0ffc34103af46bc546419b9de61af478f417fa18a05461a083e881f7004442f40a98022003c819815101f640c40bf819b201e02a41498fb51d2a3d6c878872b0e9e4d8c81440a9801e05fc0548151039629fc19d80fb206240cc0cd9119201d066e00783d71f6905fe0a880a9151905b604f806304da53349fb4151801e3ed40878e94824b002405f40fb801e04946ec8fb5024203ec3738223042a07fc0b64125844203ee0078f1d1d2a3ed413a80fb1bb2049481184bd0e6e544c46788cb180e24fc2d39374824b003c74a80fb1bb23c74035800f1f6a01743738125115222ac43988cd053e544c0eb8f5a824b003c91281d12052532c80c40fb801e049407d872b00d609640598e951f6a09d478e80a928ba054480c4125801e01ac12c8fb51d2a1b9c0549023022612f409292831525049605980a9263503ee007806b04b202cc7da8e950dce02a407d9023022612f439b8ac525064c6a07dc00f1f6a1b9c07d821f03fe04920a8c27303a104960078e950152043c54b40fb801e01ac12c80b31f6a3a5478e80a91eb6018c14f88b711560744a2e901881ef10a41ae40a9801e3a547da80a9206203dc7ad830f116e22ac0a880fb1e3a05fc1148125001e1cdc81194cb03a240620bfc00f01f6054405490311f6a05fc09487372045054600780f702a23d6a07bc00f040603dc74a8fb5015240c413a819b1691080e00780a903af08740ff415182a2097a07bc00f01f63c7405480f703fe097c8188fb50e6e408ca6590191d2a08747ad830f271e22da07bc0fb01ee04960078f1d02fe376401a8fb5015240c407f821d1eb60abc0e581d681ef003c07d817f1bb2096412f80b3015240c47da8b631d2a066c814822926c204941469019201e014401785fb01ed05fe007825904be02cc5b1819b012610ac2fd835081ef004407b40fb801e03ec7ad8151801e02a4101800f1d2a02a481886531f6a03fc46040fb92ba003c054822303fe003c05490311f6a3a5407f824512ce3e0207bc3d701f502a600780f7015208547ad40f7801e02a47ad87f104b102a60078fb51d2a02a407b8f1d04b2097c06a815114b200d40218dd9267640620a8c00f07ae40cc807829105ad03de11180a881e718d44f240a9801e3a547da826d00c640a49fb88bb112603fc0798f81015203dc25d864f21ae097412c804f10e6232c44088b721ee066c19e900f02a204a46ec90331086) (q (ReplayFast.packedGroup 6 0x2e121cbc3af1086092a198ce2906620d7ea0f8d548663019c0a4835f16960cc42c58b87071a0e5c27c84e3179228ac5dd4397a39a4d221afcb4b0292175c03382a1179228ac5dd84e3082a4d3409689491762248490b8275134d0cc61b48b868293019c0e581cd14262f3c5708a99283e2e1c5a5814917760cec5ba83311792215435586e517622f0c8a5884d0ef6287c66c43318662168c2d6914d24b24712198c0110dde288c5d882a109c60cc44a4934d17d216845e18d8522a208fa198c011054224848e285ab1b0a28dc11f414982f642fc3f18a1323622f2490485fb037a13e42dd85c70c260e0c5d885cb0b8e284c2f489d102562ffc21180bd0b2e135c5e188430f19019e19884ed174a0d7c5d383970292019c1988b0f09da07345158a8e86bf0044276806713fe05243728ba10b0e0cc458792df16d61ed43558b9d0bb247045a0837710aa2df419c81b90d921c6450f85b70ef61e5c9d3957709b2133c681429780220a5c124406780ce2e8a0a4c14917510cc60e384ec80cf019c54781cd09d9019e5d2801100ce13b40a48ba906622d04a0f8b1e866305245d4952309da0a84198802916d62df457c85fb056a0b041af48578786214c14e821505910cc6198834115ad0526276814917490cc60e584ec829300440e38b1f10562c3c0a4872b10ca2df41988ba706d220ea198c58d190e26dc4a89167173a0dc49044149802205243d8858d13fe2e8c5be8ba7161e321c4d98939066208fc11c81cb17421f2c56b85e10ef605ec68d8549299242fc93a82510df24f1a198cb7d190e26dc4a881cb15ae45445d081cd17d22a3c4ff8a6911d6340c5ce4149802220ac3f7839710c22e8c5be8b0f07220da40e5833704922b5c1988149078d1f5600888b9247a219c17c80aa872f2c3c58f8857072e2dac0a4cba906fa05221cbc01110ae2ea43ea858d0bae27fc3f7830d072e4ad496984d904760cdc5d091b91565215e42b8ba110b22dac5be9467102921664ff83c111fa0734547485796fa1e142c689ff173e4f544d589a9039a254449c8a8f1b024d248e98b9d04762dac1e08ffc8c37252442b8bc91252284c0e581c715c22c648d294f71812052c1a08bbb178632746c085d30ef6228c5d88533179e0fb430d48579426459c5d881cb038e2b8458c921929ee35345e1484d885211ec1f786930ac11d5e3aa87571049211e18882d7086a1532242c55b090a0bf241ec011167d20ee0088be6906700445cc44ed80222e321d3c011172213b45ca42df84360a6212bc3a705be095a410c821103d209e00888f2904b158412c843504cd208e147805a90430b6c16c8eee903f3cec20182dd1d7120760088b8e903705f487f423b965208ec5d141518022054240cc011047e0b042d24815868200a2409c0111449203e0ec81dd01d120360088b9685a30b447df43b3905a2c94128400f801e0eca404c00f27c10dd600783748bdf003c2f74677801e19da134c00f04d120160078b6285a7003c16947ff801e2d923f8c00f150d0b4600782d08fbb003c5f847d7801e20f23d2c00f13d51e860078d688b0b003c2c2478f801e2aba09dc00f027503d600780f483ef003c0fb478d801e24ba1b8c00f06e11e060078a748ef3003c5074777801e56323b3c00f143504b6007812c8e93003c5254725801e285a38cc00f14611c560078a408753003c1d4402d801e00b2183c00f060d00c60078030872b003c1ca4593801e164a18cc00f06311c26007922c8697003c1a546ff801e1f5a37ec00f15811bee0078aea8137003c04d4277801e09da086c00f02190ade00782b68973003c25c46b9801e1ae211ec00f04791be600791c686e7003c1b946f5801e26e2379c00f14e51bb600795628b4b003c2d24359801e0d6212ec00f04b91bae00786fe87e7003c1f946e5801e22d2371c00f14991b760078eac8da7003c83e46bd801e51e235dc00f14911ace0078c168d57003ca1046a7801e1e3a349c00f23f90aa600782a88d07003c9724681801e3dba333c00f0da5197600792aa8cb3003c8a0464d801e3322315c00f0de9186e0078c968c33003c70f460d801e3bca301c00f1a7d17de0078f588beb003c78d45df801e40322edc00f1c65169e0078f528b3b003c80e4575801e38d22b7c00f1d1d15b600790088ac3003c80f455b801e374a2a6c00f1f5d15160078fe88a87003c80b4527801e3d52292c00f20291456007882689cf003c41044cd801e2092264c00f1d211316007901a897b003c81244b5801e3eda256c00f1bb5124e0079034890f003c8154483801e38f2234c00f206d10de0078e96884b003c8084409801e3fba203c00f1eb9100e0078f228803003c70b43e7801e3c5a1efc00f1e290f760078dae8773003c7f543af801e3eb21d6c00f20150e9e0078eda8703003c7f3437b801e371a1b5c00f18b10d960078d0c86bf003c7ce435d801e37421a8c00f20410d160078dd68687003c7d9433d801e40b2192c00f1f710c7e0078f208637003c7a34311801e3ec2182c00f1c6d0bf60078d9285eb003c73842f3801e36d2172c00f1c4d0b5e0078dbe85ab003c74942b9801e3992157c00f1d190aae0078e00852b003c7bf4293801e3dc2142c00f1b710a0e0078d9e84fb003c73c4273801e38fa133c00f204d098e007902e84bf003c7af4259801e) (ReplayFast.packedGroup 6 0x23dc33981d5151a2ac441c858703fa07741958279034e06a439384d309ae34bc2f8841313fa10f41f68a5a84f31f8c0dd8843296a34ba0fec011006a034c47b8163107a05245cb806703aa2a3441c85871562548c33987e30bd207f414b86ad142a52d428e8d2f09aa16dc2e185670af6108c210851515e2424c7c68f6304f23a8214bc011006a034c47b8163107a2e5c03381d5151a0a8c558952316d21ed42c886731a1d07f6008803501a623dc0b1883d172e019c0ea8a8d1072161c1518ab12a462da43da85910ce6069c0d493890b9616ec03385910ce61be43bd87c7133226143a286e709a634bc2f8880f01d2031401741d5802200d40b1883d172e548c033859101a623dc33981d50476161c20a843d07da004403388f7172e2da4377905715aa105433992090b760a5c4c889991242261493181fd10390a5e008806711ee2e5ca038b6883ab004401a8b972a462da43da806701a623dc8a7803514ba266c4a88067073220720cdc9211232261492f41638022019c01a8a430b0e1054069823b07862e5ca918b690f6a23dc3f1941f15aa4a5c9c0817320ae0bbc4cc93b90dce0fb448c91ef10a60a7461485e10ad215f43de820700e2151c936850302c6014c5984035852e0cc40a480d3006a0f041e1884303aa019c17d894d1272072c0cd42fb89f207341cc8be9152a2eb45a3929d0bb22eda0cdc0670ce616448da8b7115a20d0400893a3047d00d614b8331019a019c01a836700520c2427c81cb03362fa44a68939066619cc2c891b522462b420cdc1cb09f219cc5058add06762dc41e7946d0db22b0c30e40358662052406980670336033417d8035071a072c2618b3b06762b32261c2fb0396507ca908ad083fb035489040358292034c0ea85df05f60734111821d044e0ebc1ef85a706ba0a8401a805f03fa22ec440933485f70a5c03383310b22052406980cd071646d42ef899b039a07541138951075e0bec1508abd13d22d1a14bc067019a034c19882970612130c2a584f90bc2148c3f185e90b460f5c2d691cf0e8e1b9c35688530a2a15a42be879b24b60d0a2d6c4f9130649a49cf45a380ce03340698331052e0c24261854b0fc6177c30789af0062181488d86868a9717841c483c10786152c59d82a109f20f6c0e588ff15a2165c9cf454b89f2501c1e78991133a072c2d185a111da24140b783db00520a848a88acc89870c2419887e3019a019c1b3802922a21e7c52787250d5a00441ec912d0baa1f6a184c14901a6075214bc3310292034c033819b8ce607520a4c01101a61f8c0668067117205242f089d5098608fc1ca819b06620d9c13182970e11066e0088b6911ee2e5c15a86732001052600887ef029200443f188b901a6033403385ad0c7e19cc184854b07161ae43498baf07de0e648a5884d240e40ec4a4877b14da052c1a083c311c62aa4159819a8c7f130c03385910d721a4c8279405236a266c4a88399175e51b48a645ad81a6130c3f1806711ee19cc3c080670d26207482783ef23dd130e3f1865d1b2d0a5e15a830881a700443f780d3029305245cb40d38022470496f80cd2b16215435581010d26019c06985612a0e0a5c2d68b71175a1ed427784c28b5b0044355885507de0e7c89686eb24110a5e00885610b2208fc14b85ad07de207419c8b6c8b5b51b48f78b71175a07342778a95079e024c369410190aa1f8c4ea802b0dc9034e96f86ab10aa0334033946d020213bc06991ef16e20d9c3da80290987287c225c77b06c5040696f86ab10aa033440e8a0316da0d9c3da8029073e287c364877b0f2e4e9cabb84d90ec1034e42a80d306ce452c5ae802881a700448e092df2b161aac42a8b690f6a034c11f844b073e24a437588e3211e482456a40d3802227e442a81010dce1c1c380870d0f3a161c06984e68203004442a89f902022a8c375857d036d066e5a48adf24ca2dca066c01103360e741988067019a2e244f985ad283e2cf42618b810bb22e1435586e516fe2e0c6ad88148bb319cc150885d2781130e19d8b670f6a1f8c4f991b1170a482426185bb0b8e17541c18b7e8b5b30141ce458780222e422afc01115a90e760088b7a851313f48bc41f583ea01aa066c0110fde019c2c585d7019a2dec5c28331229a19cc4a6894f127226148da8b6729da426459e86e70739033600880cd033502ae3a580aa819b00445bd80cd0662161c1e085d916ce0a244a98b80851300445bd87b50abe019a066c5870bb2019c51d8b8109c60cc40338591269225544828949124203342c38b3d0b5a105490b89a704ea0a241ed45d98bae019c373870d1702138c20a934d129224844d385ad825a2dfa2c3c70f07860a7489191af043627a22afc4e328be08fc075c34118090336008806706620db411f8369019a0f041e18b67039a1ed4462855f025a25ec5bf840d09de32ac9d48b830ef6539c60240cd80221fbc5f0836d047e0da42c38b81019a0734462855f0c3903362eb8067269a253449c80110fde019c19880eb17c20db411f83690b2253043379095053a2d9c11a87b523a64ac43bd8b8303d6081c30380cd10ad161e52180110fde2f841b6823f039a23142af850b157d03ae1b486e70e1e1c342eb8067167a2e042718415269a252449092570f562dfc075812d118913b612e82190c7e1b6a267c36909f2))) (q (ReplayFast.packedGroup 6 0x507c5e840db86d22a82069c035194e2c62011c01101a6008c4328035163200441af8b96806b00444f8402380222e5c6c78a130046276436a92470f41008e0088035172e036c096817b066a45440118bc31bea160c30d8e28825b004423c40db80222e5c66c809a806b00445cb80d3006a21945e881c71632036c2e985d517862ec436c84e70f3e052206dc011170e2f2403384f9172e071c58c83910fbe162c95a8b75077a09241998cd8806b00445cb80351b1d034e0088b87073e036c42a80d3172e2f443ef81d51786174c2c18185176207c4033914b09de1dec95a86f9025907c60088b9703e22f420c2c01101b62e5c42a818483ab2e1c06d885517a21f7c1cf8a130bc207f403381d50dce1c14388870b0ea62eec17085510a2a2ec4630861683fb004406d885501a62f445cb8a1307c62ec40f8c5d5213e2eec26e8b87072207c44a485ed039a0b1c8d48a9883e32e1c3ef8df50ab22f3401141d580222e1c06d885501a62f443ef8b971426162c0ea8bb10baa13bc95a8b75077a061c0df829d05360dcc108823705c107560088b97030b25f471440db80220e7c50984e7019a036c382870b0f3a36540a4c011170e2e5c5e88cd9072209241de94550862093a06dc011142603341cf86eb0ec213640698b9717a2036c0338149176229ec71441498022162c5c387df172e175495a812da3da2dd206dc011172e144c71440d39b1e2032066c011073e1c3c9b68aa323821a9c98280db0f7a16dc32e843f046e2d4205dd27100cd02b608d824a8003004405d80d3019a000411f81fd015a20cca338b68815b0044000823f017602b40fe80670b22034c06680e1005604b40bd814916ee0e2c3da82b5039a2a6c049941f11d62d345de833909c62f141a58a6f0b2e4d045d99471081a17542a2837b087230020a4c5550bae45fc4d581cd12a22a249a688eb16dd04b622e8555045d000606680d3017604b41e180ad000205441a08b3503d61c540338a2b03fa06140a4883303e220742c381d5269611b4373934283ab0044033883316d22b540f8881d0b0e4d2c20a8949126a248469085a91b0d061606980cd000207f40568151017604b41a081eb0712019c0088be10bf60614065842b14be13643ad822903f60524008883316d22b549a5919d17ad06166ba806a825b034c066800103d602b40a8871501fe02ec03390fd03fa07ac1a0812d02930da422e412d8022162c4198b6902922b5440e85870bae1ed49a5817308da0d8c20a89491296458c3fa87831242247424691fb24ae02f404f86e700d6030c9e8875919a5000600881d507860e2405d8341166a00040c2818107d2087c11d812d108647541cb826d04bd04b610f810d096a04b4136840684771de421b421f8dce0434096880904ea09bc17a412d83ba086c4e8400183fa0d040ea83c3071202b4033812d03f6085410d821d0002063c4df82190d3e1b441208015250d063e3bb87590bdd000600880bb015a034c06680670fe2016c000875f045614440db81a1045e063c419821f15a9063e008818f2259087e3ec892b17ad063e1cc81cb12922b8c476927a825b07541e180ad0e5620ac0f5821f025a02a43f88001010208a4324818e825b019c0fe8591068207541e18389017602b406980cd0bd2087c40287f100b60004035822b016604b43618529034e0ed42f2860723ea0acc1ad88f1127208bc3da87cf0cd6235c114422f802230e45b4421f815a07541e18341166a1b041f990bf048107c6008896110390756056834103e2087c387829d0e1e06fc2e688530f7a1ee44eb9095042a081c0ea421f802202ec056958b04920ebc11d8425166a09d415741f1802202ec05680cd0af615f40c2821f2b1609241a0823b10a607c43f581df03b207744028381045e1d54340423b80ce1c043a9874b0e9e02ac1d686670bbe29a421990f30ad907c61a088530fd61b3c2ef822f03e2085433485b8845f019c3338759075a10cc21d856d06ba531c096923e843f06040c2857d0af602b438789d710a61fa43678c1f0b7207c40eac1f711f61b0c00040bb8666004410f80d3015a07541e08061213a2ee491e87d505f21d4c3a780a90fe20d0c1a885df017643cc2a1847f07ae207210fc01100ce034c05683a103aa0f04335833300c242745dc923d0faa0be43a98be30fe217bc05d90f283fb00441988b9683ab004419980e082c71c34a604149802213ec2718a8d21fa161a056c01101a6033403380ad0662219c0a483690f862f845e5816329162dda0b1c67309f207341e78a9b0ba2174c0e58bc5137a2b8a056c01102c62da403380ad107a290c11d80d3106623dc5cb87b5229e266c4a8934a82c702b441e80d3002253b2056c0ad0293034c41d40ad80220984069883311ee019c070858b0bae13e49a4894f130a0524056816303aa530417341d580221b9c3658b968293004406980e11066019c47b84f90b164d244a7898502922a340b1821f0e8d058e35686b514fa035440e41498022019c069883311ee13e42c59349129e26144a4892101c203fc26385870292058c8bb84d482930044373814882c7004403384f901a620cc2c59349129a245c2098163043e11020b1c01100e608ba0a4d1cf172d034e0088035172e548c5b487b501a6019c47b90c1002200d40b1883d00ce05245cb859101a6) (q (ReplayFast.packedGroup 6 0x1caca1980c10852048409a40c988ea00a40e1875901521d4c39582d706860c6c25a812328660a4c13d80c88247127c09141d385ae101c1a14119838611d424f850d00ce0d7c3a9839104de08f423d875901521cac115811908c603243148542826b0b5c1798345050a188409a40c180ce43cc28b835f072212ec345823d01820b5c142826f25de251446340c18182500c13d8292838711d43ac80a90ea601ac0e18029053e048408a82e481931a2c310805f03a6032445b882b128e080413c429f80520b5c08d82fc83871cac07f85110a2643cc033835f072207e416b82fd0ab6121401e81c283f3017c14f834303f2153214fc26f2b2e0a7a23ac13301ea00a2231c2d705e60d14563828488830c0465e443d80d618ec0a844318eb203ea201c40307b23c22095c12b183200a20aac64f02a90fce1f9873d0e5e12d21f9c3f306211096302827887e71cc425e412782f60cb2088c11107e60c42088c127022209f2206c01d0659048e16b854d02460c44286875b00ce10e41a1440986420c2a203c4390a990ff640580f087e7043c264418f8eae063a1c8c4ad098a10e4243435f85e6149c21c85f68673118c2f78066866f144c033432d8bf62812127c52d1bc508e60f58b2a82a301ac86d82188113022403340db8836019a043c9e306bd00a604387a9066e021c3d48a9d13762a2c1c881510052093c53f80db152217540e38a8102f6008c2c68239062a2a544cb897f09ba178468d80131526187484f83fd05f1036e06d8022849f072c3d440db810e1ea40a88029153a2a2c3ef83910b1a08e46438a9513662adc1328939252a1dec89280671c32004c36680ab8df24822043c265151602ac19d80ab010e00043d4817b068200a466e83670ed60cb4873824e815746bc3d440878f5226ec00085e91516036c54a81011536008c8d788c50b1a021c54883f30156101c9c589a929820ce2203c17b0046165429185e90ef6531475994e702c216ec0cf91c310822f521f9c9bb0bd2021c548802302022a6c1f9834129890fce2c687a9271626a4a45833992722cda06dca8b0f5226ec2e9858307e61aac96f91c115220ddc5448a8500461ed419c802901b62a0c4e28a9287e72a2c3d48001153623148d787d902f616640118c790296336a1f4c6d10db203ea1f1c81304750f061a081b8802723dc1f183c103962b7c0e3801287c723dc1a08e5e829f204c01140138026026a008c011029d0f360088540865b004419643cb80222bd202cc01100b10f260088afe878f004425043c580222c9a1e0c01114d90956008825486ef00441bb43b9802230f21d7c01127d101960088064875b0044a7243ab802256421d0c01107550e5e0089580871b00444284387802243c21c1c01122590e06008950e86f700441e6435f80224f4a1adc011219d0d3600890aa869700445b44331802227ea18cc01113ed0c26008886485f700441e542f980220f1a173c01107890ace00883c8855f1acc832429782824f8a13cc01110c1092640284ab060d0656008958a827b17ac22c412d900a1dbc09687650d421d82096c0111002218208bc523022e43ba051c011129237d405180010259028e00889491bea028c096c22f1b422dea051c01115aa1ed42c6894d12721f3c33590890ef622744a5891d02e60fa405188f71456144c08082032342161c8f786ad103a16240c840a380222b543da858d129a24e43e7866b2112188c4a583e90cda025c051858729ee15ac8f340a380220fa43f1877b214e247456a81730f6a23cc2c684e9049247bc28f94d10efe244c20b80a316aa14bc0968a37225904b627490a3032202f409640a3802210a444e90a7123a05cc4fb89fb032a14cc2c480370a1e01dc40e887b10fa2dec23685fd0d5e04f43f086e90d2e12340518956849317842ca91250a2a544440e86ad282d08fe00889f884770044586422f80222e6a10fc0112401084604a806681c3004407041fd8d1e2a0a0f8c6a5070e09020eac46300cd06162db85c9099904b63568a7c806b02640334023806a2eec011880d1696284c0e681c703962a6458c8ae102f64824a7b81bd170e16ec2e385cd00ce00041c4838317a22ec41cc89491bea4a6ca5e954d1791036e00088551eee11d4364860481a746640004035901a071c0118b4b006a1bbc5e48b190976270406d8001101a008c50981cd03962a645708c0901d900d658c80d3006a008c4068b4b025a143c5d88d8917a22e1c1c681cb15c246941a0833b0296439c66c843106320e040a4c843081104b6714880c81a72c640698bc909d200d44068e29101a355440691a506820cec8738cd908620ee2069c0d301b62ec426e812d10aa2034509826720c6336438387010f3a2a0a096c0db17621374011880d16962f3c5c3838d06d20eb413388430979036e40681cd03962a645378ae081a7203458c803500462d2c5e8839b1b122ec406d80d3297a2e1a06dca130bae174c5e7834d1785034e4db89511bea20340118b4b17a236245d885eb01a613ac54c8d550bd62034509808702f62f0c2c1861a81a7284c5f485ed17860b1c043d219010d00d6011880d1696019c00084e30b162f441cd8035190216ac2cf8be4806b24844928949136a4d342d093568047008c1a0812c804700444068b8701a62dd401a8b1900462f3c096823f01b6) (ReplayFast.packedGroup 6 0x16ec38c80010f0a320c99393a907da1ab426c84dd0d1a2dfa261c21102650efe1c481cb22462b4a197c7bf077e1ecc1028771065d12d644a802f06a621ba256c35b07f2151a250c06719ca113a162c7750589126e1688188890b036c26840ff81fe530a23cc0ff2b3911d607f8694885303fc214413181fe1462014c131005104ce09980288887110c0144441888200a2047c08f00510cde19b8028812f025c0144083810600a2108c2110051035606a802888cf144401444658a0a00a2204c50b005104a60948028811b02340144081810200a2065c0cb00510346068802880ff01fc014408b811600a21f5c5dd24890b260ed83ea83e3066451f417583ba05d209bc137062104e60ee81f08043008409c416f871605ba0b6c40905910416082816c8467203c11944638bc619da230c76f0fd906462ea819088bf185435f438d8b6a0e3222ec6270c61116e40786f488ab1b6479e4203873e080a214c4290a35114e214859a881f10a4207440b8852102a033c46700cd114622f8066889f118403343ff87fe019a226c50100cd11262838066888f113c033444588a2019a1fcc3f900cd110e287806688831424033442b88a6019a047c08f00cd10862238066883f1114033441d8886019a20dc68500cd025e04b8066880f19f403343af8cf2019a1d4c44d00cd0e9622a80668107020c03340918122019a1adc59500cd0d4e20f806685a3107403342bf805610fa134c61113a509962fd89f484a7203c4e3423989b60d4a0e1c1db03850766210943e83831cac0784093812600a20dac2f9157d03262f186d9019104f630b825280cb019409e80650472015c3229313042a43cc08b81d9012a09a430b81b519ce02540ec8057022e493c879864526260194111823904d2185c132941905c21e5424781b50b260fb415f85790836110c0d580bd210200bc1d781c115922c44589858f0baa11b426e87d11b0107060d391f50d460d6c3af81c0857f1654233857f0702144c0148db1183109a6927806521e6165408b83a508b1099692780570c8a4c4c220806521e6165408b81d905d21e8c4c583a923d6185c15f8253891e1452127c269015107ce1678fa2836b15dc0c19081025506ae0f9812f825e00a2032c09500ae493c87980650b2a07643548cf9033e00bc0bd812b032f032c13241898bd21ef42bf4065a49e4544879809500ca08540c44065a49e454402b8645262643cc19d82e90852045c0ec80950fde09441118215032e04ac12982450196103467f802d09ce1454014813500ca16fc3f28617083a4c24a1a824f03720484168409986f652da04ac1ab012a026487940958356012c04a809923fd00e62918577007205e4224825a812b06ac04a93ed0332152204ac1ab009606d404a86fe876f3cbc16d905a836b06ac0da921483570edc110804b03561bfa190c32126ed0edea638097156d0ea6abf9418871b170c08b84ae86bf19ec4364135826a0aca18dd2090abd0c3e24e941285e337dc21c905285cb17ec6bc4149871a0c22076c4f5103900061878b4d01da2f2c1788bb309e6175441981cd0052071c58d81cb15c62e2418d800117be0d0417280950b322ddc0dc80e128e22ef415a809b0b4a1bbc0a4431b97a60c5625f8022861f03b45e582f1176613cc2ea8833038e2c6c0e58ae3194e507c5e98b8905fb0eac179c31500450bc641981c71636073401481cb15c605ec85f8a190bf6184c17840ed906607340148a691066071c58d8a1903962b8c0e6802911d62ef45d985d509ba03b403380010b162f4c6c48b4d194e2ddc62192b481db20cc0e38b1b1432072c57181cd0052144c60491b901d90b96419800129ee05ec22e42df83d6038206fc23701bd0a7e1b395468313107c0c48ced16550a4e70d8dfd27ee384a142c6b10242043c6cd4257903e208412b410982420424741427b83b207741d44267873e07ac33d827b0f39060607f826482bb1664033413f9fa20f6413340df8432016c30086090c2a18443d280df027e057447d8933091e54a4142812901e20602142c7a505be04cc06f4181986249ac22c415d81be1e9410c829902ba185414f415d8c2a0a4c3d28285002e007c0c0832c827f185410c82e502ba007c026813f05261e94196828585660a6a0aec05b04320b940a0869b0a521a742f485cf0c121854308849b11f6123c2f2815d050a20ea173c53f14410b9630a87a50432037c14c829f840e1b0a06fc05b0d8e016c10c86c10c2a184430480df01e2016c36080290d3a1e946be83b7052b3a940878fd085271e9422d42858c221854304848f01c109ee11b805a84df483c1c1423d861e3d2a0d5c06b0356016c059880502ee10aa100c9ad08b105d644a8174835701ac06a805b016606aa0fcc6730045070e146887e8383214c1844135a9460b9a091c0fb01350466232806680f7143403340758452091412980a900f601d41148253015200a439d8121068901d60608075045103263f1851480eb03fc122825301aa02a4009807500f70d0c18d8293294a09f203ac73b068a17dc14a82d500be1a449bd810b120e070443d807b00ea10a401b90f30a85030639584750ea6030407f85110a26019c11490f306be0e4411e81f905ae230414140c18452070c01480c90182046409086df0509030606484750052070c3ac80a90ea6))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac01580250bc6051c067849f0a8e0944042815b100205f4011807b0ef6136403783b308460b8413486e70ea6004c339939f0f92248c4c1899924762464152925f0b0d056e0be802b0f0208cc2df86650765051e36c825c81d7209c03dc6d901aa0972012c0e9088601ec012835b07f25444321879501d608cc110808681d70c241bd882706b60fe4a88880101d2178c25685230db200ac01a815b010e0b841348471107e12dc07589fc810f0b442038118804b021c0124053a4de209a012c07b01d21b640128053028a190c97881470bd24d140b58141094609720a3c0e900f6051432192f106121e020a2c6d9005b032418484e6804b02ac03d8443004a004c074801b0db200ac12e849f03720854111822100ea04641b3835313fa07148fa823a804b03a436c878125c6139a00dc5e30db2006c01684ad041a009491a801b00f611343b881178f0216fc35c86d906e2178c3d3882d0c6a42d41f0402580360094043c15d104e110a012c20d1002006c03d8087004a0dec91a84a2810f1b64043806a813300ac0a2818326a9021e00d820d0bc61b640438099096e0fe48684099810e02641068643003601ec3b885e3005612442388473087e0b4418490d1031223842a3818305ed02662f186d90b86045c25b4087841a200400d807b092a009404c90d0804b035c067802b0b8e17040a3935513fa0e0426d401b841a31c4012820d0bc61b6404385c50b7e1f9c3f18461005a515484d81450372006c231854701aa094c22d882d0641094e009842900fa094c0798643004619cc1318ee705b23cca00dc6d9010e083484d814528aa1f9c3f18461004a1dc401586410466006c3e095150cc20f82043c20d010e124416194b70bd60e5657394548587083432092a6810f009410685e3010e08344ad83950372004c3c0820d06f6008c077882d21a219cc07982c31972180c16c8cd6872b009423383950a5250da1cac467041a1b64011839521a201ac25185eb1026147e0e6823a872b178c043c95b0a8d0096106877109b2178c2b1802510020e543d385970a3e051c7fb939908d6021c4138466810f008c3bd802b00260c2433987c913222484299852d010e5152299cadb0396161a296c013082a13048ae86ef039620f228fd09b04190e561068025100215942b1864318e20b0e36c84a300d500962b285630ee2178c36c8371072a117c84d801f004a005c16186350d06190c23180e901aa09041f0828f01fd0b0e36c87a7067614e40ff8462841b178c36c802b001e032427382c30a5a147c09e83090ace1d6c3a9820c8a5b1b6427380c90a5a14c603d83088a5b178c36c802d224e00ac00785f9002e0b0c28f840f0e920354294c33b104d149e2c3822f106e20f207fc229067603fa28fc6d909ce032428f875b0611147e0f786d90dfa191a190d4552136007c213832087e70fcc05441f581a207d228ec8050bf604cc040802e8a07225484a8503011212d228dc2350be5006601380190be60c1a066c39f100a033228cc5b70b9214520afc0310bc217a42cb85230a92032428a951102be055c362860521ce2264168930881d705f407540cd90aa033228bc2d100cd144e24e815687c30f843ae80128a231c4451e445d88ba0792287c05b09560862286c7650025142e20d80128a132c040974507816617ca282c14303320baca9f44098812004a280c369015513d64b8875f002513ae06d8441089d13a6228809500cd136e0c180ea89ab52bc011439d88de1212055c39d0155134684085f2838718140e140dd81ba0f0c90640ab81562b4a0b1c16317bd133e06d844109a90e760e5839c81570e74055833b16cd131e19b8012898b1c44009449b81aa04ba1e8c0d508a90efe3688012861b01fc045812685bb190420740eb86a615fa055c1cd01d62e0c055800105ba2e2c1e8802285bb072c56980ab000203ac5c185d3077e008c0e387b50f0a2c2c97d92b1275205ec0a5899b08fe2544267934d01a62e02055cc05061a03ac5c183bf038e2c2c0bd80ab16fe11fc903914b05ba131a23fc15d0422067a055c1c7161605ec0758b830ba6178c36c80d501561dec24d86ab01ba004c0118b3d0f6a4e9c23f84e923c62e0224dc6d9241219441b8836388ce0c22186c1cb061a2b4a055c6d901550c360758b830682052c5a992db004503ae4f9830d01d617840e581c715a62c2c2cb915102f6008c2c687b506e61dec8e9899b12a2126c0ad886b098a2dfc1b18d81073213645c0821101b6113a262c6d901aa12dc2e592088937024c0cf447f88ca110c2ec8b8086e717840bd8d1b22a2165c29185492992439c1b987e3019244dc0188157093604f21b9c373241103ae1df80eb01c10efe01181cd0f6a30141df800101260d045a9945f09b204ca1dfc3bf180a551c2c6847f13e605ec2f081011a3648240d381a906e600bc3bd807f23a604cc4cd84d908ce25449078b7e877f551c602817b00260efc011858d1076026c18480dd167a0a841ed90c312061dec4a880c922ce2dfa23fd54717060efc2c180230f6a072c56984c517160f44000920906e61dec5679295218613644c889931bea429c41a85310e6e0fb4009839f01521a3423f8b7e898b2e0c1df81cb15a605ec2c180dd167a131400982a121861e2c263c34116a513165c181cb15a61ed406992091702) (q (ReplayFast.packedGroup 6 0x75caa984272611014e016802b0c6a185c3c0874f00b21b6402980870bc600b438c82fb04aa06e400d86d908e25114257824501ee0e540eb40538c6a4d1402c86d900a6021e111866680a717ac06a801b0bc61b6401580ef08e2117c25781a701ee14e402989fc80b300b420d802d00361b64015805909ea1c14170808701aa1b6400d84f5013203a414780c50451026604380d701aa00b436c801b0eca20042f1802b071a209c01a815d0366075403384990ae6173c3e9819e810f006c36c806b044206aa02cc5e3005a1c6400d86d909ea01641ce872880b3006c2f186d9010e03ba016c01b0db200b402c84f5028a02c404c87f081631b6400d805909ea19840098023004a00b403994990bc620b41fc84ad0a76114204cc6d90036016427a8013049e0094016807300560264321861709fe1e041c38fbd01621dc47d18347015502c6015802d0db2006c02c84f50132004c011802500e652642f1843f010e1e9a04cc5e3001e0324390813c810f0fe4917405984461b643c78013004a00b403981b90036178c0358059019e13f435d8d17026e34641888f050c6a1dc404c82d925ea1e9c32d853b1d8101ce15282a31079016601680cf0bc61b6435d801b0056101c02c80ef0ccd01662f186d905c21b84917402d8db200b436c878f0ef6009401181b90026006c2f1802b00e60364257846f08e211cc043866b0c6a1f244c8899b1bea2544058822301560fcc1b38587074e28a4117832f00b2515407240b18cae0b840e683a717d247ba043c6d90bc612bc237877b002613d43738087018a0752043c67329321f2415289911332066c2c340738db21e3c01280230026006c015864100e613d4043840f0f2a440c1848288810f1b643c78087003613d43208025004600ac1fc882d0c2e1e0408b80e901d6088405883a706dd045e11a82910a060f8a075c02b0c820fe441686170f020dec07789e50db2006c27a8013049e4d1401281b90bc6097405e84990b9e1f4c05883a703e63832058c71d0611021e36c801b0026093c07581b880e7190436c80250372004c00d8223044e037c05580b100e60d9c1f94073844e088c01281b90026006c36c808701ee13f484180e500e6515419d855e810f088c3209345004a06e400d802b07f2101c20f87a70c2e2794043876d0f0203941bd81688163195c97a89e501ea0e741b383a70e3e0164072408789fe004a012c6d901aa0094037c22100d5009600d849a804300d428b401b8bc602c401084670dfa045c00d9517104d006e08b801b01621b64010878f010e00943ad806f10021bf4233802b104e14ec29586d900d6033c3c785e30e3211ec0d98251010a08a49b0957d041e01b40c58285043e0be42bf8c0f04aa353a08bc02100de178c38c84670ef6136409a408783725164169402581621b64010806b019e178c38c846700de1dec01284d900560dc43c082a90b8a1f941da81350f360d7c2c94021804602c40dc806f004a006c26c85e30db200ac009802106e21e0435c80ab0b8a16fc3f286bd010e03dc2c886730caa035406780d7076a10a408b8023037200ac3d3807b0c6a0d9c1314117830a1e6c0ec8592810f008400d80b103721af43c087e50b8a01bc36c802b089a045c1fc879b0a76164c32a840705a2021c06b83e1006a059432f9212804302c436c806b01aa0084184852901621b640358495019e035437e802300de009400d85e300562caca8b80ef0242159c0ae842924ba0902090c0d524de204c4fe91f50a3d00862f1806f01621b64035878f01aa033c24a86fd06f6200401181b9004a00aca2c85cf0fa64ccc3ca879b0a76094419d819906121dec1158059002602ac0ca802108520d4c08c866b0f9226444648121054a4ff2090c587051620f2062c035104d02c60128245044204aa03ac15d0b2e103a037c06f01921b6429884e680df1b6427380c906c606e439285bf0b8a1b6437c80c90056003c012801b0bc601bc36e8075076a1bf43c780b1003e139c01583090eb6191c09e820901fe0f1a03ac6fd02a501be36c8519019200942f18245018a07bc3a4840f00de08d403a8549104d01d61cb87a306760be4171406f8056003c2f181ef027a1c942df80250b8a1b6437c83b50412146406282450e92103c0dc84e701560324184944f0eb632dc893806f0392157c0f8825080df0d9c11080c0804b136436c806f004a032427380ab03720c243ad807480f747bc11785d3038a1ec4216823b07120fda03ac0e90046085411080c106ce31fc0904025828e01ec4138023037200ac074864300de20b430b87810f4e1db49a280750ef61364012875b024104d601181cd02d504862f18719042a08840b580c101d70d9c055402581d207b401585e30c2e06cc3c0807b004a0dec1848429094615fc265842310a627f410a833b034e04d203ac6d90bc603a4012806f01d6190c3bd802b105a185c03780250f02114c2b2856300f603a400d86d904ba128c0dc80230fa6056c0098673033a085403a8183059e372c0908fa48307369c0908ec282b7008c22985e30e321e042c080e9033a085419d80c1261a1f2c4c88df502b505ae8f78acf045d056e05583ab06ce487c11740eb8c8620b412e92f50eb618aa037c06f0b2e03aa037c6d900de544424f825c80df01bc10a80e880df148c07486430f2a) (ReplayFast.packedGroup 6 0x15400b803900ca037c075828d0786086428781150352032c05a80d9051a00e4287813b00b60f0c2f594b70db6087413c876281b302ac0ed8209040a07ec30b8001043603d4070836906820364011411580a2055c0ed80170be60392075c0170416014402585af025d01560ed80170072019406f8389040a08241d586050f1100e631e863709e900b641e86ef0b0d005e0168135002e045c075844907fa045c1d48445005a03ac224811507fe00e400b841d027a148c2f3802b0c3a015429f84b1069a15fa08ac49d1a7600e40168117088a0ea402ad28f104d005e0168181093a015469d830f1442045c07584450bce00b420e83a900ca038c08a80170afd0456647811518d9005e00b882706820cec0dc82c50d79015608b83ff0a4603ac24e8055005a111c20e84450752019409685e7045217cc193801d08ee4362096c117005a11141dd40eb822e1114016849d01d504263eb816d0eea17e202ac06500aa08dc0168117088e11141148109025a18f409a412d83ba070a084c055022e1114223806504520a349c2802d026a0eac45685ae80ab00b408b8447088a019402a8137027204c42f3871b0f5e016c10c813b0c7a04240288523262604b209dc05b1442086209cc74d00b504de0328055005a045c20e844500b6086402885f3124e03ae098875901d504b630b84d0821318f4a4940e382f6209a02ac49d093e096a01cc181005b045c2208443066e111c20e8445075201943d78229005a190417481092202148c29e805500b634541f080f10f3e20041bd8327165611fc937803880ab00b43208117088601942228337088e08a408491010f5e01549a986990cc60b8202ac117088a01942238229088600b41748337025602f41fe84d907da01540dc86bd063a515202ac341026d00b608b844502120194096802d0616045c2228447068208a43d783370882110c1d484d907da04ac05e80cb00aa00bc103820f01c618f451092d1224e4c4c078813681c7016c07180c480ab0b94096402d822e11140328447025a0bac1a082290f5e1104221833709b204ac065802d02ee02f402a83ed005e081c10781370f4a1c8a09bc3e10d5a0e0c245891d058e252c137402d80aa03c4184802d0fc604dc0a08297005e083c418413780aa0802096c117088a019422382290f5e0cdc2208443083a0ea41f681b902560144065813b025a516409b805b1a2a0f8409c80f10df20dec07883090fc6008c0a593090f5a0d3429b861d296e0c4a09cc4590bf6059209bc05128b206e451082e7026e1964326813908b217ec69941398ff603c4016848e826f2884028945910520c748ad8bdb1dba4c241bd86ec825b014412b86dd025a016c5109127102203c2096cd1501c6187422c926b0291045e03286fd0272051409b812d00ca045c09a81570c821f5c2058523228e045c0ee806b025208a4071861d08b2165c431926b19f2206c017414580ca05140288218828b045c02d413d8682209a09cc04b021301440954027804e005400e8139104d032607883090212032209bc015026d04e60938180825b04b402a8137822e019409b80cb00d504de08b8134825b015408b812d026b019437e80fe825b015408b8065025a127ca6581290816055c402805b04521804120828d26c200bc12883cc825b015408b812180ca01aa08bc63d0a2504461d0823a8213190416e81570f3e006a07fc06b00b6014428340f3880e145a029c05306ea1cfc39b848680cb088407981eb00ca03c410a822301c2030207bd44714a2004a079c1eb00ca03be070809a81d7042419f40e984c61cec12540758afe173c422807480cb006c03240e78892004a072c029019617ec0998083005d03662af822f08320d2a062c61d08b102c606a802881330b6c47a4087807a438203dc01301e2294203ac773216d01661ae84390ad9015e23c875b0231014e1ba83510e6a12f2016d137061100860ef81dd01560d640108349068e3de2010c1df03ba02ac1a78358803f07bc035401b805a007c33d801b00421b6422a802d003e11cc30585ff04ba513c27a4021803600b400f95450bfe178c36c80d501ae014c1d78059095e015c010882680b3007c00d802d2a8a014c16883af0db2146424c882d06b61142029c02d0036007c36c80d701aa17fc2f18719005613ec02c882d268a04b441381b30b2e014c385865f0cc201ec2bf4059805a035427d80d7019e007c2ff85e30e32006c36c802b0e4a036433d84f50e16197c043837900af01d441340538cf613d200fc1b90036178c36c802b003e003c39285190df204f433a80d907a210143228637019e03a427a80230272204c088829f0475007e00d86d90056016400f8abb08aa11c417082dd00ae01aa00fc059005a178c38c81b900361b6406a802300a613d400f87a50e061c14055852706ce088407a408784aa039c17d8e9a80f717ac0738ca2803f1b6400d805301ae033c06a80590bc600b401582e105ba1a340118719037213ec055807b21a2426ca2a801f063a03fa03dc2dd0b2200ac03d836706720884413819901c9014e016802b0c6a185c3c0874f00a6021c36c82372889021e016802b0c6a185c3c0874f00b2035c06a85e30e32006c36c80f305c2085c15f840f0eda12bc34685bd010e035c06789ac810f18d49a281b90446209c19d83770566))) (q (ReplayFast.packedGroup 6 0x5c07b8587008211b42c5920f1292252c490891d242e498c2468191013e02fc1f8888b08ae234478482750559033e002881d02ca000403580850696052c01484d90812131c07b858702d247bc0b0855f02e604ac038822c815b00149054085804601540558187010a08bc653883d000a20742ea84bf004213bc0db85cb09b21212042d52300a9012e2048132804300140104025959a36245724021903a13742c3401b837209d40e980e106ce03fc2c386f7045d004e183816a800b02b401080d70026003c03280050a1e036411a804b02e9004e009801b000a008425981c1077d004e0108005004a004c6e78085019d035e06b80050042004a06bc01b0382001401280d700e63f4206bc021023e035c727873f1c5d035e08e80248043001408f8021077e14340bc801b01ae210c13c40d7804a060401083bf100a035a010c01b0382071401080ad01af035c30e41c582f2006c0028025038a13fc14a41c590860fea0bcc005023e13d41df801b00f5047e012882700360004335802506820cec0dc80230f0e1f244cd8951023e0e14285411f8046006c000866b030a0db41a58cc509fe0092067c005004a13fc7e84085800a047c012403986a60462002c01b004a00e400280e1056d00160e28005019e129440280d7010a00bc0bc8025065a06020e2c1ff0009006e00d8039827a0092009c039002501ee395807a83871cac14040cd819a004a0d9c72b08e9031e39580c680af015c00941ab8a22004a0cec72b17b1066e39592f483331cac21e41518e5605420cbc27b0025063e39584ec81830304009418b831e004a080c101002506260fe8012830b1cac41d40d381a6004a0c1c203002505de5ab801282db1614009416b83ee004a0b4c239002505963b3801282b70e7c00941538e5610420a4c72b0651051e39582b0828b349400941418e56478209dc72b1f4d04e63958386826f23ec00941358e560e02098c72b295904b6364801282474b7c00941218e563ba208dc72b1929045639590ac82271cac6b6410f99e6004a083d10f0025040e3958d1481ff215400940fb8eb6004a07bc759002503d63a8801281df1d2c00940eb8e1e004a074c761002502c63958308803f026c7ef87f51fc9001600286d7003d02464139209030100468658262800b0014008883b004a209c0c080170da212049044011804a209c002834101c1001600280170db2178c25b832b04b9001600b80250122203c36c801b0e921f74240953d000a1e5c22f80b1061200441e181808163005c04886d90bc649e4240801b101e009433f89ad030102b60c08024812300940c08307004a02b4095806b0da203a42148091287a02c2074ca43016303ec05840918122209a056c307002e00940f580ad0da2120412e823501c226b402484b8815b0c1c0f6943d01f60384056827281ab032407480a8816302c474181031c5d02c608d810f1c1101d63c38022804b02c403a80250db2035400b8749060201aa03ac07501aa0c1c07580ef025503c6049812a81df024c046943d08b103ae058846702460004058846701aa004c232844309b2032435681f901d5032616f806a80eb02c4233883b0002140403a80b108861194233801309b2161c41e802d10ba035403586ad27ae008a05cc501000101d603a80b108ce004c221802301e219cc16f826280b31ddc421805881133f246e284391fb1016602c85de80eb022406a80b108ce110c00080750cae02e4035863325e902e611280d50255022606a80250db229f203ac0b901aa1bcc18380b1002e119c3f780c90caa01ac31c80750fde03ec04440c98fde19ac058846708ca110c26c86ad019210c404d80eb8156004c1b4934b07722722064c0b90162119c22186ad0fde004c26c802301e20dfc05587d92696252c4a6892d127250b41b49407069502e633580b108ce004c232844309b202e435686d900024d2c4a789850e8200b4280883a81730354111806a80731b4401c408983d603ba03ac0f1167101560a7823a80a70574108844e8073048425940278e6a1cdc1db400f804e0a7402983bd0786009c00b803900ca037c02a822901fe014403a82490956033c25484990f76022405c867b078a2cbc00d8267001d02e600980c917e5022644a85eb085603cc20f84b5034e14d203ac05501fe014400b8299046a03d42f9851c80ab0f0c00b803900ca037c02580750a46022499d809500aa055c0a8830704320d6c2108763046a10942174089844e005c27a83e901ed01d602585eb002e00e403280df02764d3c207910103ba08d427a80b9074a108404484a7092e1b6444a802f034e01d2029c027002e00e402981070096103c075410780ca08a407f81131da103fe00b806500d603d410c4053804e005c02980ff0226036207fc06500a6005c14c80f501fe04ca07ac8ad01b1014e00b80390096014c0ab80eb806a1162029c06501d602ac035801707da0fe436886d92506004c000822700a603841b483330b0e0d2c011841509ca1ed417740eb802e0154255822709e9015602580170072055c04b851b0531009e00b803900ca03d4075828d0432143c0ab8055012e009c2f9405581d6015400b80f5051a005c0328219032e143c2d9821881eb014402580d881d7005c075829b115a087427a40eb802e086c06cc107025d02d604b812e80ab) (q (ReplayFast.packedGroup 6 0x3c117801b009a26c44db89510baa3604055854f0fbe24dc0d08090809b0134009404f8fbe02aa026c019001e08bc0558da1194a0d2a024c005003220741cc89491bea006c0c0800f045e01160558da1194e0d2a020c1eb0371003e0078019839a006a009c8270035003e0028023003603b440e800f06961ed4009844b0305004e00d8001104e0014007834b0046163440e801b01da483c4a6893927ca0f02007c005103a006c00780ed006e008c2c6920f1292248409181630792161c98b86e72981003e00d81810046033400080eb0786003c0dc806110a61eb467580aa801f006c00780e30091003e00283c31486010400d801901d617340d481a710a615a42bc87b90f7a003c00981370be60114027804d00ae037c08484f50c6a10fa024c3c3037d010601b8107028a0f0ca6a40378302006e00d80d7006d006e01b801b008202ac024805906d20d9c00081b902b6065c096818901d20f84110812902d9016602480370436089c125825f04c64d8c1264049806e02ac00d80ff008200041b480490786210c02c802901ee01ba02cc0450bf6024c0408b35021a07742b840498156010400d80ff00020da401b8049008a187410581dd252e09dc4f34049806e006c18380590092187202cc06b04321a7c0778c1d01ba090201bc037098e04ca01bc03700b2022405380f10ac1029e00280a68113001402c80370112029e08b8637010a055a044c04107b2029c00d4059806e006c020805907b20224053c0fb1f91016601b80590a9a0d0c16b811708760c4202cc04100b21ddc1318259022e10ec09f405980820f5c01b801b018202242ad818b00b202a410a839107ce299c455856f119a544a044c117026500de00d882b07da039407a808903a601643bb818b072202a4345862901fa0d1401b82d504ea029c06088cf042a301c83d85f481fb0fb43bb81d30c9610e4060821505060f7413a93ac811303d41f6801b00820f6404480fb81fe02e207ac0410cd603c407d83d91b8a10d409f80f5021e3f8c314868b0a021adc4b58e83043a21cc11e40fb81e20fb400d882b104a062c07a80a908d2093410e817f04bd03c607d813281cb01041ea83d70496211c07d81d281b33f0c1ec8524810b0344097404b9556256406c401b800a006c1e5800500360e0c002801b00962eac5da817b010a06f405583890fbe0394653817116850396002801b176a02ac3ef9209034216ec042858b00962eac2718a0300822db41868da1256a04cc4d8946d002e45a43e2816f0371012e204801b005204cc022804a81b32aac196404b800a280c1c183cb00fe049a00dc04b0036102409980d78126116200dc04b0036216c020404b8036175402080d7194e02ac0258bbf01ca2dbc3ef84ef0b164ad2025c5fb0812012c2628029008a527c51e40d78082036406b8409009617ec02280f1073225240e58df5020205ec904807f037a172c093838909a603f450e4101941a272c5668a3d073603f637384d481e310240208485010a172c23b8a571359035e00d80d701cb01040428b0281af006c5a28bbf09de035a06cc01b005210245df802908122d1426c80d78baa034e18a80aa8037034c01484c7073225246fa801b008202ac0118c871419034e00d84590082006c06981cb0049034e0d6846d0baa137405e80410036034c06b84c70732252c48e848d0d5a20144a488ed0b1604a465380ab1952034406589ad034203f400086f900461dec98693a681af02bc09981cb08b201144e580e481a7137402080d7098e39fc1ec84c8819f17b42c680228037137423684bb0baa0104042858b0732035c20a89491296253447689211bea247449c84c1015e033c851848d07ca0fb41f786ad01e204a406c80d302f648240de80ab03420e2407e80010df21bac011877b01f6321c8e98bc716f245441de801b169d03f63ec83691e220d841b5810b06c903660e3804081a71ab4402804113b62c7458a8cf90b2e0344065802f02fa067c0b081b900460df43d887cf01fa4a52067c0bd01e102be2c58029017a0402042c4c7098501060028085103a0d2c2ea80af031a034c2c3802108da053c11d8041045e1edc055831b01b20eac3ef81a1136254742164041800a034c2c380af103a010405e80230b1a033c08084c2819f0014057818d029e073c4528947008202f40698587103a175401080230b1a36044a5891d214611b42468629129a24e44a489210476507c41e80850696131c93186f10d6e0d0406740d380aa02bc11f830d009502be22c80050abe163c042834b103a02bc26c8409098e483c2c3894908da035c20a88e3124237d426086e701b208bc06e8023032a0a1c41e40af800a157c2c78041017a08fc40e8085015e04042c3804b01a617ec02281ab036904061cc894d122e252c48e8949124213bc2ea846d24c6123437386ad026620bc27a40af804602bc2af858f020102be020823f009612142fd8045010602ba080c005010a0d2c3da881d0baa010405e8587004211b46c08c01129619ac48e848907da01c604b81d4808300a40028041010a0d2c40e8409098e161c20a858b073225244a68df51272245c095807103c647bc0678001020208bc06ccda10155033e0dc93e5004501060f582cb019e010401440d78346485a020c005103a059400085dd00d61ab426c8409098e) (ReplayFast.packedGroup 6 0xda402480e30fed007600080e3024500260e68048800702ac02e8627008e000c03480eb115a014400e800909060c1413980170aea074445488ab10e6223c46693f70c3200fc07685db097609c407c838f054d007602e8627008e000c03480eb115a091c0288179100e205c0358e4d1caa323c64880170ffe391c130828f0086018c712400980ba189c0018069115a01440048e4b002e0202004c05d0c4e011c0018069115a0b6c1aa8009003a22a44558873119a4fdc01d8e251c860c8c3e6408180ba189c023800300d222b472b801d05960b641668e111c6239140a181d128f622ac72088cd007500764568003008e0174313845703ca22a44558873119a4fdc004803b007e0074710403f915a0a444218727025a0cac0a38279016e31d440188110b9d00ee1e98271054d007612388ad00d607740a08663051e20fc393801d23aa0c7444c804e8013189c0f288a910e64fdc22b80eb1c46086c0954003808e017431380eb115a1a7c001801700123a7c702843707b2074406188ab013a2334153826104810026058804700ba189c4568009007e3824abc80c307b222ac04e88cd011d002602e8627115a0aac01d80c3013a00243938261051e055417a403f848e22b4035808d012600fc16c82cd05b639742828e88807f091c456806b03ca22ac4668081007e381a047c357054d02060f288ab119a1a7c0ee83d9054e026413087ef01ba054c062403f87b2030c153809d06ad000e456812f00ba22b4123869f00a207740868081012e023402c86270d5a13247018ea51d3a55e4061806b115e22c404e800d014a3a8c872888b005e00fc16d80031cb642ec0a187910ed23a1a02ec69f0162043402380eb115a091c02e8f2d1cd638740438887222a4fdc10d8ef880bb02c434f810d008e091c02e808f07ce3bdc73483d904da2a9c9fb408f80ba023c058808d008e0774059838907ae06c430e823a8167023c02388ad048e02cc1ec840307be10043068291031e12ec57440b3811e011c45682470cd602cc70994cf052502ce0478047048e021c443888b222a23449fb8a2f197e3bec6608ef504c2210c13c880310221e4a047c247008e22b473682b91bfa39841ec803d011e09ac0938e66811f0a9c46788cd222a2214092879880bb02c404680810126050414782c908b1011e456812b008e091c0288f05002e3c0c31288ad0166385400b8f03007a398c04f80bf110e242c047821107ea11642958f090bf6059c0358eab0a5e3c1a023c8ad008e01746c8809701670164011405d808e22b40288e2d002e38ac21c946500ba37fa023c047016322b40954047848e22b4023806b0162027c74140b18c4e030a023c627008e01a604f80c2808f09f434f810d1cfa00ec3138e8105b60ec404e8009001a00fc72c80ab008e077490d826102aa39bc034828d005e39ec0a183471ced01ae405817880a303040cb80510d3e091c456806b021a3f247158f03023a189c05884571cf902c62a682db059a3f1c0f08fa080d7014445680c109b21422028c0c1016201440cb8fc500ca13640b0866b04520a3c3f8405180ae03040cb80b11f8a01940358051012e02cc0c44199890a05b2031c06302a9065e26c866b07da10cc0ea816f012d043604a863d01b9035631e810d01ee02ea007c0d5001d01ee03d800e804f009c007418f8386003a016c02d001d055e5f9800e800b00140ab418b800a06cc00740c7801e00140634189800a17ca0c3c005176906160ce800e8307001427441818336003a0bfc00509410256002809480e701cc007417d800a2db20bcc00f000a06620a8c00f000a05420bbc005168505ce002818f001d05c600283ca82df13fc007416d801e0014a35416b830a003a0b4c2ed001d0596a03800e82a7054c00741638d96003a0b0c733001d056e002946c8293471400741478292003a0a2c005140505060a3800e827f3fb4007413ba316003a09cd54f001d04de898800e826b05040074131a162003a096c13b001d049e09c800e824700141c14121826a003a08fc0050262003a08dd167001d045e62f800e822b4f5c0074113a73e003a087c00f000a0482086c11b001d042e0078005022904260028113001d041e007800528ed040e26f800e820331f400740ff990a003a07ecc7b001d03ee62e800e81ef003c0028bea81eb4a6c00740f1a29a003a077c00505d103b6081800e81d71cd400740e98ce2003a073c72d001d039639d800e81c71ad400740dd800a258c00740d3800a2b62066c4f1001d030639f800e81631ce400740a789e6003a048c4f7001d02260028baa80df1d0400740618e86003a02cc673001d015e27c800e809f0704007404d8dde003a024c005103900de3a2800e80370a8400740198162003a009c747001f001400c881d001e08bc00d80490b0e004c1a587b708da01340a785d50476013c0558da1074626c40e4842d0a9e24dc0d0831a802700640078013107a0e5c002800f003208bc02485870dee207400d855309c1004e01b8ca50025012605580050032012441e804d103a17540078315045d01260118005001e006411787b1098a013402480e7103a17542c58037015610b488383aa809b001400c80ed003501260028019103a1754024883d001e034c117404980320124026858701b605da026c01b0302001400c881d08da)))) (q (q (ReplayFast.packedGroup 6 0x2ac2ea80f1129237d407a8da1107a0d2c00e800d0156175407889491bea3514011401d994e08ea00bc00d0baa11b4080401580ce005c08c40118022063422c4011801a029c2c7920f129237d400880451079004607a80aa801b0034024400f82ba05fa006c171001e05f40e580d32412172c00881e7001a253449c8023002741641e0401182e2003c0be81cb01a605ec055838b241206842fd81bd028a001c000915103720b041b382b5291e026c0118373030e210c2c6877b027e430a007c1cb0676034a006c1e702b62fa407884d90331002e00a817b0819001e3f78005801619ac0038001000a008c02780330092038c2ee80a72a960f3c83a8c01129e0d2c3c387b1130a06e41178131066a1b9ca6084588017002c0038001000a013c00880650002016c0288017055d002e0038001000a002c02480e3001a088400791ef0046013c008907505e21e1c1ad82ff03710036002800f000e0032007c0070002002c02480e3000a14ac1d680128017001c002800b001e073400080230f0a007c010802700b2039c0728097003a3f84114882302ed009e280833c8043414479a906900b2340200fc00100461e140718013809e41d2007c00b000e0014006c0010046013c008801f00b203940b4910b1e6d002e0008007000a008c0f581b906da1e1c054832501ca0cf2003c007001e00040118787008100260418038800f002400580070025002601d80070012013c13140098012003c003803b0042002c000800500461e1c3c281b9004e117445488af11aa226c01f82eb009e3f647738ee302b2003448d83b11f2222b4727403f800e0004007803b00461e1c002802708ba22a446a80090042002c0278fd9200208c47c888ad1c9e01a475340278076001c0278f32804318bc3168f2a8013000400485dd02de073401d800b000e003c3568005075a00fc0c580ff00420d4401381b8807f00ec003800f0002008c0278785209e442c799403b8016001c007800101d6008c3c280590026013c784910b1f91004e373801700f5002e003800f0d5a0004002800b115a054430f863d00ea06e401f80130006010c023803b00dd011e02b80708087012405385dd1c920d440378f2f1ace41241d887f3130a11f405085b080270734009403f8002003c0058075037204f426c807503721ab4001806f1312254401d80490bba033a01dc98312720ccc1a080230076034c290817c8077260449680fd0155002e005800100ea003a005c1b9001600ce000850102d5002e00786ad0002012400580f70c7a00cc05380490bba008c1d680cf1296253c48e89850dc60454236835b0b0e025c2754033801603dc31e800f000a0004009c0210759002e00080490bba086405e86ad000a002c048803300262474371846b08da161c06d84d6802701240488012806701240488033123a260408a8022806701240488139091647bc1f68021a9ce209a005c049043202f43568001000a034400580ad019a008448e813923de539c2af87fd129e26140b180228043012406680138bba004a005c00100921774003800b0b0e008423686e3123a004e4a580ce8017110403d4007801e043c35680010cd6047c31986990d3a00ec08380df0026008c0c08787006606e41998341000e0084016834b0abe01bc8d58520800f047c34c803b020e037c0098001021e18cc34f869b0d3a060400780230f0e1e0c113821d0066010c0dc834106661df4344866b009e3bc4425884f0f5a0e2401f81371a162644471840303ca001c7a58bd700362cea003c653115222c415e85fd110236f4003800b00ed010e13c8185007f3ce46fc8f6b00be07a2009c11f0076041c06f866b0d5a0004004809100e61774009898912a2033a019c4410175003e0078033007718cc1118150806700cc00481cd0076000429480230372002404881cd28c20d2a01dc3330086008a019c00f000a00ec01f800302e6086434c821500660a6441e403f800a013c837403b801e001401d833d07b23f5a01dc001000605cc10c869903d606e41b6832501d6124a007c001001e177401d894b019e1364066809102da025c06a803f03a9003e01d894b020e00040028009008e034418f85d7001e03c4680859c808f02e4024403f8076264c33587c9004500ee49686ad0076000200ec01b1e0e34047e3400f8092041c00b80ad01aa18f404480dd01ee037c0bb801b009a3f82002c77b001e19ac00080230f92264c496822302f202f400e80050d5a00ee3fc803b01550076004809101c60faa002c00f044605e405e877b0cd6000401187c9132618d4068803f03020014910927f0cae14ac1a0804f003a055c79b905309b20fac607403f801e088c0bc80bd0ef619ac01187c9132600fc0dc800102d60db402480e3014e0faa01fc00f0446087411382cb06060d04027801d1e6e3bac7b38df700be064c03c400f801e03840b5400f807e003c1808333008e18ec084810f01ba03dc03d80df0252005c114821300da51d4063835b0071011e01f800f06020344065834100b6013c1f0817508b1010e1a587b501f500fe01f830102f100fe00081b9007e0db40b5403f8216000402480e3019202a2007c04f0002002404880230bba07343bd8043007e042c007404386664f6c1a5403f817a1dec00080230012024407185dd07d6252caa5403b8fb2) (q (ReplayFast.packedGroup 5 0x24e40128b1520b25522012c021004e552c4aa8905002608440ae833b283e05ec0cf81950296003c6228015168d0036057800c80230044012800c80832064008403f8732003201ec0110276003201dc135001900e62a9800c806f090c00640358dc60032019d257001900c66ad800c805b321c008402988da0032013c5d500190086053800c803f072c008401d86ce004200dc3930021005600d8010801f0f6c0084001802207340004007801a033408940018266035c0038011001a003c06680010266025406c83ef00520344025801500564544505400f890a172c007802924120052007c0070022133c06d8001029e007400d8b05016a1c7400c800e803b133c37380db003e116200ac01101a2032c22c81cb0bf6272c0178aad1359003e04b80d108b20574029800f002a03cc31b91510056164a009c1cd0023015400980112a4608ba009c005001a007405385d50696008c2c687b52a96253449c802700261dec3e381170cd60052009c00d004e0d2c0108023014e1754aa5894d1272004411787e30a2a178400991ee804f00341a580550046029c2ea80a32a950086011800d0d5a00842c3846d003a029c2ea8055035a0d2c008822f2a9625244a5894f11c6248448e8985091a009c1c483c3107a00b4081814900de0184082866b17ae00542af4027801a0d2c05385d52a961ab4010858708da252c48e848d032200f44a789851292248411f8011045e1b1436a86050fc60074198831910a61b9c4d39317048601bc030855d082e021c04f866b01d2221c00a80ab121621c42af83f5029a069415d88748043003405385d500aa0044117823f1486009c37380232a96253c4c2802100621ab4030816300e6025c2208085157d00c6006834b004616340038001014e1754aa5894d127250bc01080550df206ea010c00d014e1754011954b129a24e44a488e3002208bc00380010fc60d2c3da80270e2e1c4c11f83891092210c01891ef20b206e43ce86fb09ce008444c91570abd00c60188592804f003400e84d700aa172c05385d50696008c003954b0002028c010d20900a9007e0ae800d014e175401180072a9600044a78183130a19ac01b401d80aa0d2c00e80db001a1754078894d12720594011401d801a161c209857b014e0044117823f037a06dc1e185bb005a269c121892106a625241968be9023647bc2c78d1b0abd00560ae803500290046006882b01561754053801102220bca008c00d0156029c2ea882b05fa00442af817b0156005c2c3801d01b605742f38005047e4e4400f883d23da16ec2e385cd00fa15fc24781210999007e00680ab014e175418a401d801a) (ReplayFast.packedGroup 3 0x1e01f89491bea00b40554005829e02ac004800702f6002c85f92090bf606f42dd85cb0b9a001401f894f130a253449c858b00ae004c011809300b246d409580d1001a1b9c09381150d5a1332006cd6b067606ba005c0c7002648242fd800d026606a4503807f011600ba003c005001200fc4a6800b162a17842cb80070045002e1a081b90062008a004c341000a004c108815d005606e400e80210bc20cec00c800b02f60dcc23f8d1b01de09441a98009043a099200cc005002606e400e809b0032008419d87e3004600ac000816d1612009c3da93a70ef6057a000c4410001008604d802300320084013954b129a))) (q (ReplayFast.packedGroup 2 0x155c18b827f0155000e0028013000e000456d8029004e00ec4e5814f159202ac00b8ae50786008c84a954b129624740048ad100820f3c9e68035012e08d400181f509690026002814f194e2b22003c023000a00fc4a78985129a24e42c5814f159201648da8ad1000e2b94a6086e7006e00f456d8a431599) (q (ReplayFast.packedGroup 1 0x2b24003800115b6000c0089523000a004c0038001000604dc56d8acd00762b44011801b0072005401480272a9625244aa88e312422414019800f0aba) (ReplayFast.packedGroup 0 0x7c002814f0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38928 : (runProg 6 (evenMask 217) (s38928,get4 s38928 0) p38928).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h48 h64 h71 h78 h84 h88 h92 h93 h112 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38928 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3185,(R Z7726 u64 64),(R u1 Z3 1)⟩,⟨(R Z959 u20 20),(R (R Z4156 u14 14) u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1774,(R Z5431 u22 22),Z1774,Z1774⟩,⟨(R u113 Z2507 113),(R Z6892 u71 71),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3357,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1164,(R (R Z4751 u14 14) u78 78),Z1164,Z1164⟩,⟨Z1956,Z6072,Z1956,Z1956⟩,⟨(R u84 Z2667 84),(R (R Z7116 u71 71) u88 88),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z354,Z3617,Z354,Z354⟩,⟨(R u92 Z1348 92),Z5020,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2076,Z6432,Z2076,Z2076⟩,⟨Z2815,(R Z7425 u88 88),Z2815,Z2815⟩⟩,⟨⟨(R u107 Z551 107),Z3827,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R (R Z5141 u14 14) u78 78) u93 93),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨Z2242,Z6696,Z2242,Z2242⟩,⟨Z2950,Z7601,Z2950,Z2950⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3206,Z7782,(R u65 Z26 65)⟩,⟨(R u92 (R u84 Z1029 84) 92),Z4207,(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨(R u107 Z1827 107),Z5617,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2523 49),Z6951,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3460,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1210,Z4780,Z1210,Z1210⟩,⟨Z1983,(R Z6144 u71 71),Z1983,Z1983⟩,⟨(R u113 Z2718 113),(R Z7158 u71 71),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3680,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u92 Z1390 92),(R (R (R Z5089 u14 14) u22 22) u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6489 u64 64) u88 88),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2835,Z7459,Z2835,Z2835⟩⟩,⟨⟨Z618,Z3868,Z618,Z618⟩,⟨Z1584,(R (R Z5159 u14 14) u78 78),Z1584,Z1584⟩,⟨(R u45 Z2300 45),(R Z6742 u71 71),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2993 u124 124),(R Z7636 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3244,Z7810,(R u1 Z44 1)⟩,⟨(R Z1094 u93 93),Z4478,(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1862,Z5789,Z1862,Z1862⟩,⟨(R u113 Z2556 113),Z7014,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3519,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1301 u93 93),Z4876,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R Z2017 u47 47),Z6296,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2764,(R Z7232 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z437 65),Z3735,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 (R u84 Z1453 84) 92),(R (R Z5106 u14 14) u78 78),(R u92 (R u84 Z1453 84) 92),(R u92 (R u84 Z1453 84) 92)⟩,⟨Z2200,Z6584,Z2200,Z2200⟩,⟨(R Z2861 u64 64),Z7499,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u16 Z783 16),Z4016,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1617,(R (R Z5179 u14 14) u78 78),Z1617,Z1617⟩,⟨(R u109 Z2321 109),(R Z6821 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3045 107),(R (R Z7666 u64 64) u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3313 u112 112) u124 124),(R Z7839 u64 64),(R u1 Z92 1)⟩,⟨Z1148,Z4624,Z1148,Z1148⟩,⟨Z1885,Z6006,Z1885,Z1885⟩,⟨(R u113 Z2613 113),(R Z7068 u71 71),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3570,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1328 u28 28),(R (R (R Z4918 u14 14) u78 78) u124 124),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2053,(R Z6346 u64 64),Z2053,Z2053⟩,⟨Z2784,(R Z7271 u64 64),Z2784,Z2784⟩⟩,⟨⟨Z501,Z3794,Z501,Z501⟩,⟨Z1490,(R (R (R Z5124 u14 14) u78 78) u124 124),Z1490,Z1490⟩,⟨(R (R u43 Z2225 43) u47 47),Z6644,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R Z2890 u88 88),(R Z7551 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z883,(R (R Z4124 u14 14) u78 78),Z883,Z883⟩,⟨(R u92 Z1664 92),Z5235,(R u92 Z1664 92),(R u92 Z1664 92)⟩,⟨(R u109 Z2361 109),Z6857,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 Z3125 45),(R Z7685 u88 88),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3191,Z7769,(R u1 Z8 1)⟩,⟨(R u84 Z969 84),(R (R Z4164 u14 14) u78 78),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1778,(R Z5439 u22 22),Z1778,Z1778⟩,⟨(R u113 Z2511 113),(R (R Z6900 u64 64) u71 71),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3376,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1168,(R (R Z4756 u14 14) u78 78),Z1168,Z1168⟩,⟨Z1965,Z6092,Z1965,Z1965⟩,⟨Z2681,(R Z7126 u71 71),Z2681,Z2681⟩⟩,⟨⟨(R u16 Z358 16),Z3633,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1353,(R (R Z5061 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2082,(R Z6448 u64 64),Z2082,Z2082⟩,⟨Z2819,(R (R Z7433 u64 64) u88 88),Z2819,Z2819⟩⟩,⟨⟨(R u107 Z558 107),Z3831,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1572,(R (R (R Z5146 u14 14) u78 78) u93 93),Z1572,Z1572⟩,⟨(R u43 Z2246 43),(R Z6708 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2961,(R Z7611 u64 64),Z2961,Z2961⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3210,Z7787,(R u65 Z30 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z4316 u22 22),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1837,Z5692,Z1837,Z1837⟩,⟨(R u49 Z2528 49),(R Z6974 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3488,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1223 u20 20) u22 22),Z4822,(R (R Z1223 u20 20) u22 22),(R (R Z1223 u20 20) u22 22)⟩,⟨Z1987,(R Z6160 u71 71),Z1987,Z1987⟩,⟨(R u113 Z2726 113),(R (R Z7169 u64 64) u71 71),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z392,Z3707,Z392,Z392⟩,⟨(R u92 Z1395 92),(R (R (R Z5093 u14 14) u22 22) u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6500,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2839,(R Z7467 u64 64),Z2839,Z2839⟩⟩,⟨⟨(R u109 Z659 109),Z3876,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1588,(R (R Z5164 u14 14) u78 78),Z1588,Z1588⟩,⟨(R u45 Z2308 45),(R Z6763 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2997,(R Z7641 u88 88),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3255,Z7818,(R u65 Z64 65)⟩,⟨Z1129,(R Z4520 u93 93),Z1129,Z1129⟩,⟨Z1869,(R Z5906 u88 88),Z1869,Z1869⟩,⟨Z2575,Z7022,Z2575,Z2575⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z3536,(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨(R Z1306 u93 93),(R (R Z4904 u14 14) u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2025,Z6308,Z2025,Z2025⟩,⟨Z2771,(R (R Z7237 u64 64) u88 88),Z2771,Z2771⟩⟩,⟨⟨Z455,Z3758,Z455,Z455⟩,⟨Z1468,(R (R Z5111 u14 14) u78 78),Z1468,Z1468⟩,⟨Z2204,(R Z6597 u64 64),Z2204,Z2204⟩,⟨Z2867,(R Z7510 u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u48 (R u16 Z795 16) 48),(R (R Z4049 u14 14) u78 78),(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨(R Z1621 u93 93),(R (R (R Z5187 u14 14) u78 78) u124 124),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 Z2325 109),Z6833,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7672 u64 64) u88 88),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3317,Z7844,(R u65 Z117 65)⟩,⟨Z1152,(R Z4640 u124 124),Z1152,Z1152⟩,⟨Z1889,Z6022,Z1889,Z1889⟩,⟨Z2626,(R Z7075 u71 71),Z2626,Z2626⟩⟩,⟨⟨Z309,Z3578,Z309,Z309⟩,⟨(R u92 Z1335 92),Z4967,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u48 Z2057 48),Z6368,(R u48 Z2057 48),(R u48 Z2057 48)⟩,⟨Z2790,Z7288,Z2790,Z2790⟩⟩,⟨⟨(R Z508 u78 78),Z3803,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1523,(R (R Z5128 u14 14) u78 78),Z1523,Z1523⟩,⟨(R u107 Z2229 107),Z6656,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u49 Z2902 49),Z7564,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4136 u14 14) u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5251,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6863,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3143 109),Z7698,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3198,Z7773,(R u1 Z18 1)⟩,⟨Z980,(R (R Z4176 u14 14) u78 78),Z980,Z980⟩,⟨Z1782,(R Z5532 u93 93),Z1782,Z1782⟩,⟨(R u113 Z2515 113),Z6915,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z182,Z3384,Z182,Z182⟩,⟨Z1189,(R (R Z4760 u14 14) u78 78),Z1189,Z1189⟩,⟨Z1970,(R Z6100 u64 64),Z1970,Z1970⟩,⟨(R u49 Z2688 49),(R Z7139 u71 71),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u16 Z362 16),Z3642,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1377,(R (R Z5065 u14 14) u78 78),Z1377,Z1377⟩,⟨Z2091,(R Z6464 u88 88),Z2091,Z2091⟩,⟨Z2823,Z7442,Z2823,Z2823⟩⟩,⟨⟨Z567,Z3858,Z567,Z567⟩,⟨Z1576,(R (R Z5150 u14 14) u78 78),Z1576,Z1576⟩,⟨(R u43 Z2250 43),(R Z6719 u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2970,(R Z7626 u64 64),Z2970,Z2970⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3234 u47 47) u64 64),Z7791,Z35⟩,⟨(R Z1064 u22 22),(R (R Z4360 u22 22) u124 124),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1843,(R Z5716 u93 93),Z1843,Z1843⟩,⟨(R u49 Z2532 49),Z6990,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3495,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1227 u20 20) u22 22),Z4859,(R (R Z1227 u20 20) u22 22),(R (R Z1227 u20 20) u22 22)⟩,⟨Z1991,(R Z6188 u88 88),Z1991,Z1991⟩,⟨Z2742,Z7194,Z2742,Z2742⟩⟩,⟨⟨(R (R (R Z403 u71 71) u80 80) u88 88),Z3713,(R (R (R Z403 u71 71) u80 80) u88 88),(R (R (R Z403 u71 71) u80 80) u88 88)⟩,⟨(R u92 Z1440 92),(R (R (R Z5098 u14 14) u22 22) u78 78),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2176,Z6524,Z2176,Z2176⟩,⟨Z2844,(R Z7478 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u16 Z732 16),Z3882,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1592,(R (R (R Z5169 u14 14) u78 78) u124 124),Z1592,Z1592⟩,⟨(R (R u45 Z2312 45) u47 47),Z6787,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R u43 Z3005 43),(R Z7654 u88 88),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3262,Z7828,(R u65 Z68 65)⟩,⟨Z1139,Z4574,Z1139,Z1139⟩,⟨Z1876,Z5972,Z1876,Z1876⟩,⟨(R u49 Z2587 49),Z7032,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z285,Z3550,Z285,Z285⟩,⟨Z1314,(R (R Z4909 u14 14) u78 78),Z1314,Z1314⟩,⟨(R Z2044 u71 71),Z6324,(R Z2044 u71 71),(R Z2044 u71 71)⟩,⟨Z2776,Z7246,Z2776,Z2776⟩⟩,⟨⟨Z474,Z3762,Z474,Z474⟩,⟨Z1472,(R (R Z5115 u14 14) u78 78),Z1472,Z1472⟩,⟨(R u43 Z2212 43),Z6608,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2872,(R Z7521 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4074,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1625,(R (R (R Z5191 u14 14) u78 78) u124 124),Z1625,Z1625⟩,⟨Z2329,Z6848,Z2329,Z2329⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z7677 u64 64) u88 88),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3321,Z7849,Z141⟩,⟨Z1156,Z4680,Z1156,Z1156⟩,⟨(R u109 Z1924 109),Z6036,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2639,(R Z7086 u71 71),Z2639,Z2639⟩⟩,⟨⟨Z320,Z3593,Z320,Z320⟩,⟨Z1339,Z5001,Z1339,Z1339⟩,⟨Z2061,Z6384,Z2061,Z2061⟩,⟨Z2803,Z7398,Z2803,Z2803⟩⟩,⟨⟨(R u43 Z519 43),Z3816,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1544 u14 14) u22 22),(R (R Z5132 u14 14) u78 78),(R (R Z1544 u14 14) u22 22),(R (R Z1544 u14 14) u22 22)⟩,⟨(R u107 Z2234 107),(R Z6672 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2928 113),(R Z7569 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4144 u14 14) u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1743,(R Z5267 u93 93),Z1743,Z1743⟩,⟨(R u49 Z2491 49),Z6871,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3163,Z7703,Z3163,Z3163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3202,Z7778,(R u65 Z22 65)⟩,⟨(R u84 Z1019 84),(R (R Z4182 u14 14) u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1807,Z5571,Z1807,Z1807⟩,⟨(R u113 Z2519 113),Z6939,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3415,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z1197 u71 71) u88 88),(R (R (R Z4765 u14 14) u78 78) u124 124),(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨Z1976,(R (R Z6124 u71 71) u88 88),Z1976,Z1976⟩,⟨(R u113 Z2708 113),(R (R Z7144 u64 64) u71 71),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z366,Z3656,Z366,Z366⟩,⟨(R Z1385 u28 28),(R (R (R Z5070 u14 14) u78 78) u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2099 u112 112),(R Z6472 u88 88),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2831,Z7455,Z2831,Z2831⟩⟩,⟨⟨(R u92 Z605 92),Z3862,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1580,(R (R Z5155 u14 14) u78 78),Z1580,Z1580⟩,⟨(R u107 Z2277 107),(R Z6730 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2982,(R Z7631 u64 64),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3238,(R Z7796 u64 64),(R u1 Z40 1)⟩,⟨(R Z1089 u93 93),Z4406,(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1853,(R Z5758 u124 124),Z1853,Z1853⟩,⟨(R u113 Z2552 113),Z7004,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3501,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1261,(R Z4865 u124 124),Z1261,Z1261⟩,⟨Z1995,Z6214,Z1995,Z1995⟩,⟨(R Z2757 u22 22),(R Z7201 u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u1 Z411 1),Z3719,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u92 Z1445 92),(R (R Z5102 u14 14) u78 78),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2195,Z6572,Z2195,Z2195⟩,⟨Z2852,(R Z7487 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R Z773 u80 80),Z3886,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1607,(R (R Z5174 u14 14) u78 78),Z1607,Z1607⟩,⟨(R u109 Z2316 109),Z6809,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3037 107),(R Z7658 u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z87,Z3299,Z7834,Z87⟩,⟨(R Z1143 u88 88),Z4608,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1880,Z5993,Z1880,Z1880⟩,⟨(R u113 Z2603 113),(R (R Z7041 u71 71) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3563,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1324,(R (R Z4913 u14 14) u78 78),Z1324,Z1324⟩,⟨Z2049,Z6332,Z2049,Z2049⟩,⟨Z2780,Z7263,Z2780,Z2780⟩⟩,⟨⟨(R Z484 u14 14),Z3767,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1477,(R (R Z5119 u14 14) u78 78),Z1477,Z1477⟩,⟨(R u43 Z2217 43),(R Z6628 u64 64),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2880,Z7534,Z2880,Z2880⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4116,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u16 Z1639 16),Z5223,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u45 Z2334 45),Z6852,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3115 45),(R (R Z7681 u64 64) u88 88),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3337,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1160,(R Z4712 u124 124),Z1160,Z1160⟩,⟨Z1939,Z6052,Z1939,Z1939⟩,⟨Z2660,(R (R Z7109 u71 71) u88 88),Z2660,Z2660⟩⟩,⟨⟨Z324,Z3613,Z324,Z324⟩,⟨(R u92 Z1344 92),Z5014,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u48 Z2066 48),Z6416,(R u48 Z2066 48),(R u48 Z2066 48)⟩,⟨Z2809,Z7408,Z2809,Z2809⟩⟩,⟨⟨(R u107 Z542 107),Z3821,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1560,(R (R Z5137 u14 14) u78 78),Z1560,Z1560⟩,⟨(R u107 Z2238 107),Z6684,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2942,(R Z7587 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z934,(R (R Z4150 u14 14) u78 78),Z934,Z934⟩,⟨Z1768,Z5278,Z1768,Z1768⟩,⟨(R u49 Z2499 49),(R Z6882 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3180 u64 64),Z7710,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3186,(R Z7729 u64 64),(R u1 Z4 1)⟩,⟨(R Z960 u20 20),(R (R Z4158 u14 14) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1775,(R (R Z5432 u22 22) u93 93),Z1775,Z1775⟩,⟨(R u113 Z2508 113),(R Z6895 u71 71),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z174,Z3372,Z174,Z174⟩,⟨Z1165,(R (R (R Z4753 u14 14) u22 22) u78 78),Z1165,Z1165⟩,⟨Z1959,Z6076,Z1959,Z1959⟩,⟨(R u84 Z2670 84),(R (R (R Z7117 u64 64) u71 71) u88 88),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u16 Z355 16),Z3618,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u92 Z1349 92),(R (R (R Z5058 u14 14) u22 22) u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2078,Z6436,Z2078,Z2078⟩,⟨Z2816,(R Z7427 u88 88),Z2816,Z2816⟩⟩,⟨⟨(R u107 Z554 107),Z3828,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1569 u78 78) u93 93),(R (R (R Z5142 u14 14) u78 78) u93 93),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u48 (R u43 Z2243 43) 48),(R Z6698 u64 64),(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,⟨Z2957,Z7602,Z2957,Z2957⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3207,Z7783,(R u65 Z27 65)⟩,⟨(R u92 (R u84 Z1030 84) 92),Z4220,(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨(R u107 Z1828 107),(R Z5653 u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2524 49),Z6956,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3465,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1211,(R Z4800 u22 22),Z1211,Z1211⟩,⟨Z1984,(R Z6148 u71 71),Z1984,Z1984⟩,⟨(R u113 Z2719 113),(R Z7161 u71 71),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3683,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u92 Z1391 92),(R (R (R Z5090 u14 14) u22 22) u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6490 u64 64) u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2836,(R Z7460 u64 64),Z2836,Z2836⟩⟩,⟨⟨(R u45 Z634 45),Z3873,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1585,(R (R Z5161 u14 14) u78 78),Z1585,Z1585⟩,⟨(R u45 Z2301 45),(R (R Z6747 u64 64) u71 71),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2994 u124 124),(R Z7637 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3246,Z7813,(R u1 Z45 1)⟩,⟨Z1126,Z4480,Z1126,Z1126⟩,⟨Z1864,Z5792,Z1864,Z1864⟩,⟨(R u113 Z2557 113),(R Z7015 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3521,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1302 u93 93),Z4879,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R Z2018 u47 47),Z6300,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2768,(R Z7233 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z440 65),Z3737,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 (R u84 Z1456 84) 92),(R (R Z5107 u14 14) u78 78),(R u92 (R u84 Z1456 84) 92),(R u92 (R u84 Z1456 84) 92)⟩,⟨Z2201,Z6588,Z2201,Z2201⟩,⟨(R Z2864 u64 64),(R Z7500 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u48 (R u16 Z784 16) 48),Z4020,(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨Z1618,(R (R (R Z5180 u14 14) u78 78) u124 124),Z1618,Z1618⟩,⟨(R u109 Z2322 109),(R Z6823 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3047 u124 124),(R Z7667 u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3314 u112 112),(R Z7841 u64 64),(R u1 Z100 1)⟩,⟨Z1149,Z4626,Z1149,Z1149⟩,⟨Z1886,Z6008,Z1886,Z1886⟩,⟨(R u113 Z2614 113),(R (R Z7070 u71 71) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3572,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1329 u28 28),(R (R Z4919 u14 14) u78 78),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u48 Z2054 48),(R Z6348 u64 64),(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨Z2785,(R Z7277 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z505,Z3795,Z505,Z505⟩,⟨Z1492,(R (R Z5125 u14 14) u78 78),Z1492,Z1492⟩,⟨(R u107 Z2226 107),Z6648,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2891 u88 88),Z7552,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R (R Z904 u20 20) u22 22),(R (R (R Z4130 u14 14) u22 22) u78 78),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨(R (R Z1675 u80 80) u88 88),Z5237,(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u109 Z2363 109),Z6858,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 Z3134 109),(R (R Z7686 u64 64) u88 88),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3195,Z7770,(R u1 Z11 1)⟩,⟨(R u84 Z970 84),(R (R Z4166 u14 14) u78 78),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1779,(R Z5484 u22 22),Z1779,Z1779⟩,⟨(R u113 Z2512 113),Z6902,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z178,Z3378,Z178,Z178⟩,⟨Z1172,(R (R (R Z4757 u14 14) u78 78) u93 93),Z1172,Z1172⟩,⟨Z1966,Z6094,Z1966,Z1966⟩,⟨(R u49 Z2682 49),(R (R Z7127 u64 64) u71 71),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z359,Z3635,Z359,Z359⟩,⟨Z1358,(R (R (R Z5062 u14 14) u78 78) u93 93),Z1358,Z1358⟩,⟨Z2085,(R Z6452 u88 88),Z2085,Z2085⟩,⟨Z2820,Z7435,Z2820,Z2820⟩⟩,⟨⟨Z559,Z3837,Z559,Z559⟩,⟨Z1573,(R (R (R Z5147 u14 14) u78 78) u93 93),Z1573,Z1573⟩,⟨(R u48 (R u43 Z2247 43) 48),(R Z6710 u64 64),(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,⟨Z2962,(R Z7617 u64 64),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3211,Z7788,(R u65 Z31 65)⟩,⟨Z1042,(R Z4318 u22 22),Z1042,Z1042⟩,⟨Z1838,(R Z5709 u93 93),Z1838,Z1838⟩,⟨(R u49 Z2529 49),(R Z6975 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3489,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1224 u20 20) u22 22),Z4826,(R (R Z1224 u20 20) u22 22),(R (R Z1224 u20 20) u22 22)⟩,⟨Z1988,(R (R Z6168 u64 64) u71 71),Z1988,Z1988⟩,⟨Z2731,(R Z7190 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R (R (R Z400 u71 71) u80 80) u88 88),Z3708,(R (R (R Z400 u71 71) u80 80) u88 88),(R (R (R Z400 u71 71) u80 80) u88 88)⟩,⟨Z1397,(R (R (R Z5094 u14 14) u22 22) u78 78),Z1397,Z1397⟩,⟨Z2155,Z6501,Z2155,Z2155⟩,⟨Z2840,Z7469,Z2840,Z2840⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z3878,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1589,(R (R Z5165 u14 14) u78 78),Z1589,Z1589⟩,⟨(R u45 Z2309 45),(R Z6781 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z2998 u124 124),(R (R Z7642 u64 64) u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3258,(R Z7822 u64 64),(R u65 Z65 65)⟩,⟨Z1130,(R Z4532 u93 93),Z1130,Z1130⟩,⟨Z1873,Z5956,Z1873,Z1873⟩,⟨(R u49 Z2576 49),Z7025,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z276,Z3545,Z276,Z276⟩,⟨Z1307,(R (R (R Z4906 u14 14) u22 22) u78 78),Z1307,Z1307⟩,⟨Z2028,Z6314,Z2028,Z2028⟩,⟨Z2773,Z7239,Z2773,Z2773⟩⟩,⟨⟨Z459,Z3759,Z459,Z459⟩,⟨Z1469,(R (R (R Z5112 u14 14) u78 78) u124 124),Z1469,Z1469⟩,⟨Z2205,(R Z6598 u64 64),Z2205,Z2205⟩,⟨Z2868,(R (R Z7511 u64 64) u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u48 (R u16 Z796 16) 48),(R (R Z4050 u14 14) u78 78),(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨(R Z1622 u93 93),(R (R Z5188 u14 14) u78 78),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u109 Z2326 109),Z6834,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7673 u88 88),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3318,(R Z7845 u64 64),(R u65 Z128 65)⟩,⟨Z1153,Z4644,Z1153,Z1153⟩,⟨Z1890,Z6024,Z1890,Z1890⟩,⟨Z2628,(R Z7079 u71 71),Z2628,Z2628⟩⟩,⟨⟨Z310,Z3579,Z310,Z310⟩,⟨(R u92 Z1336 92),Z4969,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u48 Z2058 48),Z6372,(R u48 Z2058 48),(R u48 Z2058 48)⟩,⟨Z2795,(R Z7289 u64 64),Z2795,Z2795⟩⟩,⟨⟨(R Z510 u78 78),Z3810,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1526,(R (R Z5129 u14 14) u78 78),Z1526,Z1526⟩,⟨(R u107 Z2230 107),Z6660,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2916,(R Z7565 u64 64),Z2916,Z2916⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4138 u14 14) u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5254,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6868 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 Z3145 109),Z7699,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3199,(R Z7775 u64 64),(R u65 Z19 65)⟩,⟨Z988,(R (R (R Z4178 u14 14) u78 78) u124 124),Z988,Z988⟩,⟨Z1784,(R Z5538 u93 93),Z1784,Z1784⟩,⟨(R u113 Z2516 113),Z6932,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3388,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1192,(R (R Z4761 u14 14) u78 78),Z1192,Z1192⟩,⟨Z1972,(R Z6112 u71 71),Z1972,Z1972⟩,⟨(R u49 Z2694 49),(R Z7140 u71 71),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z363,Z3651,Z363,Z363⟩,⟨(R Z1381 u28 28),(R (R Z5066 u14 14) u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2094,(R Z6466 u88 88),Z2094,Z2094⟩,⟨Z2827,(R Z7443 u64 64),Z2827,Z2827⟩⟩,⟨⟨(R u16 Z576 16),Z3859,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1577,(R (R Z5151 u14 14) u78 78),Z1577,Z1577⟩,⟨(R u43 Z2252 43),Z6722,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2971,Z7628,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3235 u47 47) u64 64),(R Z7793 u64 64),(R u1 Z36 1)⟩,⟨(R Z1065 u22 22),(R Z4368 u22 22),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1849,Z5754,Z1849,Z1849⟩,⟨(R u113 Z2549 113),Z7001,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3496,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,Z4860,Z1254,Z1254⟩,⟨Z1992,Z6190,Z1992,Z1992⟩,⟨Z2746,Z7195,Z2746,Z2746⟩⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u88 88),Z3715,(R (R (R Z404 u71 71) u80 80) u88 88),(R (R (R Z404 u71 71) u80 80) u88 88)⟩,⟨(R u92 (R u84 Z1441 84) 92),(R (R (R (R Z5099 u14 14) u22 22) u78 78) u124 124),(R u92 (R u84 Z1441 84) 92),(R u92 (R u84 Z1441 84) 92)⟩,⟨Z2177,Z6528,Z2177,Z2177⟩,⟨Z2846,(R Z7482 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R Z750 u47 47),Z3883,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1604,(R (R Z5170 u14 14) u78 78),Z1604,Z1604⟩,⟨(R u109 Z2313 109),Z6791,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u43 Z3007 43),(R Z7655 u88 88),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3263,(R Z7829 u64 64),(R u65 Z69 65)⟩,⟨Z1140,Z4592,Z1140,Z1140⟩,⟨Z1877,Z5976,Z1877,Z1877⟩,⟨(R u49 Z2588 49),(R Z7033 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z286,Z3551,Z286,Z286⟩,⟨Z1315,(R (R (R Z4910 u14 14) u78 78) u93 93),Z1315,Z1315⟩,⟨(R Z2046 u71 71),Z6325,(R Z2046 u71 71),(R Z2046 u71 71)⟩,⟨Z2777,(R Z7247 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z475,Z3763,Z475,Z475⟩,⟨Z1473,(R (R (R Z5116 u14 14) u78 78) u93 93),Z1473,Z1473⟩,⟨(R u43 Z2213 43),Z6612,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2874,Z7531,Z2874,Z2874⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4082,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1627,(R (R Z5192 u14 14) u78 78),Z1627,Z1627⟩,⟨(R u48 (R u45 Z2330 45) 48),Z6849,(R u48 (R u45 Z2330 45) 48),(R u48 (R u45 Z2330 45) 48)⟩,⟨Z3105,(R Z7678 u88 88),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z159,Z3322,(R Z7850 u64 64),Z159⟩,⟨Z1157,(R Z4684 u124 124),Z1157,Z1157⟩,⟨(R u109 Z1925 109),Z6044,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2645,(R Z7096 u71 71),Z2645,Z2645⟩⟩,⟨⟨Z321,Z3599,Z321,Z321⟩,⟨Z1340,(R Z5002 u93 93),Z1340,Z1340⟩,⟨(R u48 Z2063 48),Z6388,(R u48 Z2063 48),(R u48 Z2063 48)⟩,⟨Z2804,Z7402,Z2804,Z2804⟩⟩,⟨⟨(R u43 Z522 43),Z3817,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1545 u14 14) u22 22),(R (R Z5134 u14 14) u78 78),(R (R Z1545 u14 14) u22 22),(R (R Z1545 u14 14) u22 22)⟩,⟨(R u107 Z2235 107),Z6676,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2930 113),(R Z7576 u88 88),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u84 Z925 84),(R (R (R Z4146 u14 14) u78 78) u93 93),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1754,Z5270,Z1754,Z1754⟩,⟨(R u49 Z2492 49),Z6872,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3165,(R Z7704 u64 64),Z3165,Z3165⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3203,Z7779,(R u65 Z23 65)⟩,⟨(R u92 (R u84 Z1023 84) 92),(R (R Z4184 u14 14) u78 78),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨(R u107 Z1815 107),Z5590,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2520 113),Z6941,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z189,Z3417,Z189,Z189⟩,⟨(R (R Z1198 u71 71) u88 88),(R (R Z4766 u14 14) u78 78),(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨Z1979,(R Z6128 u71 71),Z1979,Z1979⟩,⟨(R u113 Z2712 113),(R Z7146 u71 71),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3671,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u92 Z1387 92),(R (R Z5071 u14 14) u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R Z2100 u112 112),(R Z6480 u88 88),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2832,Z7456,Z2832,Z2832⟩⟩,⟨⟨(R u92 Z607 92),Z3863,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1581,(R (R Z5156 u14 14) u78 78),Z1581,Z1581⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z6733 u71 71),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z2989,(R Z7632 u64 64),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3239,(R Z7802 u64 64),(R u1 Z41 1)⟩,⟨(R Z1090 u93 93),Z4421,(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z1856,Z5759,Z1856,Z1856⟩,⟨(R u113 Z2553 113),Z7005,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z244 u71 71),Z3505,(R Z244 u71 71),(R Z244 u71 71)⟩,⟨Z1266,Z4866,Z1266,Z1266⟩,⟨Z1996,Z6216,Z1996,Z1996⟩,⟨(R Z2759 u22 22),(R Z7214 u64 64),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u1 Z414 1),Z3721,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 (R u84 Z1447 84) 92),(R (R Z5103 u14 14) u78 78),(R u92 (R u84 Z1447 84) 92),(R u92 (R u84 Z1447 84) 92)⟩,⟨Z2197,Z6576,Z2197,Z2197⟩,⟨Z2853,(R Z7488 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R (R Z774 u71 71) u80 80),(R (R Z3978 u14 14) u78 78),(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨Z1608,(R (R (R Z5175 u14 14) u78 78) u124 124),Z1608,Z1608⟩,⟨(R u109 Z2317 109),Z6812,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3041 107),(R (R Z7659 u64 64) u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z88,Z3305,Z7835,Z88⟩,⟨(R Z1144 u88 88),(R Z4612 u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1881,Z5996,Z1881,Z1881⟩,⟨(R u113 Z2604 113),(R Z7047 u71 71),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3564,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1325,(R (R Z4914 u14 14) u78 78),Z1325,Z1325⟩,⟨Z2050,Z6336,Z2050,Z2050⟩,⟨Z2781,(R Z7264 u64 64),Z2781,Z2781⟩⟩,⟨⟨Z489,Z3769,Z489,Z489⟩,⟨Z1487,(R (R Z5120 u14 14) u78 78),Z1487,Z1487⟩,⟨(R u43 Z2222 43),Z6632,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2883,Z7535,Z2883,Z2883⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4121 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1647 u28 28) u64 64),(R Z5224 u93 93),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u45 Z2335 45),Z6853,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3117 45),(R Z7682 u88 88),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3351,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1161,Z4716,Z1161,Z1161⟩,⟨Z1943,(R Z6056 u88 88),Z1943,Z1943⟩,⟨(R u84 Z2661 84),(R (R Z7110 u71 71) u88 88),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z325,Z3614,Z325,Z325⟩,⟨(R u92 Z1345 92),Z5015,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u48 Z2067 48),Z6420,(R u48 Z2067 48),(R u48 Z2067 48)⟩,⟨Z2810,(R Z7410 u64 64),Z2810,Z2810⟩⟩,⟨⟨(R u107 Z545 107),Z3823,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1563,(R (R (R Z5138 u14 14) u78 78) u93 93),Z1563,Z1563⟩,⟨(R u107 Z2239 107),(R Z6686 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2946,Z7597,Z2946,Z2946⟩⟩,⟨⟨Z936,(R (R Z4151 u14 14) u78 78),Z936,Z936⟩,⟨Z1770,Z5281,Z1770,Z1770⟩,⟨(R u49 Z2500 49),(R Z6883 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3181 u64 64),(R Z7711 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3188,(R Z7731 u64 64),(R u1 Z5 1)⟩,⟨(R u84 Z967 84),(R (R Z4160 u14 14) u78 78),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1776,(R Z5433 u22 22),Z1776,Z1776⟩,⟨(R u113 Z2509 113),(R Z6898 u71 71),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3373,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1166,(R (R Z4754 u14 14) u78 78),Z1166,Z1166⟩,⟨Z1962,Z6080,Z1962,Z1962⟩,⟨(R u84 Z2673 84),(R Z7119 u71 71),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z356,Z3619,Z356,Z356⟩,⟨Z1350,(R (R Z5059 u14 14) u78 78),Z1350,Z1350⟩,⟨Z2079,Z6440,Z2079,Z2079⟩,⟨Z2817,(R Z7428 u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u107 Z556 107),Z3829,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1570 u78 78) u93 93),(R (R (R Z5144 u14 14) u78 78) u93 93),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u43 Z2244 43),(R Z6700 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2958,(R Z7604 u64 64),Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3208,Z7784,(R u65 Z28 65)⟩,⟨(R u84 Z1031 84),Z4224,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u107 Z1830 107),(R Z5662 u93 93),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2525 49),(R Z6958 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3470,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1221,(R Z4805 u22 22),Z1221,Z1221⟩,⟨Z1985,(R Z6152 u71 71),Z1985,Z1985⟩,⟨(R u113 Z2720 113),(R (R Z7162 u64 64) u71 71),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z372,Z3684,Z372,Z372⟩,⟨(R u92 Z1392 92),(R (R (R (R Z5091 u14 14) u22 22) u78 78) u93 93),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6492 u64 64) u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2837,Z7462,Z2837,Z2837⟩⟩,⟨⟨(R u45 Z637 45),Z3874,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1586,(R (R (R Z5162 u14 14) u78 78) u124 124),Z1586,Z1586⟩,⟨(R u45 Z2306 45),Z6758,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2995 u124 124),(R Z7638 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3250,(R Z7816 u64 64),(R u65 Z62 65)⟩,⟨Z1127,Z4484,Z1127,Z1127⟩,⟨Z1866,Z5798,Z1866,Z1866⟩,⟨(R u113 Z2558 113),Z7020,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z3524,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1304,Z4885,Z1304,Z1304⟩,⟨(R Z2020 u47 47),(R Z6304 u88 88),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2769,(R Z7234 u88 88),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z446 65),Z3738,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u92 Z1462 92) u124 124),(R (R Z5108 u14 14) u78 78),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨Z2202,Z6592,Z2202,Z2202⟩,⟨(R Z2865 u64 64),(R Z7501 u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u48 (R u16 Z786 16) 48),(R Z4040 u124 124),(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨(R Z1619 u93 93),(R (R Z5181 u14 14) u78 78),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u109 Z2323 109),(R (R Z6828 u64 64) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3054,(R Z7669 u88 88),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3315 u112 112) u124 124),(R Z7842 u64 64),(R u1 Z102 1)⟩,⟨Z1150,Z4628,Z1150,Z1150⟩,⟨Z1887,Z6016,Z1887,Z1887⟩,⟨(R u113 Z2616 113),(R Z7073 u71 71),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z305,Z3574,Z305,Z305⟩,⟨(R Z1330 u28 28),(R (R Z4920 u14 14) u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2055,Z6352,Z2055,Z2055⟩,⟨Z2786,Z7285,Z2786,Z2786⟩⟩,⟨⟨(R Z506 u78 78),Z3799,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1519,(R (R Z5126 u14 14) u78 78),Z1519,Z1519⟩,⟨(R u107 Z2227 107),(R Z6649 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2892 u88 88),(R Z7556 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R (R Z905 u20 20) u22 22),(R (R (R Z4132 u14 14) u22 22) u78 78),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5247 u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2381 u78 78) u112 112),Z6859,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R u109 Z3137 109),(R (R Z7687 u64 64) u88 88),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3196,Z7771,(R u1 Z12 1)⟩,⟨(R u84 Z971 84),(R (R Z4168 u14 14) u78 78),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1780,(R Z5490 u22 22),Z1780,Z1780⟩,⟨(R u113 Z2513 113),(R Z6905 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3380,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1185,(R (R Z4758 u14 14) u78 78),Z1185,Z1185⟩,⟨Z1967,Z6096,Z1967,Z1967⟩,⟨(R u49 Z2686 49),(R Z7137 u71 71),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z360,Z3639,Z360,Z360⟩,⟨Z1360,(R (R Z5063 u14 14) u78 78),Z1360,Z1360⟩,⟨Z2087,(R Z6457 u88 88),Z2087,Z2087⟩,⟨Z2821,Z7436,Z2821,Z2821⟩⟩,⟨⟨Z565,Z3847,Z565,Z565⟩,⟨Z1574,(R (R Z5148 u14 14) u78 78),Z1574,Z1574⟩,⟨(R u48 (R u43 Z2248 43) 48),(R Z6712 u64 64),(R u48 (R u43 Z2248 43) 48),(R u48 (R u43 Z2248 43) 48)⟩,⟨Z2965,Z7618,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3229,Z7789,(R u65 Z32 65)⟩,⟨Z1057,(R Z4338 u22 22),Z1057,Z1057⟩,⟨Z1840,(R Z5713 u93 93),Z1840,Z1840⟩,⟨(R u49 Z2530 49),(R Z6976 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3491,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1225 u22 22),Z4830,(R Z1225 u22 22),(R Z1225 u22 22)⟩,⟨Z1989,Z6174,Z1989,Z1989⟩,⟨Z2734,Z7191,Z2734,Z2734⟩⟩,⟨⟨(R (R Z401 u71 71) u80 80),Z3710,(R (R Z401 u71 71) u80 80),(R (R Z401 u71 71) u80 80)⟩,⟨Z1398,(R (R (R Z5095 u14 14) u22 22) u78 78),Z1398,Z1398⟩,⟨Z2174,Z6508,Z2174,Z2174⟩,⟨Z2841,Z7471,Z2841,Z2841⟩⟩,⟨⟨Z724,Z3880,Z724,Z724⟩,⟨Z1590,(R (R Z5166 u14 14) u78 78),Z1590,Z1590⟩,⟨(R u45 Z2310 45),Z6782,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2999,(R Z7652 u88 88),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3260,Z7825,(R u65 Z66 65)⟩,⟨Z1131,(R (R Z4544 u93 93) u124 124),Z1131,Z1131⟩,⟨Z1874,(R Z5960 u71 71),Z1874,Z1874⟩,⟨(R u49 Z2578 49),(R Z7026 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z277,Z3546,Z277,Z277⟩,⟨Z1312,(R (R Z4907 u14 14) u78 78),Z1312,Z1312⟩,⟨Z2034,Z6316,Z2034,Z2034⟩,⟨Z2774,Z7240,Z2774,Z2774⟩⟩,⟨⟨Z463,Z3760,Z463,Z463⟩,⟨Z1470,(R (R Z5113 u14 14) u78 78),Z1470,Z1470⟩,⟨Z2206,(R Z6600 u64 64),Z2206,Z2206⟩,⟨Z2869,Z7513,Z2869,Z2869⟩⟩,⟨⟨(R u48 (R u16 Z797 16) 48),(R (R Z4051 u14 14) u78 78),(R u48 (R u16 Z797 16) 48),(R u48 (R u16 Z797 16) 48)⟩,⟨Z1623,(R (R Z5189 u14 14) u78 78),Z1623,Z1623⟩,⟨(R u109 Z2327 109),Z6837,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3076 u28 28),(R Z7674 u88 88),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3319,(R Z7847 u64 64),(R u65 Z130 65)⟩,⟨Z1154,Z4648,Z1154,Z1154⟩,⟨(R u45 Z1892 45),(R Z6026 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2633,(R (R Z7081 u64 64) u71 71),Z2633,Z2633⟩⟩,⟨⟨Z314,Z3589,Z314,Z314⟩,⟨(R u92 Z1337 92),(R Z4991 u93 93),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2059,Z6376,Z2059,Z2059⟩,⟨Z2796,(R Z7291 u64 64),Z2796,Z2796⟩⟩,⟨⟨(R Z511 u78 78),Z3811,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1532,(R (R Z5130 u14 14) u78 78),Z1532,Z1532⟩,⟨(R u107 Z2232 107),Z6664,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2921 113),(R Z7566 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4140 u14 14) u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1731,Z5257,Z1731,Z1731⟩,⟨(R (R u48 (R Z2456 u47 47) 48) u64 64),Z6869,(R (R u48 (R Z2456 u47 47) 48) u64 64),(R (R u48 (R Z2456 u47 47) 48) u64 64)⟩,⟨(R Z3153 u93 93),Z7701,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3200,Z7776,(R u65 Z20 65)⟩,⟨(R u92 (R u84 Z1017 84) 92),(R (R (R Z4179 u14 14) u78 78) u124 124),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨(R u43 Z1789 43),(R Z5541 u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2517 113),(R Z6934 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z185,Z3401,Z185,Z185⟩,⟨(R (R Z1195 u71 71) u88 88),(R (R Z4762 u14 14) u78 78),(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨Z1973,(R Z6116 u71 71),Z1973,Z1973⟩,⟨(R u49 Z2700 49),(R Z7141 u71 71),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3653,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1382 u28 28),(R (R Z5067 u14 14) u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R Z2096 u112 112),(R Z6468 u88 88),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2828,Z7453,Z2828,Z2828⟩⟩,⟨⟨(R Z589 u28 28),Z3860,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1578,(R (R Z5153 u14 14) u78 78),Z1578,Z1578⟩,⟨(R u107 Z2270 107),Z6723,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2978,(R Z7629 u64 64),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3236 u47 47) u64 64),Z7794,(R u1 Z38 1)⟩,⟨Z1071,Z4392,Z1071,Z1071⟩,⟨Z1850,Z5755,Z1850,Z1850⟩,⟨(R u113 Z2550 113),Z7002,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3498,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1255,Z4861,Z1255,Z1255⟩,⟨Z1993,Z6198,Z1993,Z1993⟩,⟨Z2748,Z7196,Z2748,Z2748⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3716,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u92 Z1442 92),(R (R (R Z5100 u14 14) u22 22) u78 78),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨Z2178,(R Z6530 u64 64),Z2178,Z2178⟩,⟨Z2847,Z7484,Z2847,Z2847⟩⟩,⟨⟨Z762,Z3884,Z762,Z762⟩,⟨Z1605,(R (R Z5171 u14 14) u78 78),Z1605,Z1605⟩,⟨(R u109 Z2314 109),Z6797,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3009 43),(R Z7656 u88 88),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3292,(R Z7832 u64 64),(R u65 Z70 65)⟩,⟨Z1141,Z4596,Z1141,Z1141⟩,⟨Z1878,Z5980,Z1878,Z1878⟩,⟨(R u49 Z2590 49),(R Z7035 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z289,Z3555,Z289,Z289⟩,⟨Z1316,(R (R Z4911 u14 14) u78 78),Z1316,Z1316⟩,⟨(R Z2047 u71 71),Z6328,(R Z2047 u71 71),(R Z2047 u71 71)⟩,⟨Z2778,Z7257,Z2778,Z2778⟩⟩,⟨⟨Z479,Z3764,Z479,Z479⟩,⟨Z1474,(R (R Z5117 u14 14) u78 78),Z1474,Z1474⟩,⟨(R u43 Z2214 43),Z6616,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2877,Z7532,Z2877,Z2877⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4084,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u16 Z1628 16),(R Z5209 u22 22),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u48 (R u45 Z2331 45) 48),Z6850,(R u48 (R u45 Z2331 45) 48),(R u48 (R u45 Z2331 45) 48)⟩,⟨(R u45 Z3108 45),(R Z7679 u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3327,(R Z7851 u64 64),(R Z162 u20 20)⟩,⟨Z1158,Z4688,Z1158,Z1158⟩,⟨(R u109 Z1930 109),Z6046,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2650 u20 20),(R Z7098 u71 71),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z322,Z3601,Z322,Z322⟩,⟨Z1342,Z5012,Z1342,Z1342⟩,⟨(R u48 Z2064 48),Z6392,(R u48 Z2064 48),(R u48 Z2064 48)⟩,⟨Z2805,Z7403,Z2805,Z2805⟩⟩,⟨⟨(R u43 Z528 43),Z3818,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1556,(R (R (R Z5135 u14 14) u78 78) u124 124),Z1556,Z1556⟩,⟨(R u107 Z2236 107),Z6680,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2934 113),(R (R Z7577 u64 64) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z926,(R (R (R Z4148 u14 14) u78 78) u93 93),Z926,Z926⟩,⟨Z1755,Z5273,Z1755,Z1755⟩,⟨(R u49 Z2495 49),(R Z6873 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3176,Z7706,Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3204,Z7780,(R u65 Z24 65)⟩,⟨(R u92 (R u84 Z1024 84) 92),(R (R Z4186 u14 14) u78 78),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨(R u107 Z1818 107),Z5594,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2521 113),Z6943,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z194,Z3434,Z194,Z194⟩,⟨(R (R Z1199 u71 71) u88 88),(R (R Z4767 u14 14) u78 78),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z1981,(R Z6136 u71 71),Z1981,Z1981⟩,⟨(R u113 Z2713 113),(R Z7152 u71 71),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3672,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u92 Z1388 92),(R (R Z5072 u14 14) u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R Z2101 u112 112),(R Z6484 u88 88),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2833,Z7457,Z2833,Z2833⟩⟩,⟨⟨(R u92 Z611 92),Z3864,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1582,(R (R Z5157 u14 14) u78 78),Z1582,Z1582⟩,⟨(R u45 Z2298 45),(R (R Z6736 u71 71) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2990,(R Z7634 u88 88),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3241,Z7803,(R u1 Z42 1)⟩,⟨Z1091,Z4423,Z1091,Z1091⟩,⟨Z1858,Z5760,Z1858,Z1858⟩,⟨(R u113 Z2554 113),Z7006,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z247,Z3506,Z247,Z247⟩,⟨Z1279,Z4868,Z1279,Z1279⟩,⟨Z2006,Z6220,Z2006,Z2006⟩,⟨(R Z2760 u22 22),(R Z7226 u64 64),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨Z429,Z3722,Z429,Z429⟩,⟨(R u92 (R u84 Z1450 84) 92),(R (R (R Z5104 u14 14) u78 78) u93 93),(R u92 (R u84 Z1450 84) 92),(R u92 (R u84 Z1450 84) 92)⟩,⟨Z2198,Z6580,Z2198,Z2198⟩,⟨Z2856,(R Z7489 u88 88),Z2856,Z2856⟩⟩,⟨⟨(R (R Z775 u71 71) u80 80),(R (R Z3980 u14 14) u78 78),(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨Z1615,(R (R Z5176 u14 14) u78 78),Z1615,Z1615⟩,⟨(R u109 Z2319 109),(R Z6817 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3042 107),(R Z7661 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3311 u112 112) u124 124),(R Z7836 u64 64),(R u1 Z89 1)⟩,⟨(R Z1145 u88 88),Z4616,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1882,Z6000,Z1882,Z1882⟩,⟨(R u113 Z2605 113),(R Z7051 u71 71),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z296,Z3566,Z296,Z296⟩,⟨Z1326,(R (R Z4915 u14 14) u78 78),Z1326,Z1326⟩,⟨(R u48 Z2051 48),Z6340,(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨Z2782,Z7267,Z2782,Z2782⟩⟩,⟨⟨Z495,Z3774,Z495,Z495⟩,⟨Z1488,(R (R Z5121 u14 14) u78 78),Z1488,Z1488⟩,⟨(R u43 Z2223 43),Z6636,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2888 u88 88),Z7536,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4122 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u92 Z1652 92),Z5225,(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u45 Z2337 45),Z6854,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 Z3119 45),(R Z7683 u88 88),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3352,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1162,(R Z4724 u124 124),Z1162,Z1162⟩,⟨Z1950,Z6068,Z1950,Z1950⟩,⟨(R u84 Z2664 84),(R (R Z7111 u71 71) u88 88),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z326,Z3615,Z326,Z326⟩,⟨(R u92 Z1346 92),(R Z5018 u124 124),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2068,Z6424,Z2068,Z2068⟩,⟨Z2811,(R Z7422 u64 64),Z2811,Z2811⟩⟩,⟨⟨(R u107 Z547 107),Z3825,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1566 u78 78) u93 93),(R (R (R Z5139 u14 14) u78 78) u93 93),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u107 Z2240 107),Z6692,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2947,Z7599,Z2947,Z2947⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4152 u14 14) u78 78),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1771,Z5294,Z1771,Z1771⟩,⟨(R u49 Z2505 49),(R Z6886 u71 71),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3182 u64 64),(R Z7717 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3189,(R Z7732 u64 64),(R u1 Z7 1)⟩,⟨(R u84 Z968 84),(R (R Z4162 u14 14) u78 78),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1777,(R Z5435 u22 22),Z1777,Z1777⟩,⟨(R u113 Z2510 113),(R Z6899 u71 71),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z176,Z3375,Z176,Z176⟩,⟨Z1167,(R (R Z4755 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1964,Z6084,Z1964,Z1964⟩,⟨(R Z2675 u124 124),(R Z7122 u71 71),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z357,Z3620,Z357,Z357⟩,⟨Z1352,(R (R Z5060 u14 14) u78 78),Z1352,Z1352⟩,⟨Z2081,Z6444,Z2081,Z2081⟩,⟨Z2818,(R Z7432 u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u107 Z557 107),Z3830,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1571 u78 78),(R (R (R (R Z5145 u14 14) u78 78) u93 93) u124 124),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u43 Z2245 43),(R Z6705 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2959,Z7607,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3209,(R Z7786 u64 64),(R u65 Z29 65)⟩,⟨(R u92 (R u84 Z1035 84) 92),Z4238,(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z1833,Z5671,Z1833,Z1833⟩,⟨(R u49 Z2526 49),(R Z6973 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z205 1),Z3472,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z1222 u20 20) u22 22),Z4813,(R (R Z1222 u20 20) u22 22),(R (R Z1222 u20 20) u22 22)⟩,⟨Z1986,(R Z6156 u71 71),Z1986,Z1986⟩,⟨(R u113 Z2725 113),(R (R Z7166 u64 64) u71 71),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3686,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u92 Z1394 92),(R (R (R Z5092 u14 14) u22 22) u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6498,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2838,Z7466,Z2838,Z2838⟩⟩,⟨⟨(R u109 Z657 109),Z3875,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1587,(R (R Z5163 u14 14) u78 78),Z1587,Z1587⟩,⟨(R u45 Z2307 45),Z6759,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z2996 u124 124),(R Z7640 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3252,(R Z7817 u64 64),(R u65 Z63 65)⟩,⟨Z1128,Z4492,Z1128,Z1128⟩,⟨Z1867,Z5819,Z1867,Z1867⟩,⟨Z2574,(R Z7021 u64 64),Z2574,Z2574⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3525,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R Z1305 u93 93),Z4899,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R Z2021 u47 47),Z6306,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2770,(R Z7236 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z449 65),Z3756,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1467,(R (R Z5109 u14 14) u78 78),Z1467,Z1467⟩,⟨Z2203,Z6596,Z2203,Z2203⟩,⟨(R Z2866 u64 64),(R Z7503 u88 88),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u48 (R u16 Z787 16) 48),Z4044,(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨(R Z1620 u93 93),(R (R Z5182 u14 14) u78 78),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u109 Z2324 109),Z6830,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3073 u64 64),(R Z7671 u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3316 u112 112) u124 124),Z7843,(R u1 Z104 1)⟩,⟨Z1151,Z4636,Z1151,Z1151⟩,⟨Z1888,Z6020,Z1888,Z1888⟩,⟨(R u113 Z2617 113),(R Z7074 u71 71),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z308,Z3575,Z308,Z308⟩,⟨(R u92 Z1334 92),Z4930,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2056,(R Z6356 u88 88),Z2056,Z2056⟩,⟨Z2787,(R Z7286 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R Z507 u78 78),Z3800,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1520,(R (R (R Z5127 u14 14) u78 78) u93 93),Z1520,Z1520⟩,⟨(R u107 Z2228 107),Z6653,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2893,(R Z7563 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R (R Z4134 u14 14) u78 78),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5248,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6860,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3139 109),Z7697,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3197,Z7772,(R u1 Z14 1)⟩,⟨(R u84 Z972 84),(R (R Z4174 u14 14) u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1781,(R Z5521 u93 93),Z1781,Z1781⟩,⟨(R u113 Z2514 113),Z6910,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z180,Z3382,Z180,Z180⟩,⟨Z1187,(R (R Z4759 u14 14) u78 78),Z1187,Z1187⟩,⟨Z1969,(R Z6098 u64 64),Z1969,Z1969⟩,⟨(R u49 Z2687 49),(R Z7138 u71 71),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3641,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1371,(R (R Z5064 u14 14) u78 78),Z1371,Z1371⟩,⟨Z2088,(R Z6460 u88 88),Z2088,Z2088⟩,⟨Z2822,Z7438,Z2822,Z2822⟩⟩,⟨⟨(R u16 Z566 16),Z3854,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1575,(R (R Z5149 u14 14) u78 78),Z1575,Z1575⟩,⟨(R u48 (R u43 Z2249 43) 48),(R Z6713 u71 71),(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩,⟨Z2968,(R Z7622 u64 64),Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3232 u47 47) u64 64),(R Z7790 u64 64),(R u65 Z34 65)⟩,⟨(R Z1063 u22 22),(R Z4355 u22 22),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1841,(R (R Z5714 u93 93) u124 124),Z1841,Z1841⟩,⟨(R u49 Z2531 49),(R (R Z6981 u64 64) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3493,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1226 u20 20),Z4834,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z1990,Z6184,Z1990,Z1990⟩,⟨Z2737,Z7193,Z2737,Z2737⟩⟩,⟨⟨(R (R Z402 u71 71) u88 88),Z3712,(R (R Z402 u71 71) u88 88),(R (R Z402 u71 71) u88 88)⟩,⟨Z1412,(R (R (R Z5096 u14 14) u22 22) u78 78),Z1412,Z1412⟩,⟨Z2175,Z6520,Z2175,Z2175⟩,⟨Z2843,Z7474,Z2843,Z2843⟩⟩,⟨⟨(R u16 Z729 16),Z3881,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1591,(R (R Z5168 u14 14) u78 78),Z1591,Z1591⟩,⟨(R u45 Z2311 45),Z6784,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3002 43),(R Z7653 u88 88),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3261,(R Z7826 u64 64),(R u65 Z67 65)⟩,⟨Z1138,Z4556,Z1138,Z1138⟩,⟨Z1875,Z5964,Z1875,Z1875⟩,⟨(R u49 Z2579 49),(R Z7030 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z283,Z3547,Z283,Z283⟩,⟨Z1313,(R (R Z4908 u14 14) u78 78),Z1313,Z1313⟩,⟨Z2043,Z6320,Z2043,Z2043⟩,⟨Z2775,Z7242,Z2775,Z2775⟩⟩,⟨⟨Z469,Z3761,Z469,Z469⟩,⟨Z1471,(R (R Z5114 u14 14) u78 78),Z1471,Z1471⟩,⟨(R u43 Z2210 43),Z6604,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2871,Z7514,Z2871,Z2871⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R (R Z4052 u14 14) u78 78),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨(R Z1624 u93 93),(R (R (R Z5190 u14 14) u78 78) u124 124),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u109 Z2328 109),(R Z6838 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7675 u88 88),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3320,(R Z7848 u64 64),(R Z139 u71 71)⟩,⟨Z1155,Z4678,Z1155,Z1155⟩,⟨(R u109 Z1918 109),(R Z6032 u71 71),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2636,(R (R Z7083 u71 71) u88 88),Z2636,Z2636⟩⟩,⟨⟨Z317,Z3591,Z317,Z317⟩,⟨Z1338,Z4992,Z1338,Z1338⟩,⟨(R u48 Z2060 48),Z6380,(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨Z2797,(R Z7292 u64 64),Z2797,Z2797⟩⟩,⟨⟨Z512,Z3813,Z512,Z512⟩,⟨(R Z1541 u22 22),(R (R Z5131 u14 14) u78 78),(R Z1541 u22 22),(R Z1541 u22 22)⟩,⟨(R u107 Z2233 107),(R Z6670 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2924 113),(R Z7567 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4142 u14 14) u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1742,(R Z5258 u93 93),Z1742,Z1742⟩,⟨(R u49 Z2490 49),Z6870,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3158,Z7702,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3201,Z7777,(R u65 Z21 65)⟩,⟨(R u84 Z1018 84),(R (R (R Z4180 u14 14) u78 78) u124 124),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u43 Z1802 43),Z5550,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2518 113),Z6937,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3405,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1196 u88 88),(R (R Z4764 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1975,(R Z6120 u71 71),Z1975,Z1975⟩,⟨Z2705,(R Z7142 u71 71),Z2705,Z2705⟩⟩,⟨⟨Z365,Z3654,Z365,Z365⟩,⟨(R Z1383 u28 28),(R (R Z5069 u14 14) u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R Z2097 u112 112),(R Z6470 u88 88),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2830,Z7454,Z2830,Z2830⟩⟩,⟨⟨(R u92 Z594 92),Z3861,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1579,(R (R (R Z5154 u14 14) u78 78) u124 124),Z1579,Z1579⟩,⟨(R u107 Z2272 107),Z6725,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2979,Z7630,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3237 u47 47),(R Z7795 u64 64),(R u1 Z39 1)⟩,⟨Z1072,Z4400,Z1072,Z1072⟩,⟨Z1852,Z5757,Z1852,Z1852⟩,⟨(R u113 Z2551 113),Z7003,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3500,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1258,Z4864,Z1258,Z1258⟩,⟨Z1994,Z6208,Z1994,Z1994⟩,⟨(R Z2756 u22 22),Z7200,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z406,Z3718,Z406,Z406⟩,⟨(R u92 (R u84 Z1444 84) 92),(R (R (R Z5101 u14 14) u22 22) u78 78),(R u92 (R u84 Z1444 84) 92),(R u92 (R u84 Z1444 84) 92)⟩,⟨Z2179,(R Z6532 u64 64),Z2179,Z2179⟩,⟨Z2850,(R Z7485 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z3885,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨Z1606,(R (R Z5172 u14 14) u78 78),Z1606,Z1606⟩,⟨(R u109 Z2315 109),Z6800,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3018 43),(R Z7657 u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3294,Z7833,(R u65 Z71 65)⟩,⟨(R Z1142 u88 88),Z4600,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1879,(R Z5984 u88 88),Z1879,Z1879⟩,⟨(R u113 Z2602 113),(R Z7036 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z292,Z3557,Z292,Z292⟩,⟨Z1317,(R (R Z4912 u14 14) u78 78),Z1317,Z1317⟩,⟨(R Z2048 u71 71),Z6330,(R Z2048 u71 71),(R Z2048 u71 71)⟩,⟨Z2779,Z7259,Z2779,Z2779⟩⟩,⟨⟨(R Z480 u14 14),Z3765,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1475,(R (R Z5118 u14 14) u78 78),Z1475,Z1475⟩,⟨(R u43 Z2216 43),Z6620,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2878,Z7533,Z2878,Z2878⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4108,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u16 Z1633 16),(R Z5216 u22 22),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u48 (R u45 Z2332 45) 48),Z6851,(R u48 (R u45 Z2332 45) 48),(R u48 (R u45 Z2332 45) 48)⟩,⟨(R u45 Z3113 45),(R Z7680 u88 88),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3328,(R Z7852 u64 64),(R Z164 u20 20)⟩,⟨Z1159,Z4692,Z1159,Z1159⟩,⟨(R u109 Z1931 109),Z6048,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2651 u20 20),(R (R Z7107 u71 71) u88 88),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z323,Z3602,Z323,Z323⟩,⟨Z1343,Z5013,Z1343,Z1343⟩,⟨Z2065,(R Z6404 u88 88),Z2065,Z2065⟩,⟨Z2807,Z7404,Z2807,Z2807⟩⟩,⟨⟨(R u43 Z531 43),Z3820,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1558,(R (R Z5136 u14 14) u78 78),Z1558,Z1558⟩,⟨(R u107 Z2237 107),Z6682,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2937 113),Z7580,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z927,(R (R Z4149 u14 14) u78 78),Z927,Z927⟩,⟨Z1756,Z5276,Z1756,Z1756⟩,⟨(R u49 Z2496 49),(R Z6880 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3179 u64 64),Z7707,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3205,(R Z7781 u64 64),(R u65 Z25 65)⟩,⟨(R u84 Z1025 84),(R (R Z4188 u14 14) u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u107 Z1819 107),Z5597,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2522,Z6950,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z195 1),Z3437,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1209,Z4777,Z1209,Z1209⟩,⟨Z1982,(R Z6140 u71 71),Z1982,Z1982⟩,⟨(R u113 Z2714 113),(R Z7155 u71 71),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z369,Z3675,Z369,Z369⟩,⟨(R u92 Z1389 92),(R (R (R Z5088 u14 14) u22 22) u78 78),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6488 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2834,Z7458,Z2834,Z2834⟩⟩,⟨⟨(R Z613 u80 80),Z3866,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1583,(R (R Z5158 u14 14) u78 78),Z1583,Z1583⟩,⟨(R u45 Z2299 45),(R Z6739 u71 71),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2991,(R Z7635 u88 88),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3242,Z7806,(R u1 Z43 1)⟩,⟨(R Z1093 u93 93),Z4456,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1859,Z5770,Z1859,Z1859⟩,⟨(R u113 Z2555 113),(R Z7008 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3517,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1296,Z4872,Z1296,Z1296⟩,⟨Z2012,Z6294,Z2012,Z2012⟩,⟨Z2762,(R Z7227 u88 88),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z434 65),Z3733,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1451 92),(R (R Z5105 u14 14) u78 78),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨Z2199,Z6582,Z2199,Z2199⟩,⟨Z2859,Z7492,Z2859,Z2859⟩⟩,⟨⟨(R Z776 u71 71),(R Z3991 u22 22),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1616,(R (R Z5177 u14 14) u78 78),Z1616,Z1616⟩,⟨(R u109 Z2320 109),(R Z6820 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3044 107),(R Z7665 u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3312 u124 124),Z7837,(R u1 Z91 1)⟩,⟨(R Z1147 u88 88),Z4620,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1884,Z6005,Z1884,Z1884⟩,⟨(R u113 Z2612 113),(R (R Z7052 u64 64) u71 71),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3569,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1327,(R (R Z4917 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2052,Z6344,Z2052,Z2052⟩,⟨Z2783,Z7270,Z2783,Z2783⟩⟩,⟨⟨Z500,Z3793,Z500,Z500⟩,⟨Z1489,(R (R Z5123 u14 14) u78 78),Z1489,Z1489⟩,⟨(R u43 Z2224 43),Z6640,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2889 u88 88),(R Z7538 u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4123 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u92 Z1658 92),Z5234,(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u109 Z2360 109),(R Z6855 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 Z3121 45),(R (R Z7684 u64 64) u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z172,Z3353,Z172,Z172⟩,⟨Z1163,(R (R Z4733 u14 14) u78 78),Z1163,Z1163⟩,⟨Z1955,Z6070,Z1955,Z1955⟩,⟨Z2666,(R (R Z7112 u71 71) u88 88),Z2666,Z2666⟩⟩,⟨⟨Z353,Z3616,Z353,Z353⟩,⟨(R u92 Z1347 92),Z5019,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u48 Z2069 48),Z6428,(R u48 Z2069 48),(R u48 Z2069 48)⟩,⟨Z2812,(R Z7423 u88 88),Z2812,Z2812⟩⟩,⟨⟨(R u107 Z548 107),Z3826,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1567 u93 93),(R (R (R Z5140 u14 14) u78 78) u93 93),(R Z1567 u93 93),(R Z1567 u93 93)⟩,⟨(R u107 Z2241 107),Z6694,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2949,Z7600,Z2949,Z2949⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4154 u14 14) u78 78),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1772,Z5297,Z1772,Z1772⟩,⟨(R u113 Z2506 113),(R (R Z6889 u71 71) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3184 u64 64),(R Z7722 u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38928 ok38928)
