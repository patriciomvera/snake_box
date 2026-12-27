import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s20763 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9371765728147973521432) (lf 286725) (lf 286725)) (node (lf 12215287987) (lf 294945) (lf 12215287987) (lf 12215287987)) (node (lf 119311441748167) (lf 11141021734) (lf 119311441748167) (lf 119311441748167)) (lf 3162383)) (node (node (lf 9346855575561) (lf 7896107270340352737310) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622825) (lf 8781289765007005958152) (lf 16711622825) (lf 16711622825)) (lf 14832853197) (lf 3440961)) (node (node (lf 14698127515) (lf 9298077842039919706156) (lf 14698127515) (lf 14698127515)) (node (lf 1564833) (lf 7748524300655548481548) (lf 1564833) (lf 1564833)) (lf 1957999) (lf 3211639)) (node (node (lf 12215189671) (lf 8043744299713359953998) (lf 12215189671) (lf 12215189671)) (node (lf 61029271330831) (lf 8781541974282720559126) (lf 61029271330831) (lf 61029271330831)) (lf 1702429936633724986) (lf 7379400274593406222360))) (node (node (node (lf 92919001391241) (lf 9371873814539030609944) (lf 92919001391241) (lf 92919001391241)) (node (lf 31339772796951) (lf 13288128545) (lf 31339772796951) (lf 31339772796951)) (node (lf 8191327264458147414166) (lf 135253218738246) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244315)) (node (node (lf 7674638256168252850312) (lf 8855220874082240544808) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1548349) (lf 693629117190586376) (lf 1548349) (lf 1548349)) (lf 8523603999) (lf 3260747)) (node (node (lf 14832345229) (lf 9298239972726016966702) (lf 14832345229) (lf 14832345229)) (node (lf 14228750536) (lf 9076473702282449567758) (lf 14228750536) (lf 14228750536)) (lf 111225898279995991998988336) (lf 3391869)) (node (node (lf 1417261) (lf 9372063014101892137072) (lf 1417261) (lf 1417261)) (node (lf 7583965261) (lf 747682207518474266) (lf 7583965261) (lf 7583965261)) (lf 2089087) (lf 8043492068447412797464))) (node (node (node (lf 24740957888517) (lf 9150296715071022415900) (lf 24740957888517) (lf 24740957888517)) (node (lf 135802102669491) (lf 17249026170) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564368585) (lf 16778215532) (lf 14564368585) (lf 14564368585)) (lf 3326245)) (node (node (lf 1252047979033067543) (lf 7600896320263237877800) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685058205) (lf 9076689871766028861448) (lf 12685058205) (lf 12685058205)) (lf 1056861) (lf 3473751)) (node (node (lf 105014031999119) (lf 9371846809433940754486) (lf 105014031999119) (lf 105014031999119)) (node (lf 99135754527527676485877768) (lf 801718805977251854) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 69827109511255) (lf 1080956277062172707)) (node (node (lf 131403519221927) (lf 1157533965281181708) (lf 131403519221927) (lf 131403519221927)) (node (lf 185823237144659) (lf 9224173762259030786074) (lf 185823237144659) (lf 185823237144659)) (lf 1056881) (lf 8855193843688383250456))) (node (node (node (lf 43432789811215) (lf 6715371534432717832222) (lf 43432789811215) (lf 43432789811215)) (node (lf 9076653869361651826838) (lf 141303216980076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855771) (lf 1108000964973789266) (lf 138003407855771) (lf 138003407855771)) (lf 3162419)) (node (node (lf 14563877015) (lf 8043744278822639026216) (lf 14563877015) (lf 14563877015)) (node (lf 12819325111) (lf 9395535884) (lf 12819325111) (lf 12819325111)) (lf 66528037642313) (lf 3178857)) (node (node (lf 319523) (lf 8855365006862502707272) (lf 319523) (lf 319523)) (node (lf 7315529805) (lf 6567734527049943171094) (lf 7315529805) (lf 7315529805)) (lf 66528440393833) (lf 1144050653250650147)) (node (node (lf 7583703057) (lf 1157540563022135318) (lf 7583703057) (lf 7583703057)) (node (lf 14832804051) (lf 884772) (lf 14832804051) (lf 14832804051)) (lf 3350935) (lf 8855220865286147522584)))) (node (node (node (node (lf 2483134469) (lf 7600959361861928157208) (lf 2483134469) (lf 2483134469)) (node (lf 31339638579237) (lf 141299189956644) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804250415255) (lf 115460666966066) (lf 135804250415255) (lf 135804250415255)) (lf 3408145)) (node (node (lf 44531361898505) (lf 8855364983772758523934) (lf 44531361898505) (lf 44531361898505)) (node (lf 11584834534455804051482) (lf 675614713312362504) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 16980353237) (lf 3162439)) (node (node (lf 14698373275) (lf 9298140892434703007788) (lf 14698373275) (lf 14698373275)) (node (lf 1548449) (lf 891789699818504204) (lf 1548449) (lf 1548449)) (lf 69826438094895) (lf 3408249)) (node (node (lf 22542605918217) (lf 9298239990318203011150) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405666967695) (lf 9224317875248083648534) (lf 131405666967695) (lf 131405666967695)) (lf 139654890217690) (lf 9297861658262689251352))) (node (node (node (lf 92369178460297) (lf 9371909843336049639448) (lf 92369178460297) (lf 92369178460297)) (node (lf 34638307680279) (lf 14093918290) (lf 34638307680279) (lf 34638307680279)) (node (lf 5973401685) (lf 130855977467986) (lf 5973401685) (lf 5973401685)) (lf 3375389)) (node (node (lf 14295670937) (lf 7600869298665473605672) (lf 14295670937) (lf 14295670937)) (node (lf 8389107771) (lf 74774575611912) (lf 8389107771) (lf 8389107771)) (lf 14967070879) (lf 3457357)) (node (node (lf 34636696870927) (lf 9371765743541136310324) (lf 34636696870927) (lf 34636696870927)) (node (lf 179226167279687) (lf 1071934784022020110) (lf 179226167279687) (lf 179226167279687)) (lf 140753663541424) (lf 3506557)) (node (node (lf 103365905588364) (lf 1157502079175065608) (lf 103365905588364) (lf 103365905588364)) (node (lf 7583965201) (lf 10335617050) (lf 7583965201) (lf 7583965201)) (lf 115457138711704186097745982) (lf 9371657641756916432920))) (node (node (node (lf 9887797121270329483268) (lf 7379454319987958022172) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 105015642841255) (lf 141300532576326) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564270233) (lf 16509747316) (lf 14564270233) (lf 14564270233)) (lf 3260711)) (node (node (lf 118209782161559) (lf 7600959370658021179432) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091037) (lf 7305550241306580729868) (lf 16980091037) (lf 16980091037)) (lf 1827037) (lf 3408225)) (node (node (lf 8191210140627843104910) (lf 9372026953419035902006) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 114912455614601) (lf 891790799330131982) (lf 114912455614601) (lf 114912455614601)) (lf 1684415537923154006) (lf 1080959575597105187)) (node (node (lf 1071961176731410598) (lf 1157560353560641548) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 119861130461395) (lf 9224263834251578359834) (lf 119861130461395) (lf 119861130461395)) (lf 2105585) (lf 6420241640352802766872))) (node (node (node (lf 9961593105864873607183) (lf 7822176178857304195102) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 3825639465) (lf 141304022384756) (lf 3825639465) (lf 3825639465)) (lf 1126020867820241050) (lf 3309875)) (node (node (lf 32437673631771) (lf 9372026945722454507560) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292335) (lf 1125976880844144652) (lf 12819292335) (lf 12819292335)) (lf 1621361844068098120) (lf 3244397)) (node (node (lf 29139809902597) (lf 9298239987019668127816) (lf 29139809902597) (lf 29139809902597)) (node (lf 12249124504285802504204) (lf 8781343815899115896854) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 113643749955257345633878072) (lf 7895891089861657165840)) (node (node (lf 16174686383) (lf 1157560354231730198) (lf 16174686383) (lf 16174686383)) (node (lf 1810645) (lf 16778215460) (lf 1810645) (lf 1810645)) (lf 3514795) (lf 6715425574329711493144)))) (node (node (node (node (lf 22541129293829) (lf 9371846792941266337816) (lf 22541129293829) (lf 22541129293829)) (node (lf 11363464596172608782372) (lf 11141390374) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 135804116164807) (lf 11946328114) (lf 135804116164807) (lf 135804116164807)) (lf 3227927)) (node (node (lf 79724190736521) (lf 9298275992726942973982) (lf 79724190736521) (lf 79724190736521)) (node (lf 138001394393267) (lf 693629111821877256) (lf 138001394393267) (lf 138001394393267)) (lf 16980353181) (lf 3293511)) (node (node (lf 10478164982626875817996) (lf 8043618181331607306286) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1450145) (lf 9076870017950147264524) (lf 1450145) (lf 1450145)) (lf 139654084813006) (lf 3506553)) (node (node (lf 89462576903014139050622984) (lf 9298140915524447191126) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1071978771065200838) (lf 891797393312612378) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 139654822838458) (lf 6641539518842936737816))) (node (node (node (lf 900812294652559497) (lf 9372080980121890029592) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 34638307581975) (lf 884769) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901717) (lf 884840) (lf 8120901717) (lf 8120901717)) (lf 3490077)) (node (node (lf 14228553880) (lf 7379517376979811090472) (lf 14228553880) (lf 14228553880)) (node (lf 4094009373) (lf 108860778528776) (lf 4094009373) (lf 4094009373)) (lf 17114587343) (lf 3227987)) (node (node (lf 52231030431767) (lf 8043708256622689763380) (lf 52231030431767) (lf 52231030431767)) (node (lf 13826064583) (lf 108861181181966) (lf 13826064583) (lf 13826064583)) (lf 68727597867061) (lf 1080943082922598416)) (node (node (lf 12617883788) (lf 141296371826696) (lf 12617883788) (lf 12617883788)) (node (lf 14027448465) (lf 135250265948186) (lf 14027448465) (lf 14027448465)) (lf 9445881521099734106302) (lf 6715371531134182948888))) (node (node (node (lf 11611119757) (lf 9371765730346996776988) (lf 11611119757) (lf 11611119757)) (node (lf 135801968418983) (lf 1157562556476244038) (lf 135801968418983) (lf 135801968418983)) (node (lf 8255135827) (lf 945864780378947654) (lf 8255135827) (lf 8255135827)) (lf 3424553)) (node (node (lf 117659959230615) (lf 9298059825442386935848) (lf 117659959230615) (lf 117659959230615)) (node (lf 4228341791) (lf 675616912335618060) (lf 4228341791) (lf 4228341791)) (lf 1810649) (lf 3514795)) (node (node (lf 270365) (lf 7896107285733515526202) (lf 270365) (lf 270365)) (node (lf 972891882211819656) (lf 1071934784022577166) (lf 972891882211819656) (lf 972891882211819656)) (lf 136905775308983) (lf 1144013269854748707)) (node (node (lf 1450033) (lf 17248141326) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 1125984577426096154) (lf 1744981) (lf 1744981)) (lf 3219847) (lf 6641611576436974796824))) (node (node (node (lf 13892722831) (lf 7600842271570151194654) (lf 13892722831) (lf 13892722831)) (node (lf 12416639157) (lf 630578721601978376) (lf 12416639157) (lf 12416639157)) (lf 6241869853) (lf 3359031)) (node (node (lf 1270046982769180699) (lf 8855220876281263800364) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 17114325167) (lf 115458116829196) (lf 17114325167) (lf 17114325167)) (lf 68727060930637) (lf 3408241)) (node (node (lf 10773132750418740527108) (lf 8855365009061525962828) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1695823) (lf 108861718052886) (lf 1695823) (lf 1695823)) (lf 140754200232120) (lf 6862963493724590800912)) (node (node (lf 16174686353) (lf 17248239642) (lf 16174686353) (lf 16174686353)) (node (lf 52232641470487) (lf 1071972167417741348) (lf 52232641470487) (lf 52232641470487)) (lf 3211529) (lf 6863008534118911098904)))) (node (node (node (node (lf 40134926016521) (lf 8043708241229526974488) (lf 40134926016521) (lf 40134926016521)) (node (lf 12685058227) (lf 11945787425) (lf 12685058227) (lf 12685058227)) (node (lf 122609976533143) (lf 13288407110) (lf 122609976533143) (lf 122609976533143)) (lf 3424537)) (node (node (lf 114910844559497) (lf 8855211866882985787432) (lf 114910844559497) (lf 114910844559497)) (node (lf 855787295844221082) (lf 7748326140072920563720) (lf 855787295844221082) (lf 855787295844221082)) (lf 6376054863) (lf 3490121)) (node (node (lf 10537361549) (lf 7896107279136445759534) (lf 10537361549) (lf 10537361549)) (node (lf 14295867593) (lf 7305586271203111387150) (lf 14295867593) (lf 14295867593)) (lf 139654017433774) (lf 3244411)) (node (node (lf 96768366002312) (lf 9372081014206750490710) (lf 96768366002312) (lf 96768366002312)) (node (lf 1071978770998018190) (lf 1071941381091786778) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 114852675792886373586534460) (lf 7526983234382605828120))) (node (node (node (lf 10335928460) (lf 6715326497336932417564) (lf 10335928460) (lf 10335928460)) (node (lf 93696104730989123407855638) (lf 2105460) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384981) (lf 16778215528) (lf 14564384981) (lf 14564384981)) (lf 3195173)) (node (node (lf 47832447049751) (lf 8043600163634562908200) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107373) (lf 130851011411976) (lf 12685107373) (lf 12685107373)) (lf 778329) (lf 3391829)) (node (node (lf 86441664369572614550765582) (lf 7822320307239519846454) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 57729796874311) (lf 9530408974) (lf 57729796874311) (lf 57729796874311)) (lf 1675407239156768820) (lf 927828389891694622)) (node (node (lf 61026049777679) (lf 141296639705100) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948553) (lf 801725403047018522) (lf 16174948553) (lf 16174948553)) (lf 2105473) (lf 7600815246673852039192))) (node (node (node (lf 112711552966797) (lf 9372080982320913285148) (lf 112711552966797) (lf 112711552966797)) (node (lf 135801968320663) (lf 17247862888) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357961242) (lf 108858899759174) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3457325)) (node (node (lf 10330573028833030774806) (lf 8855364989270316662824) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8523341879) (lf 675616917704327180) (lf 8523341879) (lf 8523341879)) (lf 2105561) (lf 3228003)) (node (node (lf 1319069) (lf 9298122885732774887482) (lf 1319069) (lf 1319069)) (node (lf 22146564172) (lf 9076870019049658892302) (lf 22146564172) (lf 22146564172)) (lf 136356019486902) (lf 1144027563506122787)) (node (node (lf 3288702993) (lf 141296774578190) (lf 3288702993) (lf 3288702993)) (node (lf 12544308438262711230546) (lf 11945787428) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 3285391) (lf 7600842268271616311320))) (node (node (node (lf 13892968591) (lf 7379535385880762466334) (lf 13892968591) (lf 13892968591)) (node (lf 12416622761) (lf 78074452492296) (lf 12416622761) (lf 12416622761)) (lf 8389369933) (lf 3506491)) (node (node (lf 10671595675) (lf 8043618180232095678508) (lf 10671595675) (lf 10671595675)) (node (lf 96718788214909369626001440) (lf 9396191244) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1639378441600868428) (lf 3506545)) (node (node (lf 1324087979945549858) (lf 9298239989218691383372) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 6375989263) (lf 130851950936086) (lf 6375989263) (lf 6375989263)) (lf 68727731871803) (lf 5829873772398985314328)) (node (node (lf 1378133375302656034) (lf 141297579819034) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 65427317907479) (lf 108862791794726) (lf 65427317907479) (lf 65427317907479)) (lf 3178765) (lf 7896026202248525037592))))) (node (node (node (node (node (lf 17314365444) (lf 7379535382582227583000) (lf 17314365444) (lf 17314365444)) (node (lf 12483723443) (lf 1318948) (lf 12483723443) (lf 12483723443)) (node (lf 135804250415315) (lf 135251071254566) (lf 135804250415315) (lf 135804250415315)) (lf 3211535)) (node (node (lf 26939175854093) (lf 8043681222930297585694) (lf 26939175854093) (lf 26939175854093)) (node (lf 16711622809) (lf 639585921662042120) (lf 16711622809) (lf 16711622809)) (lf 16980353243) (lf 3473729)) (node (node (lf 120409073885339) (lf 9371864818334892130348) (lf 120409073885339) (lf 120409073885339)) (node (lf 2105535) (lf 891789699013197836) (lf 2105535) (lf 2105535)) (lf 69826572574799) (lf 3252619)) (node (node (lf 12215238823) (lf 9298122896727891165262) (lf 12215238823) (lf 12215238823)) (node (lf 100949364644900102929432590) (lf 9076689879462610255894) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140204713140411) (lf 7600761203478323494936))) (node (node (node (lf 110511187435657) (lf 7896161310237346398232) (lf 110511187435657) (lf 110511187435657)) (node (lf 31339772698647) (lf 13288611910) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 137452242026566) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3277083)) (node (node (lf 7674638256168252833928) (lf 9150368779262130241576) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094124085) (lf 9224065665972369047560) (lf 4094124085) (lf 4094124085)) (lf 14967070935) (lf 3293515)) (node (node (lf 8117414157133615939724) (lf 9372026949020989390894) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 693632410356760590) (lf 1630279) (lf 1630279)) (lf 111225898279994892218925104) (lf 3416479)) (node (node (lf 59926403915789) (lf 9372081028500401651824) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436448785) (lf 97866870046746) (lf 5436448785) (lf 5436448785)) (lf 69827243729007) (lf 8855148807692109463576))) (node (node (node (lf 42334217674757) (lf 9297870667660967264284) (lf 42334217674757) (lf 42334217674757)) (node (lf 101717107859607) (lf 141299190399026) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885013) (lf 15972860014) (lf 16711885013) (lf 16711885013)) (lf 3162407)) (node (node (lf 1252047979033116695) (lf 7822257249148155150376) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16980091061) (lf 9224263824355973709832) (lf 16980091061) (lf 16980091061)) (lf 729169) (lf 3359067)) (node (node (lf 7010483411371519295630) (lf 9371864823832450269238) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 14027399367) (lf 8781451897892126474254) (lf 14027399367) (lf 14027399367)) (lf 69827109511223) (lf 1080958476085461027)) (node (node (lf 131404458746023) (lf 141296640262156) (lf 131404458746023) (lf 131404458746023)) (node (lf 185823505580115) (lf 7748524308352129875994) (lf 185823505580115) (lf 185823505580115)) (lf 2105599) (lf 9150341748868272947224))) (node (node (node (lf 43433863553039) (lf 6862945487022662680606) (lf 43433863553039) (lf 43433863553039)) (node (lf 1515577) (lf 17247928428) (lf 1515577) (lf 1515577)) (node (lf 1126021967399051474) (lf 9076870056433054236754) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3195187)) (node (node (lf 14563877001) (lf 9150548923247225389096) (lf 14563877001) (lf 14563877001)) (node (lf 12819325103) (lf 76972793561100) (lf 12819325103) (lf 12819325103)) (lf 66528037642281) (lf 3211625)) (node (node (lf 417827) (lf 9150512912042392404040) (lf 417827) (lf 417827)) (node (lf 5436448781) (lf 7305604289999667413014) (lf 5436448781) (lf 5436448781)) (lf 66528440295481) (lf 1144052852273938467)) (node (node (lf 11879702701) (lf 141297311350806) (lf 11879702701) (lf 11879702701)) (node (lf 14832804051) (lf 15972810788) (lf 14832804051) (lf 14832804051)) (lf 3416479) (lf 9150368770466037219352)))) (node (node (node (node (lf 1170955695131000837) (lf 8043681219631762702360) (lf 1170955695131000837) (lf 1170955695131000837)) (node (lf 33538661834789) (lf 17247830052) (lf 33538661834789) (lf 33538661834789)) (node (lf 122609976631495) (lf 11946229810) (lf 122609976631495) (lf 122609976631495)) (lf 3440913)) (node (node (lf 82209907429036952849072140) (lf 8043735266125826129950) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11585104751533025091634) (lf 82472499068936) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 14832803997) (lf 3211591)) (node (node (lf 981886983952629915) (lf 9372026947921477763116) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105533) (lf 9076689873965052117004) (lf 2105533) (lf 2105533)) (lf 1648386740367253582) (lf 3424633)) (node (node (lf 57727112241189) (lf 9372081009808703979598) (lf 57727112241189) (lf 57727112241189)) (node (lf 131406606491847) (lf 9224480004834669281302) (lf 131406606491847) (lf 131406606491847)) (lf 139654890217658) (lf 6198817661073102192664))) (node (node (node (lf 109961364504713) (lf 9150566928849641881624) (lf 109961364504713) (lf 109961364504713)) (node (lf 30239992635415) (lf 17248698450) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401673) (lf 14093811794) (lf 5973401673) (lf 5973401673)) (lf 3391773)) (node (node (lf 14295670941) (lf 7822230227550390878248) (lf 14295670941) (lf 14295670941)) (node (lf 4094074925) (lf 1125974681820889096) (lf 4094074925) (lf 4094074925)) (lf 14967038159) (lf 3490125)) (node (node (lf 52228882915343) (lf 7822320306140008218676) (lf 52228882915343) (lf 52228882915343)) (node (lf 179226167328839) (lf 91268994875406) (lf 179226167328839) (lf 179226167328839)) (lf 1153054011731607728) (lf 3359103)) (node (node (lf 12617908397) (lf 639585916092006408) (lf 12617908397) (lf 12617908397)) (node (lf 14027448525) (lf 10335649818) (lf 14027448525) (lf 14027448525)) (lf 115457138711701987074490430) (lf 6346436649659320827928))) (node (node (node (lf 9887797121271134789636) (lf 7600815248872875294748) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 105015642841239) (lf 141300532609094) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711884953) (lf 16778215540) (lf 16711884953) (lf 16711884953)) (lf 3309863)) (node (node (lf 118209782210711) (lf 7822320299542938452008) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564735) (lf 8781289767206029213708) (lf 1564735) (lf 1564735)) (lf 1827033) (lf 3440993)) (node (node (lf 8191210140627843072142) (lf 9372062982216054931510) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 119310502125705) (lf 9076689875064563744782) (lf 119310502125705) (lf 119310502125705)) (lf 1684415537923153974) (lf 1116988373152940067)) (node (node (lf 1071953480082833550) (lf 141296773922830) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14363033811) (lf 945840591123136538) (lf 14363033811) (lf 14363033811)) (lf 3162371) (lf 7379472332187444281368))) (node (node (node (lf 1216014783430770703) (lf 9150341752166807830558) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8120639541) (lf 5239505895649074839560) (lf 8120639541) (lf 8120639541)) (lf 1126021967331868826) (lf 3326259)) (node (node (lf 50029859676187) (lf 9372062974519473537064) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292319) (lf 91268860657676) (lf 12819292319) (lf 12819292319)) (lf 1621361844068098088) (lf 3342701)) (node (node (lf 10773132750418941878306) (lf 9372026963314640552008) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 14027432077) (lf 693636813771980822) (lf 14027432077) (lf 14027432077)) (lf 140754200477880) (lf 9150269686876188377104)) (node (node (lf 11879686313) (lf 88521021095962) (lf 11879686313) (lf 11879686313)) (node (lf 1761367) (lf 945853783786012708) (lf 1761367) (lf 1761367)) (lf 3522821) (lf 7379508360984463310872)))) (node (node (node (node (lf 40133315338245) (lf 7600977376260437671960) (lf 40133315338245) (lf 40133315338245)) (node (lf 11363716797751741530148) (lf 17248337958) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 118211661586583) (lf 135251876560946) (lf 118211661586583) (lf 118211661586583)) (lf 3277079)) (node (node (lf 97316511015049) (lf 9372080983420424912926) (lf 97316511015049) (lf 97316511015049)) (node (lf 138001394393243) (lf 84671522357256) (lf 138001394393243) (lf 138001394393243)) (lf 1826911) (lf 3342663)) (node (node (lf 10478164998020239958042) (lf 7527172397661583638574) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 2105521) (lf 9224479999337111142412) (lf 2105521) (lf 2105521)) (lf 139654084812974) (lf 3187075)) (node (node (lf 97318121824393) (lf 9371927891819419615318) (lf 97318121824393) (lf 97318121824393)) (node (lf 999913480378695822) (lf 945840589646364698) (lf 999913480378695822) (lf 999913480378695822)) (lf 2072701) (lf 6715326495137909162008))) (node (node (node (lf 1171597) (lf 6198817663272125448220) (lf 1171597) (lf 1171597)) (node (lf 65425170161687) (lf 2105452) (lf 65425170161687) (lf 65425170161687)) (node (lf 5973385241) (lf 15972810856) (lf 5973385241) (lf 5973385241)) (lf 3408159)) (node (node (lf 14228553884) (lf 7600878305864728363048) (lf 14228553884) (lf 14228553884)) (node (lf 8389107757) (lf 115457848393736) (lf 8389107757) (lf 8389107757)) (lf 14966972575) (lf 3277139)) (node (node (lf 52231030431759) (lf 9372026952319524274228) (lf 52231030431759) (lf 52231030431759)) (node (lf 14362935495) (lf 115458251046926) (lf 14362935495) (lf 14362935495)) (lf 66528305913909) (lf 1080947480969109528)) (node (node (lf 103365905588364) (lf 1157560353292206088) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027432137) (lf 137449289236506) (lf 14027432137) (lf 14027432137)) (lf 9445881521099733975230) (lf 6862945483724127797272))) (node (node (node (lf 13758603405) (lf 8043744272225569259548) (lf 13758603405) (lf 13758603405)) (node (lf 135801968418967) (lf 1157555960211685458) (lf 135801968418967) (lf 135801968418967)) (node (lf 6107586587) (lf 945864781184254022) (lf 6107586587) (lf 6107586587)) (lf 3375405)) (node (node (lf 117659959279767) (lf 9371846801737359360040) (lf 117659959279767) (lf 117659959279767)) (node (lf 8523341883) (lf 82472767504396) (lf 8523341883) (lf 8523341883)) (lf 1810641) (lf 3539297)) (node (node (lf 270361) (lf 8043681238323460374586) (lf 270361) (lf 270361)) (node (lf 6107553869) (lf 78073111052302) (lf 6107553869) (lf 6107553869)) (lf 140204310192311) (lf 1080966172666970147)) (node (node (lf 3288719405) (lf 141296774479886) (lf 3288719405) (lf 3288719405)) (node (lf 64327403610195) (lf 1125984577426194458) (lf 64327403610195) (lf 64327403610195)) (lf 3227907) (lf 6715398552731947221016))) (node (node (node (lf 113811198713999) (lf 7379508364282998194206) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639145) (lf 9076428662987640897544) (lf 12416639145) (lf 12416639145)) (lf 6241820749) (lf 3408183)) (node (node (lf 1270064574955225115) (lf 9371729710346070769708) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 17114325151) (lf 9396092940) (lf 17114325151) (lf 17114325151)) (lf 68727060930605) (lf 3441009)) (node (node (lf 1368103) (lf 9298086866831360507980) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 115458787917846) (lf 6375989319) (lf 6375989319)) (lf 2056315) (lf 9371765723749927010320)) (node (node (lf 1466419) (lf 801725399423000602) (lf 1466419) (lf 1466419)) (node (lf 65426781003847) (lf 1126015363751493668) (lf 65426781003847) (lf 65426781003847)) (lf 3227913) (lf 7379517368183718068248)))) (node (node (node (node (lf 9740061028098951421956) (lf 8855364980474223640600) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 103366442524850) (lf 11946696754) (lf 103366442524850) (lf 103366442524850)) (node (lf 135804653068439) (lf 13288439878) (lf 135804653068439) (lf 135804653068439)) (lf 3473689)) (node (node (lf 6493974569610265067656) (lf 6641611585233067819048) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1126004373065261210) (lf 693629116385280008) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 8523604055) (lf 3162443)) (node (node (lf 12684861595) (lf 8043681231726390607918) (lf 12684861595) (lf 12684861595)) (node (lf 1679561) (lf 675618016410648590) (lf 1679561) (lf 1679561)) (lf 1974385) (lf 3277179)) (node (node (lf 101166412513416) (lf 9298239996915272777818) (lf 101166412513416) (lf 101166412513416)) (node (lf 5436465229) (lf 1107970178647621658) (lf 5436465229) (lf 5436465229)) (lf 140754468946108) (lf 7600770210677578252312))) (node (node (node (lf 1155085) (lf 6862900449926877265948) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407757334) (lf 16509747233) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384969) (lf 15972810860) (lf 14564384969) (lf 14564384969)) (lf 3227941)) (node (node (lf 1252030385236410391) (lf 9150404808059149271080) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12685107357) (lf 9127755784) (lf 12685107357) (lf 12685107357)) (lf 1056863) (lf 3424597)) (node (node (lf 87421577519247) (lf 7896107283534492270646) (lf 87421577519247) (lf 87421577519247)) (node (lf 57730333745223) (lf 135249460641806) (lf 57730333745223) (lf 57730333745223)) (lf 1675405039931916340) (lf 1080950779503992862)) (node (node (lf 11142328850567662002214) (lf 9395511308) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14027399313) (lf 801725403315453978) (lf 14027399313) (lf 14027399313)) (lf 1056895) (lf 7822176175558769311768))) (node (node (node (lf 918828892453732493) (lf 6346436652957855711262) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 7010591510958326464662) (lf 141303216980072) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139091) (lf 9076870049835984470086) (lf 138003542139091) (lf 138003542139091)) (lf 3506477)) (node (node (lf 10330573028833030774792) (lf 9150512894450206359592) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228243487) (lf 9076473701182937939980) (lf 4228243487) (lf 4228243487)) (lf 2105553) (lf 3260771)) (node (node (lf 1319065) (lf 9371909862027747311674) (lf 1319065) (lf 1319065)) (node (lf 22146662476) (lf 9224480000436622770190) (lf 22146662476) (lf 22146662476)) (lf 1144050661371592886) (lf 1117010363385823267)) (node (node (lf 7583703085) (lf 10066599958) (lf 7583703085) (lf 7583703085)) (node (lf 1531287651155116117) (lf 13288128548) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 3293443) (lf 7822203197156533583896))) (node (node (node (lf 113811198828687) (lf 7527172388865490616350) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416622745) (lf 6567680476157833232392) (lf 12416622745) (lf 12416622745)) (lf 6241755165) (lf 3350935)) (node (node (lf 102815008792731) (lf 7600977387255553949740) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564861) (lf 135249326424076) (lf 1564861) (lf 1564861)) (lf 1639378441600868396) (lf 3178869)) (node (node (lf 1324087980348203042) (lf 9372026965513663807564) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 7449731087) (lf 10067279894) (lf 7449731087) (lf 7449731087)) (lf 69827243499579) (lf 6198808653873847435288)) (node (node (lf 1378133375436873762) (lf 1071941381091762202) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 65426780905495) (lf 115459861659686) (lf 65426780905495) (lf 65426780905495)) (lf 3244301) (lf 8043600154838469885976))))) (node (node (node (node (node (lf 872488965) (lf 7600896311467144855576) (lf 872488965) (lf 872488965)) (node (lf 12483739827) (lf 1056804) (lf 12483739827) (lf 12483739827)) (node (lf 119311441748119) (lf 137450094542886) (lf 119311441748119) (lf 119311441748119)) (lf 3244303)) (node (node (lf 44531361898509) (lf 9150485867354883948574) (lf 44531361898509) (lf 44531361898509)) (node (lf 1531963) (lf 9076437670186895654920) (lf 1531963) (lf 1531963)) (lf 14832853149) (lf 3506497)) (node (node (lf 12550660251) (lf 8855364991469339918380) (lf 12550660251) (lf 12550660251)) (node (lf 1548473) (lf 891789699281633292) (lf 1548473) (lf 1548473)) (lf 69826572574767) (lf 3277175)) (node (node (lf 1384489) (lf 9371909873022863589454) (lf 1384489) (lf 1384489)) (node (lf 131405666967751) (lf 9224263832052555104278) (lf 131405666967751) (lf 131405666967751)) (lf 139105067032763) (lf 7895909108658213191704))) (node (node (node (lf 110512261177481) (lf 8043744270026546003992) (lf 110512261177481) (lf 110512261177481)) (node (lf 65424767508503) (lf 17248600134) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061472918) (lf 14093713490) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293467)) (node (node (lf 12147990681) (lf 6715425583125804515368) (lf 12147990681) (lf 12147990681)) (node (lf 4094124077) (lf 9127100424) (lf 4094124077) (lf 4094124077)) (lf 14967070927) (lf 3342667)) (node (node (lf 1302559) (lf 9372080992216517935150) (lf 1302559) (lf 1302559)) (node (lf 47834058006599) (lf 84671925010446) (lf 47834058006599) (lf 47834058006599)) (lf 132507191877809) (lf 3441021)) (node (node (lf 11068316686594672459788) (lf 9372081032898448162936) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7583965257) (lf 108861986488346) (lf 7583965257) (lf 7583965257)) (lf 69826975227967) (lf 9150296712871999160344))) (node (node (node (lf 9887652997286160605188) (lf 9371657643955939688476) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 135802102669479) (lf 141299190431794) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368537) (lf 135255903092846) (lf 14564368537) (lf 14564368537)) (lf 3211559)) (node (node (lf 100615985504407) (lf 7896044225443127574568) (lf 100615985504407) (lf 100615985504407)) (node (lf 12684992669) (lf 5534662810227242549260) (lf 12684992669) (lf 12684992669)) (lf 1056857) (lf 3318163)) (node (node (lf 8191075032088930599054) (lf 9371873831031705026614) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14564270279) (lf 9076599803072016171022) (lf 14564270279) (lf 14564270279)) (lf 66528440148023) (lf 1116987273641295907)) (node (node (lf 131403384938639) (lf 141296640294924) (lf 131403384938639) (lf 131403384938639)) (node (lf 185823505596499) (lf 891797395594592282) (lf 185823505596499) (lf 185823505596499)) (lf 2105597) (lf 9297915701458217795608))) (node (node (node (lf 1215997190170869775) (lf 7379454321087469649950) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 3825655861) (lf 1157560360137310318) (lf 3825655861) (lf 3825655861)) (node (lf 999920078253867162) (lf 9224480037820018114642) (lf 999920078253867162) (lf 999920078253867162)) (lf 3227955)) (node (node (lf 7969822190145161576584) (lf 9150666016837537234984) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819325087) (lf 76973598867468) (lf 12819325087) (lf 12819325087)) (lf 62129453998121) (lf 3309929)) (node (node (lf 29140078370853) (lf 9150539933640156676168) (lf 29140078370853) (lf 29140078370853)) (node (lf 7315628109) (lf 7748326147769501958166) (lf 7315628109) (lf 7315628109)) (lf 113643749955258445950812216) (lf 5756068777307456864272)) (node (node (lf 11879702697) (lf 141297311383574) (lf 11879702697) (lf 11879702697)) (node (lf 1745107) (lf 950308) (lf 1745107) (lf 1745107)) (lf 3449251) (lf 9297942723055982067736)))) (node (node (node (node (lf 1122313) (lf 9150485864056349065240) (lf 1122313) (lf 1122313)) (node (lf 64324987412517) (lf 141303753916452) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804653068499) (lf 11946262578) (lf 135804653068499) (lf 135804653068499)) (lf 3162391)) (node (node (lf 82209907429036952849072136) (lf 9298140884738121613342) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 94905178124558541550665754) (lf 7305586267904576503816) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16980353229) (lf 3227975)) (node (node (lf 1286173) (lf 9372080991117006307372) (lf 1286173) (lf 1286173)) (node (lf 1515697) (lf 945832895347048460) (lf 1515697) (lf 1515697)) (lf 1648379043718479918) (lf 3449251)) (node (node (lf 57727112241161) (lf 9372026969911710318676) (lf 57727112241161) (lf 57727112241161)) (node (lf 122609439662223) (lf 10335059994) (lf 122609439662223) (lf 122609439662223)) (lf 1144052860663316666) (lf 6346391613663047041048))) (node (node (node (lf 109962438246537) (lf 9372026936926361485336) (lf 109962438246537) (lf 109962438246537)) (node (lf 65424633258023) (lf 852001) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901719) (lf 135254024044626) (lf 8120901719) (lf 8120901719)) (lf 3440925)) (node (node (lf 12080873624) (lf 7896017203845363302440) (lf 12080873624) (lf 12080873624)) (node (lf 4094074909) (lf 91268592222216) (lf 4094074909) (lf 4094074909)) (lf 17114587351) (lf 3457359)) (node (node (lf 34636696838159) (lf 7896107282434980642868) (lf 34636696838159) (lf 34636696838159)) (node (lf 118211393167559) (lf 8781397854696597929998) (lf 118211393167559) (lf 118211393167559)) (lf 140753663295664) (lf 3383707)) (node (node (lf 11812577420) (lf 1157503178686709768) (lf 11812577420) (lf 11812577420)) (node (lf 14027448521) (lf 130852219371546) (lf 14027448521) (lf 14027448521)) (lf 140204578889967) (lf 6420223625954293252120))) (node (node (node (lf 10537279629) (lf 6862963500321660567580) (lf 10537279629) (lf 10537279629)) (node (lf 135802505322675) (lf 1157555959406379078) (lf 135802505322675) (lf 135802505322675)) (node (lf 1794139) (lf 137455463252086) (lf 1794139) (lf 1794139)) (lf 3326247)) (node (node (lf 100066162573463) (lf 7896107275837910876200) (lf 100066162573463) (lf 100066162573463)) (node (lf 4228341815) (lf 639588120685297676) (lf 4228341815) (lf 4228341815)) (lf 1827025) (lf 3473761)) (node (node (lf 1318945) (lf 9372080996614564446262) (lf 1318945) (lf 1318945)) (node (lf 14027399305) (lf 945833994858676238) (lf 14027399305) (lf 14027399305)) (lf 1684412239320891446) (lf 1144009971319816227)) (node (node (lf 1071961176731410574) (lf 9529729038) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14631469267) (lf 945840591928442906) (lf 14631469267) (lf 14631469267)) (lf 3187075) (lf 7600833261072361553944))) (node (node (node (lf 10671497359) (lf 7379472335485979164702) (lf 10671497359) (lf 10671497359)) (node (lf 8120639529) (lf 76974940848136) (lf 8120639529) (lf 8120639529)) (lf 1810525) (lf 3391797)) (node (node (lf 50031738724379) (lf 9372080988917983051816) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325175) (lf 97865930522636) (lf 17114325175) (lf 17114325175)) (lf 1621357445551554600) (lf 3244399)) (node (node (lf 10773096719422698307588) (lf 9372062992111659581512) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14832738445) (lf 10066624534) (lf 14832738445) (lf 14832738445)) (lf 1153058410315055288) (lf 5829873768000938803216)) (node (node (lf 11879653521) (lf 141297579229210) (lf 11879653521) (lf 11879653521)) (node (lf 48934106587207) (lf 108858899480612) (lf 48934106587207) (lf 48934106587207)) (lf 3383707) (lf 7600869289869380583448)))) (node (node (node (node (lf 22541666230281) (lf 7822347312344609701912) (lf 22541666230281) (lf 22541666230281)) (node (lf 11363716799950966136868) (lf 141298385092646) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 135804116164759) (lf 137450899849266) (lf 135804116164759) (lf 135804116164759)) (lf 3293463)) (node (node (lf 114908697059465) (lf 7379472340983537303592) (lf 114908697059465) (lf 114908697059465)) (node (lf 138001528610995) (lf 6567734519353361776648) (lf 138001528610995) (lf 138001528610995)) (lf 6376087639) (lf 3424585)) (node (node (lf 85837127663781805736280076) (lf 7600959373956556062766) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105505) (lf 82472901722126) (lf 2105505) (lf 2105505)) (lf 131957436039342) (lf 3195259)) (node (node (lf 101716168335497) (lf 9298239994716249522262) (lf 101716168335497) (lf 101716168335497)) (node (lf 1071971074416623758) (lf 84669374955546) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 68727732084845) (lf 6862900447727854010392))) (node (node (node (lf 1269901) (lf 6346391615862070296604) (lf 1269901) (lf 1269901)) (node (lf 65424633159703) (lf 17248927854) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901705) (lf 950376) (lf 8120901705) (lf 8120901705)) (lf 3490079)) (node (node (lf 1237015) (lf 7822239234749645635624) (lf 1237015) (lf 1237015)) (node (lf 8389107741) (lf 9127657480) (lf 8389107741) (lf 8389107741)) (lf 17114587295) (lf 3293523)) (node (node (lf 86441664234464075638292494) (lf 9372080995515052818484) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 14362984647) (lf 9530310670) (lf 14362984647) (lf 14362984647)) (lf 68727329169461) (lf 1116976278524944408)) (node (node (lf 1433647) (lf 1157507577001721868) (lf 1433647) (lf 1433647)) (node (lf 16174948557) (lf 7305712378589747757082) (lf 16174948557) (lf 16174948557)) (lf 9445881521099197104318) (lf 7379454317788934766616))) (node (node (node (lf 112710479126669) (lf 9150566931048665137180) (lf 112710479126669) (lf 112710479126669)) (node (lf 105015642742935) (lf 141301337981010) (lf 105015642742935) (lf 105015642742935)) (node (lf 67626072694811) (lf 9076743949046417866822) (lf 67626072694811) (lf 67626072694811)) (lf 3391789)) (node (node (lf 1253401) (lf 8855355982071061905448) (lf 1253401) (lf 1253401)) (node (lf 4228309039) (lf 7305586270103599759372) (lf 4228309039) (lf 4228309039)) (lf 2105565) (lf 3162467)) (node (node (lf 270353) (lf 9150485882748046737466) (lf 270353) (lf 270353)) (node (lf 181425459019852) (lf 1107963581578412046) (lf 181425459019852) (lf 181425459019852)) (lf 139654621749462) (lf 1116994970222805027)) (node (node (lf 7583703087) (lf 141296774512654) (lf 7583703087) (lf 7583703087)) (node (lf 64327672045651) (lf 11140382756) (lf 64327672045651) (lf 64327672045651)) (lf 3252619) (lf 6862972505321892069400))) (node (node (node (lf 11745353871) (lf 8043591150937750011934) (lf 11745353871) (lf 11745353871)) (node (lf 12416639129) (lf 9224002615577585745928) (lf 12416639129) (lf 12416639129)) (lf 8389369941) (lf 3506487)) (node (node (lf 1270064576834273307) (lf 9371765739143089799212) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 516153) (lf 9396125708) (lf 516153) (lf 516153)) (lf 62129722466349) (lf 3457393)) (node (node (lf 10846928735012546469922) (lf 8855392030659290234956) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 7449731143) (lf 10067181590) (lf 7449731143) (lf 7449731143)) (lf 69827377979483) (lf 9372026932528314974224)) (node (node (lf 32439284441139) (lf 801725404724740122) (lf 32439284441139) (lf 32439284441139)) (node (lf 47834326425623) (lf 1126035154961088548) (lf 47834326425623) (lf 47834326425623)) (lf 3260681) (lf 7600878297068635340824)))) (node (node (node (node (lf 9740205152083657170948) (lf 9150512885654113337368) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1499191) (lf 11946434610) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 130855172161606) (lf 135804116066455) (lf 135804116066455)) (lf 3490073)) (node (node (lf 7674566190327676371080) (lf 6715398561528040243240) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1126003273486450842) (lf 693629116653715464) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 6376054815) (lf 3195211)) (node (node (lf 14832345243) (lf 9150485876150976970798) (lf 14832345243) (lf 14832345243)) (node (lf 1745097) (lf 8781325797102559870990) (lf 1745097) (lf 1745097)) (lf 62129856946281) (lf 3309947)) (node (node (lf 828759099802173576) (lf 9372026973210245202010) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5436465225) (lf 1125984577425539098) (lf 5436465225) (lf 5436465225)) (lf 1153060609606779068) (lf 7822131139562495524888))) (node (node (node (lf 42333143965709) (lf 7379409283991684235292) (lf 42333143965709) (lf 42333143965709)) (node (lf 101717107957927) (lf 17248993398) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885015) (lf 950380) (lf 16711885015) (lf 16711885015)) (lf 3260709)) (node (node (lf 1252047977422454807) (lf 9371765736944066543656) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16980091067) (lf 135249057988616) (lf 16980091067) (lf 16980091067)) (lf 761945) (lf 3490133)) (node (node (lf 122606218076311) (lf 8043681236124437119030) (lf 122606218076311) (lf 122606218076311)) (node (lf 57729259986953) (lf 137448483930126) (lf 57729259986953) (lf 57729259986953)) (lf 1675407238955171892) (lf 1116979577059827742)) (node (node (lf 11142328850567594819598) (lf 10805673996) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1728595) (lf 8781451904489196240922) (lf 1728595) (lf 1728595)) (lf 1056893) (lf 7895963151853741735960))) (node (node (node (lf 1171471) (lf 6420223629252828135454) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925158) (lf 17247928424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439131) (lf 9224480031222948347974) (lf 121510733439131) (lf 121510733439131)) (lf 3457327)) (node (node (lf 10268893321) (lf 7896161319033439420456) (lf 10268893321) (lf 10268893321)) (node (lf 8523341871) (lf 693631310845132812) (lf 8523341871) (lf 8523341871)) (lf 9445732885817342951584) (lf 3309923)) (node (node (lf 1319057) (lf 9371927876426256826426) (lf 1319057) (lf 1319057)) (node (lf 22146662478) (lf 693636808403271702) (lf 22146662478) (lf 22146662478)) (lf 139654554370230) (lf 1117024657037197347)) (node (node (lf 3288670225) (lf 17248206870) (lf 3288670225) (lf 3288670225)) (node (lf 14564368595) (lf 14093533220) (lf 14564368595) (lf 14564368595)) (lf 3318163) (lf 7895990173451506008088))) (node (node (node (lf 927837191354318991) (lf 7600959365160463040542) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16711622837) (lf 7305550239107557474312) (lf 16711622837) (lf 16711622837)) (lf 8389369885) (lf 3375425)) (node (node (lf 120407194837147) (lf 8855355984270085161004) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564857) (lf 137448349712396) (lf 1564857) (lf 1564857)) (lf 1639371844329504812) (lf 3309941)) (node (node (lf 100617059377319) (lf 9372081008709192351820) (lf 100617059377319) (lf 100617059377319)) (node (lf 52232104501263) (lf 135249997512726) (lf 52232104501263) (lf 52232104501263)) (lf 1702429936701104218) (lf 6420169582758764707864)) (node (node (lf 102816619602099) (lf 141297579884570) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038939215151174) (lf 11140956198) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293453) (lf 9150404799263056248856))))) (node (node (node (node (node (lf 2483101701) (lf 7896044216647034552344) (lf 2483101701) (lf 2483101701)) (node (lf 1482805) (lf 2105380) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 108863597101106) (lf 135804250415303) (lf 135804250415303)) (lf 3293455)) (node (node (lf 26939175854089) (lf 9298059819944828796958) (lf 26939175854089) (lf 26939175854089)) (node (lf 67623924949019) (lf 5682272789415183171592) (lf 67623924949019) (lf 67623924949019)) (lf 14832804045) (lf 3547567)) (node (node (lf 14698143899) (lf 9371873825534146887724) (lf 14698143899) (lf 14698143899)) (node (lf 1548465) (lf 8781541968785162420236) (lf 1548465) (lf 1548465)) (lf 62129856700463) (lf 3309943)) (node (node (lf 26940786663461) (lf 9150666037728258162766) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912858267791) (lf 8781596017478249103382) (lf 114912858267791) (lf 114912858267791)) (lf 140204578660539) (lf 8043483061248158040088))) (node (node (node (lf 110512261243017) (lf 9150548914451132366872) (lf 110512261243017) (lf 110512261243017)) (node (lf 34638307680295) (lf 14093533217) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777753) (lf 14093746258) (lf 1777753) (lf 1777753)) (lf 3326235)) (node (node (lf 14295474329) (lf 7379508369780556333096) (lf 14295474329) (lf 14295474329)) (node (lf 4094124061) (lf 74773770305544) (lf 4094124061) (lf 4094124061)) (lf 17114587355) (lf 3391821)) (node (node (lf 17044242358287) (lf 7379517383576880857140) (lf 17044242358287) (lf 17044242358287)) (node (lf 179225630408775) (lf 9529753614) (lf 179225630408775) (lf 179225630408775)) (lf 140753663541456) (lf 3473789)) (node (node (lf 90673421238059478307602444) (lf 17247830049) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436416017) (lf 115459056353306) (lf 5436416017) (lf 5436416017)) (lf 115457138711704186634616894) (lf 9297870665461944008728))) (node (node (node (lf 9887797112474236461060) (lf 6420223628153316507676) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 135802102669463) (lf 1157540566243360838) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711885001) (lf 137454926381166) (lf 16711885001) (lf 16711885001)) (lf 3227943)) (node (node (lf 118208171548823) (lf 8043618178033072422952) (lf 118208171548823) (lf 118208171548823)) (node (lf 16980091053) (lf 78074720927756) (lf 16980091053) (lf 16980091053)) (lf 106390194915959185433296928) (lf 3375457)) (node (node (lf 8191210140627843104918) (lf 9371900852629469298742) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13490512009) (lf 891790798524825614) (lf 13490512009) (lf 13490512009)) (lf 69826975031351) (lf 927837185984806947)) (node (node (lf 855780697969049742) (lf 141296640360460) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 120410953392339) (lf 891797396399898650) (lf 120410953392339) (lf 120410953392339)) (lf 2105593) (lf 9371702677753190219800))) (node (node (node (lf 1216014782356914191) (lf 7527028273677414498334) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 8120639543) (lf 1157562559160598638) (lf 8120639543) (lf 8120639543)) (node (lf 1126021967399051418) (lf 9224480053213180903534) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 3277107)) (node (node (lf 1269787) (lf 9298239969427482083368) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 1107962482066227212) (lf 17114325179) (lf 17114325179)) (lf 66527500509225) (lf 3178861)) (node (node (lf 24741763391493) (lf 9150548940839411433544) (lf 24741763391493) (lf 24741763391493)) (node (lf 7315496973) (lf 693636812966674454) (lf 7315496973) (lf 7315496973)) (lf 113643749955258445145505848) (lf 5829855753602429288464)) (node (node (lf 11879702673) (lf 141297311449110) (lf 11879702673) (lf 11879702673)) (node (lf 1777877) (lf 16509747236) (lf 1777877) (lf 1777877)) (lf 3482023) (lf 9371729699350954491928)))) (node (node (node (node (lf 13745036271621) (lf 9298059816646293913624) (lf 13745036271621) (lf 13745036271621)) (node (lf 64325524299813) (lf 11140382753) (lf 64325524299813) (lf 64325524299813)) (node (lf 122609976631447) (lf 130853829984306) (lf 122609976631447) (lf 122609976631447)) (lf 3211543)) (node (node (lf 82209907429036952849055752) (lf 9372026940224896368670) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 103916399648923) (lf 9076473698983914684424) (lf 103916399648923) (lf 103916399648923)) (lf 14832738461) (lf 3260743)) (node (node (lf 10478020867438799962124) (lf 7379508373079091216430) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 2105529) (lf 1071933684913651724) (lf 2105529) (lf 2105529)) (lf 140203773255855) (lf 3473785)) (node (node (lf 57727112224777) (lf 9372081013107238862932) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405532684431) (lf 801725399423025178) (lf 131405532684431) (lf 131405532684431)) (lf 138555311210682) (lf 6420178589958019465240))) (node (node (node (lf 109962438312073) (lf 9372062965723380514840) (lf 109962438312073) (lf 109962438312073)) (node (lf 65424633258007) (lf 2105448) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973385289) (lf 137453047332946) (lf 5973385289) (lf 5973385289)) (lf 3473693)) (node (node (lf 14228357272) (lf 8043591156435308150824) (lf 14228357272) (lf 14228357272)) (node (lf 8389107765) (lf 97865662087176) (lf 8389107765) (lf 8389107765)) (lf 14967038111) (lf 3195219)) (node (node (lf 52228882882575) (lf 8043681235024925491252) (lf 52228882882575) (lf 52228882882575)) (node (lf 117661570236615) (lf 97866064740366) (lf 117661570236615) (lf 117661570236615)) (lf 68727597867093) (lf 3506559)) (node (node (lf 103365905588364) (lf 9127075848) (lf 103365905588364) (lf 103365905588364)) (node (lf 16174948559) (lf 10335715354) (lf 16174948559) (lf 16174948559)) (lf 140204578824415) (lf 6641584554839210524696))) (node (node (node (lf 11611021453) (lf 8043600157037493141532) (lf 11611021453) (lf 11611021453)) (node (lf 100617327796375) (lf 1157560357452955718) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376087635) (lf 7748524321546269409330) (lf 6376087635) (lf 6376087635)) (lf 3408169)) (node (node (lf 117658348617879) (lf 9150485872852442087464) (lf 117658348617879) (lf 117658348617879)) (node (lf 4228341807) (lf 9076437672385918910476) (lf 4228341807) (lf 4228341807)) (lf 2105567) (lf 3490145)) (node (node (lf 270367) (lf 7822320309438543102010) (lf 270367) (lf 270367)) (node (lf 14564270217) (lf 9224317870850037137422) (lf 14564270217) (lf 14564270217)) (lf 1684415537855774774) (lf 1116991671687872547)) (node (node (lf 1071961176664227982) (lf 9530515470) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14631485651) (lf 84670180818970) (lf 14631485651) (lf 14631485651)) (lf 3195139) (lf 7895981166252251250712))) (node (node (node (lf 11745239183) (lf 7379481342685233922078) (lf 11745239183) (lf 11745239183)) (node (lf 8120639513) (lf 7748263089678137262088) (lf 8120639513) (lf 8120639513)) (lf 6241869909) (lf 3424565)) (node (node (lf 50031738740763) (lf 7600842279266732589100) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819226783) (lf 108861046964236) (lf 12819226783) (lf 12819226783)) (lf 1621361843598065704) (lf 3285391)) (node (node (lf 10773132748219717271556) (lf 9372081006510169096264) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 120960239378572) (lf 97866601611286) (lf 120960239378572) (lf 120960239378572)) (lf 1153058410315055288) (lf 6715326490739862650896)) (node (node (lf 16174686377) (lf 10335035418) (lf 16174686377) (lf 16174686377)) (node (lf 48934106587159) (lf 1126008766681628708) (lf 48934106587159) (lf 48934106587159)) (lf 3178761) (lf 7896017195049270280216)))) (node (node (node (node (lf 40133852274697) (lf 7896134288639582126104) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416622771) (lf 141298385190950) (lf 12416622771) (lf 12416622771)) (node (lf 135804653068487) (lf 115462009143366) (lf 135804653068487) (lf 135804653068487)) (lf 3408153)) (node (node (lf 97316510998665) (lf 7600833269868454576168) (lf 97316510998665) (lf 97316510998665)) (node (lf 138001260109979) (lf 7305604282303086018568) (lf 138001260109979) (lf 138001260109979)) (lf 6376087583) (lf 3457353)) (node (node (lf 10478164998020239958028) (lf 7822320302841473335342) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 9445588753034933305504) (lf 6567716508253387145230) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1144046262788145326) (lf 3219847)) (node (node (lf 101166882300070) (lf 9372026971011221946454) (lf 101166882300070) (lf 101166882300070)) (node (lf 1071978771065200782) (lf 84669643391002) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 114852675792889672658288700) (lf 7379409281792660979736))) (node (node (node (lf 1269903) (lf 6641539521041959993372) (lf 1269903) (lf 1269903)) (node (lf 93694038668630720082395158) (lf 950305) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8120901657) (lf 16509747304) (lf 8120901657) (lf 8120901657)) (lf 3178789)) (node (node (lf 47832447000599) (lf 7896026211044618059816) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107381) (lf 9127690248) (lf 12685107381) (lf 12685107381)) (lf 778333) (lf 3342675)) (node (node (lf 86441664369572614550798350) (lf 7379535399074901999670) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1646665) (lf 130851414065166) (lf 1646665) (lf 1646665)) (lf 1675407239156768852) (lf 1143997876691820568)) (node (node (lf 34637770711055) (lf 88520081571852) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027432081) (lf 7748434236359582302234) (lf 14027432081) (lf 14027432081)) (lf 9445881518900173848766) (lf 7527028270378879615000))) (node (node (node (lf 112711552868493) (lf 9372026939125384740892) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802505322663) (lf 1157560358258262098) (lf 135802505322663) (lf 135802505322663)) (node (lf 8255135771) (lf 9224317901636362715206) (lf 8255135771) (lf 8255135771)) (lf 3440941)) (node (node (lf 31337759301641) (lf 7822347321140702724136) (lf 31337759301641) (lf 31337759301641)) (node (lf 4228309023) (lf 8781325796003048243212) (lf 4228309023) (lf 4228309023)) (lf 1777873) (lf 3195235)) (node (node (lf 1319071) (lf 8043744288718243676218) (lf 1319071) (lf 1319071)) (node (lf 181425459019852) (lf 1071934784425279502) (lf 181425459019852) (lf 181425459019852)) (lf 139654621749430) (lf 1080977167783411747)) (node (node (lf 3288703017) (lf 1157555955648282638) (lf 3288703017) (lf 3288703017)) (node (lf 1531274456747122770) (lf 945847186716147748) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 3260675) (lf 7379481339386699038744))) (node (node (node (lf 13892837519) (lf 9371765731446508404766) (lf 13892837519) (lf 13892837519)) (node (lf 16711622839) (lf 5534662808028219293704) (lf 16711622839) (lf 16711622839)) (lf 6241820701) (lf 3359035)) (node (node (lf 1270064576834289691) (lf 7527109346167288709164) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 516145) (lf 130851279847436) (lf 516145) (lf 516145)) (lf 68726792233005) (lf 3482023)) (node (node (lf 1324083581899038754) (lf 9150666036628746534988) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 5302181903) (lf 10067214358) (lf 5302181903) (lf 5302181903)) (lf 69827377979451) (lf 9372080975723843518480)) (node (node (lf 1378131176279400482) (lf 141297579786266) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 65426781003799) (lf 97867675353126) (lf 65426781003799) (lf 65426781003799)) (lf 3293449) (lf 7822239225953552613400)))) (node (node (node (node (lf 9740205152083657228297) (lf 9298086838244058185752) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 31339772796967) (lf 17248436274) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571270) (lf 13288505414) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195163)) (node (node (lf 7674638256168252850316) (lf 7379481348182792060968) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1126004372998078618) (lf 8781343808202534502408) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 8523604047) (lf 3244363)) (node (node (lf 12684861581) (lf 9298086850338686091310) (lf 12684861581) (lf 12684861581)) (node (lf 1745101) (lf 675618017215954958) (lf 1745101) (lf 1745101)) (lf 62129722695761) (lf 3375485)) (node (node (lf 101166882300040) (lf 9298276037806919712880) (lf 101166882300040) (lf 101166882300040)) (node (lf 5436448841) (lf 91269800181786) (lf 5436448841) (lf 5436448841)) (lf 140754468700348) (lf 7895918115857467949080))) (node (node (node (lf 42334217707533) (lf 8043492070646436053020) (lf 42334217707533) (lf 42334217707533)) (node (lf 101717107957911) (lf 16778215457) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384921) (lf 16509747308) (lf 14564384921) (lf 14564384921)) (lf 3309861)) (node (node (lf 10256777044239291973655) (lf 7379535391378320605224) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12685058221) (lf 137448081276936) (lf 12685058221) (lf 12685058221)) (lf 761937) (lf 3359063)) (node (node (lf 122608365592731) (lf 9150485880549023481910) (lf 122608365592731) (lf 122608365592731)) (node (lf 12101532535098593321030) (lf 7305712371992677990414) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 2023543) (lf 1144001175226703902)) (node (node (lf 97318524477583) (lf 17248124940) (lf 97318524477583) (lf 97318524477583)) (node (lf 50033618231379) (lf 801725403852324890) (lf 50033618231379) (lf 50033618231379)) (lf 1056889) (lf 8043537104443686584344))) (node (node (node (lf 25840603766799) (lf 6641584558137745408030) (lf 25840603766799) (lf 25840603766799)) (node (lf 9076653869361651925142) (lf 141304022384744) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003676356819) (lf 1108000964973756498) (lf 138003676356819) (lf 138003676356819)) (lf 3506479)) (node (node (lf 12416393367) (lf 8855392010868080934952) (lf 12416393367) (lf 12416393367)) (node (lf 8523341855) (lf 84671790792716) (lf 8523341855) (lf 8523341855)) (lf 2900002) (lf 3342691)) (node (node (lf 303139) (lf 9372026955618059157562) (lf 303139) (lf 303139)) (node (lf 1679437) (lf 84672461881366) (lf 1679437) (lf 1679437)) (lf 2039929) (lf 1144046255204073507)) (node (node (lf 7583703081) (lf 1157533965952270358) (lf 7583703081) (lf 7583703081)) (node (lf 14564368595) (lf 852004) (lf 14564368595) (lf 14564368595)) (lf 3326211) (lf 8043564126041450856472))) (node (node (node (lf 1187857) (lf 7822320294045380313118) (lf 1187857) (lf 1187857)) (node (lf 12416524441) (lf 639585920856735752) (lf 12416524441) (lf 12416524441)) (lf 14832853205) (lf 3408193)) (node (node (lf 12550643867) (lf 9150503889449974857772) (lf 12550643867) (lf 12550643867)) (node (lf 1564849) (lf 7305712370893166362636) (lf 1564849) (lf 1564849)) (lf 1639378441399271468) (lf 3162487)) (node (node (lf 11678318759) (lf 8855392031758801862734) (lf 11678318759) (lf 11678318759)) (node (lf 61028197523471) (lf 137449020801046) (lf 61028197523471) (lf 61028197523471)) (lf 1702428837122097210) (lf 6862891440528599253016)) (node (node (lf 102266796671155) (lf 1157560354500165658) (lf 102266796671155) (lf 102266796671155)) (node (lf 103367511432038939215052822) (lf 130853024677926) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3326221) (lf 9297978751853001097240))))))
set_option maxRecDepth 524288 in
private def p20763 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x49c07380b5001e0044043815500ba001400385cd05fa0c1432282990c1a1e3c3c588a184f202b23c7c2a704c609ec13f827510be218435fc1f5059a32fc10845cd82ea043409380b50026003c008807f00ba00343c7805b0b9a0bec45082fb021a02d41fe8445043602ca2e6c10d01ce19142e680af06321e5a2e6c0e70c8a04341fe8445089202cc35f80ed0b9a0adc43c478f81ce01743c782fb05fe06aa450c21b01591e3e3228715015a1e2c15f81eb03551c560ad83fd09b2111422480b310ca1b9e15f81eb062d1afe05483fd087e0f2c26584d1089211944414301860201740a282ef099612a425983fd0fbe018c40c464582ae050a309c30100ba051417282ef099612cc1fe880500c61f522e6c2990b9a050c3ca849b10f11836431827f0f29176631882f90bd21a122e6c15702b61e522d5c48d0b3d13163e2849b11a1130650f8a1b062d12f65088a13062d12de1708298870321bc24d878e844732543074175870205d40868127001e017425b8063044512de07380b5001e004403f8007097a087405d860f0ba2187c34e80f7050a080c2608271057e2f545018a070492050c25b8316897b039c008807f040a080414283f101ee188c2ec86a1097a130602d835f06b512f615b8007096e2fa45018a07052a085c18b44b783c607ac42e449b82b6112407243fd82b603921f8c15705ca050a145c69f0d6108c60d0868c82eb05d4002800715c1088e1ae860d0d3a0a142e882050c1e087405d41b780d6191c0d0c7030c0905d6008800f024e08c40438155034205d40dc81b700c60e0414580050c1a0d74153869d0d4217442ec860f0e3602f405d8223096e33342f6857d0e5616ec24d85aa851707cc007815505160d721f7c3f107de131a145c0050d3a1a842e885d90c1e188c1454381889a114c0038a1d17b90d4e20883ce851703dc05d82a7051612dc39686768463000411a84c082eb0044093800107020044007812700020dc40ba837702ee19242ec8613017a0fac19a8c1a82eb004400081750dce173425e417587fa0ad41188007000a05540438011001e049c0ba8cbd06a613fa25dc5ad0ab90ff61188471000a05540438011001e049c0ba84b7022e17b431586bf0bc619fc6658011024e00041c084c509760044007812702ea08d400083fd198202f21fec37708a60ff225ec64302ed08c60088127000208c41c0c06b0c0a1754323817684630044093800104620a9c66742318022049c0d08001199e00140aa80870022003c0ba84b70bda1cac35f8677044608c4666823503e6000414588a107020dfc0bb86450c9217442ec86af0e2a184c2be80bd0b760be433f85e30c56045c25e8477198522860ba8231046a000424f857d11421c5224fc5bb093e16aa667cccf01ed33462dd85aa896f18a433e84b6999b16f423e82f9022e19fc391862a997b0ac40d286550cb2178c2f3867f0c5e12de65e8cca8343049c0078011010e00040d08ccd037206dc03184b70456130225bc013001e00440aa84b7054e18342268453181228761f283cc8c1b03dc31185d90d420d7225bcc0d143a000425b84c18176184c2ec864902f112de0028235199619f433f85ed0bc619dc35f872b0c56045c25b84bd08e211dc23d847d0b56334419384c1051603dc30f860d0c41130666b83fd0981335e1e1857d19ab1ac4669c7030e31334634485cd0dce13fa666c1270022003c0ba822b000205dc00786470c9217542ec86050c2601ac05e83eb06e20ddc6664ccf9142187a666c335180d18362e885d50c1e1ac466180bc898313fc05e86e70e2618320d0c10d001e0044043815500fe001400381a10562016c0d2835f0caa19642f185e70cfe18bc08b84c108e2332c05d81750c1e018c2e8869d06ad332e111823105f1332639686be998f1c4c3734cc5993e05da36bc6d709bd330e1e183fc9983184c2ec864902ed32fe336866f0bc6179433f862d05f232f6260811682eb00040ba80bb0c9232ee3778612839305cc2e485c306260c0c0e485110a2601e40e346918d8a1a422e9c5d3000532e631b86428bbb000c2edc5dd0bb517862f0864c996f19341958cb58bc21a4a659c12701ee01ac30f86038e2e180a658c4db099e0e4c20980d2995f0ddc6364cad8d221b143254cab87e632a61958ca7878a1a2c64ac7170d5d1a7e381869e8b97172c0014c7d82c23252320c5e10c8105c60018c7d02e105ee0b0817a8d6b1b1435a46db8db6137a652c5351947137c1e186db8db6328637786b2993f137c32287170dad32761e281fb0d6a1b14334417b837205ea64dc7170cc532660c581789917137c64581fa992f31c43314c95845a07ea649c6db09bd18de38986369923323c64584de991f08340fc45f98e2617e2646c3e5016531ce639869e99171b6c333c6ef0ccd32261ad80030d3e1c0c2e94c6d990e0d720e4c1c914691a8e36286a2839331b40e44c83990e0d6a450c5d10c8a05da0e4c30f062605cc0cb830b03560c0c0e485c91466281c517851d113222840d181b9190626fa643cc770d3d321663d869c990700cc4e84c8182de31fe0018c7d8c6e1c4c2e54c7b8e2e1a2a63cc375144931de2ea86d98db2137a63ac413079d31ce38186d898e31c5c3224c6f82c2284a636ca2f0316281a635c16102f507de0b181f698d30c4c187817d032d) (ReplayFast.packedGroup 6 0xeb42f685e30cee19fc17c826704421f0c14684470af615dc26e87bf09061f12307c887034917663c0881110061fcc2dd82a7021e18a431585ed0bc619dc33f82f904420a342b9857b0aee202c40784830b39096e1a28392834b02d402e864501f202d402e8157029612d425784a9099e132424980ed00b2003c008808902aa001412d81a50ef61f1c3df87bd0b7611c408886290c5617b42f186c30d920fbc22c85730af615d43d987c5056e16720d2c00d000e0014043800f016a0164076825b00ba055c0a584cf09661b9c0aa81a5033d15be2ae856e834b07943be85d90562043c31785e70cb206922ecc7c900c61f3216ec5bb0b7e20ba12dc0ed015903f60be825a81f71fcc3f580f1100503b60ab8059016a004c00880870112055402e8005000e0034076826305fa0c3413d827f04ea0a0c322814b095212bc25984b505ba03f407d80a70bb2183c07888b9116e0f5c45a460f918a231c1eb88c28bb322bc45583d7115903f600882dd00b2021c02e8005000e03f424ac181038d0b762dd85bf11d50b3664d860e8453179438542118222131c31587230d9103f60aa80fd059a0ab4087862b0c5a178c2f2867f0cde0be41088229117a0b7444e42cd9096018c42340fd9136018c45440ed82ae02d41fe84cb088a1124225843f028a052c16582e505d60bcc16680fd014a12542e880ed0b7616fc4b640ed8bb211bc076892d0d7e24ea2ecc92f0d7e24f22e8c965125624e42df86be892b25542df894f12a2254c1ebc46f01d90b3616586a9117e233c4588849054e16fc13381438bb2043a076c49507ad01660aa8089010e0044007812701da050c02e80b501ce0bf432280590f160a043d2800704f21e4413987930b7e03c430683050567080414c40f1859a1afa02cc30504c6039c003827b04fe09d4141883310c2217c43580a710d214cc218823305560a8c42d80f100b2187c43385d108e6183c1fc80bc846716fc10a866d0bc619fc38482f9046615920a1c00d000e0014007801302aa0224043801101ce049c076883d02861e2c35482b280b30564247805902450f5e21483bf098e0f5c367c6c90d731c8c35c46538bd21b3c263458585c61e5416582e905e21e4c3d485478b761afa159c127001e0034003800502aa022404380110026039c076883d02861de42a382c102b21e2c055879d0d561e3432b831703de1e8c15985850f32123c02981228b0b11cc27a86528b07132c1c942b3801a003c00980b500221e2c3bc82c102b20c5c0f2838103de1e8c00380ab0d561e343ce82a505661e5407887a70c3e12442e8860f017a0fac2ce83cb0b0a160c3d087a9077e14142898bf08caf17142e385c90f4e1e943d18475056614bc21884f307b6069c35d870d0cad1aae0f5819e8a8f049c007800d000e00140aa8089010e004400980e701da20f40a187970ef2151c15082c505921e343d3865b06361e6232dc47909ee194e0d383690cb61b44355454782aa021c007812701da003400380050112004400980e7107a050c3c88ccb0ef205643cb878b016a0c5c0f581ef03ca1e343d1838105561704031879b0a8e194c091846d0916123c248879d0f321e9c29a84f7034e166432c86f70e4d194e0ac8121199d151e2e082ab000a001c24984a5096212ac3d087a90f3e0b7428285470176183c2e8861f01e215ec0d285a919ae194a2a3c2650a8e0be46688cd98cfa335e396872a999f0eb426e8ccd888202c2665c0070b72170c2e285c70f521e9c3d282af0a6209ac10a866d0bc619fc17c82d305b203c405d8cc38c3e330638b860e997f16e42e185c50b8e1ea43d387a505ba32f6157826b17e714c43c74143801a001c00281550112021c008800f0026039c09380ed107a02d402e81570286051417784b3110e1eb403187b8910f0bfc006819e90f7150c2a3882690db114c5f946bf854609940fa82f90d7e0842431c7e700c620823c1c7d300c61fd23bec77d00c61e0a41ec0b500ba056c1fe84270996134426c84450892112c21f814510ca220443f8885107a16fc05288730a6609ac0ba83f908e611d443d888705920c5c09182cb00b221b4155878f842a1c5617c86bf8cda1c8c33f43f98b7e0f6c35c85e30d921c2426383f90ac905d60f5886d0556085433785e50cae0692076c12701ce02d40078011010e055402e8005000e05d42b980ed04c60bf418286450e2a1e2c13c82730f221e4c35f829b0c191c5618282fd04fe1e3c14d88628c430b84171818288f703dc35883018e061882076c00d001e02d41808127002600140aa8089002205d438a879701da15cc08680af06060bfc17d83e908f6167415a87a681db00340078301021a001c05680ed04320adc3ca828717b103b62b9810d015e039c1f283e9053611a43ca80ed0f411c5605a83fd08921c5443286a985fe067a23dc3e906321e6423d81170c5e179c35483690b3e1e9c27887a3192b0ee42964175800e00140ba8ae0943f04340564a1b852a09241024a138f4e14c43d249b783d60afc4dc89b7062d28460f582bf03511c5608680b507fa1c5421384450892112c21f886d110221fc44282b108ee16fc08b862b0c5a178c2f286c90d760fbc1eb46bf855a1afa309c15b07fa136418b45cd822e0854316870d0cdd0c06073805d02ae050c073861301da0c020bac175021a)) (q (ReplayFast.packedGroup 6 0x43e097805f016a055402e85d9021e1f7405587db085211c42dc85c50b8e1f943f184958a5e11d4249c4c70d9e0f6a238c3ad033a1f7c1eb85bf0ae21f8a10ac111042911662dd846f0af6131c2d38cd70d8d08560aa805d0bb2085426584d10876111c220879f0f4a1e742df83d70f420e06080813e842b0eb4087879f04421e942df80ab0f3a0f5c3d0819d0cae1aac3c6419d82b2127a081c00d000e001404480870022003c00980ed00fe03f402c815500ba040c096812f00c20e04249842709b210ec223844108e2089415681e502b206743fc8827104609942df853301e208cc40382a108b106760f2815901721ff43fb85bf042a0f5c18b819d0ff5089640b82ad0449124e0f28493092a0eb41108143055a05642a387f9104e16fc078880705760b8c18b85c30ab620a42a185848a8f02e43fe82150a8e170c400855b0a8216164ff856f823227222a3c159062e0bc417188010fe215040d287fb093f1214314421584d616fc15082c905f21ffc33f85310bc619b410a449583ca056415687f504ca127c110881d0b7e03c440282bb062e171424a881e893f0bc417188210a8e2012249c7ed028611c63f780b90fd20ab617482ac8703017c0ac80b500ba17643e883810996134426c825a87030eb402f812f025a055402e82210fc616fc135810f0fba02e42388493070217143f28495855e2fca1c0c15907021372249c48509161f7c1eb87da870310b413585bf094a12c43ef87e70a8206943ea817503d607bc3e487e10556069e17c867d0cfe1a042f685e30bca1cac32a870b19a2069c108c51d0acd069613585bf0421043e1d6810e8207003400380050112021c008800f002603b403f80fd02aa01743c88103036a07942c282ad0f2606943d282cb888e08820d2c07f02b203b4007808702aa001c2df826b01e206943ca806b0576181418b85d50b8a18443d380bd055e14c42168232855b07940be81c6834b09ac2df815901e21e5415d83170b8617142e487a90f4e1e8c16c8543055e140c0d2849e8443171c2b84103816a05542ec8381199a050c0814211854615ec110417582b20aec170831682870eb4196835082071e440ac8cbf02061e942df826b075a1e7c216831d0f3a14cc1fc83d708da18a43d04103888e15c207ec0b502aa0ff424d80a5014e109c26584d109ae112c21f810300be04b40a181e5059603f40ba821104ca09ac49f40fd85d2080c07e421182ea084415685bf12ce02e449f42cb85760b8c30942ad8d7e1744151893f0a661e3a108c937017225420bac927017224b20a1c155122e2464487891d0a6609ac2df83f907ae11cc48d8913027e04641b7413f87961192081c0b507fa10fc22580a7014a126c086888110fe20f443988850a66046c13585bf02ea0f5c30988830596040c43c82a30f1d01fe07680590026003c008808702aa001403f8263027e050c3da8865109209ec141812d114e0844467414384c609e413f82810fd61e5c3c08493101904fe03f830d05fa098c0768059001e0044043815500ba001409f856f0f161dec02f812d00c21eb43dc865902860ab43d78271092919661d6830f061a16ec2e087c70f82143c295456f84c6017413d8275050615bc18682fd09290ace18282fd056515be0aa856f00be04b444d88470422228a2b7c83310be21ac430885d055a16fc16a8142892704b4108c2ad0b7e050a09fc07f04fe228203fc0ed00b202d4009800f002202240aa8005001a01fc09f87b510ca21241fe812f084e111422588cb119e11dc2df8210827f003409f445985c60c5a09fc0b509361162087c4ab065a0e4a03fc0ed00b2004c007808702aa01740028007027e01fc249879700be04b409780610fae20243c080ad006a043c17d83030add043e08789b70f9518a625284dc8bb318a42ec462f8b9232520cec4a5075a0e5c0e1819c8a5b1724296462980c601841c0460f895610822ecc79b00be1f6203fc13f01da0164009800f010e0554002807f05960bec18184930f2e017c3eb856f85e20b8c17485d8892704fc22cc31d015d0fbe28e850c844b02e43fa407f827e03b402c8013001e021c0aa805d000a001c03f87970f02017c096812f00c21f5c40480ad021e1f2c4f683ee821f0794158810f0c5218ac2f685e30e5619fc0e381cd02fa140428787f3102216ec668822505f101fe09f8059000a001c03f80ac84b70eb412d84dc80ff01fc057845915b911c63c9805f0fa511664f683ef0632016a1f7c9eb0dcd04fe00680b501da004c09f42a786de0c8209fc3fd089201741538111027d0a9e1fe843f0892135c2658333072504fe09f806300c221ba09fc87d00be2452088c1e5033d03b602c80b5001e0044044805d000a03b409f82fd0c8a03e408842218b4e069666c82f8822302d402e815705fa052c25a84af09521324249830f060a0554450877b0f8e1efc3de85bb08e20444314862b0bda178c36186c907de11642b985750b3a1f1209fc22102ae02d402e813f09660a9a09fc1a505e60bbc175830301da016400780070f06218c30784cb095e04fc2b7887b0ab62e6a307c22102ae02d402e82a781f20512146c11915cd08860d282f305de0bac1728303059603b40ab80590026003c008808702aa001430787b50ef61f1c3d987b10f5a16ec1538063021e1ee4314862b0966) (ReplayFast.packedGroup 6 0x13cc2dc81db0a461bd42f386cd0d061bcc2f286190de2178c3158a630a6224a408a880104de054c0d28435015603640988850833b0c4c18581aa822b06942e185c712960c4c18581a7033a02a4053892910a209ac08a81b2833b06942e185c7129617140ce894c834f06942e185c91292171c4a585c5129a23d42798a63033b14c40d341158076170c2e489490b8e252c095894109c210d42e2894d0b72067408a84f10ee6015c4a141a7815224a20d2c5c30b9225242e3894b0256250427085c5129a251c2978a5c8257136c0d2800d09b20d4409585c30636250c0d2800d09b60c5418980a3044a1dca095c5c30b9225242e2894d0636250c27881a5001a136c18a8313006a00cc00889f90142275443b8773024e01844f28945065a034a08ac5c50b86253415a847d0b9225241d481e102aa171c4a585b9062a15a4384870b0bc61794315860b0d96045404584c701ce04ac02e801110ed06962e185c7129617244a48313061e06a427188bd033e170c2e489490b8e252c0d484e3117a17144a681a5004e0094400877302a60ea40d3894308f213c4112803b011e18242f186a706d108962e185c9129217144a684f106260c2c4e2803f035e23d20d3c5c30b9225242e3894b0352138c45e80250ee6009c40081a7034a136c26a836f0b8617244a483a90b8e252c21b81530076085604782118c16179430c80da826302d42e285c3129a16e42678315060611f415a84c7022a0be409880e7028e21da0d4c5c30b8a25342e4894914b213c418d8942834f09b413788bd004e20020d2c1df03c222f40128772833b0ad423e85690b321c240a1c7230e41043e2718a2e8207138451740fd852e081207dc0030d661bbc2eb40f18c8603b638985ee8173193465a832880ff1214080812280b30b940828148802708a434040118606133c0a4400f8026003c00880870112055402e8007001a03b403f815900b20c3c07e80f10f161ed402f812d025e01843d687b90cb208441d6830f02b2122c22084dd033a12c425587bf0f8e1ef405c87b104ee09c43e187af0a8206943d980ff061a0c1417e81c7047a12da078c0fd02aa017413c82730502069c096812f00c203c440685bf01f603fc15940f1850209cc13c830f04c603c4081810f028608943fc87ef104e10c4299823305561f3c18683050355050e21d8142821f0a041398279061a0c1413187ed0fea207440a84310a6608cc155810f0f99040e0ac83eb017208943fa87e90ffa10c429983f90b7e11b423884a504b503c6140827304f211040d4821502861fe43f788270b7e03c40818806842b0a0413982790fda1fd440e85bf01e2040c40241a98882122c140827304f20c3c0ac80b90fea1fa43fe83ad033a13743fd84b1100215040d281030fe1069e140827304f205543c887930f4a16fc07881030c19043e02881a8820703fc1398279056503f6186830504c6055413d827f04ea0a0c081812f00c2043c45388b1119e16fc07888bf014e232c218853304660aac07e8894821f0a0c13a827f04f60c3c1318449014e043c1d6819d034e050c45688e311ba23842df84310a6611bc24941a7817222e445288b5117611bc218853307f1043e186830504c6236c45488b311ae16fc218853301e208cc46082ab01fa225a081c28304ea09fc13d830d060a098c42f886110d616fc07880a70c1a21a4218853304660aac42d80fd856604640d7405980fe03b405a8013001e0044043808902aa01740028007001a016407e878b0f6a017c096812f00c21eb43dc8103021e16e42e285c7098a1f0c05584950f75043e08780ab0f76069c26584d108761ef41eb83810f7d040e05a87af020616e42e285c7098a32f43e141038f6a056408781030423069c26584d104b5069e3dd83ad033a050c3df83d70f79040e3da84410205043e1d685bb0b821f1c3e0850f03d214aa081c7af0f6a0eb40ac80b50916137425884ab0f8e1ef42dd80b90f620ba4081831703c607a43d587c1055615c43e1826b0a8210b40d341038f6a0a8416282c90f56131432d83190f6d03f60ac80b502aa01741fe849b014a029c21384cb09ae1364225843f10ca229c46588cf119a017c030853304d602e444f88c907f222c423a82e911a20b2418b83970a1e07042aa826080b301fc0768013001e00440438089000a001c00680fd00b21e5c02f81110fad01660068007000a02240438011001e004c076807f01fa056402c80b502aa040c1608215025a04bc08784270996134426c843b088e110410881e5062e0bc417182e90ab6089416e87f91052201c43d8459051a209216ec2f105d2156c16e80b908e220043fe8541051b0a3409f421180be05543ee87e30fb616fc1eb83810fbd043e030812f025a055402e810f042216e42e285c70156127c0a1881d103e205424ac4310929127e15685c70b86156c24f87f9105221ec2c2449f8b8e170c05c88010ffa15042b78b9a844b1fdc05c8822842307941608159062e0bc417182e90ae20b741128143104220143fa881d0a86099c05588150862116440c8485094613741d983b91026206c23984c70d8e1b2436585ed0bc6179439586a70e1633441088368844b0b040ac81e5062e0bc417182e90ae20b7411283ad033a02ac23887f9104e20a44038823104a10c443d845888e302e43fb83d70ff5))) (q (q (ReplayFast.packedGroup 6 0x14442b8083024617144d180ff00fe257c4ce85790b1a29a2041c5c30b92014442b85c51346171c4d0852f0a6204ca028c0110b8a170c2e489a30b8e268426d831506260c3c185830300a202d404180a30c261dd44168087045200f44d4801511d2271c298893314220a844e2408789b6004426a836e810717142e185c913460ad423e85c713420034041898d011e021c41684370115021e04785c50b8617244d182b508fa054400885b909b61354189830b0252044c31885e90e52021c2cc408f80a202d42e485c309aa133c18a830301ce051c44780eb133a0f94232408380a202d42e285c30b92268c15a847d0b8e26842dc84d5099e0c54181852f0862023c0738147111e03ac4ce846708ca15cc1de85970e4a1794041408f8b86171c2e489a1086217144d1852f056a11f40a881130c5a179435d83da8117054413780db0262044a041c6bb07b1014602885e30c56020c51985c30b92004418583130366242c0d18a068113136c26a83130616021e0d7836f054208a2041c5c30b9217144d182b508fa054408b40518b8617240a885c71342185c028882d086e09bc06c405180a204a44f340518022170c2e484db062a0c4c028877501ba028a028c5c30b8e17244d08083132e10b436486330b8a268c23e8151002216e402882f504ce045406280dd111e12742638139011202144d440518e12170c2e480511266171c4d08083132e10b404386c90cfe18cc2e289a3056a11f40a880110b720c2c18182f9025203742b28545022a0314447849d05a2131c4af81fd0532039c0478135011226a2043c5c90b86077447480dd0929020e2e185c90cfe17144d182b502a200442e389a10b72136c18a8313018e0324447811504ce0b5c17c80dd01461dd40ee849511d1014633f86330c2e17142e185c913460ad40a880110b8e26842dc84db062a0c4c298826b00a220b404584b9085a10d44cb896b13ce031c064888f022a0b5c17c813900ba027c3ba80870b92170c26c830f05ee077404188e90272009c44780c707f9021e2e185c90b8e2684045843512d610b44cb84b90c2e0144416826b0cfe18cc2e289a3056a054400885b9136a031c064888f022a0b5c17c813903ba021c47480271351023e36486330b8a170c2e489a308fa054400885c7134216e426d83150626151408a80c5111e1274263813500ba021404f87748117170c2e385c9134209ac2e289a30a6216e438485690c2e0144416808b0b8a170c2e489a30b8e268429889e70b86171c2e489a1040e043400884db062a0c4c18780dd01461dd401e8225011e067c16e408f863202ca045c5c30b8e17244d0826b0b8a268c29882b508fa0044189830f136a06a406e89a9033e063c474405184d6054421b80d8802317242e180110b8a268c2e389a1011e24cc2988a1f10ae0144029890b011608a20ecc5c70b8609442ab408f8b86171c2e489a1002220b4137843702a600ec2e289a3042a00cc1d380db0c2e18642f185e50c56182c182885700a20134029890b0eea08a40ec83a3011d0e9e2e485c309b60c54189830f001a067c05088e9002a1dd211bc15308d908562e285c30b92268c23e847510ae02ac4c641d7862a11e2009c01305f105960a98214826726340558932802f17a435e4011802e17242e18033006a04cc42b8011025317142e185c91346171c4d0852f0a622634054893281d31cb433840118b8a170c2e489a3056a11f418a8011111e02d42e389a10b721354267830b060627f44ec80eb01d204a44ce895f08ce0a642b981c903e6165c50b871f049e17b408a867104ce08da00bc313061e0c2c18180170c2504ce2e285c30b92268c2e381331341005e18a85c50b8617244d185c71342133c18180330296223c00b88570267029c0298051131a08a4485852f011713dc5314017829e00d4019800d007617142e185c91346171c4d085b906260c2c181847d056a0c1431585e30c9e19fc0ce890b002e23a413681d705f20b6c16b82d1124604544af81c7096e05cc0fe819102ca24ca00bc5c30b8e17244d08027004225ac3ba81d90b92170c2e289a308fa0e9c2dc843502a21b24263849d132e19fc30482b509b20c3c047808b001a005c099882d05f20ff413380c902291316368861c858b139416244b18b92170c0e28512893f03241fe4305856a045a16ec5c90b860b74270830485bb17242e182dd12d51256189830f033d098e271826288f300d4019801088e3031c057446d81b604c408b44598cc6111e38b8700884f0c5419a80cf00ee03e400843f982be058c50443818bae000a155c0dd01a10a862e485c50b860a8415589a286d3057c640430589ce23a216ec4e311a50b1600c89b08567171c2e285c3134a15144cc42ab89ea2432150c5c90b8613c427b890a844b0c4c2e185c512fa17244bd830b03660892146c1891429098e00a89b08467049c4e94229833a170c2e2897d0b9225ec112c90309e628ca0edc033039906a60a885cc834f1b5426f41a589be31cc1ac41318c561c8c30b412b8dee1a5a08ac5c90b8e17142e185b9129a25244a5812b12820e9421a84e1022a20040a9826f033a23d40ed84f30a461bcc2f2861901b604c401d85c3022a2004095894109b60c54189800d002e028c3b941318b8617244a4812b12820e942e3894b09c217144a6819d11ea) (ReplayFast.packedGroup 6 0x161635a83c08af70d9c1ac457188a60f122b7c3770655159e2df856682270544089456d8b7616a22b2c5bf0ac905b60af816c82df057c0b7416b82be05aa06dc15301b503660a980d88ad716f42cb400b8d0e002a2b4c6d10c69000e33d80028a8f19ec33545438cf6189a295c67b0bfd14a636286248a4f1b1430a45238d8a17f2290c6c50bed143e37b865c89e71bbc31144e58e061ba2270c7030bf5137e38b86e289971c5c2f844c78e261bea261c7130dc112fe36e84de89731b4c26344958d8e131a17cc68305f1002e2f5800a8007177c00144798b9e000a09bc14f026d07e60b18c8e82f3058c0fc417782c205e20abc16102ed04e60a7813880c7129403140878b86021a02fc5c500bd01860ae8060807f0abc01f407f82b201fa02cc15700b111d62e285aa813b057404e409b82ba026a050c15d0141027e0ae809e82470564091414b82ae052a0a3c157028d11b62e4852888631724293442d8b8a167a213c5c30b6d0f662e3856c8753171c2b5414582ae05120a4c15702910e9e2e185b4874b170c2d943a38b8616c21d0c5c50b390e662e2859a872b0be4340870d0ca10e4e33e82f886830e3c19a431582c232620e7c399099a0e520e5c1cb05fe073a182c12710e100660b0801885ef083449842f582c632720f0c5a303c10ace5268a4f1492294415985a300210b760b1820d02d50b5e3628606858b0fec1954117822e28ba159ca4d0a3a292a158c5610a990a8635686f70d81045e2e481170542139c2718960854317242e3898709ca258a146c32b0a9a1a3c135c6ef0e09099e377871a84c7098c53241178b92171c08b4263949a0fcc52941fb82c607ea11bc2150d1908ce29788de844b32dc63541158b8a170c4c189850aea2602075c5c50b860454075895b0aea256210ac7030dd908462788228822b17142e1811512ad07862c08c770e31077e0b18c8a83bb000c2ed864a83af137c00185db0db905960b281dd149d05960eb816483bb291c1fb89de83af0fcc1fd89e08353093c06941038b92171c2e2810282cb295c1fa89e8826b160466a83c482670cac098c0030d161c5c2e7412f8db60f12094cc9f02f1045e46c88db09c2232208ac9910aee264a087c6df09bd040e4cf88e709ce25a2075c57b0af20032072c8f10a0623ba01ec8f7109a00f43b840b991f215dc48440b78a12141c00840a382c23312046c2290b9217144b8850311f613cc4b940898ac228e2043c4a70b6d018e1d5839280c30eec04f405f8912167202bc4c9099a0dba01fc5bd08ea14d42cc4019817205e2006c03f003201742e285c30b8e2694008831509b6136426a830b006600dc091885902a228bc27084e312de23b41a88025001a04c4013877710620ea413784370422023201fc03f002217142e185c701d6269201fc3470b8a170c2e389a500220c4c187819f021e23b200cc9d1003200fc2e285c30b8e26940088315099e0c4c18783030112138c476819f004a009c3bb883100ae052c449805f00c224944c58c69065a021a02bc01106260c3c0cf803f0b86171401287770262015c00685c7134a009c418843704de059405185b902aa036c30e86d10df21484280819706160c0c05b8c69049e018c10d832d084e02b205bc1cd0305022600c85c50b860c5426c8313061e282c05b8831011226c4072819f02060a344764103822a17142e18313061e093c0c0819f016e040a08aca5d141617142e1830f0616086c521820d1269022606e89e3022a022452c40b7822e003405b41178b8a170c2e389a500220c5426d8313061e02840cf8116816f00fc1a389b0803300fc19185c50b86171c4d2801112de0e94270843500320d0434b86f70c36269c05b883104de036a05bc5c30b8a02dc49a80110b8e26944b784e10032269c4d883a5086a00fc19183410d2a1c3436585b9062a133c18180dd015202940a589e3131e2164449812f08ee131a05bc019002217142e185c7134a25bc27089b1134e297450583a5086a00fc19183410d2e1bdc30d86990da21a142dc831509b6133c189830304d6083c06d883101ba052c4f18115112604b404f82f903c21dda00cc5c50b8625bc18a84db06260c3c00680a10eee00640cf88ec814700ec044403f8b86171426d8313062a00fc05080a30eed00fe2e285c30b8e2694008800d02521384271896f11da04c4013802510621ddc13784370752059401d80110b8617142e389a5025213844b784e311da00943bb83a9004e20c421b826f02a6136c098800d062a1354267830b01b61864386860b011a00fc0578123072603e405b898a807f00ec2e285c306260c2c18c81b312fa00fc4864057801a17142e185c7134a004418a84db0626130c25f83a907421ddc4be809f004a008c02b8055007623b4418890d10b209b41588236826300442e285c303be078447680250eed04a62e285c3099e136c4e98a4907260ddc4c540638b8a170c4c58011124a141c2e285c313161724492851700c6275a08bc77704c623b208ac5c50b86075c01a8033112608cc4fb4103804e20c2075c10312dd021e4a6855b010d02de0308892814700442e285c309b61364189830f033e0d4447682c512dd021e2e285c30566021c4cc408f8da218c2045c347005d021e05b89e881070d1c0164051868e00aa008c30b0022135418a85c30b92)) (q (ReplayFast.packedGroup 6 0x136c26a836f016e023452040b786160c4c0d985c50da62402046c4db09aa0dbc11485c90b86003428883710aea0d5434d8637137e0c2c18981b309b613541b785c90b8e281c36988fd11fe138c2ce4089998e1a6a006c089001a0c6c2e285c309b6136426a84cf06260c3c1858303033e065c013810307220c7404686d3006600d40e681830162086c37081d9049e162c309842102ca0acc2338a4101d60dd408a408d86160c4c0d5808d006602dc51a408d8112040c18d8a33022e136c267839106160c4c0d5808d06ce270c13189c0822f136c267839114c206bc52d4103811200341878313068e067a072c15f190502de26d84cf06260c0c1cb81cd01c9023626d84cf072231e40464089940e28d404486d302be12fc351800d06260c3c0cf8035147228cc51789f10db6189c2da86d08113057c0d38637097e1ad400681850b3a28d40448a6314ba271c342803506be27f419083d107ca295422983c2811300340c2863702d6081c2ce82dd020602dc66384c3138a02244e14103998e130c5228089148502de00684db099e0804019819d18d20e5c07240898a3a13ac29884fa801b28d451986dd011202dc08b83230b92171c2e285c309b6133c4cf898911ce0e5c136805d001a14fc2aa832d12d2040c21a85670e1e04ac119821112f108ce1cf833e801b136c26785c50b92022405b8989072e045c519805d0b921714108897906ce01742e285c911ce171c4cf800d04660d1c19689950dda1504506818f136508ce08186aa8423136c26a836f063600ec08186ec811328e451980b7042228bc2ca8a410b8a170c189830f06160c0c2c5828501120a5c1fc810f0a8e281c0fc84c08113170c2e2858b06160c0c14c80890b8617142c4844d18d902262e485c701121d72108c0b7146628d42e285c30a3a13c45058a5d02be165452f858903b711346438354816f045c5198a3506e202dc0ed821106360cc20edc0b706e2045c51981db06620c6c18e8347046600cc27b8a5d13860d9c37144f78b92067401986ef0da60d9c47e42338b92235427b819d1131076e05b8a3506f60dc408b85c90b8e272c4e989d906620c741a38233135902de51a837b016e0dc408b8a330b9217141898303001a1ab428188e706620c6c1a3897906ce1bb40ed86ef9372063c4d446ed93a61aae01989c28467063c11988e48423140c1084117946a31e426d84cf072228cc51a85c90b8a045c36e8988822f0c2c18981ab09b6133c1c88a33146a1aac27b808d0636045a355c30b062606ac26d84cf072228cc51a85c90dba24122a4c6ab0a911ba664986e78cce07da371c5c90b8e25dc29789748dc30c2c18181fd006a0a62356c00d0b921714356891e80230044278800c8dbf049c07b8cc3018504d62d18134825f0fdc09746dd8a3a28ba36dcc790a02136c26783910a3a17242e385c506260c2c4c489870eae14bc4bf86d9042a0fbc0da81ab01ca0c7c27b89708dab0d9c4df41af944a0c4c18581af146a0dd404682638b921714189830b0a3a0dd44c484f703562412075c4cf09b2107c13180eb14cd166e117859a8da728cc50381a3137d1b461f28a2a811331bc0ec80888a93168c2a446078c0e13fa367c18b02ad1b3665c81568d9727741278cb08d930874363c20704011b160b186d88d8715842a446c1824e01aa35fc1b902ad1af60b184be8d77194427746b388a20f12356c50312411aae1358c928d53058436c46a78c7231c40bb469989be13ba0eec1dd02ed03962e485c30d3203944794699816e17242e189050a0a241a044c08914791a5e09182c101611a5623f84668d17072c0e681e503011a1e17781488d0b147430384fc8d0711841e6413182620c9a1acc37506b11a061f9832a8cff09c412f452b8a561a9233ec21d030119ee11681768cef08d40bb467188c20f3a337c4b30291078e15f81e3062d19b62c8858b090618aa335c22d03ed19762b08538876b0ed4296464984d6192232dc0dd005519661f98328875f0ebc19846578d3e0d6a32ac5b90ae1194619b864f87d60cca326c3eb0655190e1f5863587ca0f2a319c3cd079610043044385870a17b2318cc7f02d918b62c88589057a10b2315c2c3085918a613b83d88c170f341e5832108be182a2efc35f0bbd189e1a3862586620dc41ac862386be0c8230ec0ef00d5186e0c681768c330f8c1e6461587ca0f2c1e6832108020d0c304461387ca0f2c19083cd09460d3c212460d889a0fac1e7460b88761092304c45b08be1372303ccc7034d181634885ea8bff0ddc2fec691065517ee1ae828b078517de34883288be3147427645b388a616ca2f7c22f0bc517b61a183308b7b06242de45eb86ea0caa2f4c0070bb9179e11a8c6a8bcb32141ae45e3841a07da273c54d09ce05da2efc44d06b5143e2dd82d90a1e15b22edc0dd005d176619e83288baf08740c281808a77158429d45858b0a12fa2eac29104051746139825e8b9f112c05845af8b5e14422e6c3af03de14b22e0c18f0b7b001c0b645b987d616de1b883348b6b114c198833306e20fac2d9c35d051615c22d8c347064116ae0e2817e8b530cdc1b883308b4f06d428d851489c30d7c1e883208093020400285d309c201222cfc24f03051676004816c8b371b5c2ccc4470a99165e06e80ae8a1f194c39742f98a1e0be22c6c2970405) (q (ReplayFast.packedGroup 6 0x16ac0128731046500961a0838f038a112c2d58233004a0cc23c7c6b50e0d0d2e203834b0665071e17481c688f711ec1e1478d845605ea3c5c287184511b620383328093068c02441f188da0c0c0f881ef005914ae295835a84ef09dc1104631831618c22f2c3770bca15ba3c1c3eb0add18be2e484d90a4a18ba37dc3f50ae10fc619b84e085071bec1f882830b2119361b8864c8f0316b42c8477d83da11aa3bdc1c5053d1dde5fe81a315d51dd60088c970e5d1dce30180668ee303dc29486688eaf0874225474d824e22223a4c22b03121a9e353816e8e8f068403347338abe13ba397c18b0e5d1cc60f686dc8e5f08ac0bb472d840e05ba391c3f5194e1c8a36ec17f030609cc0cf44fd831e1b7221ac435064d139627284fc8e5709640c04729850e184a34dc3f50d3503ee22980fa8e4f079c0b244d98b5a13642e4472587ea0caa391c3f506511c8626484d108411c3638680ae8e3f129434a471b88260cca38cc18b031229fa38bc119015d0afe15f81aa8e2b086c16080ae8e2710fc21d80af009a00aa387c27d04411c3613d843f07f91c2e08680f48e1316542bf463b824202ba272c4e50c751c1626b8424896f154c2c88589057a12da381c2f10aad17460c185d102fd166e1a4802a8aa315842cd4401880215441e5411181ba037c06481810222060a380c5ad0b111bf60ca81808df712a40a246e784520a440b243e387c6048405940a183ce028231ec16f0dce18f237cc5ad0aad1bde229835a8cfb18fc334816f030a19f40fb440984b216b425d81810aae102437ac28104411bce12782008de3094410046ef87e61612324c18b0c911a6e00186b70ae111fe1e5847f0d35192611a81770c920ac2376c20d0cd50f7e20283df07951ba61e583cd09461092371c3eb07951b862298c888023083400846dd82de14cc27746db83f6160410e85a10ab91b561fa82f5850e115417a432f87fa126c21f832e81f703ec1e1408582aa0212369c1630dd1166e0b1859a81b710cc06d425f85c2097a309c15f192117a60af8c928ad7057c2f4419b88fa15aa0ccc19b061a06621d3c2e7074d15d61758612896b0bcc25a428385e615d20fcc28303f109b621e826c89c70b9c2714299853213ba235c3b1013d08961bf81b9044911a623584c908d1084606e82ab04220332368c3fb06511b2e12c81828d73094c100461789060e821d3c587094e0e9a06dc0db07b61ae430b46ad883a0cca355cc9702ed02e62b080b8898b0dc463642398b46153a06cc4c501b103a61c980e904710e46128820104a216b42ab827d04a216b42ab83910975098613882608d3715440ce428f851e080a344c4a3084118ce0a9814f07ea02f2313c30101e5185624281228c27032c25781468c130964225460786660eb419a45fb89be18e22f8c347066512d625a83a4849b0a5412682048baf1b6410a83ee8b3b068c2ce45cd87ee04d22e4c5ad0a21171e65683268b8b1654303456b856a15aa282c1950a0a00c2284c2790a1103ae23f84a301d5170e22a83c484bf0594147825e8363080415b8204835b06b418381b0877700bc014843b077606722bac4b5029515b62ba820507e20b940a4840f0ad915d6175833f029215b625483ce8acf11541e14551888210e419945418992134c1cb453d85da12b42a9842680bf0b0c02f42138e2a084a1d7c62f075e14b2284c2710301141e12a81828a0b09d40c044fb86620cd421d842289ef0bcc25a814889e30f4405840158e6200543a044dd89ba13c43a485090ead13c628285030e8d138e2538587074913763ac875f0a0e1d3226dc51109b3146426ac1e90a59133e28e84fc898311442fd44bd8786045608a853a896310e4212444b838a060a21ac689098617c2218c41d01a10fe61d58396878f057c0b18bd8872b155c2ae8391887a0882185c561061613ba1aac451051506461ca819085170d7414583c4802b0054399433f85d6032c257814a862f0bac25981cf072e052c1d680cb06650c4e0af8a02861f0fd4654430b8d221b92181c3b908610ace2d68554853f144c28c85cd02fd0a7622b835c853331c463d83290a8a05da0eec16104560772136c5510c51098e21e83d884b710541e54229895a08a2119c07d095e032c1758037028d08a617685530749047e08f80ac826f107419a40858ad2194c0428136842312bc02c41f9889608820f1c0e3069e00aa0edc481090e0f32006c00d03c5076600686148393003431941b3801a18220bac00d02e906be006825a833b003426e4165801a0c5a095c29d05f60a7a094c66703f1045e103853c822b1ad437e41138dae137c2f8410399ae15b2075c3c708c90246048802a811f1ca4047811281cb0fdc2d940b989be111c27785d70a9902de0b08128811b06340ab4011845607da006c00d006a004405b89f11482115c0728a06802328cc00685c90b8a1354267831306160c0c00881ab147202345208595006a119c14d89f108ae266c27a80b8811b00d405b400d946626fc1b383030b861724006851106e20234185830f062617142c580b7052e13042c4816303b502de2e185c50b160a142c4844d0b92003428981b50a220dc426a84cf06260c3c1858303039211944f88299097a12c40a489d119661b2a046c08d0daa28ca046c5c90b8600342888371011a282c0af81a4811b) (ReplayFast.packedGroup 6 0x1914093824b0e7903de0af826d17b60f1c3798b6d0402080c170828517ce059c1898be901ee2e34147825f03a209d409681c102fe07bc28a851307160e92096c15f164e2fa41e386f316da080410182e117ce2814500811f17c6021c2d187610ea21cdc3ac826f062e150439f812d0742084c3b1427582be09b45ed83c70402080c1708be717be00940df8be3010e05fc2d181ef0ebe14745f040f782be0a7422b86a109e6099c07b8581164e168c0128be284db057c1e386f316da080410e8be717be0fec136824b051909b60af837104ea09b41e3820104060b840b38313038a16ac28c851509c607bc37383ce84eb057c1bb8b2684db0dd45f14087884e021c25683ce849715845f24167878e08f439c411f878e047c11e827b040105161718164823f05340a28111078e05340a2811f0de5053621f8445079505160a280d5078e0c4c0af83fd0326009c5b68bdf029a0fac0b38201047f081410c862102c9059e1e3815f043a09440608be70a4e1c1c1588be4829b0f1c1e5833301521bc41008629029905161f28144829b057c5ed8be716da2f945ef83fb0ac21d6a0a2c3c7028a080c0c08251049e0c4c1e683cb094610fc13a8425016605fc15d8485009a06741a4802c828b0f1c0c08251049e087406a815f01520f2c1f58be716da2f9406085270e0e0ac45ef411f81520f2a08cc15f17b9041621e870e8197124408240bf85d603440a240ab83fa19fa04cc09918ae115c5e1409988a611445e44097864a0e0a027c0f9029101361748726804328dc02789db0042289c04b83d101ba02c40578271058228b40268a3b04a6086a026c0dd02a605540a7853f075215843d2876b0196209c026807f077e20aa04bc04f13b60084513815302a205340a780bf04a608fc1258a3b0132025c08f821902ca07b408c80cb0f3a02ac3bc411982a605440458a2107e61e1405588228133013c4ed80dd009e276c05f825314760084513815302aa053c3b380cb0ed201441f98a20812f013c4ed80bf04a6092c11f8a37029a047c05880ad012e122c08c8165024602640f6858d005e0e842208629033a04f430b4119860e046209fc6270d61047e02780dd13b504660ba8202820b0b2421640bf946e286405f820d1401025e08f8096817f013c4ed821d1432008451380dd03ee19a435a83c107860fac067821d143207dc331860302a605440aa814f017e1d9403689cd00ce0dc419a8377144102fe07c845313dd024e38a80b080bf0b0410d404f8042289c10e804f144218cc65d85e91401013e0a9814f068e193c05f861119821a7c35783c107a21892010c021009e276c1e3821d0f6232ec649404f809e03741f280b0809f081c0108a1902a605440a7821d009e024c08c80ab0ef204fc4ed80cb020a041c338877f0f0e28fc02f85790f11046610e80211432013c0498683015e28fc16080af0d06046408e8153029e03fc07c807f0f2a1e842bc83a10f4d04fe0a9814f0599024e1038153029e037416689da809f081c0108a1902a2053c10e89ef009e02a41e6844d01e60c0433281f6809f008450c89ef040e054c0a8814f043a013c3bc857503ee19a429480f3089a0f3a027c0ab05820f342428615009e15d4254813e809f054c0aa814f0a5d008610e826d13de14c410b82190042013c04980ab0c2a0f32049c15302a205340aa814f0ef21d94175856d01260592027c15302a2053c05480dd07960f344ed83eb089a02fc66180f2804328040af89ef02a605440aa814f006627342b686df0ef21db405480dd00420f2c4ed883307d61eac027816710691b7e0a98155029e0294297453184da27bc10e8203050a0f941e583cd016602c41f5844d0576185406e803313b61b7c4e6452f809a1d9a136c52f04060a3c2c68109079e0f3430c8a3704da0e840828151029e185c0538837108614c4420461782a6053c50987908a5f054c0a7821903fa28dc24f84610c2e28fc08387bd015602941e5879d0f4e09b429787a48f7b054c0a8814f0ef220ec42180a90aee0f2c1148844893f07f41e783cd0156042c01b833e84eb09d424f44e7888e31c463d83f3045a139c32c424184821ce2166c1f7059a02ea3ddc0ad0162122c09146cd800e0624366816e8e771cec5ce845117251cee22b886c8d0f0c5c259868703051ce610b82008a071cfc39c85030e750986102826104050abe0f7817e85470bac1024269854609a2109c15f02c60abc2988212872708640b2426984d20e4a0c8c15f02c206423dcc0dd019d16be1c585ae8f6f0acc13b84ba82630cf409847b5869200b41d88330824b0874155406b824a01aa024c15f00911c4e21c871289e3035427847938b5a08cc2c887930b151ece0938b2687df1abc1e2423787de08dc193445988b215323d8c14f02a602ea3d7c3f307811a96229835c8447088c1e0465588a61adc352865506b905ee116817a898b12fc35a857108a6131207bc12701ed09fe13f83fc8f5b33241ff44c587d6131419a44e5884e16220b6c4e502d9004e00985648f57049c1c08cbb018508e6649826b04711ea60b081d68f470a1c5f4479f883a0d023cdc41d0ab1090e12186fc8f330fac2e14097812e05923cbc4db09b212b4211438d871a0e1c0ce4793890611923b8c77103f51cc61bd8c6c8467105c1c58334804b0d041c781c50896))))) (q (q (q (ReplayFast.packedGroup 6 0xe84446888b10ea14d451b4109806a05440aa814f01661db441f83e9013a042426684628a630ddc1dc4073876201ca0f4c0210555071e2e4851903d2071a0e1c1c3053e0bb40c1423786fe08da244c4d70b050206040877304bd005612086f104a2005410284890305149625283ab0339141e5498ba5067a2ea2050c1eb04ce1c22039c073014109762b086990321086e138825d05f6086a04dc1ed013511c607c8470876b16b42e484db0a4a0ed2177c50704aa0bbc06641118796017e08880b1015e142402f42c181ba0f341e580b1015e103c1608485043609e41d7452f8bf613ba186c307061a086a21ec3750879149e20a822104b5148e20983928a27131c0d3451186be0582281c3e50d0513c634b80ae89c710fc057439387260f3a23cc0dd08f21bca10bc005042d0a8e1b382a283df07bc139816485930b2405944dd8b5a144a1cec0350291025e1ce8096898b0a542c882ed040912fe01a80330291073617d8307039912a61a38330893f112c0e28553053d125e21d819c857b0af40b24491885e124a243c4a90291118e231810a8767121c1d9819c812f126404b448b97b6306c0d18aee89130adc171816488ff11440b0416d8012068c1b3851d02d911e6284824f043200340664461862e1962222c287157d107e257841e887b0c5c19340bf817e0522219cc0d041a30f2213c46101fa127c2c643e78bce06de09381b6878f12a425783ce832b064c0ca8164878700cc53643bb87961c7c1e743b988a209f21d6ccb702ad05661d683b90b9101360ac804c828b05640a2400d82b200321d7c159077507660ac81d8839305640e441b382b206ca0d7c159035d06760ac819c82cb05640b2439988220f3c208839382b20cd4252860708fd088612c81810ab20a04221822086c7094c102431f868e1c6a0d5c363003505660ac81d682bb0c5c392415b86ea0a720acc1ab02b205740ad831f015d06ae5018009137905760ae815903550e361fb8302870f19040874383801205c21c0c20d0c7905ae0c5816a86c703b4125435d86f61a921abcc7104bd0d2665081ea862f31ec0c8430386060f120d5c1ab00b50c4e1bb856f190a0d5a188c3e504b50c26003818906d10366137856501b21c42181c0030d6d0c061b3816085ff0d7434f823e85f30ac4174c26b03d506ae184831103550b9e1bb83268263059c31f4001800204c2172c0010ddd08e6000823885c30004262412f800204ba168c0010f550b3e0008730859b00043184171800205c2154c0010dc103ee00080fa854b000434d42a3800217120ebc00103ad0a360008ca2851300042eb427d800231b2089c001022509d6000858484db00042a4426380021a120f0c00103c1069600081a484bf000423c424b8002172a11fc0010ba5085e0008380821f000408741eb8002324a0d3c001034d074600086d88377000425f419180021b5a0b3c0010bb9000e0008002826700040994163800232ba0b0c0011905057e0008ca4828b0f9c1f4819c821b0b9c14d408589a60d42023c4ab0845000600083c702be05845ea8047047a0a040c040478002021402383d90886173a042c04704fa0ea2023c3c70626057c0b0824117aa09443788205043205140af83c702c200545ea400182be05845ea815f00022f940af83c7010a1bc402340ef8d5e1aca042c3c702be2f940428251008d02160af83c717ca086410b8313010a08142ab82e7002a0592042c15f008f2f9c2b08bde80030f1c0b3874f042e0864000816102be2f541e383130426060c0b282e304090036109818305de0592000c3c70e9e057c5f28a05140205845ea800d02c6000410e824f04a207f45b68be70eaa0fdc2a687070dfe148c29386b5098e030406183c5078214e406a82d101de125c1e8843308de0aa45c68289015e00d433c810d15c2194c0428363008d059e10383c704020f1c10381670de2057c5f3800d043a093c5b683f70a9a1c1c29386b5018213c41e04145828a060a0b3c15f02c22f52006c15f02c200345ea411f85ca0a8a08ccae1006a2e3207bc4a7079d035e1e783cd087212ac21240ab873210b422d84890799003608c8167078e003406b82510de202ac11f40d787b2098c22183ca81570f1c00ac251042500360b383c70626003412886f10aae081415b82e704bd003608c8167078e0c4c07b800d04da08fa006c15f02322f8407b8bdf03a20bfc0af8be7140a28040b3811f078e0c4c109824f01562db406b817f038200340f481e717c6021c28e87530ebe1d743a18741002a16942b182a50321035e0e8815f140a28040f281ef03d6064c552824b02c21cd43aa874b0eba1d1406b82cf0a3a0a9417c81ba84db09241c9423f82ce0f1c189823e84bf0594109c18103ca060a096c193005d03de0af8167078e0c4c10182010de60b845b6826d17b603dc1b88331066a04b42c685d5171a15d40b28213038205fc0f785148427057c5f180870606137428181bf0f6504b60af826d17b603dc1b8833506620f1c1008be717be2fa4114812d17c6168c5f0851d06061d7a096c3c70402057c1368bdb01ee0dc419a82290a3214440e083ae81ef057c1368bdb078e080410182e10de62f9c5ef81670626100407b858d0baa05940968025037e2f8c043817f03de13741c6838708b607242448588825b057c5c68b6d164e) (ReplayFast.packedGroup 6 0x81410182ed0cd900b61f9856e80532bd40638069043a09241288029032a2bec5798af9005a16540268203050a11d405485a1053d013610385130cb900b60528afc805301a411e817d005201cc57e858d0baa01340168203063a032c0594073818e01a411e82490052080c1428251043a2bd457d8ad30152038c0e281c107522bcc57c864515be2b1c15e807281532bec5698af7047202a40f040cb849208f412880cb057605d409186150536070426482f081c7080c034817d047a054407f804d01660c7401640a9889a0fac1fb83cf15e100a6034817d036a094411e8249018e00a405480e3043201340b2802d038206fc19b80830dd201a4128821d018e2bd457984a1046e2b645868b0f159a2c241fb8066846f2bd425082c315aa2b5c11b8ac489432c2c5888237159d0b0e2b082c305620fdc1fd8b0085872bd438386ff0d22130c36884e90a3a2c1a0f3c315043a0804056c20706d102ae2ed83310cb601c43be406f843a01a2036c0ab0b11013e1068368805f037432d802f03da01b40cb82fd04f2013c0564061886207e43cd4029805e00a403781e700c102ae05582c30ba90a3e3c08701052202aa0dbc3f303761ad42e1415184320a3a0a7c1b9036e1e32079c14f02a203ca24ac6c902ed124635c8253020912361b583208903068c57b42e3887e07da15ec2e3057906560ca817e88fb136426b87b688eb1584174854a820b16b425d81050aad09c6102858f04060b0c138816488e306040c18185036a11c2048c4d1087e0244153446d800e2aba1a2c34508d911c614485a9022511662b083f7045e11642f7446b86da0c82231c37b0b650f6611683d88843114c167440785be15ac31f43e783160f6635585e28707068c1c143b788a209a209fc13f01650ece10682de875f158435d82b085330cf40c684df053101de03b866e873f120402b846683d312941cf83cb03d10b7e0c782b5800e05ba081c4d70205023e15a808e84c70b7c131438f871e0cc21d0c4810a490e7e22083b28037006c5134021804228821b0c00709f90bc626284e485a72ee41158ba08593068c2de427f895612b428c426986920f1204ec09d0055098e250813884af10e4271419b96a22ca45968b57163a19245ac409f880e067204ec19d087e027c04e81ed075d023e0cd847d011d09165d283f3174d08c61bb815c844b059c35e42238f5a125210bc2f105c6162a0fbc481094606720f4c481094a11920f1c5f7037506ae2d6810c82ab128c21284d108cd054e12b824502c904fe38683ca827b06e41f3412d86ce098a08dc3fb046a0892084c37f0d7e06e432382150a19040e1a781e301c604b404f41018642123431582c908e903e618b86d081e30e7c239849081c306240c58ab481bf08340d384c70a7103462dd82d3020609a2063c24f00d1031626684d7084102f60c586a6817706e414440698402081415b8621042601a2052c2190ba9022e1e783cd0103102c1f0819c80eb144c29d4073824e16542b0889080d314240b2406783760dfc2fe40658a3e0d8427c40478666011c198405980b2006c31a8a2680b30084510801b144e104c4ed83eb02a6053c05e8cbb03d5011606e80cc804301644dd80210036289c0a88155079a28c4500844d03460d9c004852b0089016602c80210036289c0aa814f0066273403381a10d1a1b8c195405986ee0162010c01b07ca289a00dc01b014a006c0108a21006e27341bb801f82aa053c03382310655006e0108a2107e628ec1fa89db00361cac0c286cb036a09641f5815302aa053c15580d3135e01d44e680650c0203b400f833d1459006e0108a2107e628ec1fa89db02a605545078a0100e626bc00381890036132c31c8a3702de081c106806880e7008451083f513b60fac0f440698d72286202cc033139900860a9814f0042276c0408337068e0d1451689af00b217cc2fa8521034232ec37280bd01760fac1fb821d147601a4507818d0e661562034c15302aa053c19a818103060dc40da807300d2273403d827f0ecd0206040832106be0cc41b881a4810300844ed8153029e0f4419983eb044602f202cc15302aa0cdc00f80c7145900860a9815500b2020406880cf145a087401089af0c0e0ccc19b83450116283c19a824f096628640ce80c50bea007c063c18f1401031633381f7040e0fa4058408b82a605540c6861b01e2007a040c05907d6020401080cd0116029606289ee8117014404581ed027600d423584a88103016406389ef014a106401a89bb08e202040a240a582a605540a78767006a00dc4dd809d01030d0c052405980b227bc06e89af0102031e1f580c582a2053c229813f0ae102060a8814f010226ec22980f309e6085a040c15102aa053c01989cd08a603cc30f86030b6e019a02cc14f01ba26bc02c80c5006a26ec01b89cd0b6e0202062c005006a26ea02cc0dd135e016450c815102aa053c20e80c9018e28ec062822d10721dbc01a8037014e02741a183b7064103160a98155141e00d40c089bb030a00140d540a5866228c41b8809b86ce069202cc09b018a03f451f813d0276031c0a880e101be016407c810708a20d8c427885314760f642a288548137280401a815102aa053c06e8101006e26bc052876d145a026c0c788328203163451f83bd029e037401b84510212029c08d811d0202)) (q (ReplayFast.packedGroup 6 0xb4c6508b67075e10c43568a9b01aa0cdc0c480070039018600c80cb00fe01845d48b8d031602ec0c88ba5020b31c463d85ad02ee055c10e81b50976193428c40bb8a7e06ec351819118e231ec0c58ba5017605dc5d1821d0456041415587830875018603f80cb17522e340868061027d043603f80cb17522e340c88c7103aa17c420e810c83ab069c31b818b027e2e8c5d786ad07660cdc54e8113153d06c60fa82df152504160ea8b68817704145d5818b0322069c2658c710c6e2e9418a8157093202ec16a821f153e27ec009413f832231c4086cba30e5e2d7a082c4df0321032e00c807f019604fc0828ba9171a062c05b821d040a06c4120810d072904160ed8ba9073a2e340c580b7043a041410041db84a6124420582aa83ab17ac1fa8b5e827f032c00c80eb8be20d1c1f5833106e203aa084c41706960d1c04187b500e2027c1cb83e9064204041d0870081d709d427081a4819713a45c6401980322e9a009c18b000e0cf416f801d019613bc21b81d50025006608480eb00fe006413b813f03b60a3c5e2413f84b6105409f427797220f9419783ca827f0f841ee83cf04ee119a08fc3e5143a096c1e5813f081a047a188cbb5178e2a5c159c3870765006600c83e5143a113422f845b03ff08642888320803301fc08480eb00320c440ff828f07ca0f2c1f5819103d631ec33385d905650a3e5da8bc70eea2d8a05dcbbd152a0a3c5dd4019972a2e3c5c88b971522006405d83cb064a2e62084c0eb00fe04241a98bcb176e2f343ba820d16ca10742f8830915310d4e03f83a708220d4c1e583dd04ee1a521d3c07f07131044200860703660d4a084c399172503ae5c68443174e01fc07581090711028e0dc80a28213062c0848bad074e10d610e80b6874f0e9c0d8840302e904260c58109175509de253827687132f140edc19118f60f9450e83cb07d610341948467066e076c190428f867a10d2075c07f09d212845d68ba5051e113422f845b043212941f5840301d617940d98321164a0e241da44a5864a0f2a250cbab1752062c084c51d02da2b7c5d2803302122c9224cc18b092f2e94283843586ea10d2221c24700fd02ee354869f06ea02ec2bd8b2300662b7221dcbab175a2c941ba80330af62b7a1cecba516be0fd41ce440b87d60e765d28bad069f18140dd42cb826e0dc41dc42b583120ad2159ca871542004454a424787322e9a030c41d0d5a01841598247059507fe5dc8bcf16ce0d3c54d407f80fe2e7a0afc10f0c821aa466982df073a081c10e81ff050a057c2bf4197808a0aac017843b083d00be0cb802e87930a140ff43af868e138a14cc08b07ca17c41288401081607dc30c819c83d307a4045402f808a0aac257802e84ff09fc1f28a1d07960554202840f08ce134c0ed84850642165c1a8427f81160f9450e81db0796102c23340ef87e6139c077418d831a02da03fcbb1171a01fc2508ba904fe0644087818b18f619045d5859d174a2b7c01684be84ff2ebc5d481910316137c223825d066e0cc41d78371043a0694100835f040e0c841e8807480ff2e3427c807f04fe0a641e4818b07b22edc1c08496879312645dc4299979e110c5df427f84fe06446388299152a08b42644299800e0a64252427f95360f245dc407f89d22e9c5d78ba90322062c2b08c7109be19dc2758bab0a3a12b45af8bad043a055c31a807f036a09fa27ccb8d175206440c58c710cee106a274ca9309cb043c3208189000e0e74364816e89c70ccc26ac3eb0d65132618a8a9a897f00cc592441b88362e9a05ec207017912b618a8ba8895300cc56f44a5978a2f1c2158bb489432e8c5d78499845a0ffe1ff81ea892f2ee45b0818b046a02da221c22d0883062c05b443987d60e4a215c22d041a062c31e441b8a462d7a1ffc6670bc50f260c4822d016d0e760c480b685df0cf423040cd81ba0aac01982ef019a106c1ce415382a6059438181828757062408780b70c82087436382de869f08341a7430b861619621d4c34704e50b261c382c8832f196c0cb85da84e7196c2ed83a9032f07b4139819687530aac0228419005d0e9e1e783cb040a157425383a70b5a1a521c0c3e50581047e242846680ff06c41f28a1d0b2e011403f811f097d0d3e003874880f701ec0a4434387e60be2071c37101c508661a78218865f0fac1e6844d172e1794591803306022b7200cc18d07d610542088b5d172208ac19e8018864b16b4159844304ed0a862dc8302812f10ac04b420b8946125a04bc499064a025c15083fe802716fc106820b00250cb6255819c863b32dc0bb431986ee2c92178cb1506ee2dc2067c0bf019d023619e85c70119041e1758107090d0bb6004838084ef155413b855c85870ec40a242bd833e0bf434540a9883a034a045c3e50c6a0c841a3840107ca102c209832106860cb404580a903390aee220843b079507a6209833508260ccc18c81e907910abe603878b1749024621d8439012102a624280a885370f84235427b8a5a1354157425186860c841d585ec813f105c04f423998c2318c28e8c5e846f1c2c0594219869a06720dfc45b0c3106ae0ce81b3081e0f3a054c0b3015202ba0bec1b1053505d6102820103561c3c2ab415183462bc207fcc2f0b2a30aa071c08d0b4e032e0c684ec815309ec197407384ba194417c404d852a) (q (ReplayFast.packedGroup 6 0x2acc0b98107021230a40dc837b16e61b040d086470d9e3092084c3a9189e088c62a4107820e30a41bd813d16e5041e0b9802f07520cdc6288c530316097203bc1d70212114c0f7837719561084191800701ce05cc11a81f319520fac14a8233157a2df40a487b904363124175810700ee0bda14ac00715722de41558c43043a0f9c619423583ae042422981ef06ee32ac210800701ce08d41568295155e124455e4235846a2ae2156c32316ea2df40c58233020a0fac1f74295864605cc0a4821d005e0cdc17386930bc20c5461b8223181508d622981ef02e62de41bb802f066e0b9c346869f0d490526155804500721c4c27b84af0292107c17e839484671edc244847c844708cc1b141ef86ee0c3a0b4c6b70a8e1abc638867b02d219aa0e3c5ad0f02162c241842c8213042417081c70a7e301c229801b1446306460f8c1b0eea07ac0b08ca1051a09f41cd83650ae20f4c1bc8222838f301c6108c1903160f6460f4109846a0b4c2d680e7038e042407081ee838f12442d6817304820e540e384890c1e1eda0f7c241086a0e52084c34b068e17c43c98331052a0a440848175055a07bc26e42d388420b8460e423583ae0b4c0eb8007001205cc11a8c2115f60b5c55e423583ae001c2298173046a0bcc0708ab51576058414683f104b90bce07383470be20cc401c838b0e2609cc211423582e63064558818b016e087411a819716e10b5e1a383a905ab17c4389804685a710840038173186630746228ab903160ea405b823516f1094e0c580a284231a8c0dd408d98522dcc0dc836304a61ae410386cd04222aca035c18b0d9e02341d6864b15660fac16b806b0f710b2e1038382809f2d445a1804f16ad0b0e0898c2483cf192c0f3413182621672154c66d0405061e1b382a882f70d9c1ad404f8316013a068c22d02f619ec63e866b0a9e061c06842a18abe156a147c3eb043a0c72140cae1000a2a92123c23507f60c7211bc3d1077e08da06cc4ef07660362122c4e514d902f606e81970f76087405e41e78316079a119c2530421083e0048ac683d300240038a6c83cb083418441d580122bba0cfcc190227062c0b383690c961252088c33d0879037e12881c881770fcc1a740a98662011c25584d7072d01ee05d8470803302a45c6807b01be00645af8bb302262e94088811587ea0eda088cba5174e04445d683e5143a0f2c226849f02c62c92089cbb3068a091c228811304660e140ce81b10012001c56f8a9306da05142d8411397522eb40dd86b5075e138c5498337031e044c5d540a9971a01ec06f8019015204545af819f174a05740eb8319001212a20cfcba9175607cc0cf8a93068e17c419883eb06e20a2c22684b708e21bf41ca85ad1759067e203820d175d045606f8115003104de1f283cb143a1034201845b036608642464115974e0e245d28115175a16b43bd807f164904561c48111974a01861ba806104f902a606f8019002a2e8a03dc01901be149c5d380a917660ee403d8ba506320dd43048bac81532e34395818504b22eac054810f0c8216740668ade815301ec5d586cb0e5607940c282591752067c24b82810df22eb203dc6cb04b204dc20e80a90aba0bcc259807a81bf2ec40ea80df041e2e8a06fcbb1022a037c12281d5003204445d341db87e60c0a08acbb101be076c08a8b8c83b707540f48ba70e360c7c0ed41e983d22e4a122c3bd048a0edc5d9422f87f6085e2ff81ba822b2ecc5d58baf0b2a2ea42b081bb0322043c0d386b509be190426383af09c614dc549833706c104361fb86b281bf006408681d501be2ec45d18b8d175e08345d281bb0da61a44351821d005a060c59281c5087503a61e881150f5d037e06f8bb080570d1c19885f101ba00ac02f84190585037e08681d51746037c5af83f7045e03a206fc1d517462e345d7820d00322ea42b080750c261b4c06f83d1050a08742c9805f0306163c10b833501a601e42434277800e075a0edc33703b509962b0818f09dd076e5d18baf15262ea42b083b3031e14ba0eac019021a2ec40638b5f07ee0752086c019021a2e9c0ed811117462ec4107cb8d16be2ebc11783fe82230f9408841db9762031c5af83fb03ab01bc074410d974a2e9c0ea8bb1087204320eac019174e0e4c03483eb043a0752040c385010207220eac0e91761074e00481d683630a8417f4199841a001c2b5867c827f0ee40dd83710d6a135419a41338266183417f4125841a059c33e410d97522ebc20d8551174503a65d482f9175d03562cc819081970dd41dc40bb843a1b4a03fc16300c3113450e4019973e00641de807f0a7e032c030846901762e3406a818b032231c40748ba30e5e07ac6508667032231c45d986b307d604342f1821d05562d7a086cb6b024a05da074c0d5034e18dc0c88c7103160664188817702ae03a409f8451025606c446340e985aa27d44f98bc1177e2a5422882df0b820cf4132820f03a61c8c07440d5972a2f3c5e88bb9041a11440d386d303d618dc10e82d319422d9c1e283eb05560ad454d40bb80320184065807f01aa043405d413f97a60ecc551410d83d6328408683af176504360d3863717462ebc1d98a9281ab01fc00c80cb00c202ec5c78b9d032207ac6388ca1075e2a4430d822b05962d7205dcb95179e2f445dc820d034e1b4c0f580ed043a) (ReplayFast.packedGroup 6 0xcc57880090225020604080df183100be0178097002204cc50e844d0602303204bc02f0022025c5ba811b0012079c3518a1d089a05ec5bb4097805e109c0088097006602940df83e50246165c122409781e2062c213803b001202940df812307ca02b4059402f805a30240168b73005e025c0408011005a30a40ac8011092200dc01680a5017a139455940bd801200ec19181730179025e04b8081805a3092017c02f020a02040bb852316dd05de0178105180e02060088177033e2de41c78341057602020cfc52302ef00440dc8009033d0416017802d1852305c5b98011071e0cdc016879f185a30940c5825d185503460198afe805f0344017801101be062c280803303662bba068c02f012f0044016818b00662bc40b68c26805f00b46128b750a463062016c0110f520024017802d01e2062c01980370032025c2298afb009a0342078c7a90012033e0c38010805b00bc00881d70012001c019802d019d02c630980f0805f05dc0038009005e00440e481b9006600440c3818b15f202c401b801f0032114c37d804d0d5e041457b41c9806600dc536808d0031061e0198af282ef00440bb81c9181505de089801100662bcc0bb81871861072e00881c982660b340d18c0c805f072401780110066066e0e98aec805f00440b981cb0316044c0048007023600cc0cd8a6d15f200bc19b804d06162bdc248801e8397072c00841d987e609a20e5cb750066066c579800902ee076c11f8c370d3e12440188c32839300440b981d70012001c0e4803302360ea453641c983ae002400881b980662bba0d9cc19183a05b460d419b88a605de01b801882d300240acc03315e105261f983490ae104ce0198aec823700cc569401f80662bea008c011003200d400f40bf8c262ce200fc01f00c7083c0eb401f802200640eb801f006a00242818af0803f018c0eb80bf0022006401a80090ae6007c5798afb0316028c068caf7020a064205fc06303ae004400c8035000e002405f80cf95de2bcc5368afb068e1ab457c877515a502fe004802d95e6062c1ec8af8803f0ddc1f9802d1956007c3478693089e199c13585e101a1023e01a8aee80d700d400c404b849617e400186eb06ce068c27f8171009608340474063802200640eb8063006a002457640638022006407e821d0882004400c81d7001200d45794053862e00b2027c453009b0dd413e403186ea1a9200dc3eb0ae1004600d80310022014c2728007031201340b3800304be192c34983e507960fac02785d9020a2d0433d8b5480a700441918031003605cc03581d700120f9450e806107960fac05f8053080606cc0ac832100c60ed2029ca1d08be0f941e581bf0c16109418d84d704ae014c15340bf95022b2c09b819a81630fec324406b8062006c03580bf14f61c641f2825b15060f64542406b803606fc01880e70ada046c53c404d86ea04ca008c2770062006c0088009009a29f40588a6a809b00c400d80df001205cc5a38ac9037e0f9450e81370796117c5a583eb04322d24017864916310046018801b002229f438c8a7f0a4629dc08981dd14f50046018801b01ce0134067806b073205a40a4816703ba19a40c5801116a505a658b8b1b164210ac58f40cf837e039c59f8b470316077458c80dd07be06ac26680cf082a2d2c116863d041a2d22026c01b01be00c40264149968a2d0458b818b06ae19da026c113168d00c600d807f03ae00c400d8009000e0f94558804d14d902c61f2804d83b20dac0e44031803606fc0a4801b009a02c400481bf017e00c41f28a1d0796113422f83eb04320a64190835f02d2049c11580c30cae18420b4cb83026e2b52018c1bf03e614fc1f28a1d0796117c10c82990642109426b814d04ae00c41b740b1844a013202ac44d059d00c604980b100aa09e4018404d809a006c0df814987ca28741e5844d08be0fac18982190c45046e0b987b9005e103c10c404d8036013406fc3e501bd0136603801b02e602fc0df83e5143a0f2c026844d08be0864190835f00c630640c5811b076a0984212858709ae136a08dc35b0d3a31c435f8c1c817f05cc0df802f07be0d340d5406b98ea104c06e806b08be02fa035c4130f71006e0358b3300d6075c003801b14f1025e1f981690ae1006e04b806b02360c8c0738453139e006c59a818b01e209f405b8775043a0524178409780d6075c0038a7900d6046c597845304fa06440f5837106ea31c426f8ca10df615c41f583f3012e05dc0c586cf062a13b40da821d0a360aac28a8b1c82ef2d541118b1a81e3058413e8191051a0e6c1b98c7b08e603c419483ed0925046e0358b31011b0d1c2da407787d608ca035c07703ae001c5598077011a05dc1bb832301ce01ac614811b185a053e11983eb042d01ae0dc814f16e601ac612417780ee02340b98c17068e3094139810798561dd45b9408d80ee075c0038ab300ee041c1bb808d02ee0c8c6168c09184a16b4120823303160a3c1ca417780ee041c073811b86ee0c8c0b98c250316091c5b98149005e087419b8177195a0b9a046c077020e05cc0e58323039e046c1bb80e7185a30246148223049a02340dc86450609046e1bb8c29184a06e408d806b16e5041e03b81d7000e039c0838ab3182e0d1c1c28331007204f62f8838b0e260674084c14508d5041e0eb8077000e)))) (q (q (ReplayFast.packedGroup 6 0x8740198af105da30aa044c4cf01120d6204dc01f182e00cc6148c2715e20dd404d40cb86ea15ea056c04d181d007e00f80370032114c0198c1b06022bba02ecc1b009f122c0968aee803f005c02781c5003e00be2d6829e803f112c10e81c5006e0064229829f0b4200bc61f816106ce007a017c3f3005e153a027c0370032114c0268c3b008305841b3803315ed00fe1f983f515b5005e01f80170066074c578403f97ba005e01b80c9002e00dc01f80190082112c12780150066013c22a805d18422dc45778009071901760db801f02a62df2027cc2302922c4c0a98b8a808300540208455009e308409780c716e1013e0db80cb18890106020845318ba04bc0638b848083114c0a4814a807f00dc00b80150e7600fc0bb844b049e2f6c08a8b6c807f2fd40ec8bee802f00dc064804f006e05d4234805d02e604ac019803f0a02071422585ab003208740c28017180e2bb400482a516de1b2c0a48c12802f115414381fb05ea1dc448886690cc2127416d81bd0a521ad431b865f01ea159c2b4801708ee10a409c83db07ea0b74577804102cd00fe01b8175006604ac0278019007e303c0658c06807f11a4069803f03a62bba01fc53f007e02b457b403f850e115402e81730012059c152863f0cd21c740bc81fb0b0215fc104821d05b2060411d81850cea19cc2ce85690286098c01f847a81a70a1c22a81a1183a308409a85a30b9a0fac4ae80d316e106860d0800902922bea0d0c28702ce19a40bc82070342052462241a1850e11541ba815b0516130435084f3046d013e01b81750066308c5d98afd08a600241528b7f009e18240ed8c4c82eb00dc0ba8033003201cc5708aa50caa00140014175806e068400c817517b5068601b8be917b22f9c5ed8b8d07e6040c3ab82f481a712d41d1825501a5020e0418c08832b020c5f54193825e2dc20bbc10317b5013e0278c4682eb040c5f48bd90896182410e86d516d9054e00482a482970134633411d849e05d42cf40678c86019a056c375015904660168bd682270a8429c410b879a12c41e7410397c6018408141078032114c13e410397c22f741ba81bb0d4615ec01881188203048c64640e3867a038c19340eb800a075a068c2e1154503261708018804f09dc01381d681570f4425e40278012020c0f9802705c2029e53680351525027e2b58aac80930d9c024409d85c201aa046c03314f1020e0458bdd0106022c0f9802717f62acc0f28c2a8107065404581f3004e2acc0cc8c2a80f70e1c2ce407380e6006401a8347004e0cc41b88aed01363032028c347015600aa013c0eb004e05cc1d48027011630940838bdc804f01cc00c80c9068e01ec01385f106620fac1b8835517aa2ff4004804a80570d1c04585f1013a0cc2013c34706660cc41f583710056009c226828a804f009c01b834706660cc42558051013e05141cb811d01a2070c284814b019a0adc0854051804e0d2c01b834706660fac198837106aa12ac12883b107a2020c02885050782064c37a80a702261ac40a9810b0d3e0a4c2bd8c40805700ac046407b80e600640648177068e022c199833107d60dc42558035006e2bcc57a835515c22be457e820d051601ec226810300562bdc21183850e02051408040c980e603241a3808b17f62f74198800906e230ac613857b041a1a8c33e40c98192022c01a8af083070d9c23f409d8956011c26b809c821311440d840d1823a02ca064c08b174d009e356872b04b2009c218409d887e134404e408d81160d1c1998071008e1c4c08140798e7609a2038c34701160ccc19884ab0102108c03c8071030603240284073811a022c604808b00e600b45ee8c2b0e5230ba039c34701a20cc41c2838f01ce00e419984ab06e2022c1a3833316662f746128bfb185601cc6168109013d01ce36280730c2609f40d081b50c3903460458c0901a20d1c0458331184e0dc40e881b30d3e15ea068c08b01a22ccc5fd8c2917ba094c61240d181160d1c0738333066212ac2a0839707f2119426b82510762166c01c802b014e020c28281f9008e016c0c9815305720b1c0e6858f030608745998b7301a230ba0dcc457185d06ce0458158815b02b41f585b2833f0374049419581162f720c6c03315d505fe22b81e082f72e7c0bbc03515d505d610982bd0301022e0458169943a0d7c0b2c44d02c1044e0a5833f05f60032082c1d7000e2afa078cae9000a2aaa06fcbdf031a2a92068c127050e115c3b840cf80222f62066c1650382065205ec53d0b2101ce0c1817f043a06140394075841a01d2056c457053a0a1c350866704ce1b6a04bc2590199024626282708103135c048402f8f1e15c2016cbdd002303c401681d7001200bc0f980110102025c1f282c10235025e004800707850206004877500662be2016c1d7001200b40ac8010805f00440178081001204ca040c081005e04cc0084081805e02040c582cd06d2068c2194081981600be040802f0022025c21380ad00120c8c05a80610066287422f83e5079606fc05284f102462bdc0a680b3084a05d40fe81c6815b044c0678097084e00ec05281bf07ca048c05982cb1861025e008802d02d200b41614081815a025c00880810012037c0684081812e072c04040ad812e00b46044097812e0044056800901be06e2056c1130101025e0088081005a) (ReplayFast.packedGroup 6 0x40dd86a308f200fc01a8019029200c45ac403f807e0d3c565407580f600240008075005101ee03d8007156501ee003800100f6024c04889ab07e6118417281bb032210bc54186910d6a111c53f83d506561acc36182b106720dcc28740938176024600a8a8480f7000400a8001000e031c0298231151d01c61178c2c80bb08445c4815b170d00861bb802f058a3192006c1d7001a000400a8c171842000401080070082017423c8071006a02640c94071801200a202ecac1158606ec35a80c7021a2a32020c04715610086000805d03aa2cc423c8035003206ec02086a30d6a0082023ca1b00d208f407a400d83ae001c0008015005629e400080150056075c003800d008e01c45594047800200540158007008e2aca015c0c7005501c60038009027e29d401a80d0808f00041c28015000e002402380c700d209ec10e823d0b5e13ec0388083151501c61c28007001229cc0a28035003216d424d863b035d00360eb8001002a001c03d800d00e22aca03dc1d70002005400680710012001c03d408387ee07ac13a80d51976328406180c1078a049c137846f0032036c01a856114e101ee55c8421014d00ae015834705a9011e1c2827b0b5e01a411e8a1b018e00ac1a380cd006a011c183829109a211940484071868e02a42f84063802a0002006c001023a167c12786fd039a003402240218ae20d741fb8c5a800300040108b26804f014c5f3402181260004010802700932fa42988bdc8043009c03f8001004e040c19180490322111c0dd86910ae6040c280832317ba00845f38be501062f7a000c00100e22cba000c07100c600d400c8001167a0a1c05f4001804e025c000807b00c5025e038802700c600d400c809701362d3c14386131699026e01a801908a60c8c59e89cf00420a1c0584097806a2ccc00c832308a6025c02481d91675025e00c8453009a2cda031c06300e301c4049c07f004d01c60388093181201d4013409380e2066a041c3f308c20b941a186810d860cec19c83d506fa143a038c02700fe01c203dc32307ca287409b83810796117c389842480e301c40eb8009004e020c03d8af0810701c40eb8027010601d61bb807481070ddc1dc800915f901ee1bb827d006a06e400c4075806a041a038c027064601ec038804900e901ee0388001004e01d41bb81f10646073c0e881bb042e069434f869107d60d7c1738035066e006419086a5044230945b98c29184e0a0c28e874c80eb0ddc0e881bb034a1a7c348835f05ce00d419b801906421a941e88c25185601d4616407183ae009c19180710092002403d8af480e3075c0008071004d01ee5788af315ee0dfc144815d036a1b2c5694071801201c4569824300122bc457d8af315f2067c10680e880e32bc457d8af308b22be202fc151184d00060eb8001006a07a2000c05f08da017c597805f004e2abc1bb80011815018619e826480bf075c003806100be29e2030c1d7000e2a4a02fc1d7004e001c1bb807f15760c8c5598453009a32ac55c8abd0d4a01243508445025100be1bb829c804f009c5ed802f006a009c00c808b05c20652017c0730116009c0178195154a04240028ae0805f009c0178be8804f009c6038027005e075c0048aef006a0abc3098c1e80bb001c558404b88920d42013c0270116012c0398aaf1812001c084404b804e00bc60a40498b5a10241198721018a18b426c84890d1100be0178c07005e2cbc6058c11011601cc5578c0917b2012c00c803515da0124606404b831e001c22980fb02ce101c18185330dca1aea017c02f17b601cc552804b003200d40758ae08097022c1708bdc805f009c0178277156100be0178c1700962bbc598803518322e942108453183a307c106805d0486037404b80930156308202ecc1f1832305c5b88459184208cc39080c50e260cb43cb404b804e002401d85730072039c0258c1a808310845c0402f805e00ec2818038805f00bc0458aef183e04dc0cc8ab0805f022c1f28a1d0796113402f85110c15009601280410266009401780090b5606140988c0c8083005c0128a1d089a02b2017cbd9004b005c0018025005e28740308c3b089a0102017c1c5005d009603880250896087401b80830031009601281028007000c0198aed03a62f62001c003002e022c02e844b0b5608740c2803317b62bbc004863d041a307a02ec003002e022c0198c1d0116017460c401f81162f6a001c0170006071400f83810386174200fc01f000600dc00b81c500661b74183830d037e0402001c03300f6040c0878af70012000a04ac1bf0356025432d407b80c2005a00fc01f006e006460a803308ae30341808aec803f026c2d581850896087400f803700f60062041c1df00660a1c041407b83be0a1c0198c4100f62bf204dc017011600dc00c80711842308c60e82af02fd01c600f80370032074434f80330106056c038408398962bf4004812480e3310c57b8c3b09020a8a00fc01f004b112c10e803700321e8c0ef401f802e022c0bb4017802e007c01280150105009600f8017013600940388c251852309c559818f02da056204dcbdd003f005c01b80c8802f007c00b80d30136112c1c880c7043a305c5b98c2d07f6309417c8c2a825f0024003802914dd04b62d082e90a9d03d605280cc81a7007c604809b003e2f742d581850896)) (q (ReplayFast.packedGroup 6 0x11740ff401d87ca0f2c1e684a304fe119c269801c8037006c01980070036008c01b863507ca022c08f803b081e101450e839f08ce0214190402986420a9c02b87048047006c0038037005e001c1f2801b006600dc04583cb143a0fac206839f08ce0c842428337015e008c0f181ad02560abc245803d15dd004e0f180128037001400380290036134c2668071006a119c50e401b8052001c00283e5003602bc03880350242010c1e58a1d081e119a021c11f0077022c50e81550c6900a600383e500520d340b483208073059450e4029800e18d40458039007600d4014403b87ca100c2068a1d03ee0674190848507c602bc18682bf0046016a01cc3e50116007431a802f00722874190845d041500e602b836f09a2123c2cb8424805f18d404580298702055450e401d87ca0f2c50e8403081a067422e803880370f94045804b0c6a0c841718a1c802706440d381610026137c31b818b02d613b40b7804309ea2c12009cc5906022c0a007c6370b3a29b2003c05900be012401481a7021e07ac0768637098617846508007186230346208c271836062c39780ef062a055c3598b77043a089c10f83eb00260aac55b400783761a8c0d3863700be01240038c2f182e30940c5859d15e200cc5998035005e2e9a003c02900be01240f58ca1021e17840d38637000e01ac0c5859d001e069c31b818b0b3a07ac1338ca1021e151c2f084c708a2006c18a811502c6087400e80ef0d660fac155805516f500760998b2e8037301c60f86ed0bc60144610400f982a2bf4397831516fe087401a82ab00362eca003c1a70c6e01c403980630076018c0708451022a058c046819118f6043c2f081a7098618dc07682ef067a001c08885d901c600741f6800f181d00ee60a8c4b07662afa014c05f009205cc08785e1005230c46208c27183630f42288115062a2ddc10e815f156e065c022822306c6050409d817c8053043c2f081a7098e331c31b805900be01240148c17184a28a407f8c2b062a062c032821d0b3a05645998163042e08041eb8116805301240d3863700be00ec035818b0b3a07ac650819118f6043c2f08173005211440378115062a058c10e8075006600dc08d8adf0f320aaa03ac075162901be60f80a1050a110410e82048053308c57e8033167a0ddc014872504462dfa035cc19187211441808163030e2cd201dc1a70c6e01ac01d807908a201bc0b18033075629e203cc3ab157d00ee07081a70c6e30e461a803b156901d6111819680e7307c5588c07041a0ad201dc00708a200ea037c1a70c6e308c60f8ab108a20624003803b8e5a00ea02fc04900be01cc037807181c2069c038863700ea00242ce843302dd01d65368aed05662be2037c05f009206ec0398035020a01bc13b8abb0e522a4a037c56b155d018e13b8ab480bf0124031806f184e30bc6158af100be0a8a038cab518620b24579406f83a604fc57e406b81c216745798a6d15fa2be416f8451040e00ea031c049006602746128b330316028c61484e5156601761a38385027a0cc2024c04917c101565be8051843a06ec35a859501420f142be81f507d616840894049800a00dc39d8033007f05841b38ae0807702dc050821d079100a66268c2f00a6308a013c08b0215009604580d68033009400040038006000200bc0170001003e0c780d8800b2c9c00c8005001e2f6c04e8049004e00ec04e8055052e03f401f80290be2113405e403b813a00ec024c073007d00ee04e80c9004e029414b80fd038e00ea014c02904f9010613e8161051a0dc41af83d10c5e0c8201dc21d00a2037a015c2970551009e0138be880530dec5f14027827e2f6c007c029001e000408c80270052040c191814e8053003c024401997ba003e03f801e800b2f54000c00d164e000400780150009003e007800d003d003e006800100320034031822f17cd00160068b27001a2f74002800d17cd00160028053005100160068bdd001a2f9c000800d0056003c01a8005018e2a240758ad0800b00d41fb802103ae03c408683550d5e0dc41988337007602e4554800515c900ee553800515c5008607e8297043a04b4154400f80020084015800d007200ec0078019818e2db2007c01907ee049c020807907ee02d41c2806904f608742d780c3010613ec308800f06e21d1a010c021001a2c9a02acbe308420062020c3f7003201bc1684029801a2f6a010c00d020600040148021006a003401fc28103ad00a60158bda804300340818bdb001a000400c8021066a0dc434381a917ba2f9c0728b6c804300341f58bdd08c62f8a006c001002a00340148020801b00a4006808b16622cec0dd80f9066e1a8c1f28a1d0bbe0c82014c00d00fe00a4000800d002a00fa014c001001a00a4020805d00aa006202ec53f01ce09fa020c08b03ae001c020405583ae0024045808e805300a4006403f81163082014c08b183a015450e40218002031c58a400d801a075c0148b330002005400681d7005201ec000803f008e11e40978035003206ec3518021005e2e2201fc02900f6000401f8479025e00d400c807100b9008634886a3004100fe03d80290002286c1918479039e04bc01a80190c8a07c45b98127045e0ddc11c8888805301ec004800100ea0054000803f008e000423c802916b604545904029800205240358028807f) (q (ReplayFast.packedGroup 5 0xc40bd40098002001c5fd81bb0d461a440048c05001600cc01b8aeb173e0d9c37b400b8002000c5fd8b2b00a615bc03b8c0280130004003800317f611442988301031a0032003c00117f6001c57580090eee060c6028c0102e20b84103820d173e16345fb400780022fec0dd86a3000e2ffc016803306ba2caa003c05d013d000e002802300030014000808b17f20074002800117fa00cc0008aeb06ce00e2000c0010032002c0018001802201a41248007018e005401480010b56071400d802500fa07b4009852d0a2e08a407b83a48037001c0008069018e08f40238033037e0294017812307ca02ba009c4d3099a119c013400b8116005400f40078116001c60e8c190056022c60d8013009d001e0818035007600f40008019002a05cc0d384c3001600840308ab9006e001c13f400b8032004c00a800b1436021c026844d00d9002e0d384c7001630fc6208561003609b430681e08017074410a851d00162bf457d85a306ea142a01ecc43187a004c0058af8807700f401d8005003900f60028bfe807700cc01d800500162ff201dc00515d500d6619803503761a8c0198c3101962bca01acc3300ce2cd2006c00d1655009601283ba805f05341fe402197fe0054622401f980e007c010808b005e2bbc0048125183d00be010803300190086010808b005700145fc40218056001401081d315d500860028020805b00d45cf402b800a2f52012c08b02aa0092014c3c7028d008e00b8bf8804300cc00ec07f1655006e1428203040a081c10e865d0aee11d2009c0330001004601b8000801f005c5ea400b83460d9c0444007943a117c0df83e50796022c0198219010202540144005800e00440028503171a022c50e844d07ca0f2c1f5810f0322150c63d80f317b62f7c5028be10f521764194832b02c20c04005833b06720dcc1b284b8800b001c0088005001e00dc5c682e10059003e007800700222f6a007c007001e00b4008810303761ad40098be707e615c40108b8c802700442d6802b00262e32007c00f019e001a007c00f006e001c0088b8d003600445ee819117ce139c5ef401b800e0044081802d0027114c020400f800e00440024007801e00cc00383e5079a0f2c0078037073e0c8419b83eb089a022c009819118f60ca401f8bec8027001c1f283cd0796128c007803708ce12140598207073e0c8419b83eb089a022c009400f800e0f941e683cb001e006c25183e50642123414d82e30e2e119a00dc005000e006c1f283cb07d60f34226808b066e064463d83291832306c0378c22801f006c00e800509ca069c070800f156d007600383e507960f34251844d003a) (ReplayFast.packedGroup 1 0x10006001400740038002005c0028bfd000200245ff800700062fec0dd86a30196))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20763 : (runProg 6 (evenMask 217) (s20763,get4 s20763 0) p20763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h53 h57 h66 h67 h73 h74 h85 h98 h101 h114 h115 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u114 (R u113 (R u98 Z2551 98) 113) 114)
  have u122 := (R u114 (R u113 (R u98 Z2556 98) 113) 114)
  have u82 := (R u114 (R u113 (R u98 Z2558 98) 113) 114)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u5 := (R u69 Z194 69)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s20763 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z5001,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z6353 u21 21) u82 82) u85 85),(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨Z2217,(R (R (R Z7575 u21 21) u85 85) u122 122),Z2217,Z2217⟩,Z3382⟩,⟨⟨Z354,Z5271,Z354,Z354⟩,⟨(R u96 Z1457 96),Z6744,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2376 112),Z3616⟩,⟨⟨(R u69 Z653 69),Z5479,(R u69 Z653 69),(R u69 Z653 69)⟩,⟨(R u96 Z1646 96),Z7002,(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2787,Z3852⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5823,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1997,Z7366,Z1997,Z1997⟩,(R (R Z3131 u53 53) u57 57),Z4911⟩⟩,⟨⟨⟨Z184,Z5035,Z184,Z184⟩,⟨Z1363,(R (R Z6457 u21 21) u85 85),Z1363,Z1363⟩,⟨Z2237,(R (R Z7658 u21 21) u85 85),Z2237,Z2237⟩,Z3445⟩,⟨⟨Z404,Z5336,Z404,Z404⟩,⟨Z1519,(R Z6790 u122 122),Z1519,Z1519⟩,(R u48 Z2411 48),Z3666⟩,⟨⟨(R u74 Z715 74),Z5582,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z7066,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,Z2864,Z3874⟩,⟨⟨Z1095,Z5870,Z1095,Z1095⟩,⟨(R u48 Z2044 48),(R Z7417 u116 116),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3211,Z4932⟩⟩,⟨⟨⟨Z264,Z5070,Z264,Z264⟩,⟨Z1390,(R (R Z6492 u21 21) u85 85),Z1390,Z1390⟩,⟨(R u112 Z2279 112),(R (R (R Z7681 u21 21) u85 85) u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3496⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5365,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1557 96),Z6854,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u48 Z2463 48),Z3721⟩,⟨⟨Z767,Z5671,Z767,Z767⟩,⟨Z1843,(R Z7122 u116 116),Z1843,Z1843⟩,Z3005,Z4297⟩,⟨⟨Z1181,Z6068,Z1181,Z1181⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7443,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R u48 (R u32 Z3284 32) 48),Z4948⟩⟩,⟨⟨⟨Z309,Z5196,Z309,Z309⟩,⟨Z1411,(R Z6676 u118 118),Z1411,Z1411⟩,⟨Z2340,(R Z7825 u118 118),Z2340,Z2340⟩,Z3553⟩,⟨⟨(R u74 Z595 74),Z5403,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1599 96),(R (R (R Z6947 u21 21) u82 82) u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2645,Z3793⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5764,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u37 Z1927 37),Z7296,(R u37 Z1927 37),(R u37 Z1927 37)⟩,Z3054,Z4725⟩,⟨⟨(R u32 Z1221 32),Z6268,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u98 Z2167 98),(R (R (R (R Z7507 u21 21) u82 82) u85 85) u118 118),(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3328,Z4975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5013,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1309,(R Z6360 u82 82),Z1309,Z1309⟩,⟨Z2225,(R (R Z7636 u21 21) u85 85),Z2225,Z2225⟩,Z3393⟩,⟨⟨Z360,Z5288,Z360,Z360⟩,⟨(R Z1487 u21 21),(R Z6765 u82 82),(R Z1487 u21 21),(R Z1487 u21 21)⟩,(R u112 Z2386 112),Z3642⟩,⟨⟨(R u69 Z664 69),Z5501,(R u69 Z664 69),(R u69 Z664 69)⟩,⟨(R u96 Z1650 96),(R Z7006 u122 122),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2807,Z3859⟩,⟨⟨Z992,Z5833,Z992,Z992⟩,⟨Z2013,Z7382,Z2013,Z2013⟩,(R (R Z3152 u117 117) u121 121),Z4919⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5046,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1372,(R (R Z6467 u21 21) u85 85),Z1372,Z1372⟩,⟨(R u48 Z2243 48),(R (R Z7669 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3451⟩,⟨⟨(R u74 Z501 74),Z5344,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1523 32),(R (R Z6803 u82 82) u122 122),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2431 112),Z3675⟩,⟨⟨Z738,Z5597,Z738,Z738⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7091 u82 82),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R (R Z2888 u116 116) u118 118),Z3878⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5956,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u48 Z2050 48),(R (R (R Z7428 u21 21) u85 85) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3235,Z4936⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5078,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1397,(R Z6580 u116 116),Z1397,Z1397⟩,⟨(R u112 Z2286 112),(R (R (R Z7685 u21 21) u85 85) u122 122),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3503⟩,⟨⟨Z548,Z5374,Z548,Z548⟩,⟨(R u96 Z1561 96),Z6892,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2472 112),Z3759⟩,⟨⟨Z774,Z5704,Z774,Z774⟩,⟨Z1851,(R Z7142 u122 122),Z1851,Z1851⟩,(R (R Z3020 u51 51) u57 57),Z4405⟩,⟨⟨(R Z1196 u85 85),Z6096,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2131 u73 73) u97 97),Z7460,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R u112 (R u96 Z3310 96) 112),Z4952⟩⟩,⟨⟨⟨(R Z325 u3 3),Z5201,(R Z325 u3 3),(R Z325 u3 3)⟩,⟨(R u32 Z1424 32),(R Z6708 u122 122),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R Z2346 u101 101),Z3560⟩,⟨⟨Z621,Z5414,Z621,Z621⟩,⟨(R u96 Z1603 96),(R Z6958 u82 82),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R Z2649 u50 50) u51 51),Z3813⟩,⟨⟨Z897,Z5784,Z897,Z897⟩,⟨(R Z1950 u34 34),Z7303,(R Z1950 u34 34),(R Z1950 u34 34)⟩,Z3078,Z4745⟩,⟨⟨(R u96 Z1236 96),Z6288,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u98 (R u74 Z2180 74) 98),(R (R (R Z7511 u21 21) u82 82) u85 85),(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,Z3337,Z4979⟩⟩⟩,⟨⟨⟨⟨Z153,Z5020,Z153,Z153⟩,⟨(R Z1328 u10 10),(R (R Z6402 u21 21) u85 85),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2229,(R (R (R Z7640 u21 21) u85 85) u122 122),Z2229,Z2229⟩,Z3425⟩,⟨⟨Z380,Z5310,Z380,Z380⟩,⟨Z1499,(R Z6779 u82 82),Z1499,Z1499⟩,(R u112 Z2390 112),Z3649⟩,⟨⟨(R Z693 u10 10),Z5537,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1655 96),Z7032,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R (R Z2834 u115 115) u117 117),Z3863⟩,⟨⟨Z1010,Z5855,Z1010,Z1010⟩,⟨(R Z2024 u101 101),(R Z7402 u82 82),(R Z2024 u101 101),(R Z2024 u101 101)⟩,(R (R Z3157 u117 117) u121 121),Z4924⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5056,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1377,(R (R (R Z6473 u21 21) u85 85) u118 118),Z1377,Z1377⟩,⟨(R u48 Z2254 48),(R (R (R (R Z7673 u21 21) u85 85) u116 116) u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3456⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5353,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1533 32),(R (R Z6820 u21 21) u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2435 112),Z3701⟩,⟨⟨Z743,Z5627,Z743,Z743⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z7109 u21 21) u85 85),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z2959,Z4033⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R Z6008 u116 116),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u112 Z2065 112),(R (R Z7432 u21 21) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3259,Z4940⟩⟩,⟨⟨⟨(R u69 Z281 69),Z5137,(R u69 Z281 69),(R u69 Z281 69)⟩,⟨Z1401,Z6600,Z1401,Z1401⟩,⟨(R u37 Z2312 37),(R Z7776 u116 116),(R u37 Z2312 37),(R u37 Z2312 37)⟩,Z3510⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5380,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1575 32),(R Z6918 u82 82),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2477 112),Z3763⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5711,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1869 u116 116),(R Z7159 u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z3035,Z4465⟩,⟨⟨Z1201,(R (R Z6124 u21 21) u85 85),Z1201,Z1201⟩,⟨Z2136,(R Z7478 u116 116),Z2136,Z2136⟩,Z3320,Z4966⟩⟩,⟨⟨⟨(R u69 Z330 69),Z5227,(R u69 Z330 69),(R u69 Z330 69)⟩,⟨(R u96 Z1440 96),(R Z6725 u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2352 48),Z3572⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5427,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1607 96),(R (R Z6975 u21 21) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2748,Z3827⟩,⟨⟨(R Z908 u50 50),Z5792,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨Z1977,(R (R Z7334 u21 21) u85 85),Z1977,Z1977⟩,(R (R Z3104 u116 116) u122 122),Z4802⟩,⟨⟨(R u96 Z1247 96),(R (R Z6304 u21 21) u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2202,(R Z7548 u82 82),Z2202,Z2202⟩,Z3352,Z4991⟩⟩⟩,⟨⟨⟨⟨Z160,Z5031,Z160,Z160⟩,⟨(R u74 Z1339 74),(R (R Z6449 u21 21) u85 85),(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2233,(R (R (R Z7654 u21 21) u85 85) u116 116),Z2233,Z2233⟩,Z3434⟩,⟨⟨Z398,Z5323,Z398,Z398⟩,⟨(R Z1513 u85 85),Z6786,(R Z1513 u85 85),(R Z1513 u85 85)⟩,(R u48 Z2406 48),Z3658⟩,⟨⟨(R u74 Z702 74),Z5545,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u98 Z1749 98),Z7059,(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R (R Z2839 u115 115) u117 117),Z3869⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z5862,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R Z2029 u101 101),(R Z7407 u82 82),(R Z2029 u101 101),(R Z2029 u101 101)⟩,Z3184,Z4928⟩⟩,⟨⟨⟨(R (R (R u69 Z244 69) u85 85) u101 101),Z5061,(R (R (R u69 Z244 69) u85 85) u101 101),(R (R (R u69 Z244 69) u85 85) u101 101)⟩,⟨Z1383,(R (R (R Z6484 u21 21) u85 85) u122 122),Z1383,Z1383⟩,⟨(R u112 Z2269 112),(R (R (R Z7677 u21 21) u85 85) u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3489⟩,⟨⟨Z531,Z5358,Z531,Z531⟩,⟨(R u96 Z1547 96),(R (R Z6825 u21 21) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2457 48),Z3708⟩,⟨⟨Z749,Z5665,Z749,Z749⟩,⟨Z1824,(R (R (R Z7115 u21 21) u85 85) u122 122),Z1824,Z1824⟩,(R (R Z2968 u50 50) u57 57),Z4221⟩,⟨⟨Z1167,(R Z6048 u82 82),Z1167,Z1167⟩,⟨(R u112 Z2073 112),(R Z7438 u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3264,Z4944⟩⟩,⟨⟨⟨Z293,Z5192,Z293,Z293⟩,⟨Z1406,(R (R Z6656 u116 116) u118 118),Z1406,Z1406⟩,⟨Z2318,(R (R Z7782 u116 116) u118 118),Z2318,Z2318⟩,Z3531⟩,⟨⟨(R Z588 u10 10),Z5393,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1579 32),(R Z6929 u122 122),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2482 112),Z3769⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5741,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),Z7168,(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53)⟩,(R (R Z3049 u115 115) u121 121),Z4645⟩,⟨⟨(R u32 Z1215 32),(R Z6160 u122 122),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2159 u10 10),(R (R (R Z7501 u21 21) u82 82) u85 85),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3324,Z4971⟩⟩,⟨⟨⟨(R u69 Z342 69),Z5258,(R u69 Z342 69),(R u69 Z342 69)⟩,⟨(R u96 Z1450 96),(R (R Z6736 u21 21) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2362 48),Z3595⟩,⟨⟨(R u69 Z646 69),Z5459,(R u69 Z646 69),(R u69 Z646 69)⟩,⟨(R u32 Z1642 32),(R (R (R Z6979 u21 21) u85 85) u122 122),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R Z2755 u50 50) u53 53),Z3831⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5812,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u37 Z1992 37),(R (R Z7339 u21 21) u85 85),(R u37 Z1992 37),(R u37 Z1992 37)⟩,Z3115,Z4904⟩,⟨⟨(R (R Z1279 u9 9) u57 57),(R Z6332 u118 118),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2208,(R (R Z7569 u21 21) u85 85),Z2208,Z2208⟩,Z3372,Z4996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),Z5002,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z6354 u21 21) u82 82) u85 85),(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2218,(R (R Z7576 u21 21) u85 85),Z2218,Z2218⟩,Z3384⟩,⟨⟨Z356,Z5272,Z356,Z356⟩,⟨(R u96 Z1458 96),(R Z6745 u122 122),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2377 112),Z3617⟩,⟨⟨Z654,Z5480,Z654,Z654⟩,⟨(R u96 Z1647 96),(R Z7003 u116 116),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2795,Z3854⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5826,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z2002,Z7368,Z2002,Z2002⟩,Z3135,Z4913⟩⟩,⟨⟨⟨Z185,Z5036,Z185,Z185⟩,⟨Z1368,(R (R Z6459 u21 21) u85 85),Z1368,Z1368⟩,⟨Z2238,(R (R Z7659 u21 21) u85 85),Z2238,Z2238⟩,Z3446⟩,⟨⟨Z405,Z5337,Z405,Z405⟩,⟨(R u32 Z1520 32),Z6792,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2428 112),Z3668⟩,⟨⟨Z721,Z5583,Z721,Z721⟩,⟨Z1765,(R Z7068 u82 82),Z1765,Z1765⟩,Z2866,Z3875⟩,⟨⟨Z1114,Z5871,Z1114,Z1114⟩,⟨(R u48 Z2045 48),(R (R Z7423 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3222,Z4933⟩⟩,⟨⟨⟨Z266,Z5071,Z266,Z266⟩,⟨Z1394,(R Z6512 u116 116),Z1394,Z1394⟩,⟨(R u112 Z2280 112),(R (R (R Z7682 u21 21) u85 85) u122 122),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3498⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5366,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1558 96),Z6855,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u48 Z2465 48),Z3733⟩,⟨⟨Z771,Z5679,Z771,Z771⟩,⟨(R u98 Z1845 98),Z7124,(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z3006,Z4353⟩,⟨⟨Z1192,(R Z6080 u116 116),Z1192,Z1192⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7454,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R u112 (R u96 Z3300 96) 112),Z4949⟩⟩,⟨⟨⟨Z310,Z5197,Z310,Z310⟩,⟨Z1413,(R (R Z6680 u118 118) u122 122),Z1413,Z1413⟩,⟨(R Z2342 u101 101),Z7828,(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3555⟩,⟨⟨(R u74 Z606 74),Z5405,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1600 96),(R (R Z6953 u82 82) u116 116),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2646,Z3794⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5765,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u37 Z1928 37),Z7298,(R u37 Z1928 37),(R u37 Z1928 37)⟩,Z3061,Z4729⟩,⟨⟨(R u96 Z1229 96),(R Z6272 u116 116),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u74 Z2169 74),(R (R (R Z7508 u21 21) u82 82) u85 85),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3331,Z4976⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u34 34),Z5016,(R (R Z61 u10 10) u34 34),(R (R Z61 u10 10) u34 34)⟩,⟨Z1312,(R (R Z6380 u82 82) u116 116),Z1312,Z1312⟩,⟨Z2226,(R (R (R Z7637 u21 21) u85 85) u116 116),Z2226,Z2226⟩,Z3394⟩,⟨⟨Z377,Z5293,Z377,Z377⟩,⟨(R Z1488 u21 21),(R (R Z6767 u21 21) u85 85),(R Z1488 u21 21),(R Z1488 u21 21)⟩,(R u112 Z2387 112),Z3644⟩,⟨⟨(R Z667 u73 73),Z5505,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1651 96),Z7007,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R (R Z2808 u51 51) u53 53),Z3860⟩,⟨⟨Z993,Z5837,Z993,Z993⟩,⟨Z2020,Z7397,Z2020,Z2020⟩,(R (R Z3153 u117 117) u121 121),Z4921⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5048,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1374,(R (R Z6468 u21 21) u85 85),Z1374,Z1374⟩,⟨(R u48 Z2247 48),(R (R (R Z7670 u21 21) u85 85) u122 122),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3452⟩,⟨⟨(R u74 Z504 74),Z5345,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1530 32),(R Z6805 u82 82),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2432 112),Z3677⟩,⟨⟨Z739,Z5610,Z739,Z739⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7095 u21 21) u85 85),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R Z2891 u116 116),Z3880⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5957,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u112 Z2058 112),(R (R (R Z7429 u21 21) u85 85) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3236,Z4937⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5080,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1398,(R Z6584 u118 118),Z1398,Z1398⟩,⟨(R u112 Z2287 112),(R (R (R Z7686 u21 21) u85 85) u122 122),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3505⟩,⟨⟨Z557,Z5375,Z557,Z557⟩,⟨Z1572,Z6897,Z1572,Z1572⟩,(R u112 Z2473 112),Z3760⟩,⟨⟨Z775,Z5706,Z775,Z775⟩,⟨Z1853,Z7143,Z1853,Z1853⟩,(R (R Z3021 u51 51) u57 57),Z4409⟩,⟨⟨(R Z1197 u85 85),(R Z6116 u82 82),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z7468 u116 116),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3317,Z4956⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5205,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1426 32),Z6713,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R Z2347 u101 101),Z3561⟩,⟨⟨Z622,Z5416,Z622,Z622⟩,⟨(R u96 Z1604 96),(R (R Z6959 u21 21) u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R (R Z2650 u50 50) u51 51),Z3817⟩,⟨⟨(R Z905 u50 50),Z5785,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u98 Z1963 98),(R Z7304 u122 122),(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R (R Z3100 u116 116) u122 122),Z4748⟩,⟨⟨(R u96 Z1238 96),(R Z6294 u82 82),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2189,(R Z7515 u82 82),Z2189,Z2189⟩,Z3338,Z4981⟩⟩⟩,⟨⟨⟨⟨Z154,Z5021,Z154,Z154⟩,⟨(R Z1331 u10 10),(R (R Z6404 u21 21) u85 85),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2230,(R (R Z7641 u21 21) u85 85),Z2230,Z2230⟩,Z3427⟩,⟨⟨Z385,Z5312,Z385,Z385⟩,⟨Z1502,(R (R Z6781 u21 21) u85 85),Z1502,Z1502⟩,Z2401,Z3651⟩,⟨⟨(R Z694 u10 10),Z5542,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1656 96),Z7036,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R Z2835 u115 115) u117 117),Z3866⟩,⟨⟨Z1021,Z5856,Z1021,Z1021⟩,⟨(R Z2025 u101 101),(R Z7404 u82 82),(R Z2025 u101 101),(R Z2025 u101 101)⟩,Z3158,Z4925⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z5057,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,⟨Z1379,(R (R (R Z6476 u21 21) u85 85) u118 118),Z1379,Z1379⟩,⟨(R u48 Z2255 48),(R (R (R Z7674 u21 21) u85 85) u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3462⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5355,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1534 32),(R (R Z6822 u21 21) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2436 112),Z3703⟩,⟨⟨Z744,Z5649,Z744,Z744⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7111 u21 21) u85 85),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,Z2962,Z4105⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z6024,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u112 Z2067 112),(R (R Z7433 u21 21) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3260,Z4941⟩⟩,⟨⟨⟨(R u69 Z282 69),Z5178,(R u69 Z282 69),(R u69 Z282 69)⟩,⟨Z1402,Z6640,Z1402,Z1402⟩,⟨(R u37 Z2313 37),(R Z7779 u122 122),(R u37 Z2313 37),(R u37 Z2313 37)⟩,Z3527⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5381,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1576 32),(R (R Z6920 u21 21) u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2478 112),Z3764⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5712,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u37 Z1873 37),(R (R Z7160 u116 116) u122 122),(R u37 Z1873 37),(R u37 Z1873 37)⟩,Z3044,Z4537⟩,⟨⟨(R u32 Z1203 32),(R Z6148 u116 116),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2139,(R Z7487 u122 122),Z2139,Z2139⟩,Z3321,Z4967⟩⟩,⟨⟨⟨Z336,Z5237,Z336,Z336⟩,⟨(R u96 Z1444 96),Z6729,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2359 48),Z3574⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5430,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1608 96),(R (R (R Z6976 u21 21) u85 85) u116 116),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2749,Z3828⟩,⟨⟨Z936,Z5794,Z936,Z936⟩,⟨(R u37 Z1988 37),(R (R Z7336 u21 21) u85 85),(R u37 Z1988 37),(R u37 Z1988 37)⟩,Z3105,Z4848⟩,⟨⟨Z1254,Z6305,Z1254,Z1254⟩,⟨Z2203,(R Z7551 u82 82),Z2203,Z2203⟩,Z3353,Z4992⟩⟩⟩,⟨⟨⟨⟨(R Z162 u3 3),Z5032,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R (R Z1355 u82 82) u122 122),(R (R Z6450 u21 21) u85 85),(R (R Z1355 u82 82) u122 122),(R (R Z1355 u82 82) u122 122)⟩,⟨Z2234,(R (R (R Z7655 u21 21) u85 85) u118 118),Z2234,Z2234⟩,Z3436⟩,⟨⟨Z400,Z5327,Z400,Z400⟩,⟨(R Z1516 u85 85),(R Z6787 u116 116),(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u48 Z2407 48),Z3661⟩,⟨⟨(R u74 Z703 74),Z5546,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u114 (R u98 Z1750 98) 114),(R Z7062 u116 116),(R u114 (R u98 Z1750 98) 114),(R u114 (R u98 Z1750 98) 114)⟩,Z2840,Z3870⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z5864,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u48 Z2032 48),(R Z7409 u82 82),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R (R Z3206 u118 118) u122 122),Z4929⟩⟩,⟨⟨⟨Z247,Z5062,Z247,Z247⟩,⟨Z1385,(R (R Z6485 u21 21) u85 85),Z1385,Z1385⟩,⟨(R u112 Z2273 112),(R (R (R Z7678 u21 21) u85 85) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3491⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5360,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),(R (R (R Z6826 u21 21) u85 85) u122 122),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u48 Z2459 48),Z3710⟩,⟨⟨Z761,Z5666,Z761,Z761⟩,⟨Z1826,(R (R Z7116 u21 21) u85 85),Z1826,Z1826⟩,(R (R Z2970 u50 50) u57 57),Z4237⟩,⟨⟨(R Z1170 u21 21),(R (R Z6053 u21 21) u85 85),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u112 Z2074 112),(R Z7439 u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u48 (R u32 Z3274 32) 48),Z4945⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5193,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1407,(R Z6660 u116 116),Z1407,Z1407⟩,⟨Z2327,Z7792,Z2327,Z2327⟩,Z3533⟩,⟨⟨(R Z591 u10 10),Z5394,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1580 32),Z6930,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2484 112),Z3771⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5742,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),Z7172,(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53)⟩,(R Z3050 u115 115),Z4681⟩,⟨⟨(R u32 Z1216 32),(R (R Z6245 u21 21) u85 85),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2162 u10 10) u34 34),(R (R (R Z7503 u21 21) u82 82) u85 85),(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,Z3325,Z4972⟩⟩,⟨⟨⟨Z346,Z5268,Z346,Z346⟩,⟨(R u96 Z1451 96),Z6737,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2363 48),Z3613⟩,⟨⟨Z647,Z5473,Z647,Z647⟩,⟨(R u96 Z1643 96),(R (R Z6980 u21 21) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R Z2756 u50 50) u53 53),Z3842⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5813,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u37 Z1993 37),(R (R (R Z7340 u21 21) u85 85) u122 122),(R u37 Z1993 37),(R u37 Z1993 37)⟩,Z3121,Z4905⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z6333,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2209,(R (R Z7571 u21 21) u85 85),Z2209,Z2209⟩,Z3375,Z4997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z5004,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z6355 u21 21) u82 82) u85 85),(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z2219,(R (R Z7577 u21 21) u85 85),Z2219,Z2219⟩,Z3385⟩,⟨⟨Z357,Z5274,Z357,Z357⟩,⟨Z1466,Z6746,Z1466,Z1466⟩,(R u112 Z2378 112),Z3618⟩,⟨⟨(R u69 Z658 69),Z5484,(R u69 Z658 69),(R u69 Z658 69)⟩,⟨(R u96 Z1648 96),(R Z7004 u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2796,Z3855⟩,⟨⟨Z989,Z5827,Z989,Z989⟩,⟨Z2009,Z7369,Z2009,Z2009⟩,Z3141,Z4915⟩⟩,⟨⟨⟨Z186,Z5042,Z186,Z186⟩,⟨Z1370,(R (R Z6460 u21 21) u85 85),Z1370,Z1370⟩,⟨Z2240,(R (R (R Z7667 u21 21) u85 85) u116 116),Z2240,Z2240⟩,Z3447⟩,⟨⟨(R u74 Z497 74),Z5340,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1521 32),(R (R (R Z6794 u21 21) u82 82) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2429 112),Z3670⟩,⟨⟨Z724,Z5586,Z724,Z724⟩,⟨Z1770,(R (R Z7070 u21 21) u85 85),Z1770,Z1770⟩,Z2876,Z3876⟩,⟨⟨(R Z1116 u21 21),Z5872,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u48 Z2047 48),(R (R Z7425 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3229,Z4934⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5072,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1395,(R Z6516 u118 118),Z1395,Z1395⟩,⟨(R u112 Z2281 112),(R (R Z7683 u21 21) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3500⟩,⟨⟨Z544,Z5367,Z544,Z544⟩,⟨(R u96 Z1559 96),Z6885,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2466 48),Z3756⟩,⟨⟨Z772,Z5686,Z772,Z772⟩,⟨(R u98 Z1846 98),Z7126,(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z3009,Z4357⟩,⟨⟨Z1193,(R Z6084 u118 118),Z1193,Z1193⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7455 u116 116),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u112 (R u96 Z3306 96) 112),Z4950⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5198,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1414 32),Z6696,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2343 u101 101),Z7832,(R Z2343 u101 101),(R Z2343 u101 101)⟩,Z3557⟩,⟨⟨Z616,Z5412,Z616,Z616⟩,⟨(R u96 Z1601 96),(R (R Z6956 u82 82) u122 122),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2647,Z3799⟩,⟨⟨Z894,Z5771,Z894,Z894⟩,⟨(R u37 Z1932 37),Z7300,(R u37 Z1932 37),(R u37 Z1932 37)⟩,Z3075,Z4733⟩,⟨⟨(R u96 Z1232 96),(R Z6276 u118 118),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u98 (R u74 Z2171 74) 98),(R (R (R (R Z7509 u21 21) u82 82) u85 85) u122 122),(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,Z3333,Z4977⟩⟩⟩,⟨⟨⟨⟨Z141,Z5018,Z141,Z141⟩,⟨Z1316,(R Z6396 u82 82),Z1316,Z1316⟩,⟨Z2227,(R (R (R Z7638 u21 21) u85 85) u118 118),Z2227,Z2227⟩,Z3422⟩,⟨⟨Z378,Z5305,Z378,Z378⟩,⟨Z1489,Z6770,Z1489,Z1489⟩,(R u112 Z2388 112),Z3645⟩,⟨⟨Z671,Z5508,Z671,Z671⟩,⟨(R u96 Z1652 96),(R Z7019 u122 122),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R Z2810 u51 51) u53 53),Z3861⟩,⟨⟨Z999,Z5849,Z999,Z999⟩,⟨Z2021,(R (R (R Z7399 u21 21) u82 82) u85 85),Z2021,Z2021⟩,(R Z3155 u117 117),Z4922⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5053,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1375,(R (R (R Z6469 u21 21) u85 85) u116 116),Z1375,Z1375⟩,⟨(R u48 Z2248 48),(R (R Z7671 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3454⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5346,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1531 32),(R (R Z6806 u21 21) u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2433 112),Z3684⟩,⟨⟨Z741,Z5611,Z741,Z741⟩,⟨Z1796,Z7103,Z1796,Z1796⟩,(R (R Z2892 u116 116) u118 118),Z3881⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5960,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u112 Z2061 112),(R (R Z7430 u21 21) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3248,Z4938⟩⟩,⟨⟨⟨(R u69 Z275 69),Z5091,(R u69 Z275 69),(R u69 Z275 69)⟩,⟨Z1399,Z6588,Z1399,Z1399⟩,⟨Z2295,(R (R Z7687 u21 21) u85 85),Z2295,Z2295⟩,Z3506⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5376,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1573 32),(R Z6898 u122 122),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2474 112),Z3761⟩,⟨⟨Z777,Z5707,Z777,Z777⟩,⟨(R u98 Z1857 98),(R Z7155 u122 122),(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R (R Z3023 u51 51) u57 57),Z4417⟩,⟨⟨(R Z1198 u85 85),(R (R Z6121 u21 21) u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z7471 u122 122),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3318,Z4958⟩⟩,⟨⟨⟨(R u69 Z328 69),Z5212,(R u69 Z328 69),(R u69 Z328 69)⟩,⟨(R u32 Z1431 32),(R (R Z6719 u21 21) u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2348,Z3564⟩,⟨⟨Z628,Z5417,Z628,Z628⟩,⟨(R u96 Z1605 96),(R (R Z6971 u21 21) u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R Z2651 u50 50) u51 51),Z3821⟩,⟨⟨(R Z906 u50 50),Z5787,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u98 Z1968 98),(R (R (R Z7308 u21 21) u82 82) u85 85),(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R Z3101 u122 122),Z4751⟩,⟨⟨(R u96 Z1244 96),(R Z6296 u82 82),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2191,(R (R Z7534 u82 82) u118 118),Z2191,Z2191⟩,Z3341,Z4983⟩⟩⟩,⟨⟨⟨⟨Z158,Z5029,Z158,Z158⟩,⟨(R Z1333 u10 10),(R Z6428 u116 116),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2231,(R (R Z7642 u21 21) u85 85),Z2231,Z2231⟩,Z3428⟩,⟨⟨Z386,Z5317,Z386,Z386⟩,⟨Z1505,Z6782,Z1505,Z1505⟩,(R u48 Z2402 48),Z3654⟩,⟨⟨Z695,Z5543,Z695,Z695⟩,⟨(R u96 Z1657 96),(R (R Z7056 u21 21) u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R (R Z2836 u115 115) u117 117),Z3867⟩,⟨⟨Z1023,Z5858,Z1023,Z1023⟩,⟨(R Z2026 u101 101),(R (R Z7405 u82 82) u116 116),(R Z2026 u101 101),(R Z2026 u101 101)⟩,Z3163,Z4926⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z5058,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,⟨Z1380,(R (R Z6480 u21 21) u85 85),Z1380,Z1380⟩,⟨(R u48 Z2259 48),(R (R (R (R Z7675 u21 21) u85 85) u116 116) u122 122),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3465⟩,⟨⟨Z512,Z5356,Z512,Z512⟩,⟨(R u32 Z1535 32),(R (R (R Z6823 u21 21) u85 85) u116 116),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2437 112),Z3704⟩,⟨⟨Z746,Z5652,Z746,Z746⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z7112 u21 21) u85 85) u116 116),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z2965,Z4109⟩,⟨⟨Z1148,Z6040,Z1148,Z1148⟩,⟨(R u112 Z2070 112),Z7435,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3261,Z4942⟩⟩,⟨⟨⟨Z288,Z5184,Z288,Z288⟩,⟨Z1403,(R Z6644 u122 122),Z1403,Z1403⟩,⟨Z2314,Z7780,Z2314,Z2314⟩,Z3528⟩,⟨⟨Z565,Z5386,Z565,Z565⟩,⟨(R u32 Z1577 32),Z6923,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2479 112),Z3765⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5714,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),(R Z7161 u116 116),(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,(R (R Z3046 u115 115) u121 121),Z4541⟩,⟨⟨(R u32 Z1210 32),(R Z6152 u118 118),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2142,(R (R (R Z7489 u21 21) u82 82) u85 85),Z2142,Z2142⟩,Z3322,Z4968⟩⟩,⟨⟨⟨(R u69 Z340 69),Z5242,(R u69 Z340 69),(R u69 Z340 69)⟩,⟨(R u96 Z1445 96),Z6730,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2360 48),Z3578⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5453,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1628 32),(R (R (R Z6977 u21 21) u85 85) u118 118),(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2750,Z3829⟩,⟨⟨(R Z957 u3 3),Z5798,(R Z957 u3 3),(R Z957 u3 3)⟩,⟨(R u37 Z1989 37),(R (R (R Z7337 u21 21) u85 85) u116 116),(R u37 Z1989 37),(R u37 Z1989 37)⟩,Z3108,Z4900⟩,⟨⟨Z1255,Z6307,Z1255,Z1255⟩,⟨Z2204,(R Z7566 u82 82),Z2204,Z2204⟩,Z3355,Z4994⟩⟩⟩,⟨⟨⟨⟨(R Z165 u3 3),Z5033,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1360,(R (R Z6451 u21 21) u85 85),Z1360,Z1360⟩,⟨Z2235,(R (R Z7656 u21 21) u85 85),Z2235,Z2235⟩,Z3437⟩,⟨⟨Z401,Z5328,Z401,Z401⟩,⟨(R Z1517 u85 85),(R Z6788 u118 118),(R Z1517 u85 85),(R Z1517 u85 85)⟩,(R u48 Z2408 48),Z3663⟩,⟨⟨(R u74 Z704 74),Z5548,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u114 (R u98 Z1752 98) 114),Z7064,(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,Z2841,Z3871⟩,⟨⟨(R Z1040 u116 116),Z5865,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u48 Z2035 48),(R Z7410 u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z3207 u122 122),Z4930⟩⟩,⟨⟨⟨Z262,Z5063,Z262,Z262⟩,⟨Z1388,(R (R Z6488 u21 21) u85 85),Z1388,Z1388⟩,⟨(R u112 Z2274 112),(R (R (R (R Z7679 u21 21) u85 85) u118 118) u122 122),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3493⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5362,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1549 96),(R (R Z6827 u21 21) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u48 Z2461 48),Z3713⟩,⟨⟨Z763,Z5667,Z763,Z763⟩,⟨Z1828,(R (R Z7117 u21 21) u85 85),Z1828,Z1828⟩,(R (R Z2971 u50 50) u57 57),Z4241⟩,⟨⟨(R Z1174 u21 21),(R (R Z6054 u21 21) u85 85),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2083,Z7440,Z2083,Z2083⟩,(R u48 (R u32 Z3280 32) 48),Z4946⟩⟩,⟨⟨⟨Z300,Z5194,Z300,Z300⟩,⟨Z1408,(R (R Z6664 u116 116) u122 122),Z1408,Z1408⟩,⟨Z2328,Z7796,Z2328,Z2328⟩,Z3540⟩,⟨⟨(R u74 Z593 74),Z5397,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1581 32),(R Z6932 u82 82),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2487 112),Z3773⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5746,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),(R Z7293 u82 82),(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53)⟩,(R (R Z3051 u115 115) u121 121),Z4709⟩,⟨⟨(R u32 Z1218 32),(R (R Z6248 u21 21) u85 85),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u98 Z2164 98),(R (R (R Z7505 u21 21) u82 82) u85 85),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3326,Z4973⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5269,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1452 96),Z6739,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2364 48),Z3614⟩,⟨⟨Z648,Z5477,Z648,Z648⟩,⟨(R u96 Z1644 96),(R (R Z6981 u21 21) u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R Z2757 u50 50) u53 53),Z3848⟩,⟨⟨Z967,Z5816,Z967,Z967⟩,⟨Z1995,(R (R Z7341 u21 21) u85 85),Z1995,Z1995⟩,(R (R Z3126 u53 53) u57 57),Z4907⟩,⟨⟨Z1281,(R Z6340 u122 122),Z1281,Z1281⟩,⟨Z2210,(R (R (R Z7573 u21 21) u85 85) u118 118),Z2210,Z2210⟩,Z3378,Z4999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z5006,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1307,(R (R (R Z6356 u21 21) u82 82) u85 85),Z1307,Z1307⟩,⟨Z2223,(R (R Z7634 u21 21) u85 85),Z2223,Z2223⟩,Z3388⟩,⟨⟨Z359,Z5275,Z359,Z359⟩,⟨Z1485,Z6764,Z1485,Z1485⟩,(R u112 Z2385 112),Z3620⟩,⟨⟨(R u69 Z659 69),Z5487,(R u69 Z659 69),(R u69 Z659 69)⟩,⟨(R u96 Z1649 96),Z7005,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2797,Z3856⟩,⟨⟨Z990,Z5832,Z990,Z990⟩,⟨Z2010,Z7379,Z2010,Z2010⟩,Z3147,Z4916⟩⟩,⟨⟨⟨Z187,Z5044,Z187,Z187⟩,⟨Z1371,(R (R Z6465 u21 21) u85 85),Z1371,Z1371⟩,⟨Z2242,(R (R (R Z7668 u21 21) u85 85) u118 118),Z2242,Z2242⟩,Z3449⟩,⟨⟨(R u74 Z498 74),Z5342,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1522 32),(R (R Z6800 u82 82) u116 116),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2430 112),Z3672⟩,⟨⟨Z735,Z5588,Z735,Z735⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z7083 u21 21) u82 82) u85 85),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R (R Z2887 u116 116) u118 118),Z3877⟩,⟨⟨Z1121,(R Z5930 u116 116),Z1121,Z1121⟩,⟨(R u48 Z2048 48),(R (R Z7427 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3234,Z4935⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5074,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1396,Z6576,Z1396,Z1396⟩,⟨(R u112 Z2285 112),(R (R Z7684 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3501⟩,⟨⟨Z545,Z5368,Z545,Z545⟩,⟨(R u96 Z1560 96),(R (R Z6889 u21 21) u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u48 Z2471 48),Z3758⟩,⟨⟨Z773,Z5692,Z773,Z773⟩,⟨(R u98 Z1848 98),(R Z7139 u116 116),(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z3018,Z4389⟩,⟨⟨(R Z1195 u85 85),(R Z6092 u122 122),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2110,(R Z7458 u122 122),Z2110,Z2110⟩,(R u112 (R u96 Z3309 96) 112),Z4951⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5199,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1420 32),Z6700,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2345 u101 101),Z7851,(R Z2345 u101 101),(R Z2345 u101 101)⟩,Z3559⟩,⟨⟨Z618,Z5413,Z618,Z618⟩,⟨(R u96 Z1602 96),(R Z6957 u82 82),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2648,Z3810⟩,⟨⟨Z895,Z5776,Z895,Z895⟩,⟨(R u37 Z1934 37),(R Z7301 u116 116),(R u37 Z1934 37),(R u37 Z1934 37)⟩,Z3077,Z4734⟩,⟨⟨(R u96 Z1235 96),(R Z6284 u122 122),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u98 (R u74 Z2177 74) 98),(R (R (R Z7510 u21 21) u82 82) u85 85),(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,Z3335,Z4978⟩⟩⟩,⟨⟨⟨⟨Z152,Z5019,Z152,Z152⟩,⟨Z1325,(R (R Z6401 u21 21) u85 85),Z1325,Z1325⟩,⟨Z2228,(R (R Z7639 u21 21) u85 85),Z2228,Z2228⟩,Z3424⟩,⟨⟨Z379,Z5309,Z379,Z379⟩,⟨Z1498,Z6777,Z1498,Z1498⟩,(R u112 Z2389 112),Z3647⟩,⟨⟨(R Z692 u10 10),Z5511,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1654 96),(R Z7031 u122 122),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2833,Z3862⟩,⟨⟨Z1005,Z5852,Z1005,Z1005⟩,⟨Z2022,(R Z7400 u82 82),Z2022,Z2022⟩,(R (R Z3156 u117 117) u121 121),Z4923⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5055,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1376,(R (R (R Z6472 u21 21) u85 85) u116 116),Z1376,Z1376⟩,⟨(R u48 Z2253 48),(R (R Z7672 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3455⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5347,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1532 32),(R (R Z6818 u21 21) u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2434 112),Z3699⟩,⟨⟨Z742,Z5612,Z742,Z742⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z7107 u21 21) u85 85),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,Z2958,Z3885⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R (R Z5981 u21 21) u85 85),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u112 Z2064 112),(R (R (R Z7431 u21 21) u85 85) u122 122),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3251,Z4939⟩⟩,⟨⟨⟨(R u69 Z276 69),Z5133,(R u69 Z276 69),(R u69 Z276 69)⟩,⟨Z1400,Z6596,Z1400,Z1400⟩,⟨(R u37 Z2306 37),Z7698,(R u37 Z2306 37),(R u37 Z2306 37)⟩,Z3509⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5379,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1574 32),Z6899,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2475 112),Z3762⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5710,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u98 Z1859 98),Z7157,(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R (R Z3025 u51 51) u57 57),Z4457⟩,⟨⟨(R Z1200 u85 85),(R (R Z6123 u21 21) u85 85),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z7476 u116 116) u122 122),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3319,Z4960⟩⟩,⟨⟨⟨(R u69 Z329 69),Z5225,(R u69 Z329 69),(R u69 Z329 69)⟩,⟨(R u32 Z1432 32),Z6724,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2349 48),Z3566⟩,⟨⟨Z634,Z5423,Z634,Z634⟩,⟨(R u96 Z1606 96),(R (R Z6973 u21 21) u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R Z2652 u50 50) u51 51),Z3823⟩,⟨⟨(R Z907 u50 50),Z5788,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R (R Z1974 u101 101) u118 118),(R (R Z7332 u21 21) u85 85),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,(R Z3103 u116 116),Z4772⟩,⟨⟨(R u96 Z1245 96),(R (R Z6301 u21 21) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2193,(R Z7538 u82 82),Z2193,Z2193⟩,Z3351,Z4985⟩⟩⟩,⟨⟨⟨⟨Z159,Z5030,Z159,Z159⟩,⟨(R u74 Z1336 74),(R Z6440 u122 122),(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2232,(R (R Z7653 u21 21) u85 85),Z2232,Z2232⟩,Z3433⟩,⟨⟨Z391,Z5319,Z391,Z391⟩,⟨Z1511,Z6784,Z1511,Z1511⟩,(R u48 Z2405 48),Z3656⟩,⟨⟨(R Z697 u10 10),Z5544,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1658 96),Z7057,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R Z2838 u115 115),Z3868⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z5859,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R Z2027 u101 101),(R (R Z7406 u82 82) u118 118),(R Z2027 u101 101),(R Z2027 u101 101)⟩,Z3181,Z4927⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z5060,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,⟨Z1381,(R (R (R Z6481 u21 21) u85 85) u122 122),Z1381,Z1381⟩,⟨(R u48 Z2261 48),(R (R (R Z7676 u21 21) u85 85) u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3488⟩,⟨⟨Z522,Z5357,Z522,Z522⟩,⟨(R u96 Z1546 96),(R (R (R Z6824 u21 21) u85 85) u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2456 48),Z3706⟩,⟨⟨Z748,Z5653,Z748,Z748⟩,⟨Z1818,(R (R Z7114 u21 21) u85 85),Z1818,Z1818⟩,(R (R Z2967 u50 50) u57 57),Z4117⟩,⟨⟨Z1165,(R Z6046 u82 82),Z1165,Z1165⟩,⟨(R u112 Z2071 112),Z7437,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3262,Z4943⟩⟩,⟨⟨⟨Z289,Z5189,Z289,Z289⟩,⟨Z1404,Z6648,Z1404,Z1404⟩,⟨(R u37 Z2315 37),Z7781,(R u37 Z2315 37),(R u37 Z2315 37)⟩,Z3530⟩,⟨⟨Z573,Z5390,Z573,Z573⟩,⟨(R u32 Z1578 32),Z6928,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2481 112),Z3767⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5738,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u37 (R (R Z1893 u5 5) u33 33) 37),(R Z7167 u122 122),(R u37 (R (R Z1893 u5 5) u33 33) 37),(R u37 (R (R Z1893 u5 5) u33 33) 37)⟩,(R (R Z3047 u115 115) u121 121),Z4633⟩,⟨⟨(R u32 Z1212 32),Z6156,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2158 u10 10) u34 34),(R Z7494 u82 82),(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,Z3323,Z4969⟩⟩,⟨⟨⟨(R u69 Z341 69),Z5257,(R u69 Z341 69),(R u69 Z341 69)⟩,⟨(R u96 Z1446 96),Z6732,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2361 48),Z3589⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5455,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1629 32),(R (R Z6978 u21 21) u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2754,Z3830⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5811,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u37 Z1990 37),(R (R (R Z7338 u21 21) u85 85) u118 118),(R u37 Z1990 37),(R u37 Z1990 37)⟩,Z3109,Z4903⟩,⟨⟨(R (R Z1278 u9 9) u57 57),(R Z6328 u116 116),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2205,(R (R Z7567 u21 21) u85 85),Z2205,Z2205⟩,Z3357,Z4995⟩⟩⟩,⟨⟨⟨⟨(R Z166 u3 3),Z5034,(R Z166 u3 3),(R Z166 u3 3)⟩,⟨Z1362,(R (R Z6452 u21 21) u85 85),Z1362,Z1362⟩,⟨Z2236,(R (R (R Z7657 u21 21) u85 85) u122 122),Z2236,Z2236⟩,Z3443⟩,⟨⟨Z403,Z5330,Z403,Z403⟩,⟨(R Z1518 u85 85),Z6789,(R Z1518 u85 85),(R Z1518 u85 85)⟩,(R u48 Z2409 48),Z3665⟩,⟨⟨(R u74 Z714 74),Z5564,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u114 (R u98 Z1755 98) 114),(R Z7065 u122 122),(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,Z2852,Z3873⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z5869,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u48 Z2041 48),(R (R Z7411 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R (R Z3210 u118 118) u122 122),Z4931⟩⟩,⟨⟨⟨Z263,Z5068,Z263,Z263⟩,⟨Z1389,(R (R Z6489 u21 21) u85 85),Z1389,Z1389⟩,⟨(R u112 Z2275 112),(R (R (R Z7680 u21 21) u85 85) u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3495⟩,⟨⟨(R Z535 u9 9),Z5363,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u96 Z1556 96),(R (R Z6828 u21 21) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2462 48),Z3716⟩,⟨⟨Z766,Z5669,Z766,Z766⟩,⟨(R Z1839 u34 34),Z7119,(R Z1839 u34 34),(R Z1839 u34 34)⟩,Z2999,Z4249⟩,⟨⟨Z1180,(R (R Z6056 u21 21) u85 85),Z1180,Z1180⟩,⟨Z2084,(R Z7441 u122 122),Z2084,Z2084⟩,(R u48 (R u32 Z3283 32) 48),Z4947⟩⟩,⟨⟨⟨Z308,Z5195,Z308,Z308⟩,⟨Z1409,(R Z6672 u116 116),Z1409,Z1409⟩,⟨Z2333,(R Z7821 u116 116),Z2333,Z2333⟩,Z3542⟩,⟨⟨(R u74 Z594 74),Z5399,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1582 32),(R (R Z6934 u21 21) u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),Z3774⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5749,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1924,(R (R Z7295 u21 21) u85 85),Z1924,Z1924⟩,Z3052,Z4717⟩,⟨⟨(R u32 Z1219 32),Z6260,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u74 Z2166 74),(R (R (R (R Z7506 u21 21) u82 82) u85 85) u116 116),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3327,Z4974⟩⟩,⟨⟨⟨Z353,Z5270,Z353,Z353⟩,⟨(R u96 Z1456 96),(R Z6742 u116 116),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2375 112),Z3615⟩,⟨⟨(R u69 Z652 69),Z5478,(R u69 Z652 69),(R u69 Z652 69)⟩,⟨(R u96 Z1645 96),Z6983,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R Z2759 u50 50) u53 53),Z3850⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5819,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1996,(R (R Z7342 u21 21) u85 85),Z1996,Z1996⟩,(R (R Z3130 u53 53) u57 57),Z4910⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z6344,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2214,(R (R Z7574 u21 21) u85 85),Z2214,Z2214⟩,Z3380,Z5000⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20763 ok20763)
